module

public import FuchsArbitraryChar.CharZeroDefs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Analytic Convergence & Wiener Banach-Space Definitions (`arXiv:2307.01712`, Section 2.1)

Pure, theorem-free definitions shared verbatim between `Challenge.lean`, `Solution.lean`, and
`CharZeroConvergent.lean`: `polyL1Norm`, `IsWienerConvergentOp`, `IsWienerConvergentSeries`,
`LogLpSpace`, `CharZeroBanachSubmodule`, `CharZeroBanachSpace`, and `decodeBanach`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-- `ℓ¹`-norm on `ℂ[X]`: `polyL1Norm p = ∑ i ∈ p.support, ‖p.coeff i‖`. -/
def polyL1Norm (p : ℂ[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

/-- Holomorphic (Wiener-norm) convergence of a shift-zero operator `L` at radius `r > 0`:
each power series `∑_{m ≥ 0} L.coeff m j · x^m` (`j ≤ L.order`) converges absolutely at `r`. -/
def IsWienerConvergentOp (L : ShiftZeroDiffOp ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ j ≤ L.order, Summable (fun m : ℕ => ‖L.coeff m j‖ * r ^ m)

/-- Wiener `s`-convergence of a formal resonant series `f ∈ CharZeroFSpace L ρ₀`. -/
def IsWienerConvergentSeries {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} (s : ℝ)
    (f : CharZeroFSpace L ρ₀) : Prop :=
  Summable (fun k : ℕ => polyL1Norm (f k).1 * s ^ k)

/-- The underlying Banach space `ℓ¹(ℕ × Fin (L.order + 1), ℂ)`. -/
abbrev LogLpSpace (ord : ℕ) := lp (fun _ : ℕ × Fin (ord + 1) => ℂ) 1

/-- Closed Banach subspace `ℱ^Ω_s` of `LogLpSpace L.order` supported inside the resonant degree
bounds `i < degBound L ρ₀ k`. -/
def CharZeroBanachSubmodule (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) :
    Submodule ℂ (LogLpSpace L.order) where
  carrier := {f : LogLpSpace L.order | ∀ (k : ℕ) (i : Fin (L.order + 1)), degBound L ρ₀ k ≤ i.1 → f.1 (k, i) = 0}
  add_mem' {f g} hf hg k i hi := by
    change f.1 (k, i) + g.1 (k, i) = 0
    rw [hf k i hi, hg k i hi, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf k i hi := by
    change c * f.1 (k, i) = 0
    rw [hf k i hi, mul_zero]

lemma norm_lp_one_eq_tsum {α : Type*} (f : lp (fun _ : α => ℂ) 1) :
    ‖f‖ = ∑' a : α, ‖f.1 a‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by simp) f
  simpa using h

lemma summable_norm_lp_one {α : Type*} (f : lp (fun _ : α => ℂ) 1) :
    Summable (fun a : α => ‖f.1 a‖) := by
  have h : Summable (fun a : α => ‖f.1 a‖ ^ (1 : ENNReal).toReal) :=
    (memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)).mp f.2
  simpa [ENNReal.toReal_one] using h

lemma norm_apply_le_lp_one {α : Type*} (f : lp (fun _ : α => ℂ) 1) (a : α) :
    ‖f.1 a‖ ≤ ‖f‖ := by
  rw [norm_lp_one_eq_tsum]
  exact (summable_norm_lp_one f).le_tsum a (fun _ _ => norm_nonneg _)

lemma isClosed_charZeroBanachSubmodule (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) :
    IsClosed (CharZeroBanachSubmodule L ρ₀ : Set (LogLpSpace L.order)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim k i hi
  have heval_lim : Filter.Tendsto (fun n => (u n).1 (k, i)) Filter.atTop (nhds (f.1 (k, i))) := by
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := norm_apply_le_lp_one (u n - f) (k, i)
    have h2 : dist ((u n).1 (k, i)) (f.1 (k, i)) ≤ dist (u n) f := by
      simpa [dist_eq_norm] using h1
    exact lt_of_le_of_lt h2 (hN n hn)
  have hzero : (fun n => (u n).1 (k, i)) = fun _ => (0 : ℂ) := funext fun n => hu n k i hi
  rw [hzero] at heval_lim
  exact tendsto_nhds_unique heval_lim tendsto_const_nhds

/-- Complete Banach space `CharZeroBanachSpace L ρ₀`. -/
abbrev CharZeroBanachSpace (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) :=
  CharZeroBanachSubmodule L ρ₀

instance (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) : CompleteSpace (CharZeroBanachSpace L ρ₀) :=
  (isClosed_charZeroBanachSubmodule L ρ₀).completeSpace_coe

/-- Decode an `s`-weighted Banach vector `f ∈ CharZeroBanachSpace L ρ₀` into the formal
resonant series `g_k(z) = s^{-k} ∑_i f(k, i) z^i ∈ CharZeroFSpace L ρ₀`. -/
def decodeBanach (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) (s : ℝ) :
    CharZeroBanachSpace L ρ₀ →ₗ[ℂ] CharZeroFSpace L ρ₀ where
  toFun f k :=
    ⟨∑ i : Fin (L.order + 1), Polynomial.C ((((s : ℂ) ^ k)⁻¹) * f.1.1 (k, i)) * Polynomial.X ^ i.1, by
      intro r hr
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hri : r = i.1
      · subst hri
        rw [f.2 k i hr, mul_zero, zero_mul]
      · simp [hri]⟩
  map_add' f g := by
    funext k
    apply Subtype.ext
    change ∑ i : Fin (L.order + 1),
        Polynomial.C ((((s : ℂ) ^ k)⁻¹) * (f.1.1 (k, i) + g.1.1 (k, i))) * Polynomial.X ^ i.1 =
      (∑ i : Fin (L.order + 1), Polynomial.C ((((s : ℂ) ^ k)⁻¹) * f.1.1 (k, i)) * Polynomial.X ^ i.1) +
      (∑ i : Fin (L.order + 1), Polynomial.C ((((s : ℂ) ^ k)⁻¹) * g.1.1 (k, i)) * Polynomial.X ^ i.1)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_add, map_add, add_mul]
  map_smul' c f := by
    funext k
    apply Subtype.ext
    change ∑ i : Fin (L.order + 1),
        Polynomial.C ((((s : ℂ) ^ k)⁻¹) * (c * f.1.1 (k, i))) * Polynomial.X ^ i.1 =
      c • ∑ i : Fin (L.order + 1), Polynomial.C ((((s : ℂ) ^ k)⁻¹) * f.1.1 (k, i)) * Polynomial.X ^ i.1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Polynomial.smul_eq_C_mul]
      rw [← mul_assoc (Polynomial.C c), ← Polynomial.C_mul]
      congr 2
      ring

end FuchsArbitraryChar
end
