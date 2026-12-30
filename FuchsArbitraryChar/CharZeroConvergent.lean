module

public import FuchsArbitraryChar.CharZeroAnalyticDefs
public import FuchsArbitraryChar.CharZeroNormalForm
public import FuchsArbitraryChar.Perturbation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergent Characteristic-Zero Normal Form & Fuchs–Frobenius Theorem over `ℂ`
(`arXiv:2307.01712`, Theorem `thm:nft0`(a)–(b) & Theorem `thm:sol0` convergent)

Proves the full analytic convergence theorems of Fürnsinn–Hauser over `ℂ` for ANY regular
singular shift-zero operator `L` with holomorphic (Wiener-convergent) power series coefficients
and ANY base exponent `ρ₀ ∈ ℂ` (covering simple roots, multiple roots, AND arbitrary
integer-difference resonances `Ω`):
1. `polyL1Norm` bounds for `logDerivIter` (`O((1 + n)^{L.order})`) and `eulerPolyRightInvAux`
   (`O((1 + n)^{-L.order})` for large `n`, finite bound for small `n`), yielding a uniform
   cancellation bound `B` independent of `(n, m, j)`.
2. `CharZeroBanachSpace L ρ₀`: closed Banach subspace of `lp (fun _ : ℕ × Fin (L.order + 1) => ℂ) 1`
   corresponding to the Wiener-normed resonant logarithmic space `ℱ^Ω_s`.
3. `convergent_normal_form_charZero` (`thm:nft0`(a)–(b)): for sufficiently small `s > 0`,
   `‖S₀ ∘ T‖_s ≤ C < 1` on `ℱ^Ω_s`; applying `perturbation_lemma_banach` yields bounded linear
   automorphisms `u_s, v_s` of `ℱ^Ω_s` matching `charZeroNormalFormU` / `charZeroNormalFormV`
   coefficient-by-coefficient and satisfying `L ∘ v_s = L₀`.
4. `fuchs_frobenius_solutions_convergent_charZero` (`thm:sol0` convergent): every formal
   Fuchs–Frobenius basis solution `fuchsFrobeniusSol L ρ₀ idx` converges in the Wiener norm
   `∑' n, polyL1Norm (y n) * s ^ n < ∞` on a positive disc `s > 0`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-! ### Part 1: `ℓ¹`-Norm on `ℂ[z]` and Uniform Operator Bounds -/

lemma polyL1Norm_eq_sum (p : ℂ[X]) {S : Finset ℕ} (hS : p.support ⊆ S) :
    polyL1Norm p = ∑ i ∈ S, ‖p.coeff i‖ := by
  unfold polyL1Norm
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, norm_zero]

lemma polyL1Norm_eq_sum_range {d : ℕ} {p : ℂ[X]} (hp : p ∈ PolyDegLT ℂ d) :
    polyL1Norm p = ∑ i ∈ range d, ‖p.coeff i‖ := by
  refine polyL1Norm_eq_sum p fun i hi => Finset.mem_range.mpr ?_
  by_contra hge
  exact Polynomial.mem_support_iff.mp hi (hp i (not_lt.mp hge))

lemma polyL1Norm_nonneg (p : ℂ[X]) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma polyL1Norm_zero : polyL1Norm 0 = 0 := by simp [polyL1Norm]

lemma polyL1Norm_add_le (p q : ℂ[X]) : polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  let S := p.support ∪ q.support
  have hpq : (p + q).support ⊆ S := Polynomial.support_add
  rw [polyL1Norm_eq_sum (p + q) hpq, polyL1Norm_eq_sum p Finset.subset_union_left,
    polyL1Norm_eq_sum q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

lemma polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma polyL1Norm_neg (p : ℂ[X]) : polyL1Norm (-p) = polyL1Norm p := by
  unfold polyL1Norm
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_neg, norm_neg]

lemma polyL1Norm_sub_le (p q : ℂ[X]) : polyL1Norm (p - q) ≤ polyL1Norm p + polyL1Norm q := by
  rw [sub_eq_add_neg, ← polyL1Norm_neg q]
  exact polyL1Norm_add_le p (-q)

lemma polyL1Norm_C_mul (c : ℂ) (p : ℂ[X]) : polyL1Norm (Polynomial.C c * p) = ‖c‖ * polyL1Norm p := by
  have hsub : (Polynomial.C c * p).support ⊆ p.support := fun i hi => by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hi
    exact Polynomial.mem_support_iff.mpr fun h0 => hi (by rw [h0, mul_zero])
  rw [polyL1Norm_eq_sum (Polynomial.C c * p) hsub, polyL1Norm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, norm_mul]

lemma polyL1Norm_C_mul_X_pow (c : ℂ) (k : ℕ) :
    polyL1Norm (Polynomial.C c * Polynomial.X ^ k) = ‖c‖ := by
  have hsub : (Polynomial.C c * Polynomial.X ^ k).support ⊆ {k} := fun i hi => by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi
    by_cases hik : i = k
    · simp [hik]
    · exact absurd (by simp [hik]) hi
  rw [polyL1Norm_eq_sum _ hsub, Finset.sum_singleton, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_self, mul_one]

lemma norm_coeff_le_polyL1Norm (p : ℂ[X]) (i : ℕ) : ‖p.coeff i‖ ≤ polyL1Norm p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (fun j _ => norm_nonneg (p.coeff j)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]
    exact polyL1Norm_nonneg p

lemma polyL1Norm_derivative_le {d : ℕ} {p : ℂ[X]} (hp : p ∈ PolyDegLT ℂ d) :
    polyL1Norm (Polynomial.derivative p) ≤ (d : ℝ) * polyL1Norm p := by
  have hder : Polynomial.derivative p ∈ PolyDegLT ℂ d :=
    polyDegLT_mono (Nat.sub_le d 1) (iterate_derivative_mem_polyDegLT (l := 1) hp)
  rw [polyL1Norm_eq_sum_range hder, polyL1Norm_eq_sum_range hp, Finset.mul_sum]
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : (Polynomial.derivative p).coeff d = 0 := by
      rw [Polynomial.coeff_derivative, hp (d + 1) (le_refl _), zero_mul]
    rw [htop, norm_zero, add_zero]
    have hle : ∑ i ∈ range d, ‖(Polynomial.derivative p).coeff i‖ ≤
        ∑ i ∈ range d, ((d + 1 : ℕ) : ℝ) * ‖p.coeff (i + 1)‖ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hilt : i < d := Finset.mem_range.mp hi
      rw [Polynomial.coeff_derivative, norm_mul,
        show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ d + 1 by omega))
        (norm_nonneg _)
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))

lemma polyL1Norm_iterate_derivative_le {d : ℕ} :
    ∀ (l : ℕ) {p : ℂ[X]}, p ∈ PolyDegLT ℂ d →
      polyL1Norm (Polynomial.derivative^[l] p) ≤ (d : ℝ) ^ l * polyL1Norm p := by
  intro l
  induction l with
  | zero => intro p _; simp
  | succ l ih =>
    intro p hp
    rw [Function.iterate_succ_apply']
    have hmem : Polynomial.derivative^[l] p ∈ PolyDegLT ℂ d :=
      polyDegLT_mono (Nat.sub_le d l) (iterate_derivative_mem_polyDegLT hp)
    calc polyL1Norm (Polynomial.derivative (Polynomial.derivative^[l] p))
        ≤ (d : ℝ) * polyL1Norm (Polynomial.derivative^[l] p) := polyL1Norm_derivative_le hmem
      _ ≤ (d : ℝ) * ((d : ℝ) ^ l * polyL1Norm p) :=
          mul_le_mul_of_nonneg_left (ih hp) (Nat.cast_nonneg d)
      _ = (d : ℝ) ^ (l + 1) * polyL1Norm p := by rw [pow_succ']; ring

/-- Elementary polynomial upper bound on shifted integers `ρ₀ + k`:
`‖P.eval (ρ₀ + k)‖ ≤ A * (1 + k) ^ P.natDegree` for all `k : ℕ`. -/
lemma norm_eval_shift_le (P : ℂ[X]) (ρ₀ : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, ‖P.eval (ρ₀ + (k : ℂ))‖ ≤ A * (1 + (k : ℝ)) ^ P.natDegree := by
  let A : ℝ := ∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖ * (‖ρ₀‖ + 1) ^ i
  refine ⟨A, Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (by positivity), fun k => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have h1 : ‖ρ₀ + (k : ℂ)‖ ≤ (‖ρ₀‖ + 1) * (1 + (k : ℝ)) := by
    calc ‖ρ₀ + (k : ℂ)‖
        ≤ ‖ρ₀‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ = ‖ρ₀‖ + (k : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ (‖ρ₀‖ + 1) * (1 + (k : ℝ)) := by nlinarith [norm_nonneg ρ₀, Nat.cast_nonneg (α := ℝ) k]
  calc ‖∑ i ∈ range (P.natDegree + 1), P.coeff i * (ρ₀ + (k : ℂ)) ^ i‖
      ≤ ∑ i ∈ range (P.natDegree + 1), ‖P.coeff i * (ρ₀ + (k : ℂ)) ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖ * ‖ρ₀ + (k : ℂ)‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ range (P.natDegree + 1),
          ‖P.coeff i‖ * ((‖ρ₀‖ + 1) * (1 + (k : ℝ))) ^ i := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 i) (norm_nonneg _)
    _ ≤ ∑ i ∈ range (P.natDegree + 1),
          (‖P.coeff i‖ * (‖ρ₀‖ + 1) ^ i) * (1 + (k : ℝ)) ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hile : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hile)
          (mul_nonneg (norm_nonneg _) (by positivity))
    _ = A * (1 + (k : ℝ)) ^ P.natDegree := (Finset.sum_mul _ _ _).symm

/-- Regular-singular asymptotic lower bound on `|χ_L(ρ₀ + n)|`:
there exist `K₀ : ℕ` and `c₀ > 0` such that for all `n ≥ K₀`,
`c₀ * (1 + n)^{L.order} ≤ ‖χ_L(ρ₀ + n)‖` (and in particular `χ_L(ρ₀ + n) ≠ 0`). -/
lemma indicialPoly_lower_bound {L : ShiftZeroDiffOp ℂ} (hreg : L.IsRegularSingular) (ρ₀ : ℂ) :
    ∃ (K₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
      ∀ n ≥ K₀, c₀ * (1 + (n : ℝ)) ^ L.order ≤ ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖ := by
  let P := indicialPoly L
  have hdeg : P.natDegree = L.order := natDegree_indicialPoly_of_isRegularSingular hreg
  let cTop : ℂ := P.coeff L.order
  have hcTop_ne : cTop ≠ 0 := by
    change (indicialPoly L).coeff L.order ≠ 0
    rw [coeff_indicialPoly_order]
    exact hreg
  have hcTop_pos : 0 < ‖cTop‖ := norm_pos_iff.mpr hcTop_ne
  cases hord : L.order with
  | zero =>
    refine ⟨0, ‖cTop‖, hcTop_pos, fun n _ => ?_⟩
    have hP_eq : P = Polynomial.C cTop := by
      ext i
      cases i with
      | zero => simp [cTop, hord]
      | succ i =>
        rw [Polynomial.coeff_C]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [pow_zero, mul_one]
    change ‖cTop‖ ≤ ‖P.eval (ρ₀ + (n : ℂ))‖
    rw [hP_eq, Polynomial.eval_C]
  | succ d =>
    -- Split `P.eval (ρ₀ + n) = cTop * n^{d+1} + rem(n)` with `‖rem(n)‖ ≤ R * (1 + n)^d`
    let Q : ℂ[X] := P.comp (Polynomial.X + Polynomial.C ρ₀)
    have hQ_coeff : Q.coeff (d + 1) = cTop := by
      rw [coeff_comp_X_add_C]
      have hhd : hasseDeriv (d + 1) P = Polynomial.C (P.coeff (d + 1)) := by
        ext m
        rw [coeff_hasseDeriv, Polynomial.coeff_C]
        cases m with
        | zero => simp
        | succ m =>
          have h0 : P.coeff (m + 1 + (d + 1)) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h0]
      rw [hhd, Polynomial.eval_C]
      simp only [cTop, hord]
    have hQ_deg : Q.natDegree ≤ d + 1 := by
      calc Q.natDegree ≤ P.natDegree * (Polynomial.X + Polynomial.C ρ₀).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (d + 1) * 1 := by
            rw [hdeg, hord]
            exact Nat.mul_le_mul_left _ (by
              refine le_trans (Polynomial.natDegree_add_le _ _) ?_
              simp)
        _ = d + 1 := mul_one _
    let R : ℝ := ∑ i ∈ range (d + 1), ‖Q.coeff i‖
    have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hrem_bound : ∀ n : ℕ, ‖P.eval (ρ₀ + (n : ℂ)) - cTop * (n : ℂ) ^ (d + 1)‖ ≤
        R * (1 + (n : ℝ)) ^ d := by
      intro n
      have hevalQ : P.eval (ρ₀ + (n : ℂ)) = Q.eval (n : ℂ) := by
        simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, add_comm]
      have hQsum : Q.eval (n : ℂ) =
          (∑ i ∈ range (d + 1), Q.coeff i * (n : ℂ) ^ i) + cTop * (n : ℂ) ^ (d + 1) := by
        have hlen : Q.natDegree < d + 2 := by omega
        rw [Polynomial.eval_eq_sum_range' hlen, Finset.sum_range_succ, hQ_coeff]
      rw [hevalQ, hQsum, add_sub_cancel_right]
      calc ‖∑ i ∈ range (d + 1), Q.coeff i * (n : ℂ) ^ i‖
          ≤ ∑ i ∈ range (d + 1), ‖Q.coeff i * (n : ℂ) ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ range (d + 1), ‖Q.coeff i‖ * (n : ℝ) ^ i := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ∑ i ∈ range (d + 1), ‖Q.coeff i‖ * (1 + (n : ℝ)) ^ d := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc (n : ℝ) ^ i ≤ (1 + (n : ℝ)) ^ i :=
                  pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) i
              _ ≤ (1 + (n : ℝ)) ^ d :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hile
        _ = R * (1 + (n : ℝ)) ^ d := (Finset.sum_mul _ _ _).symm
    let c₀ : ℝ := ‖cTop‖ / (2 : ℝ) ^ (d + 2)
    have hc₀_pos : 0 < c₀ := div_pos hcTop_pos (by positivity)
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (R / c₀)
    refine ⟨max 1 K₁, c₀, hc₀_pos, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnK : K₁ ≤ n := le_trans (le_max_right _ _) hn
    have hhalf : (1 + (n : ℝ)) / 2 ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hmain : 2 * c₀ * (1 + (n : ℝ)) ^ (d + 1) ≤ ‖cTop * (n : ℂ) ^ (d + 1)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hpow : ((1 + (n : ℝ)) / 2) ^ (d + 1) ≤ (n : ℝ) ^ (d + 1) :=
        pow_le_pow_left₀ (by positivity) hhalf (d + 1)
      calc 2 * c₀ * (1 + (n : ℝ)) ^ (d + 1)
          = ‖cTop‖ * ((1 + (n : ℝ)) / 2) ^ (d + 1) := by
            simp only [c₀, div_pow, pow_succ]
            ring
        _ ≤ ‖cTop‖ * (n : ℝ) ^ (d + 1) := mul_le_mul_of_nonneg_left hpow hcTop_pos.le
    have hRle : R ≤ c₀ * (1 + (n : ℝ)) := by
      have hlt : R / c₀ < 1 + (n : ℝ) := lt_of_lt_of_le hK₁ (by
        have : (K₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
        linarith)
      have := (div_lt_iff₀ hc₀_pos).mp hlt
      linarith
    have hrem : ‖P.eval (ρ₀ + (n : ℂ)) - cTop * (n : ℂ) ^ (d + 1)‖ ≤
        c₀ * (1 + (n : ℝ)) ^ (d + 1) := by
      calc ‖P.eval (ρ₀ + (n : ℂ)) - cTop * (n : ℂ) ^ (d + 1)‖
          ≤ R * (1 + (n : ℝ)) ^ d := hrem_bound n
        _ ≤ (c₀ * (1 + (n : ℝ))) * (1 + (n : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_right hRle (by positivity)
        _ = c₀ * (1 + (n : ℝ)) ^ (d + 1) := by rw [pow_succ']; ring
    have htri := norm_sub_norm_le (cTop * (n : ℂ) ^ (d + 1)) (P.eval (ρ₀ + (n : ℂ)))
    rw [norm_sub_rev] at htri
    linarith

/-- Uniform `ℓ¹`-bound on `logDerivIter (ρ₀ + k) j p` for `k ≤ n`, `j ≤ L.order`, `p ∈ PolyDegLT ℂ N`. -/
lemma polyL1Norm_logDerivIter_le (ord N : ℕ) (ρ₀ : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (n k j : ℕ), k ≤ n → j ≤ ord → ∀ p : ℂ[X], p ∈ PolyDegLT ℂ N →
        polyL1Norm (logDerivIter (ρ₀ + (k : ℂ)) j p) ≤ A * (1 + (n : ℝ)) ^ ord * polyL1Norm p := by
  have hex : ∀ j ≤ ord, ∀ l ≤ j, ∃ A : ℝ, 0 ≤ A ∧
      ∀ k : ℕ, ‖(hasseDeriv l (fallingPoly ℂ j)).eval (ρ₀ + (k : ℂ))‖ ≤
        A * (1 + (k : ℝ)) ^ ord := by
    intro j hj l _
    obtain ⟨A, hA0, hA⟩ := norm_eval_shift_le (hasseDeriv l (fallingPoly ℂ j)) ρ₀
    refine ⟨A, hA0, fun k => (hA k).trans ?_⟩
    have hdeg_le : (hasseDeriv l (fallingPoly ℂ j)).natDegree ≤ ord := by
      refine le_trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_) hj
      rw [coeff_hasseDeriv]
      have : (fallingPoly ℂ j).coeff (m + l) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; omega)
      rw [this, mul_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hdeg_le) hA0
  let B : ℕ → ℕ → ℝ := fun j l =>
    if h : j ≤ ord ∧ l ≤ j then Classical.choose (hex j h.1 l h.2) else 0
  have hB_nn : ∀ j l, 0 ≤ B j l := fun j l => by
    unfold B
    split_ifs with h
    · exact (Classical.choose_spec (hex j h.1 l h.2)).1
    · exact le_refl 0
  have hB_le : ∀ j ≤ ord, ∀ l ≤ j, ∀ k : ℕ,
      ‖(hasseDeriv l (fallingPoly ℂ j)).eval (ρ₀ + (k : ℂ))‖ ≤ B j l * (1 + (k : ℝ)) ^ ord := by
    intro j hj l hl k
    simp only [B, hj, hl, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hex j hj l hl)).2 k
  let A : ℝ := ∑ j ∈ range (ord + 1), ∑ l ∈ range (j + 1), B j l * (N : ℝ) ^ l
  refine ⟨A, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (hB_nn j l) (by positivity), fun n k j hkn hj p hp => ?_⟩
  rw [logDerivIter_eq_sum_hasseDeriv]
  calc polyL1Norm (∑ l ∈ range (j + 1),
        Polynomial.C ((hasseDeriv l (fallingPoly ℂ j)).eval (ρ₀ + (k : ℂ))) *
          Polynomial.derivative^[l] p)
      ≤ ∑ l ∈ range (j + 1),
          polyL1Norm (Polynomial.C ((hasseDeriv l (fallingPoly ℂ j)).eval (ρ₀ + (k : ℂ))) *
            Polynomial.derivative^[l] p) := polyL1Norm_sum_le _ _
    _ = ∑ l ∈ range (j + 1),
          ‖(hasseDeriv l (fallingPoly ℂ j)).eval (ρ₀ + (k : ℂ))‖ *
            polyL1Norm (Polynomial.derivative^[l] p) :=
        Finset.sum_congr rfl fun l _ => polyL1Norm_C_mul _ _
    _ ≤ ∑ l ∈ range (j + 1),
          (B j l * (1 + (n : ℝ)) ^ ord) * ((N : ℝ) ^ l * polyL1Norm p) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        refine mul_le_mul ?_ (polyL1Norm_iterate_derivative_le l hp) (polyL1Norm_nonneg _)
          (mul_nonneg (hB_nn j l) (by positivity))
        calc ‖(hasseDeriv l (fallingPoly ℂ j)).eval (ρ₀ + (k : ℂ))‖
            ≤ B j l * (1 + (k : ℝ)) ^ ord := hB_le j hj l hlj k
          _ ≤ B j l * (1 + (n : ℝ)) ^ ord :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by
                  have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
                  linarith) ord)
                (hB_nn j l)
    _ = (∑ l ∈ range (j + 1), B j l * (N : ℝ) ^ l) * (1 + (n : ℝ)) ^ ord * polyL1Norm p := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ A * (1 + (n : ℝ)) ^ ord * polyL1Norm p := by
        have hle : ∑ l ∈ range (j + 1), B j l * (N : ℝ) ^ l ≤ A :=
          Finset.single_le_sum (f := fun j' => ∑ l ∈ range (j' + 1), B j' l * (N : ℝ) ^ l)
            (fun j' _ => Finset.sum_nonneg fun l _ => mul_nonneg (hB_nn j' l) (by positivity))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (by positivity))
          (polyL1Norm_nonneg p)

/-- Uniform `ℓ¹`-bound on the combined step `S_{0, n} (logDerivIter (ρ₀ + n - m) j p)` for ALL
`n ≥ 1`, `1 ≤ m ≤ n`, `j ≤ L.order`, and `p ∈ PolyDegLT ℂ (L.order + 1)`!
The `(1 + n)^{L.order}` growth of `logDerivIter` cancels the `(1 + n)^{-L.order}` decay of `S_{0, n}`. -/
theorem uniform_ST_step_bound {L : ShiftZeroDiffOp ℂ} (hreg : L.IsRegularSingular) (ρ₀ : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (k m j : ℕ), 1 ≤ m → m ≤ k + 1 → j ≤ L.order →
        ∀ p : ℂ[X], p ∈ PolyDegLT ℂ (L.order + 1) →
          polyL1Norm (eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
            (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p)) ≤
            B * polyL1Norm p := by
  let N := L.order + 1
  obtain ⟨K₀, c₀, hc₀_pos, hlow⟩ := indicialPoly_lower_bound hreg ρ₀
  obtain ⟨A_log, hA_log_nn, hlog⟩ := polyL1Norm_logDerivIter_le L.order N ρ₀
  -- Step 1: Uniform bound on `eulerPolyRightInvAux` for `n ≥ K₀` (where `χ_L(ρ₀ + n) ≠ 0`, so `m = 0`)
  have hex_hl : ∀ l ≤ L.order, ∃ A : ℝ, 0 ≤ A ∧
      ∀ n : ℕ, ‖(hasseDeriv l (indicialPoly L)).eval (ρ₀ + (n : ℂ))‖ ≤ A * (1 + (n : ℝ)) ^ L.order := by
    intro l _
    obtain ⟨A, hA0, hA⟩ := norm_eval_shift_le (hasseDeriv l (indicialPoly L)) ρ₀
    refine ⟨A, hA0, fun n => (hA n).trans ?_⟩
    have hdeg_le : (hasseDeriv l (indicialPoly L)).natDegree ≤ L.order := by
      refine le_trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
        (natDegree_indicialPoly_le L)
      rw [coeff_hasseDeriv]
      have : (indicialPoly L).coeff (m + l) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this, mul_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hdeg_le) hA0
  let Ahl : ℕ → ℝ := fun l => if h : l ≤ L.order then Classical.choose (hex_hl l h) else 0
  have hAhl_nn : ∀ l, 0 ≤ Ahl l := fun l => by
    unfold Ahl; split_ifs with h
    · exact (Classical.choose_spec (hex_hl l h)).1
    · exact le_refl 0
  have hAhl_le : ∀ l ≤ L.order, ∀ n : ℕ,
      ‖(hasseDeriv l (indicialPoly L)).eval (ρ₀ + (n : ℂ))‖ ≤ Ahl l * (1 + (n : ℝ)) ^ L.order := by
    intro l hl n
    simp only [Ahl, hl, ↓reduceDIte]
    exact (Classical.choose_spec (hex_hl l hl)).2 n
  let D : ℝ := (∑ l ∈ range (L.order + 1), (Ahl l / c₀) * (N : ℝ) ^ l)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun l _ =>
    mul_nonneg (div_nonneg (hAhl_nn l) hc₀_pos.le) (by positivity)
  have hlarge : ∀ n ≥ K₀, ∀ d ≤ N, ∀ q : ℂ[X],
      polyL1Norm (eulerPolyRightInvAux L (ρ₀ + (n : ℂ)) d q) ≤
        (2 + D) ^ d * (polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖) := by
    intro n hn d
    have hχ_pos : 0 < ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖ :=
      lt_of_lt_of_le (mul_pos hc₀_pos (by positivity)) (hlow n hn)
    have hχ_ne : (indicialPoly L).eval (ρ₀ + (n : ℂ)) ≠ 0 := norm_pos_iff.mp hχ_pos
    have hm0 : (indicialPoly L).rootMultiplicity (ρ₀ + (n : ℂ)) = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr => absurd hr hχ_ne
    have hdiag : ∀ r : ℕ, eulerDiagCoeff L (ρ₀ + (n : ℂ)) r = (indicialPoly L).eval (ρ₀ + (n : ℂ)) := by
      intro r
      simp [eulerDiagCoeff, hm0, hasseDeriv_zero]
    induction d with
    | zero =>
      intro _ q
      simp [eulerPolyRightInvAux, polyL1Norm_zero]
      exact div_nonneg (polyL1Norm_nonneg q) hχ_pos.le
    | succ d ih =>
      intro hdN q
      let lead : ℂ[X] :=
        Polynomial.C (q.coeff d * (eulerDiagCoeff L (ρ₀ + (n : ℂ)) d)⁻¹) *
          Polynomial.X ^ ((indicialPoly L).rootMultiplicity (ρ₀ + (n : ℂ)) + d)
      have hlead_mem : lead ∈ PolyDegLT ℂ N := by
        dsimp only [lead]
        rw [hm0, zero_add]
        exact C_mul_X_pow_mem_polyDegLT _ (by omega)
      have hlead_norm : polyL1Norm lead ≤ polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖ := by
        rw [polyL1Norm_C_mul_X_pow, norm_mul, norm_inv, hdiag d, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (norm_coeff_le_polyL1Norm q d) hχ_pos.le
      have heul_lead : polyL1Norm (eulerPolyOp L (ρ₀ + (n : ℂ)) lead) ≤ D * polyL1Norm q := by
        simp only [eulerPolyOp, LinearMap.coe_mk, AddHom.coe_mk]
        calc polyL1Norm (∑ l ∈ range (L.order + 1),
              Polynomial.C ((hasseDeriv l (indicialPoly L)).eval (ρ₀ + (n : ℂ))) *
                Polynomial.derivative^[l] lead)
            ≤ ∑ l ∈ range (L.order + 1),
                ‖(hasseDeriv l (indicialPoly L)).eval (ρ₀ + (n : ℂ))‖ *
                  polyL1Norm (Polynomial.derivative^[l] lead) :=
              (polyL1Norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => polyL1Norm_C_mul _ _))
          _ ≤ ∑ l ∈ range (L.order + 1),
                (Ahl l * (1 + (n : ℝ)) ^ L.order) *
                  ((N : ℝ) ^ l * (polyL1Norm q / (c₀ * (1 + (n : ℝ)) ^ L.order))) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hle : l ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              refine mul_le_mul (hAhl_le l hle n) ?_ (polyL1Norm_nonneg _)
                (mul_nonneg (hAhl_nn l) (by positivity))
              calc polyL1Norm (Polynomial.derivative^[l] lead)
                  ≤ (N : ℝ) ^ l * polyL1Norm lead := polyL1Norm_iterate_derivative_le l hlead_mem
                _ ≤ (N : ℝ) ^ l * (polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖) :=
                    mul_le_mul_of_nonneg_left hlead_norm (by positivity)
                _ ≤ (N : ℝ) ^ l * (polyL1Norm q / (c₀ * (1 + (n : ℝ)) ^ L.order)) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_left (polyL1Norm_nonneg q) (mul_pos hc₀_pos (by positivity)) (hlow n hn))
                      (by positivity)
          _ = D * polyL1Norm q := by
              have hpow_ne : (1 + (n : ℝ)) ^ L.order ≠ 0 := by positivity
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              field_simp [hc₀_pos.ne', hpow_ne]
      have hrem_norm : polyL1Norm (q - eulerPolyOp L (ρ₀ + (n : ℂ)) lead) ≤ (1 + D) * polyL1Norm q := by
        calc polyL1Norm (q - eulerPolyOp L (ρ₀ + (n : ℂ)) lead)
            ≤ polyL1Norm q + polyL1Norm (eulerPolyOp L (ρ₀ + (n : ℂ)) lead) := polyL1Norm_sub_le _ _
          _ ≤ polyL1Norm q + D * polyL1Norm q := add_le_add le_rfl heul_lead
          _ = (1 + D) * polyL1Norm q := by ring
      change polyL1Norm (lead + eulerPolyRightInvAux L (ρ₀ + (n : ℂ)) d
        (q - eulerPolyOp L (ρ₀ + (n : ℂ)) lead)) ≤ _
      have h1le : (1 : ℝ) ≤ (2 + D) ^ d := one_le_pow₀ (by linarith)
      calc polyL1Norm (lead + eulerPolyRightInvAux L (ρ₀ + (n : ℂ)) d
            (q - eulerPolyOp L (ρ₀ + (n : ℂ)) lead))
          ≤ polyL1Norm lead + polyL1Norm (eulerPolyRightInvAux L (ρ₀ + (n : ℂ)) d
              (q - eulerPolyOp L (ρ₀ + (n : ℂ)) lead)) := polyL1Norm_add_le _ _
        _ ≤ polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖ +
            (2 + D) ^ d * (polyL1Norm (q - eulerPolyOp L (ρ₀ + (n : ℂ)) lead) /
              ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖) :=
            add_le_add hlead_norm (ih (by omega) _)
        _ ≤ polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖ +
            (2 + D) ^ d * ((1 + D) * polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hrem_norm hχ_pos.le) (by positivity))
        _ = (1 + (2 + D) ^ d * (1 + D)) * (polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖) := by ring
        _ ≤ (2 + D) ^ (d + 1) * (polyL1Norm q / ‖(indicialPoly L).eval (ρ₀ + (n : ℂ))‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (polyL1Norm_nonneg q) hχ_pos.le)
            rw [pow_succ']
            nlinarith
  -- Step 2: Finite bound on `eulerPolyRightInvAux` for small degrees `k + 1 < K₀`
  let B_fin : ℝ :=
    ∑ k ∈ range K₀, ∑ i ∈ range N,
      polyL1Norm (eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k) (Polynomial.X ^ i)) *
        (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order)
  let B_large : ℝ := ((2 + D) ^ N / c₀) * A_log
  let B : ℝ := max B_large B_fin
  have hB_fin_nn : 0 ≤ B_fin := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (polyL1Norm_nonneg _) (mul_nonneg hA_log_nn (by positivity))
  have hB_large_nn : 0 ≤ B_large := mul_nonneg (div_nonneg (by positivity) hc₀_pos.le) hA_log_nn
  refine ⟨B, le_trans hB_large_nn (le_max_left _ _), fun k m j hm hmk hj p hp => ?_⟩
  have hlog_mem : logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p ∈ PolyDegLT ℂ N :=
    logDerivIter_mem_polyDegLT _ j N hp
  have hlog_norm : polyL1Norm (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p) ≤
      A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order * polyL1Norm p :=
    hlog (k + 1) (k + 1 - m) j (Nat.sub_le _ _) hj p hp
  by_cases hk : K₀ ≤ k + 1
  · have hdN : degBound L ρ₀ k ≤ N := (degBound_le_order L ρ₀ k).trans (Nat.le_succ _)
    have hpow_le : (2 + D) ^ degBound L ρ₀ k ≤ (2 + D) ^ N :=
      pow_le_pow_right₀ (by linarith) hdN
    have hpow_pos : 0 < (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order := by positivity
    calc polyL1Norm (eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
          (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p))
        ≤ (2 + D) ^ degBound L ρ₀ k *
            (polyL1Norm (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p) /
              ‖(indicialPoly L).eval (ρ₀ + ((k + 1 : ℕ) : ℂ))‖) :=
          hlarge (k + 1) hk (degBound L ρ₀ k) hdN _
      _ ≤ (2 + D) ^ N *
            (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order * polyL1Norm p /
              (c₀ * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order)) := by
          refine mul_le_mul hpow_le ?_ (div_nonneg (polyL1Norm_nonneg _) (norm_nonneg _)) (by positivity)
          calc polyL1Norm (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p) /
                ‖(indicialPoly L).eval (ρ₀ + ((k + 1 : ℕ) : ℂ))‖
              ≤ (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order * polyL1Norm p) /
                  ‖(indicialPoly L).eval (ρ₀ + ((k + 1 : ℕ) : ℂ))‖ :=
                div_le_div_of_nonneg_right hlog_norm (norm_nonneg _)
            _ ≤ (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order * polyL1Norm p) /
                  (c₀ * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order) :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (mul_nonneg hA_log_nn hpow_pos.le) (polyL1Norm_nonneg p))
                  (mul_pos hc₀_pos hpow_pos) (hlow (k + 1) hk)
      _ = B_large * polyL1Norm p := by
          simp only [B_large]
          field_simp [hc₀_pos.ne', hpow_pos.ne']
      _ ≤ B * polyL1Norm p := mul_le_mul_of_nonneg_right (le_max_left _ _) (polyL1Norm_nonneg p)
  · have hk_lt : k < K₀ := by omega
    let q := logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j p
    have hq_eq : q = ∑ i ∈ range N, q.coeff i • Polynomial.X ^ i := by
      ext r
      rw [Polynomial.finsetSum_coeff]
      by_cases hr : r < N
      · rw [Finset.sum_eq_single r]
        · simp [Polynomial.coeff_X_pow]
        · intro i _ hir; simp [Polynomial.coeff_X_pow, hir.symm]
        · intro hn; exact absurd (Finset.mem_range.mpr hr) hn
      · rw [hlog_mem r (not_lt.mp hr)]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : r ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [Polynomial.coeff_X_pow, hne]
    let S_k := eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
    have hSk_bound : polyL1Norm (S_k q) ≤
        (∑ i ∈ range N, polyL1Norm (S_k (Polynomial.X ^ i))) * polyL1Norm q := by
      conv_lhs => rw [hq_eq, map_sum]
      calc polyL1Norm (∑ i ∈ range N, S_k (q.coeff i • Polynomial.X ^ i))
          ≤ ∑ i ∈ range N, polyL1Norm (S_k (q.coeff i • Polynomial.X ^ i)) := polyL1Norm_sum_le _ _
        _ = ∑ i ∈ range N, ‖q.coeff i‖ * polyL1Norm (S_k (Polynomial.X ^ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, Polynomial.smul_eq_C_mul, polyL1Norm_C_mul]
        _ ≤ ∑ i ∈ range N, polyL1Norm q * polyL1Norm (S_k (Polynomial.X ^ i)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (norm_coeff_le_polyL1Norm q i) (polyL1Norm_nonneg _)
        _ = (∑ i ∈ range N, polyL1Norm (S_k (Polynomial.X ^ i))) * polyL1Norm q := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hterm_le : (∑ i ∈ range N, polyL1Norm (S_k (Polynomial.X ^ i))) *
        (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order) ≤ B_fin := by
      rw [Finset.sum_mul]
      exact Finset.single_le_sum
        (f := fun k' => ∑ i ∈ range N,
          polyL1Norm (eulerPolyRightInvAux L (ρ₀ + ((k' + 1 : ℕ) : ℂ)) (degBound L ρ₀ k') (Polynomial.X ^ i)) *
            (A_log * (1 + ((k' + 1 : ℕ) : ℝ)) ^ L.order))
        (fun k' _ => Finset.sum_nonneg fun i _ =>
          mul_nonneg (polyL1Norm_nonneg _) (mul_nonneg hA_log_nn (by positivity)))
        (Finset.mem_range.mpr hk_lt)
    calc polyL1Norm (S_k q)
        ≤ (∑ i ∈ range N, polyL1Norm (S_k (Polynomial.X ^ i))) * polyL1Norm q := hSk_bound
      _ ≤ (∑ i ∈ range N, polyL1Norm (S_k (Polynomial.X ^ i))) *
            (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order * polyL1Norm p) :=
          mul_le_mul_of_nonneg_left hlog_norm (Finset.sum_nonneg fun _ _ => polyL1Norm_nonneg _)
      _ = ((∑ i ∈ range N, polyL1Norm (S_k (Polynomial.X ^ i))) *
            (A_log * (1 + ((k + 1 : ℕ) : ℝ)) ^ L.order)) * polyL1Norm p := by ring
      _ ≤ B_fin * polyL1Norm p := mul_le_mul_of_nonneg_right hterm_le (polyL1Norm_nonneg p)
      _ ≤ B * polyL1Norm p := mul_le_mul_of_nonneg_right (le_max_right _ _) (polyL1Norm_nonneg p)

/-! ### Part 2: Wiener-Convergent Banach Space `ℱ^Ω_s` & Convergent Normal Form (`thm:nft0`(a)–(b)) -/

lemma decodeBanach_coeff {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} {s : ℝ}
    (f : CharZeroBanachSpace L ρ₀) (k : ℕ) (i : Fin (L.order + 1)) :
    (decodeBanach L ρ₀ s f k).1.coeff i.1 = (((s : ℂ) ^ k)⁻¹) * f.1.1 (k, i) := by
  change (∑ j : Fin (L.order + 1),
    Polynomial.C ((((s : ℂ) ^ k)⁻¹) * f.1.1 (k, j)) * Polynomial.X ^ j.1).coeff i.1 = _
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ i) hn

lemma polyL1Norm_decodeBanach {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (f : CharZeroBanachSpace L ρ₀) (k : ℕ) :
    polyL1Norm (decodeBanach L ρ₀ s f k).1 * s ^ k = ∑ i : Fin (L.order + 1), ‖f.1.1 (k, i)‖ := by
  have hmem : (decodeBanach L ρ₀ s f k).1 ∈ PolyDegLT ℂ (L.order + 1) :=
    polyDegLT_mono ((degBound_le_order L ρ₀ k).trans (Nat.le_succ _)) (decodeBanach L ρ₀ s f k).2
  rw [polyL1Norm_eq_sum_range hmem, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [decodeBanach_coeff, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  have hne : s ^ k ≠ 0 := (pow_pos hs k).ne'
  field_simp [hne]

lemma norm_banach_eq_tsum_polyL1Norm {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (f : CharZeroBanachSpace L ρ₀) :
    Summable (fun k : ℕ => polyL1Norm (decodeBanach L ρ₀ s f k).1 * s ^ k) ∧
    ‖f‖ = ∑' k : ℕ, polyL1Norm (decodeBanach L ρ₀ s f k).1 * s ^ k := by
  have hnorm : ‖f‖ = ∑' p : ℕ × Fin (L.order + 1), ‖f.1.1 p‖ := norm_lp_one_eq_tsum f.1
  have hsum : Summable (fun p : ℕ × Fin (L.order + 1) => ‖f.1.1 p‖) := summable_norm_lp_one f.1
  have hprod : Summable (fun k : ℕ => polyL1Norm (decodeBanach L ρ₀ s f k).1 * s ^ k) := by
    have hslice : ∀ i : Fin (L.order + 1), Summable (fun k : ℕ => ‖f.1.1 (k, i)‖) := fun i =>
      hsum.comp_injective fun k₁ k₂ h => (Prod.mk.inj h).1
    have hfin := summable_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (L.order + 1)))) => hslice i
    exact hfin.congr fun k => (polyL1Norm_decodeBanach hs f k).symm
  have hfin_sum : ∀ k : ℕ, ∑' i : Fin (L.order + 1), ‖f.1.1 (k, i)‖ =
      polyL1Norm (decodeBanach L ρ₀ s f k).1 * s ^ k := fun k => by
    rw [tsum_fintype, polyL1Norm_decodeBanach hs f k]
  refine ⟨hprod, ?_⟩
  rw [hnorm, hsum.tsum_prod' (fun _ => (hasSum_fintype _).summable)]
  simp_rw [hfin_sum]

/-- Encode any `s`-convergent formal series `g ∈ CharZeroFSpace L ρ₀` into `CharZeroBanachSpace L ρ₀`. -/
def encodeBanach {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (g : CharZeroFSpace L ρ₀) (hg : IsWienerConvergentSeries s g) : CharZeroBanachSpace L ρ₀ :=
  ⟨⟨fun p => (s : ℂ) ^ p.1 * (g p.1).1.coeff p.2.1, by
    change Memℓp (fun p : ℕ × Fin (L.order + 1) => (s : ℂ) ^ p.1 * (g p.1).1.coeff p.2.1) 1
    refine (memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)).mpr ?_
    have hnorm : ∀ p : ℕ × Fin (L.order + 1),
        ‖(s : ℂ) ^ p.1 * (g p.1).1.coeff p.2.1‖ ^ (1 : ℝ) = s ^ p.1 * ‖(g p.1).1.coeff p.2.1‖ := by
      intro p
      rw [Real.rpow_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    simp only [ENNReal.toReal_one, hnorm]
    have hslice : ∀ i : Fin (L.order + 1),
        Summable (fun p : ℕ × Fin (L.order + 1) => if p.2 = i then s ^ p.1 * ‖(g p.1).1.coeff i.1‖ else 0) := by
      intro i
      have h1d : Summable (fun k : ℕ => s ^ k * ‖(g k).1.coeff i.1‖) :=
        Summable.of_nonneg_of_le
          (fun k => mul_nonneg (pow_nonneg hs.le k) (norm_nonneg _))
          (fun k => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_coeff_le_polyL1Norm (g k).1 i.1) (pow_nonneg hs.le k))
          hg
      have hinj : Function.Injective (fun k : ℕ => (k, i)) := fun _ _ h => (Prod.mk.inj h).1
      have hhas : HasSum (fun p : ℕ × Fin (L.order + 1) => if p.2 = i then s ^ p.1 * ‖(g p.1).1.coeff i.1‖ else 0)
          (∑' k : ℕ, s ^ k * ‖(g k).1.coeff i.1‖) := by
        rw [← hinj.hasSum_iff]
        · simpa [Function.comp_def] using h1d.hasSum
        · intro p hp
          have hne : p.2 ≠ i := fun heq => hp ⟨p.1, Prod.ext rfl heq.symm⟩
          simp [hne]
      exact hhas.summable
    have htot := summable_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (L.order + 1)))) => hslice i
    refine htot.congr fun p => ?_
    simp⟩,
   fun k i hi => by
    change (s : ℂ) ^ k * (g k).1.coeff i.1 = 0
    rw [(g k).2 i.1 hi, mul_zero]⟩

lemma decodeBanach_encodeBanach {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (g : CharZeroFSpace L ρ₀) (hg : IsWienerConvergentSeries s g) :
    decodeBanach L ρ₀ s (encodeBanach hs g hg) = g := by
  funext k
  apply Subtype.ext
  ext r
  by_cases hr : r < L.order + 1
  · let i : Fin (L.order + 1) := ⟨r, hr⟩
    have hc := decodeBanach_coeff (s := s) (encodeBanach hs g hg) k i
    change (decodeBanach L ρ₀ s (encodeBanach hs g hg) k).1.coeff i.1 = (g k).1.coeff i.1
    rw [hc]
    change (((s : ℂ) ^ k)⁻¹) * ((s : ℂ) ^ k * (g k).1.coeff i.1) = (g k).1.coeff i.1
    have hne : ((s : ℂ) ^ k) ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs.ne')
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · have h1 : (decodeBanach L ρ₀ s (encodeBanach hs g hg) k).1.coeff r = 0 :=
      (decodeBanach L ρ₀ s (encodeBanach hs g hg) k).2 r
        (le_trans ((degBound_le_order L ρ₀ k).trans (Nat.le_succ _)) (not_lt.mp hr))
    have h2 : (g k).1.coeff r = 0 :=
      (g k).2 r (le_trans ((degBound_le_order L ρ₀ k).trans (Nat.le_succ _)) (not_lt.mp hr))
    rw [h1, h2]

lemma decodeBanach_injective {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ} {s : ℝ} (hs : 0 < s) :
    Function.Injective (decodeBanach L ρ₀ s) := by
  intro f₁ f₂ h
  apply Subtype.ext
  apply Subtype.ext
  funext ⟨k, i⟩
  have hc := congrArg (fun g : CharZeroFSpace L ρ₀ => (g k).1.coeff i.1) h
  rw [decodeBanach_coeff, decodeBanach_coeff] at hc
  have hne : (((s : ℂ) ^ k)⁻¹) ≠ 0 :=
    inv_ne_zero (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs.ne'))
  exact mul_left_cancel₀ hne hc

/-- Helper: existence of radius `0 < s ≤ r` and contraction constant `0 ≤ C < 1` such that
`S₀ ∘ T` preserves `s`-Wiener convergence and has operator norm `≤ C` on `CharZeroBanachSpace L ρ₀`. -/
private lemma ST_formal_wiener_contraction {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ (s C : ℝ), 0 < s ∧ s ≤ r ∧ 0 ≤ C ∧ C < 1 ∧
      ∀ f : CharZeroBanachSpace L ρ₀,
        let ST_formal := (charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀)
        IsWienerConvergentSeries s (ST_formal (decodeBanach L ρ₀ s f)) ∧
        (∑' n : ℕ, polyL1Norm (ST_formal (decodeBanach L ρ₀ s f) n).1 * s ^ n) ≤ C * ‖f‖ := by
  obtain ⟨hr_pos, hsum_L⟩ := hconv
  obtain ⟨B, hB_nn, hB⟩ := uniform_ST_step_bound hreg ρ₀
  -- Total Wiener tail mass `M = ∑_{j=0}^{L.order} ∑' m, ‖L.coeff m j‖ * r^m`
  let M : ℝ := ∑ j ∈ range (L.order + 1), ∑' m : ℕ, ‖L.coeff m j‖ * r ^ m
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le m)
  let s : ℝ := min r (r / (2 * (B * M + 1)))
  have hs_pos : 0 < s := lt_min hr_pos (div_pos hr_pos (by nlinarith [mul_nonneg hB_nn hM_nn]))
  have hs_le_r : s ≤ r := min_le_left _ _
  let C : ℝ := B * (s / r) * M
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg hB_nn (div_nonneg hs_pos.le hr_pos.le)) hM_nn
  have hC_lt_one : C < 1 := by
    have hs_le : s ≤ r / (2 * (B * M + 1)) := min_le_right _ _
    have hdiv : s / r ≤ 1 / (2 * (B * M + 1)) := by
      rw [div_le_div_iff₀ hr_pos (by nlinarith [mul_nonneg hB_nn hM_nn])]
      have h1 := (le_div_iff₀ (by nlinarith [mul_nonneg hB_nn hM_nn] : 0 < 2 * (B * M + 1))).mp hs_le
      linarith
    have hBM : 0 ≤ B * M := mul_nonneg hB_nn hM_nn
    calc C = (B * M) * (s / r) := by ring
      _ ≤ (B * M) * (1 / (2 * (B * M + 1))) := mul_le_mul_of_nonneg_left hdiv hBM
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
  -- Tail mass at radius `s`: `∑' m : ℕ, (if m = 0 then 0 else (∑ j ≤ n, ‖c_{m,j}‖) * s^m) ≤ (s/r) * M`
  let tailWeight : ℕ → ℝ := fun m =>
    if m = 0 then 0 else (∑ j ∈ range (L.order + 1), ‖L.coeff m j‖) * s ^ m
  have htail_nn : ∀ m, 0 ≤ tailWeight m := fun m => by
    unfold tailWeight; split_ifs
    · exact le_refl 0
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hs_pos.le m)
  have htail_le : ∀ m : ℕ,
      tailWeight m ≤ (s / r) * (∑ j ∈ range (L.order + 1), ‖L.coeff m j‖ * r ^ m) := by
    intro m
    unfold tailWeight
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      exact mul_nonneg (div_nonneg hs_pos.le hr_pos.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _))
    · simp only [hm, ↓reduceIte]
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hpow_le : s ^ m ≤ (s / r) * r ^ m := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
        rw [pow_succ, pow_succ]
        have h1 : s ^ m' ≤ r ^ m' := pow_le_pow_left₀ hs_pos.le hs_le_r m'
        have h2 : s ^ m' * s ≤ r ^ m' * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
        have h3 : (s / r) * (r ^ m' * r) = r ^ m' * s := by field_simp [hr_pos.ne']
        linarith
      rw [← Finset.sum_mul, mul_comm (s / r), mul_assoc, mul_comm (r ^ m)]
      exact mul_le_mul_of_nonneg_left hpow_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hsum_L_all : Summable (fun m : ℕ => ∑ j ∈ range (L.order + 1), ‖L.coeff m j‖ * r ^ m) :=
    summable_sum fun j hj => hsum_L j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have htail_sum : Summable tailWeight :=
    Summable.of_nonneg_of_le htail_nn htail_le (hsum_L_all.mul_left (s / r))
  have htail_tsum_le : (∑' m : ℕ, tailWeight m) ≤ (s / r) * M := by
    calc ∑' m : ℕ, tailWeight m
        ≤ ∑' m : ℕ, (s / r) * (∑ j ∈ range (L.order + 1), ‖L.coeff m j‖ * r ^ m) :=
          htail_sum.tsum_le_tsum htail_le (hsum_L_all.mul_left (s / r))
      _ = (s / r) * ∑' m : ℕ, ∑ j ∈ range (L.order + 1), ‖L.coeff m j‖ * r ^ m := tsum_mul_left
      _ = (s / r) * M := by
          congr 1
          exact Summable.tsum_finsetSum fun j hj => hsum_L j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  -- Core estimate: for every `f : CharZeroBanachSpace L ρ₀`, `S₀ (T (decode f))` is `s`-convergent
  -- with Wiener `s`-norm `≤ C * ‖f‖`!
  let ST_formal : CharZeroFSpace L ρ₀ →ₗ[ℂ] CharZeroFSpace L ρ₀ :=
    (charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀)
  have hST_bound : ∀ f : CharZeroBanachSpace L ρ₀,
      IsWienerConvergentSeries s (ST_formal (decodeBanach L ρ₀ s f)) ∧
      (∑' n : ℕ, polyL1Norm (ST_formal (decodeBanach L ρ₀ s f) n).1 * s ^ n) ≤ C * ‖f‖ := by
    intro f
    let g := decodeBanach L ρ₀ s f
    have ⟨hg_sum, hfnorm⟩ := norm_banach_eq_tsum_polyL1Norm hs_pos f
    let rowNorm : ℕ → ℝ := fun k => polyL1Norm (g k).1 * s ^ k
    -- Bound degree-`n` term by Cauchy convolution `B * ∑_{m=0}^n tailWeight m * rowNorm (n - m)`
    have hdeg_le : ∀ n : ℕ,
        polyL1Norm (ST_formal g n).1 * s ^ n ≤
          B * ∑ m ∈ range (n + 1), tailWeight m * rowNorm (n - m) := by
      intro n
      cases n with
      | zero =>
        change polyL1Norm (0 : ℂ[X]) * s ^ 0 ≤ _
        rw [polyL1Norm_zero, zero_mul]
        exact mul_nonneg hB_nn (Finset.sum_nonneg fun m _ =>
          mul_nonneg (htail_nn m) (mul_nonneg (polyL1Norm_nonneg _) (pow_nonneg hs_pos.le _)))
      | succ k =>
        have hST_eq : (ST_formal g (k + 1)).1 =
            ∑ m ∈ range (k + 2), ∑ j ∈ range (L.order + 1),
              if m = 0 then 0 else
                Polynomial.C (-L.coeff m j) *
                  eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
                    (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1) := by
          change eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
            (∑ m ∈ range (k + 2), ∑ j ∈ range (L.order + 1),
              Polynomial.C (L.tail.coeff m j) *
                logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hm0 : m = 0
          · simp [ShiftZeroDiffOp.tail, hm0]
          · simp only [ShiftZeroDiffOp.tail, hm0, ↓reduceIte]
            have hsmul : Polynomial.C (-L.coeff m j) *
                logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1 =
                (-L.coeff m j) • logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1 :=
              (Polynomial.smul_eq_C_mul (-L.coeff m j)).symm
            rw [hsmul, map_smul, Polynomial.smul_eq_C_mul]
        rw [hST_eq]
        calc polyL1Norm (∑ m ∈ range (k + 2), ∑ j ∈ range (L.order + 1),
              if m = 0 then 0 else
                Polynomial.C (-L.coeff m j) *
                  eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
                    (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1)) * s ^ (k + 1)
            ≤ (∑ m ∈ range (k + 2), ∑ j ∈ range (L.order + 1),
                polyL1Norm (if m = 0 then 0 else
                  Polynomial.C (-L.coeff m j) *
                    eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
                      (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1))) * s ^ (k + 1) :=
              mul_le_mul_of_nonneg_right
                ((polyL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => polyL1Norm_sum_le _ _))
                (pow_nonneg hs_pos.le _)
          _ = ∑ m ∈ range (k + 2), (∑ j ∈ range (L.order + 1),
                polyL1Norm (if m = 0 then 0 else
                  Polynomial.C (-L.coeff m j) *
                    eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
                      (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1))) * s ^ (k + 1) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ m ∈ range (k + 2), B * (tailWeight m * rowNorm (k + 1 - m)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmk : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              by_cases hm0 : m = 0
              · simp [hm0, polyL1Norm_zero, tailWeight]
              · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
                have hpow_split : s ^ (k + 1) = s ^ m * s ^ (k + 1 - m) := by
                  rw [← pow_add, Nat.add_sub_of_le hmk]
                have hg_mem : (g (k + 1 - m)).1 ∈ PolyDegLT ℂ (L.order + 1) :=
                  polyDegLT_mono ((degBound_le_order L ρ₀ _).trans (Nat.le_succ _)) (g (k + 1 - m)).2
                calc (∑ j ∈ range (L.order + 1),
                      polyL1Norm (if m = 0 then 0 else
                        Polynomial.C (-L.coeff m j) *
                          eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : ℂ)) (degBound L ρ₀ k)
                            (logDerivIter (ρ₀ + ((k + 1 - m : ℕ) : ℂ)) j (g (k + 1 - m)).1))) * s ^ (k + 1)
                    ≤ (∑ j ∈ range (L.order + 1),
                        ‖L.coeff m j‖ * (B * polyL1Norm (g (k + 1 - m)).1)) * s ^ (k + 1) := by
                      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j hj => ?_) (pow_nonneg hs_pos.le _)
                      have hjle : j ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                      simp only [hm0, ↓reduceIte, polyL1Norm_C_mul, norm_neg]
                      exact mul_le_mul_of_nonneg_left (hB k m j hm1 hmk hjle _ hg_mem) (norm_nonneg _)
                  _ = B * (tailWeight m * rowNorm (k + 1 - m)) := by
                      simp only [tailWeight, hm0, ↓reduceIte, rowNorm, ← Finset.sum_mul, hpow_split]
                      ring
          _ = B * ∑ m ∈ range (k + 2), tailWeight m * rowNorm (k + 1 - m) :=
              (Finset.mul_sum _ _ _).symm
    -- Cauchy product of two nonnegative summable series!
    have hprod_sum : Summable (fun p : ℕ × ℕ => tailWeight p.1 * rowNorm p.2) :=
      Summable.mul_of_nonneg htail_sum hg_sum htail_nn
        (fun k => mul_nonneg (polyL1Norm_nonneg _) (pow_nonneg hs_pos.le k))
    have hcauchy_sum : Summable (fun n : ℕ => ∑ m ∈ range (n + 1), tailWeight m * rowNorm (n - m)) := by
      have h := summable_sum_mul_antidiagonal_of_summable_mul hprod_sum
      refine h.congr fun n => ?_
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => tailWeight a * rowNorm b) n
    have hcauchy_tsum_le : (∑' n : ℕ, ∑ m ∈ range (n + 1), tailWeight m * rowNorm (n - m)) ≤
        (∑' m : ℕ, tailWeight m) * (∑' k : ℕ, rowNorm k) := by
      refine le_of_tendsto hcauchy_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
      have hrow_nn : ∀ k : ℕ, 0 ≤ rowNorm k := fun k =>
        mul_nonneg (polyL1Norm_nonneg _) (pow_nonneg hs_pos.le k)
      have hfin_le : (∑ n ∈ range N, ∑ m ∈ range (n + 1), tailWeight m * rowNorm (n - m)) ≤
          (∑ m ∈ range N, tailWeight m) * (∑ k ∈ range N, rowNorm k) := by
        rw [Finset.sum_mul_sum, Finset.sum_sigma']
        let φ : (Σ n : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
        have hinj : Set.InjOn φ ((range N).sigma fun n => range (n + 1)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2)
          have h2 : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2)
          have hm : p₁.2 = p₂.2 := (Prod.mk.inj heq).1
          have hd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := (Prod.mk.inj heq).2
          have hn : p₁.1 = p₂.1 := by omega
          exact Sigma.ext hn (heq_of_eq hm)
        have himg : ((range N).sigma fun n => range (n + 1)).image φ ⊆ range N ×ˢ range N := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          have hp1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
          have hp2 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
          dsimp only [φ]
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        have heq_img : (∑ p ∈ (range N).sigma (fun n => range (n + 1)), tailWeight p.2 * rowNorm (p.1 - p.2)) =
            ∑ q ∈ ((range N).sigma fun n => range (n + 1)).image φ, tailWeight q.1 * rowNorm q.2 :=
          (Finset.sum_image (f := fun q : ℕ × ℕ => tailWeight q.1 * rowNorm q.2) hinj).symm
        rw [heq_img, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg himg fun q _ _ =>
          mul_nonneg (htail_nn q.1) (hrow_nn q.2)
      exact hfin_le.trans (mul_le_mul
        (htail_sum.sum_le_tsum (range N) fun _ _ => htail_nn _)
        (hg_sum.sum_le_tsum (range N) fun _ _ => hrow_nn _)
        (Finset.sum_nonneg fun _ _ => hrow_nn _)
        (tsum_nonneg htail_nn))
    have hconv_ST : IsWienerConvergentSeries s (ST_formal g) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (polyL1Norm_nonneg _) (pow_nonneg hs_pos.le n))
        hdeg_le (hcauchy_sum.mul_left B)
    refine ⟨hconv_ST, ?_⟩
    calc ∑' n : ℕ, polyL1Norm (ST_formal g n).1 * s ^ n
        ≤ ∑' n : ℕ, B * ∑ m ∈ range (n + 1), tailWeight m * rowNorm (n - m) :=
          hconv_ST.tsum_le_tsum hdeg_le (hcauchy_sum.mul_left B)
      _ = B * ∑' n : ℕ, ∑ m ∈ range (n + 1), tailWeight m * rowNorm (n - m) := tsum_mul_left
      _ ≤ B * ((∑' m : ℕ, tailWeight m) * (∑' k : ℕ, rowNorm k)) :=
          mul_le_mul_of_nonneg_left hcauchy_tsum_le hB_nn
      _ ≤ B * (((s / r) * M) * ‖f‖) := by
          rw [← hfnorm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right htail_tsum_le (norm_nonneg f)) hB_nn
      _ = C * ‖f‖ := by simp only [C]; ring
  exact ⟨s, C, hs_pos, hs_le_r, hC_nn, hC_lt_one, hST_bound⟩

/-- **`arXiv:2307.01712`, Theorem `thm:nft0`(a)–(b) (Convergent Normal Form Theorem over `ℂ`)**:
for ANY regular singular `L : ShiftZeroDiffOp ℂ` with Wiener-convergent power series coefficients
at radius `r > 0` and ANY base exponent `ρ₀ ∈ ℂ` (arbitrary multiplicities and resonances),
there exists a positive radius `0 < s ≤ r` and contraction constant `0 ≤ C < 1` such that:
1. `Φ = S₀ ∘ T` restricts to a bounded contraction `Φ_s : ℱ^Ω_s →L[ℂ] ℱ^Ω_s` with `‖Φ_s f‖ ≤ C * ‖f‖`.
2. `u_s = Id - Φ_s` and `v_s = ∑' m, Φ_s^[m]` are mutually inverse bounded linear automorphisms
   of the Banach space `ℱ^Ω_s` (`CharZeroBanachSpace L ρ₀`).
3. `u_s` and `v_s` coincide coefficient-by-coefficient with `charZeroNormalFormU` and
   `charZeroNormalFormV`, and transform `L` into `L₀`: `L (v_s f) = L₀ f` for all `f ∈ ℱ^Ω_s`.
4. In particular, `charZeroNormalFormV L ρ₀` preserves Wiener `s`-convergence of series! -/
theorem convergent_normal_form_charZero {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ (s C : ℝ), 0 < s ∧ s ≤ r ∧ 0 ≤ C ∧ C < 1 ∧
      ∃ (u_s v_s : CharZeroBanachSpace L ρ₀ →L[ℂ] CharZeroBanachSpace L ρ₀),
        (∀ f, u_s (v_s f) = f) ∧
        (∀ f, v_s (u_s f) = f) ∧
        (∀ f, decodeBanach L ρ₀ s (u_s f) = charZeroNormalFormU L ρ₀ (decodeBanach L ρ₀ s f)) ∧
        (∀ f, decodeBanach L ρ₀ s (v_s f) = charZeroNormalFormV L ρ₀ (decodeBanach L ρ₀ s f)) ∧
        (∀ f, applyOpOnF L L ρ₀ (decodeBanach L ρ₀ s (v_s f)) =
          applyOpOnF L L.initialForm ρ₀ (decodeBanach L ρ₀ s f)) ∧
        (∀ g : CharZeroFSpace L ρ₀, IsWienerConvergentSeries s g →
          IsWienerConvergentSeries s (charZeroNormalFormV L ρ₀ g)) := by
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  obtain ⟨s, C, hs_pos, hs_le_r, hC_nn, hC_lt_one, hST_bound⟩ :=
    ST_formal_wiener_contraction hreg hconv ρ₀
  let ST_formal : CharZeroFSpace L ρ₀ →ₗ[ℂ] CharZeroFSpace L ρ₀ :=
    (charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀)
  -- Define `Φ_s : CharZeroBanachSpace L ρ₀ →ₗ[ℂ] CharZeroBanachSpace L ρ₀` and apply `perturbation_lemma_banach`!
  let Φ_lin : CharZeroBanachSpace L ρ₀ →ₗ[ℂ] CharZeroBanachSpace L ρ₀ :=
    { toFun := fun f => encodeBanach hs_pos (ST_formal (decodeBanach L ρ₀ s f)) (hST_bound f).1
      map_add' := fun f₁ f₂ => decodeBanach_injective hs_pos (by
        rw [decodeBanach_encodeBanach, map_add, map_add, map_add,
          decodeBanach_encodeBanach, decodeBanach_encodeBanach])
      map_smul' := fun c f => decodeBanach_injective hs_pos (by
        rw [decodeBanach_encodeBanach, RingHom.id_apply, map_smul, map_smul, map_smul,
          decodeBanach_encodeBanach]) }
  have hΦ_decode : ∀ f, decodeBanach L ρ₀ s (Φ_lin f) = ST_formal (decodeBanach L ρ₀ s f) :=
    fun f => decodeBanach_encodeBanach hs_pos _ (hST_bound f).1
  have hΦ_bound : ∀ f, ‖Φ_lin f‖ ≤ C * ‖f‖ := fun f => by
    rw [(norm_banach_eq_tsum_polyL1Norm hs_pos (Φ_lin f)).2, hΦ_decode f]
    exact (hST_bound f).2
  let Φ_clm : CharZeroBanachSpace L ρ₀ →L[ℂ] CharZeroBanachSpace L ρ₀ :=
    LinearMap.mkContinuous Φ_lin C hΦ_bound
  let u_s : CharZeroBanachSpace L ρ₀ →L[ℂ] CharZeroBanachSpace L ρ₀ :=
    ContinuousLinearMap.id ℂ _ - Φ_clm
  let v_s : CharZeroBanachSpace L ρ₀ →L[ℂ] CharZeroBanachSpace L ρ₀ :=
    banachNeumannInv Φ_clm hC_nn hC_lt_one hΦ_bound
  have huv : ∀ f, u_s (v_s f) = f :=
    id_sub_comp_banachNeumannInv Φ_clm hC_nn hC_lt_one hΦ_bound
  have hvu : ∀ f, v_s (u_s f) = f :=
    banachNeumannInv_comp_id_sub Φ_clm hC_nn hC_lt_one hΦ_bound
  have hu_dec : ∀ f, decodeBanach L ρ₀ s (u_s f) = charZeroNormalFormU L ρ₀ (decodeBanach L ρ₀ s f) := by
    intro f
    have hu_eq : u_s f = f - Φ_lin f := rfl
    rw [hu_eq, map_sub, hΦ_decode]
    rfl
  have hnft := normal_form_theorem_charZero_formal hχ ρ₀
  have hv_dec : ∀ f, decodeBanach L ρ₀ s (v_s f) = charZeroNormalFormV L ρ₀ (decodeBanach L ρ₀ s f) := by
    intro f
    have hu_v : charZeroNormalFormU L ρ₀ (decodeBanach L ρ₀ s (v_s f)) = decodeBanach L ρ₀ s f := by
      rw [← hu_dec (v_s f), huv f]
    rw [← hu_v, hnft.2.1]
  have hLv : ∀ f, applyOpOnF L L ρ₀ (decodeBanach L ρ₀ s (v_s f)) =
      applyOpOnF L L.initialForm ρ₀ (decodeBanach L ρ₀ s f) := by
    intro f
    rw [hv_dec f]
    exact hnft.2.2.2.1 (decodeBanach L ρ₀ s f)
  refine ⟨s, C, hs_pos, hs_le_r, hC_nn, hC_lt_one, u_s, v_s, huv, hvu, hu_dec, hv_dec, hLv, fun g hg => ?_⟩
  let f := encodeBanach hs_pos g hg
  have hdec_f : decodeBanach L ρ₀ s f = g := decodeBanach_encodeBanach hs_pos g hg
  rw [← hdec_f, ← hv_dec f]
  exact (norm_banach_eq_tsum_polyL1Norm hs_pos (v_s f)).1

/-- **`arXiv:2307.01712`, Theorem `thm:sol0` (Analytic Convergence of Fuchs–Frobenius Solutions)**:
for ANY regular singular `L : ShiftZeroDiffOp ℂ` with Wiener-convergent power series coefficients
at radius `r > 0` and ANY base exponent `ρ₀ ∈ ℂ`, there exists `0 < s ≤ r` such that EVERY
Fuchs–Frobenius basis solution `y_{k, i} = fuchsFrobeniusSol L ρ₀ idx` is analytically convergent
on the disc of radius `s` (`∑' n, polyL1Norm (y_{k, i} n) * s^n < ∞`). -/
theorem fuchs_frobenius_solutions_convergent_charZero {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      ∀ idx : EulerSolIdx L ρ₀,
        IsWienerConvergentSeries s (fuchsFrobeniusSol L ρ₀ idx) := by
  obtain ⟨s, C, hs_pos, hs_le, _, _, _, _, _, _, _, _, _, hpres⟩ :=
    convergent_normal_form_charZero hreg hconv ρ₀
  refine ⟨s, hs_pos, hs_le, fun idx => hpres (eulerBasisElem L ρ₀ idx) ?_⟩
  -- `eulerBasisElem L ρ₀ idx` is supported at a single degree `idx.1.1`, hence trivially summable!
  refine summable_of_ne_finset_zero (s := {idx.1.1}) fun n hn => ?_
  have hne : n ≠ idx.1.1 := Finset.notMem_singleton.mp hn
  simp [eulerBasisElem, hne, polyL1Norm_zero]

end FuchsArbitraryChar
end
