module

public import FuchsArbitraryChar.CoreDefs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic-Zero Formal Logarithmic Series & Operator Definitions (`arXiv:2307.01712`, Section 2)

Pure, theorem-free definitions shared verbatim between `Challenge.lean`, `Solution.lean`, and the
`FuchsArbitraryChar` library for formal characteristic-zero differential operators on logarithmic
series `x^{ρ₀} K[z]⟦x⟧` and pure power series `x^{ρ₀} K⟦x⟧`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-- Formal logarithmic power series `x^{ρ₀} ∑_{k ≥ 0} f_k(z) x^k`, represented as `ℕ → K[X]`. -/
abbrev LogSeries (K : Type*) [CommRing K] := ℕ → K[X]

/-- One step of `x ∂` at exponent `a`: `(x ∂)(x^a p(z)) = x^a (a p(z) + p'(z))`. -/
def logDerivStep {K : Type*} [CommRing K] (a : K) : K[X] →ₗ[K] K[X] where
  toFun p := Polynomial.C a * p + Polynomial.derivative p
  map_add' p q := by simp [mul_add]; abel
  map_smul' c p := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add]
    ring

/-- Iterated differentiation `x^j ∂^j` at exponent `a`:
`∂^j (x^a p(z)) = x^{a - j} (logDerivIter a j p)(z)`. -/
def logDerivIter {K : Type*} [CommRing K] (a : K) : ℕ → K[X] →ₗ[K] K[X]
  | 0 => LinearMap.id
  | j + 1 => (logDerivStep (a - (j : K))).comp (logDerivIter a j)

lemma logDerivIter_zero {K : Type*} [CommRing K] (a : K) (p : K[X]) :
    logDerivIter a 0 p = p := rfl

lemma logDerivIter_succ {K : Type*} [CommRing K] (a : K) (j : ℕ) (p : K[X]) :
    logDerivIter a (j + 1) p =
      Polynomial.C (a - (j : K)) * logDerivIter a j p + Polynomial.derivative (logDerivIter a j p) := rfl

/-- Euler action on `K[z]` at exponent `a`:
`eulerPolyOp L a p = ∑_{l=0}^{L.order} χ_L^{[l]}(a) · p^{(l)}`. -/
def eulerPolyOp {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (a : K) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ l ∈ range (L.order + 1),
    Polynomial.C ((hasseDeriv l (indicialPoly L)).eval a) * (Polynomial.derivative^[l] p)
  map_add' p q := by
    have hiter : ∀ l : ℕ, Polynomial.derivative^[l] (p + q) =
        Polynomial.derivative^[l] p + Polynomial.derivative^[l] q := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    simp only [hiter, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    have hiter : ∀ l : ℕ, Polynomial.derivative^[l] (c • p) = c • Polynomial.derivative^[l] p := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    simp only [RingHom.id_apply, hiter]
    simp only [Polynomial.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring

/-- Action of a shift-zero operator `L` on `LogSeries K` at base exponent `ρ₀`. -/
def applyOp {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    LogSeries K →ₗ[K] LogSeries K where
  toFun f n := ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1),
    Polynomial.C (L.coeff m j) * logDerivIter (ρ₀ + ((n - m : ℕ) : K)) j (f (n - m))
  map_add' f g := by
    funext n
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
    simp only [Polynomial.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

/-- Submodule of `K[z]` consisting of polynomials of degree `< d` (with `0` for `d = 0`). -/
def PolyDegLT (K : Type*) [CommRing K] (d : ℕ) : Submodule K K[X] where
  carrier := {p : K[X] | ∀ i ≥ d, p.coeff i = 0}
  add_mem' {p q} hp hq i hi := by rw [Polynomial.coeff_add, hp i hi, hq i hi, add_zero]
  zero_mem' i _ := Polynomial.coeff_zero i
  smul_mem' c p hp i hi := by rw [Polynomial.coeff_smul, hp i hi, smul_zero]

lemma mem_polyDegLT {K : Type*} [CommRing K] {d : ℕ} {p : K[X]} :
    p ∈ PolyDegLT K d ↔ ∀ i ≥ d, p.coeff i = 0 := Iff.rfl

lemma polyDegLT_mono {K : Type*} [CommRing K] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    PolyDegLT K d₁ ≤ PolyDegLT K d₂ :=
  fun _ hp i hi => hp i (le_trans h hi)

lemma polyDegLT_zero {K : Type*} [CommRing K] {p : K[X]} :
    p ∈ PolyDegLT K 0 ↔ p = 0 := by
  constructor
  · intro hp; ext i; exact hp i (Nat.zero_le i)
  · rintro rfl; exact (PolyDegLT K 0).zero_mem

lemma C_mul_X_pow_mem_polyDegLT {K : Type*} [CommRing K] (c : K) {i d : ℕ} (h : i < d) :
    Polynomial.C c * Polynomial.X ^ i ∈ PolyDegLT K d := by
  intro j hj
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : j ≠ i := by omega
  simp [hne]

lemma iterate_derivative_mem_polyDegLT {K : Type*} [CommRing K] {d l : ℕ} {p : K[X]}
    (hp : p ∈ PolyDegLT K d) :
    Polynomial.derivative^[l] p ∈ PolyDegLT K (d - l) := by
  intro i hi
  rw [Polynomial.coeff_iterate_derivative, hp (i + l) (by omega), smul_zero]

lemma iterate_derivative_eq_zero_of_mem_polyDegLT {K : Type*} [CommRing K] {d l : ℕ} {p : K[X]}
    (hp : p ∈ PolyDegLT K d) (h : d ≤ l) :
    Polynomial.derivative^[l] p = 0 :=
  polyDegLT_zero.mp (polyDegLT_mono (by omega : d - l ≤ 0) (iterate_derivative_mem_polyDegLT hp))

lemma logDerivIter_mem_polyDegLT {K : Type*} [CommRing K] (a : K) (j d : ℕ) {p : K[X]}
    (hp : p ∈ PolyDegLT K d) :
    logDerivIter a j p ∈ PolyDegLT K d := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    rw [logDerivIter_succ]
    refine Submodule.add_mem _ ?_ ?_
    · simpa [Polynomial.smul_eq_C_mul] using (PolyDegLT K d).smul_mem (a - (j : K)) ih
    · exact polyDegLT_mono (Nat.sub_le d 1) (iterate_derivative_mem_polyDegLT (l := 1) ih)

/-- Resonant logarithmic degree bound at `x`-degree `k` above base exponent `ρ₀`:
`degBound L ρ₀ k = ∑_{r=0}^k mult(χ_L, ρ₀ + r)`. -/
def degBound {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) (k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ₀ + (r : K))

lemma degBound_zero {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    degBound L ρ₀ 0 = (indicialPoly L).rootMultiplicity ρ₀ := by
  simp [degBound]

lemma degBound_succ {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) (k : ℕ) :
    degBound L ρ₀ (k + 1) =
      degBound L ρ₀ k + (indicialPoly L).rootMultiplicity (ρ₀ + ((k + 1 : ℕ) : K)) := by
  simp [degBound, Finset.sum_range_succ]

lemma degBound_mono {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : degBound L ρ₀ k₁ ≤ degBound L ρ₀ k₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- The formal resonant function space `ℱ^Ω = ∏_{k ≥ 0} PolyDegLT K (degBound L ρ₀ k)`. -/
abbrev CharZeroFSpace {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :=
  ∀ k : ℕ, PolyDegLT K (degBound L ρ₀ k)

/-- Inclusion of `CharZeroFSpace L ρ₀` into `LogSeries K`. -/
def charZeroFSpaceVal {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    CharZeroFSpace L ρ₀ →ₗ[K] LogSeries K where
  toFun f k := (f k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma charZeroFSpaceVal_injective {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    Function.Injective (charZeroFSpaceVal L ρ₀) := by
  intro f g h
  funext k
  exact Subtype.ext (congrFun h k)

/-- Induced action of any shift-zero operator `M` (same order) on `CharZeroFSpace L ρ₀`. -/
def applyOpOnF {K : Type*} [Field K] (L M : ShiftZeroDiffOp K) (ρ₀ : K) :
    CharZeroFSpace L ρ₀ →ₗ[K] CharZeroFSpace L ρ₀ where
  toFun f n :=
    ⟨applyOp M ρ₀ (charZeroFSpaceVal L ρ₀ f) n, by
      simp only [applyOp, charZeroFSpaceVal, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun m hm => Submodule.sum_mem _ fun j _ => ?_
      have h1 : (f (n - m)).1 ∈ PolyDegLT K (degBound L ρ₀ n) :=
        polyDegLT_mono (degBound_mono L ρ₀ (Nat.sub_le n m)) (f (n - m)).2
      have h2 := logDerivIter_mem_polyDegLT (ρ₀ + ((n - m : ℕ) : K)) j (degBound L ρ₀ n) h1
      have h3 := (PolyDegLT K (degBound L ρ₀ n)).smul_mem (M.coeff m j) h2
      simpa [Polynomial.smul_eq_C_mul] using h3⟩
  map_add' f g := by
    funext n
    exact Subtype.ext (congrFun (map_add (applyOp M ρ₀)
      (charZeroFSpaceVal L ρ₀ f) (charZeroFSpaceVal L ρ₀ g)) n)
  map_smul' c f := by
    funext n
    exact Subtype.ext (congrFun (map_smul (applyOp M ρ₀) c (charZeroFSpaceVal L ρ₀ f)) n)

/-- Index type for the canonical Euler solutions `x^{ρ₀ + k} z^i` in `CharZeroFSpace L ρ₀`:
pairs `(k, i)` with `i < mult(χ_L, ρ₀ + k)`. -/
abbrev EulerSolIdx {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) : Type :=
  {p : ℕ × ℕ // p.2 < (indicialPoly L).rootMultiplicity (ρ₀ + (p.1 : K))}

/-- Pure power series `x^{ρ₀} ∑_{k ≥ 0} a_k x^k` (no logarithms `z`). -/
def embedPureSeries {K : Type*} [Field K] (a : ℕ → K) : LogSeries K :=
  fun k => Polynomial.C (a k)

/-- Action of `L` on pure power series `x^{ρ₀} K⟦x⟧` (without logarithms):
`(applyOpPure L ρ₀ a) n = ∑_{m=0}^n ∑_{j=0}^{L.order} c_{m,j} (ρ₀ + n - m)^{\underline j} a_{n - m}`. -/
def applyOpPure {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a n := ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1),
    L.coeff m j * (fallingPoly K j).eval (ρ₀ + ((n - m : ℕ) : K)) * a (n - m)
  map_add' a b := by
    funext n
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

end FuchsArbitraryChar
end
