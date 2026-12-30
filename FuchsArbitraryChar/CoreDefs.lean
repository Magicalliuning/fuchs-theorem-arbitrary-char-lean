module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Core Pure Definitions (`arXiv:2307.01712`)

Pure, theorem-free definitions shared verbatim between `Challenge.lean`, `Solution.lean`, and the
`FuchsArbitraryChar` library:
- Graded order-increasing / order-non-decreasing linear operators (`StrictlyOrderIncreasing`,
  `OrderNonDecreasing`),
- Shift-zero linear differential operators (`ShiftZeroDiffOp`, `.initialForm`, `.tail`,
  `.IsRegularSingular`, `.map`, `expDiffOp`),
- Falling factorial polynomials `fallingPoly`, indicial polynomial `indicialPoly`, and divided
  (Hasse) derivatives `hasseDeriv`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-- A linear endomorphism `Φ` on a graded formal series module `∀ k : ℕ, V k` is
strictly order-increasing if whenever `f` vanishes below degree `n`, `Φ f` vanishes at `n`.
Equivalently, `(Φ f) n` depends only on `f k` for `k < n` (and `(Φ f) 0 = 0`). -/
def StrictlyOrderIncreasing {R : Type*} [CommRing R] {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    (Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)) : Prop :=
  ∀ (f : ∀ k, V k) (n : ℕ), (∀ k < n, f k = 0) → Φ f n = 0

/-- A linear endomorphism `M` on `∀ k : ℕ, V k` is order-non-decreasing if whenever `f`
vanishes below degree `n`, so does `M f`. -/
def OrderNonDecreasing {R : Type*} [CommRing R] {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    (M : (∀ k, V k) →ₗ[R] (∀ k, V k)) : Prop :=
  ∀ (f : ∀ k, V k) (n : ℕ), (∀ k < n, f k = 0) → ∀ k < n, M f k = 0

/-- A linear differential operator `L = ∑_{m ≥ 0} ∑_{j=0}^{order} coeff m j * x^{m+j} ∂^j`
with formal power series coefficients and shift `≥ 0` over a commutative ring `K`. -/
structure ShiftZeroDiffOp (K : Type*) [CommRing K] where
  order : ℕ
  coeff : ℕ → ℕ → K

/-- The Euler initial form `L₀ = ∑_{j=0}^{order} coeff 0 j * x^j ∂^j` (shift `0` part of `L`). -/
def ShiftZeroDiffOp.initialForm {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    ShiftZeroDiffOp K where
  order := L.order
  coeff m j := if m = 0 then L.coeff 0 j else 0

/-- The positive-shift tail `T = L₀ - L = -∑_{m ≥ 1} ∑_{j=0}^{order} coeff m j * x^{m+j} ∂^j`. -/
def ShiftZeroDiffOp.tail {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    ShiftZeroDiffOp K where
  order := L.order
  coeff m j := if m = 0 then 0 else -L.coeff m j

/-- A shift-zero operator `L` has a regular singularity at `0` (Fuchs' criterion) iff
its initial Euler form `L₀` has the same order as `L`, i.e., `c_{0, order} ≠ 0`. -/
def ShiftZeroDiffOp.IsRegularSingular {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) : Prop :=
  L.coeff 0 L.order ≠ 0

/-- Map the coefficients of a shift-zero differential operator along a ring homomorphism `φ : R →+* S`. -/
def ShiftZeroDiffOp.map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ShiftZeroDiffOp R) : ShiftZeroDiffOp S where
  order := L.order
  coeff m j := φ (L.coeff m j)

/-- The shift-zero operator `L = x ∂ - x` corresponding to `y' = y` (`arXiv:2307.01712`, Example `ex:ex`). -/
def expDiffOp (K : Type*) [CommRing K] : ShiftZeroDiffOp K where
  order := 1
  coeff m j :=
    if m = 0 ∧ j = 1 then 1
    else if m = 1 ∧ j = 0 then -1
    else 0

/-- Falling factorial polynomial `s^{\underline j} = s (s - 1) ⋯ (s - j + 1) ∈ K[X]`. -/
def fallingPoly (K : Type*) [CommRing K] (j : ℕ) : K[X] :=
  ∏ r ∈ range j, (Polynomial.X - Polynomial.C (r : K))

/-- The indicial polynomial `χ_L(s) = ∑_{j=0}^{order} c_{0,j} s^{\underline j} ∈ K[X]` of `L` at `0`. -/
def indicialPoly {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) : K[X] :=
  ∑ j ∈ range (L.order + 1), Polynomial.C (L.coeff 0 j) * fallingPoly K j

/-- The `l`-th divided (Hasse) derivative `P^{[l]}` of `P ∈ K[X]`, defined on monomials by
`(X^k)^{[l]} = C(k, l) X^{k - l}`. Works in arbitrary characteristic. -/
def hasseDeriv {K : Type*} [CommRing K] (l : ℕ) (P : K[X]) : K[X] :=
  ∑ k ∈ range (P.natDegree + 1),
    if l ≤ k then Polynomial.C (((k.choose l : ℕ) : K) * P.coeff k) * Polynomial.X ^ (k - l) else 0

end FuchsArbitraryChar
end
