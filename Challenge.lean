module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Challenge Statements: Fuchs' Theorem on Linear Differential Equations in Arbitrary Characteristic
(`arXiv:2307.01712`)

Standalone Mathlib-only (`Lean v4.35.0`) challenge file declaring all 21 target theorems from
Florian Fürnsinn & Herwig Hauser, *Fuchs' theorem on linear differential equations in arbitrary
characteristic* (`arXiv:2307.01712`). Contains only pure term-mode definitions (zero `sorry` in
definitions, zero local repository imports).
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar.Main

open Polynomial Finset

/-! ### Core Pure Definitions (Mathlib-only, Zero Proof Fields) -/

/-- A linear endomorphism `Φ` on a graded module `∀ k : ℕ, V k` is strictly order-increasing if
vanishing below degree `n` implies vanishing at degree `n`. -/
def StrictlyOrderIncreasing {R : Type*} [CommRing R] {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    (Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)) : Prop :=
  ∀ (f : ∀ k, V k) (n : ℕ), (∀ k < n, f k = 0) → Φ f n = 0

/-- Shift-zero linear differential operator `L = ∑_{m ≥ 0} ∑_{j=0}^{order} coeff m j · x^{m+j} ∂^j`. -/
structure ShiftZeroDiffOp (K : Type*) [CommRing K] where
  order : ℕ
  coeff : ℕ → ℕ → K

/-- Initial Euler form `L₀ = ∑_{j=0}^{order} coeff 0 j · x^j ∂^j`. -/
def ShiftZeroDiffOp.initialForm {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    ShiftZeroDiffOp K where
  order := L.order
  coeff m j := if m = 0 then L.coeff 0 j else 0

/-- Positive-shift tail `T = L₀ - L`. -/
def ShiftZeroDiffOp.tail {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    ShiftZeroDiffOp K where
  order := L.order
  coeff m j := if m = 0 then 0 else -L.coeff m j

/-- Regular singularity criterion `c_{0, order} ≠ 0`. -/
def ShiftZeroDiffOp.IsRegularSingular {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) : Prop :=
  L.coeff 0 L.order ≠ 0

/-- Base change of operator coefficients along `φ : R →+* S`. -/
def ShiftZeroDiffOp.map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ShiftZeroDiffOp R) : ShiftZeroDiffOp S where
  order := L.order
  coeff m j := φ (L.coeff m j)

/-- The exponential operator `L = x ∂ - x` (`arXiv:2307.01712`, Example `ex:ex`). -/
def expDiffOp (K : Type*) [CommRing K] : ShiftZeroDiffOp K where
  order := 1
  coeff m j :=
    if m = 0 ∧ j = 1 then 1
    else if m = 1 ∧ j = 0 then -1
    else 0

/-- Falling factorial polynomial `s^{\underline j} = ∏_{r < j} (s - r) ∈ K[X]`. -/
def fallingPoly (K : Type*) [CommRing K] (j : ℕ) : K[X] :=
  ∏ r ∈ range j, (Polynomial.X - Polynomial.C (r : K))

/-- Indicial polynomial `χ_L(s) = ∑_{j=0}^{order} c_{0,j} s^{\underline j} ∈ K[X]`. -/
def indicialPoly {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) : K[X] :=
  ∑ j ∈ range (L.order + 1), Polynomial.C (L.coeff 0 j) * fallingPoly K j

/-- The `l`-th Hasse (divided) derivative `P^{[l]}` of `P ∈ K[X]`. -/
def hasseDeriv {K : Type*} [CommRing K] (l : ℕ) (P : K[X]) : K[X] :=
  ∑ k ∈ range (P.natDegree + 1),
    if l ≤ k then Polynomial.C (((k.choose l : ℕ) : K) * P.coeff k) * Polynomial.X ^ (k - l) else 0

/-! ### Characteristic-Zero Formal & Analytic Definitions -/

/-- Formal logarithmic power series `x^{ρ₀} ∑_{k ≥ 0} f_k(z) x^k`. -/
abbrev LogSeries (K : Type*) [CommRing K] := ℕ → K[X]

/-- One step of `x ∂` on `K[z]` at exponent `a`: `p ↦ a p + p'`. -/
def logDerivStepFun {K : Type*} [CommRing K] (a : K) (p : K[X]) : K[X] :=
  Polynomial.C a * p + Polynomial.derivative p

/-- Iterated differentiation `x^j ∂^j` on `K[z]` at exponent `a`. -/
def logDerivIterFun {K : Type*} [CommRing K] (a : K) : ℕ → K[X] → K[X]
  | 0, p => p
  | j + 1, p => logDerivStepFun (a - (j : K)) (logDerivIterFun a j p)

/-- Action of `L` on `LogSeries K` at base exponent `ρ₀`. -/
def applyOpFun {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : LogSeries K) : LogSeries K :=
  fun n => ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1),
    Polynomial.C (L.coeff m j) * logDerivIterFun (ρ₀ + ((n - m : ℕ) : K)) j (f (n - m))

/-- Action of `L` on pure power series `x^{ρ₀} K⟦x⟧`. -/
def applyOpPureFun {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (a : ℕ → K) : ℕ → K :=
  fun n => ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1),
    L.coeff m j * (fallingPoly K j).eval (ρ₀ + ((n - m : ℕ) : K)) * a (n - m)

/-- Resonant logarithmic degree bound `degBound L ρ₀ k = ∑_{r=0}^k mult(χ_L, ρ₀ + r)`. -/
def degBound {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) (k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ₀ + (r : K))

/-- Membership in the formal resonant space `ℱ^Ω`: `deg(f k) < degBound L ρ₀ k` for all `k`. -/
def InCharZeroFSpace {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : LogSeries K) : Prop :=
  ∀ (k i : ℕ), degBound L ρ₀ k ≤ i → (f k).coeff i = 0

/-- Index type for canonical characteristic-zero Euler solutions `x^{ρ₀ + k} z^i`. -/
abbrev EulerSolIdx {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) : Type :=
  {p : ℕ × ℕ // p.2 < (indicialPoly L).rootMultiplicity (ρ₀ + (p.1 : K))}

/-- `ℓ¹`-norm on `ℂ[X]`. -/
def polyL1Norm (p : ℂ[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

/-- Holomorphic (Wiener-norm) convergence of `L` at radius `r > 0`. -/
def IsWienerConvergentOp (L : ShiftZeroDiffOp ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ j ≤ L.order, Summable (fun m : ℕ => ‖L.coeff m j‖ * r ^ m)

/-- Wiener `s`-convergence of a formal logarithmic series `f : LogSeries ℂ`. -/
def IsWienerConvergentSeries (s : ℝ) (f : LogSeries ℂ) : Prop :=
  Summable (fun k : ℕ => polyL1Norm (f k) * s ^ k)

/-- Ambient `ℓ¹` Banach space `ℓ¹(ℕ × Fin (ord + 1), ℂ)`. -/
abbrev LogLpSpace (ord : ℕ) := lp (fun _ : ℕ × Fin (ord + 1) => ℂ) 1

/-- Membership in the closed Banach subspace `ℱ^Ω_s ⊆ LogLpSpace L.order`. -/
def InCharZeroBanach (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) (f : LogLpSpace L.order) : Prop :=
  ∀ (k : ℕ) (i : Fin (L.order + 1)), degBound L ρ₀ k ≤ i.1 → f.1 (k, i) = 0

/-- Decode an `s`-weighted Banach vector into a formal `LogSeries ℂ`. -/
def decodeBanachFun (L : ShiftZeroDiffOp ℂ) (s : ℝ) (f : LogLpSpace L.order) : LogSeries ℂ :=
  fun k => ∑ i : Fin (L.order + 1),
    Polynomial.C ((((s : ℂ) ^ k)⁻¹) * f.1 (k, i)) * Polynomial.X ^ i.1

/-! ### Positive-Characteristic Euler–Primitive Closure & Pyramid Space Definitions -/

/-- Polynomial ring `K[z_0, z_1, …]` (`X 0` corresponds to paper's `z_1`). -/
abbrev ZPoly (K : Type*) [CommRing K] := MvPolynomial ℕ K

/-- Rational function field `K(z_0, z_1, …) = Frac(K[z_0, z_1, …])`. -/
abbrev ZField (K : Type*) [Field K] := FractionRing (ZPoly K)

/-- Generator `z_k ∈ ZField K`. -/
def zVar (K : Type*) [Field K] (k : ℕ) : ZField K :=
  algebraMap (ZPoly K) (ZField K) (MvPolynomial.X k)

/-- Target value `δ_z(z_k) = (z_0 ⋯ z_{k-1})⁻¹ ∈ ZField K`. -/
def zEulerDerivVar (K : Type*) [Field K] (k : ℕ) : ZField K :=
  (∏ j ∈ range k, zVar K j)⁻¹

/-- Laurent series field `K(z_0, z_1, …)((x))`. -/
abbrev ZLaurent (K : Type*) [Field K] := HahnSeries ℤ (ZField K)

/-- Euler–primitive closure `ℛ = ⨁_{ρ ∈ K} t^ρ K(z_0, z_1, …)((x))`. -/
abbrev EulerPrimClosure (K : Type*) [Field K] := AddMonoidAlgebra (ZLaurent K) K

/-- Variable `x ∈ ℛ`. -/
def epcX (K : Type*) [Field K] : EulerPrimClosure K :=
  AddMonoidAlgebra.single (0 : K) (HahnSeries.single (1 : ℤ) (1 : ZField K))

/-- Intrinsic specification of the unique canonical Euler derivation `δ_z` on `K(z)`. -/
def IsZEulerDeriv (K : Type*) [Field K] (δ : Derivation K (ZField K) (ZField K)) : Prop :=
  ∀ k : ℕ, δ (zVar K k) = zEulerDerivVar K k

/-- Intrinsic specification of the unique canonical derivation `∂` on `ℛ`. -/
def IsEpcDeriv (K : Type*) [Field K]
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K)) : Prop :=
  ∀ (y : EulerPrimClosure K) (ρ : K) (k : ℤ),
    ((D y).coeff ρ).coeff k =
      δ ((y.coeff ρ).coeff (k + 1)) + (ρ + ((k + 1 : ℤ) : K)) • ((y.coeff ρ).coeff (k + 1))

/-- Specification that `C ⊆ ℛ` is the subalgebra of constants `𝒞 = {y ∈ ℛ | ∂ y = 0}`. -/
def IsEpcConstants (K : Type*) [Field K]
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (C : Subalgebra K (EulerPrimClosure K)) : Prop :=
  ∀ y : EulerPrimClosure K, y ∈ C ↔ D y = 0

/-- Specification of the formal power series coefficient `p_j(x) = ∑_{m ≥ 0} L.coeff m j · x^m ∈ ℛ`. -/
def IsEpcCoeffSeries (K : Type*) [Field K] (L : ShiftZeroDiffOp K) (j : ℕ)
    (pj : EulerPrimClosure K) : Prop :=
  (∀ σ : K, σ ≠ 0 → pj.coeff σ = 0) ∧
  (∀ k : ℤ, (pj.coeff 0).coeff k =
    if 0 ≤ k then algebraMap K (ZField K) (L.coeff k.toNat j) else 0)

/-- Specification of the operator action `L = ∑_{j=0}^{order} p_j(x) x^j ∂^j` on `ℛ`. -/
def IsEpcOpApply (K : Type*) [Field K]
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (L : ShiftZeroDiffOp K) (op : EulerPrimClosure K →ₗ[K] EulerPrimClosure K) : Prop :=
  ∃ ps : ℕ → EulerPrimClosure K,
    (∀ j : ℕ, IsEpcCoeffSeries K L j (ps j)) ∧
    ∀ y : EulerPrimClosure K,
      op y = ∑ j ∈ range (L.order + 1),
        ps j * (epcX K) ^ j * (D : EulerPrimClosure K → EulerPrimClosure K)^[j] y

/-- Specification of a pure power series `∑_{k ≥ 0} a_k x^k ∈ ℛ`. -/
def IsEpcPureSeries (K : Type*) [Field K] (a : ℕ → K) (y : EulerPrimClosure K) : Prop :=
  (∀ σ : K, σ ≠ 0 → y.coeff σ = 0) ∧
  (∀ k : ℤ, (y.coeff 0).coeff k = if 0 ≤ k then algebraMap K (ZField K) (a k.toNat) else 0)

/-- Predicate `h ∈ K[z^p]`. -/
def IsZPolyPthPower (p : ℕ) {K : Type*} [CommRing K] (h : ZPoly K) : Prop :=
  ∀ d ∈ h.support, ∀ k : ℕ, p ∣ d k

/-- Predicate `f ∈ K(z^p)`. -/
def IsZFieldPthPower (p : ℕ) {K : Type*} [Field K] (f : ZField K) : Prop :=
  ∃ (a b : ZPoly K), b ≠ 0 ∧ IsZPolyPthPower p a ∧ IsZPolyPthPower p b ∧
    f = algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b

/-- Laurent monomial `z^α = ∏_k z_k^{α_k} ∈ ZField K`. -/
def zMonom (K : Type*) [Field K] (α : ℕ →₀ ℤ) : ZField K :=
  ∏ k ∈ α.support, (zVar K k) ^ (α k)

/-- Base-`p` order `e(α) = ∑_k (α_k mod p) · p^k`. -/
def eVal (p : ℕ) (α : ℕ →₀ ℤ) : ℕ :=
  ∑ k ∈ α.support, Int.toNat (α k % (p : ℤ)) * p ^ k

/-- Index type for the positive-characteristic Fuchs basis (`i < mult(χ_L, ρ)`). -/
abbrev CharPEulerIdx {K : Type*} [Field K] (L : ShiftZeroDiffOp K) : Type _ :=
  {q : K × ℕ // q.2 < (indicialPoly L).rootMultiplicity q.1}

/-- Cumulative multiplicity bound `ξ(k) = ∑_{r=0}^k mult(χ_L, ρ + r)`. -/
def xiBound {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ + (r : K))

/-- Pyramid multi-index condition `α (j + 1) ≤ α j / p`. -/
def IsPyramid (p : ℕ) (α : ℕ →₀ ℕ) : Prop :=
  ∀ j : ℕ, α (j + 1) ≤ α j / p

/-- Membership in the pyramid index set `𝒜_k` (`α 0 < ξ(k)` and `IsPyramid p α`). -/
def InPyramidSet {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ)
    (α : ℕ →₀ ℕ) : Prop :=
  α 0 < xiBound L ρ k ∧ IsPyramid p α

/-- Natural-number step vector `stepIdxNat k = (1, …, 1, 0, …)` on `0 ≤ j ≤ k`. -/
def stepIdxNat (k : ℕ) : ℕ →₀ ℕ :=
  ∑ j ∈ range (k + 1), Finsupp.single j 1

/-- Explicit pyramid Euler derivation on `ZPoly K`. -/
def zPolyPyrDerivFun {K : Type*} [Field K] (p : ℕ) (g : ZPoly K) : ZPoly K :=
  ∑ d ∈ g.support, ∑ j ∈ d.support,
    if p ∣ d j then 0 else MvPolynomial.monomial (d - stepIdxNat j) (g.coeff d * (d j : K))

/-- Membership of `f : ℕ → ZPoly K` in the pyramid function space `ℱ^ρ_L`. -/
def InCharPFSpace {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K)
    (f : ℕ → ZPoly K) : Prop :=
  ∀ (k : ℕ), ∀ d ∈ (f k).support, InPyramidSet p L ρ k d

/-- Action of `M` on `ℕ → ZPoly K` at base exponent `ρ` via pyramid derivation. -/
def charPApplyOpFun {K : Type*} [Field K] (p : ℕ) (M : ShiftZeroDiffOp K) (ρ : K)
    (f : ℕ → ZPoly K) : ℕ → ZPoly K :=
  fun n => ∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
    (M.coeff m j) • ∑ l ∈ range (j + 1),
      ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
        (zPolyPyrDerivFun (K := K) p)^[l] (f (n - m))

/-- Specification of the canonical embedding `f ↦ t^ρ ∑_{k ≥ 0} f_k(z) x^k ∈ ℛ`. -/
def IsCharPFEmbed {K : Type*} [Field K] (ρ : K) (f : ℕ → ZPoly K)
    (y : EulerPrimClosure K) : Prop :=
  (∀ σ : K, σ ≠ ρ → y.coeff σ = 0) ∧
  (∀ k : ℤ, (y.coeff ρ).coeff k =
    if 0 ≤ k then algebraMap (ZPoly K) (ZField K) (f k.toNat) else 0)

/-! ### Target Theorems (All 21 Main Results of `arXiv:2307.01712`) -/

/-- **Lemma `lem:pert` (Banach-space Perturbation Lemma)**. -/
theorem perturbation_lemma_banach
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (ℓ ℓ₀ t : E →ₗ[𝕜] G) (s : G →ₗ[𝕜] E)
    (hdecomp : ℓ = ℓ₀ - t)
    (hright : ∀ f : E, ℓ₀ (s (t f)) = t f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hbound : ∀ f : E, ‖s (t f)‖ ≤ C * ‖f‖) :
    ∃ u v : E →L[𝕜] E,
      (∀ f : E, u (v f) = f) ∧
      (∀ f : E, v (u f) = f) ∧
      (∀ f : E, ℓ₀ (u f) = ℓ f) ∧
      (∀ f : E, ℓ (v f) = ℓ₀ f) := by
  sorry

/-- **Lemma `lem:pert` (Graded Formal Perturbation Lemma)**. -/
theorem perturbation_lemma_graded
    {R : Type*} [CommRing R]
    {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    {W : Type*} [AddCommGroup W] [Module R W]
    (ℓ ℓ₀ t : (∀ k, V k) →ₗ[R] W) (s : W →ₗ[R] (∀ k, V k))
    (hdecomp : ℓ = ℓ₀ - t)
    (hright : ∀ f, ℓ₀ (s (t f)) = t f)
    (hinc : StrictlyOrderIncreasing (s.comp t)) :
    ∃ u v : (∀ k, V k) →ₗ[R] (∀ k, V k),
      (∀ f, u (v f) = f) ∧
      (∀ f, v (u f) = f) ∧
      (∀ f, ℓ₀ (u f) = ℓ f) ∧
      (∀ f, ℓ (v f) = ℓ₀ f) ∧
      (∀ f n, (∀ k < n, f k = 0) → v f n = f n) := by
  sorry

/-- **Lemma `lem:vanishingHasse` (Arbitrary-Characteristic Hasse Multiplicity Criterion)**. -/
theorem rootMultiplicity_eq_iff_hasseDeriv {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    (a : K) (m : ℕ) :
    P.rootMultiplicity a = m ↔
      (∀ i < m, (hasseDeriv i P).eval a = 0) ∧ (hasseDeriv m P).eval a ≠ 0 := by
  sorry

/-- **Theorem `thm:nft0`(c) (Formal Characteristic-Zero Normal Form Theorem)**. -/
theorem normal_form_theorem_charZero_formal {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ u v : LogSeries K →ₗ[K] LogSeries K,
      (∀ f, InCharZeroFSpace L ρ₀ f → InCharZeroFSpace L ρ₀ (u f) ∧ InCharZeroFSpace L ρ₀ (v f)) ∧
      (∀ f, InCharZeroFSpace L ρ₀ f → u (v f) = f ∧ v (u f) = f) ∧
      (∀ f, InCharZeroFSpace L ρ₀ f → applyOpFun L.initialForm ρ₀ (u f) = applyOpFun L ρ₀ f) ∧
      (∀ f, InCharZeroFSpace L ρ₀ f → applyOpFun L ρ₀ (v f) = applyOpFun L.initialForm ρ₀ f) ∧
      (∀ f n, InCharZeroFSpace L ρ₀ f → (∀ k < n, f k = 0) → v f n = f n) := by
  sorry

/-- **Theorem `thm:sol0` (Formal Fuchs–Frobenius Coset Basis)**. -/
theorem fuchs_frobenius_coset_basis_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ y : EulerSolIdx L ρ₀ → LogSeries K,
      (∀ idx, InCharZeroFSpace L ρ₀ (y idx) ∧ applyOpFun L ρ₀ (y idx) = 0) ∧
      LinearIndependent K y ∧
      (∀ f : LogSeries K, InCharZeroFSpace L ρ₀ f → applyOpFun L ρ₀ f = 0 →
        f ∈ Submodule.span K (Set.range y)) ∧
      (∀ idx, (∀ n < idx.1.1, y idx n = 0) ∧ y idx idx.1.1 = Polynomial.X ^ idx.1.2) := by
  sorry

/-- **Theorem `thm:sol0` (Full Dimension = `L.order`)**. -/
theorem fuchs_frobenius_full_dimension_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (bases : Finset K)
    (hdisj : ∀ ρ₁ ∈ bases, ∀ ρ₂ ∈ bases, ρ₁ ≠ ρ₂ → ∀ k₁ k₂ : ℕ, ρ₁ + (k₁ : K) ≠ ρ₂ + (k₂ : K))
    (hcover : ∀ a ∈ (indicialPoly L).roots, ∃ ρ₀ ∈ bases, ∃ k : ℕ, ρ₀ + (k : K) = a) :
    ∑ ρ₀ ∈ bases, Nat.card (EulerSolIdx L ρ₀) = L.order := by
  sorry

/-- **Section 2.2 (Apparent Singularities, Formal)**. -/
theorem apparent_singularities_charZero_formal {K : Type*} [Field K] [CharZero K]
    (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (hIm : ∀ (a : ℕ → K) (n : ℕ), (indicialPoly L).eval (ρ₀ + (n : K)) = 0 →
      applyOpPureFun L.tail ρ₀ a n = 0) :
    ∃ u v : (ℕ → K) →ₗ[K] (ℕ → K),
      (∀ a, u (v a) = a) ∧
      (∀ a, v (u a) = a) ∧
      (∀ a, applyOpPureFun L ρ₀ (v a) = applyOpPureFun L.initialForm ρ₀ a) ∧
      (∀ k : ℕ, (indicialPoly L).eval (ρ₀ + (k : K)) = 0 →
        let e_k : ℕ → K := fun n => if n = k then 1 else 0
        applyOpPureFun L ρ₀ (v e_k) = 0 ∧ (∀ n < k, v e_k n = 0) ∧ v e_k k = 1) := by
  sorry

/-- **Theorem `thm:nft0`(a)–(b) (Convergent Characteristic-Zero Normal Form over `ℂ`)**. -/
theorem convergent_normal_form_charZero {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ (s C : ℝ), 0 < s ∧ s ≤ r ∧ 0 ≤ C ∧ C < 1 ∧
      ∃ (u_s v_s : LogLpSpace L.order →L[ℂ] LogLpSpace L.order),
        (∀ f, InCharZeroBanach L ρ₀ f → InCharZeroBanach L ρ₀ (u_s f) ∧ InCharZeroBanach L ρ₀ (v_s f)) ∧
        (∀ f, InCharZeroBanach L ρ₀ f → u_s (v_s f) = f ∧ v_s (u_s f) = f) ∧
        (∀ f, InCharZeroBanach L ρ₀ f →
          applyOpFun L.initialForm ρ₀ (decodeBanachFun L s (u_s f)) =
            applyOpFun L ρ₀ (decodeBanachFun L s f)) ∧
        (∀ f, InCharZeroBanach L ρ₀ f →
          applyOpFun L ρ₀ (decodeBanachFun L s (v_s f)) =
            applyOpFun L.initialForm ρ₀ (decodeBanachFun L s f)) := by
  sorry

/-- **Theorem `thm:sol0` (Analytic Convergence of Fuchs–Frobenius Solutions over `ℂ`)**. -/
theorem fuchs_frobenius_solutions_convergent_charZero {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      ∃ y : EulerSolIdx L ρ₀ → LogSeries ℂ,
        (∀ idx, InCharZeroFSpace L ρ₀ (y idx) ∧ applyOpFun L ρ₀ (y idx) = 0) ∧
        LinearIndependent ℂ y ∧
        (∀ f : LogSeries ℂ, InCharZeroFSpace L ρ₀ f → applyOpFun L ρ₀ f = 0 →
          f ∈ Submodule.span ℂ (Set.range y)) ∧
        (∀ idx, (∀ n < idx.1.1, y idx n = 0) ∧ y idx idx.1.1 = Polynomial.X ^ idx.1.2) ∧
        (∀ idx, IsWienerConvergentSeries s (y idx)) := by
  sorry

/-- **Remark 3.2(i) (`ℛ` Is Not an Integral Domain in Positive Characteristic)**. -/
theorem eulerPrimClosure_not_isDomain {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ a b : EulerPrimClosure K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  sorry

/-- **Proposition `prop:const` (Part 1 — Exact Characterization of Constants `𝒞`)**. -/
theorem mem_epcConstants_iff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D)
    (y : EulerPrimClosure K) :
    D y = 0 ↔
      ∀ (ρ : K) (k : ℤ), (y.coeff ρ).coeff k ≠ 0 →
        ρ + (k : K) = 0 ∧ IsZFieldPthPower p ((y.coeff ρ).coeff k) := by
  sorry

/-- **Proposition `prop:const` (Part 2 — Existence of Canonical Derivations & `𝒞` Is a Field)**. -/
theorem isField_epcConstants {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (δ : Derivation K (ZField K) (ZField K))
      (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
      (C : Subalgebra K (EulerPrimClosure K)),
      IsZEulerDeriv K δ ∧ IsEpcDeriv K δ D ∧ IsEpcConstants K D C ∧ IsField C := by
  sorry

/-- **Lemma `lem:order` (Exact Nilpotency Index `e(α) + 1`)**. -/
theorem zEulerDeriv_iterate_zMonom_order {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (δ : Derivation K (ZField K) (ZField K)) (hδ : IsZEulerDeriv K δ) (α : ℕ →₀ ℤ) :
    ((δ : ZField K → ZField K)^[eVal p α] (zMonom K α) ≠ 0) ∧
    (∀ j, eVal p α < j → (δ : ZField K → ZField K)^[j] (zMonom K α) = 0) := by
  sorry

/-- **Proposition `prop:Euler` (Positive-Characteristic Euler Solution Basis)**. -/
theorem euler_solutions_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (C : Subalgebra K (EulerPrimClosure K))
    (op₀ : EulerPrimClosure K →ₗ[K] EulerPrimClosure K)
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D)
    (hC : IsEpcConstants K D C) (hop₀ : IsEpcOpApply K D L.initialForm op₀) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, op₀ (y q) = 0) ∧
      LinearIndependent C y ∧
      (∀ w : EulerPrimClosure K, op₀ w = 0 → w ∈ Submodule.span C (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  sorry

/-- **Lemma `lem:closed` (Pyramid Space `ℱ^ρ_L` Is Closed Under Differential Operators)**. -/
theorem epcApplyOp_embedCharPFSpace {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L M : ShiftZeroDiffOp K) (ρ : K) (f : ℕ → ZPoly K) (hf : InCharPFSpace p L ρ f)
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (opM : EulerPrimClosure K →ₗ[K] EulerPrimClosure K)
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D) (hopM : IsEpcOpApply K D M opM)
    (yf : EulerPrimClosure K) (hyf : IsCharPFEmbed ρ f yf) :
    InCharPFSpace p L ρ (charPApplyOpFun p M ρ f) ∧
    IsCharPFEmbed ρ (charPApplyOpFun p M ρ f) (opM yf) := by
  sorry

/-- **Theorem `thm:nft` (Positive-Characteristic Normal Form Theorem)**. -/
theorem normal_form_theorem_charP {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    ∃ u v : (ℕ → ZPoly K) →ₗ[K] (ℕ → ZPoly K),
      (∀ f, InCharPFSpace p L ρ f → InCharPFSpace p L ρ (u f) ∧ InCharPFSpace p L ρ (v f)) ∧
      (∀ f, InCharPFSpace p L ρ f → u (v f) = f ∧ v (u f) = f) ∧
      (∀ f, InCharPFSpace p L ρ f →
        charPApplyOpFun p L.initialForm ρ (u f) = charPApplyOpFun p L ρ f) ∧
      (∀ f, InCharPFSpace p L ρ f →
        charPApplyOpFun p L ρ (v f) = charPApplyOpFun p L.initialForm ρ f) ∧
      (∀ f n, InCharPFSpace p L ρ f → (∀ k < n, f k = 0) → v f n = f n) := by
  sorry

/-- **Theorem `thm:solp` (Fuchs' Theorem in Positive Characteristic)**. -/
theorem fuchs_theorem_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (C : Subalgebra K (EulerPrimClosure K))
    (op : EulerPrimClosure K →ₗ[K] EulerPrimClosure K)
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D)
    (hC : IsEpcConstants K D C) (hop : IsEpcOpApply K D L op) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, op (y q) = 0) ∧
      LinearIndependent C y ∧
      (∀ w : EulerPrimClosure K, op w = 0 → w ∈ Submodule.span C (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  sorry

/-- **Example `ex:ex` (Characteristic-`p` Exponential Function)**. -/
theorem expCharP_exists (p : ℕ) [Fact p.Prime]
    (δ : Derivation (ZMod p) (ZField (ZMod p)) (ZField (ZMod p)))
    (D : Derivation (ZMod p) (EulerPrimClosure (ZMod p)) (EulerPrimClosure (ZMod p)))
    (op : EulerPrimClosure (ZMod p) →ₗ[ZMod p] EulerPrimClosure (ZMod p))
    (hδ : IsZEulerDeriv (ZMod p) δ) (hD : IsEpcDeriv (ZMod p) δ D)
    (hop : IsEpcOpApply (ZMod p) D (expDiffOp (ZMod p)) op) :
    ∃ y : EulerPrimClosure (ZMod p),
      op y = 0 ∧
      (∀ σ : ZMod p, σ ≠ 0 → y.coeff σ = 0) ∧
      (∀ k : ℤ, k < 0 → (y.coeff 0).coeff k = 0) ∧
      (y.coeff 0).coeff 0 = 1 := by
  sorry

/-- **Section 4.2 (Prime-Field Exponents Specialization)**. -/
theorem fuchs_theorem_charP_prime_field {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (hprime : ∀ ρ : K, (indicialPoly L).IsRoot ρ → ∃ r : ℕ, r < p ∧ (r : K) = ρ)
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (C : Subalgebra K (EulerPrimClosure K))
    (op : EulerPrimClosure K →ₗ[K] EulerPrimClosure K)
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D)
    (hC : IsEpcConstants K D C) (hop : IsEpcOpApply K D L op) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, ∀ σ ≠ (0 : K), (y q).coeff σ = 0) ∧
      (∀ q, op (y q) = 0) ∧
      LinearIndependent C y ∧
      (∀ w : EulerPrimClosure K, op w = 0 → w ∈ Submodule.span C (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  sorry

/-- **Lemma `lem:BG` (Grothendieck `p`-Curvature Conjecture Implies Bézivin)**. -/
theorem grothendieck_p_curvature_implies_bezivin (L : ShiftZeroDiffOp ℤ) (n : ℕ)
    (y : Fin n → (ℕ → ℤ))
    (hsol : ∀ i : Fin n, applyOpPureFun (L.map (Int.castRingHom ℚ)) 0 (fun k => (y i k : ℚ)) = 0)
    (hind : LinearIndependent ℚ (fun i : Fin n => fun k : ℕ => (y i k : ℚ))) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      ∀ (δ : Derivation (ZMod p) (ZField (ZMod p)) (ZField (ZMod p)))
        (D : Derivation (ZMod p) (EulerPrimClosure (ZMod p)) (EulerPrimClosure (ZMod p)))
        (C : Subalgebra (ZMod p) (EulerPrimClosure (ZMod p)))
        (op : EulerPrimClosure (ZMod p) →ₗ[ZMod p] EulerPrimClosure (ZMod p)),
        IsZEulerDeriv (ZMod p) δ → IsEpcDeriv (ZMod p) δ D →
        IsEpcConstants (ZMod p) D C → IsEpcOpApply (ZMod p) D (L.map (Int.castRingHom (ZMod p))) op →
        ∃ y_p : Fin n → EulerPrimClosure (ZMod p),
          (∀ i : Fin n, IsEpcPureSeries (ZMod p) (fun k => (y i k : ZMod p)) (y_p i)) ∧
          (∀ i : Fin n, op (y_p i) = 0) ∧
          LinearIndependent C y_p := by
  sorry

/-- **Proposition `prop:nolog`(c) (Honda's No-Logarithms Criterion)**. -/
theorem honda_no_logarithms_of_mod_p_bases (L : ShiftZeroDiffOp ℤ)
    (hreg : (L.map (Int.castRingHom ℚ)).IsRegularSingular)
    (hsplit : (indicialPoly (L.map (Int.castRingHom ℚ))).Splits)
    (hmodp : ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      ∀ (δ : Derivation (ZMod p) (ZField (ZMod p)) (ZField (ZMod p)))
        (D : Derivation (ZMod p) (EulerPrimClosure (ZMod p)) (EulerPrimClosure (ZMod p)))
        (C : Subalgebra (ZMod p) (EulerPrimClosure (ZMod p)))
        (op : EulerPrimClosure (ZMod p) →ₗ[ZMod p] EulerPrimClosure (ZMod p)),
        IsZEulerDeriv (ZMod p) δ → IsEpcDeriv (ZMod p) δ D →
        IsEpcConstants (ZMod p) D C → IsEpcOpApply (ZMod p) D (L.map (Int.castRingHom (ZMod p))) op →
        ∃ y : Fin L.order → EulerPrimClosure (ZMod p),
          (∀ i, op (y i) = 0) ∧
          LinearIndependent C y ∧
          (∀ i σ k, ∃ c : ZMod p, ((y i).coeff σ).coeff k = algebraMap (ZMod p) (ZField (ZMod p)) c))
    (ρ : ℚ) (hρ : (indicialPoly (L.map (Int.castRingHom ℚ))).IsRoot ρ) :
    ∃ a : ℕ → ℚ, a 0 = 1 ∧ applyOpPureFun (L.map (Int.castRingHom ℚ)) ρ a = 0 := by
  sorry

end FuchsArbitraryChar.Main
end
