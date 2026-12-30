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
import FuchsArbitraryChar

/-!
# Proved Solution Module (`fuchs_theorem_arbitrary_char_lean`)

Exports the exact Mathlib-only definitions and proves all 21 target theorems of `Challenge.lean`
verbatim from the pure-Mathlib library `FuchsArbitraryChar`, completely verified with only
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar.Main

open Polynomial Finset

/-! ### Core Pure Definitions (Verbatim Match to `Challenge.lean`) -/

def StrictlyOrderIncreasing {R : Type*} [CommRing R] {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    (Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)) : Prop :=
  ∀ (f : ∀ k, V k) (n : ℕ), (∀ k < n, f k = 0) → Φ f n = 0

structure ShiftZeroDiffOp (K : Type*) [CommRing K] where
  order : ℕ
  coeff : ℕ → ℕ → K

def ShiftZeroDiffOp.initialForm {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    ShiftZeroDiffOp K where
  order := L.order
  coeff m j := if m = 0 then L.coeff 0 j else 0

def ShiftZeroDiffOp.tail {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    ShiftZeroDiffOp K where
  order := L.order
  coeff m j := if m = 0 then 0 else -L.coeff m j

def ShiftZeroDiffOp.IsRegularSingular {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) : Prop :=
  L.coeff 0 L.order ≠ 0

def ShiftZeroDiffOp.map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ShiftZeroDiffOp R) : ShiftZeroDiffOp S where
  order := L.order
  coeff m j := φ (L.coeff m j)

def expDiffOp (K : Type*) [CommRing K] : ShiftZeroDiffOp K where
  order := 1
  coeff m j :=
    if m = 0 ∧ j = 1 then 1
    else if m = 1 ∧ j = 0 then -1
    else 0

def fallingPoly (K : Type*) [CommRing K] (j : ℕ) : K[X] :=
  ∏ r ∈ range j, (Polynomial.X - Polynomial.C (r : K))

def indicialPoly {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) : K[X] :=
  ∑ j ∈ range (L.order + 1), Polynomial.C (L.coeff 0 j) * fallingPoly K j

def hasseDeriv {K : Type*} [CommRing K] (l : ℕ) (P : K[X]) : K[X] :=
  ∑ k ∈ range (P.natDegree + 1),
    if l ≤ k then Polynomial.C (((k.choose l : ℕ) : K) * P.coeff k) * Polynomial.X ^ (k - l) else 0

abbrev LogSeries (K : Type*) [CommRing K] := ℕ → K[X]

def logDerivStepFun {K : Type*} [CommRing K] (a : K) (p : K[X]) : K[X] :=
  Polynomial.C a * p + Polynomial.derivative p

def logDerivIterFun {K : Type*} [CommRing K] (a : K) : ℕ → K[X] → K[X]
  | 0, p => p
  | j + 1, p => logDerivStepFun (a - (j : K)) (logDerivIterFun a j p)

def applyOpFun {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : LogSeries K) : LogSeries K :=
  fun n => ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1),
    Polynomial.C (L.coeff m j) * logDerivIterFun (ρ₀ + ((n - m : ℕ) : K)) j (f (n - m))

def applyOpPureFun {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (a : ℕ → K) : ℕ → K :=
  fun n => ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1),
    L.coeff m j * (fallingPoly K j).eval (ρ₀ + ((n - m : ℕ) : K)) * a (n - m)

def degBound {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) (k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ₀ + (r : K))

def InCharZeroFSpace {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : LogSeries K) : Prop :=
  ∀ (k i : ℕ), degBound L ρ₀ k ≤ i → (f k).coeff i = 0

abbrev EulerSolIdx {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) : Type :=
  {p : ℕ × ℕ // p.2 < (indicialPoly L).rootMultiplicity (ρ₀ + (p.1 : K))}

def polyL1Norm (p : ℂ[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

def IsWienerConvergentOp (L : ShiftZeroDiffOp ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ j ≤ L.order, Summable (fun m : ℕ => ‖L.coeff m j‖ * r ^ m)

def IsWienerConvergentSeries (s : ℝ) (f : LogSeries ℂ) : Prop :=
  Summable (fun k : ℕ => polyL1Norm (f k) * s ^ k)

abbrev LogLpSpace (ord : ℕ) := lp (fun _ : ℕ × Fin (ord + 1) => ℂ) 1

def InCharZeroBanach (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) (f : LogLpSpace L.order) : Prop :=
  ∀ (k : ℕ) (i : Fin (L.order + 1)), degBound L ρ₀ k ≤ i.1 → f.1 (k, i) = 0

def decodeBanachFun (L : ShiftZeroDiffOp ℂ) (s : ℝ) (f : LogLpSpace L.order) : LogSeries ℂ :=
  fun k => ∑ i : Fin (L.order + 1),
    Polynomial.C ((((s : ℂ) ^ k)⁻¹) * f.1 (k, i)) * Polynomial.X ^ i.1

abbrev ZPoly (K : Type*) [CommRing K] := MvPolynomial ℕ K

abbrev ZField (K : Type*) [Field K] := FractionRing (ZPoly K)

def zVar (K : Type*) [Field K] (k : ℕ) : ZField K :=
  algebraMap (ZPoly K) (ZField K) (MvPolynomial.X k)

def zEulerDerivVar (K : Type*) [Field K] (k : ℕ) : ZField K :=
  (∏ j ∈ range k, zVar K j)⁻¹

abbrev ZLaurent (K : Type*) [Field K] := HahnSeries ℤ (ZField K)

abbrev EulerPrimClosure (K : Type*) [Field K] := AddMonoidAlgebra (ZLaurent K) K

def epcX (K : Type*) [Field K] : EulerPrimClosure K :=
  AddMonoidAlgebra.single (0 : K) (HahnSeries.single (1 : ℤ) (1 : ZField K))

def IsZEulerDeriv (K : Type*) [Field K] (δ : Derivation K (ZField K) (ZField K)) : Prop :=
  ∀ k : ℕ, δ (zVar K k) = zEulerDerivVar K k

def IsEpcDeriv (K : Type*) [Field K]
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K)) : Prop :=
  ∀ (y : EulerPrimClosure K) (ρ : K) (k : ℤ),
    ((D y).coeff ρ).coeff k =
      δ ((y.coeff ρ).coeff (k + 1)) + (ρ + ((k + 1 : ℤ) : K)) • ((y.coeff ρ).coeff (k + 1))

def IsEpcConstants (K : Type*) [Field K]
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (C : Subalgebra K (EulerPrimClosure K)) : Prop :=
  ∀ y : EulerPrimClosure K, y ∈ C ↔ D y = 0

def IsEpcCoeffSeries (K : Type*) [Field K] (L : ShiftZeroDiffOp K) (j : ℕ)
    (pj : EulerPrimClosure K) : Prop :=
  (∀ σ : K, σ ≠ 0 → pj.coeff σ = 0) ∧
  (∀ k : ℤ, (pj.coeff 0).coeff k =
    if 0 ≤ k then algebraMap K (ZField K) (L.coeff k.toNat j) else 0)

def IsEpcOpApply (K : Type*) [Field K]
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (L : ShiftZeroDiffOp K) (op : EulerPrimClosure K →ₗ[K] EulerPrimClosure K) : Prop :=
  ∃ ps : ℕ → EulerPrimClosure K,
    (∀ j : ℕ, IsEpcCoeffSeries K L j (ps j)) ∧
    ∀ y : EulerPrimClosure K,
      op y = ∑ j ∈ range (L.order + 1),
        ps j * (epcX K) ^ j * (D : EulerPrimClosure K → EulerPrimClosure K)^[j] y

def IsEpcPureSeries (K : Type*) [Field K] (a : ℕ → K) (y : EulerPrimClosure K) : Prop :=
  (∀ σ : K, σ ≠ 0 → y.coeff σ = 0) ∧
  (∀ k : ℤ, (y.coeff 0).coeff k = if 0 ≤ k then algebraMap K (ZField K) (a k.toNat) else 0)

def IsZPolyPthPower (p : ℕ) {K : Type*} [CommRing K] (h : ZPoly K) : Prop :=
  ∀ d ∈ h.support, ∀ k : ℕ, p ∣ d k

def IsZFieldPthPower (p : ℕ) {K : Type*} [Field K] (f : ZField K) : Prop :=
  ∃ (a b : ZPoly K), b ≠ 0 ∧ IsZPolyPthPower p a ∧ IsZPolyPthPower p b ∧
    f = algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b

def zMonom (K : Type*) [Field K] (α : ℕ →₀ ℤ) : ZField K :=
  ∏ k ∈ α.support, (zVar K k) ^ (α k)

def eVal (p : ℕ) (α : ℕ →₀ ℤ) : ℕ :=
  ∑ k ∈ α.support, Int.toNat (α k % (p : ℤ)) * p ^ k

abbrev CharPEulerIdx {K : Type*} [Field K] (L : ShiftZeroDiffOp K) : Type _ :=
  {q : K × ℕ // q.2 < (indicialPoly L).rootMultiplicity q.1}

def xiBound {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ + (r : K))

def IsPyramid (p : ℕ) (α : ℕ →₀ ℕ) : Prop :=
  ∀ j : ℕ, α (j + 1) ≤ α j / p

def InPyramidSet {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ)
    (α : ℕ →₀ ℕ) : Prop :=
  α 0 < xiBound L ρ k ∧ IsPyramid p α

def stepIdxNat (k : ℕ) : ℕ →₀ ℕ :=
  ∑ j ∈ range (k + 1), Finsupp.single j 1

def zPolyPyrDerivFun {K : Type*} [Field K] (p : ℕ) (g : ZPoly K) : ZPoly K :=
  ∑ d ∈ g.support, ∑ j ∈ d.support,
    if p ∣ d j then 0 else MvPolynomial.monomial (d - stepIdxNat j) (g.coeff d * (d j : K))

def InCharPFSpace {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K)
    (f : ℕ → ZPoly K) : Prop :=
  ∀ (k : ℕ), ∀ d ∈ (f k).support, InPyramidSet p L ρ k d

def charPApplyOpFun {K : Type*} [Field K] (p : ℕ) (M : ShiftZeroDiffOp K) (ρ : K)
    (f : ℕ → ZPoly K) : ℕ → ZPoly K :=
  fun n => ∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
    (M.coeff m j) • ∑ l ∈ range (j + 1),
      ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
        (zPolyPyrDerivFun (K := K) p)^[l] (f (n - m))

def IsCharPFEmbed {K : Type*} [Field K] (ρ : K) (f : ℕ → ZPoly K)
    (y : EulerPrimClosure K) : Prop :=
  (∀ σ : K, σ ≠ ρ → y.coeff σ = 0) ∧
  (∀ k : ℤ, (y.coeff ρ).coeff k =
    if 0 ≤ k then algebraMap (ZPoly K) (ZField K) (f k.toNat) else 0)

/-! ### Private Bridge Helpers to `FuchsArbitraryChar` Library -/

private def toLibOp {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    FuchsArbitraryChar.ShiftZeroDiffOp K :=
  ⟨L.order, L.coeff⟩

private lemma logDerivIterFun_eq {K : Type*} [CommRing K] (a : K) :
    ∀ j p, logDerivIterFun a j p = FuchsArbitraryChar.logDerivIter a j p
  | 0, _ => rfl
  | j + 1, p => by
    simp only [logDerivIterFun, logDerivStepFun, FuchsArbitraryChar.logDerivIter_succ,
      logDerivIterFun_eq a j p]

private lemma applyOpFun_eq {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : LogSeries K) :
    applyOpFun L ρ₀ f = FuchsArbitraryChar.applyOp (toLibOp L) ρ₀ f := by
  funext n
  simp only [applyOpFun, FuchsArbitraryChar.applyOp, toLibOp, LinearMap.coe_mk, AddHom.coe_mk,
    logDerivIterFun_eq]

private lemma applyOpPureFun_eq {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (a : ℕ → K) :
    applyOpPureFun L ρ₀ a = FuchsArbitraryChar.applyOpPure (toLibOp L) ρ₀ a :=
  rfl

private def truncLogSeries {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    LogSeries K →ₗ[K] FuchsArbitraryChar.CharZeroFSpace (toLibOp L) ρ₀ where
  toFun f k :=
    ⟨∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((f k).coeff i) * Polynomial.X ^ i, by
      refine Submodule.sum_mem _ fun i hi => ?_
      exact FuchsArbitraryChar.C_mul_X_pow_mem_polyDegLT _ (Finset.mem_range.mp hi)⟩
  map_add' f g := by
    funext k; apply Subtype.ext
    change ∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((f k + g k).coeff i) * Polynomial.X ^ i =
      (∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((f k).coeff i) * Polynomial.X ^ i) +
      (∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((g k).coeff i) * Polynomial.X ^ i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_add, map_add, add_mul]
  map_smul' c f := by
    funext k; apply Subtype.ext
    change ∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((c • f k).coeff i) * Polynomial.X ^ i =
      c • ∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((f k).coeff i) * Polynomial.X ^ i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.coeff_smul, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul, mul_assoc]

private lemma truncLogSeries_val_of_mem {K : Type*} [Field K] {L : ShiftZeroDiffOp K} {ρ₀ : K}
    {f : LogSeries K} (hf : InCharZeroFSpace L ρ₀ f) :
    FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀ (truncLogSeries L ρ₀ f) = f := by
  funext k; ext r
  change (∑ i ∈ range (degBound L ρ₀ k), Polynomial.C ((f k).coeff i) * Polynomial.X ^ i).coeff r = _
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < degBound L ρ₀ k
  · rw [Finset.sum_eq_single r]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro i _ hir; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hir.symm]
    · intro hn; exact absurd (Finset.mem_range.mpr hr) hn
  · rw [hf k r (not_lt.mp hr)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : r ≠ i := by have := Finset.mem_range.mp hi; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

private lemma projBanach_memLp (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) (f : LogLpSpace L.order) :
    Memℓp (fun x : ℕ × Fin (L.order + 1) =>
      if x.2.1 < degBound L ρ₀ x.1 then f.1 x else (0 : ℂ)) 1 := by
  rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
  have hsum : Summable (fun x : ℕ × Fin (L.order + 1) => ‖f.1 x‖ ^ (1 : ENNReal).toReal) := by
    simpa using FuchsArbitraryChar.summable_norm_lp_one f
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) hsum
  simp only [ENNReal.toReal_one, Real.rpow_one]
  split_ifs
  · exact le_rfl
  · simp [norm_nonneg]

private def projBanachCLM (L : ShiftZeroDiffOp ℂ) (ρ₀ : ℂ) :
    LogLpSpace L.order →L[ℂ] FuchsArbitraryChar.CharZeroBanachSpace (toLibOp L) ρ₀ :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨⟨fun x => if x.2.1 < degBound L ρ₀ x.1 then f.1 x else 0, projBanach_memLp L ρ₀ f⟩, by
          intro k i hi
          change degBound L ρ₀ k ≤ i.1 at hi
          change (if i.1 < degBound L ρ₀ k then f.1 (k, i) else 0) = 0
          simp [show ¬(i.1 < degBound L ρ₀ k) by omega]⟩
      map_add' := fun f g => by
        apply Subtype.ext; ext x
        change (if x.2.1 < degBound L ρ₀ x.1 then f.1 x + g.1 x else 0) =
          (if x.2.1 < degBound L ρ₀ x.1 then f.1 x else 0) +
          (if x.2.1 < degBound L ρ₀ x.1 then g.1 x else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply Subtype.ext; ext x
        change (if x.2.1 < degBound L ρ₀ x.1 then c * f.1 x else 0) =
          c * (if x.2.1 < degBound L ρ₀ x.1 then f.1 x else 0)
        split_ifs <;> simp }
    1 (fun f => by
      rw [one_mul]
      change ‖(⟨fun x => if x.2.1 < degBound L ρ₀ x.1 then f.1 x else 0,
        projBanach_memLp L ρ₀ f⟩ : LogLpSpace L.order)‖ ≤ ‖f‖
      rw [FuchsArbitraryChar.norm_lp_one_eq_tsum, FuchsArbitraryChar.norm_lp_one_eq_tsum]
      refine Summable.tsum_le_tsum (fun x => ?_)
        (FuchsArbitraryChar.summable_norm_lp_one _)
        (FuchsArbitraryChar.summable_norm_lp_one f)
      change ‖if x.2.1 < degBound L ρ₀ x.1 then f.1 x else 0‖ ≤ ‖f.1 x‖
      split_ifs
      · exact le_rfl
      · simp [norm_nonneg])

private lemma projBanachCLM_val_of_mem {L : ShiftZeroDiffOp ℂ} {ρ₀ : ℂ}
    {f : LogLpSpace L.order} (hf : InCharZeroBanach L ρ₀ f) :
    (projBanachCLM L ρ₀ f).1 = f := by
  ext x
  change (if x.2.1 < degBound L ρ₀ x.1 then f.1 x else 0) = f.1 x
  split_ifs with h
  · rfl
  · exact (hf x.1 x.2 (not_lt.mp h)).symm

private def libZEulerDeriv (K : Type*) [Field K] : Derivation K (ZField K) (ZField K) :=
  FuchsArbitraryChar.zEulerDeriv

private def libEpcDeriv (K : Type*) [Field K] :
    Derivation K (EulerPrimClosure K) (EulerPrimClosure K) :=
  FuchsArbitraryChar.epcDeriv

private def libEpcConstants (K : Type*) [Field K] : Subalgebra K (EulerPrimClosure K) :=
  FuchsArbitraryChar.epcConstants K

private def libEpcCoeffSeries {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (j : ℕ) :
    EulerPrimClosure K :=
  FuchsArbitraryChar.epcCoeffSeries (toLibOp L) j

private def libEpcApplyOp {K : Type*} [Field K] (L : ShiftZeroDiffOp K) :
    EulerPrimClosure K →ₗ[K] EulerPrimClosure K :=
  FuchsArbitraryChar.epcApplyOp (toLibOp L)

private def libEmbedCharPFSpace {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) :
    FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ →ₗ[K] EulerPrimClosure K :=
  FuchsArbitraryChar.embedCharPFSpace p (toLibOp L) ρ

private lemma libZEulerDeriv_zVar (K : Type*) [Field K] (k : ℕ) :
    libZEulerDeriv K (zVar K k) = zEulerDerivVar K k :=
  FuchsArbitraryChar.zEulerDeriv_zVar k

private lemma zField_eq_div_main {K : Type*} [Field K] (f : ZField K) :
    ∃ a b : ZPoly K, b ≠ 0 ∧ f = algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b :=
  FuchsArbitraryChar.zField_eq_div (K := K) f

private lemma eq_zEulerDeriv {K : Type*} [Field K]
    (δ : Derivation K (ZField K) (ZField K)) (hδ : IsZEulerDeriv K δ) :
    δ = libZEulerDeriv K := by
  have hpoly : ∀ g : ZPoly K,
      δ (algebraMap (ZPoly K) (ZField K) g) =
        libZEulerDeriv K (algebraMap (ZPoly K) (ZField K) g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      have h1 : algebraMap (ZPoly K) (ZField K) (MvPolynomial.C c) = algebraMap K (ZField K) c := rfl
      rw [h1, Derivation.map_algebraMap, Derivation.map_algebraMap]
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p k ihp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, ihp]
      have hk : δ (algebraMap (ZPoly K) (ZField K) (MvPolynomial.X k)) =
          libZEulerDeriv K (algebraMap (ZPoly K) (ZField K) (MvPolynomial.X k)) :=
        (hδ k).trans (libZEulerDeriv_zVar K k).symm
      rw [hk]
  ext f
  obtain ⟨a, b, hb, rfl⟩ := zField_eq_div_main f
  have hbF : algebraMap (ZPoly K) (ZField K) b ≠ 0 :=
    (map_ne_zero_iff (algebraMap (ZPoly K) (ZField K))
      (IsFractionRing.injective (ZPoly K) (ZField K))).mpr hb
  set x := algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b
  have hmul : x * algebraMap (ZPoly K) (ZField K) b = algebraMap (ZPoly K) (ZField K) a :=
    div_mul_cancel₀ _ hbF
  have h1 := congrArg δ hmul
  have h2 := congrArg (libZEulerDeriv K) hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpoly a, hpoly b] at h1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have hsub : algebraMap (ZPoly K) (ZField K) b * (δ x - libZEulerDeriv K x) = 0 := by
    rw [mul_sub]; exact sub_eq_zero.mpr (add_left_cancel (h1.trans h2.symm))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hbF)

private lemma epcDeriv_isEpcDeriv (K : Type*) [Field K] :
    IsEpcDeriv K (libZEulerDeriv K) (libEpcDeriv K) := by
  have hlib : ∀ (y : FuchsArbitraryChar.EulerPrimClosure K) (ρ : K) (k : ℤ),
      ((FuchsArbitraryChar.epcDeriv y).coeff ρ).coeff k =
        FuchsArbitraryChar.zEulerDeriv ((y.coeff ρ).coeff (k + 1)) +
          (ρ + ((k + 1 : ℤ) : K)) • ((y.coeff ρ).coeff (k + 1)) := by
    intro y ρ k
    change ((FuchsArbitraryChar.epcXInv K * FuchsArbitraryChar.epcEulerDeriv y).coeff ρ).coeff k = _
    have hmul_xinv : ∀ w : FuchsArbitraryChar.EulerPrimClosure K,
        ((FuchsArbitraryChar.epcXInv K * w).coeff ρ).coeff k = (w.coeff ρ).coeff (k + 1) := by
      intro w
      have hw : w = ∑ τ ∈ w.coeff.support, FuchsArbitraryChar.epcTerm τ (w.coeff τ) :=
        (AddMonoidAlgebra.sum_coeff_single w).symm
      conv_lhs => rw [hw, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [HahnSeries.coeff_sum]
      by_cases hρ : ρ ∈ w.coeff.support
      · rw [Finset.sum_eq_single ρ]
        · unfold FuchsArbitraryChar.epcXInv FuchsArbitraryChar.epcTerm
          rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same, FuchsArbitraryChar.hahn_coeff_single_mul, one_mul, sub_neg_eq_add]
        · intro τ _ hne
          unfold FuchsArbitraryChar.epcXInv FuchsArbitraryChar.epcTerm
          rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hne.symm, HahnSeries.coeff_zero]
        · intro hn; exact absurd hρ hn
      · rw [Finsupp.notMem_support_iff.mp hρ, HahnSeries.coeff_zero]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        have hne : ρ ≠ τ := fun heq => hρ (heq ▸ hτ)
        unfold FuchsArbitraryChar.epcXInv FuchsArbitraryChar.epcTerm
        rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hne, HahnSeries.coeff_zero]
    rw [hmul_xinv, FuchsArbitraryChar.epcEulerDeriv_coeff, HahnSeries.coeff_add,
      FuchsArbitraryChar.zLaurentEulerDeriv_coeff, HahnSeries.coeff_smul,
      add_assoc, ← add_smul, add_comm ((k + 1 : ℤ) : K) ρ]
  exact hlib

private lemma eq_epcDeriv {K : Type*} [Field K]
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D) :
    D = libEpcDeriv K := by
  have hδeq := eq_zEulerDeriv δ hδ
  subst hδeq
  ext y ρ k
  exact (hD y ρ k).trans (epcDeriv_isEpcDeriv K y ρ k).symm

private lemma eq_epcConstants {K : Type*} [Field K]
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (C : Subalgebra K (EulerPrimClosure K))
    (hDeq : D = libEpcDeriv K) (hC : IsEpcConstants K D C) :
    C = libEpcConstants K := by
  subst hDeq
  ext y
  exact hC y

private lemma libEpcCoeffSeries_spec {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (j : ℕ) :
    IsEpcCoeffSeries K L j (libEpcCoeffSeries L j) := by
  refine ⟨?_, ?_⟩
  · intro σ hσ
    have h : (FuchsArbitraryChar.epcCoeffSeries (toLibOp L) j).coeff σ = 0 :=
      FuchsArbitraryChar.epcTerm_coeff_ne (Ne.symm hσ) _
    exact h
  · intro k
    have h : ((FuchsArbitraryChar.epcCoeffSeries (toLibOp L) j).coeff 0).coeff k =
        if 0 ≤ k then algebraMap K (FuchsArbitraryChar.ZField K) ((toLibOp L).coeff k.toNat j) else 0 := by
      change ((FuchsArbitraryChar.epcTerm 0 _).coeff 0).coeff k = _
      rw [FuchsArbitraryChar.epcTerm_coeff_eq]
    exact h

private lemma eq_epcOpApply {K : Type*} [Field K]
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (L : ShiftZeroDiffOp K) (op : EulerPrimClosure K →ₗ[K] EulerPrimClosure K)
    (hDeq : D = libEpcDeriv K) (hop : IsEpcOpApply K D L op) :
    op = libEpcApplyOp L := by
  subst hDeq
  obtain ⟨ps, hps, hop_eq⟩ := hop
  have hps_eq : ∀ j, ps j = libEpcCoeffSeries L j := by
    intro j
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext k
    by_cases hσ : σ = 0
    · subst hσ
      exact ((hps j).2 k).trans ((libEpcCoeffSeries_spec L j).2 k).symm
    · rw [(hps j).1 σ hσ, (libEpcCoeffSeries_spec L j).1 σ hσ]
  apply LinearMap.ext; intro y
  rw [hop_eq]
  change _ = ∑ j ∈ range (L.order + 1),
    libEpcCoeffSeries L j * (epcX K) ^ j * (libEpcDeriv K : EulerPrimClosure K → EulerPrimClosure K)^[j] y
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hps_eq j]

private lemma epcApplyOp_isEpcOpApply {K : Type*} [Field K] (L : ShiftZeroDiffOp K) :
    IsEpcOpApply K (libEpcDeriv K) L (libEpcApplyOp L) :=
  ⟨libEpcCoeffSeries L, fun j => libEpcCoeffSeries_spec L j, fun _ => rfl⟩

private lemma zPolyPyrDerivFun_eq {K : Type*} [Field K] (p : ℕ) (g : ZPoly K) :
    zPolyPyrDerivFun p g = FuchsArbitraryChar.zPolyPyrDeriv p g :=
  rfl

private lemma charPApplyOpFun_eq {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (L M : ShiftZeroDiffOp K) (ρ : K) (f : FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ) :
    charPApplyOpFun p M ρ (fun k => (f k).1) =
      fun k => (FuchsArbitraryChar.charPApplyOp hp (toLibOp L) (toLibOp M) ρ f k).1 := by
  funext n
  rfl

private def truncCharPF {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) :
    (ℕ → ZPoly K) →ₗ[K] FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ where
  toFun f k :=
    ⟨by classical
        exact ∑ d ∈ (f k).support,
          if InPyramidSet p L ρ k d then MvPolynomial.monomial d ((f k).coeff d) else 0, by
      classical
      refine Submodule.sum_mem _ fun d _ => ?_
      split_ifs with hd
      · exact FuchsArbitraryChar.monomial_mem_pyramidPoly (L := toLibOp L) hd _
      · exact (FuchsArbitraryChar.PyramidPoly K p (toLibOp L) ρ k).zero_mem⟩
  map_add' f₁ f₂ := by
    classical
    funext k; apply Subtype.ext
    let s := (f₁ k).support ∪ (f₂ k).support
    have hrew : ∀ (h : ZPoly K) (hs : h.support ⊆ s),
        (∑ d ∈ h.support, if InPyramidSet p L ρ k d then MvPolynomial.monomial d (h.coeff d) else 0) =
        ∑ d ∈ s, if InPyramidSet p L ρ k d then MvPolynomial.monomial d (h.coeff d) else 0 := by
      intro h hs
      refine Finset.sum_subset hs fun d _ hnot => ?_
      have hz : h.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      split_ifs <;> simp [hz]
    change (∑ d ∈ ((f₁ + f₂) k).support,
        if InPyramidSet p L ρ k d then MvPolynomial.monomial d (((f₁ + f₂) k).coeff d) else 0) =
      (∑ d ∈ (f₁ k).support,
        if InPyramidSet p L ρ k d then MvPolynomial.monomial d ((f₁ k).coeff d) else 0) +
      (∑ d ∈ (f₂ k).support,
        if InPyramidSet p L ρ k d then MvPolynomial.monomial d ((f₂ k).coeff d) else 0)
    simp only [Pi.add_apply]
    rw [hrew (f₁ k + f₂ k) MvPolynomial.support_add, hrew (f₁ k) Finset.subset_union_left,
      hrew (f₂ k) Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    · simp
  map_smul' c f := by
    classical
    funext k; apply Subtype.ext
    change (∑ d ∈ ((c • f) k).support,
        if InPyramidSet p L ρ k d then MvPolynomial.monomial d (((c • f) k).coeff d) else 0) =
      c • (∑ d ∈ (f k).support,
        if InPyramidSet p L ρ k d then MvPolynomial.monomial d ((f k).coeff d) else 0)
    simp only [Pi.smul_apply]
    have hsub : (c • f k).support ⊆ (f k).support := MvPolynomial.support_smul
    rw [Finset.smul_sum, Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · rw [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial]
      · simp
    · intro d _ hnot
      have hz : (c • f k).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hz
      split_ifs <;> simp [hz]

private lemma truncCharPF_val_of_mem {K : Type*} [Field K] {p : ℕ} {L : ShiftZeroDiffOp K} {ρ : K}
    {f : ℕ → ZPoly K} (hf : InCharPFSpace p L ρ f) :
    (fun k => (truncCharPF p L ρ f k).1) = f := by
  classical
  funext k
  change (∑ d ∈ (f k).support,
    if InPyramidSet p L ρ k d then MvPolynomial.monomial d ((f k).coeff d) else 0) = f k
  conv_rhs => rw [MvPolynomial.as_sum (f k)]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [hf k d hd, ↓reduceIte]

private def valCharPF {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) :
    FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ →ₗ[K] (ℕ → ZPoly K) where
  toFun f k := (f k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Proofs of All 21 Target Theorems of `Challenge.lean` -/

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
      (∀ f : E, ℓ (v f) = ℓ₀ f) :=
  ⟨_, _, FuchsArbitraryChar.perturbation_lemma_banach ℓ ℓ₀ t s hdecomp hright hC0 hC1 hbound⟩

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
      (∀ f n, (∀ k < n, f k = 0) → v f n = f n) :=
  ⟨_, _, FuchsArbitraryChar.perturbation_lemma_graded ℓ ℓ₀ t s hdecomp hright hinc⟩

theorem rootMultiplicity_eq_iff_hasseDeriv {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    (a : K) (m : ℕ) :
    P.rootMultiplicity a = m ↔
      (∀ i < m, (hasseDeriv i P).eval a = 0) ∧ (hasseDeriv m P).eval a ≠ 0 :=
  FuchsArbitraryChar.rootMultiplicity_eq_iff_hasseDeriv hP a m

theorem normal_form_theorem_charZero_formal {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ u v : LogSeries K →ₗ[K] LogSeries K,
      (∀ f, InCharZeroFSpace L ρ₀ f → InCharZeroFSpace L ρ₀ (u f) ∧ InCharZeroFSpace L ρ₀ (v f)) ∧
      (∀ f, InCharZeroFSpace L ρ₀ f → u (v f) = f ∧ v (u f) = f) ∧
      (∀ f, InCharZeroFSpace L ρ₀ f → applyOpFun L.initialForm ρ₀ (u f) = applyOpFun L ρ₀ f) ∧
      (∀ f, InCharZeroFSpace L ρ₀ f → applyOpFun L ρ₀ (v f) = applyOpFun L.initialForm ρ₀ f) ∧
      (∀ f n, InCharZeroFSpace L ρ₀ f → (∀ k < n, f k = 0) → v f n = f n) := by
  let val := FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
  let tr := truncLogSeries L ρ₀
  let U := FuchsArbitraryChar.charZeroNormalFormU (toLibOp L) ρ₀
  let V := FuchsArbitraryChar.charZeroNormalFormV (toLibOp L) ρ₀
  have hnft := FuchsArbitraryChar.normal_form_theorem_charZero_formal (L := toLibOp L) hχ ρ₀
  have htr_val : ∀ g : FuchsArbitraryChar.CharZeroFSpace (toLibOp L) ρ₀, tr (val g) = g := by
    intro g; apply FuchsArbitraryChar.charZeroFSpaceVal_injective
    exact truncLogSeries_val_of_mem fun k i hi => (g k).2 i hi
  refine ⟨val.comp (U.comp tr), val.comp (V.comp tr), ?_, ?_, ?_, ?_, ?_⟩
  · intro f _
    exact ⟨fun k i hi => (U (tr f) k).2 i hi, fun k i hi => (V (tr f) k).2 i hi⟩
  · intro f hf
    dsimp only [LinearMap.comp_apply, val, tr, U, V]
    rw [htr_val, htr_val, hnft.1, hnft.2.1, truncLogSeries_val_of_mem hf]
    exact ⟨rfl, rfl⟩
  · intro f hf
    simp only [LinearMap.comp_apply, applyOpFun_eq]
    have h1 := hnft.2.2.1 (tr f)
    funext n
    have hn : FuchsArbitraryChar.applyOp (toLibOp L).initialForm ρ₀ (val (U (tr f))) n =
        FuchsArbitraryChar.applyOp (toLibOp L) ρ₀ (val (tr f)) n :=
      congrArg Subtype.val (congrFun h1 n)
    rw [truncLogSeries_val_of_mem hf] at hn
    exact hn
  · intro f hf
    simp only [LinearMap.comp_apply, applyOpFun_eq]
    have h1 := hnft.2.2.2.1 (tr f)
    funext n
    have hn : FuchsArbitraryChar.applyOp (toLibOp L) ρ₀ (val (V (tr f))) n =
        FuchsArbitraryChar.applyOp (toLibOp L).initialForm ρ₀ (val (tr f)) n :=
      congrArg Subtype.val (congrFun h1 n)
    rw [truncLogSeries_val_of_mem hf] at hn
    exact hn
  · intro f n hf hvan
    simp only [LinearMap.comp_apply]
    have htr_van : ∀ k < n, tr f k = 0 := by
      intro k hk
      apply Subtype.ext
      have := congrFun (truncLogSeries_val_of_mem hf) k
      simpa [FuchsArbitraryChar.charZeroFSpaceVal, hvan k hk] using this
    have hlead := congrArg Subtype.val (hnft.2.2.2.2 (tr f) n htr_van)
    have hfn := congrFun (truncLogSeries_val_of_mem hf) n
    exact hlead.trans hfn

theorem fuchs_frobenius_coset_basis_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ y : EulerSolIdx L ρ₀ → LogSeries K,
      (∀ idx, InCharZeroFSpace L ρ₀ (y idx) ∧ applyOpFun L ρ₀ (y idx) = 0) ∧
      LinearIndependent K y ∧
      (∀ f : LogSeries K, InCharZeroFSpace L ρ₀ f → applyOpFun L ρ₀ f = 0 →
        f ∈ Submodule.span K (Set.range y)) ∧
      (∀ idx, (∀ n < idx.1.1, y idx n = 0) ∧ y idx idx.1.1 = Polynomial.X ^ idx.1.2) := by
  let val := FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
  have hbas := FuchsArbitraryChar.fuchs_frobenius_coset_basis_charZero (L := toLibOp L) hχ ρ₀
  let y : EulerSolIdx L ρ₀ → LogSeries K := fun idx => val (FuchsArbitraryChar.fuchsFrobeniusSol (toLibOp L) ρ₀ idx)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro idx
    refine ⟨fun k i hi => (FuchsArbitraryChar.fuchsFrobeniusSol (toLibOp L) ρ₀ idx k).2 i hi, ?_⟩
    rw [applyOpFun_eq]
    funext n
    exact congrArg Subtype.val (congrFun (hbas.1 idx) n)
  · exact hbas.2.1.map' val (LinearMap.ker_eq_bot.mpr (FuchsArbitraryChar.charZeroFSpaceVal_injective _ _))
  · intro f hf hop
    let g : FuchsArbitraryChar.CharZeroFSpace (toLibOp L) ρ₀ := fun k => ⟨f k, hf k⟩
    have hg0 : FuchsArbitraryChar.applyOpOnF (toLibOp L) (toLibOp L) ρ₀ g = 0 := by
      funext n; apply Subtype.ext
      change FuchsArbitraryChar.applyOp (toLibOp L) ρ₀ f n = 0
      rw [← applyOpFun_eq]
      exact congrFun hop n
    have hmem := hbas.2.2.1 g hg0
    have hmap : val g ∈ Submodule.map val
        (Submodule.span K (Set.range (FuchsArbitraryChar.fuchsFrobeniusSol (toLibOp L) ρ₀))) :=
      Submodule.mem_map_of_mem hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  · intro idx
    refine ⟨fun n hn => congrArg Subtype.val ((hbas.2.2.2 idx).1 n hn), (hbas.2.2.2 idx).2⟩

theorem fuchs_frobenius_full_dimension_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (bases : Finset K)
    (hdisj : ∀ ρ₁ ∈ bases, ∀ ρ₂ ∈ bases, ρ₁ ≠ ρ₂ → ∀ k₁ k₂ : ℕ, ρ₁ + (k₁ : K) ≠ ρ₂ + (k₂ : K))
    (hcover : ∀ a ∈ (indicialPoly L).roots, ∃ ρ₀ ∈ bases, ∃ k : ℕ, ρ₀ + (k : K) = a) :
    ∑ ρ₀ ∈ bases, Nat.card (EulerSolIdx L ρ₀) = L.order := by
  have hχ : FuchsArbitraryChar.indicialPoly (toLibOp L) ≠ 0 :=
    FuchsArbitraryChar.indicialPoly_ne_zero_of_isRegularSingular (L := toLibOp L) hreg
  have h := FuchsArbitraryChar.fuchs_frobenius_full_dimension_charZero (L := toLibOp L) hreg hsplit bases hdisj hcover
  refine (Finset.sum_congr rfl fun ρ₀ _ => ?_).trans h
  let : Fintype (EulerSolIdx L ρ₀) := @Fintype.ofFinite _ (FuchsArbitraryChar.eulerSolIdx_finite hχ ρ₀)
  exact Nat.card_eq_fintype_card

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
        applyOpPureFun L ρ₀ (v e_k) = 0 ∧ (∀ n < k, v e_k n = 0) ∧ v e_k k = 1) :=
  ⟨_, _, FuchsArbitraryChar.apparent_singularities_charZero_formal (toLibOp L) ρ₀ hIm⟩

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
  have hχ : FuchsArbitraryChar.indicialPoly (toLibOp L) ≠ 0 :=
    FuchsArbitraryChar.indicialPoly_ne_zero_of_isRegularSingular (L := toLibOp L) hreg
  have hnft := FuchsArbitraryChar.normal_form_theorem_charZero_formal (L := toLibOp L) hχ ρ₀
  obtain ⟨s, C, hs0, hsr, hC0, hC1, uB, vB, huv, hvu, hu_dec, _, hv_op, _⟩ :=
    FuchsArbitraryChar.convergent_normal_form_charZero (L := toLibOp L) hreg hconv ρ₀
  let proj := projBanachCLM L ρ₀
  let emb : FuchsArbitraryChar.CharZeroBanachSpace (toLibOp L) ρ₀ →L[ℂ] LogLpSpace L.order :=
    (FuchsArbitraryChar.CharZeroBanachSubmodule (toLibOp L) ρ₀).subtypeL
  have hproj_emb : ∀ g : FuchsArbitraryChar.CharZeroBanachSpace (toLibOp L) ρ₀, proj (emb g) = g := by
    intro g; apply Subtype.ext; exact projBanachCLM_val_of_mem g.2
  refine ⟨s, C, hs0, hsr, hC0, hC1, emb.comp (uB.comp proj), emb.comp (vB.comp proj), ?_, ?_, ?_, ?_⟩
  · intro f _
    exact ⟨(uB (proj f)).2, (vB (proj f)).2⟩
  · intro f hf
    simp only [ContinuousLinearMap.comp_apply, hproj_emb, huv, hvu]
    exact ⟨projBanachCLM_val_of_mem hf, projBanachCLM_val_of_mem hf⟩
  · intro f hf
    simp only [ContinuousLinearMap.comp_apply, applyOpFun_eq]
    have hdec_u : decodeBanachFun L s (emb (uB (proj f))) =
        FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
          (FuchsArbitraryChar.decodeBanach (toLibOp L) ρ₀ s (uB (proj f))) := rfl
    have hdec_f : decodeBanachFun L s f =
        FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
          (FuchsArbitraryChar.decodeBanach (toLibOp L) ρ₀ s (proj f)) := by
      conv_lhs => rw [← projBanachCLM_val_of_mem hf]
      rfl
    rw [hdec_u, hdec_f, hu_dec]
    funext n
    exact congrArg Subtype.val (congrFun (hnft.2.2.1 (FuchsArbitraryChar.decodeBanach (toLibOp L) ρ₀ s (proj f))) n)
  · intro f hf
    simp only [ContinuousLinearMap.comp_apply, applyOpFun_eq]
    have hdec_v : decodeBanachFun L s (emb (vB (proj f))) =
        FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
          (FuchsArbitraryChar.decodeBanach (toLibOp L) ρ₀ s (vB (proj f))) := rfl
    have hdec_f : decodeBanachFun L s f =
        FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
          (FuchsArbitraryChar.decodeBanach (toLibOp L) ρ₀ s (proj f)) := by
      conv_lhs => rw [← projBanachCLM_val_of_mem hf]
      rfl
    rw [hdec_v, hdec_f]
    funext n
    exact congrArg Subtype.val (congrFun (hv_op (proj f)) n)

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
  have hχ : FuchsArbitraryChar.indicialPoly (toLibOp L) ≠ 0 :=
    FuchsArbitraryChar.indicialPoly_ne_zero_of_isRegularSingular (L := toLibOp L) hreg
  obtain ⟨s, hs0, hsr, hconv_sol⟩ :=
    FuchsArbitraryChar.fuchs_frobenius_solutions_convergent_charZero (L := toLibOp L) hreg hconv ρ₀
  have hbas := FuchsArbitraryChar.fuchs_frobenius_coset_basis_charZero (L := toLibOp L) hχ ρ₀
  let val := FuchsArbitraryChar.charZeroFSpaceVal (toLibOp L) ρ₀
  let y : EulerSolIdx L ρ₀ → LogSeries ℂ := fun idx =>
    val (FuchsArbitraryChar.fuchsFrobeniusSol (toLibOp L) ρ₀ idx)
  refine ⟨s, hs0, hsr, y, ?_, ?_, ?_, ?_, fun idx => hconv_sol idx⟩
  · intro idx
    refine ⟨fun k i hi => (FuchsArbitraryChar.fuchsFrobeniusSol (toLibOp L) ρ₀ idx k).2 i hi, ?_⟩
    rw [applyOpFun_eq]
    funext n
    exact congrArg Subtype.val (congrFun (hbas.1 idx) n)
  · exact hbas.2.1.map' val (LinearMap.ker_eq_bot.mpr (FuchsArbitraryChar.charZeroFSpaceVal_injective _ _))
  · intro f hf hop
    let g : FuchsArbitraryChar.CharZeroFSpace (toLibOp L) ρ₀ := fun k => ⟨f k, hf k⟩
    have hg0 : FuchsArbitraryChar.applyOpOnF (toLibOp L) (toLibOp L) ρ₀ g = 0 := by
      funext n; apply Subtype.ext
      change FuchsArbitraryChar.applyOp (toLibOp L) ρ₀ f n = 0
      rw [← applyOpFun_eq]
      exact congrFun hop n
    have hmem := hbas.2.2.1 g hg0
    have hmap : val g ∈ Submodule.map val
        (Submodule.span ℂ (Set.range (FuchsArbitraryChar.fuchsFrobeniusSol (toLibOp L) ρ₀))) :=
      Submodule.mem_map_of_mem hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  · intro idx
    exact ⟨fun n hn => congrArg Subtype.val ((hbas.2.2.2 idx).1 n hn), (hbas.2.2.2 idx).2⟩

theorem eulerPrimClosure_not_isDomain {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ a b : EulerPrimClosure K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 :=
  FuchsArbitraryChar.eulerPrimClosure_not_isDomain p

theorem mem_epcConstants_iff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D)
    (y : EulerPrimClosure K) :
    D y = 0 ↔
      ∀ (ρ : K) (k : ℤ), (y.coeff ρ).coeff k ≠ 0 →
        ρ + (k : K) = 0 ∧ IsZFieldPthPower p ((y.coeff ρ).coeff k) := by
  have hDeq := eq_epcDeriv δ D hδ hD
  subst hDeq
  exact FuchsArbitraryChar.mem_epcConstants_iff (p := p) y

theorem isField_epcConstants {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (δ : Derivation K (ZField K) (ZField K))
      (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
      (C : Subalgebra K (EulerPrimClosure K)),
      IsZEulerDeriv K δ ∧ IsEpcDeriv K δ D ∧ IsEpcConstants K D C ∧ IsField C :=
  ⟨libZEulerDeriv K, libEpcDeriv K, libEpcConstants K,
    fun k => libZEulerDeriv_zVar K k, epcDeriv_isEpcDeriv K, fun _ => Iff.rfl,
    FuchsArbitraryChar.isField_epcConstants p⟩

theorem zEulerDeriv_iterate_zMonom_order {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (δ : Derivation K (ZField K) (ZField K)) (hδ : IsZEulerDeriv K δ) (α : ℕ →₀ ℤ) :
    ((δ : ZField K → ZField K)^[eVal p α] (zMonom K α) ≠ 0) ∧
    (∀ j, eVal p α < j → (δ : ZField K → ZField K)^[j] (zMonom K α) = 0) := by
  have hδeq := eq_zEulerDeriv δ hδ
  subst hδeq
  exact FuchsArbitraryChar.zEulerDeriv_iterate_zMonom_order (p := p) α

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
  have hDeq := eq_epcDeriv δ D hδ hD
  have hCeq := eq_epcConstants D C hDeq hC
  have hop_eq := eq_epcOpApply D L.initialForm op₀ hDeq hop₀
  subst hCeq; subst hop_eq
  have hχ : FuchsArbitraryChar.indicialPoly (toLibOp L) ≠ 0 :=
    FuchsArbitraryChar.indicialPoly_ne_zero_of_isRegularSingular (L := toLibOp L) hreg
  let : Fintype (CharPEulerIdx L) := @Fintype.ofFinite _ (FuchsArbitraryChar.charPEulerIdx_finite hχ)
  obtain ⟨hsol, hli, hspan, hcard⟩ := FuchsArbitraryChar.euler_solutions_charP (L := toLibOp L) p hreg hsplit
  exact ⟨FuchsArbitraryChar.eulerBasisCharP p (toLibOp L), hsol, hli, hspan, Nat.card_eq_fintype_card.trans hcard⟩

theorem epcApplyOp_embedCharPFSpace {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L M : ShiftZeroDiffOp K) (ρ : K) (f : ℕ → ZPoly K) (hf : InCharPFSpace p L ρ f)
    (δ : Derivation K (ZField K) (ZField K))
    (D : Derivation K (EulerPrimClosure K) (EulerPrimClosure K))
    (opM : EulerPrimClosure K →ₗ[K] EulerPrimClosure K)
    (hδ : IsZEulerDeriv K δ) (hD : IsEpcDeriv K δ D) (hopM : IsEpcOpApply K D M opM)
    (yf : EulerPrimClosure K) (hyf : IsCharPFEmbed ρ f yf) :
    InCharPFSpace p L ρ (charPApplyOpFun p M ρ f) ∧
    IsCharPFEmbed ρ (charPApplyOpFun p M ρ f) (opM yf) := by
  have hDeq := eq_epcDeriv δ D hδ hD
  have hop_eq := eq_epcOpApply D M opM hDeq hopM
  subst hop_eq
  let fF : FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ := fun k => ⟨f k, hf k⟩
  have hemb_eq : ∀ (g : FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ) (k : ℤ),
      ((libEmbedCharPFSpace p L ρ g).coeff ρ).coeff k =
        if 0 ≤ k then algebraMap (ZPoly K) (ZField K) (g k.toNat).1 else 0 :=
    fun g k => FuchsArbitraryChar.embedCharPFSpace_coeff_eq p (toLibOp L) ρ g k
  have hemb_ne : ∀ (g : FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ) {σ : K}, σ ≠ ρ →
      (libEmbedCharPFSpace p L ρ g).coeff σ = 0 :=
    fun g _ hσ => FuchsArbitraryChar.embedCharPFSpace_coeff_ne p (toLibOp L) (Ne.symm hσ) g
  have hyf_eq : yf = libEmbedCharPFSpace p L ρ fF := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext k
    by_cases hσ : σ = ρ
    · subst hσ
      exact (hyf.2 k).trans (hemb_eq fF k).symm
    · rw [hyf.1 σ hσ, hemb_ne fF hσ]
  have hclosed : libEpcApplyOp M (libEmbedCharPFSpace p L ρ fF) =
      libEmbedCharPFSpace p L ρ (FuchsArbitraryChar.charPApplyOp (Fact.out : p.Prime).pos
        (toLibOp L) (toLibOp M) ρ fF) :=
    FuchsArbitraryChar.epcApplyOp_embedCharPFSpace (p := p) (toLibOp L) (toLibOp M) ρ fF
  have hfun_eq : charPApplyOpFun p M ρ f =
      fun k => (FuchsArbitraryChar.charPApplyOp (Fact.out : p.Prime).pos (toLibOp L) (toLibOp M) ρ fF k).1 :=
    charPApplyOpFun_eq (Fact.out : p.Prime).pos L M ρ fF
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun_eq]
    intro k d hd
    exact (FuchsArbitraryChar.charPApplyOp (Fact.out : p.Prime).pos (toLibOp L) (toLibOp M) ρ fF k).2 d hd
  · intro σ hσ
    rw [hyf_eq, hclosed]
    exact hemb_ne _ hσ
  · intro k
    rw [hyf_eq, hclosed, hemb_eq, hfun_eq]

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
  let val := valCharPF p L ρ
  let tr := truncCharPF p L ρ
  let U := FuchsArbitraryChar.charPNormalFormU (p := p) (L := toLibOp L) hχ ρ
  let V := FuchsArbitraryChar.charPNormalFormV (p := p) (L := toLibOp L) hχ ρ
  have hnft := FuchsArbitraryChar.normal_form_theorem_charP (p := p) (L := toLibOp L) hχ ρ
  have htr_val : ∀ g : FuchsArbitraryChar.CharPFSpace K p (toLibOp L) ρ, tr (val g) = g := by
    intro g; funext k; apply Subtype.ext
    exact congrFun (truncCharPF_val_of_mem fun r d hd => (g r).2 d hd) k
  refine ⟨val.comp (U.comp tr), val.comp (V.comp tr), ?_, ?_, ?_, ?_, ?_⟩
  · intro f _
    exact ⟨fun k d hd => (U (tr f) k).2 d hd, fun k d hd => (V (tr f) k).2 d hd⟩
  · intro f hf
    dsimp only [LinearMap.comp_apply, val, tr, U, V]
    rw [htr_val, htr_val, hnft.1, hnft.2.1]
    exact ⟨truncCharPF_val_of_mem hf, truncCharPF_val_of_mem hf⟩
  · intro f hf
    dsimp only [LinearMap.comp_apply, val]
    have h1 := charPApplyOpFun_eq (Fact.out : p.Prime).pos L L.initialForm ρ (U (tr f))
    have h2 := charPApplyOpFun_eq (Fact.out : p.Prime).pos L L ρ (tr f)
    have htr_f : (fun k => (tr f k).1) = f := truncCharPF_val_of_mem hf
    rw [htr_f] at h2
    exact h1.trans ((congrArg (fun g => fun k => (g k).1) (hnft.2.2.1 (tr f))).trans h2.symm)
  · intro f hf
    dsimp only [LinearMap.comp_apply, val]
    have h1 := charPApplyOpFun_eq (Fact.out : p.Prime).pos L L ρ (V (tr f))
    have h2 := charPApplyOpFun_eq (Fact.out : p.Prime).pos L L.initialForm ρ (tr f)
    have htr_f : (fun k => (tr f k).1) = f := truncCharPF_val_of_mem hf
    rw [htr_f] at h2
    exact h1.trans ((congrArg (fun g => fun k => (g k).1) (hnft.2.2.2.1 (tr f))).trans h2.symm)
  · intro f n hf hvan
    simp only [LinearMap.comp_apply]
    have htr_van : ∀ k < n, tr f k = 0 := by
      intro k hk; apply Subtype.ext
      have := congrFun (truncCharPF_val_of_mem hf) k
      simpa [hvan k hk] using this
    have hlead := congrArg Subtype.val (hnft.2.2.2.2.1 (tr f) n htr_van)
    exact hlead.trans (congrFun (truncCharPF_val_of_mem hf) n)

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
  have hDeq := eq_epcDeriv δ D hδ hD
  have hCeq := eq_epcConstants D C hDeq hC
  have hop_eq := eq_epcOpApply D L op hDeq hop
  subst hCeq; subst hop_eq
  have hχ : FuchsArbitraryChar.indicialPoly (toLibOp L) ≠ 0 :=
    FuchsArbitraryChar.indicialPoly_ne_zero_of_isRegularSingular (L := toLibOp L) hreg
  have hth := FuchsArbitraryChar.fuchs_theorem_charP (L := toLibOp L) p hreg hsplit
  exact ⟨FuchsArbitraryChar.fuchsBasisCharP p hχ, hth⟩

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
  have hDeq := eq_epcDeriv δ D hδ hD
  have hop_eq := eq_epcOpApply D (expDiffOp (ZMod p)) op hDeq hop
  subst hop_eq
  exact ⟨FuchsArbitraryChar.expCharP p, FuchsArbitraryChar.expCharP_spec p⟩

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
  have hDeq := eq_epcDeriv δ D hδ hD
  have hCeq := eq_epcConstants D C hDeq hC
  have hop_eq := eq_epcOpApply D L op hDeq hop
  subst hCeq; subst hop_eq
  exact FuchsArbitraryChar.fuchs_theorem_charP_prime_field (L := toLibOp L) p hreg hsplit hprime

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
  obtain ⟨P₀, hP₀⟩ := FuchsArbitraryChar.grothendieck_p_curvature_implies_bezivin (toLibOp L) n y hsol hind
  refine ⟨P₀, fun p _ hp δ D C op hδ hD hC hop => ?_⟩
  have hDeq := eq_epcDeriv δ D hδ hD
  have hCeq := eq_epcConstants D C hDeq hC
  have hop_eq := eq_epcOpApply D (L.map (Int.castRingHom (ZMod p))) op hDeq hop
  subst hCeq; subst hop_eq
  obtain ⟨hsol_p, hind_p⟩ := hP₀ p hp
  refine ⟨fun i => FuchsArbitraryChar.epcEmbedPureSeries (fun k => (y i k : ZMod p)), fun i => ⟨?_, ?_⟩,
    hsol_p, hind_p⟩
  · intro σ hσ; exact FuchsArbitraryChar.epcEmbedPureSeries_coeff_ne _ (Ne.symm hσ)
  · intro k; exact FuchsArbitraryChar.epcEmbedPureSeries_coeff_zero _ k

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
  have hmodp_lib : ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      ∃ y : Fin (toLibOp L).order → FuchsArbitraryChar.EulerPrimClosure (ZMod p),
        (∀ i, FuchsArbitraryChar.epcApplyOp ((toLibOp L).map (Int.castRingHom (ZMod p))) (y i) = 0) ∧
        LinearIndependent (FuchsArbitraryChar.epcConstants (ZMod p)) y ∧
        (∀ i σ k, ∃ c : ZMod p, ((y i).coeff σ).coeff k =
          algebraMap (ZMod p) (FuchsArbitraryChar.ZField (ZMod p)) c) := by
    obtain ⟨P₀, hP₀⟩ := hmodp
    refine ⟨P₀, fun p _ hp => hP₀ p hp (libZEulerDeriv (ZMod p)) (libEpcDeriv (ZMod p))
      (libEpcConstants (ZMod p))
      (libEpcApplyOp (L.map (Int.castRingHom (ZMod p))))
      (fun k => libZEulerDeriv_zVar (ZMod p) k)
      (epcDeriv_isEpcDeriv (ZMod p)) (fun _ => Iff.rfl)
      (epcApplyOp_isEpcOpApply (L.map (Int.castRingHom (ZMod p))))⟩
  let Lℚ := (toLibOp L).map (Int.castRingHom ℚ)
  have hχℚ : FuchsArbitraryChar.indicialPoly Lℚ ≠ 0 :=
    FuchsArbitraryChar.indicialPoly_ne_zero_of_isRegularSingular hreg
  have hρ_pos : 0 < (FuchsArbitraryChar.indicialPoly Lℚ).rootMultiplicity (ρ + ((0 : ℕ) : ℚ)) := by
    simpa using (Polynomial.rootMultiplicity_pos hχℚ).mpr hρ
  let seed : FuchsArbitraryChar.CharZeroFSpace Lℚ ρ :=
    FuchsArbitraryChar.eulerBasisElem Lℚ ρ ⟨(0, 0), hρ_pos⟩
  let f : FuchsArbitraryChar.CharZeroFSpace Lℚ ρ :=
    FuchsArbitraryChar.charZeroNormalFormV Lℚ ρ seed
  have hf_deg : ∀ k : ℕ, (f k).1 ∈ FuchsArbitraryChar.PolyDegLT ℚ 1 :=
    FuchsArbitraryChar.honda_no_logarithms_of_mod_p_bases (toLibOp L) hreg hsplit hmodp_lib ρ hρ
  let a : ℕ → ℚ := fun k => (f k).1.coeff 0
  have hf_eq : FuchsArbitraryChar.charZeroFSpaceVal Lℚ ρ f = FuchsArbitraryChar.embedPureSeries a := by
    funext k
    change (f k).1 = Polynomial.C ((f k).1.coeff 0)
    ext r
    rw [Polynomial.coeff_C]
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [hr, ↓reduceIte]; exact hf_deg k r (by omega)
  have hnft := FuchsArbitraryChar.normal_form_theorem_charZero_formal hχℚ ρ
  refine ⟨a, ?_, ?_⟩
  · have h0 := hnft.2.2.2.2 seed 0 (fun _ hk => absurd hk (Nat.not_lt_zero _))
    have h0' : (f 0).1 = 1 := by simpa [f, seed, FuchsArbitraryChar.eulerBasisElem] using congrArg Subtype.val h0
    simp [a, h0']
  · have hker : FuchsArbitraryChar.applyOpOnF Lℚ Lℚ ρ f = 0 := by
      rw [hnft.2.2.2.1, FuchsArbitraryChar.eulerBasisElem_mem_ker hχℚ ρ ⟨(0, 0), hρ_pos⟩]
    have h1 : FuchsArbitraryChar.applyOp Lℚ ρ (FuchsArbitraryChar.embedPureSeries a) = 0 := by
      rw [← hf_eq]
      funext n
      exact congrArg Subtype.val (congrFun hker n)
    rw [FuchsArbitraryChar.applyOp_embedPureSeries] at h1
    funext n
    have hn : FuchsArbitraryChar.applyOpPure Lℚ ρ a n = 0 := by
      simpa [FuchsArbitraryChar.embedPureSeries] using
        congrArg (fun p : ℚ[X] => p.coeff 0) (congrFun h1 n)
    exact hn

end FuchsArbitraryChar.Main
end
