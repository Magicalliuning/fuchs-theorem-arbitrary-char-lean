module

public import FuchsArbitraryChar.CoreDefs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Euler–Primitive Closure & Pyramid Space Definitions
(`arXiv:2307.01712`, Sections 3–4)

Pure, theorem-free definitions shared verbatim between `Challenge.lean`, `Solution.lean`, and the
`FuchsArbitraryChar` library:
- `ZPoly`, `ZField`, `zVar`, `zEulerDeriv`, `ZLaurent`, `EulerPrimClosure`, `epcTerm`, `epcX`,
  `epcXInv`, `epcT`, `epcEulerDeriv`, `epcDeriv`, `epcConstants`, `IsZPolyPthPower`,
  `IsZFieldPthPower`, `epcEmbedPureSeries`;
- `zMonom`, `modP`, `eVal`, `epcCoeffSeries`, `epcApplyOp`, `CharPEulerIdx`;
- `xiBound`, `IsPyramid`, `InPyramidSet`, `stepIdxNat`, `PyramidSubmodule`, `PyramidPoly`,
  `zPolyPyrDeriv`, `eulerPyramidOp`, `CharPFSpace`, `charPApplyOp`, `embedCharPFSpace`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-! ### Part 1: Countable-Variable Polynomials `K[z]`, Rational Functions `K(z)`, and `δ_z` -/

/-- Polynomial ring `K[z_0, z_1, …]` (0-indexed; `X 0` is paper's `z_1`). -/
abbrev ZPoly (K : Type*) [CommRing K] := MvPolynomial ℕ K

/-- Rational function field `K(z_0, z_1, …) = Frac(K[z_0, z_1, …])`, wrapped as a `def` to
provide a unique canonical `Field` instance without `OreLocalization` instance diamonds. -/
def ZField (K : Type*) [Field K] : Type _ := FractionRing (ZPoly K)

instance (K : Type*) [Field K] : Field (ZField K) :=
  inferInstanceAs (Field (FractionRing (ZPoly K)))

instance (K : Type*) [Field K] : Algebra (ZPoly K) (ZField K) :=
  inferInstanceAs (Algebra (ZPoly K) (FractionRing (ZPoly K)))

instance (K : Type*) [Field K] : Algebra K (ZField K) :=
  inferInstanceAs (Algebra K (FractionRing (ZPoly K)))

instance (K : Type*) [Field K] : IsScalarTower K (ZPoly K) (ZField K) :=
  inferInstanceAs (IsScalarTower K (ZPoly K) (FractionRing (ZPoly K)))

instance (K : Type*) [Field K] : IsFractionRing (ZPoly K) (ZField K) :=
  inferInstanceAs (IsFractionRing (ZPoly K) (FractionRing (ZPoly K)))

lemma zField_eq_div {K : Type*} [Field K] (f : ZField K) :
    ∃ a b : ZPoly K, b ≠ 0 ∧
      f = algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := ZPoly K) f
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩

/-- The `k`-th logarithm variable `z_k` inside `ZField K`. -/
def zVar (K : Type*) [Field K] (k : ℕ) : ZField K :=
  algebraMap (ZPoly K) (ZField K) (MvPolynomial.X k)

lemma zVar_ne_zero (K : Type*) [Field K] (k : ℕ) : zVar K k ≠ 0 := by
  unfold zVar
  intro h
  have hinj := IsFractionRing.injective (ZPoly K) (ZField K)
  have hX : (MvPolynomial.X k : ZPoly K) = 0 := hinj (by rw [map_zero]; exact h)
  exact MvPolynomial.X_ne_zero k hX

/-- Euler derivative `(x ∂)(z_k) = (z_0 ⋯ z_{k-1})⁻¹` inside `ZField K`. -/
def zEulerDerivVar (K : Type*) [Field K] (k : ℕ) : ZField K :=
  (∏ j ∈ range k, zVar K j)⁻¹

lemma zEulerDerivVar_zero (K : Type*) [Field K] : zEulerDerivVar K 0 = 1 := by
  simp [zEulerDerivVar]

lemma prod_zVar_ne_zero (K : Type*) [Field K] (s : Finset ℕ) :
    (∏ j ∈ s, zVar K j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zVar_ne_zero K j

/-- Support of variables appearing in a polynomial `p : ZPoly K`. -/
def zPolyVarSet {K : Type*} [CommRing K] (p : ZPoly K) : Finset ℕ :=
  p.support.biUnion Finsupp.support

lemma pderiv_eq_zero_of_not_mem_varSet {K : Type*} [CommRing K] {p : ZPoly K} {k : ℕ}
    (hk : k ∉ zPolyVarSet p) : MvPolynomial.pderiv k p = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv]
  change p.coeff (d + Finsupp.single k 1) * ((d k : K) + 1) = 0
  by_cases hmem : d + Finsupp.single k 1 ∈ p.support
  · exfalso
    apply hk
    refine Finset.mem_biUnion.mpr ⟨d + Finsupp.single k 1, hmem, ?_⟩
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]

/-- Underlying map of the Euler derivation `δ_z : K[z] → K(z)`. -/
def zPolyEulerDerivFun {K : Type*} [Field K] (p : ZPoly K) : ZField K :=
  ∑ k ∈ zPolyVarSet p,
    algebraMap (ZPoly K) (ZField K) (MvPolynomial.pderiv k p) * zEulerDerivVar K k

lemma zPolyEulerDerivFun_eq_sum {K : Type*} [Field K] (p : ZPoly K) {S : Finset ℕ}
    (hS : zPolyVarSet p ⊆ S) :
    zPolyEulerDerivFun p =
      ∑ k ∈ S, algebraMap (ZPoly K) (ZField K) (MvPolynomial.pderiv k p) * zEulerDerivVar K k := by
  unfold zPolyEulerDerivFun
  refine Finset.sum_subset hS fun k _ hk => ?_
  rw [pderiv_eq_zero_of_not_mem_varSet hk, map_zero, zero_mul]

lemma algebraMap_smul_zField {K : Type*} [Field K] (c : K) (p : ZPoly K) :
    algebraMap (ZPoly K) (ZField K) (c • p) = c • algebraMap (ZPoly K) (ZField K) p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul,
    IsScalarTower.algebraMap_apply K (ZPoly K) (ZField K)]

/-- Euler derivation `δ_z : K[z] → K(z)` satisfying `δ_z(z_k) = (z_0 ⋯ z_{k-1})⁻¹`. -/
def zPolyEulerDeriv {K : Type*} [Field K] : Derivation K (ZPoly K) (ZField K) where
  toFun := zPolyEulerDerivFun
  map_add' p q := by
    let S := zPolyVarSet (p + q) ∪ zPolyVarSet p ∪ zPolyVarSet q
    have h1 : zPolyVarSet (p + q) ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
    have h2 : zPolyVarSet p ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
    have h3 : zPolyVarSet q ⊆ S := Finset.subset_union_right
    rw [zPolyEulerDerivFun_eq_sum (p + q) h1, zPolyEulerDerivFun_eq_sum p h2,
      zPolyEulerDerivFun_eq_sum q h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_add, add_mul]
  map_smul' c p := by
    let S := zPolyVarSet (c • p) ∪ zPolyVarSet p
    rw [zPolyEulerDerivFun_eq_sum (c • p) Finset.subset_union_left,
      zPolyEulerDerivFun_eq_sum p Finset.subset_union_right,
      RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(MvPolynomial.pderiv k).map_smul, algebraMap_smul_zField, smul_mul_assoc]
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    unfold zPolyEulerDerivFun
    refine Finset.sum_eq_zero fun k _ => by simp
  leibniz' p q := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    let S := zPolyVarSet (p * q) ∪ zPolyVarSet p ∪ zPolyVarSet q
    have h1 : zPolyVarSet (p * q) ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
    have h2 : zPolyVarSet p ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
    have h3 : zPolyVarSet q ⊆ S := Finset.subset_union_right
    rw [zPolyEulerDerivFun_eq_sum (p * q) h1, zPolyEulerDerivFun_eq_sum p h2,
      zPolyEulerDerivFun_eq_sum q h3,
      Algebra.smul_def, Algebra.smul_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, add_mul]
    ring

lemma zPolyEulerDeriv_apply {K : Type*} [Field K] (p : ZPoly K) :
    zPolyEulerDeriv p = zPolyEulerDerivFun p := rfl

lemma zPolyEulerDeriv_X {K : Type*} [Field K] (k : ℕ) :
    zPolyEulerDeriv (MvPolynomial.X k : ZPoly K) = zEulerDerivVar K k := by
  have hsub : zPolyVarSet (MvPolynomial.X k : ZPoly K) ⊆ {k} := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨d, hd, hjd⟩
    have hd' : d = Finsupp.single k 1 := by
      have h1 : (MvPolynomial.X k : ZPoly K).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_X] at h1
      by_contra hne
      exact h1 (by simp [Ne.symm hne])
    rw [hd', Finsupp.mem_support_iff] at hjd
    by_cases hjk : j = k
    · simp [hjk]
    · exfalso; exact hjd (Finsupp.single_eq_of_ne hjk)
  rw [zPolyEulerDeriv_apply, zPolyEulerDerivFun_eq_sum _ hsub]
  simp

lemma algebraMap_zPoly_ne_zero {K : Type*} [Field K] {b : ZPoly K} (hb : b ≠ 0) :
    algebraMap (ZPoly K) (ZField K) b ≠ 0 := by
  intro h
  exact hb (IsFractionRing.injective (ZPoly K) (ZField K) (by rw [map_zero]; exact h))

/-- Extension of `δ_z` to `ZField K = Frac(K[z])` via the quotient rule. -/
def zEulerDerivFun {K : Type*} [Field K] (f : ZField K) : ZField K :=
  Localization.liftOn (f : FractionRing (ZPoly K))
    (fun (a : ZPoly K) (b : nonZeroDivisors (ZPoly K)) =>
      (zPolyEulerDeriv a * algebraMap (ZPoly K) (ZField K) b.1 -
        algebraMap (ZPoly K) (ZField K) a * zPolyEulerDeriv b.1) /
      (algebraMap (ZPoly K) (ZField K) b.1) ^ 2)
    (by
      intro r₁ r₂ s₁ s₂ hr
      rw [Localization.r_iff_exists] at hr
      obtain ⟨c, hc⟩ := hr
      have hc0 : c.1 ≠ 0 := nonZeroDivisors.ne_zero c.2
      have heq : s₂.1 * r₁ = s₁.1 * r₂ := mul_left_cancel₀ hc0 (by simpa [mul_assoc] using hc)
      have hd := congrArg zPolyEulerDeriv heq
      rw [Derivation.leibniz, Derivation.leibniz, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def, Algebra.smul_def] at hd
      have hs₁ := algebraMap_zPoly_ne_zero (K := K) (nonZeroDivisors.ne_zero s₁.2)
      have hs₂ := algebraMap_zPoly_ne_zero (K := K) (nonZeroDivisors.ne_zero s₂.2)
      have heqF : algebraMap (ZPoly K) (ZField K) s₂.1 * algebraMap (ZPoly K) (ZField K) r₁ =
          algebraMap (ZPoly K) (ZField K) s₁.1 * algebraMap (ZPoly K) (ZField K) r₂ := by
        rw [← map_mul, ← map_mul, heq]
      field_simp [hs₁, hs₂]
      linear_combination
        algebraMap (ZPoly K) (ZField K) s₁.1 * algebraMap (ZPoly K) (ZField K) s₂.1 * hd -
        algebraMap (ZPoly K) (ZField K) s₁.1 * zPolyEulerDeriv s₂.1 * heqF -
        zPolyEulerDeriv s₁.1 * algebraMap (ZPoly K) (ZField K) s₂.1 * heqF)

lemma zEulerDerivFun_div {K : Type*} [Field K] (a b : ZPoly K) (hb : b ≠ 0) :
    zEulerDerivFun (algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b) =
      (zPolyEulerDeriv a * algebraMap (ZPoly K) (ZField K) b -
        algebraMap (ZPoly K) (ZField K) a * zPolyEulerDeriv b) /
      (algebraMap (ZPoly K) (ZField K) b) ^ 2 := by
  let b' : nonZeroDivisors (ZPoly K) := ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  have hmk : (algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b : ZField K) =
      (Localization.mk a b' : FractionRing (ZPoly K)) := by
    change algebraMap (ZPoly K) (FractionRing (ZPoly K)) a /
        algebraMap (ZPoly K) (FractionRing (ZPoly K)) b'.1 = Localization.mk a b'
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk]
  exact Localization.liftOn_mk _ _ a b'

/-- Euler derivation `δ_z : K(z) → K(z)`. -/
def zEulerDeriv {K : Type*} [Field K] : Derivation K (ZField K) (ZField K) where
  toFun := zEulerDerivFun
  map_add' f g := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := zField_eq_div f
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := zField_eq_div g
    have hb₁F := algebraMap_zPoly_ne_zero (K := K) hb₁
    have hb₂F := algebraMap_zPoly_ne_zero (K := K) hb₂
    have hsum : algebraMap (ZPoly K) (ZField K) a₁ / algebraMap (ZPoly K) (ZField K) b₁ +
        algebraMap (ZPoly K) (ZField K) a₂ / algebraMap (ZPoly K) (ZField K) b₂ =
        algebraMap (ZPoly K) (ZField K) (a₁ * b₂ + a₂ * b₁) /
          algebraMap (ZPoly K) (ZField K) (b₁ * b₂) := by
      rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁F hb₂F]
      ring
    rw [hsum, zEulerDerivFun_div _ _ (mul_ne_zero hb₁ hb₂), zEulerDerivFun_div _ _ hb₁,
      zEulerDerivFun_div _ _ hb₂]
    simp only [map_add, map_mul, Derivation.leibniz, Algebra.smul_def]
    field_simp [hb₁F, hb₂F]
    ring
  map_smul' c f := by
    obtain ⟨a, b, hb, rfl⟩ := zField_eq_div f
    have hbF := algebraMap_zPoly_ne_zero (K := K) hb
    have hsmul : c • (algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b) =
        algebraMap (ZPoly K) (ZField K) (c • a) / algebraMap (ZPoly K) (ZField K) b := by
      rw [algebraMap_smul_zField, smul_div_assoc]
    rw [hsmul, zEulerDerivFun_div _ _ hb, zEulerDerivFun_div _ _ hb, RingHom.id_apply,
      zPolyEulerDeriv.map_smul, algebraMap_smul_zField,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    field_simp [hbF]
  map_one_eq_zero' := by
    change zEulerDerivFun (1 : ZField K) = 0
    have h1 : (1 : ZField K) =
        algebraMap (ZPoly K) (ZField K) 1 / algebraMap (ZPoly K) (ZField K) 1 := by simp
    rw [h1, zEulerDerivFun_div 1 1 one_ne_zero]
    simp
  leibniz' f g := by
    change zEulerDerivFun (f * g) = f • zEulerDerivFun g + g • zEulerDerivFun f
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := zField_eq_div f
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := zField_eq_div g
    have hb₁F := algebraMap_zPoly_ne_zero (K := K) hb₁
    have hb₂F := algebraMap_zPoly_ne_zero (K := K) hb₂
    have hprod : (algebraMap (ZPoly K) (ZField K) a₁ / algebraMap (ZPoly K) (ZField K) b₁) *
        (algebraMap (ZPoly K) (ZField K) a₂ / algebraMap (ZPoly K) (ZField K) b₂) =
        algebraMap (ZPoly K) (ZField K) (a₁ * a₂) /
          algebraMap (ZPoly K) (ZField K) (b₁ * b₂) := by
      rw [map_mul, map_mul, div_mul_div_comm]
    rw [hprod, zEulerDerivFun_div _ _ (mul_ne_zero hb₁ hb₂), zEulerDerivFun_div _ _ hb₁,
      zEulerDerivFun_div _ _ hb₂]
    simp only [smul_eq_mul, map_mul, Derivation.leibniz, Algebra.smul_def]
    field_simp [hb₁F, hb₂F]
    ring

lemma zEulerDeriv_div {K : Type*} [Field K] (a b : ZPoly K) (hb : b ≠ 0) :
    zEulerDeriv (algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b) =
      (zPolyEulerDeriv a * algebraMap (ZPoly K) (ZField K) b -
        algebraMap (ZPoly K) (ZField K) a * zPolyEulerDeriv b) /
      (algebraMap (ZPoly K) (ZField K) b) ^ 2 :=
  zEulerDerivFun_div a b hb

lemma zEulerDeriv_algebraMap {K : Type*} [Field K] (a : ZPoly K) :
    zEulerDeriv (algebraMap (ZPoly K) (ZField K) a) = zPolyEulerDeriv a := by
  have h1 : algebraMap (ZPoly K) (ZField K) a =
      algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) 1 := by simp
  rw [h1, zEulerDeriv_div a 1 one_ne_zero]
  simp

lemma zEulerDeriv_zVar {K : Type*} [Field K] (k : ℕ) :
    zEulerDeriv (zVar K k) = zEulerDerivVar K k := by
  rw [zVar, zEulerDeriv_algebraMap, zPolyEulerDeriv_X]

/-! ### Part 2: Formal Laurent Series `K(z)((x))` and Euler–Primitive Closure `ℛ` -/

/-- Formal Laurent series `K(z)((x)) = HahnSeries ℤ (ZField K)`. -/
abbrev ZLaurent (K : Type*) [Field K] := HahnSeries ℤ (ZField K)

/-- Euler derivation `δ = x ∂` on `K(z)((x))`:
`(δ f).coeff k = δ_z(f.coeff k) + k • f.coeff k`. -/
def zLaurentEulerDerivFun {K : Type*} [Field K] (f : ZLaurent K) : ZLaurent K where
  coeff k := zEulerDeriv (f.coeff k) + (k : K) • f.coeff k
  isPWO_support' := f.isPWO_support.mono fun k hk => by
    intro h0
    apply hk
    simp [h0]

lemma zLaurentEulerDerivFun_coeff {K : Type*} [Field K] (f : ZLaurent K) (k : ℤ) :
    (zLaurentEulerDerivFun f).coeff k = zEulerDeriv (f.coeff k) + (k : K) • f.coeff k := rfl

/-- Euler derivation `δ = x ∂ : K(z)((x)) → K(z)((x))`. -/
def zLaurentEulerDeriv {K : Type*} [Field K] : Derivation K (ZLaurent K) (ZLaurent K) where
  toFun := zLaurentEulerDerivFun
  map_add' f g := by
    ext k
    simp only [HahnSeries.coeff_add, zLaurentEulerDerivFun_coeff, map_add, smul_add]
    abel
  map_smul' c f := by
    ext k
    simp only [HahnSeries.coeff_smul, zLaurentEulerDerivFun_coeff, RingHom.id_apply,
      zEulerDeriv.map_smul, smul_add, smul_comm c (k : K)]
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    ext k
    rw [zLaurentEulerDerivFun_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  leibniz' f g := by
    change zLaurentEulerDerivFun (f * g) =
      f • zLaurentEulerDerivFun g + g • zLaurentEulerDerivFun f
    ext k
    rw [smul_eq_mul, smul_eq_mul, mul_comm g (zLaurentEulerDerivFun f), HahnSeries.coeff_add,
      zLaurentEulerDerivFun_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    have hsub1 : (Finset.antidiagonal f.isPWO_support (zLaurentEulerDerivFun g).isPWO_support k) ⊆
        Finset.antidiagonal f.isPWO_support g.isPWO_support k := by
      intro p hp
      rcases Finset.mem_antidiagonal.mp hp with ⟨h1, h2, h3⟩
      refine Finset.mem_antidiagonal.mpr ⟨h1, ?_, h3⟩
      intro h0; apply h2; simp [zLaurentEulerDerivFun_coeff, h0]
    have hsub2 : (Finset.antidiagonal (zLaurentEulerDerivFun f).isPWO_support g.isPWO_support k) ⊆
        Finset.antidiagonal f.isPWO_support g.isPWO_support k := by
      intro p hp
      rcases Finset.mem_antidiagonal.mp hp with ⟨h1, h2, h3⟩
      refine Finset.mem_antidiagonal.mpr ⟨?_, h2, h3⟩
      intro h0; apply h1; simp [zLaurentEulerDerivFun_coeff, h0]
    have hs1 : ∑ ij ∈ Finset.antidiagonal f.isPWO_support (zLaurentEulerDerivFun g).isPWO_support k,
        f.coeff ij.1 * (zLaurentEulerDerivFun g).coeff ij.2 =
        ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support k,
        f.coeff ij.1 * (zLaurentEulerDerivFun g).coeff ij.2 :=
      Finset.sum_subset hsub1 fun p hp hnot => by
        rcases Finset.mem_antidiagonal.mp hp with ⟨h1, _, h3⟩
        have h0 : (zLaurentEulerDerivFun g).coeff p.2 = 0 := by
          by_contra hne
          exact hnot (Finset.mem_antidiagonal.mpr ⟨h1, hne, h3⟩)
        rw [h0, mul_zero]
    have hs2 : ∑ ij ∈ Finset.antidiagonal (zLaurentEulerDerivFun f).isPWO_support g.isPWO_support k,
        (zLaurentEulerDerivFun f).coeff ij.1 * g.coeff ij.2 =
        ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support k,
        (zLaurentEulerDerivFun f).coeff ij.1 * g.coeff ij.2 :=
      Finset.sum_subset hsub2 fun p hp hnot => by
        rcases Finset.mem_antidiagonal.mp hp with ⟨_, h2, h3⟩
        have h0 : (zLaurentEulerDerivFun f).coeff p.1 = 0 := by
          by_contra hne
          exact hnot (Finset.mem_antidiagonal.mpr ⟨hne, h2, h3⟩)
        rw [h0, zero_mul]
    rw [hs1, hs2, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = k := (Finset.mem_antidiagonal.mp hp).2.2
    rw [zLaurentEulerDerivFun_coeff, zLaurentEulerDerivFun_coeff, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    have hcast : (k : K) = (p.1 : K) + (p.2 : K) := by rw [← hsum]; push_cast; rfl
    rw [hcast, add_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      mul_comm (g.coeff p.2) (zEulerDeriv (f.coeff p.1))]
    abel

lemma zLaurentEulerDeriv_coeff {K : Type*} [Field K] (f : ZLaurent K) (k : ℤ) :
    (zLaurentEulerDeriv f).coeff k = zEulerDeriv (f.coeff k) + (k : K) • f.coeff k := rfl

/-- The Euler–primitive closure `ℛ = ⨁_{ρ ∈ K} t^ρ K(z)((x))`, modeled as the monoid algebra
of the additive group `(K, +)` over `K(z)((x))`. -/
abbrev EulerPrimClosure (K : Type*) [Field K] := AddMonoidAlgebra (ZLaurent K) K

/-- The element `t^ρ · f ∈ ℛ`. -/
def epcTerm {K : Type*} [Field K] (ρ : K) (f : ZLaurent K) : EulerPrimClosure K :=
  AddMonoidAlgebra.single ρ f

lemma epcTerm_coeff_eq {K : Type*} [Field K] (ρ : K) (f : ZLaurent K) :
    (epcTerm ρ f).coeff ρ = f := by
  unfold epcTerm
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

lemma epcTerm_coeff_ne {K : Type*} [Field K] {ρ σ : K} (h : ρ ≠ σ) (f : ZLaurent K) :
    (epcTerm ρ f).coeff σ = 0 := by
  unfold epcTerm
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h.symm]

lemma epcTerm_add {K : Type*} [Field K] (ρ : K) (f g : ZLaurent K) :
    epcTerm ρ f + epcTerm ρ g = epcTerm ρ (f + g) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro σ
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  by_cases h : ρ = σ
  · subst h; rw [epcTerm_coeff_eq, epcTerm_coeff_eq, epcTerm_coeff_eq]
  · rw [epcTerm_coeff_ne h, epcTerm_coeff_ne h, epcTerm_coeff_ne h, add_zero]

lemma epcTerm_sum {K : Type*} [Field K] {ι : Type*} (ρ : K) (s : Finset ι) (F : ι → ZLaurent K) :
    ∑ i ∈ s, epcTerm ρ (F i) = epcTerm ρ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro σ
    by_cases h : ρ = σ
    · subst h; rw [epcTerm_coeff_eq]; simp
    · rw [epcTerm_coeff_ne h]; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ih, epcTerm_add, Finset.sum_insert ha]

lemma epcOne_coeff_zero {K : Type*} [Field K] :
    (1 : EulerPrimClosure K).coeff (0 : K) = 1 :=
  epcTerm_coeff_eq 0 1

lemma epcOne_coeff_ne {K : Type*} [Field K] {ρ : K} (h : (0 : K) ≠ ρ) :
    (1 : EulerPrimClosure K).coeff ρ = 0 :=
  epcTerm_coeff_ne h 1

/-- The variable `x = t^0 · x^1 ∈ ℛ`. -/
def epcX (K : Type*) [Field K] : EulerPrimClosure K :=
  epcTerm 0 (HahnSeries.single 1 1)

/-- The inverse `x⁻¹ = t^0 · x^{-1} ∈ ℛ`. -/
def epcXInv (K : Type*) [Field K] : EulerPrimClosure K :=
  epcTerm 0 (HahnSeries.single (-1) 1)

lemma epcX_mul_epcXInv (K : Type*) [Field K] : epcX K * epcXInv K = 1 := by
  unfold epcX epcXInv epcTerm
  rw [AddMonoidAlgebra.single_mul_single, add_zero, HahnSeries.single_mul_single, add_neg_cancel,
    mul_one]
  rfl

lemma epcXInv_mul_epcX (K : Type*) [Field K] : epcXInv K * epcX K = 1 := by
  rw [mul_comm, epcX_mul_epcXInv]

/-- The monomial `t^ρ = t^ρ · 1 ∈ ℛ`. -/
def epcT {K : Type*} [Field K] (ρ : K) : EulerPrimClosure K :=
  epcTerm ρ 1

lemma epcT_mul {K : Type*} [Field K] (ρ σ : K) : epcT ρ * epcT σ = epcT (ρ + σ) := by
  unfold epcT epcTerm
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

lemma epcT_pow {K : Type*} [Field K] (ρ : K) (n : ℕ) : (epcT ρ) ^ n = epcT ((n : K) * ρ) := by
  induction n with
  | zero =>
    simp [epcT, epcTerm]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, epcT_mul]
    congr 1
    push_cast
    ring


/-- Euler derivation `δ = x ∂` on `ℛ`: on `t^ρ f`, `δ(t^ρ f) = t^ρ (δ f + ρ • f)`. -/
def epcEulerDerivFun {K : Type*} [Field K] (y : EulerPrimClosure K) : EulerPrimClosure K :=
  y.coeff.sum fun ρ f => epcTerm ρ (zLaurentEulerDeriv f + ρ • f)

lemma epcEulerDerivFun_coeff {K : Type*} [Field K] (y : EulerPrimClosure K) (ρ : K) :
    (epcEulerDerivFun y).coeff ρ = zLaurentEulerDeriv (y.coeff ρ) + ρ • (y.coeff ρ) := by
  unfold epcEulerDerivFun
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hρ : ρ ∈ y.coeff.support
  · rw [Finset.sum_eq_single ρ]
    · exact epcTerm_coeff_eq ρ _
    · intro σ _ hne; exact epcTerm_coeff_ne hne _
    · intro hn; exact absurd hρ hn
  · have hy0 : y.coeff ρ = 0 := Finsupp.notMem_support_iff.mp hρ
    rw [hy0, map_zero, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne : σ ≠ ρ := fun heq => hρ (heq ▸ hσ)
    exact epcTerm_coeff_ne hne _

/-- Euler derivation `δ = x ∂ : ℛ → ℛ`. -/
def epcEulerDeriv {K : Type*} [Field K] : Derivation K (EulerPrimClosure K) (EulerPrimClosure K) where
  toFun := epcEulerDerivFun
  map_add' y₁ y₂ := by
    apply AddMonoidAlgebra.ext
    ext ρ
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, epcEulerDerivFun_coeff,
      map_add, smul_add]
    abel
  map_smul' c y := by
    apply AddMonoidAlgebra.ext
    ext ρ
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, epcEulerDerivFun_coeff,
      RingHom.id_apply, zLaurentEulerDeriv.map_smul, smul_add, smul_comm c ρ]
  map_one_eq_zero' := by
    change epcEulerDerivFun 1 = 0
    apply AddMonoidAlgebra.ext
    ext ρ
    rw [epcEulerDerivFun_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hρ : ρ = 0
    · subst hρ; rw [epcOne_coeff_zero]; simp
    · rw [epcOne_coeff_ne (Ne.symm hρ)]; simp
  leibniz' y₁ y₂ := by
    change epcEulerDerivFun (y₁ * y₂) = y₁ • epcEulerDerivFun y₂ + y₂ • epcEulerDerivFun y₁
    have hterm : ∀ (α : K) (h : ZLaurent K),
        epcEulerDerivFun (epcTerm α h) = epcTerm α (zLaurentEulerDeriv h + α • h) := by
      intro α h
      apply AddMonoidAlgebra.ext
      ext γ
      rw [epcEulerDerivFun_coeff]
      by_cases hγ : α = γ
      · subst hγ; rw [epcTerm_coeff_eq, epcTerm_coeff_eq]
      · rw [epcTerm_coeff_ne hγ, epcTerm_coeff_ne hγ]; simp
    have hsingle : ∀ (ρ σ : K) (f g : ZLaurent K),
        epcEulerDerivFun (epcTerm ρ f * epcTerm σ g) =
          epcTerm ρ f * epcEulerDerivFun (epcTerm σ g) +
          epcTerm σ g * epcEulerDerivFun (epcTerm ρ f) := by
      intro ρ σ f g
      have hmul : epcTerm ρ f * epcTerm σ g = epcTerm (ρ + σ) (f * g) :=
        AddMonoidAlgebra.single_mul_single ρ σ f g
      have hmul1 : epcTerm ρ f * epcTerm σ (zLaurentEulerDeriv g + σ • g) =
          epcTerm (ρ + σ) (f * (zLaurentEulerDeriv g + σ • g)) :=
        AddMonoidAlgebra.single_mul_single ρ σ f _
      have hmul2 : epcTerm σ g * epcTerm ρ (zLaurentEulerDeriv f + ρ • f) =
          epcTerm (σ + ρ) (g * (zLaurentEulerDeriv f + ρ • f)) :=
        AddMonoidAlgebra.single_mul_single σ ρ g _
      rw [hmul, hterm, hterm, hterm, hmul1, hmul2, add_comm σ ρ, epcTerm_add]
      congr 1
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_smul, mul_add, mul_add,
        mul_smul_comm, mul_smul_comm, mul_comm g f]
      abel
    have hlin_add : ∀ a b : EulerPrimClosure K,
        epcEulerDerivFun (a + b) = epcEulerDerivFun a + epcEulerDerivFun b := by
      intro a b
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro ρ
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, epcEulerDerivFun_coeff,
        map_add, smul_add]
      abel
    have hlin_zero : epcEulerDerivFun (0 : EulerPrimClosure K) = 0 := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro ρ
      simp [epcEulerDerivFun_coeff]
    have hlin_sum : ∀ (s : Finset K) (F : K → EulerPrimClosure K),
        epcEulerDerivFun (∑ i ∈ s, F i) = ∑ i ∈ s, epcEulerDerivFun (F i) := by
      classical
      intro s F
      induction s using Finset.induction_on with
      | empty => simp [hlin_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, hlin_add, ih, Finset.sum_insert ha]
    have h1 : y₁ = ∑ ρ ∈ y₁.coeff.support, epcTerm ρ (y₁.coeff ρ) :=
      (AddMonoidAlgebra.sum_coeff_single y₁).symm
    have h2 : y₂ = ∑ σ ∈ y₂.coeff.support, epcTerm σ (y₂.coeff σ) :=
      (AddMonoidAlgebra.sum_coeff_single y₂).symm
    conv_lhs => rw [h1, h2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [hlin_sum]
    simp_rw [hlin_sum, hsingle, Finset.sum_add_distrib]
    simp only [smul_eq_mul]
    congr 1
    · conv_rhs => rw [h1, h2, hlin_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    · conv_rhs => rw [h1, h2, hlin_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

lemma epcEulerDeriv_coeff {K : Type*} [Field K] (y : EulerPrimClosure K) (ρ : K) :
    (epcEulerDeriv y).coeff ρ = zLaurentEulerDeriv (y.coeff ρ) + ρ • (y.coeff ρ) :=
  epcEulerDerivFun_coeff y ρ

lemma epcEulerDeriv_epcTerm {K : Type*} [Field K] (ρ : K) (f : ZLaurent K) :
    epcEulerDeriv (epcTerm ρ f) = epcTerm ρ (zLaurentEulerDeriv f + ρ • f) := by
  apply AddMonoidAlgebra.ext
  ext γ
  rw [epcEulerDeriv_coeff]
  by_cases h : ρ = γ
  · subst h; rw [epcTerm_coeff_eq, epcTerm_coeff_eq]
  · rw [epcTerm_coeff_ne h, epcTerm_coeff_ne h]; simp

/-- Ordinary derivation `∂ = x⁻¹ · δ : ℛ → ℛ`. -/
def epcDeriv {K : Type*} [Field K] : Derivation K (EulerPrimClosure K) (EulerPrimClosure K) where
  toFun y := epcXInv K * epcEulerDeriv y
  map_add' y₁ y₂ := by rw [map_add, mul_add]
  map_smul' c y := by rw [epcEulerDeriv.map_smul, mul_smul_comm]; rfl
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [epcEulerDeriv.map_one_eq_zero, mul_zero]
  leibniz' y₁ y₂ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.leibniz, mul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

lemma epcDeriv_eq_zero_iff_epcEulerDeriv {K : Type*} [Field K] (y : EulerPrimClosure K) :
    epcDeriv y = 0 ↔ epcEulerDeriv y = 0 := by
  constructor
  · intro h
    have hmul := congrArg (epcX K * ·) h
    change epcX K * (epcXInv K * epcEulerDeriv y) = epcX K * 0 at hmul
    rw [← mul_assoc, epcX_mul_epcXInv, one_mul, mul_zero] at hmul
    exact hmul
  · intro h
    change epcXInv K * epcEulerDeriv y = 0
    rw [h, mul_zero]

/-! ### Part 3: Characterization of Constants & Field Proof (`prop:const`) -/


/-- Subalgebra of constants `𝒞 = {y ∈ ℛ | ∂ y = 0}` of `ℛ`. -/
def epcConstants (K : Type*) [Field K] : Subalgebra K (EulerPrimClosure K) where
  carrier := {y : EulerPrimClosure K | epcDeriv y = 0}
  mul_mem' {a b} ha hb := by
    change epcDeriv (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := epcDeriv.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change epcDeriv (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero epcDeriv
  algebraMap_mem' c := by
    change epcDeriv (algebraMap K (EulerPrimClosure K) c) = 0
    rw [Algebra.algebraMap_eq_smul_one, epcDeriv.map_smul, epcDeriv.map_one_eq_zero, smul_zero]

/-- Predicate that a polynomial `h ∈ K[z]` lies in `K[z^p]` (every exponent of every variable
is divisible by `p`). -/
def IsZPolyPthPower (p : ℕ) {K : Type*} [CommRing K] (h : ZPoly K) : Prop :=
  ∀ d ∈ h.support, ∀ k : ℕ, p ∣ d k

/-- Predicate that a rational function `f ∈ K(z)` lies in `K(z^p)`. -/
def IsZFieldPthPower (p : ℕ) {K : Type*} [Field K] (f : ZField K) : Prop :=
  ∃ (a b : ZPoly K), b ≠ 0 ∧ IsZPolyPthPower p a ∧ IsZPolyPthPower p b ∧
    f = algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b


/-! ### Part 3: Pure Power-Series Embedding, Monomials, `eVal`, `epcApplyOp`, and `CharPEulerIdx` -/

/-- Elementary self-contained proof that `{k : ℤ | m₀ ≤ k}` is partially well-ordered. -/
lemma int_isPWO_Ici (m₀ : ℤ) : ({k : ℤ | m₀ ≤ k}).IsPWO := by
  intro f
  by_contra h
  push Not at h
  have hdec : ∀ n : ℕ, ((f n).1 - m₀).toNat + n ≤ ((f 0).1 - m₀).toNat := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hlt : (f (n + 1)).1 < (f n).1 := not_le.mp (h n (n + 1) (Nat.lt_succ_self n))
      have h1 : m₀ ≤ (f n).1 := (f n).2
      have h2 : m₀ ≤ (f (n + 1)).1 := (f (n + 1)).2
      omega
  have hbad := hdec (((f 0).1 - m₀).toNat + 1)
  omega

/-- Pure power-series embedding `∑_{k ≥ 0} a_k x^k` into `ℛ(K)` (at `t^0`, no `z`-variables). -/
def epcEmbedPureSeries {K : Type*} [Field K] (a : ℕ → K) : EulerPrimClosure K :=
  epcTerm 0
    { coeff := fun k => if 0 ≤ k then algebraMap K (ZField K) (a k.toNat) else 0
      isPWO_support' := (int_isPWO_Ici 0).mono fun k hk => by
        by_contra hlt; exact hk (by simp [show ¬(0 ≤ k) from hlt]) }


/-- Laurent monomial `z^α = ∏_k z_k^{α_k}` inside `ZField K = K(z_0, z_1, …)`. -/
def zMonom (K : Type*) [Field K] (α : ℕ →₀ ℤ) : ZField K :=
  ∏ k ∈ α.support, (zVar K k) ^ (α k)


/-- Canonical residue of `m ∈ ℤ` modulo `p` in `{0, …, p - 1}`. -/
def modP (p : ℕ) (m : ℤ) : ℕ :=
  Int.toNat (m % (p : ℤ))

/-- Base-`p` order `e(α) = ∑_k (α_k mod p) · p^k` (`arXiv:2307.01712`, Section 3.3). -/
def eVal (p : ℕ) (α : ℕ →₀ ℤ) : ℕ :=
  ∑ k ∈ α.support, modP p (α k) * p ^ k


/-- Formal power series coefficient `p_j(x) = ∑_{m ≥ 0} L.coeff m j · x^m` inside `ℛ`. -/
def epcCoeffSeries {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (j : ℕ) : EulerPrimClosure K :=
  epcTerm 0
    { coeff := fun k => if 0 ≤ k then algebraMap K (ZField K) (L.coeff k.toNat j) else 0
      isPWO_support' := (int_isPWO_Ici 0).mono fun k hk => by
        by_contra hlt
        exact hk (by simp [show ¬(0 ≤ k) from hlt]) }

/-- Action of a shift-zero formal power series operator `L = ∑_{j ≤ n} p_j(x) x^j ∂^j` on `ℛ`. -/
def epcApplyOp {K : Type*} [Field K] (L : ShiftZeroDiffOp K) :
    EulerPrimClosure K →ₗ[K] EulerPrimClosure K where
  toFun y := ∑ j ∈ range (L.order + 1),
    epcCoeffSeries L j * (epcX K) ^ j * (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] y
  map_add' y₁ y₂ := by
    have hiter : ∀ j : ℕ,
        (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (y₁ + y₂) =
        (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] y₁ +
        (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] y₂ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    simp_rw [hiter, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    have hiter : ∀ j : ℕ,
        (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (c • y) =
        c • (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] y := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          epcDeriv.map_smul]
    simp_rw [RingHom.id_apply, hiter, mul_smul_comm, Finset.smul_sum]


/-- Index type for the canonical positive-characteristic Euler basis `y_{ρ, i} = t^ρ z^{i^*}`:
pairs `(ρ, i)` with `i < mult(χ_L, ρ)`. -/
abbrev CharPEulerIdx {K : Type*} [Field K] (L : ShiftZeroDiffOp K) : Type _ :=
  {q : K × ℕ // q.2 < (indicialPoly L).rootMultiplicity q.1}


/-! ### Part 4: Pyramid Index Sets `𝒜_k`, `PyramidPoly`, `CharPFSpace`, `charPApplyOp`, `embedCharPFSpace` -/

/-- Cumulative multiplicity bound `ξ(k) = ∑_{r=0}^k mult(χ_L, ρ + r)` of Section 3.4. -/
def xiBound {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ + (r : K))

lemma xiBound_zero {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ : K) :
    xiBound L ρ 0 = (indicialPoly L).rootMultiplicity ρ := by
  simp [xiBound]

lemma xiBound_succ {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ) :
    xiBound L ρ (k + 1) = xiBound L ρ k + (indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K)) := by
  simp [xiBound, Finset.sum_range_succ]

lemma xiBound_mono {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (ρ : K) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : xiBound L ρ k₁ ≤ xiBound L ρ k₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- Pyramid condition on a natural-number multi-index `α : ℕ →₀ ℕ`:
`α (j + 1) ≤ α j / p` for all `j : ℕ`. -/
def IsPyramid (p : ℕ) (α : ℕ →₀ ℕ) : Prop :=
  ∀ j : ℕ, α (j + 1) ≤ α j / p

lemma isPyramid_zero (p : ℕ) : IsPyramid p 0 := fun _ => by simp

lemma isPyramid_pos_of_le {p : ℕ} {α : ℕ →₀ ℕ} (hα : IsPyramid p α) {j r : ℕ}
    (hrj : r ≤ j) (hj : 0 < α j) : 0 < α r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrj
  induction d with
  | zero => simpa using hj
  | succ d ih =>
    apply ih (Nat.le_add_right r d)
    have hstep := hα (r + d)
    by_contra h0
    have hz : α (r + d) = 0 := by omega
    rw [hz, Nat.zero_div] at hstep
    rw [← Nat.add_assoc] at hj
    omega

lemma isPyramid_le_div_pow {p : ℕ} {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (j : ℕ) :
    α j ≤ α 0 / p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc α (j + 1) ≤ α j / p := hα j
      _ ≤ (α 0 / p ^ j) / p := Nat.div_le_div_right ih
      _ = α 0 / p ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

lemma isPyramid_eq_zero_of_ge {p : ℕ} (hp : 1 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α)
    {j : ℕ} (hj : α 0 ≤ j) : α j = 0 := by
  have hle := isPyramid_le_div_pow hα j
  have hpow : α 0 < p ^ j := by
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left (by omega) j
    omega
  rw [Nat.div_eq_of_lt hpow] at hle
  omega

/-- Membership in the pyramid index set `𝒜_k` for `(L, ρ, k)`. -/
def InPyramidSet {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ)
    (α : ℕ →₀ ℕ) : Prop :=
  α 0 < xiBound L ρ k ∧ IsPyramid p α

lemma inPyramidSet_mono {K : Type*} [Field K] {p : ℕ} {L : ShiftZeroDiffOp K} {ρ : K}
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {α : ℕ →₀ ℕ} (hα : InPyramidSet p L ρ k₁ α) :
    InPyramidSet p L ρ k₂ α :=
  ⟨lt_of_lt_of_le hα.1 (xiBound_mono L ρ h), hα.2⟩


/-- Natural-number step vector `stepIdxNat k = (1, …, 1, 0, …)` with `1` on `0 ≤ j ≤ k`. -/
def stepIdxNat (k : ℕ) : ℕ →₀ ℕ :=
  ∑ j ∈ range (k + 1), Finsupp.single j 1

lemma stepIdxNat_apply (k j : ℕ) : stepIdxNat k j = if j ≤ k then 1 else 0 := by
  unfold stepIdxNat
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ≤ k
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro r _ hrj; simp [Finsupp.single_eq_of_ne (Ne.symm hrj)]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hn
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hne : r ≠ j := by have := Finset.mem_range.mp hr; omega
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]


/-- Key characteristic-`p` closure lemma (`lem:closed` at monomial level):
if `α` is a pyramid and `¬ (p ∣ α k)`, then `stepIdxNat k ≤ α` and `α - stepIdxNat k` is again
a pyramid with strictly smaller `0`-th coordinate. -/
lemma isPyramid_sub_stepIdxNat {p : ℕ} (hp : 0 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α)
    {k : ℕ} (hndvd : ¬ (p ∣ α k)) :
    stepIdxNat k ≤ α ∧ IsPyramid p (α - stepIdxNat k) ∧ (α - stepIdxNat k) 0 = α 0 - 1 := by
  have hk_pos : 0 < α k := Nat.pos_of_ne_zero fun h0 => hndvd (by rw [h0]; exact dvd_zero p)
  have hle : stepIdxNat k ≤ α := by
    intro j
    rw [stepIdxNat_apply]
    split_ifs with hjk
    · exact isPyramid_pos_of_le hα hjk hk_pos
    · exact Nat.zero_le _
  have hpyr : IsPyramid p (α - stepIdxNat k) := by
    intro j
    simp only [Finsupp.tsub_apply, stepIdxNat_apply]
    by_cases hj1 : j + 1 ≤ k
    · have hj : j ≤ k := by omega
      simp only [hj1, hj, ↓reduceIte]
      have hja : α (j + 1) ≤ α j / p := hα j
      have hmul : α (j + 1) * p ≤ α j := (Nat.le_div_iff_mul_le hp).mp hja
      have hpos1 : 1 ≤ α (j + 1) := isPyramid_pos_of_le hα hj1 hk_pos
      refine (Nat.le_div_iff_mul_le hp).mpr ?_
      have : (α (j + 1) - 1) * p + p = α (j + 1) * p := by
        rw [show (α (j + 1) - 1) * p + p = (α (j + 1) - 1 + 1) * p by ring,
          Nat.sub_add_cancel hpos1]
      omega
    · by_cases hj : j ≤ k
      · have hjk : j = k := by omega
        subst hjk
        simp only [le_refl, show ¬(j + 1 ≤ j) by omega, ↓reduceIte, Nat.sub_zero]
        have hdiv_eq : (α j - 1) / p = α j / p := by
          have hmod : 0 < α j % p := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
          have hdm := Nat.div_add_mod (α j) p
          have hsub : α j - 1 = p * (α j / p) + (α j % p - 1) := by omega
          have hlt : α j % p - 1 < p := by
            have := Nat.mod_lt (α j) hp; omega
          rw [hsub, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
        rw [hdiv_eq]
        exact hα j
      · simp only [hj1, hj, ↓reduceIte, Nat.sub_zero]
        exact hα j
  refine ⟨hle, hpyr, ?_⟩
  simp [stepIdxNat_apply]

/-- The `K`-submodule of `ZPoly K = MvPolynomial ℕ K` supported on pyramid multi-indices. -/
def PyramidSubmodule (K : Type*) [Field K] (p : ℕ) : Submodule K (ZPoly K) where
  carrier := {g : ZPoly K | ∀ d ∈ g.support, IsPyramid p d}
  add_mem' ha hb d hd := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  zero_mem' d hd := absurd hd (by simp)
  smul_mem' c g hg d hd := hg d (MvPolynomial.support_smul hd)

/-- The `K`-submodule of `ZPoly K` supported on `𝒜_k = InPyramidSet p L ρ k`. -/
def PyramidPoly (K : Type*) [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ) :
    Submodule K (ZPoly K) where
  carrier := {g : ZPoly K | ∀ d ∈ g.support, InPyramidSet p L ρ k d}
  add_mem' ha hb d hd := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  zero_mem' d hd := absurd hd (by simp)
  smul_mem' c g hg d hd := hg d (MvPolynomial.support_smul hd)

lemma mem_pyramidPoly {K : Type*} [Field K] {p : ℕ} {L : ShiftZeroDiffOp K} {ρ : K} {k : ℕ}
    {g : ZPoly K} :
    g ∈ PyramidPoly K p L ρ k ↔ ∀ d ∈ g.support, InPyramidSet p L ρ k d := Iff.rfl

lemma pyramidPoly_mono {K : Type*} [Field K] {p : ℕ} {L : ShiftZeroDiffOp K} {ρ : K}
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {g : ZPoly K} (hg : g ∈ PyramidPoly K p L ρ k₁) :
    g ∈ PyramidPoly K p L ρ k₂ :=
  fun d hd => inPyramidSet_mono h (hg d hd)

lemma monomial_mem_pyramidPoly {K : Type*} [Field K] {p : ℕ} {L : ShiftZeroDiffOp K} {ρ : K}
    {k : ℕ} {d : ℕ →₀ ℕ} (hd : InPyramidSet p L ρ k d) (c : K) :
    MvPolynomial.monomial d c ∈ PyramidPoly K p L ρ k := by
  intro d' hd'
  have heq : d' = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
  rwa [heq]

/-- Helper: iterating any map fixing `0` fixes `0`. -/
lemma iterate_map_zero {α : Type*} [Zero α] {f : α → α} (hf : f 0 = 0) :
    ∀ n : ℕ, f^[n] 0 = 0
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', iterate_map_zero hf n, hf]

/-- Explicit Euler derivation on `ZPoly K` restricted to pyramid polynomials:
on a monomial `c · z^d`, sends it to `∑_{j ∈ d.support, ¬(p ∣ d j)} (c * d j) · z^{d - stepIdxNat j}`. -/
def zPolyPyrDeriv {K : Type*} [Field K] (p : ℕ) : ZPoly K →ₗ[K] ZPoly K where
  toFun g := ∑ d ∈ g.support,
    ∑ j ∈ d.support, if p ∣ d j then 0 else MvPolynomial.monomial (d - stepIdxNat j) (g.coeff d * (d j : K))
  map_add' g₁ g₂ := by
    classical
    let s := g₁.support ∪ g₂.support
    have hrew : ∀ (h : ZPoly K) (hs : h.support ⊆ s),
        (∑ d ∈ h.support, ∑ j ∈ d.support,
          if p ∣ d j then (0 : ZPoly K) else MvPolynomial.monomial (d - stepIdxNat j) (h.coeff d * (d j : K))) =
        ∑ d ∈ s, ∑ j ∈ d.support,
          if p ∣ d j then (0 : ZPoly K) else MvPolynomial.monomial (d - stepIdxNat j) (h.coeff d * (d j : K)) := by
      intro h hs
      refine Finset.sum_subset hs fun d _ hnot => Finset.sum_eq_zero fun j _ => ?_
      have hz : h.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      split_ifs <;> simp [hz]
    rw [hrew (g₁ + g₂) MvPolynomial.support_add, hrew g₁ Finset.subset_union_left,
      hrew g₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, map_add]
  map_smul' a g := by
    classical
    simp only [RingHom.id_apply]
    have hsub : (a • g).support ⊆ g.support := MvPolynomial.support_smul
    rw [Finset.smul_sum, Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp
      · rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · intro d _ hnot
      have hz : (a • g).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · rfl
      · rw [hz, zero_mul, map_zero]

lemma zPolyPyrDeriv_monomial {K : Type*} [Field K] (p : ℕ) (d : ℕ →₀ ℕ) (c : K) :
    zPolyPyrDeriv p (MvPolynomial.monomial d c) =
      ∑ j ∈ d.support, if p ∣ d j then 0 else MvPolynomial.monomial (d - stepIdxNat j) (c * (d j : K)) := by
  classical
  change ∑ d' ∈ (MvPolynomial.monomial d c).support, _ = _
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, MvPolynomial.support_zero, Finset.sum_empty, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j _ => by split_ifs <;> simp
  · simp [MvPolynomial.support_monomial, hc, MvPolynomial.coeff_monomial]

lemma zPolyPyrDeriv_mem_pyramidPoly {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    {L : ShiftZeroDiffOp K} {ρ : K} {k : ℕ} {g : ZPoly K}
    (hg : g ∈ PyramidPoly K p L ρ k) :
    zPolyPyrDeriv p g ∈ PyramidPoly K p L ρ k := by
  classical
  change (∑ d ∈ g.support, _) ∈ PyramidPoly K p L ρ k
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd_in := hg d hd
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with hdvd
  · exact (PyramidPoly K p L ρ k).zero_mem
  · have ⟨_, hpyr, h0⟩ := isPyramid_sub_stepIdxNat hp hd_in.2 hdvd
    exact monomial_mem_pyramidPoly ⟨by have := hd_in.1; omega, hpyr⟩ _

lemma zPolyPyrDeriv_mem_pyramidSubmodule {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    {g : ZPoly K} (hg : g ∈ PyramidSubmodule K p) :
    zPolyPyrDeriv p g ∈ PyramidSubmodule K p := by
  classical
  change (∑ d ∈ g.support, _) ∈ PyramidSubmodule K p
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd_in := hg d hd
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with hdvd
  · exact (PyramidSubmodule K p).zero_mem
  · intro d' hd'
    have heq : d' = d - stepIdxNat j := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
    rw [heq]
    exact (isPyramid_sub_stepIdxNat hp hd_in hdvd).2.1

lemma algebraMap_zPoly_smul {K : Type*} [Field K] (c : K) (g : ZPoly K) :
    algebraMap (ZPoly K) (ZField K) (c • g) = c • algebraMap (ZPoly K) (ZField K) g := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K (ZPoly K) (ZField K)]


lemma zPolyPyrDeriv_iterate_mem_pyramidPoly {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    {L : ShiftZeroDiffOp K} {ρ : K} {k : ℕ} {g : ZPoly K}
    (hg : g ∈ PyramidPoly K p L ρ k) (l : ℕ) :
    (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] g ∈ PyramidPoly K p L ρ k := by
  induction l with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact zPolyPyrDeriv_mem_pyramidPoly hp ih

/-- The pyramid Euler polynomial operator `L₀` at exponent `a`:
`eulerPyramidOp p L a g = ∑_{l=0}^{L.order} χ_L^{[l]}(a) • (zPolyPyrDeriv p)^[l] g`. -/
def eulerPyramidOp {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (a : K) :
    ZPoly K →ₗ[K] ZPoly K where
  toFun g := ∑ l ∈ range (L.order + 1),
    ((hasseDeriv l (indicialPoly L)).eval a) • (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] g
  map_add' g₁ g₂ := by
    have hiter : ∀ l : ℕ,
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (g₁ + g₂) =
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] g₁ +
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] g₂ := by
      intro l; induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    simp_rw [hiter, smul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    have hiter : ∀ l : ℕ,
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (c • g) =
        c • (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] g := by
      intro l; induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    simp_rw [RingHom.id_apply, hiter, smul_comm _ c, Finset.smul_sum]


/-- The graded positive-characteristic function space `ℱ^ρ_L = t^ρ ∑_{k=0}^∞ ⨁_{α ∈ 𝒜_k} K z^α x^k`. -/
abbrev CharPFSpace (K : Type*) [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) :=
  ∀ k : ℕ, PyramidPoly K p L ρ k

/-- Action of a shift-zero differential operator `M` (with `M.order ≤ L.order`) on `CharPFSpace K p L ρ`,
defined directly on pyramid polynomials (degree `n` sums over `m ≤ n` and `j ≤ M.order`). -/
def charPApplyOp {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (L M : ShiftZeroDiffOp K) (ρ : K) :
    CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ where
  toFun f n :=
    ⟨∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
      (M.coeff m j) • ∑ l ∈ range (j + 1),
        ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
          (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f (n - m)).1, by
      refine Submodule.sum_mem _ fun m hm => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ =>
          Submodule.smul_mem _ _ ?_)
      have hle : n - m ≤ n := Nat.sub_le n m
      exact pyramidPoly_mono hle (zPolyPyrDeriv_iterate_mem_pyramidPoly hp (f (n - m)).2 l)⟩
  map_add' f₁ f₂ := by
    funext n
    apply Subtype.ext
    have hiter : ∀ (l : ℕ) (a b : ZPoly K),
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (a + b) =
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] a +
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] b := by
      intro l a b; induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    change ∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
        (M.coeff m j) • ∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] ((f₁ (n - m)).1 + (f₂ (n - m)).1) =
      (∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
        (M.coeff m j) • ∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f₁ (n - m)).1) +
      (∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
        (M.coeff m j) • ∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f₂ (n - m)).1)
    simp_rw [hiter, smul_add, Finset.sum_add_distrib]
    simp_rw [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext n
    apply Subtype.ext
    have hiter : ∀ (l : ℕ) (a : ZPoly K),
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (c • a) =
        c • (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] a := by
      intro l a; induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    change ∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
        (M.coeff m j) • ∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (c • (f (n - m)).1) =
      c • ∑ m ∈ range (n + 1), ∑ j ∈ range (M.order + 1),
        (M.coeff m j) • ∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((n - m : ℕ) : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f (n - m)).1
    simp_rw [hiter, Finset.smul_sum, smul_comm c]


/-- Canonical `K`-linear embedding `ℱ^ρ_L ↪ ℛ`, sending `f` to `t^ρ ∑_{k ≥ 0} algebraMap (f k) x^k`. -/
def embedCharPFSpace {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) :
    CharPFSpace K p L ρ →ₗ[K] EulerPrimClosure K where
  toFun f := epcTerm ρ
    { coeff := fun k => if 0 ≤ k then algebraMap (ZPoly K) (ZField K) (f k.toNat).1 else 0
      isPWO_support' := (int_isPWO_Ici 0).mono fun k hk => by
        by_contra hlt
        exact hk (by simp [show ¬(0 ≤ k) from hlt]) }
  map_add' f₁ f₂ := by
    rw [epcTerm_add]
    congr 1
    ext k
    simp only [HahnSeries.coeff_add]
    split_ifs
    · exact map_add (algebraMap (ZPoly K) (ZField K)) _ _
    · simp
  map_smul' c f := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro σ
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, RingHom.id_apply]
    by_cases h : ρ = σ
    · subst h
      rw [epcTerm_coeff_eq, epcTerm_coeff_eq]
      ext k
      simp only [HahnSeries.coeff_smul]
      split_ifs
      · exact algebraMap_zPoly_smul c _
      · simp
    · rw [epcTerm_coeff_ne h, epcTerm_coeff_ne h, smul_zero]


end FuchsArbitraryChar
end
