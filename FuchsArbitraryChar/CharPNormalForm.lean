module

public import FuchsArbitraryChar.CharPEuler
public import FuchsArbitraryChar.CharZeroNormalForm
public import FuchsArbitraryChar.Perturbation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Normal Form Theorem, Fuchs' Theorem, and Applications
(`arXiv:2307.01712`, Sections 3.4, 3.5, and 4)

Formalizes the culminating results of Fürnsinn–Hauser in prime characteristic `p > 0`:
1. **Pyramid index sets `𝒜_k` and function space `ℱ^ρ_L` (`CharPFSpace`)**:
   `lem:closed` (`epcApplyOp_embedCharPFSpace`) showing `x ∂` and every shift-zero differential
   operator `L` preserve the pyramid polynomial space `ℱ^ρ_L ⊆ ℛ`.
2. **Constructive right inverse `S` (`lem:surjectivity`)**:
   via the exact pyramid-defect invariant `Δ(γ, j) = γ_j / p - γ_{j+1}` and explicit lift
   `liftPyramid p α m`, proves `eulerPyramidOp L (ρ + k + 1) (eulerPyramidRightInv L ρ k g) = g`
   for all `g ∈ PyramidPoly K p L ρ k`.
3. **Normal Form Theorem in Positive Characteristic (`thm:nft`, `normal_form_theorem_charP`)**:
   applies `perturbation_lemma_graded` to construct explicit `K`-linear automorphisms
   `u = Id - S ∘ T` and `v = ∑_{m ≥ 0} (S ∘ T)^m` of `ℱ^ρ_L` satisfying `L ∘ v = L₀`.
4. **Fuchs' Theorem in Positive Characteristic (`thm:solp`, `fuchs_theorem_charP`)**:
   proves that `y_{ρ, i} = v_ρ(t^ρ z^{i^*})` form an `n`-dimensional `𝒞`-basis of
   `ker_ℛ(L)` for every regular singular `L` whose indicial polynomial splits over `K`.
5. **Section 4 Applications**:
   - Prime-field exponent specialization (avoiding `t`) and the characteristic-`p` exponential
     solution `expCharP` of `(x ∂ - x) y = 0` (`ex:ex`).
   - `lem:BG` (`grothendieck_p_curvature_implies_bezivin`): integral power-series bases reduce
     modulo every sufficiently large prime `p` to `𝔽_p((x^p))`-linearly independent solutions.
   - `prop:nolog`(c) (`honda_no_logarithms_of_mod_p_bases`): if `L_p y = 0` admits a full
     `𝔽_p((x^p))`-basis in `𝔽_p((x))` for almost all primes `p`, then the lifted characteristic-0
     solutions `v₀(x^ρ)` are free of logarithms `z`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-! ### Part 1: Pyramid Index Sets `𝒜_k`, `PyramidPoly`, and `lem:closed` -/

/-- Natural-number version of `i^* = (i, ⌊i/p⌋, ⌊i/p^2⌋, …)`. -/
def starIdxNat (p i : ℕ) : ℕ →₀ ℕ :=
  ∑ k ∈ range (i + 1), Finsupp.single k (i / p ^ k)

lemma starIdxNat_apply {p : ℕ} (hp : 1 < p) (i k : ℕ) :
    starIdxNat p i k = i / p ^ k := by
  unfold starIdxNat
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < i + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Finsupp.single_eq_of_ne (Ne.symm hjk)]
    · intro hn; exact absurd (Finset.mem_range.mpr hk) hn
  · rw [Finset.sum_eq_zero]
    · have hlt : i < p ^ k := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
        omega
      exact (Nat.div_eq_of_lt hlt).symm
    · intro j hj
      have hne : j ≠ k := by have := Finset.mem_range.mp hj; omega
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

lemma natToIntFinsupp_starIdxNat {p : ℕ} (hp : 1 < p) (i : ℕ) :
    natToIntFinsupp (starIdxNat p i) = starIdx p i := by
  ext k
  simp [natToIntFinsupp, starIdxNat_apply hp, starIdx_apply hp]

lemma isPyramid_starIdxNat {p : ℕ} (hp : 1 < p) (i : ℕ) : IsPyramid p (starIdxNat p i) := by
  intro j
  rw [starIdxNat_apply hp, starIdxNat_apply hp, pow_succ, ← Nat.div_div_eq_div_mul]

lemma inPyramidSet_starIdxNat {K : Type*} [Field K] {p : ℕ} (hp : 1 < p)
    (L : ShiftZeroDiffOp K) (ρ : K) {i : ℕ} (hi : i < (indicialPoly L).rootMultiplicity ρ) :
    InPyramidSet p L ρ 0 (starIdxNat p i) := by
  refine ⟨?_, isPyramid_starIdxNat hp i⟩
  rw [starIdxNat_apply hp, pow_zero, Nat.div_one, xiBound_zero]
  exact hi

lemma natToIntFinsupp_stepIdxNat (k : ℕ) :
    natToIntFinsupp (stepIdxNat k) = stepIdx k := by
  ext j
  simp only [natToIntFinsupp, Finsupp.mapRange_apply, stepIdxNat_apply, stepIdx_apply]
  split_ifs <;> simp

lemma natToIntFinsupp_sub {α β : ℕ →₀ ℕ} (h : β ≤ α) :
    natToIntFinsupp (α - β) = natToIntFinsupp α - natToIntFinsupp β := by
  ext j
  simp only [natToIntFinsupp, Finsupp.mapRange_apply, Finsupp.tsub_apply, Finsupp.sub_apply]
  exact Nat.cast_sub (h j)

/-- Agreement of `zPolyPyrDeriv` with `zEulerDeriv` under `algebraMap : ZPoly K → ZField K`
for every pyramid polynomial `g ∈ PyramidSubmodule K p`! -/
lemma algebraMap_zPolyPyrDeriv {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {g : ZPoly K} (hg : g ∈ PyramidSubmodule K p) :
    algebraMap (ZPoly K) (ZField K) (zPolyPyrDeriv p g) =
      zEulerDeriv (algebraMap (ZPoly K) (ZField K) g) := by
  classical
  have hp : p.Prime := Fact.out
  have hg_eq : g = ∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d) :=
    MvPolynomial.as_sum g
  conv_lhs => rw [hg_eq, map_sum, map_sum]
  conv_rhs => rw [hg_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hmon : algebraMap (ZPoly K) (ZField K) (MvPolynomial.monomial d (g.coeff d)) =
      (g.coeff d) • zMonom K (natToIntFinsupp d) := by
    rw [show MvPolynomial.monomial d (g.coeff d) = g.coeff d • MvPolynomial.monomial d 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
      algebraMap_zPoly_smul, zMonom_natToIntFinsupp]
  rw [zPolyPyrDeriv_monomial, hmon, zEulerDeriv.map_smul, zEulerDeriv_zMonom,
    map_sum, Finset.smul_sum]
  have hsupp : (natToIntFinsupp d).support = d.support := by
    ext j
    simp [natToIntFinsupp, Finsupp.mem_support_iff]
  rw [hsupp]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hdvd : p ∣ d j
  · simp only [hdvd, ↓reduceIte, map_zero]
    have hz : ((natToIntFinsupp d j : ℤ) : K) = 0 := by
      simp only [natToIntFinsupp, Finsupp.mapRange_apply, Int.cast_natCast]
      exact (CharP.cast_eq_zero_iff K p (d j)).mpr hdvd
    rw [hz, zero_smul, smul_zero]
  · simp only [hdvd, ↓reduceIte]
    have ⟨hle, _, _⟩ := isPyramid_sub_stepIdxNat hp.pos (hg d hd) hdvd
    rw [show MvPolynomial.monomial (d - stepIdxNat j) (g.coeff d * (d j : K)) =
          (g.coeff d * (d j : K)) • MvPolynomial.monomial (d - stepIdxNat j) 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
      algebraMap_zPoly_smul, ← zMonom_natToIntFinsupp, natToIntFinsupp_sub hle,
      natToIntFinsupp_stepIdxNat]
    simp only [natToIntFinsupp, Finsupp.mapRange_apply, Int.cast_natCast, smul_smul]

lemma algebraMap_zPolyPyrDeriv_iterate {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {g : ZPoly K} (hg : g ∈ PyramidSubmodule K p) :
    ∀ l : ℕ,
      algebraMap (ZPoly K) (ZField K) ((zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] g) =
        (zEulerDeriv : ZField K → ZField K)^[l] (algebraMap (ZPoly K) (ZField K) g) := by
  have hp : p.Prime := Fact.out
  intro l
  induction l generalizing g with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (zPolyPyrDeriv_mem_pyramidSubmodule hp.pos hg),
      algebraMap_zPolyPyrDeriv hg]

lemma algebraMap_eulerPyramidOp {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L : ShiftZeroDiffOp K) (a : K) {g : ZPoly K} (hg : g ∈ PyramidSubmodule K p) :
    algebraMap (ZPoly K) (ZField K) (eulerPyramidOp p L a g) =
      eulerZFieldOp L a (algebraMap (ZPoly K) (ZField K) g) := by
  simp only [eulerPyramidOp, eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [algebraMap_zPoly_smul, algebraMap_zPolyPyrDeriv_iterate hg l]

lemma charPApplyOp_decomp {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (L : ShiftZeroDiffOp K) (ρ : K) :
    charPApplyOp hp L L ρ = charPApplyOp hp L L.initialForm ρ - charPApplyOp hp L L.tail ρ := by
  apply LinearMap.ext; intro f; funext n; apply Subtype.ext
  change ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1), _ =
    (∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1), _) -
    (∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1), _)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hm0 : m = 0
  · simp [ShiftZeroDiffOp.initialForm, ShiftZeroDiffOp.tail, hm0]
  · simp [ShiftZeroDiffOp.initialForm, ShiftZeroDiffOp.tail, hm0]

lemma charPApplyOp_initialForm_val {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (L : ShiftZeroDiffOp K) (ρ : K) (f : CharPFSpace K p L ρ) (n : ℕ) :
    (charPApplyOp hp L L.initialForm ρ f n).1 = eulerPyramidOp p L (ρ + (n : K)) (f n).1 := by
  change ∑ m ∈ range (n + 1), ∑ j ∈ range (L.order + 1), _ = _
  rw [Finset.sum_eq_single 0]
  · simp only [ShiftZeroDiffOp.initialForm, ↓reduceIte, Nat.sub_zero]
    simp only [eulerPyramidOp, LinearMap.coe_mk, AddHom.coe_mk]
    -- Rewrite `∑ j ≤ n, c_{0,j} • ∑ l ≤ j, (fallingPoly j)^{[l]}(a) • δ^l(g)` as `∑ l ≤ n, χ_L^{[l]}(a) • δ^l(g)`
    have hswap : ∀ j ∈ range (L.order + 1),
        (L.coeff 0 j) • ∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + (n : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f n).1 =
        ∑ l ∈ range (L.order + 1),
          (L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (ρ + (n : K))) •
            (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f n).1 := by
      intro j hj
      have hjle : j ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.smul_sum]
      simp_rw [smul_smul]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjle)) ?_
      intro l _ hnot
      have hgt : j < l := by
        have := Finset.mem_range.not.mp hnot; omega
      have hdeg : (fallingPoly K j).natDegree < l := lt_of_le_of_lt (fallingPoly_natDegree K j).le hgt
      rw [hasseDeriv_eq_zero_of_natDegree_lt hdeg, Polynomial.eval_zero, mul_zero, zero_smul]
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    unfold indicialPoly
    have hhd_sum : hasseDeriv l (∑ j ∈ range (L.order + 1), Polynomial.C (L.coeff 0 j) * fallingPoly K j) =
        ∑ j ∈ range (L.order + 1), hasseDeriv l (Polynomial.C (L.coeff 0 j) * fallingPoly K j) := by
      ext d; simp [coeff_hasseDeriv, Polynomial.finsetSum_coeff, Finset.mul_sum]
    rw [hhd_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  · intro m _ hm0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [ShiftZeroDiffOp.initialForm, hm0]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hn

lemma charPApplyOp_tail_zero {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (L : ShiftZeroDiffOp K) (ρ : K) (f : CharPFSpace K p L ρ) :
    (charPApplyOp hp L L.tail ρ f 0).1 = 0 := by
  change ∑ m ∈ range 1, ∑ j ∈ range (L.order + 1), _ = 0
  simp [ShiftZeroDiffOp.tail]

lemma charPApplyOp_tail_mem_prev {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (L : ShiftZeroDiffOp K) (ρ : K) (f : CharPFSpace K p L ρ) (k : ℕ) :
    (charPApplyOp hp L L.tail ρ f (k + 1)).1 ∈ PyramidPoly K p L ρ k := by
  change ∑ m ∈ range (k + 2), ∑ j ∈ range (L.order + 1), _ ∈ PyramidPoly K p L ρ k
  refine Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun j _ => ?_
  by_cases hm0 : m = 0
  · simp [ShiftZeroDiffOp.tail, hm0]
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
    have hle : k + 1 - m ≤ k := by omega
    exact pyramidPoly_mono hle (zPolyPyrDeriv_iterate_mem_pyramidPoly hp (f (k + 1 - m)).2 l)

lemma embedCharPFSpace_coeff_eq {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K)
    (f : CharPFSpace K p L ρ) (k : ℤ) :
    ((embedCharPFSpace p L ρ f).coeff ρ).coeff k =
      if 0 ≤ k then algebraMap (ZPoly K) (ZField K) (f k.toNat).1 else 0 := by
  change ((epcTerm ρ _).coeff ρ).coeff k = _
  rw [epcTerm_coeff_eq]

lemma embedCharPFSpace_coeff_ne {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) {ρ σ : K}
    (h : ρ ≠ σ) (f : CharPFSpace K p L ρ) :
    (embedCharPFSpace p L ρ f).coeff σ = 0 :=
  epcTerm_coeff_ne h _

open Classical in
/-- Helper: coordinatewise action of `epcApplyOp M` on any single `t^ρ`-series `epcTerm ρ g`
supported on `k ≥ m₀`. -/
lemma epcApplyOp_epcTerm_coeff {K : Type*} [Field K] (M : ShiftZeroDiffOp K)
    (ρ σ : K) (g : ZLaurent K) {m₀ : ℤ} (hg : ∀ k < m₀, g.coeff k = 0) (k : ℤ) :
    ((epcApplyOp M (epcTerm ρ g)).coeff σ).coeff k =
      if ρ = σ ∧ m₀ ≤ k then
        ∑ m ∈ range ((k - m₀).toNat + 1), ∑ j ∈ range (M.order + 1),
          (M.coeff m j) • ∑ l ∈ range (j + 1),
            ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((k - (m : ℤ)) : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (k - (m : ℤ)))
      else 0 := by
  -- Express `((epcDeriv)^[j] (epcTerm ρ g))` coordinatewise
  have hderiv : ∀ (j : ℕ) (γ : K) (r : ℤ),
      (((epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (epcTerm ρ g)).coeff γ).coeff r =
        if ρ = γ then
          ∑ l ∈ range (j + 1),
            ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((r + (j : ℤ)) : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (r + (j : ℤ)))
        else 0 := by
    intro j
    induction j with
    | zero =>
      intro γ r
      by_cases h : ρ = γ
      · subst h; rw [Function.iterate_zero_apply, epcTerm_coeff_eq]
        simp [hasseDeriv_zero, fallingPoly_zero]
      · rw [Function.iterate_zero_apply, epcTerm_coeff_ne h, HahnSeries.coeff_zero]
        simp [h]
    | succ j ih =>
      intro γ r
      rw [Function.iterate_succ_apply']
      have hstep : ∀ (z : EulerPrimClosure K),
          ((epcDeriv z).coeff γ).coeff r =
            (γ + ((r + 1 : ℤ) : K)) • ((z.coeff γ).coeff (r + 1)) +
            zEulerDeriv ((z.coeff γ).coeff (r + 1)) := by
        intro z
        change ((epcXInv K * epcEulerDeriv z).coeff γ).coeff r = _
        have hmul_xinv : ∀ w : EulerPrimClosure K,
            ((epcXInv K * w).coeff γ).coeff r = (w.coeff γ).coeff (r + 1) := by
          intro w
          have hw : w = ∑ τ ∈ w.coeff.support, epcTerm τ (w.coeff τ) :=
            (AddMonoidAlgebra.sum_coeff_single w).symm
          conv_lhs => rw [hw, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          rw [HahnSeries.coeff_sum]
          by_cases hγ : γ ∈ w.coeff.support
          · rw [Finset.sum_eq_single γ]
            · unfold epcXInv epcTerm
              rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_same, hahn_coeff_single_mul, one_mul, sub_neg_eq_add]
            · intro τ _ hne
              unfold epcXInv epcTerm
              rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_of_ne hne.symm, HahnSeries.coeff_zero]
            · intro hn; exact absurd hγ hn
          · rw [Finsupp.notMem_support_iff.mp hγ, HahnSeries.coeff_zero]
            refine Finset.sum_eq_zero fun τ hτ => ?_
            have hne : γ ≠ τ := fun heq => hγ (heq ▸ hτ)
            unfold epcXInv epcTerm
            rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne hne, HahnSeries.coeff_zero]
        rw [hmul_xinv, epcEulerDeriv_coeff, HahnSeries.coeff_add, zLaurentEulerDeriv_coeff,
          HahnSeries.coeff_smul, add_right_comm, add_assoc, ← add_smul, add_comm]
      rw [hstep, ih γ (r + 1)]
      by_cases h : ρ = γ
      · subst h
        simp only [↓reduceIte]
        have hcast : r + 1 + (j : ℤ) = r + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, Finset.smul_sum, map_sum]
        have hrec := hasseDeriv_falling_recurrence (K := K) j
        have hrew : ∀ l ∈ range (j + 2),
            ((hasseDeriv l (fallingPoly K (j + 1))).eval (ρ + ((r + ((j + 1 : ℕ) : ℤ)) : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (r + ((j + 1 : ℕ) : ℤ))) =
            ((ρ + ((r + 1 : ℤ) : K)) •
              (((hasseDeriv l (fallingPoly K j)).eval (ρ + ((r + ((j + 1 : ℕ) : ℤ)) : K))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (r + ((j + 1 : ℕ) : ℤ))))) +
            (if l = 0 then 0 else
              ((hasseDeriv (l - 1) (fallingPoly K j)).eval (ρ + ((r + ((j + 1 : ℕ) : ℤ)) : K))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (r + ((j + 1 : ℕ) : ℤ)))) := by
          intro l _
          cases l with
          | zero =>
            rw [hasseDeriv_zero, hasseDeriv_zero, fallingPoly_succ]
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, ↓reduceIte, add_zero, smul_smul]
            congr 1; push_cast; ring
          | succ l =>
            have hr := congrArg (Polynomial.eval (ρ + ((r + ((j + 1 : ℕ) : ℤ)) : K))) (hrec l)
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hr
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [← hr, add_smul, add_comm, smul_smul]
            congr 1; congr 1; push_cast; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
        congr 1
        · conv_rhs => rw [Finset.sum_range_succ]
          have htop : hasseDeriv (j + 1) (fallingPoly K j) = 0 :=
            hasseDeriv_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (fallingPoly_natDegree K j).le (Nat.lt_succ_self j))
          rw [htop, Polynomial.eval_zero, zero_smul, smul_zero, add_zero]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 3; push_cast; ring
        · conv_rhs => rw [Finset.sum_range_succ']
          simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [zEulerDeriv.map_smul, Function.iterate_succ_apply']
          congr 2; push_cast; ring
      · simp [h]
  -- Now evaluate `epcApplyOp M (epcTerm ρ g)` at `(σ, k)`
  simp only [epcApplyOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
  have hterm : ∀ j ∈ range (M.order + 1),
      ((epcCoeffSeries M j * (epcX K) ^ j *
        (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (epcTerm ρ g)).coeff σ).coeff k =
      if ρ = σ ∧ m₀ ≤ k then
        ∑ m ∈ range ((k - m₀).toNat + 1),
          (M.coeff m j) • ∑ l ∈ range (j + 1),
            ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((k - (m : ℤ)) : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (k - (m : ℤ)))
      else 0 := by
    intro j _
    let w := (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (epcTerm ρ g)
    have hw_eq : w = epcTerm ρ (w.coeff ρ) := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro γ
      by_cases h : ρ = γ
      · subst h; rw [epcTerm_coeff_eq]
      · rw [epcTerm_coeff_ne h]; ext r; rw [hderiv j γ r]; simp [h]
    have hcoeff_mul : epcCoeffSeries M j * (epcX K) ^ j * w =
        epcTerm ρ ((epcCoeffSeries M j).coeff 0 * HahnSeries.single (j : ℤ) 1 * w.coeff ρ) := by
      have h1 : epcCoeffSeries M j = epcTerm 0 ((epcCoeffSeries M j).coeff 0) := by
        unfold epcCoeffSeries; rw [epcTerm_coeff_eq]
      conv_lhs => rw [h1, epcX_pow, hw_eq]
      unfold epcTerm
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        zero_add, zero_add]
    rw [hcoeff_mul]
    by_cases hρσ : ρ = σ
    · subst hρσ
      rw [epcTerm_coeff_eq, mul_assoc, HahnSeries.coeff_mul]
      have hw_coeff : ∀ r : ℤ, (HahnSeries.single (j : ℤ) (1 : ZField K) * w.coeff ρ).coeff r =
          ∑ l ∈ range (j + 1),
            ((hasseDeriv l (fallingPoly K j)).eval (ρ + (r : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff r) := by
        intro r
        rw [hahn_coeff_single_mul, one_mul, hderiv j ρ (r - j)]
        simp only [↓reduceIte, sub_add_cancel]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hcast : ((r - (j : ℤ) : ℤ) : K) + (((j : ℕ) : ℤ) : K) = (r : K) := by
          rw [Int.cast_sub]; ring
        rw [hcast]
      have hzero_lt : ∀ r < m₀, (HahnSeries.single (j : ℤ) (1 : ZField K) * w.coeff ρ).coeff r = 0 := by
        intro r hr
        rw [hw_coeff]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [hg r hr, iterate_map_zero (f := (zEulerDeriv : ZField K → ZField K)) (map_zero zEulerDeriv) l, smul_zero]
      by_cases hmk : m₀ ≤ k
      · simp only [true_and, hmk, ↓reduceIte]
        let f₁ := (epcCoeffSeries M j).coeff 0
        let f₂ := HahnSeries.single (j : ℤ) (1 : ZField K) * w.coeff ρ
        have hsub : Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support k ⊆
            (range ((k - m₀).toNat + 1)).image (fun m : ℕ => ((m : ℤ), k - (m : ℤ))) := by
          intro p hp
          rcases Finset.mem_antidiagonal.mp hp with ⟨h1, h2, h3⟩
          have hp1_nn : 0 ≤ p.1 := by
            by_contra hlt
            apply h1
            simp only [f₁, epcCoeffSeries, epcTerm_coeff_eq, hlt, ↓reduceIte]
          have hp2_ge : m₀ ≤ p.2 := by
            by_contra hlt
            exact h2 (hzero_lt p.2 (not_le.mp hlt))
          refine Finset.mem_image.mpr ⟨p.1.toNat, Finset.mem_range.mpr (by omega), ?_⟩
          exact Prod.ext (Int.toNat_of_nonneg hp1_nn) (by omega)
        rw [Finset.sum_subset hsub]
        · rw [Finset.sum_image (by
            intro a _ b _ heq
            exact Int.ofNat.inj (Prod.mk.inj heq).1)]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hf1 : f₁.coeff (m : ℤ) = algebraMap K (ZField K) (M.coeff m j) := by
            simp [f₁, epcCoeffSeries, epcTerm_coeff_eq]
          rw [hf1, hw_coeff, ← Algebra.smul_def]
          push_cast; rfl
        · intro p hp hnot
          by_cases h1 : f₁.coeff p.1 = 0
          · rw [h1, zero_mul]
          · by_cases h2 : f₂.coeff p.2 = 0
            · rw [h2, mul_zero]
            · exfalso
              rcases Finset.mem_image.mp hp with ⟨m, _, rfl⟩
              exact hnot (Finset.mem_antidiagonal.mpr ⟨h1, h2, by ring⟩)
      · simp only [true_and, hmk, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp => ?_
        rcases Finset.mem_antidiagonal.mp hp with ⟨h1, h2, h3⟩
        have hp1_nn : 0 ≤ p.1 := by
          by_contra hlt
          apply h1
          simp only [epcCoeffSeries, epcTerm_coeff_eq, hlt, ↓reduceIte]
        have hp2_lt : p.2 < m₀ := by omega
        exact absurd (hzero_lt p.2 hp2_lt) h2
    · simp only [hρσ, false_and, ↓reduceIte]
      rw [epcTerm_coeff_ne hρσ, HahnSeries.coeff_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : ρ = σ ∧ m₀ ≤ k
  · simp only [hcond, and_self, ↓reduceIte]
    rw [Finset.sum_comm]
  · simp [hcond]

/-- **`arXiv:2307.01712`, Lemma `lem:closed` (`ℱ^ρ_L` is closed under `L`)**:
the embedding `embedCharPFSpace : ℱ^ρ_L ↪ ℛ` intertwines `charPApplyOp` and `epcApplyOp`! -/
theorem epcApplyOp_embedCharPFSpace {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L M : ShiftZeroDiffOp K) (ρ : K) (f : CharPFSpace K p L ρ) :
    epcApplyOp M (embedCharPFSpace p L ρ f) =
      embedCharPFSpace p L ρ (charPApplyOp (Fact.out : p.Prime).pos L M ρ f) := by
  have hp : p.Prime := Fact.out
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro σ
  ext k
  have h1 := epcApplyOp_epcTerm_coeff M ρ σ
    { coeff := fun r => if 0 ≤ r then algebraMap (ZPoly K) (ZField K) (f r.toNat).1 else 0
      isPWO_support' := (int_isPWO_Ici 0).mono fun r hr => by
        by_contra hlt; exact hr (by simp [show ¬(0 ≤ r) from hlt]) }
    (m₀ := 0) (fun r hr => by simp [show ¬(0 ≤ r) by omega]) k
  change ((epcApplyOp M (epcTerm ρ _)).coeff σ).coeff k = _
  rw [h1]
  by_cases hρσ : ρ = σ
  · subst hρσ
    rw [embedCharPFSpace_coeff_eq]
    by_cases hk : 0 ≤ k
    · simp only [true_and, hk, ↓reduceIte, sub_zero]
      change _ = algebraMap (ZPoly K) (ZField K)
        (∑ m ∈ range (k.toNat + 1), ∑ j ∈ range (M.order + 1),
          (M.coeff m j) • ∑ l ∈ range (j + 1),
            ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((k.toNat - m : ℕ) : K))) •
              (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (f (k.toNat - m)).1)
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hnn : 0 ≤ k - (m : ℤ) := by omega
      have htoNat : (k - (m : ℤ)).toNat = k.toNat - m := by omega
      have hcast : ((k : K) - (((m : ℕ) : ℤ) : K)) = ((k.toNat - m : ℕ) : K) := by
        rw [← Int.cast_sub, ← Int.toNat_of_nonneg hnn, Int.cast_natCast, htoNat]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_zPoly_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [algebraMap_zPoly_smul, hcast]
      congr 1
      simp only [hnn, ↓reduceIte]
      rw [htoNat]
      have hpyr : (f (k.toNat - m)).1 ∈ PyramidSubmodule K p := fun d hd => ((f (k.toNat - m)).2 d hd).2
      exact (algebraMap_zPolyPyrDeriv_iterate hpyr l).symm
    · simp [hk]
  · simp only [hρσ, false_and, ↓reduceIte]
    rw [embedCharPFSpace_coeff_ne p L hρσ, HahnSeries.coeff_zero]

/-! ### Part 2: Pyramid Defect Invariant, Lift, and `lem:surjectivity` -/

/-- Exact natural-number telescoping identity for any pyramid `γ : ℕ →₀ ℕ` with support in `< N`:
`eVal p (natToIntFinsupp γ) + ∑_{j=0}^{N-1} (γ j / p - γ (j + 1)) * p^(j + 1) = γ 0`. -/
lemma eVal_pyramid_telescoping {p : ℕ} (_hp : 0 < p) {γ : ℕ →₀ ℕ} (hγ : IsPyramid p γ)
    {N : ℕ} (hN : ∀ j ≥ N, γ j = 0) :
    eVal p (natToIntFinsupp γ) + ∑ j ∈ range N, (γ j / p - γ (j + 1)) * p ^ (j + 1) = γ 0 := by
  have hsupp : (natToIntFinsupp γ).support ⊆ range N := by
    intro j hj
    rw [Finset.mem_range]
    by_contra hge
    have h0 := hN j (not_lt.mp hge)
    exact (Finsupp.mem_support_iff.mp hj) (by simp [natToIntFinsupp, h0])
  rw [eVal_eq_sum p _ hsupp]
  have hmod_nat : ∀ j : ℕ, modP p (natToIntFinsupp γ j) = γ j % p := fun j => by
    simp only [modP, natToIntFinsupp, Finsupp.mapRange_apply]
    have h1 : ((γ j : ℤ) % (p : ℤ)) = ((γ j % p : ℕ) : ℤ) := by omega
    rw [h1, Int.toNat_natCast]
  simp_rw [hmod_nat]
  -- Prove by induction on `N`: `∑_{j < N} (γ j % p) * p^j + ∑_{j < N} (γ j / p - γ (j+1)) * p^(j+1) + γ N * p^N = γ 0`
  have hind : ∀ M : ℕ,
      (∑ j ∈ range M, (γ j % p) * p ^ j) +
      (∑ j ∈ range M, (γ j / p - γ (j + 1)) * p ^ (j + 1)) +
      γ M * p ^ M = γ 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hdm : γ M % p + p * (γ M / p) = γ M := by
        rw [add_comm]; exact Nat.div_add_mod (γ M) p
      have hle : γ (M + 1) ≤ γ M / p := hγ M
      have hstep : (γ M % p) * p ^ M + (γ M / p - γ (M + 1)) * p ^ (M + 1) + γ (M + 1) * p ^ (M + 1) =
          γ M * p ^ M := by
        have h1 : (γ M / p - γ (M + 1)) * p ^ (M + 1) + γ (M + 1) * p ^ (M + 1) =
            (γ M / p) * p ^ (M + 1) := by
          rw [← add_mul, Nat.sub_add_cancel hle]
        rw [add_assoc, h1, pow_succ']
        calc (γ M % p) * p ^ M + (γ M / p) * (p * p ^ M)
            = (γ M % p + p * (γ M / p)) * p ^ M := by ring
          _ = γ M * p ^ M := by rw [hdm]
      omega
  have hM := hind N
  rw [hN N (le_refl N), zero_mul, add_zero] at hM
  exact hM

/-- Uniqueness of a pyramid from its `0`-th entry and defect sequence `j ↦ γ j / p - γ (j + 1)`. -/
lemma pyramid_eq_of_zero_and_defect {p : ℕ} {α β : ℕ →₀ ℕ} (hα : IsPyramid p α) (hβ : IsPyramid p β)
    (h0 : α 0 = β 0) (hdef : ∀ j : ℕ, α j / p - α (j + 1) = β j / p - β (j + 1)) :
    α = β := by
  ext j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h1 := hα j
    have h2 := hβ j
    have hd := hdef j
    rw [ih] at hd h1
    omega

/-- Explicit recursive coordinate function for the pyramid lift `liftPyramid p α m`. -/
def liftPyramidFn (p : ℕ) (α : ℕ →₀ ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => α 0 + m
  | j + 1 => α (j + 1) + liftPyramidFn p α m j / p - α j / p

lemma le_liftPyramidFn (p : ℕ) (α : ℕ →₀ ℕ) (m : ℕ) (j : ℕ) :
    α j ≤ liftPyramidFn p α m j := by
  induction j with
  | zero => simp [liftPyramidFn]
  | succ j ih =>
    have hdiv : α j / p ≤ liftPyramidFn p α m j / p := Nat.div_le_div_right ih
    simp only [liftPyramidFn]
    omega

lemma liftPyramidFn_pyramid {p : ℕ} {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m j : ℕ) :
    liftPyramidFn p α m (j + 1) ≤ liftPyramidFn p α m j / p ∧
    liftPyramidFn p α m j / p - liftPyramidFn p α m (j + 1) = α j / p - α (j + 1) := by
  have hdiv : α j / p ≤ liftPyramidFn p α m j / p := Nat.div_le_div_right (le_liftPyramidFn p α m j)
  have hpyr := hα j
  simp only [liftPyramidFn]
  omega

lemma liftPyramidFn_le_div_pow {p : ℕ} {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m j : ℕ) :
    liftPyramidFn p α m j ≤ (α 0 + m) / p ^ j := by
  induction j with
  | zero => simp [liftPyramidFn]
  | succ j ih =>
    calc liftPyramidFn p α m (j + 1) ≤ liftPyramidFn p α m j / p := (liftPyramidFn_pyramid hα m j).1
      _ ≤ ((α 0 + m) / p ^ j) / p := Nat.div_le_div_right ih
      _ = (α 0 + m) / p ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

/-- Explicit pyramid lift `liftPyramid p α m : ℕ →₀ ℕ`: increases `α 0` by `m` while preserving
every pyramid defect `γ j / p - γ (j + 1)`. -/
def liftPyramid (p : ℕ) (α : ℕ →₀ ℕ) (m : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range (α 0 + m + 1)) (fun j => if j ≤ α 0 + m then liftPyramidFn p α m j else 0)
    (fun j hj => Finset.mem_range.mpr (by
      by_contra hge
      exact hj (by simp [show ¬(j ≤ α 0 + m) by omega])))

lemma liftPyramid_apply {p : ℕ} (hp : 1 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m j : ℕ) :
    liftPyramid p α m j = liftPyramidFn p α m j := by
  unfold liftPyramid
  rw [Finsupp.onFinset_apply]
  split_ifs with hle
  · rfl
  · have hpow : α 0 + m < p ^ j := by
      have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left (by omega) j
      omega
    have h0 := liftPyramidFn_le_div_pow hα m j
    rw [Nat.div_eq_of_lt hpow] at h0
    omega

lemma liftPyramid_zero_apply {p : ℕ} (hp : 1 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m : ℕ) :
    liftPyramid p α m 0 = α 0 + m := by
  rw [liftPyramid_apply hp hα, liftPyramidFn]

lemma isPyramid_liftPyramid {p : ℕ} (hp : 1 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m : ℕ) :
    IsPyramid p (liftPyramid p α m) := fun j => by
  rw [liftPyramid_apply hp hα, liftPyramid_apply hp hα]
  exact (liftPyramidFn_pyramid hα m j).1

lemma defect_liftPyramid {p : ℕ} (hp : 1 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m j : ℕ) :
    liftPyramid p α m j / p - liftPyramid p α m (j + 1) = α j / p - α (j + 1) := by
  rw [liftPyramid_apply hp hα, liftPyramid_apply hp hα]
  exact (liftPyramidFn_pyramid hα m j).2

lemma eVal_liftPyramid {p : ℕ} (hp : 1 < p) {α : ℕ →₀ ℕ} (hα : IsPyramid p α) (m : ℕ) :
    eVal p (natToIntFinsupp (liftPyramid p α m)) = eVal p (natToIntFinsupp α) + m := by
  let N := α 0 + m + 1
  have hβ := isPyramid_liftPyramid hp hα m
  have ht1 := eVal_pyramid_telescoping (by omega : 0 < p) hα (N := N)
    (fun j hj => isPyramid_eq_zero_of_ge hp hα (by omega))
  have ht2 := eVal_pyramid_telescoping (by omega : 0 < p) hβ (N := N)
    (fun j hj => isPyramid_eq_zero_of_ge hp hβ (by rw [liftPyramid_zero_apply hp hα]; omega))
  have hsum_eq : ∑ j ∈ range N, (liftPyramid p α m j / p - liftPyramid p α m (j + 1)) * p ^ (j + 1) =
      ∑ j ∈ range N, (α j / p - α (j + 1)) * p ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ => by rw [defect_liftPyramid hp hα m j]
  rw [hsum_eq, liftPyramid_zero_apply hp hα] at ht2
  omega

/-- One step of `leadStep p` on a pyramid `γ` with `0 < eVal p γ` produces a pyramid `γ'`
with `γ' 0 = γ 0 - 1` and the EXACT SAME defect function! -/
lemma leadStep_pyramid_invariant {p : ℕ} (hp : p.Prime) {γ : ℕ →₀ ℕ} (hγ : IsPyramid p γ)
    (hpos : 0 < eVal p (natToIntFinsupp γ)) :
    let j₀ := minNonDiv p (natToIntFinsupp γ)
    stepIdxNat j₀ ≤ γ ∧
    leadStep p (natToIntFinsupp γ) = natToIntFinsupp (γ - stepIdxNat j₀) ∧
    IsPyramid p (γ - stepIdxNat j₀) ∧
    (γ - stepIdxNat j₀) 0 = γ 0 - 1 ∧
    (∀ j : ℕ, (γ - stepIdxNat j₀) j / p - (γ - stepIdxNat j₀) (j + 1) = γ j / p - γ (j + 1)) := by
  classical
  dsimp only
  have hex : ∃ k : ℕ, modP p (natToIntFinsupp γ k) ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h0 : eVal p (natToIntFinsupp γ) = 0 := (eVal_eq_zero_iff hp _).mpr fun k =>
      (modP_eq_zero_iff hp.pos _).mp (hnot k)
    omega
  set j₀ := minNonDiv p (natToIntFinsupp γ)
  have hj₀_eq : j₀ = Nat.find hex := by
    simp only [j₀, minNonDiv, hex, ↓reduceDIte]
  have hj₀_ne : modP p (natToIntFinsupp γ j₀) ≠ 0 := by
    rw [hj₀_eq]; exact Nat.find_spec hex
  have hj₀_min : ∀ j < j₀, modP p (natToIntFinsupp γ j) = 0 := fun j hj => by
    rw [hj₀_eq] at hj
    by_contra hne; exact Nat.find_min hex hj hne
  have hj₀_ndvd : ¬ (p ∣ γ j₀) := by
    intro hdvd
    apply hj₀_ne
    exact (modP_eq_zero_iff hp.pos _).mpr (by simpa [natToIntFinsupp] using Int.natCast_dvd_natCast.mpr hdvd)
  have ⟨hle, hpyr, h0⟩ := isPyramid_sub_stepIdxNat hp.pos hγ hj₀_ndvd
  have hlead_eq : leadStep p (natToIntFinsupp γ) = natToIntFinsupp (γ - stepIdxNat j₀) := by
    unfold leadStep
    rw [natToIntFinsupp_sub hle, natToIntFinsupp_stepIdxNat]
  refine ⟨hle, hlead_eq, hpyr, h0, fun j => ?_⟩
  simp only [Finsupp.tsub_apply, stepIdxNat_apply]
  by_cases hj1 : j + 1 ≤ j₀
  · have hj_lt : j < j₀ := by omega
    have hj_le : j ≤ j₀ := by omega
    simp only [hj1, hj_le, ↓reduceIte]
    have hdvd_j : p ∣ γ j := by
      have h1 := (modP_eq_zero_iff hp.pos _).mp (hj₀_min j hj_lt)
      exact Int.natCast_dvd_natCast.mp (by simpa [natToIntFinsupp] using h1)
    have hj_pos : 0 < γ j := isPyramid_pos_of_le hγ hj_le
      (Nat.pos_of_ne_zero fun h => hj₀_ndvd (by rw [h]; exact dvd_zero p))
    have hj1_pos : 0 < γ (j + 1) := isPyramid_pos_of_le hγ hj1
      (Nat.pos_of_ne_zero fun h => hj₀_ndvd (by rw [h]; exact dvd_zero p))
    obtain ⟨q, hq⟩ := hdvd_j
    have hq_pos : 0 < q := by
      have : 0 < p * q := by rw [← hq]; exact hj_pos
      exact Nat.pos_of_mul_pos_left this
    have hdiv_j : γ j / p = q := by rw [hq, Nat.mul_div_right q hp.pos]
    have hdiv_sub : (γ j - 1) / p = q - 1 := by
      have hrew : γ j - 1 = p * (q - 1) + (p - 1) := by
        have := hp.pos
        have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
        rw [hq, Nat.mul_sub_left_distrib, mul_one]; omega
      rw [hrew, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
    have hle_pyr := hγ j
    rw [hdiv_j] at hle_pyr ⊢
    rw [hdiv_sub]
    omega
  · by_cases hj : j ≤ j₀
    · have heq : j = j₀ := by omega
      subst heq
      simp only [le_refl, show ¬(j₀ + 1 ≤ j₀) by omega, ↓reduceIte, Nat.sub_zero]
      have hmod : 0 < γ j₀ % p := Nat.pos_of_ne_zero fun h => hj₀_ndvd (Nat.dvd_of_mod_eq_zero h)
      have hdm := Nat.div_add_mod (γ j₀) p
      have hsub : γ j₀ - 1 = p * (γ j₀ / p) + (γ j₀ % p - 1) := by omega
      have hlt : γ j₀ % p - 1 < p := by have := Nat.mod_lt (γ j₀) hp.pos; omega
      rw [hsub, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
    · simp only [hj1, hj, ↓reduceIte, Nat.sub_zero]

/-- **Core combinatorial theorem of `lem:surjectivity`**:
iterating `leadStep p` exactly `m` times on `liftPyramid p α m` lands back on `α` IDENTICALLY! -/
theorem leadStep_iterate_liftPyramid {p : ℕ} (hp : p.Prime) {α : ℕ →₀ ℕ} (hα : IsPyramid p α)
    (m : ℕ) :
    (leadStep p)^[m] (natToIntFinsupp (liftPyramid p α m)) = natToIntFinsupp α := by
  let β := liftPyramid p α m
  have hβ_pyr : IsPyramid p β := isPyramid_liftPyramid hp.one_lt hα m
  have hβ_eval : eVal p (natToIntFinsupp β) = eVal p (natToIntFinsupp α) + m :=
    eVal_liftPyramid hp.one_lt hα m
  -- Inductively track the pyramid after `r ≤ m` steps
  have htrack : ∀ r ≤ m,
      ∃ γ : ℕ →₀ ℕ,
        IsPyramid p γ ∧
        (leadStep p)^[r] (natToIntFinsupp β) = natToIntFinsupp γ ∧
        γ 0 = β 0 - r ∧
        eVal p (natToIntFinsupp γ) = eVal p (natToIntFinsupp β) - r ∧
        (∀ j : ℕ, γ j / p - γ (j + 1) = α j / p - α (j + 1)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨β, hβ_pyr, rfl, by simp, by simp, defect_liftPyramid hp.one_lt hα m⟩
    | succ r ih =>
      intro hr
      obtain ⟨γ, hγ_pyr, hγ_eq, hγ0, hγ_ev, hγ_def⟩ := ih (Nat.le_of_succ_le hr)
      have hpos : 0 < eVal p (natToIntFinsupp γ) := by omega
      have hstep := leadStep_pyramid_invariant hp hγ_pyr hpos
      let j₀ := minNonDiv p (natToIntFinsupp γ)
      let γ' := γ - stepIdxNat j₀
      have hev' : eVal p (natToIntFinsupp γ') = eVal p (natToIntFinsupp γ) - 1 := by
        rw [← hstep.2.1]
        have hex : ∃ k : ℕ, modP p (natToIntFinsupp γ k) ≠ 0 := by
          by_contra hnot; push Not at hnot
          have h0 := (eVal_eq_zero_iff hp _).mpr fun k => (modP_eq_zero_iff hp.pos _).mp (hnot k)
          omega
        have hj₀_eq : j₀ = Nat.find hex := by simp only [j₀, minNonDiv, hex, ↓reduceDIte]
        have h1 := (eVal_sub_stepIdx hp (natToIntFinsupp γ) (hj₀_eq ▸ Nat.find_spec hex)).2.1
          (fun j hj => by by_contra hne; exact Nat.find_min hex (hj₀_eq ▸ hj) hne)
        change eVal p (natToIntFinsupp γ - stepIdx j₀) = eVal p (natToIntFinsupp γ) - 1
        omega
      refine ⟨γ', hstep.2.2.1, ?_, ?_, ?_, fun j => (hstep.2.2.2.2 j).trans (hγ_def j)⟩
      · rw [Function.iterate_succ_apply', hγ_eq, hstep.2.1]
      · rw [hstep.2.2.2.1, hγ0, Nat.sub_sub]
      · rw [hev', hγ_ev, Nat.sub_sub]
  obtain ⟨γ, hγ_pyr, hγ_eq, hγ0, _, hγ_def⟩ := htrack m (le_refl m)
  rw [hγ_eq]
  congr 1
  refine pyramid_eq_of_zero_and_defect hγ_pyr hα ?_ hγ_def
  rw [hγ0, liftPyramid_zero_apply hp.one_lt hα, Nat.add_sub_cancel]

/-- Every monomial in the support of `(zPolyPyrDeriv p)^[l] (z^β)` has `0`-th coordinate `β 0 - l`
(and if `β 0 < l`, the polynomial is `0`). -/
lemma zPolyPyrDeriv_iterate_monomial_coord0 {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    {β : ℕ →₀ ℕ} (hβ : IsPyramid p β) (c : K) :
    ∀ (l : ℕ) (d : ℕ →₀ ℕ),
      d ∈ ((zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (MvPolynomial.monomial β c)).support →
      IsPyramid p d ∧ l ≤ β 0 ∧ d 0 = β 0 - l := by
  intro l
  induction l with
  | zero =>
    intro d hd
    have heq : d = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst heq; exact ⟨hβ, Nat.zero_le _, by simp⟩
  | succ l ih =>
    intro d hd
    rw [Function.iterate_succ_apply'] at hd
    let g := (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (MvPolynomial.monomial β c)
    have hg_eq : g = ∑ d₁ ∈ g.support, MvPolynomial.monomial d₁ (g.coeff d₁) :=
      MvPolynomial.as_sum g
    change d ∈ (zPolyPyrDeriv p g).support at hd
    rw [hg_eq, map_sum] at hd
    obtain ⟨d₁, hd₁_supp, hd₁_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    rw [zPolyPyrDeriv_monomial] at hd₁_mem
    obtain ⟨j, _, hj_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd₁_mem)
    by_cases hdvd : p ∣ d₁ j
    · simp [hdvd] at hj_mem
    · simp only [hdvd, ↓reduceIte] at hj_mem
      have hdeq : d = d₁ - stepIdxNat j :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hj_mem)
      have ⟨hd₁_pyr, hl_le, hd₁_0⟩ := ih d₁ hd₁_supp
      have ⟨hle, hd_pyr, hd0⟩ := isPyramid_sub_stepIdxNat hp hd₁_pyr hdvd
      have hd₁_pos : 0 < d₁ 0 := hle 0 |>.trans_lt' (by simp [stepIdxNat_apply])
      rw [hdeq]
      exact ⟨hd_pyr, by omega, by rw [hd0, hd₁_0, Nat.sub_sub]⟩

/-- Leading-term expansion of `eulerPyramidOp p L a` on `z^{liftPyramid p α m}` where
`m = (indicialPoly L).rootMultiplicity a`:
`eulerPyramidOp p L a (z^β) = c_lead • z^α + R` with `c_lead ≠ 0`, `R ∈ PyramidPoly K p L ρ k`,
and every monomial `γ ∈ R.support` satisfies `eVal p (natToIntFinsupp γ) < eVal p (natToIntFinsupp α)`. -/
lemma eulerPyramidOp_liftPyramid_lead {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ)
    {α : ℕ →₀ ℕ} (hα : InPyramidSet p L ρ k α) :
    let a := ρ + ((k + 1 : ℕ) : K)
    let m := (indicialPoly L).rootMultiplicity a
    let β := liftPyramid p α m
    InPyramidSet p L ρ (k + 1) β ∧
    ∃ c : K, c ≠ 0 ∧
      ∃ R : ZPoly K,
        R ∈ PyramidPoly K p L ρ k ∧
        (∀ γ ∈ R.support, eVal p (natToIntFinsupp γ) < eVal p (natToIntFinsupp α)) ∧
        eulerPyramidOp p L a (MvPolynomial.monomial β 1) =
          MvPolynomial.monomial α c + R := by
  classical
  have hp : p.Prime := Fact.out
  intro a m β
  have hβ_pyr : IsPyramid p β := isPyramid_liftPyramid hp.one_lt hα.2 m
  have hβ_0 : β 0 = α 0 + m := liftPyramid_zero_apply hp.one_lt hα.2 m
  have hβ_in : InPyramidSet p L ρ (k + 1) β := by
    refine ⟨?_, hβ_pyr⟩
    rw [hβ_0, xiBound_succ]
    exact Nat.add_lt_add_right hα.1 m
  have hβ_eval : eVal p (natToIntFinsupp β) = eVal p (natToIntFinsupp α) + m :=
    eVal_liftPyramid hp.one_lt hα.2 m
  -- Compute `Q := eulerPyramidOp p L a (monomial β 1)` and show `Q ∈ PyramidPoly K p L ρ k`
  let Q := eulerPyramidOp p L a (MvPolynomial.monomial β 1)
  have hQ_in : Q ∈ PyramidPoly K p L ρ k := by
    change ∑ l ∈ range (L.order + 1),
      ((hasseDeriv l (indicialPoly L)).eval a) •
        (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] (MvPolynomial.monomial β 1) ∈ PyramidPoly K p L ρ k
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hlm : l < m
    · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlm, zero_smul]
      exact (PyramidPoly K p L ρ k).zero_mem
    · refine Submodule.smul_mem _ _ fun d hd => ?_
      have ⟨hd_pyr, _, hd0⟩ := zPolyPyrDeriv_iterate_monomial_coord0 hp.pos hβ_pyr (1 : K) l d hd
      have hα0 : α 0 < xiBound L ρ k := hα.1
      exact ⟨by omega, hd_pyr⟩
  -- Compute `algebraMap Q = eulerZFieldOp L a (z^β)` and compare with `zEulerDeriv_iterate_zMonom_lead`!
  have hβ_sub : MvPolynomial.monomial β (1 : K) ∈ PyramidSubmodule K p := by
    intro d hd
    have heq : d = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    rwa [heq]
  have halg_Q : algebraMap (ZPoly K) (ZField K) Q = eulerZFieldOp L a (zMonom K (natToIntFinsupp β)) := by
    rw [algebraMap_eulerPyramidOp L a hβ_sub, zMonom_natToIntFinsupp]
  have hm_le : m ≤ L.order := by
    have h1 : m ≤ (indicialPoly L).natDegree := by
      change (indicialPoly L).rootMultiplicity a ≤ (indicialPoly L).natDegree
      rw [← Polynomial.count_roots]
      exact (Multiset.count_le_card a _).trans (Polynomial.card_roots' _)
    exact h1.trans (natDegree_indicialPoly_le L)
  have hχm_ne : (hasseDeriv m (indicialPoly L)).eval a ≠ 0 :=
    eval_hasseDeriv_rootMultiplicity_ne_zero hχ a
  obtain ⟨cLead, hcLead_ne, _, RLead, hRLead, hM_step⟩ :=
    zEulerDeriv_iterate_zMonom_lead (K := K) (p := p) (natToIntFinsupp β) m (by omega)
  rw [show (leadStep p)^[m] (natToIntFinsupp β) = natToIntFinsupp α from
      leadStep_iterate_liftPyramid hp hα.2 m] at hM_step
  rw [hβ_eval, Nat.add_sub_cancel] at hRLead
  -- Every term `l > m` in `eulerZFieldOp L a (z^β)` lies in `EValLT K p (eVal p α)`
  have hQ_eq_lead : algebraMap (ZPoly K) (ZField K) Q =
      ((hasseDeriv m (indicialPoly L)).eval a * cLead) • zMonom K (natToIntFinsupp α) +
      (((hasseDeriv m (indicialPoly L)).eval a) • RLead +
        ∑ l ∈ (range (L.order + 1)).filter (fun l => m < l),
          ((hasseDeriv l (indicialPoly L)).eval a) •
            (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (natToIntFinsupp β))) := by
    rw [halg_Q]
    simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hm_mem : m ∈ range (L.order + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)
    rw [← Finset.add_sum_erase _ _ hm_mem, hM_step, smul_add, smul_smul, add_assoc]
    congr 2
    have herase : ∑ l ∈ (range (L.order + 1)).erase m,
        ((hasseDeriv l (indicialPoly L)).eval a) •
          (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (natToIntFinsupp β)) =
        ∑ l ∈ (range (L.order + 1)).filter (fun l => m < l),
          ((hasseDeriv l (indicialPoly L)).eval a) •
            (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (natToIntFinsupp β)) := by
      refine (Finset.sum_subset (fun l hl => by
        rcases Finset.mem_filter.mp hl with ⟨h1, h2⟩
        exact Finset.mem_erase.mpr ⟨by omega, h1⟩) ?_).symm
      intro l hl hnot
      have hne : l ≠ m := (Finset.mem_erase.mp hl).1
      have hlt : l < m := by
        have h1 := (Finset.mem_erase.mp hl).2
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨h1, by omega⟩)
      rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlt, zero_smul]
    exact herase
  have hTail_mem : (((hasseDeriv m (indicialPoly L)).eval a) • RLead +
      ∑ l ∈ (range (L.order + 1)).filter (fun l => m < l),
        ((hasseDeriv l (indicialPoly L)).eval a) •
          (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (natToIntFinsupp β))) ∈
      EValLT K p (eVal p (natToIntFinsupp α)) := by
    refine (EValLT K p _).add_mem (Submodule.smul_mem _ _ hRLead) (Submodule.sum_mem _ fun l hl => ?_)
    have hml : m < l := (Finset.mem_filter.mp hl).2
    refine Submodule.smul_mem _ _ ?_
    have hmem : ∀ (r : ℕ) (y : ZField K) (B : ℕ), y ∈ EValLT K p B →
        (zEulerDeriv : ZField K → ZField K)^[r] y ∈ EValLT K p (B - r) := by
      intro r; induction r with
      | zero => intro y B hy; simpa using hy
      | succ r ihr =>
        intro y B hy
        rw [Function.iterate_succ_apply']
        have := zEulerDeriv_mem_eValLT (K := K) (p := p) (ihr y B hy)
        rwa [Nat.sub_sub] at this
    have hstart : zMonom K (natToIntFinsupp β) ∈ EValLT K p (eVal p (natToIntFinsupp β) + 1) :=
      Submodule.subset_span ⟨natToIntFinsupp β, Nat.lt_succ_self _, rfl⟩
    have hres := hmem l _ _ hstart
    refine Submodule.span_mono (fun x hx => ?_) hres
    rcases hx with ⟨γ, hγ, rfl⟩
    exact ⟨γ, by omega, rfl⟩
  -- Compare `algebraMap Q = ∑_{γ ∈ Q.support} Q.coeff γ • z^γ` with `c_tot • z^α + tail`
  let cTot : K := (hasseDeriv m (indicialPoly L)).eval a * cLead
  have hcTot_ne : cTot ≠ 0 := mul_ne_zero hχm_ne hcLead_ne
  let R : ZPoly K := Q - MvPolynomial.monomial α cTot
  have hR_in : R ∈ PyramidPoly K p L ρ k :=
    (PyramidPoly K p L ρ k).sub_mem hQ_in (monomial_mem_pyramidPoly hα cTot)
  -- `algebraMap R ∈ EValLT K p (eVal p α)` implies every `γ ∈ R.support` has `eVal p γ < eVal p α`!
  have halg_R : algebraMap (ZPoly K) (ZField K) R ∈ EValLT K p (eVal p (natToIntFinsupp α)) := by
    have h1 : algebraMap (ZPoly K) (ZField K) R =
        algebraMap (ZPoly K) (ZField K) Q - cTot • zMonom K (natToIntFinsupp α) := by
      simp only [R, map_sub]
      congr 1
      rw [show MvPolynomial.monomial α cTot = cTot • MvPolynomial.monomial α 1 by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        algebraMap_zPoly_smul, zMonom_natToIntFinsupp]
    rw [h1, hQ_eq_lead, add_sub_cancel_left]
    exact hTail_mem
  have hR_eVal : ∀ γ ∈ R.support, eVal p (natToIntFinsupp γ) < eVal p (natToIntFinsupp α) := by
    intro γ hγ_supp
    by_contra hge
    rw [EValLT, Submodule.mem_span_iff_exists_finset_subset] at halg_R
    obtain ⟨fSpan, Sspan, hSsub, hfsupp, hsum_span⟩ := halg_R
    -- Linear independence of `zMonom K δ` over `K` (shift all exponents into `ℕ →₀ ℕ` and extract polynomial coeff)
    have hlin : ∀ (T : Finset (ℕ →₀ ℤ)) (coeffT : (ℕ →₀ ℤ) → K),
        (∑ δ ∈ T, coeffT δ • zMonom K δ) = 0 → ∀ δ ∈ T, coeffT δ = 0 := by
      intro T coeffT hsum0 δ hδ
      let vars : Finset ℕ := T.biUnion Finsupp.support
      let bound : ℕ := T.sup (fun δ' => vars.sup fun j => (δ' j).natAbs)
      let M : ℕ →₀ ℕ := ∑ j ∈ vars, Finsupp.single j bound
      have hM_ge : ∀ δ' ∈ T, ∀ j : ℕ, 0 ≤ δ' j + (M j : ℤ) := by
        intro δ' hδ' j
        by_cases hj : j ∈ vars
        · have hMj : M j = bound := by
            unfold M
            rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
            · simp
            · intro r _ hrj; simp [Finsupp.single_eq_of_ne (Ne.symm hrj)]
            · intro hn; exact absurd hj hn
          have hle : (δ' j).natAbs ≤ bound :=
            le_trans (Finset.le_sup (f := fun j => (δ' j).natAbs) hj)
              (Finset.le_sup (f := fun δ' => vars.sup fun j => (δ' j).natAbs) hδ')
          rw [hMj]; omega
        · have h0 : δ' j = 0 := by
            by_contra hne
            exact hj (Finset.mem_biUnion.mpr ⟨δ', hδ', Finsupp.mem_support_iff.mpr hne⟩)
          rw [h0, zero_add]; exact Nat.cast_nonneg _
      have hmul0 := congrArg (· * zMonom K (natToIntFinsupp M)) hsum0
      rw [zero_mul, Finset.sum_mul] at hmul0
      let shiftNat : (ℕ →₀ ℤ) → (ℕ →₀ ℕ) := fun δ' =>
        Finsupp.onFinset vars (fun j => if j ∈ vars then (δ' j + (M j : ℤ)).toNat else 0)
          (fun j hj => by by_contra hn; exact hj (by simp [hn]))
      have hshift_eq : ∀ δ' ∈ T, natToIntFinsupp (shiftNat δ') = δ' + natToIntFinsupp M := by
        intro δ' hδ'
        ext j
        simp only [natToIntFinsupp, Finsupp.mapRange_apply, shiftNat, Finsupp.onFinset_apply,
          Finsupp.add_apply]
        by_cases hj : j ∈ vars
        · simp only [hj, ↓reduceIte]
          exact Int.toNat_of_nonneg (hM_ge δ' hδ' j)
        · simp only [hj, ↓reduceIte, Nat.cast_zero]
          have h1 : δ' j = 0 := by
            by_contra hne; exact hj (Finset.mem_biUnion.mpr ⟨δ', hδ', Finsupp.mem_support_iff.mpr hne⟩)
          have h2 : M j = 0 := by
            unfold M; rw [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun r hr => ?_
            exact Finsupp.single_eq_of_ne (fun heq => hj (heq ▸ hr))
          simp [h1, h2]
      have hpoly0 : algebraMap (ZPoly K) (ZField K)
          (∑ δ' ∈ T, MvPolynomial.monomial (shiftNat δ') (coeffT δ')) = 0 := by
        rw [map_sum, ← hmul0]
        refine Finset.sum_congr rfl fun δ' hδ' => ?_
        rw [show MvPolynomial.monomial (shiftNat δ') (coeffT δ') =
              coeffT δ' • MvPolynomial.monomial (shiftNat δ') 1 by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
          algebraMap_zPoly_smul, ← zMonom_natToIntFinsupp, hshift_eq δ' hδ', zMonom_add, smul_mul_assoc]
      have hP0 : (∑ δ' ∈ T, MvPolynomial.monomial (shiftNat δ') (coeffT δ')) = 0 :=
        (IsFractionRing.injective (ZPoly K) (ZField K)) (by rw [hpoly0, map_zero])
      have hcoeff := congrArg (fun P : ZPoly K => P.coeff (shiftNat δ)) hP0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_sum,
        Finset.sum_eq_single δ] at hcoeff
      · simpa [MvPolynomial.coeff_monomial] using hcoeff
      · intro δ' hδ' hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : shiftNat δ' ≠ shiftNat δ := by
          intro heq
          apply hne
          have := congrArg natToIntFinsupp heq
          rw [hshift_eq δ' hδ', hshift_eq δ hδ] at this
          exact add_right_cancel this
        simp [hne']
      · intro hn; exact absurd hδ hn
    have hex_δ : ∀ x ∈ Sspan, ∃ δ : ℕ →₀ ℤ, eVal p δ < eVal p (natToIntFinsupp α) ∧ zMonom K δ = x :=
      fun x hx => let ⟨δ, hlt, heq⟩ := hSsub hx; ⟨δ, hlt, heq.symm⟩
    choose δOf hδOf_lt hδOf_eq using hex_δ
    let T_span : Finset (ℕ →₀ ℤ) := Sspan.attach.image fun x => δOf x.1 x.2
    let T_R : Finset (ℕ →₀ ℤ) := R.support.image natToIntFinsupp
    let T : Finset (ℕ →₀ ℤ) := T_span ∪ T_R
    have hcoeff_R : algebraMap (ZPoly K) (ZField K) R =
        ∑ δ ∈ T_R, (R.coeff (δ.mapRange Int.toNat (by simp))) • zMonom K δ := by
      conv_lhs => rw [MvPolynomial.as_sum R, map_sum]
      rw [Finset.sum_image (by
        intro d₁ _ d₂ _ heq
        ext j
        have := congrArg (fun f : ℕ →₀ ℤ => f j) heq
        exact Int.ofNat.inj (by simpa [natToIntFinsupp] using this))]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hback : (natToIntFinsupp d).mapRange Int.toNat (by simp) = d := by
        ext j; simp [natToIntFinsupp]
      rw [hback, show MvPolynomial.monomial d (R.coeff d) = R.coeff d • MvPolynomial.monomial d 1 by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        algebraMap_zPoly_smul, zMonom_natToIntFinsupp]
    let cR : (ℕ →₀ ℤ) → K := fun δ =>
      if δ ∈ T_R then R.coeff (δ.mapRange Int.toNat (by simp)) else 0
    let cS : (ℕ →₀ ℤ) → K := fun δ =>
      ∑ x ∈ Sspan.attach.filter (fun x => δOf x.1 x.2 = δ), fSpan x.1
    have hsum_R : ∑ δ ∈ T, cR δ • zMonom K δ = algebraMap (ZPoly K) (ZField K) R := by
      rw [hcoeff_R]
      rw [← Finset.sum_subset Finset.subset_union_right (fun δ _ hnot => by simp [cR, hnot])]
      refine Finset.sum_congr rfl fun δ hδ => by simp [cR, hδ]
    have hsum_S : ∑ δ ∈ T, cS δ • zMonom K δ = algebraMap (ZPoly K) (ZField K) R := by
      rw [← hsum_span, ← Finset.sum_attach Sspan (fun x => fSpan x • x)]
      have hmaps : ∀ x ∈ Sspan.attach, δOf x.1 x.2 ∈ T := fun x _ =>
        Finset.mem_union_left T_R (Finset.mem_image_of_mem _ (Finset.mem_attach _ x))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [cS, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have heq := (Finset.mem_filter.mp hx).2
      rw [← heq, hδOf_eq x.1 x.2]
    have hdiff0 : ∑ δ ∈ T, (cR δ - cS δ) • zMonom K δ = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, hsum_R, hsum_S, sub_self]
    have hγ_mem : natToIntFinsupp γ ∈ T :=
      Finset.mem_union_right T_span (Finset.mem_image_of_mem _ hγ_supp)
    have hzero_coeff := hlin T (fun δ => cR δ - cS δ) hdiff0 (natToIntFinsupp γ) hγ_mem
    have hcS_zero : cS (natToIntFinsupp γ) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have heq := (Finset.mem_filter.mp hx).2
      have hlt := hδOf_lt x.1 x.2
      rw [heq] at hlt
      exact absurd hlt hge
    have hcR_val : cR (natToIntFinsupp γ) = R.coeff γ := by
      have hmem : natToIntFinsupp γ ∈ T_R := Finset.mem_image_of_mem _ hγ_supp
      simp only [cR, hmem, ↓reduceIte]
      congr 1; ext j; simp [natToIntFinsupp]
    rw [hcR_val, hcS_zero, sub_zero] at hzero_coeff
    exact (MvPolynomial.mem_support_iff.mp hγ_supp) hzero_coeff
  exact ⟨hβ_in, cTot, hcTot_ne, R, hR_in, hR_eVal, by simp only [R, add_sub_cancel]; rfl⟩

/-- Leading coefficient `c_lead(α) ≠ 0` in `eulerPyramidOp p L (ρ + k + 1) (z^{liftPyramid p α m})`. -/
def pyramidLiftLeadCoeff {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ) (α : ℕ →₀ ℕ) : K :=
  letI := Classical.propDecidable
  if hα : InPyramidSet p L ρ k α then
    Classical.choose (eulerPyramidOp_liftPyramid_lead (K := K) (p := p) hχ ρ k hα).2
  else 1

lemma pyramidLiftLeadCoeff_spec {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ)
    {α : ℕ →₀ ℕ} (hα : InPyramidSet p L ρ k α) :
    let a := ρ + ((k + 1 : ℕ) : K)
    let m := (indicialPoly L).rootMultiplicity a
    let β := liftPyramid p α m
    let c := pyramidLiftLeadCoeff (p := p) hχ ρ k α
    c ≠ 0 ∧
    ∃ R : ZPoly K,
      R ∈ PyramidPoly K p L ρ k ∧
      (∀ γ ∈ R.support, eVal p (natToIntFinsupp γ) < eVal p (natToIntFinsupp α)) ∧
      eulerPyramidOp p L a (MvPolynomial.monomial β 1) = MvPolynomial.monomial α c + R := by
  simp only [pyramidLiftLeadCoeff, hα, ↓reduceDIte]
  exact Classical.choose_spec (eulerPyramidOp_liftPyramid_lead (K := K) (p := p) hχ ρ k hα).2

/-- One-layer linear lift `liftTopLayer N : PyramidPoly k →ₗ[K] PyramidPoly (k + 1)`
inverting the monomials with `eVal p α = N`. -/
def pyramidLiftTopLayer {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k N : ℕ) :
    PyramidPoly K p L ρ k →ₗ[K] PyramidPoly K p L ρ (k + 1) where
  toFun g :=
    let a := ρ + ((k + 1 : ℕ) : K)
    let m := (indicialPoly L).rootMultiplicity a
    ⟨∑ α ∈ g.1.support,
      if eVal p (natToIntFinsupp α) = N then
        MvPolynomial.monomial (liftPyramid p α m) (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹)
      else 0, by
      classical
      refine Submodule.sum_mem _ fun α hα => ?_
      split_ifs
      · exact monomial_mem_pyramidPoly
          (eulerPyramidOp_liftPyramid_lead (K := K) (p := p) hχ ρ k (g.2 α hα)).1 _
      · exact (PyramidPoly K p L ρ (k + 1)).zero_mem⟩
  map_add' g₁ g₂ := by
    classical
    apply Subtype.ext
    let a := ρ + ((k + 1 : ℕ) : K)
    let m := (indicialPoly L).rootMultiplicity a
    let s := g₁.1.support ∪ g₂.1.support
    have hrew : ∀ (h : ZPoly K) (hs : h.support ⊆ s),
        (∑ α ∈ h.support,
          if eVal p (natToIntFinsupp α) = N then
            MvPolynomial.monomial (liftPyramid p α m) (h.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹)
          else 0) =
        ∑ α ∈ s,
          if eVal p (natToIntFinsupp α) = N then
            MvPolynomial.monomial (liftPyramid p α m) (h.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹)
          else 0 := by
      intro h hs
      refine Finset.sum_subset hs fun α _ hnot => ?_
      have hz : h.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
      split_ifs <;> simp [hz]
    change (∑ α ∈ (g₁.1 + g₂.1).support, _) = (∑ α ∈ g₁.1.support, _) + (∑ α ∈ g₂.1.support, _)
    simp only [Submodule.coe_add]
    rw [hrew (g₁.1 + g₂.1) MvPolynomial.support_add, hrew g₁.1 Finset.subset_union_left,
      hrew g₂.1 Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, map_add]
    · simp
  map_smul' r g := by
    classical
    apply Subtype.ext
    simp only [RingHom.id_apply]
    change (∑ α ∈ (r • g.1).support, _) = r • (∑ α ∈ g.1.support, _)
    simp only [Submodule.coe_smul]
    rw [Finset.smul_sum]
    have hsub : (r • g.1).support ⊆ g.1.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs
      · rw [MvPolynomial.smul_monomial, smul_eq_mul, MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
      · simp
    · intro α _ hnot
      have hz : (r • g.1).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
      split_ifs
      · rw [hz, zero_mul, map_zero]
      · rfl

lemma eulerPyramidOp_liftTopLayer_mem {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k N : ℕ)
    (g : PyramidPoly K p L ρ k) :
    eulerPyramidOp p L (ρ + ((k + 1 : ℕ) : K)) (pyramidLiftTopLayer (p := p) hχ ρ k N g).1 ∈
      PyramidPoly K p L ρ k := by
  classical
  let a := ρ + ((k + 1 : ℕ) : K)
  let m := (indicialPoly L).rootMultiplicity a
  change eulerPyramidOp p L a (∑ α ∈ g.1.support, _) ∈ PyramidPoly K p L ρ k
  rw [map_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  split_ifs
  · obtain ⟨_, R, hR_in, _, hEq⟩ := pyramidLiftLeadCoeff_spec (p := p) hχ ρ k (g.2 α hα)
    rw [show MvPolynomial.monomial (liftPyramid p α m) (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) =
          (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) • MvPolynomial.monomial (liftPyramid p α m) 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hEq]
    exact Submodule.smul_mem _ _
      ((PyramidPoly K p L ρ k).add_mem (monomial_mem_pyramidPoly (g.2 α hα) _) hR_in)
  · rw [map_zero]; exact (PyramidPoly K p L ρ k).zero_mem

lemma pyramidLiftTopLayer_support_eVal {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k N : ℕ)
    (g : PyramidPoly K p L ρ k) :
    ∀ β ∈ (pyramidLiftTopLayer (p := p) hχ ρ k N g).1.support,
      (indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K)) ≤ eVal p (natToIntFinsupp β) := by
  classical
  have hp : p.Prime := Fact.out
  intro β hβ
  change β ∈ (∑ α ∈ g.1.support, _ : ZPoly K).support at hβ
  obtain ⟨α, hα, hβ_term⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
  split_ifs at hβ_term with hev
  · have heq : β = liftPyramid p α ((indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K))) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ_term)
    rw [heq, eVal_liftPyramid hp.one_lt (g.2 α hα).2]
    omega
  · simp at hβ_term

/-- Helper linear map `g ↦ g - L₀(liftTopLayer N g)` inside `PyramidPoly K p L ρ k`. -/
def pyramidStepRemainder {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k N : ℕ) :
    PyramidPoly K p L ρ k →ₗ[K] PyramidPoly K p L ρ k where
  toFun g :=
    ⟨g.1 - eulerPyramidOp p L (ρ + ((k + 1 : ℕ) : K)) (pyramidLiftTopLayer (p := p) hχ ρ k N g).1,
      (PyramidPoly K p L ρ k).sub_mem g.2 (eulerPyramidOp_liftTopLayer_mem (p := p) hχ ρ k N g)⟩
  map_add' g₁ g₂ := by
    apply Subtype.ext
    change (g₁.1 + g₂.1) - eulerPyramidOp p L _ ((pyramidLiftTopLayer hχ ρ k N (g₁ + g₂)).1) =
      (g₁.1 - eulerPyramidOp p L _ ((pyramidLiftTopLayer hχ ρ k N g₁).1)) +
      (g₂.1 - eulerPyramidOp p L _ ((pyramidLiftTopLayer hχ ρ k N g₂).1))
    rw [map_add]
    change (g₁.1 + g₂.1) - eulerPyramidOp p L _ ((pyramidLiftTopLayer hχ ρ k N g₁).1 +
      (pyramidLiftTopLayer hχ ρ k N g₂).1) = _
    rw [map_add]; abel
  map_smul' r g := by
    apply Subtype.ext
    simp only [RingHom.id_apply]
    change r • g.1 - eulerPyramidOp p L _ ((pyramidLiftTopLayer hχ ρ k N (r • g)).1) =
      r • (g.1 - eulerPyramidOp p L _ ((pyramidLiftTopLayer hχ ρ k N g).1))
    rw [map_smul]
    change r • g.1 - eulerPyramidOp p L _ (r • (pyramidLiftTopLayer hχ ρ k N g).1) = _
    rw [map_smul, smul_sub]

/-- Every monomial in `pyramidStepRemainder N g` has `eVal < N` whenever every monomial of `g`
has `eVal < N + 1`. -/
lemma pyramidStepRemainder_eVal_lt {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k N : ℕ)
    (g : PyramidPoly K p L ρ k)
    (hg : ∀ α ∈ g.1.support, eVal p (natToIntFinsupp α) < N + 1) :
    ∀ γ ∈ (pyramidStepRemainder (p := p) hχ ρ k N g).1.support,
      eVal p (natToIntFinsupp γ) < N := by
  classical
  let a := ρ + ((k + 1 : ℕ) : K)
  let m := (indicialPoly L).rootMultiplicity a
  intro γ hγ
  by_contra hge
  apply MvPolynomial.mem_support_iff.mp hγ
  change (g.1 - eulerPyramidOp p L a (pyramidLiftTopLayer (p := p) hχ ρ k N g).1).coeff γ = 0
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hL0_coeff : (eulerPyramidOp p L a (pyramidLiftTopLayer (p := p) hχ ρ k N g).1).coeff γ =
      if eVal p (natToIntFinsupp γ) = N then g.1.coeff γ else 0 := by
    change (eulerPyramidOp p L a (∑ α ∈ g.1.support, _)).coeff γ = _
    rw [map_sum, MvPolynomial.coeff_sum]
    by_cases hγN : eVal p (natToIntFinsupp γ) = N
    · simp only [hγN, ↓reduceIte]
      by_cases hγ_supp : γ ∈ g.1.support
      · rw [Finset.sum_eq_single γ]
        · simp only [hγN, ↓reduceIte]
          obtain ⟨hc_ne, R, _, hR_lt, hEq⟩ := pyramidLiftLeadCoeff_spec (p := p) hχ ρ k (g.2 γ hγ_supp)
          rw [show MvPolynomial.monomial (liftPyramid p γ m) (g.1.coeff γ * (pyramidLiftLeadCoeff (p := p) hχ ρ k γ)⁻¹) =
                (g.1.coeff γ * (pyramidLiftLeadCoeff (p := p) hχ ρ k γ)⁻¹) • MvPolynomial.monomial (liftPyramid p γ m) 1 by
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hEq,
            smul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
          have hR0 : R.coeff γ = 0 := by
            by_contra hne
            have hlt := hR_lt γ (MvPolynomial.mem_support_iff.mpr hne)
            omega
          simp [hR0]
        · intro α hα hαγ
          split_ifs with hαN
          · obtain ⟨_, R, _, hR_lt, hEq⟩ := pyramidLiftLeadCoeff_spec (p := p) hχ ρ k (g.2 α hα)
            rw [show MvPolynomial.monomial (liftPyramid p α m) (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) =
                  (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) • MvPolynomial.monomial (liftPyramid p α m) 1 by
                rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hEq,
              smul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
              MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
            simp only [hαγ, ↓reduceIte, smul_zero, zero_add]
            have hR0 : R.coeff γ = 0 := by
              by_contra hne
              have hlt := hR_lt γ (MvPolynomial.mem_support_iff.mpr hne)
              omega
            rw [hR0, smul_zero]
          · simp
        · intro hn; exact absurd hγ_supp hn
      · rw [MvPolynomial.notMem_support_iff.mp hγ_supp]
        refine Finset.sum_eq_zero fun α hα => ?_
        have hαγ : α ≠ γ := fun heq => hγ_supp (heq ▸ hα)
        split_ifs with hαN
        · obtain ⟨_, R, _, hR_lt, hEq⟩ := pyramidLiftLeadCoeff_spec (p := p) hχ ρ k (g.2 α hα)
          rw [show MvPolynomial.monomial (liftPyramid p α m) (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) =
                (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) • MvPolynomial.monomial (liftPyramid p α m) 1 by
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hEq,
            smul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
          simp only [hαγ, ↓reduceIte, smul_zero, zero_add]
          have hR0 : R.coeff γ = 0 := by
            by_contra hne
            have hlt := hR_lt γ (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [hR0, smul_zero]
        · simp
    · simp only [hγN, ↓reduceIte]
      refine Finset.sum_eq_zero fun α hα => ?_
      split_ifs with hαN
      · obtain ⟨_, R, _, hR_lt, hEq⟩ := pyramidLiftLeadCoeff_spec (p := p) hχ ρ k (g.2 α hα)
        have hαγ : α ≠ γ := fun heq => hγN (heq ▸ hαN)
        rw [show MvPolynomial.monomial (liftPyramid p α m) (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) =
              (g.1.coeff α * (pyramidLiftLeadCoeff (p := p) hχ ρ k α)⁻¹) • MvPolynomial.monomial (liftPyramid p α m) 1 by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hEq,
          smul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        simp only [hαγ, ↓reduceIte, smul_zero, zero_add]
        have hR0 : R.coeff γ = 0 := by
          by_contra hne
          have hlt := hR_lt γ (MvPolynomial.mem_support_iff.mpr hne)
          omega
        rw [hR0, smul_zero]
      · simp
  rw [hL0_coeff]
  by_cases hγN : eVal p (natToIntFinsupp γ) = N
  · simp [hγN]
  · simp only [hγN, ↓reduceIte, sub_zero]
    by_contra hne
    have hlt := hg γ (MvPolynomial.mem_support_iff.mpr hne)
    omega

/-- Recursive constructive right inverse `eulerPyramidRightInvAux N : PyramidPoly k →ₗ[K] PyramidPoly (k + 1)`. -/
def eulerPyramidRightInvAux {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ) :
    ℕ → PyramidPoly K p L ρ k →ₗ[K] PyramidPoly K p L ρ (k + 1)
  | 0 => 0
  | N + 1 =>
    pyramidLiftTopLayer (p := p) hχ ρ k N +
      (eulerPyramidRightInvAux hχ ρ k N).comp (pyramidStepRemainder (p := p) hχ ρ k N)

lemma eulerPyramidOp_rightInvAux {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ) :
    ∀ (N : ℕ) (g : PyramidPoly K p L ρ k),
      (∀ α ∈ g.1.support, eVal p (natToIntFinsupp α) < N) →
      eulerPyramidOp p L (ρ + ((k + 1 : ℕ) : K))
        (eulerPyramidRightInvAux (p := p) hχ ρ k N g).1 = g.1 := by
  intro N
  induction N with
  | zero =>
    intro g hg
    have hg0 : g.1 = 0 := by
      by_contra hne
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hne
      exact Nat.not_lt_zero _ (hg α hα)
    simp [eulerPyramidRightInvAux, hg0]
  | succ N ih =>
    intro g hg
    change eulerPyramidOp p L (ρ + ((k + 1 : ℕ) : K))
      ((pyramidLiftTopLayer (p := p) hχ ρ k N g).1 +
        (eulerPyramidRightInvAux (p := p) hχ ρ k N (pyramidStepRemainder (p := p) hχ ρ k N g)).1) = g.1
    rw [map_add, ih _ (pyramidStepRemainder_eVal_lt (p := p) hχ ρ k N g hg)]
    change eulerPyramidOp p L _ (pyramidLiftTopLayer (p := p) hχ ρ k N g).1 +
      (g.1 - eulerPyramidOp p L _ (pyramidLiftTopLayer (p := p) hχ ρ k N g).1) = g.1
    abel

lemma eulerPyramidRightInvAux_support_eVal {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ) :
    ∀ (N : ℕ) (g : PyramidPoly K p L ρ k) (β : ℕ →₀ ℕ),
      β ∈ (eulerPyramidRightInvAux (p := p) hχ ρ k N g).1.support →
      (indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K)) ≤ eVal p (natToIntFinsupp β) := by
  intro N
  induction N with
  | zero =>
    intro g β hβ
    simp [eulerPyramidRightInvAux] at hβ
  | succ N ih =>
    intro g β hβ
    change β ∈ ((pyramidLiftTopLayer (p := p) hχ ρ k N g).1 +
      (eulerPyramidRightInvAux (p := p) hχ ρ k N (pyramidStepRemainder (p := p) hχ ρ k N g)).1).support at hβ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h1 | h2
    · exact pyramidLiftTopLayer_support_eVal (p := p) hχ ρ k N g β h1
    · exact ih _ β h2

/-- Degree-`(k + 1)` constructive right inverse `S_{k+1} : PyramidPoly k →ₗ[K] PyramidPoly (k + 1)`. -/
def eulerPyramidRightInv {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ) :
    PyramidPoly K p L ρ k →ₗ[K] PyramidPoly K p L ρ (k + 1) :=
  eulerPyramidRightInvAux (p := p) hχ ρ k (xiBound L ρ k)

/-- **`arXiv:2307.01712`, Proposition `lem:surjectivity`**:
for EVERY `g ∈ PyramidPoly K p L ρ k`, `L₀(S_{k+1}(g)) = g` and `S_{k+1}(g)` lies in the
complement `eVal ≥ mult(χ_L, ρ + k + 1)`! -/
theorem eulerPyramidOp_eulerPyramidRightInv {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ)
    (g : PyramidPoly K p L ρ k) :
    eulerPyramidOp p L (ρ + ((k + 1 : ℕ) : K)) (eulerPyramidRightInv (p := p) hχ ρ k g).1 = g.1 ∧
    ∀ β ∈ (eulerPyramidRightInv (p := p) hχ ρ k g).1.support,
      (indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K)) ≤ eVal p (natToIntFinsupp β) := by
  have hp : p.Prime := Fact.out
  refine ⟨eulerPyramidOp_rightInvAux (p := p) hχ ρ k (xiBound L ρ k) g fun α hα => ?_,
    eulerPyramidRightInvAux_support_eVal (p := p) hχ ρ k (xiBound L ρ k) g⟩
  have hα_in := g.2 α hα
  have htele := eVal_pyramid_telescoping hp.pos hα_in.2 (N := α 0 + 1)
    (fun j hj => isPyramid_eq_zero_of_ge hp.one_lt hα_in.2 (by omega))
  have hle : eVal p (natToIntFinsupp α) ≤ α 0 := by omega
  exact lt_of_le_of_lt hle hα_in.1

/-! ### Part 3: Normal Form Theorem in Positive Characteristic (`thm:nft`) -/

/-- Global right inverse `S : CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ` of `L₀` on `x · ℱ^ρ_L`.
At degree `0`, `S f 0 = 0`; at degree `k + 1`, `S f (k + 1)` projects `f (k + 1)` onto `PyramidPoly k`
and applies `eulerPyramidRightInv L ρ k`. -/
def projPyramidPrev {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K) (ρ : K) (k : ℕ) :
    PyramidPoly K p L ρ (k + 1) →ₗ[K] PyramidPoly K p L ρ k where
  toFun g :=
    ⟨∑ α ∈ g.1.support, if α 0 < xiBound L ρ k then MvPolynomial.monomial α (g.1.coeff α) else 0, by
      refine Submodule.sum_mem _ fun α hα => ?_
      split_ifs with hlt
      · exact monomial_mem_pyramidPoly ⟨hlt, (g.2 α hα).2⟩ _
      · exact (PyramidPoly K p L ρ k).zero_mem⟩
  map_add' g₁ g₂ := by
    apply Subtype.ext
    let s := g₁.1.support ∪ g₂.1.support
    have hrew : ∀ (h : ZPoly K) (hs : h.support ⊆ s),
        (∑ α ∈ h.support, if α 0 < xiBound L ρ k then MvPolynomial.monomial α (h.coeff α) else 0) =
        ∑ α ∈ s, if α 0 < xiBound L ρ k then MvPolynomial.monomial α (h.coeff α) else 0 := by
      intro h hs
      refine Finset.sum_subset hs fun α _ hnot => ?_
      have hz : h.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
      split_ifs <;> simp [hz]
    change (∑ α ∈ (g₁.1 + g₂.1).support, _) = (∑ α ∈ g₁.1.support, _) + (∑ α ∈ g₂.1.support, _)
    simp only [Submodule.coe_add]
    rw [hrew (g₁.1 + g₂.1) MvPolynomial.support_add, hrew g₁.1 Finset.subset_union_left,
      hrew g₂.1 Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  map_smul' r g := by
    apply Subtype.ext
    simp only [RingHom.id_apply]
    change (∑ α ∈ (r • g.1).support, _) = r • (∑ α ∈ g.1.support, _)
    simp only [Submodule.coe_smul]
    rw [Finset.smul_sum]
    have hsub : (r • g.1).support ⊆ g.1.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs
      · rw [MvPolynomial.smul_monomial, smul_eq_mul, MvPolynomial.coeff_smul, smul_eq_mul]
      · simp
    · intro α _ hnot
      have hz : (r • g.1).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
      split_ifs
      · rw [hz, map_zero]
      · rfl

lemma projPyramidPrev_eq_self {K : Type*} [Field K] {p : ℕ} {L : ShiftZeroDiffOp K} {ρ : K} {k : ℕ}
    (g : PyramidPoly K p L ρ (k + 1)) (hg : g.1 ∈ PyramidPoly K p L ρ k) :
    (projPyramidPrev p L ρ k g).1 = g.1 := by
  change (∑ α ∈ g.1.support, if α 0 < xiBound L ρ k then MvPolynomial.monomial α (g.1.coeff α) else 0) = g.1
  conv_rhs => rw [MvPolynomial.as_sum g.1]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp [(hg α hα).1]

/-- Global `K`-linear right inverse `S : CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ`. -/
def charPRightInv {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ where
  toFun f n :=
    match n with
    | 0 => 0
    | k + 1 => eulerPyramidRightInv (p := p) hχ ρ k (projPyramidPrev p L ρ k (f (k + 1)))
  map_add' f₁ f₂ := by
    funext n; cases n with
    | zero => simp
    | succ k => simp [map_add]
  map_smul' r f := by
    funext n; cases n with
    | zero => simp
    | succ k => simp [map_smul]

lemma charPApplyOp_initialForm_comp_rightInv_tail {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K)
    (f : CharPFSpace K p L ρ) :
    charPApplyOp (Fact.out : p.Prime).pos L L.initialForm ρ
      (charPRightInv (p := p) hχ ρ (charPApplyOp (Fact.out : p.Prime).pos L L.tail ρ f)) =
    charPApplyOp (Fact.out : p.Prime).pos L L.tail ρ f := by
  have hp : p.Prime := Fact.out
  funext n
  apply Subtype.ext
  rw [charPApplyOp_initialForm_val]
  cases n with
  | zero =>
    rw [charPApplyOp_tail_zero]
    simp [charPRightInv]
  | succ k =>
    change eulerPyramidOp p L (ρ + ((k + 1 : ℕ) : K))
      (eulerPyramidRightInv (p := p) hχ ρ k
        (projPyramidPrev p L ρ k (charPApplyOp hp.pos L L.tail ρ f (k + 1)))).1 = _
    rw [(eulerPyramidOp_eulerPyramidRightInv (p := p) hχ ρ k _).1,
      projPyramidPrev_eq_self _ (charPApplyOp_tail_mem_prev hp.pos L ρ f k)]

lemma charPRightInv_comp_tail_strictlyOrderIncreasing {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    StrictlyOrderIncreasing
      ((charPRightInv (p := p) hχ ρ).comp (charPApplyOp (Fact.out : p.Prime).pos L L.tail ρ)) := by
  have hp : p.Prime := Fact.out
  intro f n hvan
  cases n with
  | zero => rfl
  | succ k =>
    have ht0 : charPApplyOp hp.pos L L.tail ρ f (k + 1) = 0 := by
      apply Subtype.ext
      change ∑ m ∈ range (k + 2), ∑ j ∈ range (L.order + 1), _ = 0
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j _ => ?_
      by_cases hm0 : m = 0
      · simp [ShiftZeroDiffOp.tail, hm0]
      · have hlt : k + 1 - m < k + 1 := by
          have := Finset.mem_range.mp hm; omega
        rw [hvan (k + 1 - m) hlt]
        refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun l _ => ?_))
        have hz : (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] 0 = 0 :=
          iterate_map_zero (f := (zPolyPyrDeriv p : ZPoly K → ZPoly K)) (map_zero (zPolyPyrDeriv p)) l
        change _ • (zPolyPyrDeriv p : ZPoly K → ZPoly K)^[l] 0 = 0
        rw [hz, smul_zero]
    change eulerPyramidRightInv (p := p) hχ ρ k
      (projPyramidPrev p L ρ k (charPApplyOp hp.pos L L.tail ρ f (k + 1))) = 0
    rw [ht0, map_zero, map_zero]

/-- Explicit positive-characteristic normal-form automorphism `u = Id - S ∘ T` on `ℱ^ρ_L`. -/
def charPNormalFormU {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ :=
  LinearMap.id - (charPRightInv (p := p) hχ ρ).comp (charPApplyOp (Fact.out : p.Prime).pos L L.tail ρ)

/-- Explicit positive-characteristic inverse automorphism `v = ∑_{m ≥ 0} (S ∘ T)^m` on `ℱ^ρ_L`. -/
def charPNormalFormV {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ :=
  gradedNeumannInv
    ((charPRightInv (p := p) hχ ρ).comp (charPApplyOp (Fact.out : p.Prime).pos L L.tail ρ))

/-- **`arXiv:2307.01712`, Theorem `thm:nft` (Normal Form Theorem in Positive Characteristic)**:
over ANY field `K` of prime characteristic `p > 0`, for ANY shift-zero differential operator `L`
with nonzero indicial polynomial `χ_L ≠ 0` and ANY `ρ ∈ K`:
1. `u = Id - S ∘ T` and `v = ∑_{m ≥ 0} (S ∘ T)^m` are mutually inverse `K`-linear automorphisms
   of `ℱ^ρ_L = CharPFSpace K p L ρ`.
2. `L₀ ∘ u = L` and `L ∘ v = L₀` on `ℱ^ρ_L` (and under `embedCharPFSpace : ℱ^ρ_L ↪ ℛ`).
3. `v` preserves the leading term in `x` of every series in `ℱ^ρ_L`. -/
theorem normal_form_theorem_charP {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    (∀ f : CharPFSpace K p L ρ, charPNormalFormU (p := p) hχ ρ (charPNormalFormV (p := p) hχ ρ f) = f) ∧
    (∀ f : CharPFSpace K p L ρ, charPNormalFormV (p := p) hχ ρ (charPNormalFormU (p := p) hχ ρ f) = f) ∧
    (∀ f : CharPFSpace K p L ρ,
      charPApplyOp (Fact.out : p.Prime).pos L L.initialForm ρ (charPNormalFormU (p := p) hχ ρ f) =
        charPApplyOp (Fact.out : p.Prime).pos L L ρ f) ∧
    (∀ f : CharPFSpace K p L ρ,
      charPApplyOp (Fact.out : p.Prime).pos L L ρ (charPNormalFormV (p := p) hχ ρ f) =
        charPApplyOp (Fact.out : p.Prime).pos L L.initialForm ρ f) ∧
    (∀ (f : CharPFSpace K p L ρ) (n : ℕ),
      (∀ k < n, f k = 0) → charPNormalFormV (p := p) hχ ρ f n = f n) ∧
    (∀ f : CharPFSpace K p L ρ,
      epcApplyOp L (embedCharPFSpace p L ρ (charPNormalFormV (p := p) hχ ρ f)) =
        epcApplyOp L.initialForm (embedCharPFSpace p L ρ f)) := by
  have hp : p.Prime := Fact.out
  have hpert := perturbation_lemma_graded
    (charPApplyOp hp.pos L L ρ)
    (charPApplyOp hp.pos L L.initialForm ρ)
    (charPApplyOp hp.pos L L.tail ρ)
    (charPRightInv (p := p) hχ ρ)
    (charPApplyOp_decomp hp.pos L ρ)
    (charPApplyOp_initialForm_comp_rightInv_tail (p := p) hχ ρ)
    (charPRightInv_comp_tail_strictlyOrderIncreasing (p := p) hχ ρ)
  refine ⟨hpert.1, hpert.2.1, hpert.2.2.1, hpert.2.2.2.1, hpert.2.2.2.2, fun f => ?_⟩
  rw [epcApplyOp_embedCharPFSpace, epcApplyOp_embedCharPFSpace]
  exact congrArg (embedCharPFSpace p L ρ) (hpert.2.2.2.1 f)

/-! ### Part 4: Fuchs' Theorem in Positive Characteristic (`thm:solp`) -/

/-- Seed element `t^ρ z^{i^*}` inside `CharPFSpace K p L q.1.1` for `q : CharPEulerIdx L`. -/
def charPBasisSeed {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    (L : ShiftZeroDiffOp K) (q : CharPEulerIdx L) : CharPFSpace K p L q.1.1 :=
  fun k =>
    if hk : k = 0 then
      ⟨MvPolynomial.monomial (starIdxNat p q.1.2) 1, by
        subst hk
        exact monomial_mem_pyramidPoly
          (inPyramidSet_starIdxNat (Fact.out : p.Prime).one_lt L q.1.1 q.2) 1⟩
    else 0

lemma embedCharPFSpace_basisSeed {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    (L : ShiftZeroDiffOp K) (q : CharPEulerIdx L) :
    embedCharPFSpace p L q.1.1 (charPBasisSeed p L q) = eulerBasisCharP p L q := by
  have hp : p.Prime := Fact.out
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro σ
  ext k
  by_cases hσ : q.1.1 = σ
  · subst hσ
    rw [embedCharPFSpace_coeff_eq]
    unfold eulerBasisCharP
    rw [epcTerm_coeff_eq, HahnSeries.coeff_single]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, charPBasisSeed, ↓reduceDIte]
      rw [← natToIntFinsupp_starIdxNat hp.one_lt, zMonom_natToIntFinsupp]
    · by_cases hnn : 0 ≤ k
      · have hpos : k.toNat ≠ 0 := by omega
        simp [hnn, hk0, charPBasisSeed, hpos]
      · simp [hnn, hk0]
  · rw [embedCharPFSpace_coeff_ne p L hσ, eulerBasisCharP, epcTerm_coeff_ne hσ]

/-- Canonical positive-characteristic Fuchs basis solution `y_{ρ, i} = v_ρ(t^ρ z^{i^*}) ∈ ℛ`
of `arXiv:2307.01712`, Theorem `thm:solp`. -/
def fuchsBasisCharP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (q : CharPEulerIdx L) :
    EulerPrimClosure K :=
  embedCharPFSpace p L q.1.1 (charPNormalFormV (p := p) hχ q.1.1 (charPBasisSeed p L q))

lemma fuchsBasisCharP_coeff_ne {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (q : CharPEulerIdx L) {σ : K}
    (h : q.1.1 ≠ σ) : (fuchsBasisCharP p hχ q).coeff σ = 0 :=
  embedCharPFSpace_coeff_ne p L h _

lemma fuchsBasisCharP_coeff_lt_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (q : CharPEulerIdx L) {k : ℤ}
    (hk : k < 0) : ((fuchsBasisCharP p hχ q).coeff q.1.1).coeff k = 0 := by
  unfold fuchsBasisCharP
  rw [embedCharPFSpace_coeff_eq]
  simp [show ¬(0 ≤ k) by omega]

lemma fuchsBasisCharP_coeff_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (q : CharPEulerIdx L) :
    ((fuchsBasisCharP p hχ q).coeff q.1.1).coeff 0 = zMonom K (starIdx p q.1.2) := by
  have hp : p.Prime := Fact.out
  unfold fuchsBasisCharP
  rw [embedCharPFSpace_coeff_eq]
  simp only [le_refl, ↓reduceIte, Int.toNat_zero]
  have hlead := (normal_form_theorem_charP (p := p) hχ q.1.1).2.2.2.2.1
    (charPBasisSeed p L q) 0 (fun _ hk => absurd hk (Nat.not_lt_zero _))
  rw [hlead]
  simp only [charPBasisSeed, ↓reduceDIte]
  rw [← natToIntFinsupp_starIdxNat hp.one_lt, zMonom_natToIntFinsupp]

lemma fuchsBasisCharP_is_solution {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (q : CharPEulerIdx L) :
    epcApplyOp L (fuchsBasisCharP p hχ q) = 0 := by
  have hp : p.Prime := Fact.out
  unfold fuchsBasisCharP
  rw [(normal_form_theorem_charP (p := p) hχ q.1.1).2.2.2.2.2, embedCharPFSpace_basisSeed]
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext k
  rw [epcApplyOp_initialForm_coeff]
  unfold eulerBasisCharP
  by_cases hσ : q.1.1 = σ
  · subst hσ
    rw [epcTerm_coeff_eq, HahnSeries.coeff_single]
    by_cases hk : 0 = k
    · subst hk
      simp only [↓reduceIte, Int.cast_zero, add_zero]
      simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlt : l < (indicialPoly L).rootMultiplicity q.1.1
      · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ q.1.1 hlt, zero_smul]
      · have hgt : eVal p (starIdx p q.1.2) < l := by
          rw [eVal_starIdx hp]; exact lt_of_lt_of_le q.2 (not_lt.mp hlt)
        rw [(zEulerDeriv_iterate_zMonom_order (K := K) (p := p) (starIdx p q.1.2)).2 l hgt, smul_zero]
    · simp [Ne.symm hk]
  · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero, map_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero]

/-- **`arXiv:2307.01712`, Theorem `thm:solp` (Fuchs' Theorem in Positive Characteristic)**:
let `K` be any field of prime characteristic `p > 0`, and let `L : ShiftZeroDiffOp K` have a
regular singularity at `0` with indicial polynomial `χ_L` splitting into linear factors over `K`.
Then the pulled-back solutions `y_{ρ, i} = v_ρ(t^ρ z^{i^*}) ∈ ℛ` form a `𝒞`-basis of
`ker_ℛ(L)` of cardinality `L.order`! -/
theorem fuchs_theorem_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits) :
    let hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
    (∀ q : CharPEulerIdx L, epcApplyOp L (fuchsBasisCharP p hχ q) = 0) ∧
    LinearIndependent (epcConstants K) (fuchsBasisCharP p hχ) ∧
    (∀ y : EulerPrimClosure K, epcApplyOp L y = 0 →
      y ∈ Submodule.span (epcConstants K) (Set.range (fuchsBasisCharP p hχ))) ∧
    Nat.card (CharPEulerIdx L) = L.order := by
  classical
  have hp : p.Prime := Fact.out
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have : Finite (CharPEulerIdx L) := charPEulerIdx_finite hχ
  let : Fintype (CharPEulerIdx L) := Fintype.ofFinite (CharPEulerIdx L)
  have hcard : Nat.card (CharPEulerIdx L) = L.order := by
    rw [Nat.card_eq_fintype_card]
    convert (euler_solutions_charP p hreg hsplit).2.2.2
  -- Part 2: `𝒞`-linear independence (reduces at minimal `x`-order `k₀` to `zMonom_linearIndependent_mod_p`!)
  have hind : LinearIndependent (epcConstants K) (fuchsBasisCharP p hχ) := by
    intro l₁ l₂ heq
    apply Finsupp.ext
    intro q₀
    by_contra hc_ne_pair
    let s := l₁.support ∪ l₂.support
    let c : CharPEulerIdx L → epcConstants K := fun q => l₁ q - l₂ q
    have hc_ne : c q₀ ≠ 0 := sub_ne_zero.mpr hc_ne_pair
    have hq₀_s : q₀ ∈ s := by
      by_cases h1 : l₁ q₀ = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun h2 => hc_ne_pair (h1.trans h2.symm))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
    have hsum : ∑ q ∈ s, c q • fuchsBasisCharP p hχ q = 0 := by
      have h1 : ∑ q ∈ s, l₁ q • fuchsBasisCharP p hχ q =
          Finsupp.linearCombination (epcConstants K) (fuchsBasisCharP p hχ) l₁ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_left fun q _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]).symm
      have h2 : ∑ q ∈ s, l₂ q • fuchsBasisCharP p hχ q =
          Finsupp.linearCombination (epcConstants K) (fuchsBasisCharP p hχ) l₂ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_right fun q _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]).symm
      have hsub : ∀ q, c q • fuchsBasisCharP p hχ q =
          l₁ q • fuchsBasisCharP p hχ q - l₂ q • fuchsBasisCharP p hχ q :=
        fun q => sub_mul (l₁ q).1 (l₂ q).1 _
      rw [Finset.sum_congr rfl fun q _ => hsub q, Finset.sum_sub_distrib, h1, h2, heq, sub_self]
    let activePairs : Finset (CharPEulerIdx L × K) :=
      s.biUnion fun q => (c q).1.coeff.support.image fun τ => (q, τ)
    have hact_ne : activePairs.Nonempty := by
      have hne1 : (c q₀).1 ≠ 0 := fun h => hc_ne (Subtype.ext h)
      obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr (by
        intro h0; apply hne1; apply AddMonoidAlgebra.ext; exact h0)
      exact ⟨(q₀, τ), Finset.mem_biUnion.mpr ⟨q₀, hq₀_s, Finset.mem_image_of_mem _ hτ⟩⟩
    obtain ⟨⟨q₁, τ₁⟩, hpair_mem, hpair_min⟩ :=
      Finset.exists_min_image activePairs (fun p => ((c p.1).1.coeff p.2).order) hact_ne
    let k₀ : ℤ := ((c q₁).1.coeff τ₁).order
    have hq₁_s : q₁ ∈ s := by
      rcases Finset.mem_biUnion.mp hpair_mem with ⟨q, hqs, himg⟩
      rcases Finset.mem_image.mp himg with ⟨τ, _, heq⟩
      exact (Prod.mk.inj heq).1 ▸ hqs
    have hτ₁_supp : τ₁ ∈ (c q₁).1.coeff.support := by
      rcases Finset.mem_biUnion.mp hpair_mem with ⟨q, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨τ, hτ, heq⟩
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      subst h1; subst h2; exact hτ
    have hlead_ne : ((c q₁).1.coeff τ₁).coeff k₀ ≠ 0 :=
      hahn_coeff_order_ne_zero (Finsupp.mem_support_iff.mp hτ₁_supp)
    have hτ₁_eq : τ₁ = -(k₀ : K) :=
      eq_neg_of_add_eq_zero_left (((mem_epcConstants_iff (p := p) (c q₁).1).mp (c q₁).2 τ₁ k₀ hlead_ne).1)
    let ρ₀ : K := τ₁ + q₁.1.1
    have hcoeff0 := congrArg (fun z : EulerPrimClosure K => (z.coeff ρ₀).coeff k₀) hsum
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum] at hcoeff0
    -- Compute each term `((c q • fuchsBasisCharP p hχ q).coeff ρ₀).coeff k₀`
    have hterm_val : ∀ q ∈ s,
        (((c q • fuchsBasisCharP p hχ q).coeff ρ₀).coeff k₀) =
          if q.1.1 = q₁.1.1 then
            ((c q).1.coeff τ₁).coeff k₀ * zMonom K (starIdx p q.1.2)
          else 0 := by
      intro q hq
      have hcq_decomp : (c q).1 = ∑ τ ∈ (c q).1.coeff.support, epcTerm τ ((c q).1.coeff τ) :=
        (AddMonoidAlgebra.sum_coeff_single (c q).1).symm
      have hfb_decomp : fuchsBasisCharP p hχ q = epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ
        by_cases h : q.1.1 = σ
        · subst h; rw [epcTerm_coeff_eq]
        · rw [epcTerm_coeff_ne h, fuchsBasisCharP_coeff_ne p hχ q h]
      change (((c q).1 * fuchsBasisCharP p hχ q).coeff ρ₀).coeff k₀ = _
      conv_lhs => rw [hcq_decomp, hfb_decomp, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
      -- Each `τ` gives `epcTerm (τ + q.1.1) ((c q).1.coeff τ * (fuchsBasisCharP q).coeff q.1.1)`
      have hmul_k₀ : ∀ τ ∈ (c q).1.coeff.support,
          (((c q).1.coeff τ) * ((fuchsBasisCharP p hχ q).coeff q.1.1)).coeff k₀ =
            ((c q).1.coeff τ).coeff k₀ * zMonom K (starIdx p q.1.2) := by
        intro τ hτ
        rw [HahnSeries.coeff_mul]
        have hk₀_le : k₀ ≤ ((c q).1.coeff τ).order :=
          hpair_min (q, τ) (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image_of_mem _ hτ⟩)
        let f₁ := (c q).1.coeff τ
        let f₂ := (fuchsBasisCharP p hχ q).coeff q.1.1
        by_cases h1 : f₁.coeff k₀ = 0
        · rw [h1, zero_mul]
          refine Finset.sum_eq_zero fun r hr => ?_
          rcases Finset.mem_antidiagonal.mp hr with ⟨hr1, hr2, hr3⟩
          have hr1_ge : k₀ ≤ r.1 := le_trans hk₀_le (HahnSeries.order_le_of_coeff_ne_zero hr1)
          have hr2_ge : 0 ≤ r.2 := by
            by_contra hlt
            exact hr2 (fuchsBasisCharP_coeff_lt_zero p hχ q (not_le.mp hlt))
          have hr1_eq : r.1 = k₀ := by omega
          exact absurd (hr1_eq ▸ h1) hr1
        · have hmem_pair : (k₀, (0 : ℤ)) ∈ Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support k₀ :=
            Finset.mem_antidiagonal.mpr ⟨h1, by
              dsimp only [f₂]
              rw [HahnSeries.mem_support, fuchsBasisCharP_coeff_zero]
              exact zMonom_ne_zero K _, add_zero k₀⟩
          rw [Finset.sum_eq_single (k₀, (0 : ℤ))]
          · rw [fuchsBasisCharP_coeff_zero]
          · intro r hr hne
            rcases Finset.mem_antidiagonal.mp hr with ⟨hr1, hr2, hr3⟩
            have hr1_ge : k₀ ≤ r.1 := le_trans hk₀_le (HahnSeries.order_le_of_coeff_ne_zero hr1)
            have hr2_ge : 0 ≤ r.2 := by
              by_contra hlt
              exact hr2 (fuchsBasisCharP_coeff_lt_zero p hχ q (not_le.mp hlt))
            have h1' : r.1 = k₀ := by omega
            have h2' : r.2 = 0 := by omega
            exact absurd (Prod.ext h1' h2') hne
          · intro hn; exact absurd hmem_pair hn
      have hterm_τ : ∀ τ ∈ (c q).1.coeff.support,
          ((epcTerm τ ((c q).1.coeff τ) * epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1)).coeff ρ₀).coeff k₀ =
          if τ + q.1.1 = ρ₀ then ((c q).1.coeff τ).coeff k₀ * zMonom K (starIdx p q.1.2) else 0 := by
        intro τ hτ
        have hsm : epcTerm τ ((c q).1.coeff τ) * epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) =
            epcTerm (τ + q.1.1) (((c q).1.coeff τ) * ((fuchsBasisCharP p hχ q).coeff q.1.1)) :=
          AddMonoidAlgebra.single_mul_single τ q.1.1 _ _
        rw [hsm]
        by_cases heq : τ + q.1.1 = ρ₀
        · simp only [heq, ↓reduceIte]
          rw [epcTerm_coeff_eq, hmul_k₀ τ hτ]
        · simp only [heq, ↓reduceIte]
          rw [epcTerm_coeff_ne heq, HahnSeries.coeff_zero]
      rw [Finset.sum_congr rfl hterm_τ]
      by_cases hqq : q.1.1 = q₁.1.1
      · simp only [hqq, ↓reduceIte]
        by_cases hτ₁_in : τ₁ ∈ (c q).1.coeff.support
        · rw [Finset.sum_eq_single τ₁]
          · simp [ρ₀]
          · intro τ _ hne
            have hne' : τ + q₁.1.1 ≠ ρ₀ := fun heq => hne (add_right_cancel (by
              dsimp only [ρ₀] at heq; exact heq))
            simp [hne']
          · intro hn; exact absurd hτ₁_in hn
        · have hz : ((c q).1.coeff τ₁).coeff k₀ = 0 := by
            rw [Finsupp.notMem_support_iff.mp hτ₁_in, HahnSeries.coeff_zero]
          rw [hz, zero_mul]
          refine Finset.sum_eq_zero fun τ hτ => ?_
          have hne : τ + q₁.1.1 ≠ ρ₀ := by
            intro heq
            dsimp only [ρ₀] at heq
            have hτeq : τ = τ₁ := add_right_cancel heq
            exact hτ₁_in (hτeq ▸ hτ)
          simp [hne]
      · simp only [hqq, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        split_ifs with heq
        · by_cases hck : ((c q).1.coeff τ).coeff k₀ = 0
          · rw [hck, zero_mul]
          · have hτ_eq : τ = -(k₀ : K) :=
              eq_neg_of_add_eq_zero_left (((mem_epcConstants_iff (p := p) (c q).1).mp (c q).2 τ k₀ hck).1)
            dsimp only [ρ₀] at heq
            have hqq' : q.1.1 = q₁.1.1 := add_left_cancel (a := -(k₀ : K)) (by
              calc -(k₀ : K) + q.1.1 = τ + q.1.1 := by rw [hτ_eq]
                _ = τ₁ + q₁.1.1 := heq
                _ = -(k₀ : K) + q₁.1.1 := by rw [hτ₁_eq])
            exact absurd hqq' hqq
        · rfl
    rw [Finset.sum_congr rfl hterm_val] at hcoeff0
    -- Apply `zMonom_linearIndependent_mod_p` on `s₀ = s.filter (·.1.1 = q₁.1.1)`!
    let s₀ := s.filter (fun q => q.1.1 = q₁.1.1)
    have hcoeff_s₀ : ∑ q ∈ s₀, ((c q).1.coeff τ₁).coeff k₀ * zMonom K (starIdx p q.1.2) = 0 := by
      rw [← hcoeff0]; simp only [s₀, Finset.sum_filter]
    have hstar_inj : Set.InjOn (fun q : CharPEulerIdx L => starIdx p q.1.2) s₀ := by
      intro a ha b hb heq
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      have hi : a.1.2 = b.1.2 := by
        have := congrArg (eVal p) heq
        rwa [eVal_starIdx hp, eVal_starIdx hp] at this
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) hi)
    let Sidx := s₀.image (fun q => starIdx p q.1.2)
    have heVal_inj : Set.InjOn (eVal p) Sidx := by
      intro β₁ hβ₁ β₂ hβ₂ heq
      rcases Finset.mem_image.mp hβ₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hβ₂ with ⟨b, _, rfl⟩
      rw [eVal_starIdx hp, eVal_starIdx hp] at heq; rw [heq]
    let dCoeff : (ℕ →₀ ℤ) → ZField K := fun β =>
      if h : ∃ q ∈ s₀, starIdx p q.1.2 = β then ((c (Classical.choose h)).1.coeff τ₁).coeff k₀ else 0
    have hdCoeff_eq : ∀ q ∈ s₀, dCoeff (starIdx p q.1.2) = ((c q).1.coeff τ₁).coeff k₀ := by
      intro q hq
      have hex : ∃ q' ∈ s₀, starIdx p q'.1.2 = starIdx p q.1.2 := ⟨q, hq, rfl⟩
      simp only [dCoeff, hex, ↓reduceDIte]
      rw [hstar_inj (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2]
    have hdCoeff_p : ∀ β ∈ Sidx, IsZFieldPthPower p (dCoeff β) := by
      intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨q, hq, rfl⟩
      rw [hdCoeff_eq q hq]
      by_cases hz : ((c q).1.coeff τ₁).coeff k₀ = 0
      · rw [hz]; exact ⟨0, 1, one_ne_zero, fun _ hd => absurd hd (by simp), isZPolyPthPower_one p, by simp⟩
      · exact ((mem_epcConstants_iff (p := p) (c q).1).mp (c q).2 τ₁ k₀ hz).2
    have hsum_S : ∑ β ∈ Sidx, dCoeff β * zMonom K β = 0 := by
      rw [Finset.sum_image hstar_inj, Finset.sum_congr rfl fun q hq => by rw [hdCoeff_eq q hq]]
      exact hcoeff_s₀
    have hzero := zMonom_linearIndependent_mod_p (p := p) Sidx dCoeff hdCoeff_p heVal_inj hsum_S
      (starIdx p q₁.1.2) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq₁_s, rfl⟩))
    rw [hdCoeff_eq q₁ (Finset.mem_filter.mpr ⟨hq₁_s, rfl⟩)] at hzero
    exact hlead_ne hzero
  -- Part 3: every solution `y ∈ ℛ` of `L y = 0` lies in the `𝒞`-span of `{fuchsBasisCharP p hχ q}`!
  have hspan : ∀ y : EulerPrimClosure K, epcApplyOp L y = 0 →
      y ∈ Submodule.span (epcConstants K) (Set.range (fuchsBasisCharP p hχ)) := by
    intro y hy
    have hy_decomp : y = ∑ ρ ∈ y.coeff.support, epcTerm ρ (y.coeff ρ) :=
      (AddMonoidAlgebra.sum_coeff_single y).symm
    -- Each `t^ρ`-summand independently satisfies `epcApplyOp L (epcTerm ρ (y.coeff ρ)) = 0`!
    have hsummand_sol : ∀ ρ ∈ y.coeff.support, epcApplyOp L (epcTerm ρ (y.coeff ρ)) = 0 := by
      intro ρ hρ
      have hne_g : y.coeff ρ ≠ 0 := Finsupp.mem_support_iff.mp hρ
      have hm₀_g : ∀ k < (y.coeff ρ).order, (y.coeff ρ).coeff k = 0 :=
        fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order hk
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext k
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero]
      by_cases hρσ : ρ = σ
      · subst hρσ
        have hy_coeff := congrArg (fun z : EulerPrimClosure K => (z.coeff ρ).coeff k) hy
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero] at hy_coeff
        conv_lhs at hy_coeff => rw [hy_decomp, map_sum, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
        rw [Finset.sum_eq_single ρ] at hy_coeff
        · exact hy_coeff
        · intro τ hτ hne
          have hτ_ne : y.coeff τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
          rw [epcApplyOp_epcTerm_coeff L τ ρ (y.coeff τ)
            (fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order hk) k]
          simp [hne]
        · intro hn; exact absurd hρ hn
      · rw [epcApplyOp_epcTerm_coeff L ρ σ (y.coeff ρ) hm₀_g k]
        simp [hρσ]
    rw [hy_decomp]
    refine Submodule.sum_mem _ fun ρ hρ => ?_
    have hsol := hsummand_sol ρ hρ
    let g : ZLaurent K := y.coeff ρ
    let m₀ : ℤ := g.order
    -- Construct iteratively the remainder `r n : ZLaurent K` (supported on `≥ m₀ + n`, solving `L`)
    -- and step coefficients `stepC n q ∈ K(z^p)` cancelling the leading `x^{m₀ + n}` coefficient!
    have hstep_exists : ∀ (n : ℕ) (r : ZLaurent K),
        (∀ k < m₀ + (n : ℤ), r.coeff k = 0) →
        epcApplyOp L (epcTerm ρ r) = 0 →
        ∃ (c : CharPEulerIdx L → ZField K) (r' : ZLaurent K),
          (∀ q, IsZFieldPthPower p (c q)) ∧
          (∀ q, c q ≠ 0 → q.1.1 = ρ + ((m₀ + (n : ℤ)) : K)) ∧
          (∀ k < m₀ + ((n + 1 : ℕ) : ℤ), r'.coeff k = 0) ∧
          epcApplyOp L (epcTerm ρ r') = 0 ∧
          epcTerm ρ r' = epcTerm ρ r -
            ∑ q : CharPEulerIdx L,
              epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (c q)) *
                fuchsBasisCharP p hχ q := by
      intro n r hr_ord hr_sol
      -- Reading `epcApplyOp L (epcTerm ρ r) = 0` at `(ρ, m₀ + n)` gives `eulerZFieldOp L (ρ + m₀ + n) (r.coeff (m₀ + n)) = 0`!
      have heul0 : eulerZFieldOp L (ρ + ((m₀ + (n : ℤ)) : K)) (r.coeff (m₀ + (n : ℤ))) = 0 := by
        have h0 := congrArg (fun z : EulerPrimClosure K => (z.coeff ρ).coeff (m₀ + (n : ℤ))) hr_sol
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero,
          epcApplyOp_epcTerm_coeff L ρ ρ r hr_ord (m₀ + (n : ℤ))] at h0
        simp only [sub_self, Int.toNat_zero, zero_add, le_refl, and_self, ↓reduceIte,
          Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, Int.cast_add, sub_zero] at h0
        rw [← h0]
        simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
        have hswap : ∀ j ∈ range (L.order + 1),
            (L.coeff 0 j) • ∑ l ∈ range (j + 1),
              ((hasseDeriv l (fallingPoly K j)).eval (ρ + ((m₀ + (n : ℤ)) : K))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (r.coeff (m₀ + (n : ℤ))) =
            ∑ l ∈ range (L.order + 1),
              (L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (ρ + ((m₀ + (n : ℤ)) : K))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (r.coeff (m₀ + (n : ℤ))) := by
          intro j hj
          have hjle : j ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Finset.smul_sum]
          simp_rw [smul_smul]
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjle)) ?_
          intro l _ hnot
          have hgt : j < l := by have := Finset.mem_range.not.mp hnot; omega
          have hdeg : (fallingPoly K j).natDegree < l := lt_of_le_of_lt (fallingPoly_natDegree K j).le hgt
          rw [hasseDeriv_eq_zero_of_natDegree_lt hdeg, Polynomial.eval_zero, mul_zero, zero_smul]
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; congr 1
        unfold indicialPoly
        have hhd_sum : hasseDeriv l (∑ j ∈ range (L.order + 1), Polynomial.C (L.coeff 0 j) * fallingPoly K j) =
            ∑ j ∈ range (L.order + 1), hasseDeriv l (Polynomial.C (L.coeff 0 j) * fallingPoly K j) := by
          ext d; simp [coeff_hasseDeriv, Polynomial.finsetSum_coeff, Finset.mul_sum]
        rw [hhd_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hasseDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      obtain ⟨cRaw, hcRaw_p, hcRaw_eq⟩ :=
        (eulerZFieldOp_eq_zero_iff (p := p) hχ (ρ + ((m₀ + (n : ℤ)) : K)) (r.coeff (m₀ + (n : ℤ)))).mp heul0
      let c : CharPEulerIdx L → ZField K := fun q =>
        if q.1.1 = ρ + ((m₀ + (n : ℤ)) : K) then cRaw q.1.2 else 0
      have hc_p : ∀ q, IsZFieldPthPower p (c q) := fun q => by
        dsimp only [c]
        split_ifs with hq
        · exact hcRaw_p q.1.2 (hq ▸ q.2)
        · exact ⟨0, 1, one_ne_zero, fun _ hd => absurd hd (by simp), isZPolyPthPower_one p, by simp⟩
      have hc_supp : ∀ q, c q ≠ 0 → q.1.1 = ρ + ((m₀ + (n : ℤ)) : K) := fun q hne => by
        dsimp only [c] at hne
        split_ifs at hne with hq
        · exact hq
        · exact absurd rfl hne
      let subTerm : EulerPrimClosure K :=
        ∑ q : CharPEulerIdx L,
          epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (c q)) * fuchsBasisCharP p hχ q
      have hconst_q : ∀ q : CharPEulerIdx L,
          epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (c q)) ∈ epcConstants K := by
        intro q
        rw [mem_epcConstants_iff (p := p)]
        intro σ k hne
        by_cases hσ : ρ - q.1.1 = σ
        · subst hσ
          rw [epcTerm_coeff_eq, HahnSeries.coeff_single] at hne
          by_cases hk : m₀ + (n : ℤ) = k
          · subst hk
            simp only [↓reduceIte] at hne
            have hqeq := hc_supp q hne
            exact ⟨by rw [hqeq]; push_cast; ring, by
              rw [epcTerm_coeff_eq, HahnSeries.coeff_single_same]; exact hc_p q⟩
          · simp [Ne.symm hk] at hne
        · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero] at hne
          exact absurd rfl hne
      have hsub_at_ρ : subTerm = epcTerm ρ (subTerm.coeff ρ) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ
        by_cases hρσ : ρ = σ
        · subst hρσ; rw [epcTerm_coeff_eq]
        · rw [epcTerm_coeff_ne hρσ]
          simp only [subTerm, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun q _ => ?_
          have hfb : fuchsBasisCharP p hχ q = epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) := by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro τ
            by_cases h : q.1.1 = τ
            · subst h; rw [epcTerm_coeff_eq]
            · rw [epcTerm_coeff_ne h, fuchsBasisCharP_coeff_ne p hχ q h]
          rw [hfb]
          have hsm : epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (c q)) *
              epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) =
              epcTerm ρ (HahnSeries.single (m₀ + (n : ℤ)) (c q) * (fuchsBasisCharP p hχ q).coeff q.1.1) := by
            simp [epcTerm, sub_add_cancel]
          rw [hsm, epcTerm_coeff_ne hρσ]
      let r' : ZLaurent K := r - subTerm.coeff ρ
      have hr'_eq : epcTerm ρ r' = epcTerm ρ r - subTerm := by
        rw [hsub_at_ρ]
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        by_cases hρσ : ρ = σ
        · subst hρσ; rw [epcTerm_coeff_eq, epcTerm_coeff_eq, epcTerm_coeff_eq]
        · rw [epcTerm_coeff_ne hρσ, epcTerm_coeff_ne hρσ, epcTerm_coeff_ne hρσ, sub_zero]
      have hr'_sol : epcApplyOp L (epcTerm ρ r') = 0 := by
        rw [hr'_eq, map_sub, hr_sol, zero_sub, neg_eq_zero]
        simp only [subTerm, map_sum]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [epcApplyOp_mul_const L (hconst_q q), fuchsBasisCharP_is_solution p hχ q, mul_zero]
      have hsub_coeff : ∀ k : ℤ, (subTerm.coeff ρ).coeff k =
          ∑ q : CharPEulerIdx L, c q * ((fuchsBasisCharP p hχ q).coeff q.1.1).coeff (k - (m₀ + (n : ℤ))) := by
        intro k
        simp only [subTerm, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hfb : fuchsBasisCharP p hχ q = epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro τ
          by_cases h : q.1.1 = τ
          · subst h; rw [epcTerm_coeff_eq]
          · rw [epcTerm_coeff_ne h, fuchsBasisCharP_coeff_ne p hχ q h]
        conv_lhs => rw [hfb]
        have hsm : epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (c q)) *
            epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) =
            epcTerm ρ (HahnSeries.single (m₀ + (n : ℤ)) (c q) * (fuchsBasisCharP p hχ q).coeff q.1.1) := by
          simp [epcTerm, sub_add_cancel]
        rw [hsm, epcTerm_coeff_eq, hahn_coeff_single_mul]
      have hr'_ord : ∀ k < m₀ + ((n + 1 : ℕ) : ℤ), r'.coeff k = 0 := by
        intro k hk
        change r.coeff k - (subTerm.coeff ρ).coeff k = 0
        rw [hsub_coeff k]
        by_cases hlt : k < m₀ + (n : ℤ)
        · rw [hr_ord k hlt]
          have h0 : ∑ q : CharPEulerIdx L,
              c q * ((fuchsBasisCharP p hχ q).coeff q.1.1).coeff (k - (m₀ + (n : ℤ))) = 0 :=
            Finset.sum_eq_zero fun q _ => by
              rw [fuchsBasisCharP_coeff_lt_zero p hχ q (by omega), mul_zero]
          rw [h0, sub_zero]
        · have hkeq : k = m₀ + (n : ℤ) := by omega
          subst hkeq
          rw [sub_self, sub_eq_zero, hcRaw_eq]
          symm
          calc ∑ q : CharPEulerIdx L, c q * ((fuchsBasisCharP p hχ q).coeff q.1.1).coeff 0
              = ∑ q : CharPEulerIdx L,
                  if q.1.1 = ρ + ((m₀ + (n : ℤ)) : K) then cRaw q.1.2 * zMonom K (starIdx p q.1.2) else 0 := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [fuchsBasisCharP_coeff_zero]; dsimp only [c]; split_ifs <;> simp
            _ = ∑ q ∈ Finset.univ.filter (fun q : CharPEulerIdx L => q.1.1 = ρ + ((m₀ + (n : ℤ)) : K)),
                  cRaw q.1.2 * zMonom K (starIdx p q.1.2) := by rw [Finset.sum_filter]
            _ = ∑ i ∈ range ((indicialPoly L).rootMultiplicity (ρ + ((m₀ + (n : ℤ)) : K))),
                  cRaw i * zMonom K (starIdx p i) := by
                refine Finset.sum_bij (fun q _ => q.1.2) ?_ ?_ ?_ ?_
                · intro q hq
                  have heq := (Finset.mem_filter.mp hq).2
                  exact Finset.mem_range.mpr (by rw [← heq]; exact q.2)
                · intro a ha b hb heq
                  have h1 := (Finset.mem_filter.mp ha).2
                  have h2 := (Finset.mem_filter.mp hb).2
                  exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
                · intro i hi
                  exact ⟨⟨(ρ + ((m₀ + (n : ℤ)) : K), i), Finset.mem_range.mp hi⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
                · intro _ _; rfl
      exact ⟨c, r', hc_p, hc_supp, hr'_ord, hr'_sol, hr'_eq⟩
    -- Iterate `hstep_exists` via `Nat.rec` on the subtype of valid remainders!
    let RemState (n : ℕ) :=
      { r : ZLaurent K // (∀ k < m₀ + (n : ℤ), r.coeff k = 0) ∧ epcApplyOp L (epcTerm ρ r) = 0 }
    let initState : RemState 0 :=
      ⟨g, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hk), hsol⟩
    let nextData : ∀ n, RemState n → (CharPEulerIdx L → ZField K) × RemState (n + 1) :=
      fun n st =>
        let h := hstep_exists n st.1 st.2.1 st.2.2
        let c := Classical.choose h
        let h2 := Classical.choose_spec h
        let r' := Classical.choose h2
        let h3 := Classical.choose_spec h2
        (c, ⟨r', h3.2.2.1, h3.2.2.2.1⟩)
    let stateSeq : ∀ n : ℕ, RemState n :=
      Nat.rec initState fun n st => (nextData n st).2
    let stepC : ℕ → CharPEulerIdx L → ZField K := fun n => (nextData n (stateSeq n)).1
    have hstepC_spec : ∀ n : ℕ,
        (∀ q, IsZFieldPthPower p (stepC n q)) ∧
        (∀ q, stepC n q ≠ 0 → q.1.1 = ρ + ((m₀ + (n : ℤ)) : K)) ∧
        epcTerm ρ (stateSeq (n + 1)).1 = epcTerm ρ (stateSeq n).1 -
          ∑ q : CharPEulerIdx L,
            epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (stepC n q)) *
              fuchsBasisCharP p hχ q := by
      intro n
      let h := hstep_exists n (stateSeq n).1 (stateSeq n).2.1 (stateSeq n).2.2
      have h3 := Classical.choose_spec (Classical.choose_spec h)
      exact ⟨h3.1, h3.2.1, h3.2.2.2.2⟩
    -- Telescoping partial sum identity: `epcTerm ρ g - ∑_{n < N} sub_n = epcTerm ρ (stateSeq N).1`
    have htelescope : ∀ N : ℕ,
        epcTerm ρ (stateSeq N).1 = epcTerm ρ g -
          ∑ n ∈ range N, ∑ q : CharPEulerIdx L,
            epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (stepC n q)) *
              fuchsBasisCharP p hχ q := by
      intro N
      induction N with
      | zero => simp [stateSeq, initState]
      | succ N ih =>
        rw [Finset.sum_range_succ, (hstepC_spec N).2.2, ih, sub_sub]
    -- Assemble the constant coefficients `d q ∈ epcConstants K` directly as Hahn series!
    let dSeries : CharPEulerIdx L → ZLaurent K := fun q =>
      { coeff := fun k => if m₀ ≤ k then stepC (k - m₀).toNat q else 0
        isPWO_support' := (int_isPWO_Ici m₀).mono fun k hk => by
          by_contra hlt; exact hk (by simp [show ¬(m₀ ≤ k) from hlt]) }
    let dEpc : CharPEulerIdx L → EulerPrimClosure K := fun q => epcTerm (ρ - q.1.1) (dSeries q)
    have hdEpc_mem : ∀ q : CharPEulerIdx L, dEpc q ∈ epcConstants K := by
      intro q
      rw [mem_epcConstants_iff (p := p)]
      intro σ k hne
      by_cases hσ : ρ - q.1.1 = σ
      · subst hσ
        rw [epcTerm_coeff_eq] at hne
        change (if m₀ ≤ k then stepC (k - m₀).toNat q else 0) ≠ 0 at hne
        by_cases hk : m₀ ≤ k
        · simp only [hk, ↓reduceIte] at hne
          have hqeq := (hstepC_spec (k - m₀).toNat).2.1 q hne
          have hkeq : m₀ + ((k - m₀).toNat : ℤ) = k := by omega
          have hkeqK : (m₀ : K) + ((((k - m₀).toNat : ℕ) : ℤ) : K) = (k : K) := by
            rw [← Int.cast_add, hkeq]
          rw [hkeqK] at hqeq
          exact ⟨by rw [hqeq]; ring, by
            rw [epcTerm_coeff_eq]
            change IsZFieldPthPower p (if m₀ ≤ k then stepC (k - m₀).toNat q else 0)
            simp only [hk, ↓reduceIte]
            exact (hstepC_spec (k - m₀).toNat).1 q⟩
        · simp [hk] at hne
      · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero] at hne
        exact absurd rfl hne
    have hy_eq : epcTerm ρ g = ∑ q : CharPEulerIdx L, (⟨dEpc q, hdEpc_mem q⟩ : epcConstants K) •
        fuchsBasisCharP p hχ q := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext k
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
      have hterm_q : ∀ q : CharPEulerIdx L,
          (((⟨dEpc q, hdEpc_mem q⟩ : epcConstants K) • fuchsBasisCharP p hχ q).coeff σ).coeff k =
            if ρ = σ then (dSeries q * (fuchsBasisCharP p hχ q).coeff q.1.1).coeff k else 0 := by
        intro q
        have hfb : fuchsBasisCharP p hχ q = epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro τ
          by_cases h : q.1.1 = τ
          · subst h; rw [epcTerm_coeff_eq]
          · rw [epcTerm_coeff_ne h, fuchsBasisCharP_coeff_ne p hχ q h]
        change ((dEpc q * fuchsBasisCharP p hχ q).coeff σ).coeff k = _
        conv_lhs => rw [hfb]
        have hsm : dEpc q * epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) =
            epcTerm ρ (dSeries q * (fuchsBasisCharP p hχ q).coeff q.1.1) := by
          simp [dEpc, epcTerm, sub_add_cancel]
        rw [hsm]
        by_cases hρσ : ρ = σ
        · subst hρσ; rw [epcTerm_coeff_eq]; simp only [↓reduceIte]
        · simp only [hρσ, ↓reduceIte]; rw [epcTerm_coeff_ne hρσ, HahnSeries.coeff_zero]
      rw [Finset.sum_congr rfl fun q _ => hterm_q q]
      by_cases hρσ : ρ = σ
      · subst hρσ
        rw [epcTerm_coeff_eq]
        simp only [↓reduceIte]
        by_cases hk : m₀ ≤ k
        · let N : ℕ := (k - m₀).toNat + 1
          have htele_k := congrArg (fun z : EulerPrimClosure K => (z.coeff ρ).coeff k) (htelescope N)
          have hzero_N : ((epcTerm ρ (stateSeq N).1).coeff ρ).coeff k = 0 := by
            rw [epcTerm_coeff_eq]
            exact (stateSeq N).2.1 k (by omega)
          rw [hzero_N, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, HahnSeries.coeff_sub,
            epcTerm_coeff_eq] at htele_k
          have hg_eq_part : g.coeff k =
              ∑ q : CharPEulerIdx L, ∑ n ∈ range N,
                stepC n q * ((fuchsBasisCharP p hχ q).coeff q.1.1).coeff (k - (m₀ + (n : ℤ))) := by
            have h1 := eq_of_sub_eq_zero htele_k.symm
            rw [h1]
            simp_rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            refine Finset.sum_congr rfl fun n _ => ?_
            have hfb : fuchsBasisCharP p hχ q = epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) := by
              apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro τ
              by_cases h : q.1.1 = τ
              · subst h; rw [epcTerm_coeff_eq]
              · rw [epcTerm_coeff_ne h, fuchsBasisCharP_coeff_ne p hχ q h]
            conv_lhs => rw [hfb]
            have hsm : epcTerm (ρ - q.1.1) (HahnSeries.single (m₀ + (n : ℤ)) (stepC n q)) *
                epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) =
                epcTerm ρ (HahnSeries.single (m₀ + (n : ℤ)) (stepC n q) *
                  (fuchsBasisCharP p hχ q).coeff q.1.1) := by
              simp [epcTerm, sub_add_cancel]
            rw [hsm, epcTerm_coeff_eq, hahn_coeff_single_mul]
          rw [hg_eq_part]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [HahnSeries.coeff_mul]
          let f₁ := dSeries q
          let f₂ := (fuchsBasisCharP p hχ q).coeff q.1.1
          have hsub : Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support k ⊆
              (range N).image (fun n : ℕ => (m₀ + (n : ℤ), k - (m₀ + (n : ℤ)))) := by
            intro r hr
            rcases Finset.mem_antidiagonal.mp hr with ⟨hr1, hr2, hr3⟩
            have hr1_ge : m₀ ≤ r.1 := by
              by_contra hlt; apply hr1; simp [f₁, dSeries, show ¬(m₀ ≤ r.1) by omega]
            have hr2_ge : 0 ≤ r.2 := by
              by_contra hlt; exact hr2 (fuchsBasisCharP_coeff_lt_zero p hχ q (not_le.mp hlt))
            refine Finset.mem_image.mpr ⟨(r.1 - m₀).toNat, Finset.mem_range.mpr (by omega), ?_⟩
            exact Prod.ext (by omega) (by omega)
          rw [Finset.sum_subset hsub]
          · rw [Finset.sum_image (by
              intro a _ b _ heq
              exact Int.ofNat.inj (add_left_cancel (Prod.mk.inj heq).1))]
            refine Finset.sum_congr rfl fun n _ => ?_
            have h1 : f₁.coeff (m₀ + (n : ℤ)) = stepC n q := by
              simp only [f₁, dSeries, show m₀ ≤ m₀ + (n : ℤ) by omega, ↓reduceIte,
                add_sub_cancel_left, Int.toNat_natCast]
            rw [h1]
          · intro r hr hnot
            by_cases h1 : f₁.coeff r.1 = 0
            · rw [h1, zero_mul]
            · by_cases h2 : f₂.coeff r.2 = 0
              · rw [h2, mul_zero]
              · exfalso
                rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
                exact hnot (Finset.mem_antidiagonal.mpr ⟨h1, h2, by ring⟩)
        · rw [HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hk)]
          symm
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [HahnSeries.coeff_mul]
          refine Finset.sum_eq_zero fun r hr => ?_
          rcases Finset.mem_antidiagonal.mp hr with ⟨hr1, hr2, hr3⟩
          have hr1_ge : m₀ ≤ r.1 := by
            by_contra hlt; apply hr1; simp [dSeries, show ¬(m₀ ≤ r.1) by omega]
          have hr2_ge : 0 ≤ r.2 := by
            by_contra hlt; exact hr2 (fuchsBasisCharP_coeff_lt_zero p hχ q (not_le.mp hlt))
          omega
      · rw [epcTerm_coeff_ne hρσ, HahnSeries.coeff_zero]
        simp [hρσ]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q))
  exact ⟨fuchsBasisCharP_is_solution p hχ, hind, hspan, hcard⟩

end FuchsArbitraryChar
end

