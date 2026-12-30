module

public import FuchsArbitraryChar.CharPNormalForm
public import FuchsArbitraryChar.CharZeroNormalForm
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples and Applications in Positive Characteristic
(`arXiv:2307.01712`, Section 4)

Formalizes the Section 4 examples and arithmetic applications of Fürnsinn–Hauser:
1. **Operator reduction `ShiftZeroDiffOp.map`** and `indicialPoly_map`.
2. **Section 4.1 (`ex:ex`) — Characteristic-`p` exponential function `expCharP p`**:
   for the operator `L = x ∂ - x` over `𝔽_p`, constructs the explicit solution
   `expCharP p ∈ ℛ(𝔽_p)` solving `(x ∂ - x) y = 0` with no `t`-variable and constant term `1`.
3. **Section 4.2 — Prime-field local exponents (avoiding `t`)**:
   when every local exponent of a regular singular operator `L` lies in the prime field `𝔽_p ⊆ K`,
   the solutions `y_{ρ, i}` can be rescaled by constants `t^{-r} x^r ∈ 𝒞` to obtain an
   `L.order`-element `𝒞`-basis of `ker_ℛ(L)` inside `t^0 · K(z)((x))` (free of `t`).
4. **Section 4.3 (`lem:BG`) — Grothendieck `p`-curvature conjecture implies Bézivin conjecture**:
   any `n` `ℚ`-linearly independent integral power-series solutions `y₁, …, yₙ ∈ ℤ⟦x⟧` of
   `L y = 0` reduce modulo every sufficiently large prime `p` to `𝒞`-linearly independent
   (in particular `𝔽_p((x^p))`-linearly independent) solutions of `L_p y = 0` in `𝔽_p⟦x⟧`.
5. **Section 4.3 (`prop:nolog`(c)) — Honda's no-logarithms theorem via char-`0` / char-`p`
   normal-form comparison**:
   if `L ∈ ℤ[x][∂]` is regular singular with `χ_L` splitting over `ℚ`, and for all sufficiently
   large primes `p` the reduced equation `L_p y = 0` has `L.order` `𝒞`-linearly independent
   solutions in `𝔽_p((x))`, then for every local exponent `ρ ∈ ℚ`, the lifted characteristic-`0`
   normal-form solution `v₀(x^ρ)` has NO logarithms (`(v₀(x^ρ) k).1 ∈ PolyDegLT ℚ 1` for all `k`).
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

private lemma mvPoly_C_eq_monomial {K : Type*} [CommRing K] (c : K) :
    (MvPolynomial.C c : ZPoly K) = MvPolynomial.monomial 0 c := by
  ext d; simp [MvPolynomial.coeff_C, eq_comm]

/-! ### Part 1: Coefficient Base Change for `ShiftZeroDiffOp` -/

lemma fallingPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (j : ℕ) :
    (fallingPoly R j).map φ = fallingPoly S j := by
  induction j with
  | zero => simp [fallingPoly_zero]
  | succ j ih =>
    rw [fallingPoly_succ, fallingPoly_succ, Polynomial.map_mul, ih,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_natCast]

lemma indicialPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : ShiftZeroDiffOp R) :
    indicialPoly (L.map φ) = (indicialPoly L).map φ := by
  unfold indicialPoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, fallingPoly_map]
  rfl

/-! ### Part 2: Section 4.1 (`ex:ex`) — Exponential Function in Characteristic `p` -/

lemma indicialPoly_expDiffOp (K : Type*) [CommRing K] :
    indicialPoly (expDiffOp K) = Polynomial.X := by
  unfold indicialPoly
  change ∑ j ∈ range 2, Polynomial.C ((expDiffOp K).coeff 0 j) * fallingPoly K j = Polynomial.X
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [expDiffOp, fallingPoly_zero, fallingPoly_succ]

lemma isRegularSingular_expDiffOp (K : Type*) [Field K] :
    (expDiffOp K).IsRegularSingular := by
  change (expDiffOp K).coeff 0 (expDiffOp K).order ≠ 0
  simp [expDiffOp]

/-- The characteristic-`p` exponential series `exp_p = v_0(1) ∈ ℛ(ZMod p)` solving `(x ∂ - x) y = 0`
(`arXiv:2307.01712`, Example `ex:ex`). -/
def expCharP (p : ℕ) [Fact p.Prime] : EulerPrimClosure (ZMod p) :=
  let hχ : indicialPoly (expDiffOp (ZMod p)) ≠ 0 :=
    indicialPoly_ne_zero_of_isRegularSingular (isRegularSingular_expDiffOp (ZMod p))
  have hmult : (indicialPoly (expDiffOp (ZMod p))).rootMultiplicity (0 : ZMod p) = 1 := by
    have hX : (Polynomial.X : (ZMod p)[X]) = Polynomial.X - Polynomial.C 0 := by simp
    rw [indicialPoly_expDiffOp, hX, Polynomial.rootMultiplicity_X_sub_C_self]
  fuchsBasisCharP p hχ ⟨((0 : ZMod p), 0), by rw [hmult]; exact Nat.zero_lt_one⟩

/-- **`arXiv:2307.01712`, Example `ex:ex`**:
for EVERY prime `p`, `expCharP p ∈ ℛ(ZMod p)` solves `(x ∂ - x) y = 0`, has no `t`-variable,
has support in `x^k` (`k ≥ 0`), and has constant term `1`! -/
theorem expCharP_spec (p : ℕ) [Fact p.Prime] :
    epcApplyOp (expDiffOp (ZMod p)) (expCharP p) = 0 ∧
    (∀ σ : ZMod p, σ ≠ 0 → (expCharP p).coeff σ = 0) ∧
    (∀ k : ℤ, k < 0 → ((expCharP p).coeff 0).coeff k = 0) ∧
    ((expCharP p).coeff 0).coeff 0 = 1 := by
  have hp : p.Prime := Fact.out
  let hχ : indicialPoly (expDiffOp (ZMod p)) ≠ 0 :=
    indicialPoly_ne_zero_of_isRegularSingular (isRegularSingular_expDiffOp (ZMod p))
  have hmult : (indicialPoly (expDiffOp (ZMod p))).rootMultiplicity (0 : ZMod p) = 1 := by
    have hX : (Polynomial.X : (ZMod p)[X]) = Polynomial.X - Polynomial.C 0 := by simp
    rw [indicialPoly_expDiffOp, hX, Polynomial.rootMultiplicity_X_sub_C_self]
  let q₀ : CharPEulerIdx (expDiffOp (ZMod p)) := ⟨((0 : ZMod p), 0), by rw [hmult]; exact Nat.zero_lt_one⟩
  refine ⟨fuchsBasisCharP_is_solution p hχ q₀,
    fun σ hσ => fuchsBasisCharP_coeff_ne p hχ q₀ hσ.symm,
    fun k hk => fuchsBasisCharP_coeff_lt_zero p hχ q₀ hk, ?_⟩
  change ((fuchsBasisCharP p hχ q₀).coeff q₀.1.1).coeff 0 = 1
  rw [fuchsBasisCharP_coeff_zero]
  have h0 : starIdx p 0 = 0 := by
    ext k; rw [starIdx_apply hp.one_lt]; simp
  rw [h0, zMonom_zero]

/-! ### Part 3: Section 4.2 — Prime-Field Local Exponents (Avoiding the Variable `t`) -/

/-- **`arXiv:2307.01712`, Section 4.2 (Prime-field specialization — eliminating `t`)**:
if every local exponent `ρ` of a regular singular operator `L` lies in the prime field `𝔽_p ⊆ K`,
then there exists an `L.order`-element `𝒞`-basis of `ker_ℛ(L)` lying ENTIRELY in the `t^0`-summand
`K(z)((x))` (i.e. with zero `t`-exponent)! -/
theorem fuchs_theorem_charP_prime_field {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (hprime : ∀ ρ : K, (indicialPoly L).IsRoot ρ → ∃ r : ℕ, r < p ∧ (r : K) = ρ) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, ∀ σ ≠ (0 : K), (y q).coeff σ = 0) ∧
      (∀ q, epcApplyOp L (y q) = 0) ∧
      LinearIndependent (epcConstants K) y ∧
      (∀ w : EulerPrimClosure K, epcApplyOp L w = 0 →
        w ∈ Submodule.span (epcConstants K) (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  classical
  have hp : p.Prime := Fact.out
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have hft := fuchs_theorem_charP p hreg hsplit
  -- For each `q : CharPEulerIdx L`, `q.1.1` is a root of `χ_L`, hence `q.1.1 = (r q : K)`!
  have hroot : ∀ q : CharPEulerIdx L, ∃ r : ℕ, r < p ∧ (r : K) = q.1.1 := fun q =>
    hprime q.1.1 ((Polynomial.rootMultiplicity_pos hχ).mp (lt_of_le_of_lt (Nat.zero_le _) q.2))
  choose rOf hrOf_lt hrOf_eq using hroot
  -- Multiply each `fuchsBasisCharP p hχ q` by the invertible constant `u q = t^{-q.1.1} x^{r q} ∈ 𝒞`!
  let uVal : CharPEulerIdx L → EulerPrimClosure K := fun q =>
    epcTerm (-q.1.1) (HahnSeries.single (rOf q : ℤ) 1)
  let uInvVal : CharPEulerIdx L → EulerPrimClosure K := fun q =>
    epcTerm q.1.1 (HahnSeries.single (-(rOf q : ℤ)) 1)
  have hu_mem : ∀ q, uVal q ∈ epcConstants K := by
    intro q
    rw [mem_epcConstants_iff (p := p)]
    intro σ k hne
    by_cases hσ : -q.1.1 = σ
    · subst hσ
      rw [epcTerm_coeff_eq, HahnSeries.coeff_single] at hne
      by_cases hk : (rOf q : ℤ) = k
      · subst hk
        refine ⟨by rw [Int.cast_natCast, hrOf_eq q]; ring,
          ⟨1, 1, one_ne_zero, isZPolyPthPower_one p, isZPolyPthPower_one p, by
            simp [uVal, epcTerm_coeff_eq]⟩⟩
      · simp [Ne.symm hk] at hne
    · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero] at hne; exact absurd rfl hne
  have huInv_mem : ∀ q, uInvVal q ∈ epcConstants K := by
    intro q
    rw [mem_epcConstants_iff (p := p)]
    intro σ k hne
    by_cases hσ : q.1.1 = σ
    · subst hσ
      rw [epcTerm_coeff_eq, HahnSeries.coeff_single] at hne
      by_cases hk : -(rOf q : ℤ) = k
      · subst hk
        refine ⟨by rw [Int.cast_neg, Int.cast_natCast, hrOf_eq q]; ring,
          ⟨1, 1, one_ne_zero, isZPolyPthPower_one p, isZPolyPthPower_one p, by
            simp [uInvVal, epcTerm_coeff_eq]⟩⟩
      · simp [Ne.symm hk] at hne
    · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero] at hne; exact absurd rfl hne
  have hu_mul_inv : ∀ q, (⟨uVal q, hu_mem q⟩ : epcConstants K) * ⟨uInvVal q, huInv_mem q⟩ = 1 := by
    intro q
    apply Subtype.ext
    change uVal q * uInvVal q = 1
    unfold uVal uInvVal epcTerm
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, HahnSeries.single_mul_single,
      add_neg_cancel, mul_one]
    rfl
  let y : CharPEulerIdx L → EulerPrimClosure K := fun q =>
    (⟨uVal q, hu_mem q⟩ : epcConstants K) • fuchsBasisCharP p hχ q
  have hy_noT : ∀ q, ∀ σ ≠ (0 : K), (y q).coeff σ = 0 := by
    intro q σ hσ
    have hfb : fuchsBasisCharP p hχ q = epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro τ
      by_cases h : q.1.1 = τ
      · subst h; rw [epcTerm_coeff_eq]
      · rw [epcTerm_coeff_ne h, fuchsBasisCharP_coeff_ne p hχ q h]
    change (uVal q * fuchsBasisCharP p hχ q).coeff σ = 0
    rw [hfb]
    have hsm : uVal q * epcTerm q.1.1 ((fuchsBasisCharP p hχ q).coeff q.1.1) =
        epcTerm 0 (HahnSeries.single (rOf q : ℤ) 1 * (fuchsBasisCharP p hχ q).coeff q.1.1) := by
      simp [uVal, epcTerm, neg_add_cancel]
    rw [hsm, epcTerm_coeff_ne hσ.symm]
  have hy_sol : ∀ q, epcApplyOp L (y q) = 0 := fun q => by
    change epcApplyOp L (uVal q * fuchsBasisCharP p hχ q) = 0
    rw [epcApplyOp_mul_const L (hu_mem q), hft.1 q, mul_zero]
  have hy_ind : LinearIndependent (epcConstants K) y := by
    intro l₁ l₂ heq
    let l0₁ : CharPEulerIdx L →₀ epcConstants K :=
      Finsupp.onFinset l₁.support (fun q => l₁ q * ⟨uVal q, hu_mem q⟩)
        (fun q hq => Finsupp.mem_support_iff.mpr fun h0 => hq (by rw [h0, zero_mul]))
    let l0₂ : CharPEulerIdx L →₀ epcConstants K :=
      Finsupp.onFinset l₂.support (fun q => l₂ q * ⟨uVal q, hu_mem q⟩)
        (fun q hq => Finsupp.mem_support_iff.mpr fun h0 => hq (by rw [h0, zero_mul]))
    have hl0_eq : Finsupp.linearCombination (epcConstants K) (fuchsBasisCharP p hχ) l0₁ =
        Finsupp.linearCombination (epcConstants K) (fuchsBasisCharP p hχ) l0₂ := by
      have hconv : ∀ (l : CharPEulerIdx L →₀ epcConstants K) (l0 : CharPEulerIdx L →₀ epcConstants K),
          (∀ q, l0 q = l q * ⟨uVal q, hu_mem q⟩) →
          Finsupp.linearCombination (epcConstants K) (fuchsBasisCharP p hχ) l0 =
            Finsupp.linearCombination (epcConstants K) y l := by
        intro l l0 hq
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
        have hsub : l0.support ⊆ l.support := fun q hqm => by
          by_contra hnot
          have hz : l q = 0 := Finsupp.notMem_support_iff.mp hnot
          exact (Finsupp.mem_support_iff.mp hqm) (by rw [hq q, hz, zero_mul])
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun q _ => by rw [hq q, mul_smul]
        · intro q _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      rw [hconv l₁ l0₁ (fun q => rfl), hconv l₂ l0₂ (fun q => rfl), heq]
    have hl0_same : l0₁ = l0₂ := hft.2.1 hl0_eq
    apply Finsupp.ext; intro q
    have h1 : l₁ q * ⟨uVal q, hu_mem q⟩ = l₂ q * ⟨uVal q, hu_mem q⟩ := by
      have := congrArg (fun f : CharPEulerIdx L →₀ epcConstants K => f q) hl0_same
      simpa [l0₁, l0₂] using this
    calc l₁ q = (l₁ q * ⟨uVal q, hu_mem q⟩) * ⟨uInvVal q, huInv_mem q⟩ := by
          rw [mul_assoc, hu_mul_inv q, mul_one]
      _ = (l₂ q * ⟨uVal q, hu_mem q⟩) * ⟨uInvVal q, huInv_mem q⟩ := by rw [h1]
      _ = l₂ q := by rw [mul_assoc, hu_mul_inv q, mul_one]
  have hy_span : ∀ w : EulerPrimClosure K, epcApplyOp L w = 0 →
      w ∈ Submodule.span (epcConstants K) (Set.range y) := by
    intro w hw
    have hw_mem := hft.2.2.1 w hw
    refine Submodule.span_le.mpr ?_ hw_mem
    rintro _ ⟨q, rfl⟩
    have hrew : fuchsBasisCharP p hχ q = (⟨uInvVal q, huInv_mem q⟩ : epcConstants K) • y q := by
      simp only [y, ← mul_smul]
      have hcomm : (⟨uInvVal q, huInv_mem q⟩ : epcConstants K) * ⟨uVal q, hu_mem q⟩ = 1 := by
        rw [mul_comm]; exact hu_mul_inv q
      rw [hcomm, one_smul]
    rw [hrew]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q))
  exact ⟨y, hy_noT, hy_sol, hy_ind, hy_span, hft.2.2.2⟩

/-! ### Part 4: Section 4.3 (`lem:BG`) — Grothendieck `p`-Curvature Conjecture Implies Bézivin -/

lemma epcEmbedPureSeries_coeff_zero {K : Type*} [Field K] (a : ℕ → K) (k : ℤ) :
    ((epcEmbedPureSeries a).coeff 0).coeff k =
      if 0 ≤ k then algebraMap K (ZField K) (a k.toNat) else 0 := by
  change ((epcTerm 0 _).coeff 0).coeff k = _
  rw [epcTerm_coeff_eq]

lemma epcEmbedPureSeries_coeff_ne {K : Type*} [Field K] (a : ℕ → K) {σ : K} (h : (0 : K) ≠ σ) :
    (epcEmbedPureSeries a).coeff σ = 0 :=
  epcTerm_coeff_ne h _

/-- `epcApplyOp L` on a pure power series `epcEmbedPureSeries a` agrees identically with `applyOpPure L 0 a`! -/
lemma epcApplyOp_epcEmbedPureSeries {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (a : ℕ → K) :
    epcApplyOp L (epcEmbedPureSeries a) = epcEmbedPureSeries (applyOpPure L 0 a) := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext k
  have h1 := epcApplyOp_epcTerm_coeff L 0 σ
    { coeff := fun r => if 0 ≤ r then algebraMap K (ZField K) (a r.toNat) else 0
      isPWO_support' := (int_isPWO_Ici 0).mono fun r hr => by
        by_contra hlt; exact hr (by simp [show ¬(0 ≤ r) from hlt]) }
    (m₀ := 0) (fun r hr => by simp [show ¬(0 ≤ r) by omega]) k
  change ((epcApplyOp L (epcTerm 0 _)).coeff σ).coeff k = _
  rw [h1]
  by_cases h0σ : (0 : K) = σ
  · subst h0σ
    rw [epcEmbedPureSeries_coeff_zero]
    by_cases hk : 0 ≤ k
    · simp only [true_and, hk, ↓reduceIte, sub_zero]
      change _ = algebraMap K (ZField K)
        (∑ m ∈ range (k.toNat + 1), ∑ j ∈ range (L.order + 1),
          L.coeff m j * (fallingPoly K j).eval (0 + ((k.toNat - m : ℕ) : K)) * a (k.toNat - m))
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hnn : 0 ≤ k - (m : ℤ) := by omega
      have htoNat : (k - (m : ℤ)).toNat = k.toNat - m := by omega
      have hcast : ((k : K) - (((m : ℕ) : ℤ) : K)) = ((k.toNat - m : ℕ) : K) := by
        rw [← Int.cast_sub, ← Int.toNat_of_nonneg hnn, Int.cast_natCast, htoNat]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      -- Only `l = 0` survives because `zEulerDeriv (algebraMap K (ZField K) _) = 0`!
      rw [Finset.sum_eq_single 0]
      · simp only [hasseDeriv_zero, Function.iterate_zero_apply, hnn, ↓reduceIte, hcast]
        rw [htoNat, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        ring
      · intro l _ hl0
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        have hconst : zEulerDeriv (algebraMap K (ZField K) (a (k.toNat - m))) = 0 :=
          zEulerDeriv.map_algebraMap _
        simp only [hnn, ↓reduceIte]
        rw [htoNat, Function.iterate_succ_apply, hconst,
          iterate_map_zero (f := (zEulerDeriv : ZField K → ZField K)) (map_zero zEulerDeriv) l', smul_zero]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) hn
    · simp [hk]
  · simp only [h0σ, false_and, ↓reduceIte]
    rw [epcEmbedPureSeries_coeff_ne _ h0σ, HahnSeries.coeff_zero]

/-- Elementary linear algebra: any `n` linearly independent sequences `v : Fin n → (ℕ → ℚ)` possess
`n` evaluation indices `k : Fin n → ℕ` such that the `n × n` matrix `(v i (k j))` is invertible! -/
private lemma exists_invertible_minor_seq :
    ∀ (n : ℕ) (v : Fin n → (ℕ → ℚ)),
      LinearIndependent ℚ v →
      ∃ k : Fin n → ℕ, LinearIndependent ℚ (fun i : Fin n => fun j : Fin n => v i (k j)) := by
  intro n
  induction n with
  | zero =>
    intro v _
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ n ih =>
    intro v hv
    have hv_init : LinearIndependent ℚ (fun i : Fin n => v i.castSucc) :=
      hv.comp Fin.castSucc (Fin.castSucc_injective n)
    obtain ⟨k_init, hk_init⟩ := ih (fun i : Fin n => v i.castSucc) hv_init
    let A : Fin n → (Fin n → ℚ) := fun i j => v i.castSucc (k_init j)
    -- `A` is a basis of `Fin n → ℚ` because `finrank ℚ (Fin n → ℚ) = n`!
    have hA_span : Submodule.span ℚ (Set.range A) = ⊤ := by
      let T : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
        { toFun := fun c => ∑ i : Fin n, c i • A i
          map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
      have hinj : Function.Injective T := by
        intro c₁ c₂ hEq
        have hsub : ∑ i : Fin n, (c₁ i - c₂ i) • A i = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr hEq
        funext i
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hk_init _ hsub i)
      have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
      rw [Submodule.eq_top_iff']
      intro x
      obtain ⟨c, hc⟩ := hsurj x
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, hc⟩
    have hmem : (fun j : Fin n => v (Fin.last n) (k_init j)) ∈ Submodule.span ℚ (Set.range A) := by
      rw [hA_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- `v (Fin.last n) ≠ ∑ i : Fin n, c i • v i.castSucc` by linear independence of `v`!
    have hne_seq : v (Fin.last n) ≠ ∑ i : Fin n, c i • v i.castSucc := by
      intro heq
      let d : Fin (n + 1) → ℚ := Fin.snoc c (-1)
      have hsum0 : ∑ i : Fin (n + 1), d i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
        rw [heq, add_neg_cancel]
      have hd0 := Fintype.linearIndependent_iff.mp hv d hsum0 (Fin.last n)
      simp [d] at hd0
    have hex_k : ∃ k_last : ℕ, v (Fin.last n) k_last ≠ ∑ i : Fin n, c i * v i.castSucc k_last := by
      by_contra hnot
      push Not at hnot
      apply hne_seq
      funext r
      rw [Finset.sum_apply]
      simpa [Pi.smul_apply, smul_eq_mul] using hnot r
    obtain ⟨k_last, hk_last⟩ := hex_k
    let k : Fin (n + 1) → ℕ := Fin.snoc k_init k_last
    refine ⟨k, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hcast_eq : ∀ j : Fin n, ∑ i : Fin n, d i.castSucc * A i j + d (Fin.last n) * v (Fin.last n) (k_init j) = 0 := by
      intro j
      have h1 := congrArg (fun f : Fin (n + 1) → ℚ => f j.castSucc) hd
      rw [Finset.sum_apply, Fin.sum_univ_castSucc] at h1
      simpa [k, A, Fin.snoc_castSucc, smul_eq_mul] using h1
    have hlast_eq : ∑ i : Fin n, d i.castSucc * v i.castSucc k_last + d (Fin.last n) * v (Fin.last n) k_last = 0 := by
      have h1 := congrArg (fun f : Fin (n + 1) → ℚ => f (Fin.last n)) hd
      rw [Finset.sum_apply, Fin.sum_univ_castSucc] at h1
      simpa [k, Fin.snoc_last, smul_eq_mul] using h1
    have hd_last : d (Fin.last n) = 0 := by
      by_contra hne
      let d' : Fin n → ℚ := fun i => -(d i.castSucc / d (Fin.last n))
      have hdiff0 : ∑ i : Fin n, (d' i - c i) • A i = 0 := by
        funext j
        rw [Finset.sum_apply]
        have hcj := congrArg (fun f : Fin n → ℚ => f j) hc
        rw [Finset.sum_apply] at hcj
        have h1 := hcast_eq j
        simp only [Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
        have hsum_d' : ∑ i : Fin n, d' i * A i j = v (Fin.last n) (k_init j) := by
          have : ∑ i : Fin n, d' i * A i j = -(∑ i : Fin n, d i.castSucc * A i j) / d (Fin.last n) := by
            simp only [d', neg_mul, Finset.sum_neg_distrib, div_eq_mul_inv, mul_right_comm,
              ← Finset.sum_mul, neg_mul]
          rw [this, div_eq_iff hne]
          linarith
        have hsum_c : ∑ i : Fin n, c i * A i j = v (Fin.last n) (k_init j) := by
          simpa [Pi.smul_apply, smul_eq_mul] using hcj
        rw [hsum_d', hsum_c, sub_self]; rfl
      have hd'_eq : ∀ i : Fin n, d' i = c i := fun i =>
        sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hk_init (fun i => d' i - c i) hdiff0 i)
      apply hk_last
      have hsum_d'last : ∑ i : Fin n, d' i * v i.castSucc k_last = v (Fin.last n) k_last := by
        have : ∑ i : Fin n, d' i * v i.castSucc k_last =
            -(∑ i : Fin n, d i.castSucc * v i.castSucc k_last) / d (Fin.last n) := by
          simp only [d', neg_mul, Finset.sum_neg_distrib, div_eq_mul_inv, mul_right_comm,
            ← Finset.sum_mul, neg_mul]
        rw [this, div_eq_iff hne]
        linarith
      rw [← hsum_d'last]
      refine Finset.sum_congr rfl fun i _ => by rw [hd'_eq i]
    have hd_init : ∀ i : Fin n, d i.castSucc = 0 := by
      have h0 : ∑ i : Fin n, d i.castSucc • A i = 0 := by
        funext j
        rw [Finset.sum_apply]
        have := hcast_eq j
        rw [hd_last, zero_mul, add_zero] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this
      exact Fintype.linearIndependent_iff.mp hk_init (fun i => d i.castSucc) h0
    intro i
    refine Fin.lastCases hd_last hd_init i

/-- **`arXiv:2307.01712`, Lemma `lem:BG` (Grothendieck `p`-Curvature Conjecture Implies Bézivin)**:
for ANY integer-coefficient differential operator `L : ShiftZeroDiffOp ℤ` and ANY `n`
`ℚ`-linearly independent integral power-series solutions `y : Fin n → (ℕ → ℤ)` of `L y = 0`,
there exists a threshold `P₀ : ℕ` such that for EVERY prime `p > P₀`, the mod-`p` reductions
`ȳ_i ∈ 𝔽_p⟦x⟧ ⊆ ℛ(𝔽_p)` solve `L_p ȳ_i = 0` AND are `𝒞`-linearly independent (hence
`𝔽_p((x^p))`-linearly independent)! -/
theorem grothendieck_p_curvature_implies_bezivin (L : ShiftZeroDiffOp ℤ) (n : ℕ)
    (y : Fin n → (ℕ → ℤ))
    (hsol : ∀ i : Fin n, applyOpPure (L.map (Int.castRingHom ℚ)) 0 (fun k => (y i k : ℚ)) = 0)
    (hind : LinearIndependent ℚ (fun i : Fin n => fun k : ℕ => (y i k : ℚ))) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      let L_p := L.map (Int.castRingHom (ZMod p))
      let y_p : Fin n → EulerPrimClosure (ZMod p) := fun i => epcEmbedPureSeries (fun k => (y i k : ZMod p))
      (∀ i : Fin n, epcApplyOp L_p (y_p i) = 0) ∧
      LinearIndependent (epcConstants (ZMod p)) y_p := by
  classical
  -- Step 1: Extract an `n × n` minor `M_{i,j} = y i (k j)` with `M.det ≠ 0`!
  obtain ⟨k, hk_ind⟩ := exists_invertible_minor_seq n (fun i r => (y i r : ℚ)) hind
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => y i (k j)
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    let Mℚ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
    have hMℚ_det : Mℚ.det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hrow_li : LinearIndependent ℚ Mℚ := hk_ind
    have hinj : Function.Injective (Matrix.mulVecLin Mℚ.transpose) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      funext i
      have hv0 : ∑ r : Fin n, v r • Mℚ r = 0 := by
        funext j
        have := congrArg (fun f : Fin n → ℚ => f j) hv
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at this
        rw [Finset.sum_apply]
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using this
      exact Fintype.linearIndependent_iff.mp hrow_li v hv0 i
    have hsurj : Function.Surjective (Matrix.mulVecLin Mℚ.transpose) :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨N, hN⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
    have hMN : Mℚ.transpose * LinearMap.toMatrix' N = 1 := by
      apply LinearMap.toMatrix'.symm.injective
      change Matrix.toLin' (Mℚ.transpose * LinearMap.toMatrix' N) = Matrix.toLin' 1
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      refine LinearMap.ext fun v => ?_
      change Matrix.toLin' Mℚ.transpose (LinearMap.toMatrix'.symm (LinearMap.toMatrix' N) v) = v
      rw [LinearMap.toMatrix'.symm_apply_apply, Matrix.toLin'_apply]
      have hv := LinearMap.congr_fun hN v
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply] using hv
    have hdet1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hMℚ_det, zero_mul] at hdet1
    exact zero_ne_one hdet1
  -- Step 2: Take `P₀ = max M.det.natAbs (univ.sup k)`!
  refine ⟨max M.det.natAbs (Finset.univ.sup k), fun p _ hp_gt => ?_⟩
  have hp : p.Prime := Fact.out
  let L_p := L.map (Int.castRingHom (ZMod p))
  let y_p : Fin n → EulerPrimClosure (ZMod p) := fun i => epcEmbedPureSeries (fun k => (y i k : ZMod p))
  -- Part A: Mod-`p` reduction of `y i` solves `L_p y = 0`!
  have hsol_p : ∀ i : Fin n, epcApplyOp L_p (y_p i) = 0 := by
    intro i
    rw [epcApplyOp_epcEmbedPureSeries]
    have hpure0 : applyOpPure L_p 0 (fun r => (y i r : ZMod p)) = 0 := by
      funext r
      have hint0 : (∑ m ∈ range (r + 1), ∑ j ∈ range (L.order + 1),
          L.coeff m j * (fallingPoly ℤ j).eval (0 + ((r - m : ℕ) : ℤ)) * y i (r - m)) = 0 := by
        have hq := congrArg (fun f : ℕ → ℚ => f r) (hsol i)
        have hcast_eq : ((∑ m ∈ range (r + 1), ∑ j ∈ range (L.order + 1),
            L.coeff m j * (fallingPoly ℤ j).eval (0 + ((r - m : ℕ) : ℤ)) * y i (r - m) : ℤ) : ℚ) =
            applyOpPure (L.map (Int.castRingHom ℚ)) 0 (fun m => (y i m : ℚ)) r := by
          simp only [applyOpPure, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.map,
            Int.cast_sum, Int.cast_mul, Int.coe_castRingHom]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
          have hfev : (((fallingPoly ℤ j).eval (0 + ((r - m : ℕ) : ℤ)) : ℤ) : ℚ) =
              (fallingPoly ℚ j).eval (0 + ((r - m : ℕ) : ℚ)) := by
            simp only [eval_fallingPoly, Int.cast_prod, Int.cast_sub, Int.cast_add,
              Int.cast_zero, Int.cast_natCast]
          rw [hfev]
        exact Int.cast_injective (by rw [hcast_eq, hq]; rfl)
      have hmod_eq : applyOpPure L_p 0 (fun m => (y i m : ZMod p)) r =
          ((∑ m ∈ range (r + 1), ∑ j ∈ range (L.order + 1),
            L.coeff m j * (fallingPoly ℤ j).eval (0 + ((r - m : ℕ) : ℤ)) * y i (r - m) : ℤ) : ZMod p) := by
        simp only [applyOpPure, LinearMap.coe_mk, AddHom.coe_mk, L_p, ShiftZeroDiffOp.map,
          Int.cast_sum, Int.cast_mul, Int.coe_castRingHom]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
        have hfev : (((fallingPoly ℤ j).eval (0 + ((r - m : ℕ) : ℤ)) : ℤ) : ZMod p) =
            (fallingPoly (ZMod p) j).eval (0 + ((r - m : ℕ) : ZMod p)) := by
          simp only [eval_fallingPoly, Int.cast_prod, Int.cast_sub, Int.cast_add,
            Int.cast_zero, Int.cast_natCast]
        rw [hfev]
      rw [hmod_eq, hint0, Int.cast_zero]; rfl
    rw [hpure0]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ; ext r
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero]
    by_cases h0 : (0 : ZMod p) = σ
    · subst h0; rw [epcEmbedPureSeries_coeff_zero]; simp
    · rw [epcEmbedPureSeries_coeff_ne _ h0, HahnSeries.coeff_zero]
  -- Part B: `𝒞`-linear independence of `y_p`!
  have hind_p : LinearIndependent (epcConstants (ZMod p)) y_p := by
    intro l₁ l₂ heq
    apply Finsupp.ext; intro i₀
    by_contra hi₀_ne_pair
    let s := l₁.support ∪ l₂.support
    let c : Fin n → epcConstants (ZMod p) := fun i => l₁ i - l₂ i
    have hi₀_ne : c i₀ ≠ 0 := sub_ne_zero.mpr hi₀_ne_pair
    have hi₀_s : i₀ ∈ s := by
      by_cases h1 : l₁ i₀ = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun h2 => hi₀_ne_pair (h1.trans h2.symm))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
    have hsum : ∑ i ∈ s, c i • y_p i = 0 := by
      have h1 : ∑ i ∈ s, l₁ i • y_p i = Finsupp.linearCombination (epcConstants (ZMod p)) y_p l₁ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_left fun i _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]).symm
      have h2 : ∑ i ∈ s, l₂ i • y_p i = Finsupp.linearCombination (epcConstants (ZMod p)) y_p l₂ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_right fun i _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]).symm
      have hsub : ∀ i, c i • y_p i = l₁ i • y_p i - l₂ i • y_p i :=
        fun i => sub_mul (l₁ i).1 (l₂ i).1 _
      rw [Finset.sum_congr rfl fun i _ => hsub i, Finset.sum_sub_distrib, h1, h2, heq, sub_self]
    let activePairs : Finset (Fin n × ZMod p) :=
      s.biUnion fun i => (c i).1.coeff.support.image fun τ => (i, τ)
    have hact_ne : activePairs.Nonempty := by
      have hne1 : (c i₀).1 ≠ 0 := fun h => hi₀_ne (Subtype.ext h)
      obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr (by
        intro h0; apply hne1; apply AddMonoidAlgebra.ext; exact h0)
      exact ⟨(i₀, τ), Finset.mem_biUnion.mpr ⟨i₀, hi₀_s, Finset.mem_image_of_mem _ hτ⟩⟩
    obtain ⟨⟨i₁, τ₁⟩, hpair_mem, hpair_min⟩ :=
      Finset.exists_min_image activePairs (fun q => ((c q.1).1.coeff q.2).order) hact_ne
    let k₀ : ℤ := ((c i₁).1.coeff τ₁).order
    have hi₁_s : i₁ ∈ s := by
      rcases Finset.mem_biUnion.mp hpair_mem with ⟨i, his, himg⟩
      rcases Finset.mem_image.mp himg with ⟨τ, _, heq⟩
      exact (Prod.mk.inj heq).1 ▸ his
    have hτ₁_supp : τ₁ ∈ (c i₁).1.coeff.support := by
      rcases Finset.mem_biUnion.mp hpair_mem with ⟨i, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨τ, hτ, heq⟩
      have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      subst h1; subst h2; exact hτ
    have hlead_ne : ((c i₁).1.coeff τ₁).coeff k₀ ≠ 0 :=
      hahn_coeff_order_ne_zero (Finsupp.mem_support_iff.mp hτ₁_supp)
    have hτ₁_eq : τ₁ + (k₀ : ZMod p) = 0 :=
      ((mem_epcConstants_iff (p := p) (c i₁).1).mp (c i₁).2 τ₁ k₀ hlead_ne).1
    -- For EVERY `j : Fin n`, extract the `(t^{τ₁}, x^{k₀ + k j})` coefficient of `hsum`:
    -- because `k j < p`, no exponent `r > k₀` of `(c i).1.coeff τ₁` can satisfy `r ≤ k₀ + k j`!
    let vLead : Fin n → ZField (ZMod p) := fun i => ((c i).1.coeff τ₁).coeff k₀
    have hsys : ∀ j : Fin n, ∑ i : Fin n, vLead i * algebraMap (ZMod p) (ZField (ZMod p)) (M i j : ZMod p) = 0 := by
      intro j
      have hkj_lt : k j < p := lt_of_le_of_lt (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)) hp_gt
      have h0 := congrArg (fun z : EulerPrimClosure (ZMod p) => (z.coeff τ₁).coeff (k₀ + (k j : ℤ))) hsum
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum] at h0
      have hterm_i : ∀ i ∈ s,
          (((c i • y_p i).coeff τ₁).coeff (k₀ + (k j : ℤ))) =
            vLead i * algebraMap (ZMod p) (ZField (ZMod p)) (M i j : ZMod p) := by
        intro i hi
        change (((c i).1 * y_p i).coeff τ₁).coeff (k₀ + (k j : ℤ)) = _
        have hci_decomp : (c i).1 = ∑ τ ∈ (c i).1.coeff.support, epcTerm τ ((c i).1.coeff τ) :=
          (AddMonoidAlgebra.sum_coeff_single (c i).1).symm
        have hyp_decomp : y_p i = epcTerm 0 ((y_p i).coeff 0) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro σ
          by_cases h : (0 : ZMod p) = σ
          · subst h; rw [epcTerm_coeff_eq]
          · rw [epcTerm_coeff_ne h, epcEmbedPureSeries_coeff_ne _ h]
        conv_lhs => rw [hci_decomp, hyp_decomp, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
        have hτ_term : ∀ τ ∈ (c i).1.coeff.support,
            ((epcTerm τ ((c i).1.coeff τ) * epcTerm 0 ((y_p i).coeff 0)).coeff τ₁).coeff (k₀ + (k j : ℤ)) =
              if τ = τ₁ then (((c i).1.coeff τ) * (y_p i).coeff 0).coeff (k₀ + (k j : ℤ)) else 0 := by
          intro τ _
          have hsm : epcTerm τ ((c i).1.coeff τ) * epcTerm 0 ((y_p i).coeff 0) =
              epcTerm τ (((c i).1.coeff τ) * (y_p i).coeff 0) := by
            simp [epcTerm, add_zero]
          rw [hsm]
          by_cases h : τ = τ₁
          · subst h; simp only [↓reduceIte, epcTerm_coeff_eq]
          · simp only [h, ↓reduceIte]; rw [epcTerm_coeff_ne h, HahnSeries.coeff_zero]
        rw [Finset.sum_congr rfl hτ_term]
        by_cases hτ₁_in : τ₁ ∈ (c i).1.coeff.support
        · rw [Finset.sum_eq_single τ₁]
          · simp only [↓reduceIte]
            rw [HahnSeries.coeff_mul]
            let f₁ := (c i).1.coeff τ₁
            let f₂ := (y_p i).coeff 0
            have hk₀_le : k₀ ≤ f₁.order :=
              hpair_min (i, τ₁) (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hτ₁_in⟩)
            -- Any pair `(r₁, r₂)` in the antidiagonal with `r₁ + r₂ = k₀ + k j` MUST have `r₁ = k₀`!
            have huniq : ∀ r ∈ Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support (k₀ + (k j : ℤ)),
                r = (k₀, (k j : ℤ)) := by
              intro r hr
              rcases Finset.mem_antidiagonal.mp hr with ⟨hr1, hr2, hr3⟩
              have hr1_ge : k₀ ≤ r.1 := le_trans hk₀_le (HahnSeries.order_le_of_coeff_ne_zero hr1)
              have hr2_ge : 0 ≤ r.2 := by
                by_contra hlt
                apply hr2
                rw [epcEmbedPureSeries_coeff_zero]; simp [show ¬(0 ≤ r.2) from hlt]
              have hτ_r1 : τ₁ + (r.1 : ZMod p) = 0 :=
                ((mem_epcConstants_iff (p := p) (c i).1).mp (c i).2 τ₁ r.1 hr1).1
              have hsub_zero : ((r.1 - k₀ : ℤ) : ZMod p) = 0 := by
                rw [Int.cast_sub]
                have h1 : (r.1 : ZMod p) = -τ₁ := eq_neg_of_add_eq_zero_right hτ_r1
                have h2 : (k₀ : ZMod p) = -τ₁ := eq_neg_of_add_eq_zero_right hτ₁_eq
                rw [h1, h2, sub_self]
              have hdvd : (p : ℤ) ∣ (r.1 - k₀) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub_zero
              have hr1_eq : r.1 = k₀ := by
                obtain ⟨q, hq⟩ := hdvd
                have hq0 : q = 0 := by
                  have hnn : 0 ≤ r.1 - k₀ := by omega
                  have hle : r.1 - k₀ ≤ (k j : ℤ) := by omega
                  have hq_nn : 0 ≤ q := by nlinarith [hp.pos]
                  have hq_lt : q < 1 := by nlinarith [hkj_lt]
                  omega
                rw [hq0, mul_zero] at hq; omega
              exact Prod.ext hr1_eq (by omega)
            by_cases h1 : f₁.coeff k₀ = 0
            · rw [show vLead i = 0 from h1, zero_mul]
              refine Finset.sum_eq_zero fun r hr => ?_
              rw [huniq r hr, h1, zero_mul]
            · by_cases h2 : f₂.coeff (k j : ℤ) = 0
              · have hm0 : algebraMap (ZMod p) (ZField (ZMod p)) (M i j : ZMod p) = 0 := by
                  have h2' := h2
                  simp only [f₂, y_p, epcEmbedPureSeries_coeff_zero, Nat.cast_nonneg, ↓reduceIte,
                    Int.toNat_natCast] at h2'
                  exact h2'
                rw [hm0, mul_zero]
                refine Finset.sum_eq_zero fun r hr => ?_
                rw [huniq r hr, h2, mul_zero]
              · have hmem : (k₀, (k j : ℤ)) ∈ Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support (k₀ + (k j : ℤ)) :=
                  Finset.mem_antidiagonal.mpr ⟨h1, h2, rfl⟩
                rw [Finset.sum_eq_single (k₀, (k j : ℤ))]
                · simp only [vLead, y_p, epcEmbedPureSeries_coeff_zero, Nat.cast_nonneg,
                    ↓reduceIte, Int.toNat_natCast, M, Matrix.of_apply]
                · intro r hr hne; exact absurd (huniq r hr) hne
                · intro hn; exact absurd hmem hn
          · intro τ _ hne; simp [hne]
          · intro hn; exact absurd hτ₁_in hn
        · have hv0 : vLead i = 0 := by
            simp only [vLead, Finsupp.notMem_support_iff.mp hτ₁_in, HahnSeries.coeff_zero]
          rw [hv0, zero_mul]
          refine Finset.sum_eq_zero fun τ hτ => ?_
          have hne : τ ≠ τ₁ := fun heq => hτ₁_in (heq ▸ hτ)
          simp [hne]
      rw [Finset.sum_congr rfl hterm_i] at h0
      rw [← h0]
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hnot => ?_
      have h1 : l₁ i = 0 := Finsupp.notMem_support_iff.mp fun hm => hnot (Finset.mem_union_left _ hm)
      have h2 : l₂ i = 0 := Finsupp.notMem_support_iff.mp fun hm => hnot (Finset.mem_union_right _ hm)
      have hci0 : c i = 0 := by apply Subtype.ext; simp [c, h1, h2]
      have hv0 : vLead i = 0 := by
        simp only [vLead, hci0, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply, HahnSeries.coeff_zero]
      rw [hv0, zero_mul]
    -- The matrix `M_F := M.map (algebraMap (ZMod p) (ZField (ZMod p)) ∘ Int.castRingHom (ZMod p))` has `det ≠ 0`!
    let φ : ℤ →+* ZField (ZMod p) := (algebraMap (ZMod p) (ZField (ZMod p))).comp (Int.castRingHom (ZMod p))
    let MF : Matrix (Fin n) (Fin n) (ZField (ZMod p)) := M.map φ
    have hMF_det : MF.det ≠ 0 := by
      change (φ.mapMatrix M).det ≠ 0
      rw [← RingHom.map_det]
      have hmod_ne : (M.det : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : (p : ℤ) ∣ M.det := (ZMod.intCast_zmod_eq_zero_iff_dvd M.det p).mp hz
        have hdvd_nat : p ∣ M.det.natAbs := Int.natCast_dvd.mp hdvd
        have hpos : 0 < M.det.natAbs := Int.natAbs_pos.mpr hdet_ne
        have hle := Nat.le_of_dvd hpos hdvd_nat
        have hlt : M.det.natAbs < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
        omega
      show algebraMap (ZMod p) (ZField (ZMod p)) (M.det : ZMod p) ≠ 0
      rw [← map_zero (algebraMap (ZMod p) (ZField (ZMod p)))]
      exact (RingHom.injective (algebraMap (ZMod p) (ZField (ZMod p)))).ne hmod_ne
    have hv_vec : Matrix.vecMul vLead MF = 0 := by
      funext j
      simpa [Matrix.vecMul, dotProduct, MF, φ] using hsys j
    have hv0 : vLead = 0 := by
      have hmul := congrArg (fun w => Matrix.vecMul w MF⁻¹) hv_vec
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv MF (isUnit_iff_ne_zero.mpr hMF_det),
        Matrix.vecMul_one] at hmul
      exact hmul
    exact hlead_ne (congrArg (fun w : Fin n → ZField (ZMod p) => w i₁) hv0)
  exact ⟨hsol_p, hind_p⟩

/-! ### Part 5: Section 4.3 (`prop:nolog`(c)) — Honda's No-Logarithms Theorem -/

/-- Helper: in characteristic `p`, `u • z_0^d` with `u ≠ 0` and `1 ≤ d < p` is NEVER a `p`-th power
in `K(z) = ZField K`! -/
private lemma not_isZFieldPthPower_monomial_z0 {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p) {u : K} (hu : u ≠ 0) :
    ¬ IsZFieldPthPower p (algebraMap (ZPoly K) (ZField K) (MvPolynomial.monomial (Finsupp.single 0 d) u)) := by
  rintro ⟨A, B, hB, hAp, hBp, hEq⟩
  have hBF : algebraMap (ZPoly K) (ZField K) B ≠ 0 := algebraMap_zPoly_ne_zero (K := K) hB
  have hmul : MvPolynomial.monomial (Finsupp.single 0 d) u * B = A := by
    apply IsFractionRing.injective (ZPoly K) (ZField K)
    rw [map_mul, hEq, div_mul_cancel₀ _ hBF]
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hB
  have he_in : Finsupp.single 0 d + e ∈ A.support := by
    rw [← hmul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul']
    simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]
    exact mul_ne_zero hu (MvPolynomial.mem_support_iff.mp he)
  have hdvd_sum : p ∣ ((Finsupp.single 0 d : ℕ →₀ ℕ) + e) 0 := hAp _ he_in 0
  have hdvd_e : p ∣ e 0 := hBp e he 0
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hdvd_sum
  have hdvd_d : p ∣ d := (Nat.dvd_add_left hdvd_e).mp hdvd_sum
  have hle := Nat.le_of_dvd (by omega) hdvd_d
  omega

private lemma matrix_vecMul_surjective_of_injective {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (hinj : ∀ v : Fin n → F, Matrix.vecMul v A = 0 → v = 0) :
    ∀ w : Fin n → F, ∃ v : Fin n → F, Matrix.vecMul v A = w := by
  have hinjL : Function.Injective (Matrix.vecMulLinear A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact hinj v hv
  exact LinearMap.injective_iff_surjective.mp hinjL

/-- Helper: if `y : Fin L.order → EulerPrimClosure K` are `L.order` `𝒞`-linearly independent
solutions of `L y = 0` lying in `t^0 · K((x))` (i.e. all coefficients lie in `algebraMap K (ZField K)`),
then EVERY solution `g ∈ ker_ℛ(L)` has EVERY coefficient in `K(z^p)` (`IsZFieldPthPower p`)! -/
lemma all_solutions_pthPower_of_noLog_basis {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (y : Fin L.order → EulerPrimClosure K)
    (hy_sol : ∀ i, epcApplyOp L (y i) = 0)
    (hy_ind : LinearIndependent (epcConstants K) y)
    (hy_noZ : ∀ i σ k, ∃ c : K, ((y i).coeff σ).coeff k = algebraMap K (ZField K) c)
    (g : EulerPrimClosure K) (hg : epcApplyOp L g = 0) (σ : K) (k : ℤ) :
    IsZFieldPthPower p ((g.coeff σ).coeff k) := by
  classical
  have hp : p.Prime := Fact.out
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have hft := fuchs_theorem_charP p hreg hsplit
  have : Finite (CharPEulerIdx L) := charPEulerIdx_finite hχ
  let : Fintype (CharPEulerIdx L) := Fintype.ofFinite (CharPEulerIdx L)
  let e : CharPEulerIdx L ≃ Fin L.order :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hft.2.2.2])
  let bF : CharPEulerIdx L → EulerPrimClosure K := fuchsBasisCharP p hχ
  have hy_rep : ∀ i : Fin L.order, ∃ a : CharPEulerIdx L → epcConstants K,
      ∑ q, a q • bF q = y i := fun i => by
    have hmem := hft.2.2.1 (y i) (hy_sol i)
    rwa [Submodule.mem_span_range_iff_exists_fun] at hmem
  choose a ha using hy_rep
  have hg_rep : ∃ b : CharPEulerIdx L → epcConstants K, ∑ q, b q • bF q = g := by
    have hmem := hft.2.2.1 g hg
    rwa [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨b, hb⟩ := hg_rep
  let A : Matrix (Fin L.order) (Fin L.order) (epcConstants K) :=
    Matrix.of fun i j => a i (e.symm j)
  have hA_inj : ∀ v : Fin L.order → epcConstants K, Matrix.vecMul v A = 0 → v = 0 := by
    intro v hv
    have hsum_y : ∑ i : Fin L.order, v i • y i = 0 := by
      have h1 : ∑ i : Fin L.order, v i • y i =
          ∑ i : Fin L.order, ∑ q : CharPEulerIdx L, (v i * a i q) • bF q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ha i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_smul]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [← Finset.sum_smul]
      have hq0 : ∑ i : Fin L.order, v i * a i q = 0 := by
        have h := congrArg (fun f : Fin L.order → epcConstants K => f (e q)) hv
        simpa only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, e.symm_apply_apply,
          Pi.zero_apply] using h
      rw [hq0, zero_smul]
    funext i
    exact Fintype.linearIndependent_iff.mp hy_ind v hsum_y i
  have ⟨c, hc⟩ := @matrix_vecMul_surjective_of_injective (epcConstants K)
    ((isField_epcConstants (K := K) p).toField) L.order A hA_inj (fun j => b (e.symm j))
  have hg_eq : g = ∑ i : Fin L.order, (c i).1 * y i := by
    rw [← hb]
    have h1 : ∑ i : Fin L.order, (c i).1 * y i =
        ∑ i : Fin L.order, ∑ q : CharPEulerIdx L, ((c i * a i q).1 * bF q) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ha i]
      change (c i).1 * ∑ q, (a i q).1 * bF q = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc]; rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq_eq : ∑ i : Fin L.order, c i * a i q = b q := by
      have h := congrArg (fun f : Fin L.order → epcConstants K => f (e q)) hc
      simpa only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, e.symm_apply_apply] using h
    change (b q).1 * bF q = _
    rw [← Finset.sum_mul, ← hq_eq, AddSubmonoidClass.coe_finsetSum]
  -- Helper closures of `IsZFieldPthPower p` under `0, +, *`
  have hp_zero : IsZFieldPthPower p (0 : ZField K) :=
    ⟨0, 1, one_ne_zero, fun _ hd => absurd hd (by simp), isZPolyPthPower_one p, by simp⟩
  have hp_add : ∀ {x₁ x₂ : ZField K}, IsZFieldPthPower p x₁ → IsZFieldPthPower p x₂ →
      IsZFieldPthPower p (x₁ + x₂) := by
    rintro _ _ ⟨a₁, b₁, hb₁, ha₁p, hb₁p, rfl⟩ ⟨a₂, b₂, hb₂, ha₂p, hb₂p, rfl⟩
    have hb₁F := algebraMap_zPoly_ne_zero (K := K) hb₁
    have hb₂F := algebraMap_zPoly_ne_zero (K := K) hb₂
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, fun d hd r => ?_,
      isZPolyPthPower_mul hb₁p hb₂p, ?_⟩
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
      · exact isZPolyPthPower_mul ha₁p hb₂p d h1 r
      · exact isZPolyPthPower_mul ha₂p hb₁p d h2 r
    · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁F hb₂F,
        mul_comm (algebraMap (ZPoly K) (ZField K) b₁) (algebraMap (ZPoly K) (ZField K) a₂)]
  have hp_mul : ∀ {x₁ x₂ : ZField K}, IsZFieldPthPower p x₁ → IsZFieldPthPower p x₂ →
      IsZFieldPthPower p (x₁ * x₂) := by
    rintro _ _ ⟨a₁, b₁, hb₁, ha₁p, hb₁p, rfl⟩ ⟨a₂, b₂, hb₂, ha₂p, hb₂p, rfl⟩
    exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, isZPolyPthPower_mul ha₁p ha₂p,
      isZPolyPthPower_mul hb₁p hb₂p, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  have hp_const : ∀ r : K, IsZFieldPthPower p (algebraMap K (ZField K) r) := fun r =>
    ⟨MvPolynomial.C r, 1, one_ne_zero, fun d hd _ => by
      have hd0 : d = 0 := by
        have h1 := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_C] at h1
        by_contra hne; exact h1 (by simp [Ne.symm hne])
      rw [hd0, Finsupp.zero_apply]; exact dvd_zero p,
      isZPolyPthPower_one p, by simp; rfl⟩
  have hp_sum_fin : ∀ (s : Finset (Fin L.order)) (F : Fin L.order → ZField K),
      (∀ i ∈ s, IsZFieldPthPower p (F i)) → IsZFieldPthPower p (∑ i ∈ s, F i) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using hp_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hp_add (hF a (Finset.mem_insert_self a t)) (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hp_sum_prod : ∀ (s : Finset (ℤ × ℤ)) (F : (ℤ × ℤ) → ZField K),
      (∀ q ∈ s, IsZFieldPthPower p (F q)) → IsZFieldPthPower p (∑ q ∈ s, F q) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using hp_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hp_add (hF a (Finset.mem_insert_self a t)) (ih fun q hq => hF q (Finset.mem_insert_of_mem hq))
  have hp_sum_K : ∀ (s : Finset K) (F : K → ZField K),
      (∀ τ ∈ s, IsZFieldPthPower p (F τ)) → IsZFieldPthPower p (∑ τ ∈ s, F τ) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using hp_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hp_add (hF a (Finset.mem_insert_self a t)) (ih fun τ hτ => hF τ (Finset.mem_insert_of_mem hτ))
  -- Expand `(g.coeff σ).coeff k` via `hg_eq` and check every summand is a product of `p`-th powers!
  rw [hg_eq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
  refine hp_sum_fin Finset.univ _ fun i _ => ?_
  have hc_dec : (c i).1 = ∑ τ ∈ (c i).1.coeff.support, epcTerm τ ((c i).1.coeff τ) :=
    (AddMonoidAlgebra.sum_coeff_single (c i).1).symm
  have hy_dec : y i = ∑ μ ∈ (y i).coeff.support, epcTerm μ ((y i).coeff μ) :=
    (AddMonoidAlgebra.sum_coeff_single (y i)).symm
  have hterm_eq : (((c i).1 * y i).coeff σ).coeff k =
      ∑ τ ∈ (c i).1.coeff.support, ∑ μ ∈ (y i).coeff.support,
        ((epcTerm τ ((c i).1.coeff τ) * epcTerm μ ((y i).coeff μ)).coeff σ).coeff k := by
    conv_lhs => rw [hc_dec, hy_dec]
    rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
  rw [hterm_eq]
  refine hp_sum_K _ _ fun τ _ => hp_sum_K _ _ fun μ _ => ?_
  have hsm : epcTerm τ ((c i).1.coeff τ) * epcTerm μ ((y i).coeff μ) =
      epcTerm (τ + μ) (((c i).1.coeff τ) * ((y i).coeff μ)) :=
    AddMonoidAlgebra.single_mul_single τ μ _ _
  rw [hsm]
  by_cases hσ : τ + μ = σ
  · subst hσ
    rw [epcTerm_coeff_eq, HahnSeries.coeff_mul]
    refine hp_sum_prod _ _ fun r _ => ?_
    have h1 : IsZFieldPthPower p (((c i).1.coeff τ).coeff r.1) := by
      by_cases hz : ((c i).1.coeff τ).coeff r.1 = 0
      · rw [hz]; exact hp_zero
      · exact ((mem_epcConstants_iff (p := p) (c i).1).mp (c i).2 τ r.1 hz).2
    obtain ⟨rc, hrc⟩ := hy_noZ i μ r.2
    rw [hrc]
    exact hp_mul h1 (hp_const rc)
  · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero]; exact hp_zero

/-- Helper: value of `eulerPolyRightInvAux L a D (C c)` for ANY `D ≥ 1` in characteristic `0`:
equals `C (c * (eulerDiagCoeff L a 0)⁻¹) * X ^ (rootMultiplicity a (indicialPoly L))`! -/
private lemma eulerPolyRightInvAux_C {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (a : K) {D : ℕ} (hD : 1 ≤ D) (c : K) :
    eulerPolyRightInvAux L a D (Polynomial.C c) =
      Polynomial.C (c * (eulerDiagCoeff L a 0)⁻¹) *
        Polynomial.X ^ ((indicialPoly L).rootMultiplicity a) := by
  classical
  let m := (indicialPoly L).rootMultiplicity a
  let h : K[X] := Polynomial.C (c * (eulerDiagCoeff L a 0)⁻¹) * Polynomial.X ^ m
  have hh_deg : h ∈ PolyDegLT K (m + D) := C_mul_X_pow_mem_polyDegLT _ (by omega)
  have hh_low : ∀ i < m, h.coeff i = 0 := fun i hi => by
    simp only [h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show i ≠ m by omega, ↓reduceIte, mul_zero]
  have heul_h : eulerPolyOp L a h = Polynomial.C c := by
    have hdiag_ne : eulerDiagCoeff L a 0 ≠ 0 := eulerDiagCoeff_ne_zero hχ a 0
    simp only [h, ← Polynomial.smul_eq_C_mul, map_smul]
    -- `eulerPolyOp L a (X ^ m)` has only `l = m` surviving (for `l < m`, `hasseDeriv l χ = 0`; for `l > m`, `m < l`)!
    have hXm : eulerPolyOp L a (Polynomial.X ^ m) = Polynomial.C (eulerDiagCoeff L a 0) := by
      rw [eulerPolyOp_X_pow]
      have hm_le : m ≤ L.order := by
        have h1 : m ≤ (indicialPoly L).natDegree := by
          change (indicialPoly L).rootMultiplicity a ≤ (indicialPoly L).natDegree
          rw [← Polynomial.count_roots]
          exact (Multiset.count_le_card a _).trans (Polynomial.card_roots' _)
        exact h1.trans (natDegree_indicialPoly_le L)
      rw [Finset.sum_eq_single m]
      · simp [eulerDiagCoeff, Nat.descFactorial_self, m]
      · intro l _ hlm
        by_cases hlt : l < m
        · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlt]; simp
        · have hgt : m < l := by omega
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)) hn
    rw [hXm, Polynomial.smul_eq_C_mul, ← Polynomial.C_mul, mul_assoc, inv_mul_cancel₀ hdiag_ne, mul_one]
  rw [← heul_h]
  exact eulerPolyRightInvAux_eulerPolyOp_of_complement hχ a hh_deg hh_low

/-- Helper: value of `eulerPyramidRightInv` on a scalar `MvPolynomial.C c` in characteristic `p`
when `m := mult(χ_L, ρ + k + 1) < p` and `1 ≤ xiBound L ρ k`! -/
private lemma eulerPyramidRightInv_C {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) (k : ℕ)
    (hxi : 1 ≤ xiBound L ρ k)
    (hm_lt : (indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K)) < p)
    (c : K) :
    let m := (indicialPoly L).rootMultiplicity (ρ + ((k + 1 : ℕ) : K))
    let gC : PyramidPoly K p L ρ k :=
      ⟨MvPolynomial.C c, by
        rw [mvPoly_C_eq_monomial]
        exact monomial_mem_pyramidPoly ⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩ c⟩
    (eulerPyramidRightInv (p := p) hχ ρ k gC).1 =
      MvPolynomial.monomial (Finsupp.single 0 m)
        (c * (pyramidLiftLeadCoeff (p := p) hχ ρ k 0)⁻¹) := by
  classical
  have hp : p.Prime := Fact.out
  intro m gC
  have h0_in : InPyramidSet p L ρ k 0 := ⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩
  -- For `m < p`, `liftPyramid p 0 m = Finsupp.single 0 m`!
  have hlift0 : liftPyramid p 0 m = Finsupp.single 0 m := by
    ext j
    rw [liftPyramid_apply hp.one_lt (isPyramid_zero p)]
    cases j with
    | zero => simp [liftPyramidFn]
    | succ j =>
      simp only [Finsupp.single_eq_of_ne (Nat.succ_ne_zero j)]
      induction j with
      | zero =>
        simp only [liftPyramidFn, Finsupp.zero_apply, zero_add, Nat.zero_div, Nat.sub_zero]
        exact Nat.div_eq_of_lt hm_lt
      | succ j ih =>
        conv_lhs => unfold liftPyramidFn
        simp only [Finsupp.zero_apply, Nat.zero_div, Nat.sub_zero, ih, zero_add]
  -- `eulerPyramidRightInvAux N gC` for `N ≥ 1` acts only at layer `0` (since `eVal 0 = 0`), leaving remainder `0`!
  have hrem0 : pyramidStepRemainder (p := p) hχ ρ k 0 gC = 0 := by
    apply Subtype.ext
    by_contra hne
    obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
    have hlt := pyramidStepRemainder_eVal_lt (p := p) hχ ρ k 0 gC (fun α hα => by
      have hα' : α ∈ (MvPolynomial.monomial (0 : ℕ →₀ ℕ) c).support := by
        rwa [← mvPoly_C_eq_monomial]
      have heq : α = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα')
      rw [heq]; simp [natToIntFinsupp, eVal]) γ hγ
    exact Nat.not_lt_zero _ hlt
  have htop_val : (pyramidLiftTopLayer (p := p) hχ ρ k 0 gC).1 =
      MvPolynomial.monomial (Finsupp.single 0 m)
        (c * (pyramidLiftLeadCoeff (p := p) hχ ρ k 0)⁻¹) := by
    change ∑ α ∈ (MvPolynomial.C c).support, _ = _
    by_cases hc : c = 0
    · subst hc; simp
    · rw [mvPoly_C_eq_monomial, MvPolynomial.support_monomial]
      simp only [hc, ↓reduceIte, Finset.sum_singleton]
      have hev0 : eVal p (natToIntFinsupp 0) = 0 := by simp [natToIntFinsupp, eVal]
      simp only [hev0, ↓reduceIte]
      have hcoeff : gC.1.coeff 0 = c := by simp [gC, MvPolynomial.coeff_C]
      rw [hlift0, hcoeff]
  have hrec : ∀ N : ℕ, 1 ≤ N →
      (eulerPyramidRightInvAux (p := p) hχ ρ k N gC).1 =
        MvPolynomial.monomial (Finsupp.single 0 m)
          (c * (pyramidLiftLeadCoeff (p := p) hχ ρ k 0)⁻¹) := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro _
      cases N with
      | zero =>
        change (pyramidLiftTopLayer (p := p) hχ ρ k 0 gC).1 + 0 = _
        rw [add_zero, htop_val]
      | succ N =>
        -- Layer `N + 1 ≥ 1` has ZERO support in `gC` (since `eVal 0 = 0 ≠ N + 1`)!
        have htop_hi : pyramidLiftTopLayer (p := p) hχ ρ k (N + 1) gC = 0 := by
          apply Subtype.ext
          change ∑ α ∈ (MvPolynomial.C c).support, _ = 0
          by_cases hc : c = 0
          · subst hc; simp
          · simp only [mvPoly_C_eq_monomial, MvPolynomial.support_monomial, hc, ↓reduceIte,
              Finset.sum_singleton]
            have hev0 : eVal p (natToIntFinsupp 0) = 0 := by simp [natToIntFinsupp, eVal]
            simp [hev0]
        have hrem_hi : pyramidStepRemainder (p := p) hχ ρ k (N + 1) gC = gC := by
          apply Subtype.ext
          change gC.1 - eulerPyramidOp p L _ (pyramidLiftTopLayer (p := p) hχ ρ k (N + 1) gC).1 = gC.1
          rw [htop_hi]; simp
        change (pyramidLiftTopLayer (p := p) hχ ρ k (N + 1) gC).1 +
          (eulerPyramidRightInvAux (p := p) hχ ρ k (N + 1)
            (pyramidStepRemainder (p := p) hχ ρ k (N + 1) gC)).1 = _
        rw [htop_hi, hrem_hi]
        simpa using ih (Nat.succ_le_succ (Nat.zero_le N))
  exact hrec (xiBound L ρ k) hxi

/-- **`arXiv:2307.01712`, Proposition `prop:nolog`(c) (Honda's No-Logarithms Theorem via
Characteristic-`0` / Characteristic-`p` Normal Form Comparison)**:
let `L : ShiftZeroDiffOp ℤ` be an integer-coefficient differential operator such that:
1. `L_ℚ := L.map (Int.castRingHom ℚ)` has a regular singularity at `0`,
2. `χ_{L_ℚ}` splits into linear factors over `ℚ`,
3. for all sufficiently large primes `p`, the mod-`p` equation `L_p y = 0` admits `L.order`
   `𝒞`-linearly independent solutions in `t^0 · 𝔽_p((x))` (free of `z`-variables).
Then for EVERY local exponent `ρ ∈ ℚ` of `L_ℚ`, the lifted characteristic-`0` normal-form
solution `f = charZeroNormalFormV L_ℚ ρ (eulerBasisElem L_ℚ ρ ⟨(0, 0), hρ⟩)` is **logarithm-free**:
`(f k).1 ∈ PolyDegLT ℚ 1` for EVERY `k : ℕ` (pure power series `x^ρ ℚ⟦x⟧`)! -/
theorem honda_no_logarithms_of_mod_p_bases (L : ShiftZeroDiffOp ℤ)
    (hreg : (L.map (Int.castRingHom ℚ)).IsRegularSingular)
    (hsplit : (indicialPoly (L.map (Int.castRingHom ℚ))).Splits)
    (hmodp : ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      ∃ y : Fin L.order → EulerPrimClosure (ZMod p),
        (∀ i, epcApplyOp (L.map (Int.castRingHom (ZMod p))) (y i) = 0) ∧
        LinearIndependent (epcConstants (ZMod p)) y ∧
        (∀ i σ k, ∃ c : ZMod p, ((y i).coeff σ).coeff k = algebraMap (ZMod p) (ZField (ZMod p)) c))
    (ρ : ℚ) (hρ : (indicialPoly (L.map (Int.castRingHom ℚ))).IsRoot ρ) :
    let Lℚ := L.map (Int.castRingHom ℚ)
    let hρ_pos : 0 < (indicialPoly Lℚ).rootMultiplicity (ρ + ((0 : ℕ) : ℚ)) := by
      simpa using (Polynomial.rootMultiplicity_pos
        (indicialPoly_ne_zero_of_isRegularSingular hreg)).mpr hρ
    let f := charZeroNormalFormV Lℚ ρ (eulerBasisElem Lℚ ρ ⟨(0, 0), hρ_pos⟩)
    ∀ k : ℕ, (f k).1 ∈ PolyDegLT ℚ 1 := by
  classical
  let Lℚ := L.map (Int.castRingHom ℚ)
  have hχℚ : indicialPoly Lℚ ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have hρ_pos : 0 < (indicialPoly Lℚ).rootMultiplicity (ρ + ((0 : ℕ) : ℚ)) := by
    simpa using (Polynomial.rootMultiplicity_pos hχℚ).mpr hρ
  let seed : CharZeroFSpace Lℚ ρ := eulerBasisElem Lℚ ρ ⟨(0, 0), hρ_pos⟩
  let f : CharZeroFSpace Lℚ ρ := charZeroNormalFormV Lℚ ρ seed
  show ∀ k : ℕ, (f k).1 ∈ PolyDegLT ℚ 1
  by_contra hnot
  push Not at hnot
  let m : ℕ := Nat.find hnot
  have hm_not : (f m).1 ∉ PolyDegLT ℚ 1 := Nat.find_spec hnot
  have hm_min : ∀ ℓ < m, (f ℓ).1 ∈ PolyDegLT ℚ 1 := fun ℓ hℓ => by
    by_contra hn; exact Nat.find_min hnot hℓ hn
  have hnft0 := normal_form_theorem_charZero_formal hχℚ ρ
  -- At `k = 0`, `f 0 = seed 0 = 1 ∈ PolyDegLT ℚ 1`, so `1 ≤ m`!
  have hf0_eq : (f 0).1 = 1 := by
    have hlead := hnft0.2.2.2.2 seed 0 (fun _ hk => absurd hk (Nat.not_lt_zero _))
    simpa [f, seed, eulerBasisElem] using congrArg Subtype.val hlead
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, hf0_eq] at hm_not
    exact hm_not (by
      have h1 := C_mul_X_pow_mem_polyDegLT (1 : ℚ) (show 0 < 1 by omega)
      simpa using h1)
  -- Scalar sequence `a ℓ = (f ℓ).1.coeff 0` for `ℓ < m`, with `(f ℓ).1 = C (a ℓ)`!
  let a : ℕ → ℚ := fun ℓ => (f ℓ).1.coeff 0
  have hf_const : ∀ ℓ < m, (f ℓ).1 = Polynomial.C (a ℓ) := by
    intro ℓ hℓ
    ext r
    cases r with
    | zero => simp [a]
    | succ r =>
      rw [Polynomial.coeff_C]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact hm_min ℓ hℓ (r + 1) (by omega)
  -- For `1 ≤ ℓ ≤ m`, compute `(applyOpOnF Lℚ Lℚ.tail ρ f ℓ).1 = C (cTail ℓ)`!
  let cTail : ℕ → ℚ := fun ℓ =>
    ∑ r ∈ range (ℓ + 1), if r = 0 then 0 else
      ∑ j ∈ range (L.order + 1),
        (-Lℚ.coeff r j) * (fallingPoly ℚ j).eval (ρ + ((ℓ - r : ℕ) : ℚ)) * a (ℓ - r)
  have htail_C : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m →
      (applyOpOnF Lℚ Lℚ.tail ρ f ℓ).1 = Polynomial.C (cTail ℓ) := by
    intro ℓ hℓ1 hℓm
    change ∑ r ∈ range (ℓ + 1), ∑ j ∈ range (L.order + 1),
      Polynomial.C (Lℚ.tail.coeff r j) * logDerivIter (ρ + ((ℓ - r : ℕ) : ℚ)) j (f (ℓ - r)).1 =
      Polynomial.C (cTail ℓ)
    simp only [cTail, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    by_cases hr0 : r = 0
    · simp [ShiftZeroDiffOp.tail, hr0]
    · simp only [ShiftZeroDiffOp.tail, hr0, ↓reduceIte, map_sum]
      have hsub_lt : ℓ - r < m := by have := Finset.mem_range.mp hr; omega
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf_const (ℓ - r) hsub_lt, logDerivIter_eq_sum_hasseDeriv]
      rw [Finset.sum_eq_single 0]
      · simp only [hasseDeriv_zero, Function.iterate_zero_apply, map_mul]
        ring
      · intro l _ hl0
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        rw [Function.iterate_succ_apply, Polynomial.derivative_C,
          iterate_map_zero (f := (Polynomial.derivative : ℚ[X] → ℚ[X])) (map_zero Polynomial.derivative) l', mul_zero]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) hn
  -- Since `f - S₀(T f) = seed` and `seed ℓ = 0` for `ℓ ≥ 1`, `(f ℓ).1 = C (cTail ℓ * diag⁻¹) * X^{mult(ρ + ℓ)}`!
  have hf_step : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m →
      (f ℓ).1 = Polynomial.C (cTail ℓ * (eulerDiagCoeff Lℚ (ρ + (ℓ : ℚ)) 0)⁻¹) *
        Polynomial.X ^ ((indicialPoly Lℚ).rootMultiplicity (ρ + (ℓ : ℚ))) := by
    intro ℓ hℓ1 hℓm
    have huv := congrArg (fun g : CharZeroFSpace Lℚ ρ => (g ℓ).1) (hnft0.1 seed)
    have hseed0 : (seed ℓ).1 = 0 := by simp [seed, eulerBasisElem, show ℓ ≠ 0 by omega]
    have hfeq : (f ℓ).1 = (charZeroRightInv Lℚ ρ (applyOpOnF Lℚ Lℚ.tail ρ f) ℓ).1 := by
      change (f ℓ).1 - (charZeroRightInv Lℚ ρ (applyOpOnF Lℚ Lℚ.tail ρ f) ℓ).1 = (seed ℓ).1 at huv
      rw [hseed0] at huv
      exact sub_eq_zero.mp huv
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    rw [hfeq]
    change eulerPolyRightInvAux Lℚ (ρ + ((ℓ' + 1 : ℕ) : ℚ)) (degBound Lℚ ρ ℓ')
      (applyOpOnF Lℚ Lℚ.tail ρ f (ℓ' + 1)).1 = _
    rw [htail_C (ℓ' + 1) hℓ1 hℓm]
    have hdeg_ge : 1 ≤ degBound Lℚ ρ ℓ' := by
      have h0 : degBound Lℚ ρ 0 ≤ degBound Lℚ ρ ℓ' := degBound_mono Lℚ ρ (Nat.zero_le ℓ')
      have h1 : degBound Lℚ ρ 0 = (indicialPoly Lℚ).rootMultiplicity (ρ + ((0 : ℕ) : ℚ)) := by
        simp [degBound]
      omega
    exact eulerPolyRightInvAux_C hχℚ (ρ + ((ℓ' + 1 : ℕ) : ℚ)) hdeg_ge (cTail (ℓ' + 1))
  -- Deduce: for `1 ≤ ℓ < m`, if `mult(ρ + ℓ) ≥ 1` then `cTail ℓ = 0` and `a ℓ = 0`;
  -- and at `ℓ = m`, `mult(ρ + m) ≥ 1` AND `cTail m ≠ 0`!
  have hres_zero : ∀ ℓ, 1 ≤ ℓ → ℓ < m →
      1 ≤ (indicialPoly Lℚ).rootMultiplicity (ρ + (ℓ : ℚ)) → cTail ℓ = 0 ∧ a ℓ = 0 := by
    intro ℓ hℓ1 hℓm hmult
    have h1 := hf_step ℓ hℓ1 (le_of_lt hℓm)
    have hcoeff := hm_min ℓ hℓm ((indicialPoly Lℚ).rootMultiplicity (ρ + (ℓ : ℚ))) hmult
    rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
    have hdiag_ne : eulerDiagCoeff Lℚ (ρ + (ℓ : ℚ)) 0 ≠ 0 := eulerDiagCoeff_ne_zero hχℚ _ 0
    have hc0 : cTail ℓ = 0 := by
      rcases mul_eq_zero.mp hcoeff with h | h
      · exact h
      · exact absurd (inv_eq_zero.mp h) hdiag_ne
    have ha0 : a ℓ = 0 := by
      simp only [a, h1, hc0, zero_mul, map_zero, zero_mul, Polynomial.coeff_zero]
    exact ⟨hc0, ha0⟩
  have hm_mult_pos : 1 ≤ (indicialPoly Lℚ).rootMultiplicity (ρ + (m : ℚ)) := by
    by_contra hlt
    have hm0 : (indicialPoly Lℚ).rootMultiplicity (ρ + (m : ℚ)) = 0 := by omega
    have h1 := hf_step m hm_pos (le_refl m)
    rw [hm0, pow_zero, mul_one] at h1
    apply hm_not
    rw [h1]
    have hmem := C_mul_X_pow_mem_polyDegLT (cTail m * (eulerDiagCoeff Lℚ (ρ + (m : ℚ)) 0)⁻¹)
      (show 0 < 1 by omega)
    simpa using hmem
  have hcm_ne : cTail m ≠ 0 := by
    intro h0
    have h1 := hf_step m hm_pos (le_refl m)
    rw [h0, zero_mul, map_zero, zero_mul] at h1
    apply hm_not
    rw [h1]
    exact (PolyDegLT ℚ 1).zero_mem
  -- Choose a sufficiently large prime `p` avoiding all denominators, numerators of nonzero values, and root collisions!
  obtain ⟨P₀, hP₀⟩ := hmodp
  let rootsS : Finset ℚ := (indicialPoly Lℚ).roots.toFinset
  let cTopInt : ℤ := L.coeff 0 L.order
  have hcTopInt_ne : cTopInt ≠ 0 := fun hz => hreg (by simp [ShiftZeroDiffOp.map, cTopInt, hz])
  let diffInt : ℚ → ℕ → ℤ := fun r ℓ => r.num * ρ.den - (ρ.num + (ℓ : ℤ) * ρ.den) * r.den
  let B_den : ℕ :=
    ρ.den +
    (range (m + 1)).sup (fun ℓ => (a ℓ).den) +
    (range (m + 1)).sup (fun ℓ => (cTail ℓ).den) +
    rootsS.sup (fun r => r.den)
  let B_num : ℕ :=
    cTopInt.natAbs +
    (cTail m).num.natAbs +
    rootsS.sup (fun r => (range (m + 1)).sup fun ℓ => (diffInt r ℓ).natAbs)
  let B_all : ℕ := max (max P₀ (max L.order m)) (max B_den B_num) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B_all
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_P₀ : P₀ < p := by omega
  have hp_ord : L.order < p := by omega
  have hp_m : m < p := by omega
  -- Reduction map `red : ℚ → ZMod p` defined as `(q.num : ZMod p) * (q.den : ZMod p)⁻¹`,
  -- valid on the subring `GoodDen q := (q.den : ZMod p) ≠ 0`!
  let red : ℚ → ZMod p := fun q => (q.num : ZMod p) * (q.den : ZMod p)⁻¹
  let GoodDen : ℚ → Prop := fun q => (q.den : ZMod p) ≠ 0
  have hden_ne : ∀ q : ℚ, q.den < p → GoodDen q := fun q hq hz => by
    have hdvd : p ∣ q.den := (ZMod.natCast_eq_zero_iff q.den p).mp hz
    have hle := Nat.le_of_dvd q.pos hdvd
    omega
  have hgood_int : ∀ z : ℤ, GoodDen (z : ℚ) := fun z => by
    change ((1 : ℕ) : ZMod p) ≠ 0; simp
  have hgood_nat : ∀ n : ℕ, GoodDen (n : ℚ) := fun n => by
    change ((1 : ℕ) : ZMod p) ≠ 0; simp
  have hred_int : ∀ z : ℤ, red (z : ℚ) = (z : ZMod p) := fun z => by simp [red]
  have hred_nat : ∀ n : ℕ, red (n : ℚ) = (n : ZMod p) := fun n => by simp [red]
  have hred_add : ∀ {q₁ q₂ : ℚ}, GoodDen q₁ → GoodDen q₂ →
      GoodDen (q₁ + q₂) ∧ red (q₁ + q₂) = red q₁ + red q₂ := by
    intro q₁ q₂ hd1 hd2
    have hden_sum : (q₁ + q₂).den ∣ q₁.den * q₂.den := Rat.add_den_dvd q₁ q₂
    have hds_ne : GoodDen (q₁ + q₂) := fun hz => by
      have hdvd : p ∣ q₁.den * q₂.den := dvd_trans ((ZMod.natCast_eq_zero_iff _ p).mp hz) hden_sum
      rcases hp_prime.dvd_mul.mp hdvd with h | h
      · exact hd1 ((ZMod.natCast_eq_zero_iff _ p).mpr h)
      · exact hd2 ((ZMod.natCast_eq_zero_iff _ p).mpr h)
    refine ⟨hds_ne, ?_⟩
    have hcross : (q₁ + q₂).num * ((q₁.den : ℤ) * q₂.den) =
        (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
      have hq : ((q₁ + q₂ : ℚ) : ℚ) = (q₁.num : ℚ) / q₁.den + (q₂.num : ℚ) / q₂.den := by
        rw [Rat.num_div_den, Rat.num_div_den]
      have hq2 : ((q₁ + q₂).num : ℚ) / (q₁ + q₂).den =
          ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den, hq]
        field_simp [Nat.cast_ne_zero.mpr q₁.den_nz, Nat.cast_ne_zero.mpr q₂.den_nz]
        push_cast; ring
      have hmul := (div_eq_div_iff (Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz)
        (Nat.cast_ne_zero.mpr (mul_ne_zero q₁.den_nz q₂.den_nz))).mp hq2
      exact_mod_cast hmul
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hcross
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hcast
    dsimp only [GoodDen] at hds_ne hd1 hd2
    apply mul_right_cancel₀ (mul_ne_zero hds_ne (mul_ne_zero hd1 hd2))
    simp only [red]
    calc ((q₁ + q₂).num : ZMod p) * ((q₁ + q₂).den : ZMod p)⁻¹ *
            (((q₁ + q₂).den : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)))
        = ((q₁ + q₂).num : ZMod p) * (((q₁ + q₂).den : ZMod p)⁻¹ * ((q₁ + q₂).den : ZMod p)) *
            ((q₁.den : ZMod p) * (q₂.den : ZMod p)) := by ring
      _ = ((q₁ + q₂).num : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)) := by
            rw [inv_mul_cancel₀ hds_ne, mul_one]
      _ = ((q₁.num : ZMod p) * (q₂.den : ZMod p) + (q₂.num : ZMod p) * (q₁.den : ZMod p)) *
            ((q₁ + q₂).den : ZMod p) := hcast
      _ = ((q₁.num : ZMod p) * (((q₁.den : ZMod p)⁻¹ * (q₁.den : ZMod p)) * (q₂.den : ZMod p)) +
            (q₂.num : ZMod p) * (((q₂.den : ZMod p)⁻¹ * (q₂.den : ZMod p)) * (q₁.den : ZMod p))) *
            ((q₁ + q₂).den : ZMod p) := by
            rw [inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, one_mul, one_mul]
      _ = ((q₁.num : ZMod p) * (q₁.den : ZMod p)⁻¹ + (q₂.num : ZMod p) * (q₂.den : ZMod p)⁻¹) *
            (((q₁ + q₂).den : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p))) := by ring
  have hred_mul : ∀ {q₁ q₂ : ℚ}, GoodDen q₁ → GoodDen q₂ →
      GoodDen (q₁ * q₂) ∧ red (q₁ * q₂) = red q₁ * red q₂ := by
    intro q₁ q₂ hd1 hd2
    have hden_mul : (q₁ * q₂).den ∣ q₁.den * q₂.den := Rat.mul_den_dvd q₁ q₂
    have hdm_ne : GoodDen (q₁ * q₂) := fun hz => by
      have hdvd : p ∣ q₁.den * q₂.den := dvd_trans ((ZMod.natCast_eq_zero_iff _ p).mp hz) hden_mul
      rcases hp_prime.dvd_mul.mp hdvd with h | h
      · exact hd1 ((ZMod.natCast_eq_zero_iff _ p).mpr h)
      · exact hd2 ((ZMod.natCast_eq_zero_iff _ p).mpr h)
    refine ⟨hdm_ne, ?_⟩
    have hcross : (q₁ * q₂).num * ((q₁.den : ℤ) * q₂.den) =
        (q₁.num * q₂.num) * (q₁ * q₂).den := by
      have hq : ((q₁ * q₂).num : ℚ) / (q₁ * q₂).den =
          ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den]
        conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
        push_cast; ring
      have hmul := (div_eq_div_iff (Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz)
        (Nat.cast_ne_zero.mpr (mul_ne_zero q₁.den_nz q₂.den_nz))).mp hq
      exact_mod_cast hmul
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hcross
    simp only [Int.cast_mul, Int.cast_natCast] at hcast
    dsimp only [GoodDen] at hdm_ne hd1 hd2
    apply mul_right_cancel₀ (mul_ne_zero hdm_ne (mul_ne_zero hd1 hd2))
    simp only [red]
    calc ((q₁ * q₂).num : ZMod p) * ((q₁ * q₂).den : ZMod p)⁻¹ *
            (((q₁ * q₂).den : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)))
        = ((q₁ * q₂).num : ZMod p) * (((q₁ * q₂).den : ZMod p)⁻¹ * ((q₁ * q₂).den : ZMod p)) *
            ((q₁.den : ZMod p) * (q₂.den : ZMod p)) := by ring
      _ = ((q₁ * q₂).num : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)) := by
            rw [inv_mul_cancel₀ hdm_ne, mul_one]
      _ = ((q₁.num : ZMod p) * (q₂.num : ZMod p)) * ((q₁ * q₂).den : ZMod p) := hcast
      _ = ((q₁.num : ZMod p) * ((q₁.den : ZMod p)⁻¹ * (q₁.den : ZMod p))) *
            ((q₂.num : ZMod p) * ((q₂.den : ZMod p)⁻¹ * (q₂.den : ZMod p))) *
            ((q₁ * q₂).den : ZMod p) := by
            rw [inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, mul_one, mul_one]
      _ = ((q₁.num : ZMod p) * (q₁.den : ZMod p)⁻¹ * ((q₂.num : ZMod p) * (q₂.den : ZMod p)⁻¹)) *
            (((q₁ * q₂).den : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p))) := by ring
  have hred_sum : ∀ (s : Finset ℕ) (F : ℕ → ℚ),
      (∀ i ∈ s, GoodDen (F i)) →
      GoodDen (∑ i ∈ s, F i) ∧ red (∑ i ∈ s, F i) = ∑ i ∈ s, red (F i) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp [GoodDen, red]
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have h1 := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have h2 := hred_add (hF x (Finset.mem_insert_self x t)) h1.1
      exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
  have hred_pow : ∀ {q : ℚ}, GoodDen q → ∀ k : ℕ, GoodDen (q ^ k) ∧ red (q ^ k) = (red q) ^ k := by
    intro q hq k
    induction k with
    | zero => simp [GoodDen, red]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have h1 := hred_mul ih.1 hq
      exact ⟨h1.1, h1.2.trans (by rw [ih.2])⟩
  have hred_eval_int : ∀ (P : ℤ[X]) {q : ℚ}, GoodDen q →
      GoodDen ((P.map (Int.castRingHom ℚ)).eval q) ∧
      red ((P.map (Int.castRingHom ℚ)).eval q) = (P.map (Int.castRingHom (ZMod p))).eval (red q) := by
    intro P q hq
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [Polynomial.map_add, Polynomial.eval_add]
      have h := hred_add ih₁.1 ih₂.1
      exact ⟨h.1, h.2.trans (by rw [ih₁.2, ih₂.2])⟩
    | monomial n c =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom]
      have hpow := hred_pow hq n
      have hmul := hred_mul (hgood_int c) hpow.1
      exact ⟨hmul.1, hmul.2.trans (by rw [hred_int, hpow.2])⟩
  have hred_ne_zero : ∀ {q : ℚ}, q ≠ 0 → q.num.natAbs < p → q.den < p → red q ≠ 0 := by
    intro q hq hnum hden hz
    have hd_ne := hden_ne q hden
    have hn0 : (q.num : ZMod p) = 0 := by
      have h1 := congrArg (· * (q.den : ZMod p)) hz
      dsimp only [red] at h1
      rw [mul_assoc, inv_mul_cancel₀ hd_ne, mul_one, zero_mul] at h1
      exact h1
    have hdvd : p ∣ q.num.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn0)
    have hpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
    have := Nat.le_of_dvd hpos hdvd
    omega
  -- Reduce `L` modulo `p` and compare `χ_{L_p}` with the split factorization of `χ_{L_ℚ}`!
  let Lp := L.map (Int.castRingHom (ZMod p))
  have hreg_p : Lp.IsRegularSingular := by
    change (cTopInt : ZMod p) ≠ 0
    intro hz
    have hdvd : p ∣ cTopInt.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hcTopInt_ne) hdvd
    have hlt : cTopInt.natAbs < p := by omega
    omega
  have hχp_ne : indicialPoly Lp ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg_p
  -- Express `χ_{L_ℚ} = C (cTopInt : ℚ) * ∏ r ∈ (χ_{L_ℚ}).roots, (X - C r)` and reduce mod `p`!
  have hχℚ_fact : indicialPoly Lℚ =
      Polynomial.C (cTopInt : ℚ) * ((indicialPoly Lℚ).roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h1 := hsplit.eq_prod_roots
    have hlc : (indicialPoly Lℚ).leadingCoeff = (cTopInt : ℚ) := by
      rw [Polynomial.leadingCoeff, natDegree_indicialPoly_of_isRegularSingular hreg,
        coeff_indicialPoly_order]
      rfl
    rwa [hlc] at h1
  have hχp_fact : indicialPoly Lp =
      Polynomial.C (cTopInt : ZMod p) * ((indicialPoly Lℚ).roots.map fun r => Polynomial.X - Polynomial.C (red r)).prod := by
    let D_roots : ℕ := ((indicialPoly Lℚ).roots.map fun r => r.den).prod
    have hD_ne : (D_roots : ZMod p) ≠ 0 := by
      have hprod : ∀ s : Multiset ℚ, (∀ r ∈ s, r ∈ rootsS) → ((s.map Rat.den).prod : ZMod p) ≠ 0 := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul]
          have hr_den : r.den < p := by
            have hle : r.den ≤ rootsS.sup (fun r => r.den) := Finset.le_sup (hs r (Multiset.mem_cons_self r t))
            omega
          exact mul_ne_zero (hden_ne r hr_den) (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      exact hprod _ fun r hr => Multiset.mem_toFinset.mpr hr
    have hpoly_int : Polynomial.C (D_roots : ℤ) * indicialPoly L =
        Polynomial.C cTopInt * ((indicialPoly Lℚ).roots.map fun r =>
          Polynomial.C (r.den : ℤ) * Polynomial.X - Polynomial.C r.num).prod := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        ← indicialPoly_map, Polynomial.map_multiset_prod, Multiset.map_map]
      have hmap_lin : ((indicialPoly Lℚ).roots.map (Polynomial.map (Int.castRingHom ℚ) ∘ fun r =>
            Polynomial.C (r.den : ℤ) * Polynomial.X - Polynomial.C r.num)) =
          ((indicialPoly Lℚ).roots.map fun r =>
            Polynomial.C (r.den : ℚ) * Polynomial.X - Polynomial.C (r.num : ℚ)) :=
        Multiset.map_congr rfl fun r _ => by
          simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X]
      rw [hmap_lin]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      change Polynomial.C (D_roots : ℚ) * indicialPoly Lℚ = _
      conv_lhs => rw [hχℚ_fact]
      rw [← mul_assoc, mul_comm (Polynomial.C (D_roots : ℚ)), mul_assoc]
      congr 1
      have hprod_mul : ∀ s : Multiset ℚ,
          Polynomial.C ((s.map Rat.den).prod : ℚ) * (s.map fun r => Polynomial.X - Polynomial.C r).prod =
          (s.map fun r => Polynomial.C (r.den : ℚ) * Polynomial.X - Polynomial.C (r.num : ℚ)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul, map_mul]
          calc Polynomial.C (r.den : ℚ) * Polynomial.C ((t.map Rat.den).prod : ℚ) *
                ((Polynomial.X - Polynomial.C r) * (t.map fun x => Polynomial.X - Polynomial.C x).prod)
              = (Polynomial.C (r.den : ℚ) * (Polynomial.X - Polynomial.C r)) *
                  (Polynomial.C ((t.map Rat.den).prod : ℚ) * (t.map fun x => Polynomial.X - Polynomial.C x).prod) := by ring
            _ = (Polynomial.C (r.den : ℚ) * Polynomial.X - Polynomial.C (r.num : ℚ)) * _ := by
                rw [ih]; congr 1
                rw [mul_sub, ← map_mul, mul_comm (r.den : ℚ) r, Rat.mul_den_eq_num]
      exact hprod_mul _
    have hpoly_mod := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hpoly_int
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      ← indicialPoly_map, Polynomial.map_multiset_prod, Multiset.map_map] at hpoly_mod
    have hprod_red : ∀ s : Multiset ℚ, (∀ r ∈ s, r ∈ rootsS) →
        (s.map (Polynomial.map (Int.castRingHom (ZMod p)) ∘ fun r =>
          Polynomial.C (r.den : ℤ) * Polynomial.X - Polynomial.C r.num)).prod =
        Polynomial.C ((s.map Rat.den).prod : ZMod p) *
          (s.map fun r => Polynomial.X - Polynomial.C (red r)).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul, map_mul,
          ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)]
        have hr_den : r.den < p := by
          have hle : r.den ≤ rootsS.sup (fun r => r.den) := Finset.le_sup (hs r (Multiset.mem_cons_self r t))
          omega
        have hhd := hden_ne r hr_den
        have hlin : (Polynomial.C (r.den : ℤ) * Polynomial.X - Polynomial.C r.num).map (Int.castRingHom (ZMod p)) =
            Polynomial.C (r.den : ZMod p) * (Polynomial.X - Polynomial.C (red r)) := by
          simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Int.coe_castRingHom, Int.cast_natCast, mul_sub, ← map_mul, red]
          congr 2
          rw [← div_eq_mul_inv, mul_div_cancel₀ _ hhd]
        rw [Function.comp_apply, hlin]; ring
    rw [hprod_red _ fun r hr => Multiset.mem_toFinset.mpr hr] at hpoly_mod
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hpoly_mod
    have hC_ne : (Polynomial.C (D_roots : ZMod p) : (ZMod p)[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hD_ne
    apply mul_left_cancel₀ hC_ne
    change Polynomial.C (D_roots : ZMod p) * indicialPoly Lp =
      Polynomial.C (D_roots : ZMod p) * (Polynomial.C (cTopInt : ZMod p) * _)
    rw [hpoly_mod]
    simp only [D_roots]; ring
  have hsplit_p : (indicialPoly Lp).Splits := by
    rw [hχp_fact]
    refine Polynomial.Splits.mul (Polynomial.Splits.C _) ?_
    have hprod_splits : ∀ s : Multiset ℚ, (s.map fun r => Polynomial.X - Polynomial.C (red r)).prod.Splits := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) ih
    exact hprod_splits _
  -- Exact root multiplicity match for every `ℓ ≤ m`: `mult(χ_{L_p}, red ρ + ℓ) = mult(χ_{L_ℚ}, ρ + ℓ)`!
  have hρ_den : ρ.den < p := by omega
  have hρ_good : GoodDen ρ := hden_ne ρ hρ_den
  have hmult_eq : ∀ ℓ ≤ m,
      (indicialPoly Lp).rootMultiplicity (red ρ + (ℓ : ZMod p)) =
        (indicialPoly Lℚ).rootMultiplicity (ρ + (ℓ : ℚ)) := by
    intro ℓ hℓ
    have hcTop_p : (cTopInt : ZMod p) ≠ 0 := hreg_p
    have hroots_p : (indicialPoly Lp).roots = (indicialPoly Lℚ).roots.map red := by
      rw [hχp_fact, Polynomial.roots_C_mul _ hcTop_p]
      have hprod_roots : ∀ s : Multiset ℚ,
          (s.map fun r => Polynomial.X - Polynomial.C (red r)).prod.roots = s.map red := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons]
          have hne_prod : (t.map fun r => Polynomial.X - Polynomial.C (red r)).prod ≠ 0 := by
            clear ih
            induction t using Multiset.induction_on with
            | empty => simp
            | cons a s ihs =>
              rw [Multiset.map_cons, Multiset.prod_cons]
              exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) ihs
          rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hne_prod),
            Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]
      exact hprod_roots _
    rw [← Polynomial.count_roots, ← Polynomial.count_roots, hroots_p, Multiset.count_map]
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    refine Multiset.filter_congr fun r hr => ?_
    have hr_in : r ∈ rootsS := Multiset.mem_toFinset.mpr hr
    constructor
    · intro hred_eq
      by_contra hne
      have hr_den : r.den < p := by
        have := Finset.le_sup (f := fun r => r.den) hr_in; omega
      have hdiff_ne : diffInt r ℓ ≠ 0 := by
        intro hz
        apply hne
        have hq : (r.num : ℚ) * (ρ.den : ℚ) = ((ρ.num : ℚ) + (ℓ : ℚ) * (ρ.den : ℚ)) * (r.den : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) hz
          simp only [diffInt, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
            Int.cast_zero] at this
          linarith
        have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hρd : (ρ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ρ.den_nz
        rw [← Rat.num_div_den r, ← Rat.num_div_den ρ]
        field_simp [hrd, hρd]
        linarith
      have hdiff_abs : (diffInt r ℓ).natAbs < p := by
        have h1 : (diffInt r ℓ).natAbs ≤ (range (m + 1)).sup fun ℓ' => (diffInt r ℓ').natAbs :=
          Finset.le_sup (f := fun ℓ' => (diffInt r ℓ').natAbs) (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ))
        have h2 := Finset.le_sup (f := fun r' => (range (m + 1)).sup fun ℓ' => (diffInt r' ℓ').natAbs) hr_in
        omega
      have hdiff_mod_ne : (diffInt r ℓ : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ (diffInt r ℓ).natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) hdvd
        omega
      apply hdiff_mod_ne
      have hrd : (r.den : ZMod p) ≠ 0 := hden_ne r hr_den
      have hρd : (ρ.den : ZMod p) ≠ 0 := hρ_good
      have hmul := congrArg (· * ((r.den : ZMod p) * (ρ.den : ZMod p))) hred_eq
      simp only [red] at hmul
      have hlhs : ((r.num : ZMod p) * (r.den : ZMod p)⁻¹) * ((r.den : ZMod p) * (ρ.den : ZMod p)) =
          (r.num : ZMod p) * (ρ.den : ZMod p) := by
        calc _ = (r.num : ZMod p) * ((r.den : ZMod p)⁻¹ * (r.den : ZMod p)) * (ρ.den : ZMod p) := by ring
          _ = (r.num : ZMod p) * (ρ.den : ZMod p) := by rw [inv_mul_cancel₀ hrd, mul_one]
      have hrhs : ((ρ.num : ZMod p) * (ρ.den : ZMod p)⁻¹ + (ℓ : ZMod p)) * ((r.den : ZMod p) * (ρ.den : ZMod p)) =
          ((ρ.num : ZMod p) + (ℓ : ZMod p) * (ρ.den : ZMod p)) * (r.den : ZMod p) := by
        calc _ = (ρ.num : ZMod p) * ((ρ.den : ZMod p)⁻¹ * (ρ.den : ZMod p)) * (r.den : ZMod p) +
                  (ℓ : ZMod p) * (ρ.den : ZMod p) * (r.den : ZMod p) := by ring
          _ = ((ρ.num : ZMod p) + (ℓ : ZMod p) * (ρ.den : ZMod p)) * (r.den : ZMod p) := by
                rw [inv_mul_cancel₀ hρd]; ring
      rw [hlhs, hrhs] at hmul
      simp only [diffInt, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
      exact sub_eq_zero.mpr hmul.symm
    · intro hreq
      rw [← hreq, (hred_add hρ_good (hgood_nat ℓ)).2, hred_nat]
  -- Construct the char-`p` Fuchs solution `g` at exponent `red ρ`!
  have hρp_pos : 0 < (indicialPoly Lp).rootMultiplicity (red ρ) := by
    have h0 := hmult_eq 0 (Nat.zero_le m)
    simp only [Nat.cast_zero, add_zero] at h0
    rw [h0]
    simpa using hρ_pos
  let q₀ : CharPEulerIdx Lp := ⟨(red ρ, 0), hρp_pos⟩
  let gF : CharPFSpace (ZMod p) p Lp (red ρ) :=
    charPNormalFormV (p := p) hχp_ne (red ρ) (charPBasisSeed p Lp q₀)
  let g : EulerPrimClosure (ZMod p) := fuchsBasisCharP p hχp_ne q₀
  have hg_sol : epcApplyOp Lp g = 0 := fuchsBasisCharP_is_solution p hχp_ne q₀
  -- Step 1: By strong induction on `ℓ < m`, `(gF ℓ).1 = MvPolynomial.C (red (a ℓ))`!
  have hgF_match : ∀ ℓ < m, (gF ℓ).1 = MvPolynomial.C (red (a ℓ)) := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | h ℓ ih =>
      intro hℓm
      cases ℓ with
      | zero =>
        have hlead := (normal_form_theorem_charP (p := p) hχp_ne (red ρ)).2.2.2.2.1
          (charPBasisSeed p Lp q₀) 0 (fun _ hk => absurd hk (Nat.not_lt_zero _))
        have hg0 : (gF 0).1 = 1 := by
          have h1 := congrArg Subtype.val hlead
          have hst : starIdxNat p 0 = 0 := by
            ext j; rw [starIdxNat_apply hp_prime.one_lt]; simp
          simpa [gF, charPBasisSeed, q₀, hst] using h1
        have ha0 : a 0 = 1 := by simp [a, hf0_eq]
        rw [hg0, ha0, show red 1 = 1 by simpa using hred_int 1, map_one]
      | succ k =>
        have hk1_le : k + 1 ≤ m := le_of_lt hℓm
        -- Compute `(charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF (k + 1)).1 = MvPolynomial.C (red (cTail (k + 1)))`!
        have htail_p : (charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF (k + 1)).1 =
            MvPolynomial.C (red (cTail (k + 1))) := by
          change ∑ r ∈ range (k + 2), ∑ j ∈ range (L.order + 1),
            (Lp.tail.coeff r j) • ∑ l ∈ range (j + 1),
              ((hasseDeriv l (fallingPoly (ZMod p) j)).eval (red ρ + ((k + 1 - r : ℕ) : ZMod p))) •
                (zPolyPyrDeriv p : ZPoly (ZMod p) → ZPoly (ZMod p))^[l] (gF (k + 1 - r)).1 = _
          -- Show `red (cTail (k + 1))` equals the corresponding sum in `ZMod p`!
          have hct_red : red (cTail (k + 1)) =
              ∑ r ∈ range (k + 2), if r = 0 then 0 else
                ∑ j ∈ range (L.order + 1),
                  (-Lp.coeff r j) * (fallingPoly (ZMod p) j).eval (red ρ + ((k + 1 - r : ℕ) : ZMod p)) *
                    red (a (k + 1 - r)) := by
            have hgood_r : ∀ r ∈ range (k + 2), GoodDen (if r = 0 then (0 : ℚ) else
                ∑ j ∈ range (L.order + 1),
                  (-Lℚ.coeff r j) * (fallingPoly ℚ j).eval (ρ + ((k + 1 - r : ℕ) : ℚ)) * a (k + 1 - r)) := by
              intro r hr
              split_ifs with hr0
              · exact hgood_int 0
              · refine (hred_sum (range (L.order + 1)) _ fun j _ => ?_).1
                have ha_good : GoodDen (a (k + 1 - r)) := hden_ne _ (by
                  have h1 : (a (k + 1 - r)).den ≤ (range (m + 1)).sup fun ℓ' => (a ℓ').den :=
                    Finset.le_sup (f := fun ℓ' => (a ℓ').den)
                      (Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
                  omega)
                have hfev := hred_eval_int (fallingPoly ℤ j) (hred_add hρ_good (hgood_nat (k + 1 - r))).1
                rw [fallingPoly_map] at hfev
                exact (hred_mul (hred_mul (hgood_int (-L.coeff r j)) hfev.1).1 ha_good).1
            rw [(hred_sum (range (k + 2)) _ hgood_r).2]
            refine Finset.sum_congr rfl fun r hr => ?_
            by_cases hr0 : r = 0
            · simp [hr0, red]
            · simp only [hr0, ↓reduceIte]
              have ha_good : GoodDen (a (k + 1 - r)) := hden_ne _ (by
                have h1 : (a (k + 1 - r)).den ≤ (range (m + 1)).sup fun ℓ' => (a ℓ').den :=
                  Finset.le_sup (f := fun ℓ' => (a ℓ').den)
                    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
                omega)
              have hgood_j : ∀ j ∈ range (L.order + 1), GoodDen
                  ((-Lℚ.coeff r j) * (fallingPoly ℚ j).eval (ρ + ((k + 1 - r : ℕ) : ℚ)) * a (k + 1 - r)) := by
                intro j _
                have hfev := hred_eval_int (fallingPoly ℤ j) (hred_add hρ_good (hgood_nat (k + 1 - r))).1
                rw [fallingPoly_map] at hfev
                exact (hred_mul (hred_mul (hgood_int (-L.coeff r j)) hfev.1).1 ha_good).1
              rw [(hred_sum (range (L.order + 1)) _ hgood_j).2]
              refine Finset.sum_congr rfl fun j _ => ?_
              have harg := hred_add hρ_good (hgood_nat (k + 1 - r))
              have hfev := hred_eval_int (fallingPoly ℤ j) harg.1
              rw [fallingPoly_map, fallingPoly_map, harg.2, hred_nat] at hfev
              have hm1 := hred_mul (hgood_int (-L.coeff r j)) hfev.1
              have hm2 := hred_mul hm1.1 ha_good
              have hcoeff_eq : -Lℚ.coeff r j = ((-L.coeff r j : ℤ) : ℚ) := by
                simp [Lℚ, ShiftZeroDiffOp.map]
              rw [hcoeff_eq, hm2.2, hm1.2, hfev.2, hred_int, Int.cast_neg]
              rfl
          rw [hct_red, map_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          by_cases hr0 : r = 0
          · simp [ShiftZeroDiffOp.tail, hr0]
          · simp only [ShiftZeroDiffOp.tail, hr0, ↓reduceIte, map_sum]
            have hsub_lt : k + 1 - r < k + 1 := by have := Finset.mem_range.mp hr; omega
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ih (k + 1 - r) hsub_lt (lt_trans hsub_lt hℓm)]
            rw [Finset.sum_eq_single 0]
            · simp only [hasseDeriv_zero, Function.iterate_zero_apply, Algebra.smul_def,
                MvPolynomial.algebraMap_eq, map_mul]
              ring
            · intro l _ hl0
              obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
              have hderivC : zPolyPyrDeriv p (MvPolynomial.C (red (a (k + 1 - r)))) = 0 := by
                rw [mvPoly_C_eq_monomial, zPolyPyrDeriv_monomial]; simp
              rw [Function.iterate_succ_apply, hderivC,
                iterate_map_zero (f := (zPolyPyrDeriv p : ZPoly (ZMod p) → ZPoly (ZMod p)))
                  (map_zero (zPolyPyrDeriv p)) l',
                smul_zero]
            · intro hn; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) hn
        -- Use `gF - S_p(T_p gF) = seed` at degree `k + 1`!
        have huv_p := congrArg (fun w : CharPFSpace (ZMod p) p Lp (red ρ) => (w (k + 1)).1)
          ((normal_form_theorem_charP (p := p) hχp_ne (red ρ)).1 (charPBasisSeed p Lp q₀))
        have hseed0 : (charPBasisSeed p Lp q₀ (k + 1)).1 = 0 := by simp [charPBasisSeed]
        have hgF_eq : (gF (k + 1)).1 =
            (eulerPyramidRightInv (p := p) hχp_ne (red ρ) k
              (projPyramidPrev p Lp (red ρ) k (charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF (k + 1)))).1 := by
          change (gF (k + 1)).1 - _ = (charPBasisSeed p Lp q₀ (k + 1)).1 at huv_p
          rw [hseed0] at huv_p
          exact sub_eq_zero.mp huv_p
        have hxi_ge : 1 ≤ xiBound Lp (red ρ) k := by
          have h1 := xiBound_mono Lp (red ρ) (Nat.zero_le k)
          rw [xiBound_zero] at h1; omega
        have hproj_eq : projPyramidPrev p Lp (red ρ) k
            (charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF (k + 1)) =
            ⟨MvPolynomial.C (red (cTail (k + 1))), by
              rw [mvPoly_C_eq_monomial]
              exact monomial_mem_pyramidPoly ⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩ _⟩ := by
          apply Subtype.ext
          rw [projPyramidPrev_eq_self _ (charPApplyOp_tail_mem_prev hp_prime.pos Lp (red ρ) gF k), htail_p]
        rw [hgF_eq, hproj_eq]
        -- Case split on whether `mult(χ_{L_ℚ}, ρ + k + 1) = 0` or `≥ 1`!
        by_cases hm0 : (indicialPoly Lℚ).rootMultiplicity (ρ + ((k + 1 : ℕ) : ℚ)) = 0
        · have hmp0 : (indicialPoly Lp).rootMultiplicity (red ρ + ((k + 1 : ℕ) : ZMod p)) = 0 := by
            rw [hmult_eq (k + 1) hk1_le, hm0]
          have hright := eulerPyramidRightInv_C (p := p) hχp_ne (red ρ) k hxi_ge
            (by rw [hmp0]; exact hp_prime.pos) (red (cTail (k + 1)))
          rw [hright, hmp0, Finsupp.single_zero, ← mvPoly_C_eq_monomial]
          congr 1
          -- Show `pyramidLiftLeadCoeff ... 0 = (indicialPoly Lp).eval (red ρ + (k + 1))`!
          have hlead_eq : pyramidLiftLeadCoeff (p := p) hχp_ne (red ρ) k 0 =
              (indicialPoly Lp).eval (red ρ + ((k + 1 : ℕ) : ZMod p)) := by
            have hspec := pyramidLiftLeadCoeff_spec (p := p) hχp_ne (red ρ) k
              (⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩ : InPyramidSet p Lp (red ρ) k 0)
            obtain ⟨_, R, _, hR_lt, hEq⟩ := hspec
            have hR0 : R = 0 := by
              by_contra hne
              obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
              have hlt := hR_lt γ hγ
              simp [natToIntFinsupp, eVal] at hlt
            have hlift0 : liftPyramid p 0 ((indicialPoly Lp).rootMultiplicity (red ρ + ((k + 1 : ℕ) : ZMod p))) = 0 := by
              rw [hmp0]; ext j; rw [liftPyramid_apply hp_prime.one_lt (isPyramid_zero p)]
              induction j with
              | zero => simp [liftPyramidFn]
              | succ j ih => simp [liftPyramidFn, ih]
            rw [hlift0, hR0, add_zero] at hEq
            have hlhs : eulerPyramidOp p Lp (red ρ + ((k + 1 : ℕ) : ZMod p)) (MvPolynomial.monomial 0 1) =
                MvPolynomial.monomial 0 ((indicialPoly Lp).eval (red ρ + ((k + 1 : ℕ) : ZMod p))) := by
              simp only [eulerPyramidOp, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Finset.sum_eq_single 0]
              · simp only [Function.iterate_zero, id_eq, hasseDeriv_zero,
                  MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
              · intro l _ hl0
                obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
                have hd0 : zPolyPyrDeriv p (MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1 : ZMod p)) = 0 := by
                  rw [zPolyPyrDeriv_monomial]; simp
                rw [Function.iterate_succ_apply, hd0,
                  iterate_map_zero (f := (zPolyPyrDeriv p : ZPoly (ZMod p) → ZPoly (ZMod p)))
                    (map_zero (zPolyPyrDeriv p)) l',
                  smul_zero]
              · intro hn; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hn
            have hc := congrArg (fun P : ZPoly (ZMod p) => P.coeff 0) (hlhs.symm.trans hEq)
            simpa [MvPolynomial.coeff_monomial] using hc.symm
          rw [hlead_eq]
          -- Meanwhile in char `0`, `a (k + 1) * χ_{L_ℚ}(ρ + k + 1) = cTail (k + 1)`!
          have ha_rel : a (k + 1) * (indicialPoly Lℚ).eval (ρ + ((k + 1 : ℕ) : ℚ)) = cTail (k + 1) := by
            have h1 := hf_step (k + 1) (Nat.succ_pos k) hk1_le
            rw [hm0, pow_zero, mul_one] at h1
            have ha_eq : a (k + 1) = cTail (k + 1) * ((indicialPoly Lℚ).eval (ρ + ((k + 1 : ℕ) : ℚ)))⁻¹ := by
              simp only [a, h1, Polynomial.coeff_C_zero, eulerDiagCoeff, hm0, hasseDeriv_zero,
                Nat.descFactorial_zero, Nat.cast_one, mul_one]
            have hχ_ne : (indicialPoly Lℚ).eval (ρ + ((k + 1 : ℕ) : ℚ)) ≠ 0 :=
              fun hz => absurd ((Polynomial.rootMultiplicity_pos hχℚ).mpr hz) (by omega)
            rw [ha_eq, mul_assoc, inv_mul_cancel₀ hχ_ne, mul_one]
          have harg := hred_add hρ_good (hgood_nat (k + 1))
          have hχev := hred_eval_int (indicialPoly L) harg.1
          rw [← indicialPoly_map, ← indicialPoly_map, harg.2, hred_nat] at hχev
          have ha_good : GoodDen (a (k + 1)) := hden_ne _ (by
            have h1 : (a (k + 1)).den ≤ (range (m + 1)).sup fun ℓ' => (a ℓ').den :=
              Finset.le_sup (f := fun ℓ' => (a ℓ').den) (Finset.mem_range.mpr (by omega))
            omega)
          have hprod_red := hred_mul ha_good hχev.1
          have hred_rel : red (a (k + 1)) * (indicialPoly Lp).eval (red ρ + ((k + 1 : ℕ) : ZMod p)) =
              red (cTail (k + 1)) := by
            rw [← ha_rel, hprod_red.2, hχev.2]
          have hχp_ev_ne : (indicialPoly Lp).eval (red ρ + ((k + 1 : ℕ) : ZMod p)) ≠ 0 :=
            fun hz => absurd ((Polynomial.rootMultiplicity_pos hχp_ne).mpr hz) (by omega)
          rw [← hred_rel, mul_assoc, mul_inv_cancel₀ hχp_ev_ne, mul_one]
        · have hge1 : 1 ≤ (indicialPoly Lℚ).rootMultiplicity (ρ + ((k + 1 : ℕ) : ℚ)) := by omega
          have ⟨hc0, ha0⟩ := hres_zero (k + 1) (Nat.succ_pos k) hℓm hge1
          have hrc0 : red (cTail (k + 1)) = 0 := by rw [hc0]; simpa using hred_int 0
          have hra0 : red (a (k + 1)) = 0 := by rw [ha0]; simpa using hred_int 0
          have hg0 : (⟨MvPolynomial.C (red (cTail (k + 1))), by
              rw [mvPoly_C_eq_monomial]
              exact monomial_mem_pyramidPoly ⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩ _⟩ :
              PyramidPoly (ZMod p) p Lp (red ρ) k) = 0 := by
            apply Subtype.ext; simp [hrc0]
          rw [hg0, map_zero, hra0, map_zero]; rfl
  -- Step 2: At `ℓ = m`, `(gF m).1 = monomial (single 0 d_p) u` with `1 ≤ d_p < p` and `u ≠ 0`!
  obtain ⟨m', hm'_eq⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  have htail_m : (charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF m).1 = MvPolynomial.C (red (cTail m)) := by
    change ∑ r ∈ range (m + 1), ∑ j ∈ range (L.order + 1),
      (Lp.tail.coeff r j) • ∑ l ∈ range (j + 1),
        ((hasseDeriv l (fallingPoly (ZMod p) j)).eval (red ρ + ((m - r : ℕ) : ZMod p))) •
          (zPolyPyrDeriv p : ZPoly (ZMod p) → ZPoly (ZMod p))^[l] (gF (m - r)).1 = _
    have hct_red : red (cTail m) =
        ∑ r ∈ range (m + 1), if r = 0 then 0 else
          ∑ j ∈ range (L.order + 1),
            (-Lp.coeff r j) * (fallingPoly (ZMod p) j).eval (red ρ + ((m - r : ℕ) : ZMod p)) *
              red (a (m - r)) := by
      have hgood_r : ∀ r ∈ range (m + 1), GoodDen (if r = 0 then (0 : ℚ) else
          ∑ j ∈ range (L.order + 1),
            (-Lℚ.coeff r j) * (fallingPoly ℚ j).eval (ρ + ((m - r : ℕ) : ℚ)) * a (m - r)) := by
        intro r hr
        split_ifs with hr0
        · exact hgood_int 0
        · refine (hred_sum (range (L.order + 1)) _ fun j _ => ?_).1
          have ha_good : GoodDen (a (m - r)) := hden_ne _ (by
            have h1 : (a (m - r)).den ≤ (range (m + 1)).sup fun ℓ' => (a ℓ').den :=
              Finset.le_sup (f := fun ℓ' => (a ℓ').den) (Finset.mem_range.mpr (by omega))
            omega)
          have hfev := hred_eval_int (fallingPoly ℤ j) (hred_add hρ_good (hgood_nat (m - r))).1
          rw [fallingPoly_map] at hfev
          exact (hred_mul (hred_mul (hgood_int (-L.coeff r j)) hfev.1).1 ha_good).1
      rw [(hred_sum (range (m + 1)) _ hgood_r).2]
      refine Finset.sum_congr rfl fun r hr => ?_
      by_cases hr0 : r = 0
      · simp [hr0, red]
      · simp only [hr0, ↓reduceIte]
        have ha_good : GoodDen (a (m - r)) := hden_ne _ (by
          have h1 : (a (m - r)).den ≤ (range (m + 1)).sup fun ℓ' => (a ℓ').den :=
            Finset.le_sup (f := fun ℓ' => (a ℓ').den) (Finset.mem_range.mpr (by omega))
          omega)
        have hgood_j : ∀ j ∈ range (L.order + 1), GoodDen
            ((-Lℚ.coeff r j) * (fallingPoly ℚ j).eval (ρ + ((m - r : ℕ) : ℚ)) * a (m - r)) := by
          intro j _
          have hfev := hred_eval_int (fallingPoly ℤ j) (hred_add hρ_good (hgood_nat (m - r))).1
          rw [fallingPoly_map] at hfev
          exact (hred_mul (hred_mul (hgood_int (-L.coeff r j)) hfev.1).1 ha_good).1
        rw [(hred_sum (range (L.order + 1)) _ hgood_j).2]
        refine Finset.sum_congr rfl fun j _ => ?_
        have harg := hred_add hρ_good (hgood_nat (m - r))
        have hfev := hred_eval_int (fallingPoly ℤ j) harg.1
        rw [fallingPoly_map, fallingPoly_map, harg.2, hred_nat] at hfev
        have hm1 := hred_mul (hgood_int (-L.coeff r j)) hfev.1
        have hm2 := hred_mul hm1.1 ha_good
        have hcoeff_eq : -Lℚ.coeff r j = ((-L.coeff r j : ℤ) : ℚ) := by
          simp [Lℚ, ShiftZeroDiffOp.map]
        rw [hcoeff_eq, hm2.2, hm1.2, hfev.2, hred_int, Int.cast_neg]
        rfl
    rw [hct_red, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    by_cases hr0 : r = 0
    · simp [ShiftZeroDiffOp.tail, hr0]
    · simp only [ShiftZeroDiffOp.tail, hr0, ↓reduceIte, map_sum]
      have hsub_lt : m - r < m := by have := Finset.mem_range.mp hr; omega
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgF_match (m - r) hsub_lt, Finset.sum_eq_single 0]
      · simp only [hasseDeriv_zero, Function.iterate_zero_apply, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, map_mul]
        ring
      · intro l _ hl0
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        have hderivC : zPolyPyrDeriv p (MvPolynomial.C (red (a (m - r)))) = 0 := by
          rw [mvPoly_C_eq_monomial, zPolyPyrDeriv_monomial]; simp
        rw [Function.iterate_succ_apply, hderivC,
          iterate_map_zero (f := (zPolyPyrDeriv p : ZPoly (ZMod p) → ZPoly (ZMod p)))
            (map_zero (zPolyPyrDeriv p)) l',
          smul_zero]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) hn
  have huv_pm := congrArg (fun w : CharPFSpace (ZMod p) p Lp (red ρ) => (w (m' + 1)).1)
    ((normal_form_theorem_charP (p := p) hχp_ne (red ρ)).1 (charPBasisSeed p Lp q₀))
  have hseed_m : (charPBasisSeed p Lp q₀ (m' + 1)).1 = 0 := by simp [charPBasisSeed]
  have hgF_m : (gF (m' + 1)).1 =
      (eulerPyramidRightInv (p := p) hχp_ne (red ρ) m'
        (projPyramidPrev p Lp (red ρ) m' (charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF (m' + 1)))).1 := by
    change (gF (m' + 1)).1 - _ = (charPBasisSeed p Lp q₀ (m' + 1)).1 at huv_pm
    rw [hseed_m] at huv_pm
    exact sub_eq_zero.mp huv_pm
  have hxi_m' : 1 ≤ xiBound Lp (red ρ) m' := by
    have h1 := xiBound_mono Lp (red ρ) (Nat.zero_le m')
    rw [xiBound_zero] at h1; omega
  have hdm_eq : (indicialPoly Lp).rootMultiplicity (red ρ + ((m' + 1 : ℕ) : ZMod p)) =
      (indicialPoly Lℚ).rootMultiplicity (ρ + (m : ℚ)) := by
    rw [← hm'_eq]; exact hmult_eq m (le_refl m)
  have hdm_ge : 1 ≤ (indicialPoly Lp).rootMultiplicity (red ρ + ((m' + 1 : ℕ) : ZMod p)) := by
    rw [hdm_eq]; exact hm_mult_pos
  have hdm_lt : (indicialPoly Lp).rootMultiplicity (red ρ + ((m' + 1 : ℕ) : ZMod p)) < p := by
    have hle : (indicialPoly Lp).rootMultiplicity (red ρ + ((m' + 1 : ℕ) : ZMod p)) ≤ L.order := by
      have h1 : (indicialPoly Lp).rootMultiplicity (red ρ + ((m' + 1 : ℕ) : ZMod p)) ≤ (indicialPoly Lp).natDegree := by
        rw [← Polynomial.count_roots]
        exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
      exact h1.trans (natDegree_indicialPoly_le Lp)
    omega
  have hproj_m : projPyramidPrev p Lp (red ρ) m'
      (charPApplyOp hp_prime.pos Lp Lp.tail (red ρ) gF (m' + 1)) =
      ⟨MvPolynomial.C (red (cTail m)), by
        rw [mvPoly_C_eq_monomial]
        exact monomial_mem_pyramidPoly ⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩ _⟩ := by
    apply Subtype.ext
    rw [projPyramidPrev_eq_self _ (charPApplyOp_tail_mem_prev hp_prime.pos Lp (red ρ) gF m'),
      ← hm'_eq, htail_m]
  have hgF_m_val : (gF m).1 =
      MvPolynomial.monomial (Finsupp.single 0 ((indicialPoly Lp).rootMultiplicity (red ρ + ((m' + 1 : ℕ) : ZMod p))))
        (red (cTail m) * (pyramidLiftLeadCoeff (p := p) hχp_ne (red ρ) m' 0)⁻¹) := by
    have hgm : (gF m).1 = (gF (m' + 1)).1 := by rw [hm'_eq]
    rw [hgm, hgF_m, hproj_m]
    exact eulerPyramidRightInv_C (p := p) hχp_ne (red ρ) m' hxi_m' hdm_lt (red (cTail m))
  -- Show `u := red (cTail m) * (pyramidLiftLeadCoeff ...)⁻¹ ≠ 0`!
  have hcm_den : (cTail m).den < p := by
    have h1 : (cTail m).den ≤ (range (m + 1)).sup fun ℓ' => (cTail ℓ').den :=
      Finset.le_sup (f := fun ℓ' => (cTail ℓ').den) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    omega
  have hcm_num : (cTail m).num.natAbs < p := by omega
  have hrcm_ne : red (cTail m) ≠ 0 := hred_ne_zero hcm_ne hcm_num hcm_den
  have hlead_ne : pyramidLiftLeadCoeff (p := p) hχp_ne (red ρ) m' 0 ≠ 0 :=
    (pyramidLiftLeadCoeff_spec (p := p) hχp_ne (red ρ) m'
      (⟨by simp only [Finsupp.zero_apply]; omega, isPyramid_zero p⟩ : InPyramidSet p Lp (red ρ) m' 0)).1
  have hu_ne : red (cTail m) * (pyramidLiftLeadCoeff (p := p) hχp_ne (red ρ) m' 0)⁻¹ ≠ 0 :=
    mul_ne_zero hrcm_ne (inv_ne_zero hlead_ne)
  -- Contradiction: `((g.coeff (red ρ)).coeff m)` MUST be a `p`-th power by `hmodp`,
  -- yet equals `u • z_0^{d_p}` with `1 ≤ d_p < p`, which is NOT a `p`-th power!
  obtain ⟨y_p, hy_sol, hy_ind, hy_noZ⟩ := hP₀ p hp_P₀
  have hpth : IsZFieldPthPower p ((g.coeff (red ρ)).coeff (m : ℤ)) :=
    all_solutions_pthPower_of_noLog_basis p hreg_p hsplit_p y_p hy_sol hy_ind hy_noZ g hg_sol (red ρ) (m : ℤ)
  have hg_coeff_m : (g.coeff (red ρ)).coeff (m : ℤ) =
      algebraMap (ZPoly (ZMod p)) (ZField (ZMod p)) (gF m).1 := by
    change ((embedCharPFSpace p Lp (red ρ) gF).coeff (red ρ)).coeff (m : ℤ) = _
    rw [embedCharPFSpace_coeff_eq]
    simp
  rw [hg_coeff_m, hgF_m_val] at hpth
  exact not_isZFieldPthPower_monomial_z0 hdm_ge hdm_lt hu_ne hpth

end FuchsArbitraryChar
end
