module

public import FuchsArbitraryChar.DiffOp
public import FuchsArbitraryChar.EulerPrimitiveClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Euler Equations in `ℛ`
(`arXiv:2307.01712`, Section 3.3: `lem:order`, `lem:66mon`, `lem:monomials`, `prop:Euler`)

Proves the complete Section 3.3 theory of Fürnsinn–Hauser over any field `K` of prime
characteristic `p > 0`:
1. Monomials `z^α` (`α : ℕ →₀ ℤ`) in `ZField K`, their Euler derivative `δ_z(z^α)`,
   the base-`p` order function `eVal p α = ∑_k (α_k mod p) p^k`, and `zMonom_linearIndependent_mod_p`.
2. `zEulerDeriv_iterate_zMonom_order` (`lem:order`, with the off-by-one boundary fixed):
   `(x ∂)^{e(α)} z^α ≠ 0` and `(x ∂)^{e(α) + 1} z^α = 0`.
3. `epcApplyOp L` (`L = ∑_{j ≤ n} p_j(x) x^j ∂^j` acting `𝒞`-linearly on `ℛ`),
   `epcDeriv_iterate_term` (`lem:66mon`), and `epcApplyOp_initialForm_term` (`lem:monomials`).
4. `euler_solutions_charP` (`prop:Euler`): over the field of constants `𝒞`, the solutions of
   `L₀ y = 0` in `ℛ` have basis `y_{ρ, i} = t^ρ z^{i^*}` (`i < mult(χ_L, ρ)`,
   `i^* = (i, ⌊i/p⌋, ⌊i/p^2⌋, …)`) of cardinality `L.order` whenever `L` is regular singular
   and `χ_L` splits over `K`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-! ### Part 1: Laurent Monomials `z^α` (`α : ℕ →₀ ℤ`) & Euler Derivative Formula -/

lemma zMonom_eq_prod {K : Type*} [Field K] (α : ℕ →₀ ℤ) {S : Finset ℕ} (hS : α.support ⊆ S) :
    zMonom K α = ∏ k ∈ S, (zVar K k) ^ (α k) := by
  unfold zMonom
  refine Finset.prod_subset hS fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.mp hk, zpow_zero]

lemma zMonom_ne_zero (K : Type*) [Field K] (α : ℕ →₀ ℤ) : zMonom K α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (zVar_ne_zero K k)

lemma zMonom_zero (K : Type*) [Field K] : zMonom K 0 = 1 := by
  simp [zMonom]

lemma zMonom_add (K : Type*) [Field K] (α β : ℕ →₀ ℤ) :
    zMonom K (α + β) = zMonom K α * zMonom K β := by
  let S := α.support ∪ β.support
  have h1 : (α + β).support ⊆ S := Finsupp.support_add
  rw [zMonom_eq_prod (α + β) h1, zMonom_eq_prod α Finset.subset_union_left,
    zMonom_eq_prod β Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finsupp.add_apply, zpow_add₀ (zVar_ne_zero K k)]

lemma zMonom_neg (K : Type*) [Field K] (α : ℕ →₀ ℤ) :
    zMonom K (-α) = (zMonom K α)⁻¹ := by
  have h : zMonom K (-α) * zMonom K α = 1 := by
    rw [← zMonom_add, neg_add_cancel, zMonom_zero]
  exact eq_inv_of_mul_eq_one_left h

lemma zMonom_sub (K : Type*) [Field K] (α β : ℕ →₀ ℤ) :
    zMonom K (α - β) = zMonom K α * (zMonom K β)⁻¹ := by
  rw [sub_eq_add_neg, zMonom_add, zMonom_neg]

lemma zMonom_single (K : Type*) [Field K] (k : ℕ) (m : ℤ) :
    zMonom K (Finsupp.single k m) = (zVar K k) ^ m := by
  rw [zMonom_eq_prod _ (Finsupp.support_single_subset)]
  simp

/-- Cast a nonnegative multi-index `ℕ →₀ ℕ` to `ℕ →₀ ℤ`. -/
def natToIntFinsupp (d : ℕ →₀ ℕ) : ℕ →₀ ℤ :=
  d.mapRange (Nat.cast : ℕ → ℤ) rfl

@[simp] lemma natToIntFinsupp_apply (d : ℕ →₀ ℕ) (k : ℕ) :
    natToIntFinsupp d k = (d k : ℤ) := rfl

lemma zMonom_natToIntFinsupp (K : Type*) [Field K] (d : ℕ →₀ ℕ) :
    zMonom K (natToIntFinsupp d) = algebraMap (ZPoly K) (ZField K) (MvPolynomial.monomial d 1) := by
  have hmon : (MvPolynomial.monomial d (1 : K) : ZPoly K) = ∏ k ∈ d.support, (MvPolynomial.X k) ^ (d k) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [hmon, map_prod]
  have hsub : (natToIntFinsupp d).support ⊆ d.support := by
    intro k hk
    rw [Finsupp.mem_support_iff, natToIntFinsupp_apply] at hk
    rw [Finsupp.mem_support_iff]
    exact fun h0 => hk (by simp [h0])
  rw [zMonom_eq_prod _ hsub]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, natToIntFinsupp_apply, zpow_natCast, zVar]

/-- Power rule for `zEulerDeriv` with arbitrary integer exponent. -/
lemma zEulerDeriv_zpow {K : Type*} [Field K] {a : ZField K} (ha : a ≠ 0) (m : ℤ) :
    zEulerDeriv (a ^ m) = (m : K) • (a ^ (m - 1) * zEulerDeriv a) := by
  have hnat : ∀ n : ℕ, zEulerDeriv (a ^ n) = (n : K) • (a ^ ((n : ℤ) - 1) * zEulerDeriv a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, mul_smul_comm]
      have h1 : a * a ^ ((n : ℤ) - 1) = a ^ (n : ℤ) := by
        rw [← zpow_one_add₀ ha, add_sub_cancel]
      have h2 : a ^ ((n + 1 : ℕ) : ℤ) / a = a ^ (n : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ ha, mul_div_cancel_right₀ _ ha]
      have h3 : a ^ (((n + 1 : ℕ) : ℤ) - 1) = a ^ (n : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [h3, ← mul_assoc, h1, ← zpow_natCast a n, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  cases m with
  | ofNat n =>
    simpa [zpow_natCast] using hnat n
  | negSucc n =>
    have hmul : a ^ Int.negSucc n * a ^ (n + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ ha]
      have h0 : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, zpow_zero]
    have hd := congrArg zEulerDeriv hmul
    rw [Derivation.map_one_eq_zero, Derivation.leibniz, hnat (n + 1), smul_eq_mul, smul_eq_mul] at hd
    have hpow_ne : a ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ha
    have hsolve : zEulerDeriv (a ^ Int.negSucc n) =
        -(a ^ Int.negSucc n * ((n + 1 : ℕ) : K) • (a ^ (((n + 1 : ℕ) : ℤ) - 1) * zEulerDeriv a)) /
          a ^ (n + 1) := by
      rw [eq_div_iff hpow_ne, mul_comm (zEulerDeriv _)]
      exact eq_neg_of_add_eq_zero_right hd
    rw [hsolve]
    have hcast : (Int.negSucc n : K) = -(((n + 1 : ℕ) : K)) := by push_cast; rfl
    rw [hcast, neg_smul, mul_smul_comm, neg_div, smul_div_assoc]
    congr 2
    have hdiv : a ^ Int.negSucc n * (a ^ (((n + 1 : ℕ) : ℤ) - 1) * zEulerDeriv a) / a ^ (n + 1) =
        a ^ (Int.negSucc n - 1) * zEulerDeriv a := by
      rw [← mul_assoc, mul_div_right_comm, ← zpow_natCast a (n + 1), ← zpow_add₀ ha,
        ← zpow_sub₀ ha]
      congr 2
      omega
    exact hdiv

/-- The shift multi-index `stepIdx k = (1, 1, …, 1, 0, …)` with `1`s at indices `0, …, k`. -/
def stepIdx (k : ℕ) : ℕ →₀ ℤ :=
  ∑ j ∈ range (k + 1), Finsupp.single j (1 : ℤ)

lemma stepIdx_apply (k j : ℕ) : stepIdx k j = if j ≤ k then 1 else 0 := by
  unfold stepIdx
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ≤ k
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij; simp [hij]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
    simp [hij]

lemma zMonom_neg_stepIdx (K : Type*) [Field K] (k : ℕ) :
    zMonom K (-stepIdx k) = (zVar K k)⁻¹ * zEulerDerivVar K k := by
  rw [zMonom_neg, zEulerDerivVar, ← mul_inv]
  congr 1
  have hsub : (stepIdx k).support ⊆ range (k + 1) := by
    intro j hj
    rw [Finsupp.mem_support_iff, stepIdx_apply] at hj
    by_contra hnot
    have hgt : ¬(j ≤ k) := by simp only [Finset.mem_range] at hnot; omega
    exact hj (by simp [hgt])
  rw [zMonom_eq_prod _ hsub, Finset.prod_range_succ, mul_comm]
  congr 1
  · simp [stepIdx_apply]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hle : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
    simp [stepIdx_apply, hle]

/-- **`arXiv:2307.01712`, Lemma `lem:order` (derivative expansion)**:
`δ_z(z^α) = ∑_{k ∈ α.support} α_k · z^{α - stepIdx k}`. -/
lemma zEulerDeriv_zMonom {K : Type*} [Field K] (α : ℕ →₀ ℤ) :
    zEulerDeriv (zMonom K α) = ∑ k ∈ α.support, (α k : K) • zMonom K (α - stepIdx k) := by
  have hprod : ∀ s : Finset ℕ,
      zEulerDeriv (∏ k ∈ s, (zVar K k) ^ (α k)) =
        ∑ k ∈ s, (α k : K) • ((∏ j ∈ s, (zVar K j) ^ (α j)) * zMonom K (-stepIdx k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
        zEulerDeriv_zpow (zVar_ne_zero K a), zEulerDeriv_zVar, Finset.mul_sum,
        Finset.sum_insert ha, add_comm]
      congr 1
      · rw [mul_smul_comm]
        congr 1
        rw [zMonom_neg_stepIdx, zpow_sub_one₀ (zVar_ne_zero K a)]
        ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm]
        congr 1
        ring
  change zEulerDeriv (∏ k ∈ α.support, (zVar K k) ^ (α k)) = _
  rw [hprod α.support]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_eq_add_neg, zMonom_add]
  rfl

lemma zEulerDeriv_zMonom_eq_sum {K : Type*} [Field K] (α : ℕ →₀ ℤ) {S : Finset ℕ}
    (hS : α.support ⊆ S) :
    zEulerDeriv (zMonom K α) = ∑ k ∈ S, (α k : K) • zMonom K (α - stepIdx k) := by
  rw [zEulerDeriv_zMonom]
  refine Finset.sum_subset hS fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.mp hk, Int.cast_zero, zero_smul]

/-! ### Part 2: Base-`p` Order `eVal`, Linear Independence, `lem:order`, and `starIdx` -/

lemma modP_zero (p : ℕ) : modP p 0 = 0 := by simp [modP]

lemma modP_lt {p : ℕ} (hp : 0 < p) (m : ℤ) : modP p m < p := by
  unfold modP
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have h1 := Int.emod_nonneg m (ne_of_gt hpZ)
  have h2 := Int.emod_lt_of_pos m hpZ
  omega

lemma modP_cast_eq {p : ℕ} (hp : 0 < p) (m : ℤ) : ((modP p m : ℕ) : ℤ) = m % (p : ℤ) := by
  unfold modP
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  exact Int.toNat_of_nonneg (Int.emod_nonneg m (ne_of_gt hpZ))

lemma modP_natCast (p n : ℕ) : modP p (n : ℤ) = n % p := by
  unfold modP
  rw [← Int.natCast_emod]
  rfl

lemma modP_eq_zero_iff {p : ℕ} (hp : 0 < p) (m : ℤ) : modP p m = 0 ↔ (p : ℤ) ∣ m := by
  have hcast := modP_cast_eq hp m
  rw [Int.dvd_iff_emod_eq_zero]
  omega

lemma intCast_eq_zero_iff_modP_eq_zero {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (m : ℤ) : (m : K) = 0 ↔ modP p m = 0 := by
  rw [modP_eq_zero_iff (Fact.out : p.Prime).pos, CharP.intCast_eq_zero_iff K p m]

lemma modP_sub_one {p : ℕ} (hp : 0 < p) (m : ℤ) :
    modP p (m - 1) = if modP p m = 0 then p - 1 else modP p m - 1 := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have h1 := modP_cast_eq hp m
  have h2 := modP_cast_eq hp (m - 1)
  have hlt := modP_lt hp m
  have hlt2 := modP_lt hp (m - 1)
  have hdiv : (p : ℤ) ∣ (m - 1) - ((modP p m : ℤ) - 1) := by
    have : (m - 1) - ((modP p m : ℤ) - 1) = m - m % (p : ℤ) := by rw [h1]; ring
    rw [this]
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod m (p : ℤ)).symm)
  by_cases h0 : modP p m = 0
  · simp only [h0, ↓reduceIte]
    have hdvd : (p : ℤ) ∣ (m - 1) - ((p - 1 : ℕ) : ℤ) := by
      have : (m - 1) - ((p - 1 : ℕ) : ℤ) = (m - 1) - ((modP p m : ℤ) - 1) - (p : ℤ) := by
        rw [h0]; omega
      rw [this]
      exact dvd_sub hdiv (dvd_refl _)
    have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd)
    have hmod_p1 : (((p - 1 : ℕ) : ℤ)) % (p : ℤ) = ((p - 1 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [hmod_p1, ← h2] at heq
    omega
  · simp only [h0, ↓reduceIte]
    have hdvd : (p : ℤ) ∣ (m - 1) - ((modP p m - 1 : ℕ) : ℤ) := by
      have : ((modP p m - 1 : ℕ) : ℤ) = (modP p m : ℤ) - 1 := by omega
      rwa [this]
    have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd)
    have hmod_r : (((modP p m - 1 : ℕ) : ℤ)) % (p : ℤ) = ((modP p m - 1 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [hmod_r, ← h2] at heq
    omega

lemma eVal_eq_sum (p : ℕ) (α : ℕ →₀ ℤ) {S : Finset ℕ} (hS : α.support ⊆ S) :
    eVal p α = ∑ k ∈ S, modP p (α k) * p ^ k := by
  unfold eVal
  refine Finset.sum_subset hS fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.mp hk, modP_zero, zero_mul]

/-- Uniqueness of base-`p` representation on finite ranges. -/
lemma baseP_digits_inj {p : ℕ} (hp : 1 < p) :
    ∀ (N : ℕ) (a b : ℕ → ℕ),
      (∀ k < N, a k < p) → (∀ k < N, b k < p) →
      (∑ k ∈ range N, a k * p ^ k = ∑ k ∈ range N, b k * p ^ k) →
      ∀ k < N, a k = b k := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    intro a b ha hb heq
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    have hfac : ∀ f : ℕ → ℕ, ∑ k ∈ range N, f (k + 1) * p ^ (k + 1) =
        p * ∑ k ∈ range N, f (k + 1) * p ^ k := fun f => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    rw [hfac a, hfac b, pow_zero, mul_one, mul_one] at heq
    have ha0 : a 0 < p := ha 0 (Nat.succ_pos N)
    have hb0 : b 0 < p := hb 0 (Nat.succ_pos N)
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % p) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at hmod
      exact hmod
    have hrest : ∑ k ∈ range N, a (k + 1) * p ^ k = ∑ k ∈ range N, b (k + 1) * p ^ k := by
      have hmul : p * ∑ k ∈ range N, a (k + 1) * p ^ k = p * ∑ k ∈ range N, b (k + 1) * p ^ k := by
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have htail := ih (fun k => a (k + 1)) (fun k => b (k + 1))
      (fun k hk => ha (k + 1) (Nat.succ_lt_succ hk))
      (fun k hk => hb (k + 1) (Nat.succ_lt_succ hk))
      hrest
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact htail k (Nat.lt_of_succ_lt_succ hk)

lemma eVal_eq_iff {p : ℕ} (hp : p.Prime) (α β : ℕ →₀ ℤ) :
    eVal p α = eVal p β ↔ ∀ k : ℕ, modP p (α k) = modP p (β k) := by
  constructor
  · intro heq k
    let N := 1 + max k ((α.support ∪ β.support).sup id)
    have hα : α.support ⊆ range N := fun j hj => by
      have hle : j ≤ (α.support ∪ β.support).sup id :=
        Finset.le_sup (f := id) (Finset.mem_union_left _ hj)
      exact Finset.mem_range.mpr (by omega)
    have hβ : β.support ⊆ range N := fun j hj => by
      have hle : j ≤ (α.support ∪ β.support).sup id :=
        Finset.le_sup (f := id) (Finset.mem_union_right _ hj)
      exact Finset.mem_range.mpr (by omega)
    rw [eVal_eq_sum p α hα, eVal_eq_sum p β hβ] at heq
    exact baseP_digits_inj hp.one_lt N (fun j => modP p (α j)) (fun j => modP p (β j))
      (fun _ _ => modP_lt hp.pos _) (fun _ _ => modP_lt hp.pos _) heq k (by omega)
  · intro hall
    rw [eVal_eq_sum p α Finset.subset_union_left, eVal_eq_sum p β Finset.subset_union_right]
    exact Finset.sum_congr rfl fun k _ => by rw [hall k]

lemma eVal_eq_zero_iff {p : ℕ} (hp : p.Prime) (α : ℕ →₀ ℤ) :
    eVal p α = 0 ↔ ∀ k : ℕ, (p : ℤ) ∣ α k := by
  have h0 : eVal p (0 : ℕ →₀ ℤ) = 0 := by simp [eVal]
  rw [← h0, eVal_eq_iff hp]
  refine forall_congr' fun k => ?_
  rw [Finsupp.zero_apply, modP_zero, modP_eq_zero_iff hp.pos]

lemma sum_sub_one_mul_pow {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ∑ j ∈ range k, (p - 1) * p ^ j = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    zify [hp, h1, Nat.one_le_pow (k + 1) p hp]
    rw [pow_succ']
    ring

/-- Exact behavior of `eVal` under `α ↦ α - stepIdx k`:
if `k₀` is the least index with `modP p (α k₀) ≠ 0`, then `eVal p (α - stepIdx k₀) + 1 = eVal p α`,
and for every `k > k₀` with `modP p (α k) ≠ 0`, `eVal p (α - stepIdx k) + 1 < eVal p α`. -/
lemma eVal_sub_stepIdx {p : ℕ} (hp : p.Prime) (α : ℕ →₀ ℤ) {k : ℕ}
    (hk : modP p (α k) ≠ 0) :
    eVal p (α - stepIdx k) + 1 ≤ eVal p α ∧
    ((∀ j < k, modP p (α j) = 0) → eVal p (α - stepIdx k) + 1 = eVal p α) ∧
    ((∃ j < k, modP p (α j) ≠ 0) → eVal p (α - stepIdx k) + 1 < eVal p α) := by
  let N := 1 + max k (α.support.sup id)
  have hα : α.support ⊆ range N := fun j hj => by
    have hle : j ≤ α.support.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.mpr (by omega)
  have hβ : (α - stepIdx k).support ⊆ range N := fun j hj => by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, stepIdx_apply] at hj
    by_cases hjk : j ≤ k
    · exact Finset.mem_range.mpr (by omega)
    · simp only [hjk, ↓reduceIte, sub_zero] at hj
      exact hα (Finsupp.mem_support_iff.mpr hj)
  rw [eVal_eq_sum p α hα, eVal_eq_sum p (α - stepIdx k) hβ]
  -- Split `range N` into `range k`, `{k}`, and `Ico (k + 1) N`
  have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ range N, f j =
      (∑ j ∈ range k, f j) + f k + ∑ j ∈ Finset.Ico (k + 1) N, f j := fun f => by
    have hkN : k + 1 ≤ N := by omega
    rw [← Finset.sum_range_add_sum_Ico f hkN, Finset.sum_range_succ]
  rw [hsplit (fun j => modP p ((α - stepIdx k) j) * p ^ j),
    hsplit (fun j => modP p (α j) * p ^ j)]
  have htop : ∑ j ∈ Finset.Ico (k + 1) N, modP p ((α - stepIdx k) j) * p ^ j =
      ∑ j ∈ Finset.Ico (k + 1) N, modP p (α j) * p ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hgt : ¬(j ≤ k) := by have := (Finset.mem_Ico.mp hj).1; omega
    simp [Finsupp.sub_apply, stepIdx_apply, hgt]
  have hat_k : modP p ((α - stepIdx k) k) * p ^ k + p ^ k = modP p (α k) * p ^ k := by
    simp only [Finsupp.sub_apply, stepIdx_apply, le_refl, ↓reduceIte, modP_sub_one hp.pos, hk]
    have hpos : 1 ≤ modP p (α k) := Nat.pos_of_ne_zero hk
    zify [hpos]
    ring
  have hlow_le : ∀ j ∈ range k,
      modP p ((α - stepIdx k) j) * p ^ j ≤ modP p (α j) * p ^ j + (p - 1) * p ^ j := by
    intro j hj
    have hle : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
    simp only [Finsupp.sub_apply, stepIdx_apply, hle, ↓reduceIte, modP_sub_one hp.pos]
    by_cases h0 : modP p (α j) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have : modP p (α j) - 1 ≤ modP p (α j) := Nat.sub_le _ _
      exact le_trans (Nat.mul_le_mul_right _ this) (Nat.le_add_right _ _)
  have hlow_sum_le : ∑ j ∈ range k, modP p ((α - stepIdx k) j) * p ^ j ≤
      (∑ j ∈ range k, modP p (α j) * p ^ j) + (p ^ k - 1) := by
    rw [← sum_sub_one_mul_pow hp.pos k, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hlow_le
  have hpow_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [htop]
  refine ⟨by omega, fun hall => ?_, fun hex => ?_⟩
  · have hlow_eq : ∑ j ∈ range k, modP p ((α - stepIdx k) j) * p ^ j =
        (∑ j ∈ range k, modP p (α j) * p ^ j) + (p ^ k - 1) := by
      rw [← sum_sub_one_mul_pow hp.pos k, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < k := Finset.mem_range.mp hj
      have h0 : modP p (α j) = 0 := hall j hlt
      simp only [Finsupp.sub_apply, stepIdx_apply, le_of_lt hlt, ↓reduceIte,
        modP_sub_one hp.pos, h0]
      simp
    omega
  · obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hex
    have hstrict : modP p ((α - stepIdx k) j₀) * p ^ j₀ <
        modP p (α j₀) * p ^ j₀ + (p - 1) * p ^ j₀ := by
      simp only [Finsupp.sub_apply, stepIdx_apply, le_of_lt hj₀_lt, ↓reduceIte,
        modP_sub_one hp.pos, hj₀_ne]
      have h1 : 1 ≤ modP p (α j₀) := Nat.pos_of_ne_zero hj₀_ne
      have h2 : 0 < p ^ j₀ := pow_pos hp.pos j₀
      have h3 : modP p (α j₀) - 1 < modP p (α j₀) + (p - 1) := by omega
      rw [← add_mul]
      exact Nat.mul_lt_mul_of_pos_right h3 h2
    have hsum_strict : ∑ j ∈ range k, modP p ((α - stepIdx k) j) * p ^ j <
        (∑ j ∈ range k, modP p (α j) * p ^ j) + (p ^ k - 1) := by
      rw [← sum_sub_one_mul_pow hp.pos k, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum hlow_le ⟨j₀, Finset.mem_range.mpr hj₀_lt, hstrict⟩
    omega

/-- Closure of `IsZPolyPthPower p` under product and `1`. -/
lemma isZPolyPthPower_one {K : Type*} [CommRing K] (p : ℕ) :
    IsZPolyPthPower p (1 : ZPoly K) := by
  intro d hd k
  have hd0 : d = 0 := by
    have h1 : (1 : ZPoly K).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_one] at h1
    by_contra hne
    exact h1 (by simp [Ne.symm hne])
  rw [hd0, Finsupp.zero_apply]
  exact dvd_zero p

lemma isZPolyPthPower_mul {K : Type*} [CommRing K] {p : ℕ} {f g : ZPoly K}
    (hf : IsZPolyPthPower p f) (hg : IsZPolyPthPower p g) :
    IsZPolyPthPower p (f * g) := by
  intro d hd k
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hd) with ⟨a, ha, b, hb, rfl⟩
  rw [Finsupp.add_apply]
  exact dvd_add (hf a ha k) (hg b hb k)

lemma isZPolyPthPower_prod {ι K : Type*} [CommRing K] {p : ℕ} (s : Finset ι) (f : ι → ZPoly K)
    (hf : ∀ i ∈ s, IsZPolyPthPower p (f i)) :
    IsZPolyPthPower p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isZPolyPthPower_one (K := K) p
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact isZPolyPthPower_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isZPolyPthPower_X_pow_mul {K : Type*} [CommRing K] (p k M : ℕ) :
    IsZPolyPthPower p ((MvPolynomial.X k : ZPoly K) ^ (p * M)) := by
  intro d hd j
  have hpow : (MvPolynomial.X k : ZPoly K) ^ (p * M) = MvPolynomial.monomial (Finsupp.single k (p * M)) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hpow] at hd
  have hde : d = Finsupp.single k (p * M) := by
    have h1 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_monomial] at h1
    by_contra hne
    exact h1 (by simp [Ne.symm hne])
  rw [hde, Finsupp.single_apply]
  split_ifs
  · exact dvd_mul_right p M
  · exact dvd_zero p

/-- **Key linear independence over `K(z^p)`**: monomials `z^β` with pairwise distinct `eVal p β`
are linearly independent over `K(z^p)`! -/
theorem zMonom_linearIndependent_mod_p {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (s : Finset (ℕ →₀ ℤ)) (c : (ℕ →₀ ℤ) → ZField K)
    (hc : ∀ β ∈ s, IsZFieldPthPower p (c β))
    (hinj : Set.InjOn (eVal p) s)
    (hsum : ∑ β ∈ s, c β * zMonom K β = 0) :
    ∀ β ∈ s, c β = 0 := by
  classical
  have hp : p.Prime := Fact.out
  -- Choose `a β, b β ∈ K[z^p]` with `b β ≠ 0` and `c β = a β / b β`
  have hrep : ∀ β : ℕ →₀ ℤ, ∃ ab : ZPoly K × ZPoly K,
      ab.2 ≠ 0 ∧ IsZPolyPthPower p ab.1 ∧ IsZPolyPthPower p ab.2 ∧
      (β ∈ s → c β = algebraMap (ZPoly K) (ZField K) ab.1 / algebraMap (ZPoly K) (ZField K) ab.2) := by
    intro β
    by_cases hβ : β ∈ s
    · obtain ⟨a, b, hb0, hap, hbp, hcb⟩ := hc β hβ
      exact ⟨(a, b), hb0, hap, hbp, fun _ => hcb⟩
    · exact ⟨(0, 1), one_ne_zero, fun _ hd => absurd hd (by simp), isZPolyPthPower_one p, fun h => absurd h hβ⟩
  choose ab hab_ne hab_p1 hab_p2 hab_eq using hrep
  let B : ZPoly K := ∏ β ∈ s, (ab β).2
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun β _ => hab_ne β
  let N : ℕ := 1 + (s.biUnion Finsupp.support).sup id
  have hβ_supp : ∀ β ∈ s, ∀ k, N ≤ k → β k = 0 := by
    intro β hβ k hk
    by_contra hne
    have hmem : k ∈ s.biUnion Finsupp.support :=
      Finset.mem_biUnion.mpr ⟨β, hβ, Finsupp.mem_support_iff.mpr hne⟩
    have hle : k ≤ (s.biUnion Finsupp.support).sup id := Finset.le_sup (f := id) hmem
    omega
  let M : ℕ := 1 + s.sup (fun β => (range N).sup (fun k => Int.toNat (-β k)))
  have hshift_nn : ∀ β ∈ s, ∀ k < N, (0 : ℤ) ≤ β k + (p * M : ℤ) := by
    intro β hβ k hk
    have h1 : Int.toNat (-β k) ≤ (range N).sup (fun j => Int.toNat (-β j)) :=
      Finset.le_sup (f := fun j => Int.toNat (-β j)) (Finset.mem_range.mpr hk)
    have h2 : (range N).sup (fun j => Int.toNat (-β j)) ≤
        s.sup (fun γ => (range N).sup (fun j => Int.toNat (-γ j))) :=
      Finset.le_sup (f := fun γ => (range N).sup (fun j => Int.toNat (-γ j))) hβ
    have hp1 : 1 ≤ p := hp.one_le
    have hmul : (M : ℤ) ≤ (p : ℤ) * (M : ℤ) := by nlinarith
    omega
  let shiftVec : ℕ →₀ ℕ := ∑ k ∈ range N, Finsupp.single k (p * M)
  have hshiftVec_apply : ∀ k, shiftVec k = if k < N then p * M else 0 := by
    intro k
    unfold shiftVec
    rw [Finsupp.finsetSum_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [hjk]
      · intro hn; exact absurd (Finset.mem_range.mpr hk) hn
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
      simp [hjk]
  let Xshift : ZPoly K := MvPolynomial.monomial shiftVec 1
  have hXshift_ne : Xshift ≠ 0 := by
    intro h0
    have := congrArg (fun P : ZPoly K => P.coeff shiftVec) h0
    simp [Xshift] at this
  have hXshift_eq : algebraMap (ZPoly K) (ZField K) Xshift = zMonom K (natToIntFinsupp shiftVec) :=
    (zMonom_natToIntFinsupp K shiftVec).symm
  -- Build shifted polynomial `P β ∈ ZPoly K` for each `β ∈ s`
  let shiftExp : (ℕ →₀ ℤ) → (ℕ →₀ ℕ) := fun β =>
    ∑ k ∈ range N, Finsupp.single k (Int.toNat (β k + (p * M : ℤ)))
  have hshiftExp_apply : ∀ (β : ℕ →₀ ℤ) (k : ℕ),
      shiftExp β k = if k < N then Int.toNat (β k + (p * M : ℤ)) else 0 := by
    intro β k
    unfold shiftExp
    rw [Finsupp.finsetSum_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [hjk]
      · intro hn; exact absurd (Finset.mem_range.mpr hk) hn
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
      simp [hjk]
  have hshiftExp_cast : ∀ β ∈ s, natToIntFinsupp (shiftExp β) = β + natToIntFinsupp shiftVec := by
    intro β hβ
    ext k
    simp only [natToIntFinsupp_apply, Finsupp.add_apply, hshiftExp_apply, hshiftVec_apply]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]
      exact Int.toNat_of_nonneg (hshift_nn β hβ k hk)
    · simp only [hk, ↓reduceIte, Nat.cast_zero, add_zero]
      exact (hβ_supp β hβ k (not_lt.mp hk)).symm
  let P : (ℕ →₀ ℤ) → ZPoly K := fun β =>
    (ab β).1 * (∏ γ ∈ s.erase β, (ab γ).2) * MvPolynomial.monomial (shiftExp β) 1
  have hP_alg : ∀ β ∈ s,
      algebraMap (ZPoly K) (ZField K) (P β) =
        algebraMap (ZPoly K) (ZField K) (B * Xshift) * (c β * zMonom K β) := by
    intro β hβ
    have hB_split : B = (ab β).2 * ∏ γ ∈ s.erase β, (ab γ).2 := (Finset.mul_prod_erase s _ hβ).symm
    have hbF : algebraMap (ZPoly K) (ZField K) (ab β).2 ≠ 0 := by
      intro h0
      exact hab_ne β (IsFractionRing.injective (ZPoly K) (ZField K) (by rw [map_zero]; exact h0))
    rw [hab_eq β hβ]
    simp only [P, map_mul, hB_split, ← zMonom_natToIntFinsupp, hshiftExp_cast β hβ, zMonom_add,
      hXshift_eq]
    field_simp [hbF]
  have hP_sum : ∑ β ∈ s, P β = 0 := by
    apply IsFractionRing.injective (ZPoly K) (ZField K)
    rw [map_zero, map_sum, Finset.sum_congr rfl hP_alg, ← Finset.mul_sum, hsum, mul_zero]
  -- Every monomial `d ∈ (P β).support` has `eVal p (natToIntFinsupp d) = eVal p β`
  have hP_eVal : ∀ β ∈ s, ∀ d ∈ (P β).support, eVal p (natToIntFinsupp d) = eVal p β := by
    intro β hβ d hd
    have hpref_p : IsZPolyPthPower p ((ab β).1 * ∏ γ ∈ s.erase β, (ab γ).2) :=
      isZPolyPthPower_mul (hab_p1 β) (isZPolyPthPower_prod _ _ fun γ _ => hab_p2 γ)
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    have hd₂_eq : d₂ = shiftExp β := by
      have h1 := MvPolynomial.mem_support_iff.mp hd₂
      rw [MvPolynomial.coeff_monomial] at h1
      by_contra hne
      exact h1 (by simp [Ne.symm hne])
    rw [hd₂_eq, eVal_eq_iff hp]
    intro k
    have hd₁_dvd : p ∣ d₁ k := hpref_p d₁ hd₁ k
    obtain ⟨q, hq⟩ := hd₁_dvd
    have hcast : natToIntFinsupp (d₁ + shiftExp β) k = β k + (p : ℤ) * ((q : ℤ) + if k < N then (M : ℤ) else 0) := by
      have h1 := congrArg (fun f : ℕ →₀ ℤ => f k) (hshiftExp_cast β hβ)
      simp only [natToIntFinsupp_apply, Finsupp.add_apply, hshiftVec_apply] at h1 ⊢
      rw [hq]
      split_ifs with hk
      · simp only [hk, ↓reduceIte] at h1; push_cast at h1 ⊢; linarith
      · simp only [hk, ↓reduceIte] at h1; push_cast at h1 ⊢; linarith
    rw [hcast]
    unfold modP
    rw [Int.add_mul_emod_self_left]
  -- Conclude every `c β = 0`
  intro β hβ
  by_contra hc_ne
  have hP_ne : P β ≠ 0 := by
    intro hP0
    have h0 := hP_alg β hβ
    rw [hP0, map_zero] at h0
    have hBX_ne : algebraMap (ZPoly K) (ZField K) (B * Xshift) ≠ 0 := by
      intro hz
      exact mul_ne_zero hB_ne hXshift_ne
        (IsFractionRing.injective (ZPoly K) (ZField K) (by rw [map_zero]; exact hz))
    exact mul_ne_zero hBX_ne (mul_ne_zero hc_ne (zMonom_ne_zero K β)) h0.symm
  have hsupp_ne : (P β).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he; exact hP_ne (MvPolynomial.support_eq_empty.mp he)
  obtain ⟨d, hd⟩ := hsupp_ne
  have hcoeff := congrArg (fun Q : ZPoly K => Q.coeff d) hP_sum
  change (∑ γ ∈ s, P γ).coeff d = 0 at hcoeff
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β] at hcoeff
  · exact MvPolynomial.mem_support_iff.mp hd hcoeff
  · intro γ hγ hne
    by_contra hγ_ne
    have hdγ : d ∈ (P γ).support := MvPolynomial.mem_support_iff.mpr hγ_ne
    have heq : eVal p γ = eVal p β := (hP_eVal γ hγ d hdγ).symm.trans (hP_eVal β hβ d hd)
    exact hne (hinj hγ hβ heq)
  · intro hnot; exact absurd hβ hnot

/-- Subspace of `ZField K` spanned over `K` by monomials `z^γ` with `eVal p γ < m`. -/
def EValLT (K : Type*) [Field K] (p m : ℕ) : Submodule K (ZField K) :=
  Submodule.span K {x : ZField K | ∃ γ : ℕ →₀ ℤ, eVal p γ < m ∧ x = zMonom K γ}

lemma zEulerDeriv_mem_eValLT {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} {x : ZField K} (hx : x ∈ EValLT K p m) :
    zEulerDeriv x ∈ EValLT K p (m - 1) := by
  have hp : p.Prime := Fact.out
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [zEulerDeriv_zMonom]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h0 : modP p (γ k) = 0
    · rw [(intCast_eq_zero_iff_modP_eq_zero (K := K) (p := p) (γ k)).mpr h0, zero_smul]
      exact (EValLT K p (m - 1)).zero_mem
    · have hle := (eVal_sub_stepIdx hp γ h0).1
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ - stepIdx k, by omega, rfl⟩)
  · rw [map_zero]; exact (EValLT K p (m - 1)).zero_mem
  · intro a b _ _ ha hb; rw [map_add]; exact (EValLT K p (m - 1)).add_mem ha hb
  · intro c a _ ha; rw [zEulerDeriv.map_smul]; exact (EValLT K p (m - 1)).smul_mem c ha

lemma eValLT_zero {K : Type*} [Field K] (p : ℕ) : EValLT K p 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨γ, hγ, rfl⟩; exact absurd hγ (Nat.not_lt_zero _)
  · exact Submodule.zero_mem _
  · intro _ _ _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c _ _ ha; exact Submodule.smul_mem _ c ha

/-- Least coordinate `k` with `modP p (α k) ≠ 0` (returns `0` if `eVal p α = 0`). -/
def minNonDiv (p : ℕ) (α : ℕ →₀ ℤ) : ℕ :=
  letI : Decidable (∃ k : ℕ, modP p (α k) ≠ 0) := Classical.propDecidable _
  if h : ∃ k : ℕ, modP p (α k) ≠ 0 then Nat.find h else 0

/-- Leading-step map `α ↦ α - stepIdx (minNonDiv p α)` on multi-indices. -/
def leadStep (p : ℕ) (α : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  α - stepIdx (minNonDiv p α)

lemma zEulerDeriv_zMonom_lead {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {α : ℕ →₀ ℤ} (hpos : 0 < eVal p α) :
    ∃ c : K, c ≠ 0 ∧
      eVal p (leadStep p α) = eVal p α - 1 ∧
      ∃ R ∈ EValLT K p (eVal p α - 1),
        zEulerDeriv (zMonom K α) = c • zMonom K (leadStep p α) + R := by
  classical
  have hp : p.Prime := Fact.out
  have hex : ∃ k : ℕ, modP p (α k) ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h0 : eVal p α = 0 := (eVal_eq_zero_iff hp α).mpr fun k =>
      (modP_eq_zero_iff hp.pos (α k)).mp (hnot k)
    omega
  let k₀ := minNonDiv p α
  have hk₀_eq : k₀ = Nat.find hex := by
    simp only [k₀, minNonDiv, hex, ↓reduceDIte]
  have hk₀_ne : modP p (α k₀) ≠ 0 := hk₀_eq ▸ Nat.find_spec hex
  have hk₀_min : ∀ j < k₀, modP p (α j) = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min hex (hk₀_eq ▸ hj) hne
  have hk₀_supp : k₀ ∈ α.support := by
    rw [Finsupp.mem_support_iff]
    intro h0; exact hk₀_ne (by rw [h0, modP_zero])
  have heVal_eq : eVal p (leadStep p α) = eVal p α - 1 := by
    have h1 := (eVal_sub_stepIdx hp α hk₀_ne).2.1 hk₀_min
    unfold leadStep
    change eVal p (α - stepIdx k₀) = eVal p α - 1
    omega
  have hc_ne : ((α k₀ : ℤ) : K) ≠ 0 := fun hz =>
    hk₀_ne ((intCast_eq_zero_iff_modP_eq_zero (K := K) (p := p) (α k₀)).mp hz)
  refine ⟨(α k₀ : K), hc_ne, heVal_eq,
    ∑ k ∈ α.support.erase k₀, (α k : K) • zMonom K (α - stepIdx k), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun k hk => ?_
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    by_cases hmod : modP p (α k) = 0
    · rw [(intCast_eq_zero_iff_modP_eq_zero (K := K) (p := p) (α k)).mpr hmod, zero_smul]
      exact (EValLT K p _).zero_mem
    · have hk₀_lt : k₀ < k := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (hk₀_min k hlt) hmod
        · exact hgt
      have hstrict := (eVal_sub_stepIdx hp α hmod).2.2 ⟨k₀, hk₀_lt, hk₀_ne⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α - stepIdx k, by omega, rfl⟩)
  · rw [zEulerDeriv_zMonom, ← Finset.add_sum_erase _ _ hk₀_supp, leadStep]

/-- Iterated Euler derivative leading-term expansion for `r ≤ eVal p α`. -/
lemma zEulerDeriv_iterate_zMonom_lead {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (α : ℕ →₀ ℤ) :
    ∀ r ≤ eVal p α,
      ∃ c : K, c ≠ 0 ∧
        eVal p ((leadStep p)^[r] α) = eVal p α - r ∧
        ∃ R ∈ EValLT K p (eVal p α - r),
          (zEulerDeriv : ZField K → ZField K)^[r] (zMonom K α) =
            c • zMonom K ((leadStep p)^[r] α) + R := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨1, one_ne_zero, by simp, 0, (EValLT K p _).zero_mem, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨c₁, hc₁, he₁, R₁, hR₁, hiter⟩ := ih (Nat.le_of_succ_le hr)
    have hpos : 0 < eVal p ((leadStep p)^[r] α) := by omega
    obtain ⟨c₂, hc₂, he₂, R₂, hR₂, hstep⟩ := zEulerDeriv_zMonom_lead (K := K) (p := p) hpos
    have hR₁' : zEulerDeriv R₁ ∈ EValLT K p (eVal p α - (r + 1)) := by
      have h := zEulerDeriv_mem_eValLT (K := K) (p := p) hR₁
      rwa [Nat.sub_sub] at h
    have hR₂' : c₁ • R₂ ∈ EValLT K p (eVal p α - (r + 1)) := by
      rw [he₁, Nat.sub_sub] at hR₂
      exact (EValLT K p _).smul_mem c₁ hR₂
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_, c₁ • R₂ + zEulerDeriv R₁,
      (EValLT K p _).add_mem hR₂' hR₁', ?_⟩
    · rw [Function.iterate_succ_apply', he₂, he₁, Nat.sub_sub]
    · rw [Function.iterate_succ_apply', hiter, map_add, zEulerDeriv.map_smul, hstep,
        smul_add, smul_smul, Function.iterate_succ_apply', add_assoc]

/-- **`arXiv:2307.01712`, Lemma `lem:order` (exact nilpotency index `e(α) + 1`)**:
for every `α : ℕ →₀ ℤ`, `(x ∂)^{e(α)} z^α ≠ 0` and `(x ∂)^{e(α) + 1} z^α = 0`! -/
theorem zEulerDeriv_iterate_zMonom_order {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (α : ℕ →₀ ℤ) :
    ((zEulerDeriv : ZField K → ZField K)^[eVal p α] (zMonom K α) ≠ 0) ∧
    (∀ j, eVal p α < j → (zEulerDeriv : ZField K → ZField K)^[j] (zMonom K α) = 0) := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, he0, R, hR, htop⟩ := zEulerDeriv_iterate_zMonom_lead (K := K) (p := p) α (eVal p α) (le_refl _)
  rw [Nat.sub_self] at he0 hR
  have hR0 : R = 0 := by rw [eValLT_zero] at hR; exact hR
  rw [hR0, add_zero] at htop
  have hne : (zEulerDeriv : ZField K → ZField K)^[eVal p α] (zMonom K α) ≠ 0 := by
    rw [htop]
    rw [Algebra.smul_def]
    exact mul_ne_zero (by simpa using hc) (zMonom_ne_zero K _)
  have hnext : (zEulerDeriv : ZField K → ZField K)^[eVal p α + 1] (zMonom K α) = 0 := by
    rw [Function.iterate_succ_apply', htop, zEulerDeriv.map_smul, zEulerDeriv_zMonom]
    have h0 : ∑ k ∈ ((leadStep p)^[eVal p α] α).support,
        (((leadStep p)^[eVal p α] α) k : K) • zMonom K ((leadStep p)^[eVal p α] α - stepIdx k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hdvd := (eVal_eq_zero_iff hp _).mp he0 k
      rw [(CharP.intCast_eq_zero_iff K p _).mpr hdvd, zero_smul]
    rw [h0, smul_zero]
  refine ⟨hne, fun j hj => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  clear hj
  induction d with
  | zero => exact hnext
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih, map_zero]

/-- The canonical multi-index `i^* = (i, ⌊i/p⌋, ⌊i/p^2⌋, …)` of Proposition `prop:Euler`. -/
def starIdx (p i : ℕ) : ℕ →₀ ℤ :=
  ∑ k ∈ range (i + 1), Finsupp.single k (((i / p ^ k : ℕ) : ℤ))

lemma starIdx_apply {p : ℕ} (hp : 1 < p) (i k : ℕ) :
    starIdx p i k = ((i / p ^ k : ℕ) : ℤ) := by
  unfold starIdx
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < i + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hn; exact absurd (Finset.mem_range.mpr hk) hn
  · have hlt : i < p ^ k := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp).le
    rw [Nat.div_eq_of_lt hlt, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

/-- `eVal p (i^*) = i` for every `i : ℕ` and prime `p`. -/
theorem eVal_starIdx {p : ℕ} (hp : p.Prime) : ∀ i : ℕ, eVal p (starIdx p i) = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i = 0
    · subst hi; simp [starIdx, eVal, modP_zero]
    · have hlt : i / p < i := Nat.div_lt_self (Nat.pos_of_ne_zero hi) hp.one_lt
      have hsupp1 : (starIdx p i).support ⊆ range (i + 1) := by
        intro k hk
        rw [Finsupp.mem_support_iff, starIdx_apply hp.one_lt] at hk
        by_contra hge
        have hltp : i < p ^ k := lt_of_lt_of_le (by simp only [Finset.mem_range] at hge; omega)
          (Nat.lt_pow_self hp.one_lt).le
        exact hk (by rw [Nat.div_eq_of_lt hltp, Nat.cast_zero])
      have hsupp2 : (starIdx p (i / p)).support ⊆ range i := by
        intro k hk
        rw [Finsupp.mem_support_iff, starIdx_apply hp.one_lt] at hk
        by_contra hge
        have hltp : i / p < p ^ k := lt_of_lt_of_le (by simp only [Finset.mem_range] at hge; omega)
          (Nat.lt_pow_self hp.one_lt).le
        exact hk (by rw [Nat.div_eq_of_lt hltp, Nat.cast_zero])
      rw [eVal_eq_sum p _ hsupp1, Finset.sum_range_succ']
      have hshift : ∑ k ∈ range i, modP p (starIdx p i (k + 1)) * p ^ (k + 1) =
          p * ∑ k ∈ range i, modP p (starIdx p (i / p) k) * p ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [starIdx_apply hp.one_lt, starIdx_apply hp.one_lt, pow_succ', Nat.div_div_eq_div_mul,
          mul_comm p (p ^ k)]
        ring
      rw [hshift, ← eVal_eq_sum p _ hsupp2, ih (i / p) hlt,
        starIdx_apply hp.one_lt, pow_zero, Nat.div_one, modP_natCast, mul_one,
        Nat.div_add_mod]

/-- Every Laurent monomial `z^α` equals `c * z^{(e(α))^*}` for a nonzero `c ∈ K(z^p)`. -/
lemma zMonom_eq_pthPower_mul_starIdx {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (α : ℕ →₀ ℤ) :
    ∃ c : ZField K, c ≠ 0 ∧ IsZFieldPthPower p c ∧
      zMonom K α = c * zMonom K (starIdx p (eVal p α)) := by
  have hp : p.Prime := Fact.out
  let δ : ℕ →₀ ℤ := α - starIdx p (eVal p α)
  have hδ_dvd : ∀ k : ℕ, (p : ℤ) ∣ δ k := by
    have heq : eVal p α = eVal p (starIdx p (eVal p α)) := (eVal_starIdx hp (eVal p α)).symm
    have hmod := (eVal_eq_iff hp _ _).mp heq
    intro k
    have h1 := modP_cast_eq hp.pos (α k)
    have h2 := modP_cast_eq hp.pos (starIdx p (eVal p α) k)
    rw [hmod k] at h1
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h1.symm.trans h2))
  -- Split `δ = pos - neg` into nonnegative multi-indices with all entries divisible by `p`
  let δPos : ℕ →₀ ℕ := δ.mapRange Int.toNat rfl
  let δNeg : ℕ →₀ ℕ := (-δ).mapRange Int.toNat rfl
  have hδ_split : δ = natToIntFinsupp δPos - natToIntFinsupp δNeg := by
    ext k
    simp only [Finsupp.sub_apply, natToIntFinsupp_apply, δPos, δNeg, Finsupp.mapRange_apply,
      Finsupp.neg_apply]
    omega
  have hPos_p : IsZPolyPthPower p (MvPolynomial.monomial δPos (1 : K)) := by
    intro d hd k
    have hde : d = δPos := by
      have h1 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_monomial] at h1
      by_contra hne; exact h1 (by simp [Ne.symm hne])
    rw [hde]
    obtain ⟨q, hq⟩ := hδ_dvd k
    simp only [δPos, Finsupp.mapRange_apply, hq]
    by_cases hq0 : 0 ≤ q
    · have hq' : (p : ℤ) * q = ((p * Int.toNat q : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hq0]
      rw [hq', Int.toNat_natCast]
      exact dvd_mul_right p _
    · have : Int.toNat ((p : ℤ) * q) = 0 := by
        have : (p : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) (by omega)
        omega
      rw [this]; exact dvd_zero p
  have hNeg_p : IsZPolyPthPower p (MvPolynomial.monomial δNeg (1 : K)) := by
    intro d hd k
    have hde : d = δNeg := by
      have h1 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_monomial] at h1
      by_contra hne; exact h1 (by simp [Ne.symm hne])
    rw [hde]
    obtain ⟨q, hq⟩ := hδ_dvd k
    simp only [δNeg, Finsupp.mapRange_apply, Finsupp.neg_apply, hq]
    by_cases hq0 : q ≤ 0
    · have hq' : -((p : ℤ) * q) = ((p * Int.toNat (-q) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ -q)]; ring
      rw [hq', Int.toNat_natCast]
      exact dvd_mul_right p _
    · have : Int.toNat (-((p : ℤ) * q)) = 0 := by
        have : -((p : ℤ) * q) ≤ 0 := by nlinarith [hp.pos]
        omega
      rw [this]; exact dvd_zero p
  have hmon_ne : MvPolynomial.monomial δNeg (1 : K) ≠ 0 := by
    intro h0
    have := congrArg (fun P : ZPoly K => P.coeff δNeg) h0
    simp at this
  refine ⟨zMonom K δ, zMonom_ne_zero K δ, ?_, ?_⟩
  · refine ⟨MvPolynomial.monomial δPos 1, MvPolynomial.monomial δNeg 1, hmon_ne, hPos_p, hNeg_p, ?_⟩
    rw [hδ_split, zMonom_sub, zMonom_natToIntFinsupp, zMonom_natToIntFinsupp, div_eq_mul_inv]
  · rw [← zMonom_add]
    congr 1
    simp [δ]

/-! ### Part 3: Action of Operators on `ℛ`, `lem:66mon`, `lem:monomials`, and `prop:Euler` -/

/-- Coefficient of `HahnSeries.single a c * g` at `m`. -/
lemma hahn_coeff_single_mul {K : Type*} [Field K] (a : ℤ) (c : ZField K) (g : ZLaurent K) (m : ℤ) :
    (HahnSeries.single a c * g).coeff m = c * g.coeff (m - a) := by
  rw [HahnSeries.coeff_mul]
  by_cases hc : c = 0
  · subst hc
    rw [zero_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp
  · by_cases hg : g.coeff (m - a) = 0
    · rw [hg, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases Finset.mem_antidiagonal.mp hp with ⟨h1, h2, h3⟩
      have hp1 : p.1 = a := by
        by_contra hne
        exact h1 (by simp [hne])
      have hp2 : p.2 = m - a := by omega
      exact absurd (hp2 ▸ hg) h2
    · have hmem : (a, m - a) ∈ Finset.antidiagonal (HahnSeries.single a c).isPWO_support g.isPWO_support m :=
        Finset.mem_antidiagonal.mpr ⟨by simp [hc], hg, by ring⟩
      rw [Finset.sum_eq_single (a, m - a)]
      · simp
      · intro p hp hne
        rcases Finset.mem_antidiagonal.mp hp with ⟨h1, _, h3⟩
        have hp1 : p.1 = a := by
          by_contra hne1
          exact h1 (by simp [hne1])
        have hp2 : p.2 = m - a := by omega
        exact absurd (Prod.ext hp1 hp2) hne
      · intro hn; exact absurd hmem hn

/-- Sum of `HahnSeries.single k (F i)` equals `HahnSeries.single k (∑ i, F i)`. -/
lemma hahn_single_sum {K : Type*} [Field K] {ι : Type*} (k : ℤ) (s : Finset ι) (F : ι → ZField K) :
    ∑ i ∈ s, HahnSeries.single k (F i) = HahnSeries.single k (∑ i ∈ s, F i) := by
  ext m
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_single]
  by_cases hm : m = k
  · subst hm; simp
  · simp [hm]

/-- Coefficient of `g * HahnSeries.single a c` at `m`. -/
lemma hahn_coeff_mul_single {K : Type*} [Field K] (g : ZLaurent K) (a : ℤ) (c : ZField K) (m : ℤ) :
    (g * HahnSeries.single a c).coeff m = g.coeff (m - a) * c := by
  rw [mul_comm, hahn_coeff_single_mul, mul_comm]

lemma epcDeriv_iterate_mul_const {K : Type*} [Field K] {c : EulerPrimClosure K}
    (hc : c ∈ epcConstants K) :
    ∀ (j : ℕ) (y : EulerPrimClosure K),
      (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (c * y) =
        c * (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] y := by
  intro j
  induction j with
  | zero => intro y; simp
  | succ j ih =>
    intro y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih y, Derivation.leibniz,
      show epcDeriv c = 0 from hc, smul_zero, add_zero, smul_eq_mul]

/-- `epcApplyOp L` is `𝒞`-linear on `ℛ`! -/
lemma epcApplyOp_mul_const {K : Type*} [Field K] (L : ShiftZeroDiffOp K)
    {c : EulerPrimClosure K} (hc : c ∈ epcConstants K) (y : EulerPrimClosure K) :
    epcApplyOp L (c * y) = c * epcApplyOp L y := by
  simp only [epcApplyOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [epcDeriv_iterate_mul_const hc j y]
  ring

lemma epcCoeffSeries_initialForm {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (j : ℕ) :
    epcCoeffSeries L.initialForm j =
      epcTerm 0 (HahnSeries.single 0 (algebraMap K (ZField K) (L.coeff 0 j))) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro ρ
  by_cases hρ : (0 : K) = ρ
  · subst hρ
    rw [epcCoeffSeries, epcTerm_coeff_eq, epcTerm_coeff_eq]
    ext k
    simp only [HahnSeries.coeff_single, ShiftZeroDiffOp.initialForm]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hnn : 0 ≤ k
      · have htn : k.toNat ≠ 0 := by omega
        simp [hnn, htn, hk]
      · simp [hnn, hk]
  · rw [epcCoeffSeries, epcTerm_coeff_ne hρ, epcTerm_coeff_ne hρ]

lemma epcDeriv_single_term {K : Type*} [Field K] (ρ : K) (k : ℤ) (f : ZField K) :
    epcDeriv (epcTerm ρ (HahnSeries.single k f)) =
      epcTerm ρ (HahnSeries.single (k - 1) ((ρ + (k : K)) • f + zEulerDeriv f)) := by
  change epcXInv K * epcEulerDeriv (epcTerm ρ (HahnSeries.single k f)) = _
  rw [epcEulerDeriv_epcTerm, epcXInv, epcTerm, epcTerm, AddMonoidAlgebra.single_mul_single,
    zero_add]
  congr 1
  ext m
  rw [hahn_coeff_single_mul, HahnSeries.coeff_add, zLaurentEulerDeriv_coeff,
    HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single, one_mul]
  by_cases hm : m = k - 1
  · subst hm
    have hm' : k - 1 - (-1) = k := by ring
    simp only [↓reduceIte, hm', add_smul]
    abel
  · have hm' : m + 1 ≠ k := by omega
    simp [hm, hm']

/-- **`arXiv:2307.01712`, Lemma `lem:66mon` (generalized to any `f ∈ K(z)`)**:
`∂^j (t^ρ x^k f) = t^ρ x^{k - j} ∑_{l=0}^j (s^{\underline j})^{[l]}(ρ + k) · δ_z^l(f)`. -/
theorem epcDeriv_iterate_term {K : Type*} [Field K] (ρ : K) (k : ℤ) (f : ZField K) :
    ∀ j : ℕ,
      (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j]
        (epcTerm ρ (HahnSeries.single k f)) =
      epcTerm ρ (HahnSeries.single (k - (j : ℤ))
        (∑ l ∈ range (j + 1),
          ((hasseDeriv l (fallingPoly K j)).eval (ρ + (k : K))) •
            (zEulerDeriv : ZField K → ZField K)^[l] f)) := by
  intro j
  induction j with
  | zero =>
    simp [hasseDeriv_zero, fallingPoly_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, epcDeriv_single_term]
    congr 1
    have hsub : k - (j : ℤ) - 1 = k - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub]
    congr 1
    rw [Finset.smul_sum, map_sum]
    have h1 : ∀ l : ℕ,
        (ρ + ((k - (j : ℤ) : ℤ) : K)) •
          (((hasseDeriv l (fallingPoly K j)).eval (ρ + (k : K))) •
            (zEulerDeriv : ZField K → ZField K)^[l] f) =
        (((hasseDeriv l (fallingPoly K j)).eval (ρ + (k : K))) * (ρ + (k : K) - (j : K))) •
          (zEulerDeriv : ZField K → ZField K)^[l] f := fun l => by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h2 : ∀ l : ℕ,
        zEulerDeriv (((hasseDeriv l (fallingPoly K j)).eval (ρ + (k : K))) •
          (zEulerDeriv : ZField K → ZField K)^[l] f) =
        ((hasseDeriv l (fallingPoly K j)).eval (ρ + (k : K))) •
          (zEulerDeriv : ZField K → ZField K)^[l + 1] f := fun l => by
      rw [zEulerDeriv.map_smul, Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_congr rfl fun l _ => h2 l]
    let a : K := ρ + (k : K)
    rw [Finset.sum_range_succ' (fun l =>
      ((hasseDeriv l (fallingPoly K j)).eval a * (a - (j : K))) •
        (zEulerDeriv : ZField K → ZField K)^[l] f) j]
    rw [Finset.sum_range_succ (fun l =>
      ((hasseDeriv l (fallingPoly K j)).eval a) •
        (zEulerDeriv : ZField K → ZField K)^[l + 1] f) j]
    rw [Finset.sum_range_succ' (fun l =>
      ((hasseDeriv l (fallingPoly K (j + 1))).eval a) •
        (zEulerDeriv : ZField K → ZField K)^[l] f) (j + 1)]
    rw [Finset.sum_range_succ (fun l =>
      ((hasseDeriv (l + 1) (fallingPoly K (j + 1))).eval a) •
        (zEulerDeriv : ZField K → ZField K)^[l + 1] f) j]
    have hzero_term :
        ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) •
          (zEulerDeriv : ZField K → ZField K)^[0] f =
        ((hasseDeriv 0 (fallingPoly K (j + 1))).eval a) •
          (zEulerDeriv : ZField K → ZField K)^[0] f := by
      simp [hasseDeriv_zero, fallingPoly_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X]
    have htop_term :
        ((hasseDeriv j (fallingPoly K j)).eval a) •
          (zEulerDeriv : ZField K → ZField K)^[j + 1] f =
        ((hasseDeriv (j + 1) (fallingPoly K (j + 1))).eval a) •
          (zEulerDeriv : ZField K → ZField K)^[j + 1] f := by
      have hrec := congrArg (Polynomial.eval a) (hasseDeriv_falling_recurrence (K := K) j j)
      have hvan : hasseDeriv (j + 1) (fallingPoly K j) = 0 :=
        hasseDeriv_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; omega)
      rw [hvan, zero_mul, add_zero] at hrec
      rw [hrec]
    have hmid :
        (∑ l ∈ range j,
          ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) •
            (zEulerDeriv : ZField K → ZField K)^[l + 1] f) +
        (∑ l ∈ range j,
          ((hasseDeriv l (fallingPoly K j)).eval a) •
            (zEulerDeriv : ZField K → ZField K)^[l + 1] f) =
        ∑ l ∈ range j,
          ((hasseDeriv (l + 1) (fallingPoly K (j + 1))).eval a) •
            (zEulerDeriv : ZField K → ZField K)^[l + 1] f := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hrec := congrArg (Polynomial.eval a) (hasseDeriv_falling_recurrence (K := K) j l)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hrec
      rw [← add_smul, add_comm, hrec]
    calc
      ((∑ l ∈ range j,
          ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) •
            (zEulerDeriv : ZField K → ZField K)^[l + 1] f) +
        ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) •
          (zEulerDeriv : ZField K → ZField K)^[0] f) +
      ((∑ l ∈ range j,
          ((hasseDeriv l (fallingPoly K j)).eval a) •
            (zEulerDeriv : ZField K → ZField K)^[l + 1] f) +
        ((hasseDeriv j (fallingPoly K j)).eval a) •
          (zEulerDeriv : ZField K → ZField K)^[j + 1] f)
      _ = ((∑ l ∈ range j,
            ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l + 1] f) +
           (∑ l ∈ range j,
            ((hasseDeriv l (fallingPoly K j)).eval a) •
              (zEulerDeriv : ZField K → ZField K)^[l + 1] f)) +
          ((hasseDeriv j (fallingPoly K j)).eval a) •
            (zEulerDeriv : ZField K → ZField K)^[j + 1] f +
          ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) •
            (zEulerDeriv : ZField K → ZField K)^[0] f := by abel
      _ = _ := by rw [hmid, htop_term, hzero_term]

lemma epcX_pow {K : Type*} [Field K] (j : ℕ) :
    (epcX K) ^ j = epcTerm 0 (HahnSeries.single (j : ℤ) 1) := by
  induction j with
  | zero =>
    change 1 = AddMonoidAlgebra.single (0 : K) (HahnSeries.single 0 (1 : ZField K))
    rfl
  | succ j ih =>
    rw [pow_succ, ih, epcX]
    unfold epcTerm
    rw [AddMonoidAlgebra.single_mul_single, add_zero,
      HahnSeries.single_mul_single, mul_one, Nat.cast_succ]

/-- Euler action on `ZField K` at exponent `a`:
`eulerZFieldOp L a f = ∑_{l=0}^{L.order} χ_L^{[l]}(a) • δ_z^l(f)`. -/
def eulerZFieldOp {K : Type*} [Field K] (L : ShiftZeroDiffOp K) (a : K) :
    ZField K →ₗ[K] ZField K where
  toFun f := ∑ l ∈ range (L.order + 1),
    ((hasseDeriv l (indicialPoly L)).eval a) • (zEulerDeriv : ZField K → ZField K)^[l] f
  map_add' f g := by
    have hiter : ∀ l : ℕ,
        (zEulerDeriv : ZField K → ZField K)^[l] (f + g) =
        (zEulerDeriv : ZField K → ZField K)^[l] f + (zEulerDeriv : ZField K → ZField K)^[l] g := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    simp_rw [hiter, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    have hiter : ∀ l : ℕ,
        (zEulerDeriv : ZField K → ZField K)^[l] (c • f) =
        c • (zEulerDeriv : ZField K → ZField K)^[l] f := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          zEulerDeriv.map_smul]
    simp_rw [RingHom.id_apply, hiter, smul_comm _ c, Finset.smul_sum]

/-- **`arXiv:2307.01712`, Lemma `lem:monomials`**:
for any Euler operator `L₀ = L.initialForm`, `ρ ∈ K`, `k ∈ ℤ`, `f ∈ K(z)`:
`L₀(t^ρ x^k f) = t^ρ x^k · ∑_{l=0}^{L.order} χ_L^{[l]}(ρ + k) · δ_z^l(f)`. -/
theorem epcApplyOp_initialForm_term {K : Type*} [Field K] (L : ShiftZeroDiffOp K)
    (ρ : K) (k : ℤ) (f : ZField K) :
    epcApplyOp L.initialForm (epcTerm ρ (HahnSeries.single k f)) =
      epcTerm ρ (HahnSeries.single k (eulerZFieldOp L (ρ + (k : K)) f)) := by
  simp only [epcApplyOp, eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ j ∈ range (L.order + 1),
      epcCoeffSeries L.initialForm j * (epcX K) ^ j *
        (epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j]
          (epcTerm ρ (HahnSeries.single k f)) =
      epcTerm ρ (HahnSeries.single k
        (∑ l ∈ range (L.order + 1),
          (L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (ρ + (k : K))) •
            (zEulerDeriv : ZField K → ZField K)^[l] f)) := by
    intro j hj
    have hjle : j ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [epcCoeffSeries_initialForm, epcX_pow, epcDeriv_iterate_term]
    unfold epcTerm
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      zero_add, zero_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      zero_add, mul_one, add_sub_cancel]
    congr 2
    rw [← Algebra.smul_def, Finset.smul_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_).trans
      (Finset.sum_congr rfl fun l _ => by rw [smul_smul])
    have hgt : j < l := by simp only [Finset.mem_range] at hl; omega
    have hvan : hasseDeriv l (fallingPoly K j) = 0 :=
      hasseDeriv_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; exact hgt)
    simp [hvan]
  change ∑ j ∈ range (L.order + 1), _ = _
  rw [Finset.sum_congr rfl hterm, epcTerm_sum]
  congr 1
  rw [hahn_single_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  unfold indicialPoly
  rw [hasseDeriv_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hasseDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- Coordinatewise action of `L₀ = L.initialForm` on any element `y ∈ ℛ`:
`((L₀ y).coeff ρ).coeff k = eulerZFieldOp L (ρ + k) ((y.coeff ρ).coeff k)`. -/
theorem epcApplyOp_initialForm_coeff {K : Type*} [Field K] (L : ShiftZeroDiffOp K)
    (y : EulerPrimClosure K) (ρ : K) (k : ℤ) :
    ((epcApplyOp L.initialForm y).coeff ρ).coeff k =
      eulerZFieldOp L (ρ + (k : K)) ((y.coeff ρ).coeff k) := by
  classical
  -- First prove on a single Laurent series `epcTerm σ g`
  have hsingle_series : ∀ (σ : K) (g : ZLaurent K),
      ((epcApplyOp L.initialForm (epcTerm σ g)).coeff ρ).coeff k =
        if σ = ρ then eulerZFieldOp L (ρ + (k : K)) (g.coeff k) else 0 := by
    intro σ g
    -- Express `epcDeriv` coordinatewise on `epcTerm σ g`
    have hderiv_iter : ∀ (j : ℕ) (γ : K) (m : ℤ),
        (((epcDeriv : EulerPrimClosure K → EulerPrimClosure K)^[j] (epcTerm σ g)).coeff γ).coeff m =
          if σ = γ then
            ∑ l ∈ range (j + 1),
              ((hasseDeriv l (fallingPoly K j)).eval (σ + ((m + (j : ℤ)) : K))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (m + (j : ℤ)))
          else 0 := by
      intro j
      induction j with
      | zero =>
        intro γ m
        by_cases h : σ = γ
        · subst h; simp [epcTerm, hasseDeriv_zero, fallingPoly_zero]
        · simp [epcTerm, AddMonoidAlgebra.coeff_single, h]
      | succ j ih =>
        intro γ m
        rw [Function.iterate_succ_apply']
        have hstep : ∀ (z : EulerPrimClosure K),
            ((epcDeriv z).coeff γ).coeff m =
              (γ + ((m + 1 : ℤ) : K)) • ((z.coeff γ).coeff (m + 1)) +
              zEulerDeriv ((z.coeff γ).coeff (m + 1)) := by
          intro z
          change ((epcXInv K * epcEulerDeriv z).coeff γ).coeff m = _
          have hmul_xinv : ∀ w : EulerPrimClosure K,
              ((epcXInv K * w).coeff γ).coeff m = (w.coeff γ).coeff (m + 1) := by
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
            HahnSeries.coeff_smul, add_smul]
          abel
        rw [hstep, ih γ (m + 1)]
        by_cases h : σ = γ
        · subst h
          simp only [↓reduceIte]
          have hadd : m + 1 + (j : ℤ) = m + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hadd]
          let a : K := σ + ((m + ((j + 1 : ℕ) : ℤ)) : K)
          have ha_eq : σ + (((m + 1 : ℤ) : K) + (((j : ℕ) : ℤ) : K)) = a := by
            simp only [a]; push_cast; ring
          have ha_sub : σ + ((m + 1 : ℤ) : K) = a - (j : K) := by
            simp only [a]; push_cast; ring
          rw [ha_sub, Finset.smul_sum, map_sum]
          have h1 : ∀ l : ℕ,
              (a - (j : K)) • (((hasseDeriv l (fallingPoly K j)).eval (σ + (((m + 1 : ℤ) : K) + (((j : ℕ) : ℤ) : K)))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (m + ((j + 1 : ℕ) : ℤ)))) =
              (((hasseDeriv l (fallingPoly K j)).eval a) * (a - (j : K))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (m + ((j + 1 : ℕ) : ℤ))) := fun l => by
            rw [ha_eq, smul_smul, mul_comm]
          have h2 : ∀ l : ℕ,
              zEulerDeriv (((hasseDeriv l (fallingPoly K j)).eval (σ + (((m + 1 : ℤ) : K) + (((j : ℕ) : ℤ) : K)))) •
                (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (m + ((j + 1 : ℕ) : ℤ)))) =
              ((hasseDeriv l (fallingPoly K j)).eval a) •
                (zEulerDeriv : ZField K → ZField K)^[l + 1] (g.coeff (m + ((j + 1 : ℕ) : ℤ))) := fun l => by
            rw [ha_eq, zEulerDeriv.map_smul, Function.iterate_succ_apply']
          rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_congr rfl fun l _ => h2 l]
          let F : ℕ → ZField K := fun l =>
            (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff (m + ((j + 1 : ℕ) : ℤ)))
          rw [Finset.sum_range_succ' (fun l => ((hasseDeriv l (fallingPoly K j)).eval a * (a - (j : K))) • F l) j,
            Finset.sum_range_succ (fun l => ((hasseDeriv l (fallingPoly K j)).eval a) • F (l + 1)) j,
            Finset.sum_range_succ' (fun l => ((hasseDeriv l (fallingPoly K (j + 1))).eval a) • F l) (j + 1),
            Finset.sum_range_succ (fun l => ((hasseDeriv (l + 1) (fallingPoly K (j + 1))).eval a) • F (l + 1)) j]
          have hzero_term :
              ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) • F 0 =
              ((hasseDeriv 0 (fallingPoly K (j + 1))).eval a) • F 0 := by
            simp [hasseDeriv_zero, fallingPoly_succ, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X]
          have htop_term :
              ((hasseDeriv j (fallingPoly K j)).eval a) • F (j + 1) =
              ((hasseDeriv (j + 1) (fallingPoly K (j + 1))).eval a) • F (j + 1) := by
            have hrec := congrArg (Polynomial.eval a) (hasseDeriv_falling_recurrence (K := K) j j)
            have hvan : hasseDeriv (j + 1) (fallingPoly K j) = 0 :=
              hasseDeriv_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; omega)
            rw [hvan, zero_mul, add_zero] at hrec
            rw [hrec]
          have hmid :
              (∑ l ∈ range j, ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) • F (l + 1)) +
              (∑ l ∈ range j, ((hasseDeriv l (fallingPoly K j)).eval a) • F (l + 1)) =
              ∑ l ∈ range j, ((hasseDeriv (l + 1) (fallingPoly K (j + 1))).eval a) • F (l + 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hrec := congrArg (Polynomial.eval a) (hasseDeriv_falling_recurrence (K := K) j l)
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hrec
            rw [← add_smul, add_comm, hrec]
          calc
            ((∑ l ∈ range j, ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) • F (l + 1)) +
              ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) • F 0) +
            ((∑ l ∈ range j, ((hasseDeriv l (fallingPoly K j)).eval a) • F (l + 1)) +
              ((hasseDeriv j (fallingPoly K j)).eval a) • F (j + 1))
            _ = ((∑ l ∈ range j, ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) • F (l + 1)) +
                 (∑ l ∈ range j, ((hasseDeriv l (fallingPoly K j)).eval a) • F (l + 1))) +
                ((hasseDeriv j (fallingPoly K j)).eval a) • F (j + 1) +
                ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) • F 0 := by abel
            _ = _ := by rw [hmid, htop_term, hzero_term]
        · simp [h]
    -- Now combine over `j ∈ range (L.order + 1)`
    simp only [epcApplyOp, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
    have hmul_c : ∀ (j : ℕ) (w : EulerPrimClosure K),
        ((epcCoeffSeries L.initialForm j * (epcX K) ^ j * w).coeff ρ).coeff k =
          L.coeff 0 j • ((w.coeff ρ).coeff (k - (j : ℤ))) := by
      intro j w
      rw [epcCoeffSeries_initialForm, epcX_pow, epcTerm, epcTerm, AddMonoidAlgebra.single_mul_single,
        zero_add, HahnSeries.single_mul_single, zero_add, mul_one]
      have hw : w = ∑ τ ∈ w.coeff.support, epcTerm τ (w.coeff τ) :=
        (AddMonoidAlgebra.sum_coeff_single w).symm
      conv_lhs => rw [hw, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [HahnSeries.coeff_sum]
      by_cases hρ : ρ ∈ w.coeff.support
      · rw [Finset.sum_eq_single ρ]
        · unfold epcTerm
          rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same, hahn_coeff_single_mul, Algebra.smul_def]
        · intro τ _ hne
          unfold epcTerm
          rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hne.symm, HahnSeries.coeff_zero]
        · intro hn; exact absurd hρ hn
      · rw [Finsupp.notMem_support_iff.mp hρ, HahnSeries.coeff_zero, smul_zero]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        have hne : ρ ≠ τ := fun heq => hρ (heq ▸ hτ)
        unfold epcTerm
        rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hne, HahnSeries.coeff_zero]
    simp_rw [hmul_c, hderiv_iter]
    by_cases h : σ = ρ
    · subst h
      simp only [↓reduceIte, sub_add_cancel]
      have hpad : ∀ j ∈ range (L.order + 1),
          L.coeff 0 j • (∑ l ∈ range (j + 1),
            ((hasseDeriv l (fallingPoly K j)).eval (σ + (k : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff k)) =
          ∑ l ∈ range (L.order + 1),
            (L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (σ + (k : K))) •
              (zEulerDeriv : ZField K → ZField K)^[l] (g.coeff k) := by
        intro j hj
        have hjle : j ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.smul_sum]
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_).trans
          (Finset.sum_congr rfl fun l _ => by rw [smul_smul])
        have hgt : j < l := by simp only [Finset.mem_range] at hl; omega
        have hvan : hasseDeriv l (fallingPoly K j) = 0 :=
          hasseDeriv_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; exact hgt)
        simp [hvan]
      change ∑ j ∈ range (L.order + 1), _ = _
      have hkj : ∀ j : ℕ, ((k - (j : ℤ) : ℤ) : K) + ((j : ℤ) : K) = (k : K) := fun j => by
        push_cast; ring
      simp_rw [hkj]
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      unfold indicialPoly
      rw [hasseDeriv_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hasseDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    · simp [h]
  -- Decompose arbitrary `y = ∑ σ ∈ y.coeff.support, epcTerm σ (y.coeff σ)`
  have hy : y = ∑ σ ∈ y.coeff.support, epcTerm σ (y.coeff σ) :=
    (AddMonoidAlgebra.sum_coeff_single y).symm
  conv_lhs => rw [hy, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [HahnSeries.coeff_sum]
  simp_rw [hsingle_series]
  by_cases hρ : ρ ∈ y.coeff.support
  · rw [Finset.sum_eq_single ρ]
    · simp
    · intro σ _ hne; simp [hne]
    · intro hn; exact absurd hρ hn
  · rw [Finsupp.notMem_support_iff.mp hρ, HahnSeries.coeff_zero, map_zero]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne : σ ≠ ρ := fun heq => hρ (heq ▸ hσ)
    simp [hne]

/-- Kernel of `eulerZFieldOp L a` inside `ZField K` in characteristic `p`:
every solution is a `K(z^p)`-linear combination of `{z^{i^*} | i < mult(χ_L, a)}`. -/
theorem eulerZFieldOp_eq_zero_iff {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (a : K) (f : ZField K) :
    eulerZFieldOp L a f = 0 ↔
      ∃ c : ℕ → ZField K,
        (∀ i < (indicialPoly L).rootMultiplicity a, IsZFieldPthPower p (c i)) ∧
        f = ∑ i ∈ range ((indicialPoly L).rootMultiplicity a), c i * zMonom K (starIdx p i) := by
  classical
  have hp : p.Prime := Fact.out
  set m := (indicialPoly L).rootMultiplicity a
  have hconst_deriv : ∀ {g : ZField K}, IsZFieldPthPower p g → zEulerDeriv g = 0 := by
    intro g hg
    by_cases hg0 : g = 0
    · rw [hg0, map_zero]
    · have h := (zEulerDeriv_add_smul_eq_zero_iff (p := p) hg0 0).mpr ⟨rfl, hg⟩
      simpa using h
  have hconst_iter : ∀ {g : ZField K}, IsZFieldPthPower p g → ∀ (l : ℕ) (x : ZField K),
      (zEulerDeriv : ZField K → ZField K)^[l] (g * x) =
        g * (zEulerDeriv : ZField K → ZField K)^[l] x := by
    intro g hg l
    induction l with
    | zero => intro x; simp
    | succ l ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x, Derivation.leibniz,
        hconst_deriv hg, smul_zero, add_zero, smul_eq_mul]
  have hconst_euler : ∀ {g : ZField K}, IsZFieldPthPower p g → ∀ x : ZField K,
      eulerZFieldOp L a (g * x) = g * eulerZFieldOp L a x := by
    intro g hg x
    simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hconst_iter hg l x, mul_smul_comm]
  constructor
  · intro hf0
    obtain ⟨a₀, b, hb0, rfl⟩ := zField_eq_div f
    have hbF := algebraMap_zPoly_ne_zero (K := K) hb0
    let h : ZPoly K := a₀ * b ^ (p - 1)
    have hbp_p : IsZFieldPthPower p (algebraMap (ZPoly K) (ZField K) (b ^ p)) :=
      ⟨b ^ p, 1, one_ne_zero, isZPolyPthPower_pow_p (p := p) b, isZPolyPthPower_one p, by simp⟩
    have hbp_inv_p : IsZFieldPthPower p (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ :=
      ⟨1, b ^ p, pow_ne_zero p hb0, isZPolyPthPower_one p, isZPolyPthPower_pow_p (p := p) b,
        by rw [map_one, one_div]⟩
    have hf_eq : algebraMap (ZPoly K) (ZField K) a₀ / algebraMap (ZPoly K) (ZField K) b =
        (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ * algebraMap (ZPoly K) (ZField K) h := by
      simp only [h, map_mul, map_pow]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      field_simp [hbF]
      calc algebraMap (ZPoly K) (ZField K) a₀ * (algebraMap (ZPoly K) (ZField K) b) ^ p
          = algebraMap (ZPoly K) (ZField K) a₀ * (algebraMap (ZPoly K) (ZField K) b) ^ (p - 1 + 1) := by rw [hp1]
        _ = algebraMap (ZPoly K) (ZField K) a₀ * algebraMap (ZPoly K) (ZField K) b *
              (algebraMap (ZPoly K) (ZField K) b) ^ (p - 1) := by rw [pow_succ]; ring
    -- Expand `algebraMap h` into a `K(z^p)`-linear combination of `z^{i^*}`
    have h_alg : algebraMap (ZPoly K) (ZField K) h =
        ∑ d ∈ h.support, algebraMap K (ZField K) (h.coeff d) * zMonom K (natToIntFinsupp d) := by
      conv_lhs => rw [h.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show MvPolynomial.monomial d (h.coeff d) = MvPolynomial.C (h.coeff d) * MvPolynomial.monomial d 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, zMonom_natToIntFinsupp]
      rfl
    -- Group monomials of `h` by `i = eVal p (natToIntFinsupp d)`
    let Iset : Finset ℕ := h.support.image (fun d => eVal p (natToIntFinsupp d))
    have hmon_factor : ∀ d : ℕ →₀ ℕ, ∃ w : ZField K,
        IsZFieldPthPower p w ∧
        algebraMap K (ZField K) (h.coeff d) * zMonom K (natToIntFinsupp d) =
          w * zMonom K (starIdx p (eVal p (natToIntFinsupp d))) := by
      intro d
      obtain ⟨c₀, _, hc₀p, hc₀eq⟩ := zMonom_eq_pthPower_mul_starIdx (K := K) (p := p) (natToIntFinsupp d)
      obtain ⟨u, v, hv0, hup, hvp, rfl⟩ := hc₀p
      refine ⟨algebraMap (ZPoly K) (ZField K) (MvPolynomial.C (h.coeff d) * u) /
          algebraMap (ZPoly K) (ZField K) v, ?_, ?_⟩
      · refine ⟨MvPolynomial.C (h.coeff d) * u, v, hv0, ?_, hvp, rfl⟩
        intro e he k
        have hC : IsZPolyPthPower p (MvPolynomial.C (h.coeff d) : ZPoly K) := by
          intro e' he' j
          have he'0 : e' = 0 := by
            have h1 := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_C] at h1
            by_contra hne; exact h1 (by simp [Ne.symm hne])
          rw [he'0, Finsupp.zero_apply]; exact dvd_zero p
        exact isZPolyPthPower_mul hC hup e he k
      · rw [hc₀eq, map_mul, ← mul_assoc, mul_div_assoc]
        rfl
    choose w hw_p hw_eq using hmon_factor
    let coeffH : ℕ → ZField K := fun i =>
      ∑ d ∈ h.support.filter (fun d => eVal p (natToIntFinsupp d) = i), w d
    have hIsPthPower_add : ∀ {x y : ZField K}, IsZFieldPthPower p x → IsZFieldPthPower p y →
        IsZFieldPthPower p (x + y) := by
      rintro x y ⟨a₁, b₁, hb₁, ha₁p, hb₁p, rfl⟩ ⟨a₂, b₂, hb₂, ha₂p, hb₂p, rfl⟩
      have hb₁F : algebraMap (ZPoly K) (ZField K) b₁ ≠ 0 := fun hz =>
        hb₁ (IsFractionRing.injective (ZPoly K) (ZField K) (by rw [map_zero]; exact hz))
      have hb₂F : algebraMap (ZPoly K) (ZField K) b₂ ≠ 0 := fun hz =>
        hb₂ (IsFractionRing.injective (ZPoly K) (ZField K) (by rw [map_zero]; exact hz))
      refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_,
        isZPolyPthPower_mul hb₁p hb₂p, ?_⟩
      · intro d hd k
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
        · exact isZPolyPthPower_mul ha₁p hb₂p d h1 k
        · exact isZPolyPthPower_mul ha₂p hb₁p d h2 k
      · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁F hb₂F,
          mul_comm (algebraMap (ZPoly K) (ZField K) b₁) (algebraMap (ZPoly K) (ZField K) a₂)]
    have hIsPthPower_zero : IsZFieldPthPower p (0 : ZField K) :=
      ⟨0, 1, one_ne_zero, fun _ hd => absurd hd (by simp), isZPolyPthPower_one p, by simp⟩
    have hIsPthPower_sum : ∀ (s : Finset (ℕ →₀ ℕ)) (g : (ℕ →₀ ℕ) → ZField K),
        (∀ j ∈ s, IsZFieldPthPower p (g j)) → IsZFieldPthPower p (∑ j ∈ s, g j) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using hIsPthPower_zero
      | insert x t hx ih =>
        rw [Finset.sum_insert hx]
        exact hIsPthPower_add (hg x (Finset.mem_insert_self x t))
          (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hIsPthPower_mul : ∀ {x y : ZField K}, IsZFieldPthPower p x → IsZFieldPthPower p y →
        IsZFieldPthPower p (x * y) := by
      rintro x y ⟨a₁, b₁, hb₁, ha₁p, hb₁p, rfl⟩ ⟨a₂, b₂, hb₂, ha₂p, hb₂p, rfl⟩
      exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, isZPolyPthPower_mul ha₁p ha₂p,
        isZPolyPthPower_mul hb₁p hb₂p, by rw [map_mul, map_mul, div_mul_div_comm]⟩
    have hcoeffH_p : ∀ i : ℕ, IsZFieldPthPower p (coeffH i) := fun i =>
      hIsPthPower_sum _ _ fun d _ => hw_p d
    have hh_decomp : algebraMap (ZPoly K) (ZField K) h =
        ∑ i ∈ Iset, coeffH i * zMonom K (starIdx p i) := by
      rw [h_alg, Finset.sum_congr rfl fun d _ => hw_eq d]
      symm
      calc ∑ i ∈ Iset, coeffH i * zMonom K (starIdx p i)
          = ∑ i ∈ Iset, ∑ d ∈ h.support.filter (fun d => eVal p (natToIntFinsupp d) = i),
              w d * zMonom K (starIdx p i) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        _ = ∑ i ∈ Iset, ∑ d ∈ h.support.filter (fun d => eVal p (natToIntFinsupp d) = i),
              w d * zMonom K (starIdx p (eVal p (natToIntFinsupp d))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d hd => ?_
            rw [(Finset.mem_filter.mp hd).2]
        _ = ∑ d ∈ h.support, w d * zMonom K (starIdx p (eVal p (natToIntFinsupp d))) :=
            Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem _ hd) _
    -- Apply `eulerZFieldOp L a` to `algebraMap h = (b^p) * f`, which vanishes!
    have hh_ker : eulerZFieldOp L a (algebraMap (ZPoly K) (ZField K) h) = 0 := by
      have h1 : algebraMap (ZPoly K) (ZField K) h =
          algebraMap (ZPoly K) (ZField K) (b ^ p) *
            (algebraMap (ZPoly K) (ZField K) a₀ / algebraMap (ZPoly K) (ZField K) b) := by
        rw [hf_eq, ← mul_assoc, mul_inv_cancel₀ (by rw [map_pow]; exact pow_ne_zero p hbF), one_mul]
      rw [h1, hconst_euler hbp_p, hf0, mul_zero]
    -- Show `coeffH i = 0` for every `i ∈ Iset` with `m ≤ i` by contradiction on max such `i`
    have hvan_high : ∀ i ∈ Iset, m ≤ i → coeffH i = 0 := by
      by_contra hnot
      push Not at hnot
      let High := Iset.filter (fun i => m ≤ i ∧ coeffH i ≠ 0)
      have hHigh_ne : High.Nonempty := by
        obtain ⟨i, hi, hmi, hci⟩ := hnot
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmi, hci⟩⟩
      obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image High id hHigh_ne
      have hM_I : M ∈ Iset := (Finset.mem_filter.mp hM_mem).1
      have hM_ge : m ≤ M := (Finset.mem_filter.mp hM_mem).2.1
      have hM_ne : coeffH M ≠ 0 := (Finset.mem_filter.mp hM_mem).2.2
      -- Expand `0 = eulerZFieldOp L a (∑ i ∈ Iset, coeffH i * z^{i^*})`
      -- Every term with `i < M` or `l > m` lies in `K(z^p)`-span of `z^{j^*}` with `j < M - m`!
      have hspan_Kzp : ∀ (N : ℕ) (x : ZField K), x ∈ EValLT K p N →
          ∃ g : ℕ → ZField K, (∀ j < N, IsZFieldPthPower p (g j)) ∧
            x = ∑ j ∈ range N, g j * zMonom K (starIdx p j) := by
        intro N x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨γ, hγ, rfl⟩
          obtain ⟨c₀, _, hc₀p, hc₀eq⟩ := zMonom_eq_pthPower_mul_starIdx (K := K) (p := p) γ
          refine ⟨fun j => if j = eVal p γ then c₀ else 0, fun j _ => ?_, ?_⟩
          · dsimp only; split_ifs; exact hc₀p; exact hIsPthPower_zero
          · rw [Finset.sum_eq_single (eVal p γ)]
            · simp [hc₀eq]
            · intro j _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hγ) hnot
        · exact ⟨fun _ => 0, fun _ _ => hIsPthPower_zero, by simp⟩
        · rintro _ _ _ _ ⟨g₁, hg₁p, rfl⟩ ⟨g₂, hg₂p, rfl⟩
          exact ⟨fun j => g₁ j + g₂ j, fun j hj => hIsPthPower_add (hg₁p j hj) (hg₂p j hj),
            by simp [add_mul, Finset.sum_add_distrib]⟩
        · rintro c _ _ ⟨g, hgp, rfl⟩
          have hcK : IsZFieldPthPower p (algebraMap K (ZField K) c) :=
            ⟨MvPolynomial.C c, 1, one_ne_zero, fun d hd k => by
              have hd0 : d = 0 := by
                have h1 := MvPolynomial.mem_support_iff.mp hd
                rw [MvPolynomial.coeff_C] at h1
                by_contra hne; exact h1 (by simp [Ne.symm hne])
              rw [hd0, Finsupp.zero_apply]; exact dvd_zero p,
              isZPolyPthPower_one p, by rw [map_one, div_one]; rfl⟩
          refine ⟨fun j => algebraMap K (ZField K) c * g j,
            fun j hj => hIsPthPower_mul hcK (hgp j hj), ?_⟩
          rw [Algebra.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      -- Express `eulerZFieldOp L a (z^{i^*})` for every `i ∈ Iset`:
      have hlt_eval : ∀ (i : ℕ) (l : ℕ), m ≤ l →
          (i < M ∨ m < l) → i ≤ M →
          (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (starIdx p i)) ∈ EValLT K p (M - m) := by
        intro i l hml hor hiM
        have hmem : ∀ (r : ℕ) (y : ZField K) (B : ℕ), y ∈ EValLT K p B →
            (zEulerDeriv : ZField K → ZField K)^[r] y ∈ EValLT K p (B - r) := by
          intro r
          induction r with
          | zero => intro y B hy; simpa using hy
          | succ r ihr =>
            intro y B hy
            rw [Function.iterate_succ_apply']
            have := zEulerDeriv_mem_eValLT (K := K) (p := p) (ihr y B hy)
            rwa [Nat.sub_sub] at this
        have hstart : zMonom K (starIdx p i) ∈ EValLT K p (i + 1) :=
          Submodule.subset_span ⟨starIdx p i, by rw [eVal_starIdx hp]; omega, rfl⟩
        have hres := hmem l _ (i + 1) hstart
        refine Submodule.span_mono (fun x hx => ?_) hres
        rcases hx with ⟨γ, hγ, rfl⟩
        refine ⟨γ, ?_, rfl⟩
        rcases hor with hlt | hgt <;> omega
      -- Extract top term from `(M, m)`
      have hm_le : m ≤ L.order := by
        have h1 : m ≤ (indicialPoly L).natDegree := by
          change (indicialPoly L).rootMultiplicity a ≤ (indicialPoly L).natDegree
          rw [← Polynomial.count_roots]
          exact (Multiset.count_le_card a _).trans (Polynomial.card_roots' _)
        exact h1.trans (natDegree_indicialPoly_le L)
      obtain ⟨cLead, hcLead_ne, heLead, RLead, hRLead, hM_step⟩ :=
        zEulerDeriv_iterate_zMonom_lead (K := K) (p := p) (starIdx p M) m
          (by rw [eVal_starIdx hp]; exact hM_ge)
      rw [eVal_starIdx hp] at heLead hRLead
      obtain ⟨wLead, hwLead_ne, hwLead_p, hwLead_eq⟩ :=
        zMonom_eq_pthPower_mul_starIdx (K := K) (p := p) ((leadStep p)^[m] (starIdx p M))
      rw [heLead] at hwLead_eq
      -- Show every other piece in `hh_ker` is a `K(z^p)`-sum over `range (M - m)`
      have hrem_span : ∀ i ∈ Iset, ∃ g : ℕ → ZField K,
          (∀ j < M - m, IsZFieldPthPower p (g j)) ∧
          (if i = M then
            eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i)) -
              (coeffH M * algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead) * wLead) *
                zMonom K (starIdx p (M - m))
           else eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i))) =
            ∑ j ∈ range (M - m), g j * zMonom K (starIdx p j) := by
        intro i hi
        rw [hconst_euler (hcoeffH_p i)]
        by_cases hci0 : coeffH i = 0
        · by_cases hiM : i = M
          · exact absurd (hiM ▸ hci0) hM_ne
          · simp only [hiM, ↓reduceIte, hci0, zero_mul]
            exact ⟨fun _ => 0, fun _ _ => hIsPthPower_zero, by simp⟩
        · have hi_le_M : i ≤ M := by
            by_cases him : m ≤ i
            · exact hM_max i (Finset.mem_filter.mpr ⟨hi, him, hci0⟩)
            · omega
          by_cases hiM : i = M
          · subst hiM
            simp only [↓reduceIte]
            have heul : eulerZFieldOp L a (zMonom K (starIdx p i)) -
                algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead) * wLead *
                  zMonom K (starIdx p (i - m)) =
                ((hasseDeriv m (indicialPoly L)).eval a) • RLead +
                ∑ l ∈ (range (L.order + 1)).erase m,
                  ((hasseDeriv l (indicialPoly L)).eval a) •
                    (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (starIdx p i)) := by
              simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)),
                hM_step, smul_add, hwLead_eq, Algebra.smul_def, Algebra.smul_def, map_mul]
              ring
            have hrest_mem : ((hasseDeriv m (indicialPoly L)).eval a) • RLead +
                ∑ l ∈ (range (L.order + 1)).erase m,
                  ((hasseDeriv l (indicialPoly L)).eval a) •
                    (zEulerDeriv : ZField K → ZField K)^[l] (zMonom K (starIdx p i)) ∈
                EValLT K p (i - m) := by
              refine (EValLT K p (i - m)).add_mem ((EValLT K p _).smul_mem _ hRLead)
                (Submodule.sum_mem _ fun l hl => ?_)
              have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
              rcases lt_or_gt_of_ne hlm with hlt | hgt
              · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlt, zero_smul]
                exact (EValLT K p _).zero_mem
              · exact (EValLT K p _).smul_mem _ (hlt_eval i l (le_of_lt hgt) (Or.inr hgt) (le_refl i))
            obtain ⟨g, hgp, hgeq⟩ := hspan_Kzp (i - m) _ hrest_mem
            refine ⟨fun j => coeffH i * g j, fun j hj => hIsPthPower_mul (hcoeffH_p i) (hgp j hj), ?_⟩
            have hlhs : coeffH i * eulerZFieldOp L a (zMonom K (starIdx p i)) -
                coeffH i * algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead) *
                  wLead * zMonom K (starIdx p (i - m)) =
                coeffH i * (eulerZFieldOp L a (zMonom K (starIdx p i)) -
                  algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead) *
                    wLead * zMonom K (starIdx p (i - m))) := by ring
            rw [hlhs, heul, hgeq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · simp only [hiM, ↓reduceIte]
            have hi_lt : i < M := lt_of_le_of_ne hi_le_M hiM
            have hmem_eul : eulerZFieldOp L a (zMonom K (starIdx p i)) ∈ EValLT K p (M - m) := by
              simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
              refine Submodule.sum_mem _ fun l _ => ?_
              by_cases hlt : l < m
              · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlt, zero_smul]
                exact (EValLT K p _).zero_mem
              · exact (EValLT K p _).smul_mem _
                  (hlt_eval i l (not_lt.mp hlt) (Or.inl hi_lt) hi_le_M)
            obtain ⟨g, hgp, hgeq⟩ := hspan_Kzp (M - m) _ hmem_eul
            refine ⟨fun j => coeffH i * g j, fun j hj => hIsPthPower_mul (hcoeffH_p i) (hgp j hj), ?_⟩
            rw [hgeq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      choose gI hgI_p hgI_eq using hrem_span
      -- Sum over `Iset` to get a linear relation among `z^{j^*}` for `j ∈ range (M - m + 1)`
      let topCoeff : ZField K :=
        coeffH M * algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead) * wLead
      let totalCoeff : ℕ → ZField K := fun j =>
        if j = M - m then topCoeff else ∑ i ∈ Iset.attach, gI i.1 i.2 j
      have htop_p : IsZFieldPthPower p topCoeff := by
        have hK_p : IsZFieldPthPower p
            (algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead)) :=
          ⟨MvPolynomial.C ((hasseDeriv m (indicialPoly L)).eval a * cLead), 1, one_ne_zero, fun d hd k => by
            have hd0 : d = 0 := by
              have h1 := MvPolynomial.mem_support_iff.mp hd
              rw [MvPolynomial.coeff_C] at h1
              by_contra hne; exact h1 (by simp [Ne.symm hne])
            rw [hd0, Finsupp.zero_apply]; exact dvd_zero p,
            isZPolyPthPower_one p, by rw [map_one, div_one]; rfl⟩
        exact hIsPthPower_mul (hIsPthPower_mul (hcoeffH_p M) hK_p) hwLead_p
      have hrel : ∑ j ∈ range (M - m + 1), totalCoeff j * zMonom K (starIdx p j) = 0 := by
        rw [Finset.sum_range_succ]
        have hlow : ∑ j ∈ range (M - m), totalCoeff j * zMonom K (starIdx p j) =
            ∑ i ∈ Iset.attach, ∑ j ∈ range (M - m), gI i.1 i.2 j * zMonom K (starIdx p j) := by
          have h1 : ∀ j ∈ range (M - m), totalCoeff j * zMonom K (starIdx p j) =
              ∑ i ∈ Iset.attach, gI i.1 i.2 j * zMonom K (starIdx p j) := by
            intro j hj
            have hne : j ≠ M - m := ne_of_lt (Finset.mem_range.mp hj)
            simp only [totalCoeff, hne, ↓reduceIte, Finset.sum_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        rw [hlow]
        have htop_term : totalCoeff (M - m) * zMonom K (starIdx p (M - m)) =
            topCoeff * zMonom K (starIdx p (M - m)) := by simp [totalCoeff]
        rw [htop_term]
        have hsum_I : ∑ i ∈ Iset.attach, ∑ j ∈ range (M - m), gI i.1 i.2 j * zMonom K (starIdx p j) =
            (∑ i ∈ Iset, eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i))) -
              topCoeff * zMonom K (starIdx p (M - m)) := by
          have h1 : ∀ i : {x // x ∈ Iset},
              ∑ j ∈ range (M - m), gI i.1 i.2 j * zMonom K (starIdx p j) =
              if i.1 = M then
                eulerZFieldOp L a (coeffH i.1 * zMonom K (starIdx p i.1)) -
                  topCoeff * zMonom K (starIdx p (M - m))
              else eulerZFieldOp L a (coeffH i.1 * zMonom K (starIdx p i.1)) :=
            fun i => (hgI_eq i.1 i.2).symm
          rw [Finset.sum_congr rfl fun i _ => h1 i,
            Finset.sum_attach Iset (fun i => if i = M then
              eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i)) -
                topCoeff * zMonom K (starIdx p (M - m))
              else eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i))),
            ← Finset.add_sum_erase _ _ hM_I, ← Finset.add_sum_erase _ _ hM_I]
          simp only [↓reduceIte]
          have hrest_eq : ∑ i ∈ Iset.erase M, (if i = M then
              eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i)) -
                topCoeff * zMonom K (starIdx p (M - m))
              else eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i))) =
            ∑ i ∈ Iset.erase M, eulerZFieldOp L a (coeffH i * zMonom K (starIdx p i)) :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [hrest_eq]
          ring
        rw [hsum_I, sub_add_cancel, ← map_sum, ← hh_decomp, hh_ker]
      -- Apply `zMonom_linearIndependent_mod_p` on `{starIdx p j | j ∈ range (M - m + 1)}`
      let Sidx := (range (M - m + 1)).image (starIdx p)
      have hstar_inj : Set.InjOn (starIdx p) (range (M - m + 1)) := by
        intro j₁ _ j₂ _ heq
        have := congrArg (eVal p) heq
        rwa [eVal_starIdx hp, eVal_starIdx hp] at this
      have heVal_inj : Set.InjOn (eVal p) Sidx := by
        intro β₁ hβ₁ β₂ hβ₂ heq
        rcases Finset.mem_image.mp hβ₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hβ₂ with ⟨j₂, _, rfl⟩
        rw [eVal_starIdx hp, eVal_starIdx hp] at heq
        rw [heq]
      have hsum_S : ∑ β ∈ Sidx, totalCoeff (eVal p β) * zMonom K β = 0 := by
        rw [Finset.sum_image hstar_inj]
        simpa only [eVal_starIdx hp] using hrel
      have hIsPthPower_sum_att : ∀ (s : Finset {x // x ∈ Iset}) (g : {x // x ∈ Iset} → ZField K),
          (∀ j ∈ s, IsZFieldPthPower p (g j)) → IsZFieldPthPower p (∑ j ∈ s, g j) := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simpa using hIsPthPower_zero
        | insert x t hx ih =>
          rw [Finset.sum_insert hx]
          exact hIsPthPower_add (hg x (Finset.mem_insert_self x t))
            (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
      have hcoeff_p_S : ∀ β ∈ Sidx, IsZFieldPthPower p (totalCoeff (eVal p β)) := by
        intro β hβ
        rcases Finset.mem_image.mp hβ with ⟨j, hj, rfl⟩
        rw [eVal_starIdx hp]
        by_cases hjm : j = M - m
        · subst hjm; simpa [totalCoeff] using htop_p
        · simp only [totalCoeff, hjm, ↓reduceIte]
          have hjlt : j < M - m := by have := Finset.mem_range.mp hj; omega
          exact hIsPthPower_sum_att _ _ fun i _ => hgI_p i.1 i.2 j hjlt
      have htop_zero := zMonom_linearIndependent_mod_p (p := p) Sidx
        (fun β => totalCoeff (eVal p β)) hcoeff_p_S heVal_inj hsum_S
        (starIdx p (M - m)) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      rw [eVal_starIdx hp] at htop_zero
      simp only [totalCoeff, ↓reduceIte, topCoeff] at htop_zero
      have hhm_ne : (hasseDeriv m (indicialPoly L)).eval a ≠ 0 :=
        eval_hasseDeriv_rootMultiplicity_ne_zero hχ a
      have hK_ne : algebraMap K (ZField K) ((hasseDeriv m (indicialPoly L)).eval a * cLead) ≠ 0 := by
        intro hz
        exact mul_ne_zero hhm_ne hcLead_ne ((map_eq_zero_iff _ (algebraMap K (ZField K)).injective).mp hz)
      exact mul_ne_zero (mul_ne_zero hM_ne hK_ne) hwLead_ne htop_zero
    -- Build the representation over `range m`
    refine ⟨fun i => if i ∈ Iset then (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ * coeffH i else 0,
      fun i _ => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hIsPthPower_mul hbp_inv_p (hcoeffH_p i)
      · exact hIsPthPower_zero
    · rw [hf_eq, hh_decomp, Finset.mul_sum]
      have hsub_eq : ∑ i ∈ Iset, (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ *
          (coeffH i * zMonom K (starIdx p i)) =
        ∑ i ∈ Iset.filter (· < m), (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ *
          (coeffH i * zMonom K (starIdx p i)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
        have hge : m ≤ i := not_lt.mp (fun hlt => hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩))
        rw [hvan_high i hi hge, zero_mul, mul_zero]
      rw [hsub_eq]
      have hfilt_sub : Iset.filter (· < m) ⊆ range m := fun i hi =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      have hrewrite : ∑ i ∈ Iset.filter (· < m), (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ *
          (coeffH i * zMonom K (starIdx p i)) =
        ∑ i ∈ Iset.filter (· < m),
          (if i ∈ Iset then (algebraMap (ZPoly K) (ZField K) (b ^ p))⁻¹ * coeffH i else 0) *
            zMonom K (starIdx p i) :=
        Finset.sum_congr rfl fun i hi => by
          simp [(Finset.mem_filter.mp hi).1, mul_assoc]
      rw [hrewrite]
      refine Finset.sum_subset hfilt_sub fun i hi hnot => ?_
      have hi_not_I : i ∉ Iset := fun hI =>
        hnot (Finset.mem_filter.mpr ⟨hI, Finset.mem_range.mp hi⟩)
      simp [hi_not_I]
  · rintro ⟨c, hcp, rfl⟩
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [hconst_euler (hcp i him)]
    have h0 : eulerZFieldOp L a (zMonom K (starIdx p i)) = 0 := by
      simp only [eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlm : l < m
      · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlm, zero_smul]
      · have hgt : eVal p (starIdx p i) < l := by rw [eVal_starIdx hp]; omega
        rw [(zEulerDeriv_iterate_zMonom_order (K := K) (p := p) (starIdx p i)).2 l hgt, smul_zero]
    rw [h0, mul_zero]

/-- Canonical Euler solution `y_{ρ, i} = t^ρ z^{i^*} ∈ ℛ` (`arXiv:2307.01712`, Proposition `prop:Euler`). -/
def eulerBasisCharP {K : Type*} [Field K] (p : ℕ) (L : ShiftZeroDiffOp K)
    (q : CharPEulerIdx L) : EulerPrimClosure K :=
  epcTerm q.1.1 (HahnSeries.single 0 (zMonom K (starIdx p q.1.2)))

/-- `CharPEulerIdx L` is finite whenever `χ_L ≠ 0`, and has cardinality `L.order` when
`L` is regular singular and `χ_L` splits over `K`. -/
lemma charPEulerIdx_finite {K : Type*} [Field K] {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) :
    Finite (CharPEulerIdx L) := by
  classical
  have hsub : Set.Finite {q : K × ℕ | q.2 < (indicialPoly L).rootMultiplicity q.1} := by
    refine ((indicialPoly L).roots.toFinset.finite_toSet.prod (Set.finite_lt_nat (L.order + 1))).subset ?_
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hχ,
        ← Polynomial.rootMultiplicity_pos hχ]
      exact lt_of_le_of_lt (Nat.zero_le _) hq
    · have h1 : (indicialPoly L).rootMultiplicity q.1 ≤ (indicialPoly L).natDegree := by
        rw [← Polynomial.count_roots]
        exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
      exact lt_of_lt_of_le hq (Nat.le_succ_of_le (h1.trans (natDegree_indicialPoly_le L)))
  exact hsub.to_subtype

/-- **`arXiv:2307.01712`, Proposition `prop:Euler` (Full `𝒞`-Basis of Euler Equations in `ℛ`)**:
over any field `K` of prime characteristic `p > 0`, for any regular singular `L` whose indicial
polynomial `χ_L` splits over `K`, the canonical elements `y_{ρ, i} = t^ρ z^{i^*}`
(`i < mult(χ_L, ρ)`) satisfy:
1. Each `y_{ρ, i}` solves `L₀ y = 0` in `ℛ`.
2. They are linearly independent over the field of constants `𝒞 = epcConstants K`.
3. Every solution `y ∈ ℛ` of `L₀ y = 0` is a `𝒞`-linear combination of `{y_{ρ, i}}`.
4. The number of basis elements equals `L.order`. -/
theorem euler_solutions_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits) :
    let hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
    let _ : Fintype (CharPEulerIdx L) := @Fintype.ofFinite _ (charPEulerIdx_finite hχ)
    (∀ q : CharPEulerIdx L, epcApplyOp L.initialForm (eulerBasisCharP p L q) = 0) ∧
    LinearIndependent (epcConstants K) (eulerBasisCharP p L) ∧
    (∀ y : EulerPrimClosure K, epcApplyOp L.initialForm y = 0 →
      y ∈ Submodule.span (epcConstants K) (Set.range (eulerBasisCharP p L))) ∧
    Fintype.card (CharPEulerIdx L) = L.order := by
  classical
  have hp : p.Prime := Fact.out
  intro hχ fInst
  -- Part 1: every `y_{ρ, i}` solves `L₀ y = 0`
  have hsol : ∀ q : CharPEulerIdx L, epcApplyOp L.initialForm (eulerBasisCharP p L q) = 0 := by
    intro q
    unfold eulerBasisCharP
    rw [epcApplyOp_initialForm_term]
    have h0 : eulerZFieldOp L (q.1.1 + ((0 : ℤ) : K)) (zMonom K (starIdx p q.1.2)) = 0 := by
      simp only [Int.cast_zero, add_zero, eulerZFieldOp, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlm : l < (indicialPoly L).rootMultiplicity q.1.1
      · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ q.1.1 hlm, zero_smul]
      · have hgt : eVal p (starIdx p q.1.2) < l := by
          rw [eVal_starIdx hp]; have := q.2; omega
        rw [(zEulerDeriv_iterate_zMonom_order (K := K) (p := p) (starIdx p q.1.2)).2 l hgt,
          smul_zero]
    rw [h0, map_zero]
    simp [epcTerm]
  -- Part 2: `𝒞`-linear independence via minimal `x`-order `k₀`!
  have hli : LinearIndependent (epcConstants K) (eulerBasisCharP p L) := by
    intro l₁ l₂ heq
    apply Finsupp.ext
    intro q_err
    by_contra hq_err
    let s := l₁.support ∪ l₂.support
    let c : CharPEulerIdx L → epcConstants K := fun q => l₁ q - l₂ q
    have hsum : ∑ q ∈ s, c q • eulerBasisCharP p L q = 0 := by
      have h1 : ∑ q ∈ s, l₁ q • eulerBasisCharP p L q =
          Finsupp.linearCombination (epcConstants K) (eulerBasisCharP p L) l₁ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_left fun q _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]).symm
      have h2 : ∑ q ∈ s, l₂ q • eulerBasisCharP p L q =
          Finsupp.linearCombination (epcConstants K) (eulerBasisCharP p L) l₂ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_right fun q _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]).symm
      have hsub : ∀ q, c q • eulerBasisCharP p L q =
          l₁ q • eulerBasisCharP p L q - l₂ q • eulerBasisCharP p L q :=
        fun q => sub_mul (l₁ q).1 (l₂ q).1 _
      rw [Finset.sum_congr rfl fun q _ => hsub q, Finset.sum_sub_distrib, h1, h2, heq, sub_self]
    have hq_s : q_err ∈ s := by
      by_cases h1 : l₁ q_err = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun h2 => hq_err (h1.trans h2.symm))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
    have hnot : ∃ q ∈ s, c q ≠ 0 := ⟨q_err, hq_s, sub_ne_zero.mpr hq_err⟩
    -- Collect all active `(q, τ)` pairs where `(c q).1.coeff τ ≠ 0`
    let pairs : Finset (CharPEulerIdx L × K) :=
      s.biUnion fun q => ((c q).1.coeff.support).image (fun τ => (q, τ))
    have hpairs_ne : pairs.Nonempty := by
      obtain ⟨q, hqs, hcq⟩ := hnot
      have hne : (c q).1 ≠ 0 := fun hz => hcq (Subtype.ext hz)
      have hsupp_ne : (c q).1.coeff.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hne (AddMonoidAlgebra.ext (Finsupp.ext fun τ => by
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          exact Finsupp.notMem_support_iff.mp (by rw [he]; exact Finset.notMem_empty τ)))
      obtain ⟨τ, hτ⟩ := hsupp_ne
      exact ⟨(q, τ), Finset.mem_biUnion.mpr ⟨q, hqs, Finset.mem_image_of_mem _ hτ⟩⟩
    -- Pick `(q₀, τ₀) ∈ pairs` minimizing `((c q).1.coeff τ).order`
    obtain ⟨⟨q₀, τ₀⟩, hp₀_mem, hp₀_min⟩ :=
      Finset.exists_min_image pairs (fun p => ((c p.1).1.coeff p.2).order) hpairs_ne
    let k₀ : ℤ := ((c q₀).1.coeff τ₀).order
    have hq₀_s : q₀ ∈ s := by
      rcases Finset.mem_biUnion.mp hp₀_mem with ⟨q, hqs, himg⟩
      rcases Finset.mem_image.mp himg with ⟨τ, _, heq⟩
      cases heq; exact hqs
    have hτ₀_supp : τ₀ ∈ (c q₀).1.coeff.support := by
      rcases Finset.mem_biUnion.mp hp₀_mem with ⟨q, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨τ, hτ, heq⟩
      cases heq; exact hτ
    have hlead_ne : (((c q₀).1.coeff τ₀).coeff k₀) ≠ 0 :=
      hahn_coeff_order_ne_zero (Finsupp.mem_support_iff.mp hτ₀_supp)
    have hτ₀_eq : τ₀ = -(k₀ : K) :=
      eq_neg_of_add_eq_zero_left (((mem_epcConstants_iff (p := p) (c q₀).1).mp (c q₀).2 τ₀ k₀ hlead_ne).1)
    -- Extract the `(t^{q₀.1.1 + τ₀}, x^{k₀})` coefficient of `∑ q ∈ s, (c q).1 * y_q = 0`
    let σ₀ : K := q₀.1.1 + τ₀
    have hcoeff0 := congrArg (fun z : EulerPrimClosure K => (z.coeff σ₀).coeff k₀) hsum
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      HahnSeries.coeff_sum] at hcoeff0
    have hterm_val : ∀ q ∈ s,
        ((((c q) • eulerBasisCharP p L q).coeff σ₀).coeff k₀) =
          if q.1.1 = q₀.1.1 then
            (((c q).1.coeff τ₀).coeff k₀) * zMonom K (starIdx p q.1.2)
          else 0 := by
      intro q hqs
      change (((c q).1 * epcTerm q.1.1 (HahnSeries.single 0 (zMonom K (starIdx p q.1.2)))).coeff σ₀).coeff k₀ = _
      have hcq_sum : (c q).1 = ∑ τ ∈ (c q).1.coeff.support, epcTerm τ ((c q).1.coeff τ) :=
        (AddMonoidAlgebra.sum_coeff_single (c q).1).symm
      conv_lhs => rw [hcq_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [HahnSeries.coeff_sum]
      by_cases hρq : q.1.1 = q₀.1.1
      · simp only [hρq, ↓reduceIte]
        by_cases hτ₀_in : τ₀ ∈ (c q).1.coeff.support
        · rw [Finset.sum_eq_single τ₀]
          · unfold epcTerm
            rw [AddMonoidAlgebra.single_mul_single, add_comm τ₀ q₀.1.1,
              AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
              hahn_coeff_mul_single, sub_zero]
          · intro τ _ hne
            unfold epcTerm
            rw [AddMonoidAlgebra.single_mul_single, add_comm τ q₀.1.1,
              AddMonoidAlgebra.coeff_single]
            have hne' : σ₀ ≠ q₀.1.1 + τ := fun heq => hne (add_left_cancel heq.symm)
            rw [Finsupp.single_eq_of_ne hne', HahnSeries.coeff_zero]
          · intro hn; exact absurd hτ₀_in hn
        · rw [Finsupp.notMem_support_iff.mp hτ₀_in, HahnSeries.coeff_zero, zero_mul]
          refine Finset.sum_eq_zero fun τ hτ => ?_
          have hne : τ ≠ τ₀ := fun heq => hτ₀_in (heq ▸ hτ)
          unfold epcTerm
          rw [AddMonoidAlgebra.single_mul_single, add_comm τ q₀.1.1,
            AddMonoidAlgebra.coeff_single]
          have hne' : σ₀ ≠ q₀.1.1 + τ := fun heq => hne (add_left_cancel heq.symm)
          rw [Finsupp.single_eq_of_ne hne', HahnSeries.coeff_zero]
      · simp only [hρq, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        unfold epcTerm
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hsum_eq : τ + q.1.1 = σ₀
        · simp only [hsum_eq, ↓reduceIte, hahn_coeff_mul_single, sub_zero]
          have hcoeff_zero : ((c q).1.coeff τ).coeff k₀ = 0 := by
            by_contra hnz
            have hτ_eq : τ = -(k₀ : K) :=
              eq_neg_of_add_eq_zero_left (((mem_epcConstants_iff (p := p) (c q).1).mp (c q).2 τ k₀ hnz).1)
            rw [hτ_eq, ← hτ₀_eq] at hsum_eq
            have : q.1.1 = q₀.1.1 := by
              have : τ₀ + q.1.1 = τ₀ + q₀.1.1 := by rw [hsum_eq, add_comm]
              exact add_left_cancel this
            exact hρq this
          rw [hcoeff_zero, zero_mul]
        · simp [hsum_eq]
    rw [Finset.sum_congr rfl hterm_val] at hcoeff0
    -- Filter `s` to `s₀ = {q ∈ s | q.1.1 = q₀.1.1}`: distinct `q ∈ s₀` have distinct `q.1.2 = eVal p (starIdx p q.1.2)`!
    let s₀ := s.filter (fun q => q.1.1 = q₀.1.1)
    have hcoeff_s₀ : ∑ q ∈ s₀, (((c q).1.coeff τ₀).coeff k₀) * zMonom K (starIdx p q.1.2) = 0 := by
      rw [← hcoeff0]
      simp only [s₀, Finset.sum_filter]
    have hstar_inj : Set.InjOn (fun q : CharPEulerIdx L => starIdx p q.1.2) s₀ := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      have hi : q₁.1.2 = q₂.1.2 := by
        have := congrArg (eVal p) heq
        rwa [eVal_starIdx hp, eVal_starIdx hp] at this
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) hi)
    let Sidx := s₀.image (fun q => starIdx p q.1.2)
    have heVal_inj : Set.InjOn (eVal p) Sidx := by
      intro β₁ hβ₁ β₂ hβ₂ heq
      rcases Finset.mem_image.mp hβ₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hβ₂ with ⟨q₂, _, rfl⟩
      rw [eVal_starIdx hp, eVal_starIdx hp] at heq
      rw [heq]
    let dCoeff : (ℕ →₀ ℤ) → ZField K := fun β =>
      if h : ∃ q ∈ s₀, starIdx p q.1.2 = β then
        ((c (Classical.choose h)).1.coeff τ₀).coeff k₀
      else 0
    have hdCoeff_eq : ∀ q ∈ s₀, dCoeff (starIdx p q.1.2) = ((c q).1.coeff τ₀).coeff k₀ := by
      intro q hq
      have hex : ∃ q' ∈ s₀, starIdx p q'.1.2 = starIdx p q.1.2 := ⟨q, hq, rfl⟩
      simp only [dCoeff, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have heq := hstar_inj hspec.1 hq hspec.2
      rw [heq]
    have hdCoeff_p : ∀ β ∈ Sidx, IsZFieldPthPower p (dCoeff β) := by
      intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨q, hq, rfl⟩
      rw [hdCoeff_eq q hq]
      by_cases hz : ((c q).1.coeff τ₀).coeff k₀ = 0
      · rw [hz]; exact ⟨0, 1, one_ne_zero, fun _ hd => absurd hd (by simp), isZPolyPthPower_one p, by simp⟩
      · exact ((mem_epcConstants_iff (p := p) (c q).1).mp (c q).2 τ₀ k₀ hz).2
    have hsum_S : ∑ β ∈ Sidx, dCoeff β * zMonom K β = 0 := by
      rw [Finset.sum_image hstar_inj]
      rw [Finset.sum_congr rfl fun q hq => by rw [hdCoeff_eq q hq]]
      exact hcoeff_s₀
    have hzero := zMonom_linearIndependent_mod_p (p := p) Sidx dCoeff hdCoeff_p heVal_inj hsum_S
      (starIdx p q₀.1.2) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq₀_s, rfl⟩))
    rw [hdCoeff_eq q₀ (Finset.mem_filter.mpr ⟨hq₀_s, rfl⟩)] at hzero
    exact hlead_ne hzero
  -- Part 3: every solution `y ∈ ℛ` of `L₀ y = 0` lies in the `𝒞`-span of `{y_{ρ, i}}`
  have hspan : ∀ y : EulerPrimClosure K, epcApplyOp L.initialForm y = 0 →
      y ∈ Submodule.span (epcConstants K) (Set.range (eulerBasisCharP p L)) := by
    intro y hy
    -- For each `ρ ∈ y.coeff.support`, each `k ∈ ℤ` has `eulerZFieldOp L (ρ + k) ((y.coeff ρ).coeff k) = 0`,
    -- so `(y.coeff ρ).coeff k = ∑_{i < m_{ρ+k}} c_{ρ, k, i} * z^{i^*}` with `c_{ρ, k, i} ∈ K(z^p)`.
    have hy_decomp : y = ∑ ρ ∈ y.coeff.support, epcTerm ρ (y.coeff ρ) :=
      (AddMonoidAlgebra.sum_coeff_single y).symm
    rw [hy_decomp]
    refine Submodule.sum_mem _ fun ρ _ => ?_
    have hker_coeff : ∀ k : ℤ,
        ∃ c : ℕ → ZField K,
          (∀ i < (indicialPoly L).rootMultiplicity (ρ + (k : K)), IsZFieldPthPower p (c i)) ∧
          (y.coeff ρ).coeff k =
            ∑ i ∈ range ((indicialPoly L).rootMultiplicity (ρ + (k : K))),
              c i * zMonom K (starIdx p i) := by
      intro k
      have h0 : eulerZFieldOp L (ρ + (k : K)) ((y.coeff ρ).coeff k) = 0 := by
        rw [← epcApplyOp_initialForm_coeff L y ρ k, hy]
        simp
      exact (eulerZFieldOp_eq_zero_iff (p := p) hχ (ρ + (k : K)) ((y.coeff ρ).coeff k)).mp h0
    choose cF hcF_p hcF_eq using hker_coeff
    -- For each `q : CharPEulerIdx L`, collect the constant coefficient series `g_q : epcConstants K`:
    -- supported at `t^{ρ - q.1.1}` and `x^k` with `ρ + k = q.1.1` (so `(ρ - q.1.1) + k = 0`!).
    let mkConst : CharPEulerIdx L → EulerPrimClosure K := fun q =>
      epcTerm (ρ - q.1.1)
        { coeff := fun k =>
            if h : ρ + (k : K) = q.1.1 ∧ (y.coeff ρ).coeff k ≠ 0 then
              cF k q.1.2
            else 0
          isPWO_support' := (y.coeff ρ).isPWO_support.mono fun k hk => by
            intro h0
            apply hk
            simp [h0] }
    have hmkConst_mem : ∀ q : CharPEulerIdx L, mkConst q ∈ epcConstants K := by
      intro q
      rw [mem_epcConstants_iff (p := p)]
      intro σ k hne
      unfold mkConst at hne
      by_cases hσ : ρ - q.1.1 = σ
      · subst hσ
        rw [epcTerm_coeff_eq] at hne
        by_cases hcond : ρ + (k : K) = q.1.1 ∧ (y.coeff ρ).coeff k ≠ 0
        · simp only [hcond] at hne
          refine ⟨by rw [← hcond.1]; ring, ?_⟩
          have hlt : q.1.2 < (indicialPoly L).rootMultiplicity (ρ + (k : K)) := by
            rw [hcond.1]; exact q.2
          unfold mkConst
          rw [epcTerm_coeff_eq]
          simpa [hcond] using hcF_p k q.1.2 hlt
        · simp only [hcond, ↓reduceDIte] at hne
          exact absurd rfl hne
      · rw [epcTerm_coeff_ne hσ, HahnSeries.coeff_zero] at hne
        exact absurd rfl hne
    have heq_span : epcTerm ρ (y.coeff ρ) =
        ∑ q : CharPEulerIdx L, (⟨mkConst q, hmkConst_mem q⟩ : epcConstants K) • eulerBasisCharP p L q := by
      apply AddMonoidAlgebra.ext
      ext σ k
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, HahnSeries.coeff_sum]
      have hterm : ∀ q : CharPEulerIdx L,
          ((((⟨mkConst q, hmkConst_mem q⟩ : epcConstants K) • eulerBasisCharP p L q).coeff σ).coeff k) =
            if ρ = σ ∧ ρ + (k : K) = q.1.1 ∧ (y.coeff ρ).coeff k ≠ 0 then
              cF k q.1.2 * zMonom K (starIdx p q.1.2)
            else 0 := by
        intro q
        change (((mkConst q * epcTerm q.1.1 (HahnSeries.single 0 (zMonom K (starIdx p q.1.2)))).coeff σ).coeff k) = _
        unfold mkConst epcTerm
        rw [AddMonoidAlgebra.single_mul_single, sub_add_cancel, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        by_cases hρσ : ρ = σ
        · subst hρσ
          simp only [↓reduceIte, hahn_coeff_mul_single, sub_zero, true_and]
          split_ifs with hcond
          · rfl
          · simp
        · simp [hρσ]
      simp_rw [hterm]
      by_cases hρσ : ρ = σ
      · subst hρσ
        rw [epcTerm_coeff_eq]
        simp only [true_and]
        by_cases hyk : (y.coeff ρ).coeff k = 0
        · simp [hyk]
        · have hrew : ∀ q : CharPEulerIdx L,
              (if ρ + (k : K) = q.1.1 ∧ (y.coeff ρ).coeff k ≠ 0 then
                cF k q.1.2 * zMonom K (starIdx p q.1.2) else 0) =
              (if ρ + (k : K) = q.1.1 then cF k q.1.2 * zMonom K (starIdx p q.1.2) else 0) :=
            fun q => by simp [hyk]
          simp_rw [hrew]
          rw [hcF_eq k]
          let m := (indicialPoly L).rootMultiplicity (ρ + (k : K))
          symm
          calc (∑ q : CharPEulerIdx L, if ρ + (k : K) = q.1.1 then cF k q.1.2 * zMonom K (starIdx p q.1.2) else 0)
              = ∑ q ∈ Finset.univ.filter (fun q : CharPEulerIdx L => ρ + (k : K) = q.1.1),
                  cF k q.1.2 * zMonom K (starIdx p q.1.2) := by
                rw [Finset.sum_filter]
            _ = ∑ i ∈ range m, cF k i * zMonom K (starIdx p i) := by
                refine Finset.sum_bij (fun q _ => q.1.2) ?_ ?_ ?_ ?_
                · intro q hq
                  have heq := (Finset.mem_filter.mp hq).2
                  exact Finset.mem_range.mpr (by dsimp only [m]; rw [heq]; exact q.2)
                · intro q₁ hq₁ q₂ hq₂ heq
                  have h1 := (Finset.mem_filter.mp hq₁).2
                  have h2 := (Finset.mem_filter.mp hq₂).2
                  exact Subtype.ext (Prod.ext (h1.symm.trans h2) heq)
                · intro i hi
                  have hilt : i < m := Finset.mem_range.mp hi
                  exact ⟨⟨(ρ + (k : K), i), hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
                · intro q _; rfl
      · rw [epcTerm_coeff_ne hρσ, HahnSeries.coeff_zero]
        simp [hρσ]
    rw [heq_span]
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  -- Part 4: cardinality equals `L.order`
  have hcard : Fintype.card (CharPEulerIdx L) = L.order := by
    let S := (indicialPoly L).roots.toFinset
    let e : CharPEulerIdx L ≃ Σ a : S, Fin ((indicialPoly L).rootMultiplicity a.1) :=
      { toFun := fun q =>
          ⟨⟨q.1.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hχ).mpr
            ((Polynomial.rootMultiplicity_pos hχ).mp (lt_of_le_of_lt (Nat.zero_le _) q.2)))⟩,
           ⟨q.1.2, q.2⟩⟩
        invFun := fun s => ⟨(s.1.1, s.2.1), s.2.2⟩
        left_inv := fun q => Subtype.ext rfl
        right_inv := fun s => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun a => (indicialPoly L).rootMultiplicity a)]
    have hsum_roots : ∑ a ∈ S, (indicialPoly L).rootMultiplicity a = (indicialPoly L).roots.card := by
      simp_rw [← Polynomial.count_roots]
      exact Multiset.toFinset_sum_count_eq (indicialPoly L).roots
    rw [hsum_roots, hsplit.natDegree_eq_card_roots.symm,
      natDegree_indicialPoly_of_isRegularSingular hreg]
  exact ⟨hsol, hli, hspan, hcard⟩

end FuchsArbitraryChar
end
