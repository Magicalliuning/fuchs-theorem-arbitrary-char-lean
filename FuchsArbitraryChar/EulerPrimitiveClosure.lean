module

public import FuchsArbitraryChar.CharPDefs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Euler–Primitive Closure `ℛ` and Its Field of Constants `𝒞`
(`arXiv:2307.01712`, Section 3.2, Proposition `prop:const`)

Constructs Fürnsinn–Hauser's positive-characteristic differential ring
`ℛ = ⨁_{ρ ∈ K} t^ρ K(z_1, z_2, …)((x))` (using 0-indexed variables `z_0, z_1, …` matching
paper's `z_1, z_2, …`) with Euler derivation `δ = x ∂` and ordinary derivation `∂`:
* `δ(x) = x`, `δ(t^ρ) = ρ t^ρ`, `δ(z_k) = (z_0 ⋯ z_{k-1})⁻¹`,
* `∂(x) = 1`, `∂(t^ρ) = ρ t^ρ x⁻¹`, `∂(z_k) = x⁻¹ (z_0 ⋯ z_{k-1})⁻¹`.

Proves:
1. `eulerPrimClosure_not_isDomain`: `ℛ` has zero divisors `(1 - t) (1 + t + ⋯ + t^{p-1}) = 0`.
2. `mem_epcConstants_iff` (`prop:const`, part 1): `y ∈ ℛ` is constant (`∂ y = 0`) iff every
   nonzero coefficient `(y.coeff ρ).coeff k` satisfies `ρ + (k : K) = 0` (so `ρ ∈ 𝔽_p` and
   `k ≡ -ρ (mod p)`) and `(y.coeff ρ).coeff k ∈ K(z^p)`.
3. `isField_epcConstants` (`prop:const`, part 2): despite `ℛ` having zero divisors, its
   subring of constants `𝒞` is a **field** (`f⁻¹ = f^{p-1} (f^p)⁻¹`).
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Finset

/-- **`arXiv:2307.01712`, Remark 3.2(i)**: in positive characteristic `p`, `ℛ` is NOT an
integral domain, since `(1 - t)(1 + t + ⋯ + t^{p-1}) = 1 - t^p = 0`. -/
theorem eulerPrimClosure_not_isDomain {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ a b : EulerPrimClosure K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  refine ⟨1 - epcT (1 : K), ∑ j ∈ range p, epcT (j : K), ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun y : EulerPrimClosure K => y.coeff (0 : K)) h
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, epcOne_coeff_zero, epcT,
      epcTerm_coeff_ne one_ne_zero, sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h0
    exact one_ne_zero h0
  · intro h
    have h0 := congrArg (fun y : EulerPrimClosure K => y.coeff (0 : K)) h
    have hsum : (∑ j ∈ range p, epcT (j : K)).coeff (0 : K) = (1 : ZLaurent K) := by
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
      · simp [epcT, epcTerm_coeff_eq]
      · intro j hj hj0
        have hjlt : j < p := Finset.mem_range.mp hj
        have hne : (j : K) ≠ 0 := by
          intro hz
          have hdvd : p ∣ j := (CharP.cast_eq_zero_iff K p j).mp hz
          exact hj0 (Nat.eq_zero_of_dvd_of_lt hdvd hjlt)
        exact epcTerm_coeff_ne hne 1
      · intro hnot; exact absurd (Finset.mem_range.mpr (Fact.out : p.Prime).pos) hnot
    rw [hsum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  · rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∀ j ∈ range p, epcT (1 : K) * epcT (j : K) = epcT ((j + 1 : ℕ) : K) := by
      intro j _
      rw [epcT_mul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun j => epcT (j : K)) p]
    simp


section CharPConstants

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]


omit [Fact p.Prime] in
lemma pderiv_eq_zero_of_isZPolyPthPower {h : ZPoly K} (hh : IsZPolyPthPower p h) (k : ℕ) :
    MvPolynomial.pderiv k h = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv]
  change h.coeff (d + Finsupp.single k 1) * ((d k : K) + 1) = 0
  by_cases hm : d + Finsupp.single k 1 ∈ h.support
  · have hdvd : p ∣ (d + Finsupp.single k 1 : ℕ →₀ ℕ) k := hh _ hm k
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hdvd
    have hzero : ((d k : K) + 1) = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact (CharP.cast_eq_zero_iff K p (d k + 1)).mpr hdvd
    rw [hzero, mul_zero]
  · rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

omit [Fact p.Prime] in
lemma zPolyEulerDeriv_eq_zero_of_isZPolyPthPower {h : ZPoly K} (hh : IsZPolyPthPower p h) :
    zPolyEulerDeriv h = 0 := by
  rw [zPolyEulerDeriv_apply]
  unfold zPolyEulerDerivFun
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [pderiv_eq_zero_of_isZPolyPthPower hh k, map_zero, zero_mul]

lemma isZPolyPthPower_pow_p (b : ZPoly K) : IsZPolyPthPower p (b ^ p) := by
  have : CharP (ZPoly K) p := charP_of_injective_ringHom (MvPolynomial.C_injective ℕ K) p
  have haux : ∀ (g : ZPoly K), IsZPolyPthPower p (g ^ p) := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [add_pow_char]
      intro d hd k
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
      · exact ih₁ d h1 k
      · exact ih₂ d h2 k
    | monomial e c =>
      rw [MvPolynomial.monomial_pow]
      intro d hd k
      have hde : d = p • e := by
        have hne := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_monomial] at hne
        by_contra hne'
        exact hne (by simp [Ne.symm hne'])
      rw [hde, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right p (e k)
  exact haux b

lemma zPolyEulerDeriv_pow_p (b : ZPoly K) : zPolyEulerDeriv (b ^ p) = 0 :=
  zPolyEulerDeriv_eq_zero_of_isZPolyPthPower (isZPolyPthPower_pow_p (K := K) (p := p) b)

/-- Helper: finite-set existence of a reverse-lexicographically maximal element in `ℕ →₀ ℕ`
for any nonempty `S : Finset (ℕ →₀ ℕ)` whose supports all lie inside `range l`. -/
private lemma exists_revlex_max (l : ℕ) (S : Finset (ℕ →₀ ℕ)) (hS : S.Nonempty)
    (hbound : ∀ d ∈ S, ∀ j, l ≤ j → d j = 0) :
    ∃ d₀ ∈ S, ∀ d ∈ S, d ≠ d₀ → ∃ j < l, d j < d₀ j ∧ ∀ m, j < m → d m = d₀ m := by
  induction l generalizing S with
  | zero =>
    obtain ⟨d₀, hd₀⟩ := hS
    refine ⟨d₀, hd₀, fun d hd hne => ?_⟩
    exfalso
    apply hne
    ext j
    rw [hbound d hd j (Nat.zero_le j), hbound d₀ hd₀ j (Nat.zero_le j)]
  | succ l ih =>
    let M := S.sup' hS (fun d => d l)
    let S_top := S.filter (fun d => d l = M)
    have hS_top : S_top.Nonempty := by
      obtain ⟨d, hd, hdm⟩ := Finset.exists_mem_eq_sup' hS (fun d => d l)
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdm.symm⟩⟩
    let proj : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) := fun d => d.erase l
    have hproj_bound : ∀ e ∈ S_top.image proj, ∀ j, l ≤ j → e j = 0 := by
      intro e he j hj
      rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact Finsupp.erase_same
      · rw [Finsupp.erase_ne (ne_of_gt hlt)]
        exact hbound d (Finset.mem_filter.mp hd).1 j (by omega)
    obtain ⟨e₀, he₀, hmax⟩ := ih (S_top.image proj) (hS_top.image proj) hproj_bound
    rcases Finset.mem_image.mp he₀ with ⟨d₀, hd₀_top, rfl⟩
    have hd₀_S : d₀ ∈ S := (Finset.mem_filter.mp hd₀_top).1
    have hd₀_l : d₀ l = M := (Finset.mem_filter.mp hd₀_top).2
    refine ⟨d₀, hd₀_S, fun d hd hne => ?_⟩
    have hle : d l ≤ M := Finset.le_sup' (fun x => x l) hd
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine ⟨l, Nat.lt_succ_self l, by omega, fun m hm => ?_⟩
      rw [hbound d hd m hm, hbound d₀ hd₀_S m hm]
    · have hd_top : d ∈ S_top := Finset.mem_filter.mpr ⟨hd, heq⟩
      have hproj_ne : proj d ≠ proj d₀ := by
        intro hpeq
        apply hne
        ext j
        by_cases hjl : j = l
        · subst hjl; rw [heq, hd₀_l]
        · have := congrArg (fun f : ℕ →₀ ℕ => f j) hpeq
          simpa [proj, Finsupp.erase_ne hjl] using this
      obtain ⟨j, hjl, hjlt, hagree⟩ := hmax (proj d) (Finset.mem_image_of_mem proj hd_top) hproj_ne
      refine ⟨j, Nat.lt_succ_of_lt hjl, ?_, fun m hm => ?_⟩
      · simpa [proj, Finsupp.erase_ne (ne_of_lt hjl)] using hjlt
      · by_cases hml : m = l
        · subst hml; rw [heq, hd₀_l]
        · have := hagree m hm
          simpa [proj, Finsupp.erase_ne hml] using this

omit [Fact (Nat.Prime p)] in
/-- Core polynomial-level constant criterion (`prop:const` heart):
if `h ∈ K[z]` is nonzero and `δ_z(h) + c • h = 0` in `K(z)`, then `c = 0` AND `h ∈ K[z^p]`. -/
theorem zPolyEulerDeriv_add_smul_eq_zero {h : ZPoly K} (hh : h ≠ 0) {c : K}
    (heq : zPolyEulerDeriv h + c • algebraMap (ZPoly K) (ZField K) h = 0) :
    c = 0 ∧ IsZPolyPthPower p h := by
  classical
  let l : ℕ := 1 + (zPolyVarSet h).sup id
  have hvar_lt : ∀ k ∈ zPolyVarSet h, k < l := fun k hk => by
    have hle : k ≤ (zPolyVarSet h).sup id := Finset.le_sup (f := id) hk
    omega
  have hsupp_lt : ∀ d ∈ h.support, ∀ j, l ≤ j → d j = 0 := by
    intro d hd j hj
    by_contra hne
    have hmem : j ∈ zPolyVarSet h :=
      Finset.mem_biUnion.mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩
    have := hvar_lt j hmem
    omega
  have hsub : zPolyVarSet h ⊆ range l := fun k hk => Finset.mem_range.mpr (hvar_lt k hk)
  let prodAll : ZPoly K := ∏ j ∈ range l, MvPolynomial.X j
  let prodFrom : ℕ → ZPoly K := fun r => ∏ j ∈ Finset.Ico r l, MvPolynomial.X j
  have hpoly_eq : c • (h * prodAll) + ∑ r ∈ range l, MvPolynomial.pderiv r h * prodFrom r = 0 := by
    apply IsFractionRing.injective (ZPoly K) (ZField K)
    rw [map_zero, map_add, algebraMap_smul_zField, map_mul, map_sum]
    have hterm : ∀ r ∈ range l,
        algebraMap (ZPoly K) (ZField K) (MvPolynomial.pderiv r h * prodFrom r) =
        algebraMap (ZPoly K) (ZField K) prodAll *
          (algebraMap (ZPoly K) (ZField K) (MvPolynomial.pderiv r h) * zEulerDerivVar K r) := by
      intro r hr
      have hrl : r ≤ l := le_of_lt (Finset.mem_range.mp hr)
      rw [map_mul]
      have hsplit : algebraMap (ZPoly K) (ZField K) prodAll =
          (∏ j ∈ range r, zVar K j) * algebraMap (ZPoly K) (ZField K) (prodFrom r) := by
        simp only [prodAll, prodFrom, map_prod, zVar]
        exact (Finset.prod_range_mul_prod_Ico _ hrl).symm
      rw [hsplit, zEulerDerivVar]
      have hne : (∏ j ∈ range r, zVar K j) ≠ 0 := prod_zVar_ne_zero K (range r)
      field_simp [hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hderiv_eq : zPolyEulerDeriv h =
        ∑ r ∈ range l, algebraMap (ZPoly K) (ZField K) (MvPolynomial.pderiv r h) * zEulerDerivVar K r :=
      zPolyEulerDerivFun_eq_sum h hsub
    rw [← hderiv_eq]
    have hmul := congrArg (algebraMap (ZPoly K) (ZField K) prodAll * ·) heq
    rw [mul_zero, mul_add, mul_smul_comm] at hmul
    rw [add_comm, mul_comm (algebraMap (ZPoly K) (ZField K) h)]
    exact hmul
  let oneFrom : ℕ → (ℕ →₀ ℕ) := fun r => ∑ j ∈ Finset.Ico r l, Finsupp.single j 1
  have hprodFrom_eq : ∀ r : ℕ, prodFrom r = MvPolynomial.monomial (oneFrom r) 1 := by
    intro r
    unfold prodFrom oneFrom
    induction Finset.Ico r l using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  have hprodAll_eq : prodAll = MvPolynomial.monomial (oneFrom 0) 1 := by
    have hrange : range l = Finset.Ico 0 l := by ext x; simp
    change (∏ j ∈ range l, MvPolynomial.X j) = _
    rw [hrange]
    exact hprodFrom_eq 0
  have honeFrom_apply : ∀ (r j : ℕ), oneFrom r j = if r ≤ j ∧ j < l then 1 else 0 := by
    intro r j
    unfold oneFrom
    rw [Finsupp.finsetSum_apply]
    by_cases hj : r ≤ j ∧ j < l
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr hj) hnot
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := by
        intro heq; subst heq; exact hj (Finset.mem_Ico.mp hi)
      simp [hij]
  have hcoeff_term : ∀ (r : ℕ) (u : ℕ →₀ ℕ), r < l →
      (MvPolynomial.pderiv r h * prodFrom r).coeff u =
        if oneFrom r ≤ u then
          h.coeff (u - oneFrom (r + 1)) * (((u - oneFrom (r + 1)) r : ℕ) : K)
        else 0 := by
    intro r u hrl
    rw [hprodFrom_eq r, mul_comm, MvPolynomial.coeff_monomial_mul']
    by_cases hle : oneFrom r ≤ u
    · simp only [hle, ↓reduceIte, one_mul, MvPolynomial.coeff_pderiv]
      have hsub_eq : (u - oneFrom r) + Finsupp.single r 1 = u - oneFrom (r + 1) := by
        ext j
        have hjle : oneFrom r j ≤ u j := hle j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, honeFrom_apply] at hjle ⊢
        split_ifs at hjle ⊢ <;> omega
      have hr_eq : ((u - oneFrom r) r : K) + 1 = (((u - oneFrom (r + 1)) r : ℕ) : K) := by
        have hnat : (u - oneFrom r) r + 1 = (u - oneFrom (r + 1)) r := by
          have := congrArg (fun f : ℕ →₀ ℕ => f r) hsub_eq
          simpa using this
        rw [← Nat.cast_one, ← Nat.cast_add, hnat]
      rw [hsub_eq, hr_eq]
    · simp [hle]
  -- Step A: prove `c = 0` by maximizing `∑ j ∈ range l, d j` over `h.support`
  have hsupp_ne : h.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hh (MvPolynomial.support_eq_empty.mp he)
  obtain ⟨d_max, hd_max, hdeg_max⟩ :=
    Finset.exists_max_image h.support (fun d => ∑ j ∈ range l, d j) hsupp_ne
  have hc0 : c = 0 := by
    let u₀ := d_max + oneFrom 0
    have hcoeff0 := congrArg (fun P : ZPoly K => P.coeff u₀) hpoly_eq
    change (c • (h * prodAll) + ∑ r ∈ range l, MvPolynomial.pderiv r h * prodFrom r).coeff u₀ = 0 at hcoeff0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff0
    change (c • (h * prodAll)).coeff u₀ + (∑ r ∈ range l, MvPolynomial.pderiv r h * prodFrom r).coeff u₀ = 0 at hcoeff0
    rw [MvPolynomial.coeff_smul, smul_eq_mul, hprodAll_eq, mul_comm h,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_sum] at hcoeff0
    have hle0 : oneFrom 0 ≤ u₀ := le_add_self
    have hsub0 : u₀ - oneFrom 0 = d_max := add_tsub_cancel_right d_max (oneFrom 0)
    simp only [hle0, ↓reduceIte, one_mul, hsub0] at hcoeff0
    have hsum0 : ∑ r ∈ range l, (MvPolynomial.pderiv r h * prodFrom r).coeff u₀ = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrl : r < l := Finset.mem_range.mp hr
      rw [hcoeff_term r u₀ hrl]
      split_ifs with hler
      · let d' := u₀ - oneFrom (r + 1)
        by_cases hd' : d' ∈ h.support
        · exfalso
          have hsum_d' : ∑ j ∈ range l, d' j = (∑ j ∈ range l, d_max j) + (r + 1) := by
            have hpt : ∀ j ∈ range l, d' j = d_max j + (if j < r + 1 then 1 else 0) := by
              intro j hj
              have hjl : j < l := Finset.mem_range.mp hj
              simp only [d', u₀, Finsupp.tsub_apply, Finsupp.add_apply, honeFrom_apply]
              split_ifs <;> omega
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            congr 1
            have hfilt : (range l).filter (· < r + 1) = range (r + 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_one, hfilt, Finset.card_range]
          have hle_max := hdeg_max d' hd'
          omega
        · rw [MvPolynomial.notMem_support_iff.mp hd', zero_mul]
      · rfl
    rw [hsum0, add_zero] at hcoeff0
    exact (mul_eq_zero.mp hcoeff0).resolve_right (MvPolynomial.mem_support_iff.mp hd_max)
  -- Step B: with `c = 0`, prove `IsZPolyPthPower p h` by reverse-lex maximality
  refine ⟨hc0, ?_⟩
  rw [hc0, zero_smul, zero_add] at hpoly_eq
  by_contra hnot
  unfold IsZPolyPthPower at hnot
  push Not at hnot
  let S := h.support.filter (fun d => ∃ k < l, ¬ (p ∣ d k))
  have hS_ne : S.Nonempty := by
    obtain ⟨d, hd, k, hk⟩ := hnot
    have hkl : k < l := by
      by_contra hge
      exact hk (by rw [hsupp_lt d hd k (not_lt.mp hge)]; exact dvd_zero p)
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, k, hkl, hk⟩⟩
  obtain ⟨d₀, hd₀_S, hrevmax⟩ :=
    exists_revlex_max l S hS_ne (fun d hd => hsupp_lt d (Finset.mem_filter.mp hd).1)
  have hd₀_supp : d₀ ∈ h.support := (Finset.mem_filter.mp hd₀_S).1
  have hex_k : ∃ k, ¬ (p ∣ d₀ k) := by
    obtain ⟨k, _, hk⟩ := (Finset.mem_filter.mp hd₀_S).2
    exact ⟨k, hk⟩
  let r₀ := Nat.find hex_k
  have hr₀_ndvd : ¬ (p ∣ d₀ r₀) := Nat.find_spec hex_k
  have hr₀_min : ∀ k < r₀, p ∣ d₀ k := fun k hk => by
    by_contra hnd; exact Nat.find_min hex_k hk hnd
  have hr₀_lt : r₀ < l := by
    by_contra hge
    exact hr₀_ndvd (by rw [hsupp_lt d₀ hd₀_supp r₀ (not_lt.mp hge)]; exact dvd_zero p)
  have hd₀_r₀_pos : 0 < d₀ r₀ := Nat.pos_of_ne_zero fun h0 => hr₀_ndvd (by rw [h0]; exact dvd_zero p)
  let u := d₀ + oneFrom (r₀ + 1)
  have hcu := congrArg (fun P : ZPoly K => P.coeff u) hpoly_eq
  change (∑ r ∈ range l, MvPolynomial.pderiv r h * prodFrom r).coeff u = 0 at hcu
  rw [MvPolynomial.coeff_sum] at hcu
  have hsum_single : ∑ r ∈ range l, (MvPolynomial.pderiv r h * prodFrom r).coeff u =
      h.coeff d₀ * ((d₀ r₀ : ℕ) : K) := by
    rw [Finset.sum_eq_single r₀]
    · rw [hcoeff_term r₀ u hr₀_lt]
      have hle_r₀ : oneFrom r₀ ≤ u := by
        intro j
        simp only [u, Finsupp.add_apply, honeFrom_apply]
        by_cases hj : r₀ = j
        · subst hj
          simp only [le_refl, hr₀_lt, and_self, ↓reduceIte,
            show ¬(r₀ + 1 ≤ r₀) by omega, false_and, add_zero]
          omega
        · split_ifs <;> omega
      simp only [hle_r₀, ↓reduceIte, u, add_tsub_cancel_right]
    · intro r hr hne
      have hrl : r < l := Finset.mem_range.mp hr
      rw [hcoeff_term r u hrl]
      split_ifs with hler
      · let d := u - oneFrom (r + 1)
        by_cases hd_supp : d ∈ h.support
        · by_cases hdvd : p ∣ d r
          · rw [(CharP.cast_eq_zero_iff K p (d r)).mpr hdvd, mul_zero]
          · exfalso
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hdr : d r = d₀ r := by
                simp only [d, u, Finsupp.tsub_apply, Finsupp.add_apply, honeFrom_apply]
                split_ifs <;> omega
              exact hdvd (hdr ▸ hr₀_min r hlt)
            · have hd_S : d ∈ S := Finset.mem_filter.mpr ⟨hd_supp, r, hrl, hdvd⟩
              have hdr : d r = d₀ r + 1 := by
                simp only [d, u, Finsupp.tsub_apply, Finsupp.add_apply, honeFrom_apply]
                split_ifs <;> omega
              have hd_gt : ∀ m, r < m → d m = d₀ m := by
                intro m hm
                by_cases hml : m < l
                · simp only [d, u, Finsupp.tsub_apply, Finsupp.add_apply, honeFrom_apply]
                  split_ifs <;> omega
                · rw [hsupp_lt d hd_supp m (not_lt.mp hml), hsupp_lt d₀ hd₀_supp m (not_lt.mp hml)]
              have hd_ne : d ≠ d₀ := fun heq => by
                have := congrArg (fun f : ℕ →₀ ℕ => f r) heq
                omega
              obtain ⟨j, _, hjlt, hagree⟩ := hrevmax d hd_S hd_ne
              rcases lt_trichotomy j r with hlt' | rfl | hgt'
              · have := hagree r hlt'
                omega
              · omega
              · have := hd_gt j hgt'
                omega
        · rw [MvPolynomial.notMem_support_iff.mp hd_supp, zero_mul]
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr hr₀_lt) hnot
  rw [hsum_single] at hcu
  have h1 : h.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀_supp
  have h2 : ((d₀ r₀ : ℕ) : K) ≠ 0 := fun hz =>
    hr₀_ndvd ((CharP.cast_eq_zero_iff K p (d₀ r₀)).mp hz)
  exact mul_ne_zero h1 h2 hcu

/-- Rational-function-level constant criterion:
for nonzero `f ∈ K(z)`, `δ_z(f) + c • f = 0` iff `c = 0` and `f ∈ K(z^p)`. -/
theorem zEulerDeriv_add_smul_eq_zero_iff {f : ZField K} (hf : f ≠ 0) (c : K) :
    zEulerDeriv f + c • f = 0 ↔ c = 0 ∧ IsZFieldPthPower p f := by
  constructor
  · intro heq
    obtain ⟨a, b, hb0, rfl⟩ := zField_eq_div f
    have hbF := algebraMap_zPoly_ne_zero (K := K) hb0
    have ha0 : a ≠ 0 := by
      intro ha; apply hf; rw [ha, map_zero, zero_div]
    let h : ZPoly K := a * b ^ (p - 1)
    have hh0 : h ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hb0)
    have hbp_eq : algebraMap (ZPoly K) (ZField K) (b ^ p) *
        (algebraMap (ZPoly K) (ZField K) a / algebraMap (ZPoly K) (ZField K) b) =
        algebraMap (ZPoly K) (ZField K) h := by
      simp only [h, map_mul, map_pow]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
      field_simp [hbF]
      calc (algebraMap (ZPoly K) (ZField K) b) ^ p * algebraMap (ZPoly K) (ZField K) a
          = (algebraMap (ZPoly K) (ZField K) b) ^ (p - 1 + 1) * algebraMap (ZPoly K) (ZField K) a := by rw [hp1]
        _ = algebraMap (ZPoly K) (ZField K) a * algebraMap (ZPoly K) (ZField K) b *
              (algebraMap (ZPoly K) (ZField K) b) ^ (p - 1) := by rw [pow_succ]; ring
    have hderiv_bp : zEulerDeriv (algebraMap (ZPoly K) (ZField K) (b ^ p)) = 0 := by
      rw [zEulerDeriv_algebraMap, zPolyEulerDeriv_pow_p (p := p)]
    have hderiv_h : zPolyEulerDeriv h + c • algebraMap (ZPoly K) (ZField K) h = 0 := by
      rw [← zEulerDeriv_algebraMap, ← hbp_eq, Derivation.leibniz, hderiv_bp, smul_zero, add_zero,
        smul_eq_mul, ← mul_smul_comm, ← mul_add, heq, mul_zero]
    obtain ⟨hc0, hh_p⟩ := zPolyEulerDeriv_add_smul_eq_zero (p := p) hh0 hderiv_h
    refine ⟨hc0, h, b ^ p, pow_ne_zero p hb0, hh_p, isZPolyPthPower_pow_p (p := p) b, ?_⟩
    rw [← hbp_eq]
    have hbpF : algebraMap (ZPoly K) (ZField K) (b ^ p) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero p hbF
    field_simp [hbpF]
  · rintro ⟨rfl, a, b, hb0, ha_p, hb_p, rfl⟩
    rw [zero_smul, add_zero, zEulerDeriv_div a b hb0,
      zPolyEulerDeriv_eq_zero_of_isZPolyPthPower ha_p,
      zPolyEulerDeriv_eq_zero_of_isZPolyPthPower hb_p]
    simp

/-- **`arXiv:2307.01712`, Proposition `prop:const` (Part 1 — Exact Description of Constants `𝒞`)**:
an element `y ∈ ℛ` belongs to the ring of constants `𝒞 = {y | ∂ y = 0}` iff for every `ρ ∈ K`
and `k ∈ ℤ` with `(y.coeff ρ).coeff k ≠ 0`, we have `ρ + (k : K) = 0` (hence `ρ ∈ 𝔽_p` and
`k ≡ -ρ (mod p)`) and `(y.coeff ρ).coeff k ∈ K(z^p)`. -/
theorem mem_epcConstants_iff (y : EulerPrimClosure K) :
    y ∈ epcConstants K ↔
      ∀ (ρ : K) (k : ℤ), (y.coeff ρ).coeff k ≠ 0 →
        ρ + (k : K) = 0 ∧ IsZFieldPthPower p ((y.coeff ρ).coeff k) := by
  change epcDeriv y = 0 ↔ _
  rw [epcDeriv_eq_zero_iff_epcEulerDeriv]
  constructor
  · intro hy ρ k hne
    have hρ := congrArg (fun z : EulerPrimClosure K => (z.coeff ρ).coeff k) hy
    rw [epcEulerDeriv_coeff, HahnSeries.coeff_add, zLaurentEulerDeriv_coeff,
      HahnSeries.coeff_smul, add_assoc, ← add_smul, add_comm (k : K) ρ] at hρ
    change zEulerDeriv ((y.coeff ρ).coeff k) + (ρ + (k : K)) • (y.coeff ρ).coeff k = 0 at hρ
    exact (zEulerDeriv_add_smul_eq_zero_iff (p := p) hne (ρ + (k : K))).mp hρ
  · intro h
    apply AddMonoidAlgebra.ext
    ext ρ k
    rw [epcEulerDeriv_coeff, HahnSeries.coeff_add, zLaurentEulerDeriv_coeff,
      HahnSeries.coeff_smul, add_assoc, ← add_smul, add_comm (k : K) ρ]
    change zEulerDeriv ((y.coeff ρ).coeff k) + (ρ + (k : K)) • (y.coeff ρ).coeff k = 0
    by_cases hne : (y.coeff ρ).coeff k = 0
    · rw [hne, map_zero, smul_zero, add_zero]
    · exact (zEulerDeriv_add_smul_eq_zero_iff (p := p) hne (ρ + (k : K))).mpr (h ρ k hne)

/-- Helper: leading coefficient `g.coeff g.order` of a nonzero Hahn series is nonzero. -/
lemma hahn_coeff_order_ne_zero {g : ZLaurent K} (hg : g ≠ 0) :
    g.coeff g.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hg

/-- Helper: `order` of `g ^ n` in `HahnSeries ℤ (ZField K)`. -/
private lemma hahn_order_pow {g : ZLaurent K} (hg : g ≠ 0) (n : ℕ) :
    (g ^ n).order = n * g.order := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, HahnSeries.order_one]
  | succ n ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

/-- **`arXiv:2307.01712`, Proposition `prop:const` (Part 2 — `𝒞` is a Field)**:
despite `ℛ` having zero divisors, its subring of constants `𝒞` is a field! -/
theorem isField_epcConstants (p : ℕ) [Fact p.Prime] [CharP K p] : IsField (epcConstants K) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have : Nontrivial (EulerPrimClosure K) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 := congrArg (fun y : EulerPrimClosure K => y.coeff (0 : K)) h
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, epcOne_coeff_zero] at h0
    exact zero_ne_one h0
  have : CharP (EulerPrimClosure K) p :=
    charP_of_injective_ringHom (algebraMap K (EulerPrimClosure K)).injective p
  refine
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := ?_ }
  rintro ⟨f, hf⟩ hf0
  have hf_ne : f ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hsupp_prime : ∀ ρ ∈ f.coeff.support, ∃ r < p, (r : K) = ρ := by
    intro ρ hρ
    have hfρ : f.coeff ρ ≠ 0 := Finsupp.mem_support_iff.mp hρ
    have hcoeff_ne : (f.coeff ρ).coeff (f.coeff ρ).order ≠ 0 := hahn_coeff_order_ne_zero hfρ
    have hconst := (mem_epcConstants_iff (p := p) f).mp hf ρ (f.coeff ρ).order hcoeff_ne
    have hρ_eq : ρ = -((f.coeff ρ).order : K) := eq_neg_of_add_eq_zero_left hconst.1
    let r : ℕ := Int.toNat ((-((f.coeff ρ).order)) % (p : ℤ))
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_prime.pos
    have hmod_nn : 0 ≤ (-((f.coeff ρ).order)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
    have hmod_lt : (-((f.coeff ρ).order)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos
    refine ⟨r, by omega, ?_⟩
    have hr_int : (r : ℤ) = (-((f.coeff ρ).order)) % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv := Int.emod_add_mul_ediv (-((f.coeff ρ).order)) (p : ℤ)
    have hcast : ((r : ℤ) : K) = -((f.coeff ρ).order : K) := by
      have h1 := congrArg (Int.cast : ℤ → K) hdiv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero K p, zero_mul,
        add_zero, Int.cast_neg] at h1
      rw [hr_int]
      exact h1
    rw [Int.cast_natCast] at hcast
    exact hcast.trans hρ_eq.symm
  have hf_eq : f = ∑ r ∈ range p, epcTerm (r : K) (f.coeff (r : K)) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro ρ
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hρ : ρ ∈ f.coeff.support
    · obtain ⟨r, hr, rfl⟩ := hsupp_prime ρ hρ
      rw [Finset.sum_eq_single r]
      · exact (epcTerm_coeff_eq (r : K) _).symm
      · intro s hs hsr
        have hslt : s < p := Finset.mem_range.mp hs
        have hne : (s : K) ≠ (r : K) := by
          intro heq
          rcases lt_or_gt_of_ne hsr with hlt | hgt
          · have hsub : ((r - s : ℕ) : K) = 0 := by
              rw [Nat.cast_sub (le_of_lt hlt), heq, sub_self]
            have hdvd := (CharP.cast_eq_zero_iff K p (r - s)).mp hsub
            have h0 : r - s = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
          · have hsub : ((s - r : ℕ) : K) = 0 := by
              rw [Nat.cast_sub (le_of_lt hgt), heq, sub_self]
            have hdvd := (CharP.cast_eq_zero_iff K p (s - r)).mp hsub
            have h0 : s - r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
        exact epcTerm_coeff_ne hne _
      · intro hn; exact absurd (Finset.mem_range.mpr hr) hn
    · rw [Finsupp.notMem_support_iff.mp hρ]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases heq : (r : K) = ρ
      · subst heq
        rw [epcTerm_coeff_eq, Finsupp.notMem_support_iff.mp hρ]
      · exact epcTerm_coeff_ne heq _
  let S : ZLaurent K := ∑ r ∈ range p, (f.coeff (r : K)) ^ p
  have hsum_pow_p : ∀ (s : Finset ℕ) (F : ℕ → EulerPrimClosure K),
      (∑ i ∈ s, F i) ^ p = ∑ i ∈ s, (F i) ^ p := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [zero_pow hp_prime.ne_zero]
    | insert a t ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  have hfp : f ^ p = epcTerm 0 S := by
    conv_lhs => rw [hf_eq]
    rw [hsum_pow_p]
    have hpow : ∀ r ∈ range p,
        (epcTerm (r : K) (f.coeff (r : K))) ^ p = epcTerm 0 ((f.coeff (r : K)) ^ p) := by
      intro r _
      unfold epcTerm
      rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
    rw [Finset.sum_congr rfl hpow]
    exact epcTerm_sum 0 (range p) (fun r => (f.coeff (r : K)) ^ p)
  let active : Finset ℕ := (range p).filter (fun r : ℕ => f.coeff (r : K) ≠ 0)
  have hactive_ne : active.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf_ne
    rw [hf_eq]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hzero : f.coeff (r : K) = 0 := by
      by_contra hne
      have : r ∈ active := Finset.mem_filter.mpr ⟨hr, hne⟩
      rw [hemp] at this
      exact Finset.notMem_empty r this
    simp [hzero, epcTerm]
  obtain ⟨r₀, hr₀_act, hr₀_min⟩ :=
    Finset.exists_min_image active (fun r => (f.coeff (r : K)).order) hactive_ne
  have hr₀_range : r₀ ∈ range p := (Finset.mem_filter.mp hr₀_act).1
  have hr₀_ne : f.coeff (r₀ : K) ≠ 0 := (Finset.mem_filter.mp hr₀_act).2
  have horder_strict : ∀ r ∈ active, r ≠ r₀ → (f.coeff (r₀ : K)).order < (f.coeff (r : K)).order := by
    intro r hr hne
    have hle := hr₀_min r hr
    refine lt_of_le_of_ne hle fun heq => hne ?_
    have hr_ne : f.coeff (r : K) ≠ 0 := (Finset.mem_filter.mp hr).2
    have hc1 := ((mem_epcConstants_iff (p := p) f).mp hf (r₀ : K) (f.coeff (r₀ : K)).order
      (hahn_coeff_order_ne_zero hr₀_ne)).1
    have hc2 := ((mem_epcConstants_iff (p := p) f).mp hf (r : K) (f.coeff (r : K)).order
      (hahn_coeff_order_ne_zero hr_ne)).1
    rw [← heq] at hc2
    have hcast_eq : (r : K) = (r₀ : K) := by
      have h1 : (r : K) = -((f.coeff (r₀ : K)).order : K) := eq_neg_of_add_eq_zero_left hc2
      have h2 : (r₀ : K) = -((f.coeff (r₀ : K)).order : K) := eq_neg_of_add_eq_zero_left hc1
      exact h1.trans h2.symm
    have hr_lt : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀_range
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ((r₀ - r : ℕ) : K) = 0 := by rw [Nat.cast_sub (le_of_lt hlt), hcast_eq, sub_self]
      have h0 := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p _).mp hsub) (by omega)
      omega
    · have hsub : ((r - r₀ : ℕ) : K) = 0 := by rw [Nat.cast_sub (le_of_lt hgt), hcast_eq, sub_self]
      have h0 := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p _).mp hsub) (by omega)
      omega
  have hS_ne : S ≠ 0 := by
    intro hS0
    have hc := congrArg (fun g : ZLaurent K => g.coeff ((p : ℤ) * (f.coeff (r₀ : K)).order)) hS0
    simp only [S, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
    rw [Finset.sum_eq_single r₀] at hc
    · have hord_pow : ((f.coeff (r₀ : K)) ^ p).order = (p : ℤ) * (f.coeff (r₀ : K)).order :=
        hahn_order_pow hr₀_ne p
      rw [← hord_pow] at hc
      exact hahn_coeff_order_ne_zero (pow_ne_zero p hr₀_ne) hc
    · intro r hr hne
      by_cases hfr : f.coeff (r : K) = 0
      · rw [hfr, zero_pow hp_prime.ne_zero, HahnSeries.coeff_zero]
      · have hact : r ∈ active := Finset.mem_filter.mpr ⟨hr, hfr⟩
        have hlt := horder_strict r hact hne
        have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_prime.pos
        have hord_lt : (p : ℤ) * (f.coeff (r₀ : K)).order < ((f.coeff (r : K)) ^ p).order := by
          rw [hahn_order_pow hfr p]
          exact mul_lt_mul_of_pos_left hlt hp_pos
        exact HahnSeries.coeff_eq_zero_of_lt_order hord_lt
    · intro hn; exact absurd hr₀_range hn
  have hSinv_const : epcTerm 0 S⁻¹ ∈ epcConstants K := by
    have hS_const : epcTerm 0 S ∈ epcConstants K := by
      rw [← hfp]
      exact (epcConstants K).pow_mem hf p
    have hmul1 : epcTerm 0 S * epcTerm 0 S⁻¹ = 1 := by
      unfold epcTerm
      rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hS_ne]
      rfl
    have hd0 : epcDeriv (epcTerm 0 S * epcTerm 0 S⁻¹) = 0 := by
      rw [hmul1]; exact epcDeriv.map_one_eq_zero
    rw [Derivation.leibniz, show epcDeriv (epcTerm 0 S) = 0 from hS_const, smul_zero, add_zero,
      smul_eq_mul] at hd0
    have hd1 := congrArg (epcTerm 0 S⁻¹ * ·) hd0
    rw [mul_zero, ← mul_assoc] at hd1
    have hmul2 : epcTerm 0 S⁻¹ * epcTerm 0 S = 1 := by rw [mul_comm, hmul1]
    rw [hmul2, one_mul] at hd1
    exact hd1
  let g : epcConstants K := ⟨f ^ (p - 1) * epcTerm 0 S⁻¹,
    (epcConstants K).mul_mem ((epcConstants K).pow_mem hf (p - 1)) hSinv_const⟩
  refine ⟨g, Subtype.ext ?_⟩
  change f * (f ^ (p - 1) * epcTerm 0 S⁻¹) = 1
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le, hfp]
  unfold epcTerm
  rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hS_ne]
  rfl

end CharPConstants

end FuchsArbitraryChar
end
