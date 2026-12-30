module

public import FuchsArbitraryChar.CoreDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Differential Operators, Indicial Polynomials, and Hasse Derivatives
(`arXiv:2307.01712`, Sections 2.1 & 3.3)

Defines shift-zero linear differential operators `L = ∑_{m ≥ 0} ∑_{j ≤ n} c_{m,j} x^{m+j} ∂^j`
over an arbitrary commutative ring/field `K` (characteristic `0` or `p`), their initial Euler
form `L₀`, positive-shift tail `T = L₀ - L`, regular singularity criterion (`c_{0,n} ≠ 0`),
falling factorial polynomials `s^{\underline j}`, indicial polynomial `χ_L`, and divided
(Hasse) derivatives `P^{[l]}` with Taylor expansion and exact root multiplicity characterization
in arbitrary characteristic (`lem:vanishingHasse`).
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-! ### Part 1: Shift-Zero Linear Differential Operators & Indicial Polynomial -/

lemma fallingPoly_zero (K : Type*) [CommRing K] : fallingPoly K 0 = 1 := by
  simp [fallingPoly]

lemma fallingPoly_succ (K : Type*) [CommRing K] (j : ℕ) :
    fallingPoly K (j + 1) = fallingPoly K j * (Polynomial.X - Polynomial.C (j : K)) := by
  simp [fallingPoly, Finset.prod_range_succ]

lemma fallingPoly_monic (K : Type*) [CommRing K] (j : ℕ) : (fallingPoly K j).Monic := by
  induction j with
  | zero => rw [fallingPoly_zero]; exact Polynomial.monic_one
  | succ j ih => rw [fallingPoly_succ]; exact ih.mul (Polynomial.monic_X_sub_C _)

lemma fallingPoly_natDegree (K : Type*) [CommRing K] [Nontrivial K] (j : ℕ) :
    (fallingPoly K j).natDegree = j := by
  induction j with
  | zero => rw [fallingPoly_zero]; simp
  | succ j ih =>
    rw [fallingPoly_succ, (fallingPoly_monic K j).natDegree_mul (Polynomial.monic_X_sub_C _),
      ih, Polynomial.natDegree_X_sub_C]

lemma eval_fallingPoly {K : Type*} [CommRing K] (j : ℕ) (a : K) :
    (fallingPoly K j).eval a = ∏ r ∈ range j, (a - (r : K)) := by
  simp [fallingPoly, Polynomial.eval_prod]

lemma indicialPoly_initialForm {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) :
    indicialPoly L.initialForm = indicialPoly L := by
  simp [indicialPoly, ShiftZeroDiffOp.initialForm]

lemma natDegree_indicialPoly_le {K : Type*} [CommRing K] [Nontrivial K] (L : ShiftZeroDiffOp K) :
    (indicialPoly L).natDegree ≤ L.order := by
  unfold indicialPoly
  have haux : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ L.order) →
      (∑ j ∈ s, Polynomial.C (L.coeff 0 j) * fallingPoly K j).natDegree ≤ L.order := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hle
      rw [Finset.sum_insert ha]
      refine le_trans (Polynomial.natDegree_add_le _ _)
        (max_le ?_ (ih fun j hj => hle j (Finset.mem_insert_of_mem hj)))
      calc (Polynomial.C (L.coeff 0 a) * fallingPoly K a).natDegree
          ≤ (Polynomial.C (L.coeff 0 a)).natDegree + (fallingPoly K a).natDegree :=
            Polynomial.natDegree_mul_le
        _ = a := by rw [Polynomial.natDegree_C, zero_add, fallingPoly_natDegree]
        _ ≤ L.order := hle a (Finset.mem_insert_self a t)
  exact haux (range (L.order + 1)) fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

lemma coeff_indicialPoly_order {K : Type*} [CommRing K] [Nontrivial K] (L : ShiftZeroDiffOp K) :
    (indicialPoly L).coeff L.order = L.coeff 0 L.order := by
  unfold indicialPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hlow : ∑ j ∈ range L.order, (Polynomial.C (L.coeff 0 j) * fallingPoly K j).coeff L.order = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hj' : j < L.order := Finset.mem_range.mp hj
    calc (Polynomial.C (L.coeff 0 j) * fallingPoly K j).natDegree
        ≤ (Polynomial.C (L.coeff 0 j)).natDegree + (fallingPoly K j).natDegree :=
          Polynomial.natDegree_mul_le
      _ = j := by rw [Polynomial.natDegree_C, zero_add, fallingPoly_natDegree]
      _ < L.order := hj'
  have htop : (fallingPoly K L.order).coeff L.order = 1 := by
    have hdeg := fallingPoly_natDegree K L.order
    have hmon := (fallingPoly_monic K L.order).coeff_natDegree
    rwa [hdeg] at hmon
  rw [hlow, zero_add, Polynomial.coeff_C_mul, htop, mul_one]

lemma natDegree_indicialPoly_of_isRegularSingular {K : Type*} [CommRing K] [Nontrivial K]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) :
    (indicialPoly L).natDegree = L.order := by
  refine le_antisymm (natDegree_indicialPoly_le L) ?_
  exact Polynomial.le_natDegree_of_ne_zero (by rw [coeff_indicialPoly_order]; exact hreg)

lemma indicialPoly_ne_zero_of_isRegularSingular {K : Type*} [CommRing K] [Nontrivial K]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) :
    indicialPoly L ≠ 0 := by
  intro h0
  have := coeff_indicialPoly_order L
  rw [h0, Polynomial.coeff_zero] at this
  exact hreg this.symm

/-! ### Part 2: Divided (Hasse) Derivatives & Arbitrary-Characteristic Multiplicity Criterion -/

lemma coeff_hasseDeriv {K : Type*} [CommRing K] (l : ℕ) (P : K[X]) (m : ℕ) :
    (hasseDeriv l P).coeff m = (((m + l).choose l : ℕ) : K) * P.coeff (m + l) := by
  unfold hasseDeriv
  rw [Polynomial.finsetSum_coeff]
  by_cases hml : m + l < P.natDegree + 1
  · rw [Finset.sum_eq_single (m + l)]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
    · intro k _ hkne
      split_ifs with hlk
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : m ≠ k - l := by omega
        simp [hne]
      · simp
    · intro hn; exact absurd (Finset.mem_range.mpr hml) hn
  · have hP0 : P.coeff (m + l) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, mul_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k < P.natDegree + 1 := Finset.mem_range.mp hk
    split_ifs with hlk
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : m ≠ k - l := by omega
      simp [hne]
    · simp

lemma hasseDeriv_zero {K : Type*} [CommRing K] (P : K[X]) : hasseDeriv 0 P = P := by
  ext m; simp [coeff_hasseDeriv]

lemma hasseDeriv_zero_poly {K : Type*} [CommRing K] (l : ℕ) : hasseDeriv l (0 : K[X]) = 0 := by
  ext m; simp [coeff_hasseDeriv]

lemma hasseDeriv_add {K : Type*} [CommRing K] (l : ℕ) (P Q : K[X]) :
    hasseDeriv l (P + Q) = hasseDeriv l P + hasseDeriv l Q := by
  ext m; simp [coeff_hasseDeriv, mul_add]

lemma hasseDeriv_C_mul {K : Type*} [CommRing K] (l : ℕ) (c : K) (P : K[X]) :
    hasseDeriv l (Polynomial.C c * P) = Polynomial.C c * hasseDeriv l P := by
  ext m; simp [coeff_hasseDeriv]; ring

lemma hasseDeriv_sum {ι K : Type*} [CommRing K] (l : ℕ) (s : Finset ι) (f : ι → K[X]) :
    hasseDeriv l (∑ i ∈ s, f i) = ∑ i ∈ s, hasseDeriv l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasseDeriv_zero_poly]
  | insert a t ha ih => simp [Finset.sum_insert ha, hasseDeriv_add, ih]

lemma hasseDeriv_eq_zero_of_natDegree_lt {K : Type*} [CommRing K] {l : ℕ} {P : K[X]}
    (h : P.natDegree < l) : hasseDeriv l P = 0 := by
  ext m
  rw [coeff_hasseDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
    Polynomial.coeff_zero]

lemma hasseDeriv_X_sub_C {K : Type*} [CommRing K] (a : K) (l : ℕ) :
    hasseDeriv l (Polynomial.X - Polynomial.C a) =
      if l = 0 then Polynomial.X - Polynomial.C a else if l = 1 then 1 else 0 := by
  ext m
  rw [coeff_hasseDeriv]
  rcases l with _ | _ | l
  · simp
  · rcases m with _ | m
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · have h2 : 1 ≠ m + (l + 1 + 1) := by omega
    simp [Polynomial.coeff_X, Polynomial.coeff_C, h2]

/-- Leibniz rule for Hasse derivatives: `(P * Q)^{[l]} = ∑_{i=0}^l P^{[i]} Q^{[l-i]}`. -/
lemma hasseDeriv_mul {K : Type*} [CommRing K] (l : ℕ) (P Q : K[X]) :
    hasseDeriv l (P * Q) = ∑ i ∈ range (l + 1), hasseDeriv i P * hasseDeriv (l - i) Q := by
  ext m
  rw [coeff_hasseDeriv, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul, coeff_hasseDeriv]
  have hvand : ∀ u v : ℕ, u + v = m + l →
      (((m + l).choose l : ℕ) : K) * (P.coeff u * Q.coeff v) =
        ∑ i ∈ range (l + 1),
          ((u.choose i : ℕ) : K) * P.coeff u * (((v.choose (l - i) : ℕ) : K) * Q.coeff v) := by
    intro u v huv
    have hch : (m + l).choose l = ∑ i ∈ range (l + 1), u.choose i * v.choose (l - i) := by
      rw [← huv, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u.choose i * v.choose j) l]
    have hchK : (((m + l).choose l : ℕ) : K) =
        ∑ i ∈ range (l + 1), ((u.choose i : ℕ) : K) * ((v.choose (l - i) : ℕ) : K) := by
      rw [hch]; push_cast; rfl
    rw [hchK, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.mul_sum]
  have hLHS : ∑ x ∈ Finset.antidiagonal (m + l), (((m + l).choose l : ℕ) : K) * (P.coeff x.1 * Q.coeff x.2) =
      ∑ i ∈ range (l + 1), ∑ x ∈ Finset.antidiagonal (m + l),
        ((x.1.choose i : ℕ) : K) * P.coeff x.1 * (((x.2.choose (l - i) : ℕ) : K) * Q.coeff x.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => hvand x.1 x.2 (Finset.mem_antidiagonal.mp hx)
  rw [hLHS]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfilt : ∑ x ∈ Finset.antidiagonal (m + l),
        ((x.1.choose i : ℕ) : K) * P.coeff x.1 * (((x.2.choose (l - i) : ℕ) : K) * Q.coeff x.2) =
      ∑ x ∈ (Finset.antidiagonal (m + l)).filter (fun q => i ≤ q.1 ∧ l - i ≤ q.2),
        ((x.1.choose i : ℕ) : K) * P.coeff x.1 * (((x.2.choose (l - i) : ℕ) : K) * Q.coeff x.2) := by
    symm
    refine Finset.sum_filter_of_ne fun q _ hne => ?_
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hne (by simp [Nat.choose_eq_zero_of_lt h1])
    · exact hne (by simp [Nat.choose_eq_zero_of_lt h2])
  rw [hfilt]
  symm
  refine Finset.sum_nbij' (fun p => (p.1 + i, p.2 + (l - i))) (fun q => (q.1 - i, q.2 - (l - i)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq1, hq2, hq3⟩
    have hqs := Finset.mem_antidiagonal.mp hq1
    exact Finset.mem_antidiagonal.mpr (by omega)
  · intro p _; ext <;> dsimp <;> omega
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, hq2, hq3⟩
    ext <;> dsimp <;> omega
  · intro p _; rfl

/-- Recurrence for Hasse derivatives of a product with a linear factor `X - C a`. -/
lemma hasseDeriv_mul_X_sub_C {K : Type*} [CommRing K] (l : ℕ) (P : K[X]) (a : K) :
    hasseDeriv (l + 1) (P * (Polynomial.X - Polynomial.C a)) =
      hasseDeriv l P + hasseDeriv (l + 1) P * (Polynomial.X - Polynomial.C a) := by
  rw [hasseDeriv_mul, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ i ∈ range l, hasseDeriv i P * hasseDeriv (l + 1 - i) (Polynomial.X - Polynomial.C a) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < l := Finset.mem_range.mp hi
    rw [hasseDeriv_X_sub_C]
    have h0 : l + 1 - i ≠ 0 := by omega
    have h1 : l + 1 - i ≠ 1 := by omega
    simp [h0, h1]
  rw [hzero, zero_add]
  have h1 : l + 1 - l = 1 := by omega
  have h0 : l + 1 - (l + 1) = 0 := by omega
  rw [h1, h0, hasseDeriv_X_sub_C, hasseDeriv_X_sub_C]
  simp

/-- Falling-factorial Hasse recurrence (`arXiv:2307.01712`, Section 3.3, lemma before `lem:66mon`):
`(s^{\underline k})^{[l]} + (s^{\underline k})^{[l+1]} (s - k) = (s^{\underline{k+1}})^{[l+1]}`. -/
lemma hasseDeriv_falling_recurrence {K : Type*} [CommRing K] (k l : ℕ) :
    hasseDeriv l (fallingPoly K k) +
      hasseDeriv (l + 1) (fallingPoly K k) * (Polynomial.X - Polynomial.C (k : K)) =
      hasseDeriv (l + 1) (fallingPoly K (k + 1)) := by
  rw [fallingPoly_succ, hasseDeriv_mul_X_sub_C]

lemma coeff_comp_X_add_C {K : Type*} [CommRing K] (P : K[X]) (a : K) (l : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff l = (hasseDeriv l P).eval a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, hasseDeriv_add, Polynomial.eval_add]
  | monomial k c =>
    have hcomp : (Polynomial.monomial k c).comp (Polynomial.X + Polynomial.C a) =
        Polynomial.C c * (Polynomial.X + Polynomial.C a) ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    have hterm : ∀ i : ℕ,
        Polynomial.C c * (Polynomial.X ^ i * Polynomial.C a ^ (k - i) * ((k.choose i : ℕ) : K[X])) =
          Polynomial.C (c * a ^ (k - i) * ((k.choose i : ℕ) : K)) * Polynomial.X ^ i := by
      intro i
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [hcomp, add_pow, Finset.mul_sum]
    simp_rw [hterm]
    rw [Polynomial.finsetSum_coeff]
    have hhasse : hasseDeriv l (Polynomial.monomial k c) =
        if l ≤ k then Polynomial.C (((k.choose l : ℕ) : K) * c) * Polynomial.X ^ (k - l) else 0 := by
      ext m
      rw [coeff_hasseDeriv, Polynomial.coeff_monomial]
      by_cases hlk : l ≤ k
      · simp only [hlk, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hmk : k = m + l
        · subst hmk; simp
        · have hsub : ¬(m = k - l) := by omega
          simp [hmk, hsub]
      · have hne : ¬(k = m + l) := by omega
        simp [hlk, hne]
    rw [hhasse]
    by_cases hlk : l ≤ k
    · simp only [hlk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [Finset.sum_eq_single l]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        ring
      · intro i _ hil
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [hil.symm]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hlk)) hn
    · simp only [hlk, ↓reduceIte, Polynomial.eval_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : l ≠ i := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hi']

/-- Exact Taylor expansion in arbitrary characteristic via Hasse derivatives:
`P(X + a) = ∑_{l=0}^{\deg P} P^{[l]}(a) X^l`. -/
lemma comp_X_add_C_eq_sum_hasseDeriv {K : Type*} [CommRing K] (P : K[X]) (a : K) :
    P.comp (Polynomial.X + Polynomial.C a) =
      ∑ l ∈ range (P.natDegree + 1), Polynomial.C ((hasseDeriv l P).eval a) * Polynomial.X ^ l := by
  ext l
  rw [coeff_comp_X_add_C, Polynomial.finsetSum_coeff]
  by_cases hl : l < P.natDegree + 1
  · rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hil; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hil.symm]
    · intro hn; exact absurd (Finset.mem_range.mpr hl) hn
  · rw [hasseDeriv_eq_zero_of_natDegree_lt (by omega), Polynomial.eval_zero]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : l ≠ i := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hi']

/-- **`arXiv:2307.01712`, Lemma `lem:vanishingHasse`**: over ANY field `K` of arbitrary
characteristic, for a nonzero polynomial `P ∈ K[X]`, `a ∈ K` is a root of `P` of multiplicity `m`
iff `(hasseDeriv i P).eval a = 0` for all `i < m` and `(hasseDeriv m P).eval a ≠ 0`. -/
theorem rootMultiplicity_eq_iff_hasseDeriv {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    (a : K) (m : ℕ) :
    P.rootMultiplicity a = m ↔
      (∀ i < m, (hasseDeriv i P).eval a = 0) ∧ (hasseDeriv m P).eval a ≠ 0 := by
  set Q : K[X] := P.comp (Polynomial.X + Polynomial.C a)
  have hQP : Q.comp (Polynomial.X - Polynomial.C a) = P := by
    simp only [Q, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
  have hdvd_iff : ∀ k : ℕ, (Polynomial.X - Polynomial.C a) ^ k ∣ P ↔ ∀ i < k, (hasseDeriv i P).eval a = 0 := by
    intro k
    have hX_iff : (Polynomial.X - Polynomial.C a) ^ k ∣ P ↔ Polynomial.X ^ k ∣ Q := by
      constructor
      · rintro ⟨R, rfl⟩
        refine ⟨R.comp (Polynomial.X + Polynomial.C a), ?_⟩
        simp only [Q, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      · rintro ⟨R, hR⟩
        refine ⟨R.comp (Polynomial.X - Polynomial.C a), ?_⟩
        rw [← hQP, hR, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hX_iff, Polynomial.X_pow_dvd_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [coeff_comp_X_add_C]
  have hrm : P.rootMultiplicity a = m ↔
      m ≤ P.rootMultiplicity a ∧ ¬ (m + 1 ≤ P.rootMultiplicity a) := by omega
  rw [hrm, Polynomial.le_rootMultiplicity_iff hP, Polynomial.le_rootMultiplicity_iff hP]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (hdvd_iff m).mp h1
    refine ⟨h1', fun hm => h2 ((hdvd_iff (m + 1)).mpr fun i hi => ?_)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact h1' i hlt
    · exact hm
  · rintro ⟨h1, h2⟩
    refine ⟨(hdvd_iff m).mpr h1, fun h3 => h2 ((hdvd_iff (m + 1)).mp h3 m (Nat.lt_succ_self m))⟩

lemma eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity {K : Type*} [Field K] {P : K[X]}
    (hP : P ≠ 0) (a : K) {i : ℕ} (hi : i < P.rootMultiplicity a) :
    (hasseDeriv i P).eval a = 0 :=
  ((rootMultiplicity_eq_iff_hasseDeriv hP a (P.rootMultiplicity a)).mp rfl).1 i hi

lemma eval_hasseDeriv_rootMultiplicity_ne_zero {K : Type*} [Field K] {P : K[X]}
    (hP : P ≠ 0) (a : K) :
    (hasseDeriv (P.rootMultiplicity a) P).eval a ≠ 0 :=
  ((rootMultiplicity_eq_iff_hasseDeriv hP a (P.rootMultiplicity a)).mp rfl).2

/-- Relation between Hasse derivatives and iterated ordinary derivatives:
`l! • P^{[l]} = ∂^l P` over any commutative ring `K`. -/
lemma factorial_smul_hasseDeriv {K : Type*} [CommRing K] (l : ℕ) (P : K[X]) :
    (l.factorial : K) • hasseDeriv l P = Polynomial.derivative^[l] P := by
  ext m
  rw [Polynomial.coeff_smul, smul_eq_mul, coeff_hasseDeriv, Polynomial.coeff_iterate_derivative]
  have hdesc : l.factorial * (m + l).choose l = (m + l).descFactorial l :=
    (Nat.descFactorial_eq_factorial_mul_choose (m + l) l).symm
  have hdescK : (l.factorial : K) * (((m + l).choose l : ℕ) : K) = (((m + l).descFactorial l : ℕ) : K) := by
    rw [← Nat.cast_mul, hdesc]
  rw [← mul_assoc, hdescK, nsmul_eq_mul]

end FuchsArbitraryChar
end
