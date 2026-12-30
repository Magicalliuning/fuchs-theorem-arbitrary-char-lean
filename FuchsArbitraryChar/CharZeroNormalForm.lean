module

public import FuchsArbitraryChar.CharZeroDefs
public import FuchsArbitraryChar.DiffOp
public import FuchsArbitraryChar.Perturbation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic-Zero Formal Normal Form & Fuchs–Frobenius Theorem
(`arXiv:2307.01712`, Section 2)

Proves the formal characteristic-0 results of Fürnsinn–Hauser over any field `K` of
characteristic `0`:
1. `logDerivIter_eq_sum_hasseDeriv` & `applyOp_initialForm_apply` (`lem:taylorL` &
   `lem:substitutionz`): Frobenius Taylor expansion of `x^j ∂^j` and Euler operators `L₀`
   on `x^ρ K[z]⟦x⟧` in terms of Hasse derivatives of `χ_L`.
2. `CharZeroFSpace L ρ₀`: the resonant logarithmic space
   `ℱ^Ω = ∑_k x^{ρ₀+k} K[z]_{< degBound L ρ₀ k}`, where
   `degBound L ρ₀ k = ∑_{r=0}^k mult(χ_L, ρ₀ + r)`.
3. `eulerPolyOp_ker_iff` (`lem:kernelL0`) and `eulerPolyOp_rightInv` (`lem:image`):
   exact kernel, direct complement `ℋ`, and constructive right inverse `S₀` of `L₀` onto `x · ℱ^Ω`.
4. `normal_form_theorem_charZero_formal` (`thm:nft0`(c)): explicit automorphism
   `u = Id - S₀ ∘ T` with inverse `v = ∑_{m ≥ 0} (S₀ ∘ T)^m` satisfying `L ∘ v = L₀` on `ℱ^Ω`
   (for arbitrary regular or irregular singularities).
5. `fuchs_frobenius_coset_basis_charZero` & `fuchs_frobenius_full_dimension_charZero`
   (`thm:sol0`): explicit `K`-basis `y_{k,i} = v(x^{ρ₀+k} z^i)` of `ker(L)` on `ℱ^Ω` with
   leading term `x^{ρ₀+k} z^i`, and full dimension `n = L.order` when `L` is regular singular
   and `χ_L` splits over `K`.
6. `apparent_singularities_charZero_formal` (Apparent Singularities Theorem): when all roots
   in the coset are simple and `Im(T) ⊆ Im(L₀)` on pure power series `K⟦x⟧`, every lifted
   solution is logarithm-free.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Polynomial Finset

/-! ### Part 1: Formal Logarithmic Series & Frobenius Taylor Expansion (`lem:taylorL`, `lem:substitutionz`) -/

/-- **`arXiv:2307.01712`, Lemma `lem:taylorL` (monomial basis, arbitrary characteristic)**:
`x^j ∂^j (x^a p(z)) = x^a ∑_{l=0}^j (s^{\underline j})^{[l]}(a) · p^{(l)}(z)`. -/
theorem logDerivIter_eq_sum_hasseDeriv {K : Type*} [CommRing K] (a : K) (j : ℕ) (p : K[X]) :
    logDerivIter a j p =
      ∑ l ∈ range (j + 1),
        Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) * (Polynomial.derivative^[l] p) := by
  induction j with
  | zero =>
    simp [logDerivIter_zero, hasseDeriv_zero, fallingPoly_zero]
  | succ j ih =>
    rw [logDerivIter_succ, ih, Finset.mul_sum, map_sum]
    have h1 : ∀ l : ℕ,
        Polynomial.C (a - (j : K)) *
          (Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) * Polynomial.derivative^[l] p) =
        Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a * (a - (j : K))) *
          Polynomial.derivative^[l] p := fun l => by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (a - (j : K))]
    have h2 : ∀ l : ℕ,
        Polynomial.derivative
          (Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) * Polynomial.derivative^[l] p) =
        Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) *
          Polynomial.derivative^[l + 1] p := fun l => by
      rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply']
    simp_rw [h1, h2]
    rw [Finset.sum_range_succ' (fun l =>
      Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a * (a - (j : K))) *
        Polynomial.derivative^[l] p) j]
    rw [Finset.sum_range_succ (fun l =>
      Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) *
        Polynomial.derivative^[l + 1] p) j]
    rw [Finset.sum_range_succ' (fun l =>
      Polynomial.C ((hasseDeriv l (fallingPoly K (j + 1))).eval a) *
        Polynomial.derivative^[l] p) (j + 1)]
    rw [Finset.sum_range_succ (fun l =>
      Polynomial.C ((hasseDeriv (l + 1) (fallingPoly K (j + 1))).eval a) *
        Polynomial.derivative^[l + 1] p) j]
    have hzero_term :
        Polynomial.C ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) *
          Polynomial.derivative^[0] p =
        Polynomial.C ((hasseDeriv 0 (fallingPoly K (j + 1))).eval a) *
          Polynomial.derivative^[0] p := by
      simp [hasseDeriv_zero, fallingPoly_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X]
    have htop_term :
        Polynomial.C ((hasseDeriv j (fallingPoly K j)).eval a) *
          Polynomial.derivative^[j + 1] p =
        Polynomial.C ((hasseDeriv (j + 1) (fallingPoly K (j + 1))).eval a) *
          Polynomial.derivative^[j + 1] p := by
      have hrec := congrArg (Polynomial.eval a) (hasseDeriv_falling_recurrence (K := K) j j)
      have hvan : hasseDeriv (j + 1) (fallingPoly K j) = 0 := by
        by_cases hnt : Nontrivial K
        · exact hasseDeriv_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; omega)
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exact Subsingleton.elim _ _
      rw [hvan, zero_mul, add_zero] at hrec
      rw [hrec]
    have hmid :
        (∑ l ∈ range j,
          Polynomial.C ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) *
            Polynomial.derivative^[l + 1] p) +
        (∑ l ∈ range j,
          Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) *
            Polynomial.derivative^[l + 1] p) =
        ∑ l ∈ range j,
          Polynomial.C ((hasseDeriv (l + 1) (fallingPoly K (j + 1))).eval a) *
            Polynomial.derivative^[l + 1] p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hrec := congrArg (Polynomial.eval a) (hasseDeriv_falling_recurrence (K := K) j l)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hrec
      rw [← add_mul, ← Polynomial.C_add, add_comm, hrec]
    calc
      ((∑ l ∈ range j,
          Polynomial.C ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) *
            Polynomial.derivative^[l + 1] p) +
        Polynomial.C ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) *
          Polynomial.derivative^[0] p) +
      ((∑ l ∈ range j,
          Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) *
            Polynomial.derivative^[l + 1] p) +
        Polynomial.C ((hasseDeriv j (fallingPoly K j)).eval a) *
          Polynomial.derivative^[j + 1] p)
      _ = ((∑ l ∈ range j,
            Polynomial.C ((hasseDeriv (l + 1) (fallingPoly K j)).eval a * (a - (j : K))) *
              Polynomial.derivative^[l + 1] p) +
           (∑ l ∈ range j,
            Polynomial.C ((hasseDeriv l (fallingPoly K j)).eval a) *
              Polynomial.derivative^[l + 1] p)) +
          Polynomial.C ((hasseDeriv j (fallingPoly K j)).eval a) *
            Polynomial.derivative^[j + 1] p +
          Polynomial.C ((hasseDeriv 0 (fallingPoly K j)).eval a * (a - (j : K))) *
            Polynomial.derivative^[0] p := by abel
      _ = _ := by rw [hmid, htop_term, hzero_term]

lemma applyOp_decomp {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    applyOp L ρ₀ = applyOp L.initialForm ρ₀ - applyOp L.tail ρ₀ := by
  ext f n : 2
  change (applyOp L ρ₀ f) n = (applyOp L.initialForm ρ₀ f) n - (applyOp L.tail ρ₀ f) n
  simp only [applyOp, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.initialForm,
    ShiftZeroDiffOp.tail]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- **`arXiv:2307.01712`, Lemma `lem:substitutionz`**:
`L₀(x^{ρ₀ + n} p(z)) = x^{ρ₀ + n} ∑_{l=0}^{L.order} χ_L^{[l]}(ρ₀ + n) · p^{(l)}(z)`. -/
theorem applyOp_initialForm_apply {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : LogSeries K) (n : ℕ) :
    applyOp L.initialForm ρ₀ f n = eulerPolyOp L (ρ₀ + (n : K)) (f n) := by
  simp only [applyOp, eulerPolyOp, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.initialForm]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, Nat.sub_zero]
    have hstep : ∀ j ∈ range (L.order + 1),
        Polynomial.C (L.coeff 0 j) * logDerivIter (ρ₀ + (n : K)) j (f n) =
        ∑ l ∈ range (L.order + 1),
          Polynomial.C (L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (ρ₀ + (n : K))) *
            Polynomial.derivative^[l] (f n) := by
      intro j hj
      have hjle : j ≤ L.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [logDerivIter_eq_sum_hasseDeriv, Finset.mul_sum]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_).trans
        (Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, ← Polynomial.C_mul])
      have hgt : j < l := by simp only [Finset.mem_range] at hl; omega
      have hvan : hasseDeriv l (fallingPoly K j) = 0 := by
        by_cases hnt : Nontrivial K
        · exact hasseDeriv_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; exact hgt)
        · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _
      simp [hvan]
    have hC : ∀ l, ∑ j ∈ range (L.order + 1),
        Polynomial.C (L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (ρ₀ + (n : K))) =
        Polynomial.C (∑ j ∈ range (L.order + 1),
          L.coeff 0 j * (hasseDeriv l (fallingPoly K j)).eval (ρ₀ + (n : K))) :=
      fun _ => (map_sum Polynomial.C _ _).symm
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hC l]
    congr 2
    unfold indicialPoly
    rw [hasseDeriv_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  · intro m _ hm; simp [hm]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- On monomials `z^i`, `eulerPolyOp L a (X^i)` reproduces the exact formula of `lem:substitutionz`. -/
lemma eulerPolyOp_X_pow {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K) (a : K) (i : ℕ) :
    eulerPolyOp L a (Polynomial.X ^ i) =
      ∑ l ∈ range (L.order + 1),
        if l ≤ i then
          Polynomial.C ((hasseDeriv l (indicialPoly L)).eval a * ((i.descFactorial l : ℕ) : K)) *
            Polynomial.X ^ (i - l)
        else 0 := by
  simp only [eulerPolyOp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun l _ => ?_
  ext m
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Polynomial.coeff_X_pow]
  by_cases hli : l ≤ i
  · simp only [hli, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hml : m + l = i
    · subst hml
      simp [nsmul_eq_mul]
    · have hm : m ≠ i - l := by omega
      simp [hml, hm]
  · have hml : m + l ≠ i := by omega
    simp [hli, hml]

lemma applyOp_tail_strictlyOrderIncreasing {K : Type*} [CommRing K] (L : ShiftZeroDiffOp K)
    (ρ₀ : K) : StrictlyOrderIncreasing (applyOp L.tail ρ₀) := by
  intro f n hvan
  simp only [applyOp, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.tail]
  refine Finset.sum_eq_zero fun m hm => ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hlt : n - m < n := by
      have hm' : m < n + 1 := Finset.mem_range.mp hm
      omega
    rw [hvan (n - m) hlt]
    simp

/-! ### Part 2: Degree-Bounded Polynomials, Kernel & Constructive Right Inverse (`lem:kernelL0`, `lem:image`) -/

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma eulerPolyOp_mem_polyDegLT {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (a : K)
    {d : ℕ} {p : K[X]} (hp : p ∈ PolyDegLT K d) :
    eulerPolyOp L a p ∈ PolyDegLT K (d - (indicialPoly L).rootMultiplicity a) := by
  simp only [eulerPolyOp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < (indicialPoly L).rootMultiplicity a
  · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hl, map_zero, zero_mul]
    exact (PolyDegLT K _).zero_mem
  · have hge : (indicialPoly L).rootMultiplicity a ≤ l := not_lt.mp hl
    have h1 : Polynomial.derivative^[l] p ∈ PolyDegLT K (d - (indicialPoly L).rootMultiplicity a) :=
      polyDegLT_mono (Nat.sub_le_sub_left hge d) (iterate_derivative_mem_polyDegLT hp)
    have h2 := (PolyDegLT K _).smul_mem ((hasseDeriv l (indicialPoly L)).eval a) h1
    simpa [Polynomial.smul_eq_C_mul] using h2

omit [CharZero K] in
lemma eulerPolyOp_eq_zero_of_mem_polyDegLT_mult {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0)
    (a : K) {p : K[X]} (hp : p ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity a)) :
    eulerPolyOp L a p = 0 := by
  have hmem := eulerPolyOp_mem_polyDegLT hχ a hp
  rw [Nat.sub_self] at hmem
  exact polyDegLT_zero.mp hmem

omit [CharZero K] in
lemma eulerPolyOp_coeff_top {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (a : K)
    {p : K[X]} {d : ℕ} (hp : p ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity a + d + 1)) :
    (eulerPolyOp L a p).coeff d =
      (hasseDeriv ((indicialPoly L).rootMultiplicity a) (indicialPoly L)).eval a *
        ((((indicialPoly L).rootMultiplicity a + d).descFactorial
          ((indicialPoly L).rootMultiplicity a) : ℕ) : K) *
        p.coeff ((indicialPoly L).rootMultiplicity a + d) := by
  set m := (indicialPoly L).rootMultiplicity a
  have hm_le : m ≤ L.order := by
    classical
    have h1 : m ≤ (indicialPoly L).natDegree := by
      change (indicialPoly L).rootMultiplicity a ≤ (indicialPoly L).natDegree
      rw [← Polynomial.count_roots]
      exact (Multiset.count_le_card a _).trans (Polynomial.card_roots' _)
    exact h1.trans (natDegree_indicialPoly_le L)
  simp only [eulerPolyOp, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Nat.add_comm d m,
      nsmul_eq_mul, mul_assoc]
  · intro l _ hlm
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative]
    rcases lt_or_gt_of_ne hlm with hlt | hgt
    · rw [eval_hasseDeriv_eq_zero_of_lt_rootMultiplicity hχ a hlt, zero_mul]
    · rw [hp (d + l) (by omega), smul_zero, mul_zero]
  · intro hm_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)) hm_not

/-- **`arXiv:2307.01712`, Lemma `lem:kernelL0` (degreewise)**:
in characteristic `0`, `eulerPolyOp L a p = 0 ↔ p ∈ PolyDegLT K (mult(χ_L, a))`. -/
theorem eulerPolyOp_eq_zero_iff {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (a : K)
    (p : K[X]) :
    eulerPolyOp L a p = 0 ↔ p ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity a) := by
  constructor
  · intro h0
    set m := (indicialPoly L).rootMultiplicity a
    by_contra hnot
    have hp0 : p ≠ 0 := by rintro rfl; exact hnot (PolyDegLT K m).zero_mem
    have hdeg : m ≤ p.natDegree := by
      by_contra hlt
      exact hnot fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    set d := p.natDegree - m
    have hmd : m + d = p.natDegree := by omega
    have hp_mem : p ∈ PolyDegLT K (m + d + 1) := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have htop := eulerPolyOp_coeff_top hχ a hp_mem
    rw [h0, Polynomial.coeff_zero, hmd] at htop
    have h1 : (hasseDeriv m (indicialPoly L)).eval a ≠ 0 :=
      eval_hasseDeriv_rootMultiplicity_ne_zero hχ a
    have h2 : (((p.natDegree).descFactorial m : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Nat.descFactorial_pos]
      exact hdeg
    have h3 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    exact mul_ne_zero (mul_ne_zero h1 h2) h3 htop.symm
  · exact eulerPolyOp_eq_zero_of_mem_polyDegLT_mult hχ a

/-- Leading coefficient of `eulerPolyOp L a (X^{m + d})` at `X^d`. -/
def eulerDiagCoeff (L : ShiftZeroDiffOp K) (a : K) (d : ℕ) : K :=
  (hasseDeriv ((indicialPoly L).rootMultiplicity a) (indicialPoly L)).eval a *
    ((((indicialPoly L).rootMultiplicity a + d).descFactorial
      ((indicialPoly L).rootMultiplicity a) : ℕ) : K)

lemma eulerDiagCoeff_ne_zero {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (a : K) (d : ℕ) :
    eulerDiagCoeff L a d ≠ 0 := by
  unfold eulerDiagCoeff
  refine mul_ne_zero (eval_hasseDeriv_rootMultiplicity_ne_zero hχ a) ?_
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Nat.descFactorial_pos]
  exact Nat.le_add_right _ _

/-- Constructive `K`-linear right inverse of `eulerPolyOp L a` on `PolyDegLT K d`, landing in
the canonical complement `H_a(d) = {p ∈ PolyDegLT K (m + d) | ∀ i < m, p.coeff i = 0}`. -/
def eulerPolyRightInvAux (L : ShiftZeroDiffOp K) (a : K) : ℕ → K[X] →ₗ[K] K[X]
  | 0 => 0
  | d + 1 =>
    let m := (indicialPoly L).rootMultiplicity a
    let lead : K[X] →ₗ[K] K[X] :=
      { toFun := fun q =>
          Polynomial.C (q.coeff d * (eulerDiagCoeff L a d)⁻¹) * Polynomial.X ^ (m + d)
        map_add' := fun q₁ q₂ => by simp [add_mul, Polynomial.C_add]
        map_smul' := fun c q => by
          simp only [RingHom.id_apply, Polynomial.coeff_smul, smul_eq_mul]
          simp only [Polynomial.smul_eq_C_mul, Polynomial.C_mul]
          ring }
    lead + (eulerPolyRightInvAux L a d).comp (LinearMap.id - (eulerPolyOp L a).comp lead)

omit [CharZero K] in
lemma eulerPolyRightInvAux_mem_complement (L : ShiftZeroDiffOp K) (a : K) :
    ∀ (d : ℕ) (q : K[X]),
      eulerPolyRightInvAux L a d q ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity a + d) ∧
      ∀ i < (indicialPoly L).rootMultiplicity a, (eulerPolyRightInvAux L a d q).coeff i = 0 := by
  intro d
  induction d with
  | zero =>
    intro q
    exact ⟨(PolyDegLT K _).zero_mem, fun _ _ => Polynomial.coeff_zero _⟩
  | succ d ih =>
    intro q
    set m := (indicialPoly L).rootMultiplicity a
    have hrec := ih (q - eulerPolyOp L a
      (Polynomial.C (q.coeff d * (eulerDiagCoeff L a d)⁻¹) * Polynomial.X ^ (m + d)))
    have hlead_deg : Polynomial.C (q.coeff d * (eulerDiagCoeff L a d)⁻¹) * Polynomial.X ^ (m + d) ∈
        PolyDegLT K (m + (d + 1)) := C_mul_X_pow_mem_polyDegLT _ (by omega)
    have hrec_deg : eulerPolyRightInvAux L a d
        (q - eulerPolyOp L a
          (Polynomial.C (q.coeff d * (eulerDiagCoeff L a d)⁻¹) * Polynomial.X ^ (m + d))) ∈
        PolyDegLT K (m + (d + 1)) :=
      polyDegLT_mono (by omega) hrec.1
    refine ⟨(PolyDegLT K (m + (d + 1))).add_mem hlead_deg hrec_deg, fun i hi => ?_⟩
    change (Polynomial.C (q.coeff d * (eulerDiagCoeff L a d)⁻¹) * Polynomial.X ^ (m + d) +
      eulerPolyRightInvAux L a d _).coeff i = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : i ≠ m + d := by omega
    simp only [hne, ↓reduceIte, mul_zero, zero_add]
    exact hrec.2 i hi

/-- **`arXiv:2307.01712`, Lemma `lem:image` (degreewise constructive right inverse)**:
`eulerPolyOp L a (eulerPolyRightInvAux L a d q) = q` for every `q ∈ PolyDegLT K d`. -/
theorem eulerPolyOp_eulerPolyRightInvAux {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0)
    (a : K) :
    ∀ (d : ℕ) {q : K[X]}, q ∈ PolyDegLT K d →
      eulerPolyOp L a (eulerPolyRightInvAux L a d q) = q := by
  intro d
  induction d with
  | zero =>
    intro q hq
    rw [polyDegLT_zero.mp hq]
    simp [eulerPolyRightInvAux]
  | succ d ih =>
    intro q hq
    set m := (indicialPoly L).rootMultiplicity a
    set lead := Polynomial.C (q.coeff d * (eulerDiagCoeff L a d)⁻¹) * Polynomial.X ^ (m + d)
    have hlead_mem : lead ∈ PolyDegLT K (m + d + 1) := C_mul_X_pow_mem_polyDegLT _ (by omega)
    have hrem_mem : q - eulerPolyOp L a lead ∈ PolyDegLT K d := by
      intro i hi
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hi with rfl | hgt
      · have htop := eulerPolyOp_coeff_top hχ a hlead_mem
        change q.coeff d - (eulerPolyOp L a lead).coeff d = 0
        rw [htop]
        have hlc : lead.coeff (m + d) = q.coeff d * (eulerDiagCoeff L a d)⁻¹ := by
          simp only [lead, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        rw [hlc]
        have hne := eulerDiagCoeff_ne_zero hχ a d
        change q.coeff d - eulerDiagCoeff L a d * (q.coeff d * (eulerDiagCoeff L a d)⁻¹) = 0
        field_simp [hne]
        ring
      · have h1 : q.coeff i = 0 := hq i (by omega)
        have h2 : (eulerPolyOp L a lead).coeff i = 0 := by
          have := eulerPolyOp_mem_polyDegLT hχ a hlead_mem
          have hsub : m + d + 1 - m = d + 1 := by omega
          rw [hsub] at this
          exact this i (by omega)
        rw [h1, h2, sub_zero]
    change eulerPolyOp L a (lead + eulerPolyRightInvAux L a d (q - eulerPolyOp L a lead)) = q
    rw [map_add, ih hrem_mem, add_sub_cancel]

lemma eulerPolyRightInvAux_eulerPolyOp_of_complement {L : ShiftZeroDiffOp K}
    (hχ : indicialPoly L ≠ 0) (a : K) {d : ℕ} {p : K[X]}
    (hp_deg : p ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity a + d))
    (hp_low : ∀ i < (indicialPoly L).rootMultiplicity a, p.coeff i = 0) :
    eulerPolyRightInvAux L a d (eulerPolyOp L a p) = p := by
  set m := (indicialPoly L).rootMultiplicity a
  have him_mem : eulerPolyOp L a p ∈ PolyDegLT K d := by
    have := eulerPolyOp_mem_polyDegLT hχ a hp_deg
    have hsub : m + d - m = d := by omega
    rwa [hsub] at this
  have hdiff0 : eulerPolyOp L a (eulerPolyRightInvAux L a d (eulerPolyOp L a p) - p) = 0 := by
    rw [map_sub, eulerPolyOp_eulerPolyRightInvAux hχ a d him_mem, sub_self]
  have hdiff_ker := (eulerPolyOp_eq_zero_iff hχ a _).mp hdiff0
  have hcomp := (eulerPolyRightInvAux_mem_complement L a d (eulerPolyOp L a p)).2
  ext i
  by_cases hi : i < m
  · rw [hcomp i hi, hp_low i hi]
  · have := hdiff_ker i (not_lt.mp hi)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at this

/-! ### Part 3: The Resonant Space `ℱ^Ω` & Formal Normal Form Theorem (`thm:nft0`(c)) -/

lemma degBound_le_natDegree (L : ShiftZeroDiffOp K) (ρ₀ : K) (k : ℕ) :
    degBound L ρ₀ k ≤ (indicialPoly L).natDegree := by
  classical
  unfold degBound
  have hinj : Set.InjOn (fun r : ℕ => ρ₀ + (r : K)) (range (k + 1)) := by
    intro r₁ _ r₂ _ h
    exact Nat.cast_injective (add_left_cancel h)
  have hsum_eq : ∑ r ∈ range (k + 1), (indicialPoly L).rootMultiplicity (ρ₀ + (r : K)) =
      ∑ a ∈ (range (k + 1)).image (fun r : ℕ => ρ₀ + (r : K)),
        (indicialPoly L).roots.count a := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.count_roots]
  rw [hsum_eq]
  have hle_card : ∑ a ∈ (range (k + 1)).image (fun r : ℕ => ρ₀ + (r : K)),
        (indicialPoly L).roots.count a ≤ (indicialPoly L).roots.card := by
    have haux : ∀ (s : Finset K) (m : Multiset K), ∑ a ∈ s, m.count a ≤ m.card := by
      intro s m
      have h1 : ∑ a ∈ s, m.count a = (m.filter (· ∈ s)).card := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb ih =>
          rw [Finset.sum_insert hb, ih]
          have hdisj : (m.filter (· ∈ insert b t)) = m.filter (b = ·) + m.filter (· ∈ t) := by
            ext x
            simp only [Multiset.count_filter, Multiset.count_add, Finset.mem_insert]
            by_cases hxb : x = b
            · subst hxb; simp [hb]
            · simp [hxb, Ne.symm hxb]
          rw [hdisj, Multiset.card_add, Multiset.count_eq_card_filter_eq]
      rw [h1]
      exact Multiset.card_le_card (Multiset.filter_le _ _)
    exact haux _ _
  exact hle_card.trans (Polynomial.card_roots' (indicialPoly L))

lemma degBound_le_order (L : ShiftZeroDiffOp K) (ρ₀ : K) (k : ℕ) :
    degBound L ρ₀ k ≤ L.order :=
  (degBound_le_natDegree L ρ₀ k).trans (natDegree_indicialPoly_le L)

omit [CharZero K] in
lemma applyOpOnF_decomp (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    applyOpOnF L L ρ₀ = applyOpOnF L L.initialForm ρ₀ - applyOpOnF L L.tail ρ₀ := by
  ext f n : 2
  exact Subtype.ext (congrFun (congrArg (fun φ => φ (charZeroFSpaceVal L ρ₀ f))
    (applyOp_decomp L ρ₀)) n)

omit [CharZero K] in
lemma applyOpOnF_initialForm_val (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (f : CharZeroFSpace L ρ₀) (n : ℕ) :
    (applyOpOnF L L.initialForm ρ₀ f n).1 = eulerPolyOp L (ρ₀ + (n : K)) (f n).1 :=
  applyOp_initialForm_apply L ρ₀ (charZeroFSpaceVal L ρ₀ f) n

/-- Constructive right inverse `S₀` of `L₀` on `CharZeroFSpace L ρ₀` (vanishing at `n = 0`,
and using `eulerPolyRightInvAux` at `n = k + 1` with bound `degBound L ρ₀ k`). -/
def charZeroRightInv (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    CharZeroFSpace L ρ₀ →ₗ[K] CharZeroFSpace L ρ₀ where
  toFun f n := match n with
    | 0 => 0
    | k + 1 =>
      ⟨eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : K)) (degBound L ρ₀ k) (f (k + 1)).1, by
        have h := (eulerPolyRightInvAux_mem_complement L (ρ₀ + ((k + 1 : ℕ) : K))
          (degBound L ρ₀ k) (f (k + 1)).1).1
        have heq : (indicialPoly L).rootMultiplicity (ρ₀ + ((k + 1 : ℕ) : K)) + degBound L ρ₀ k =
            degBound L ρ₀ (k + 1) := by
          rw [degBound_succ, add_comm]
        exact polyDegLT_mono (le_of_eq heq) h⟩
  map_add' f g := by
    funext n
    cases n with
    | zero => simp
    | succ k => exact Subtype.ext (map_add _ _ _)
  map_smul' c f := by
    funext n
    cases n with
    | zero => simp
    | succ k => exact Subtype.ext (map_smul _ c (f (k + 1)).1)

omit [CharZero K] in
lemma applyOpOnF_tail_in_xF (L : ShiftZeroDiffOp K) (ρ₀ : K) (f : CharZeroFSpace L ρ₀) :
    (applyOpOnF L L.tail ρ₀ f 0).1 = 0 ∧
    ∀ k : ℕ, (applyOpOnF L L.tail ρ₀ f (k + 1)).1 ∈ PolyDegLT K (degBound L ρ₀ k) := by
  constructor
  · exact applyOp_tail_strictlyOrderIncreasing L ρ₀ (charZeroFSpaceVal L ρ₀ f) 0
      (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro k
    change applyOp L.tail ρ₀ (charZeroFSpaceVal L ρ₀ f) (k + 1) ∈ PolyDegLT K (degBound L ρ₀ k)
    simp only [applyOp, charZeroFSpaceVal, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.tail]
    refine Submodule.sum_mem _ fun m hm => Submodule.sum_mem _ fun j _ => ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hle : k + 1 - m ≤ k := by omega
      have h1 : (f (k + 1 - m)).1 ∈ PolyDegLT K (degBound L ρ₀ k) :=
        polyDegLT_mono (degBound_mono L ρ₀ hle) (f (k + 1 - m)).2
      have h2 := logDerivIter_mem_polyDegLT (ρ₀ + ((k + 1 - m : ℕ) : K)) j (degBound L ρ₀ k) h1
      have h3 := (PolyDegLT K (degBound L ρ₀ k)).smul_mem (-L.coeff m j) h2
      simpa [hm0, Polynomial.smul_eq_C_mul] using h3

omit [CharZero K] in
lemma applyOpOnF_initialForm_in_xF {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K)
    (f : CharZeroFSpace L ρ₀) :
    (applyOpOnF L L.initialForm ρ₀ f 0).1 = 0 ∧
    ∀ k : ℕ, (applyOpOnF L L.initialForm ρ₀ f (k + 1)).1 ∈ PolyDegLT K (degBound L ρ₀ k) := by
  constructor
  · rw [applyOpOnF_initialForm_val]
    have h0 : (f 0).1 ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity ρ₀) :=
      degBound_zero L ρ₀ ▸ (f 0).2
    simpa using eulerPolyOp_eq_zero_of_mem_polyDegLT_mult hχ ρ₀ h0
  · intro k
    rw [applyOpOnF_initialForm_val]
    have hmem := eulerPolyOp_mem_polyDegLT hχ (ρ₀ + ((k + 1 : ℕ) : K)) (f (k + 1)).2
    have heq : degBound L ρ₀ (k + 1) - (indicialPoly L).rootMultiplicity (ρ₀ + ((k + 1 : ℕ) : K)) =
        degBound L ρ₀ k := by
      rw [degBound_succ, Nat.add_sub_cancel]
    exact heq ▸ hmem

lemma applyOpOnF_initialForm_comp_rightInv_tail {L : ShiftZeroDiffOp K}
    (hχ : indicialPoly L ≠ 0) (ρ₀ : K) (f : CharZeroFSpace L ρ₀) :
    applyOpOnF L L.initialForm ρ₀ (charZeroRightInv L ρ₀ (applyOpOnF L L.tail ρ₀ f)) =
      applyOpOnF L L.tail ρ₀ f := by
  funext n
  have ht := applyOpOnF_tail_in_xF L ρ₀ f
  cases n with
  | zero =>
    apply Subtype.ext
    rw [applyOpOnF_initialForm_val, ht.1]
    simp [charZeroRightInv]
  | succ k =>
    apply Subtype.ext
    rw [applyOpOnF_initialForm_val]
    exact eulerPolyOp_eulerPolyRightInvAux hχ (ρ₀ + ((k + 1 : ℕ) : K)) (degBound L ρ₀ k) (ht.2 k)

omit [CharZero K] in
lemma rightInv_comp_tail_strictlyOrderIncreasing (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    StrictlyOrderIncreasing ((charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀)) := by
  intro f n hvan
  cases n with
  | zero => rfl
  | succ k =>
    apply Subtype.ext
    have ht0 : (applyOpOnF L L.tail ρ₀ f (k + 1)).1 = 0 :=
      applyOp_tail_strictlyOrderIncreasing L ρ₀ (charZeroFSpaceVal L ρ₀ f) (k + 1)
        (fun j hj => by simp [charZeroFSpaceVal, hvan j hj])
    change eulerPolyRightInvAux L (ρ₀ + ((k + 1 : ℕ) : K)) (degBound L ρ₀ k)
      (applyOpOnF L L.tail ρ₀ f (k + 1)).1 = 0
    rw [ht0, map_zero]

/-- Explicit normal-form automorphism `u = Id - S₀ ∘ T` on `CharZeroFSpace L ρ₀`. -/
def charZeroNormalFormU (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    CharZeroFSpace L ρ₀ →ₗ[K] CharZeroFSpace L ρ₀ :=
  LinearMap.id - (charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀)

/-- Explicit inverse normal-form automorphism `v = ∑_{m ≥ 0} (S₀ ∘ T)^m` on `CharZeroFSpace L ρ₀`. -/
def charZeroNormalFormV (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    CharZeroFSpace L ρ₀ →ₗ[K] CharZeroFSpace L ρ₀ :=
  gradedNeumannInv ((charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀))

/-- **`arXiv:2307.01712`, Theorem `thm:nft0`(c) (Formal Normal Form Theorem in Characteristic `0`)**:
over ANY field `K` of characteristic `0`, for ANY shift-zero differential operator `L` with
nonzero indicial polynomial `χ_L ≠ 0` (regular or irregular singularity) and any base exponent
`ρ₀ ∈ K`, the explicit `K`-linear automorphism `u = Id - S₀ ∘ T` of `ℱ^Ω = CharZeroFSpace L ρ₀`
with Neumann-series inverse `v = ∑_{m ≥ 0} (S₀ ∘ T)^m` transforms `L` into its Euler initial
form `L₀`: `u ∘ v = id`, `v ∘ u = id`, `L₀ ∘ u = L`, `L ∘ v = L₀`, and `v` preserves leading
terms. -/
theorem normal_form_theorem_charZero_formal {L : ShiftZeroDiffOp K}
    (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    (∀ f : CharZeroFSpace L ρ₀, charZeroNormalFormU L ρ₀ (charZeroNormalFormV L ρ₀ f) = f) ∧
    (∀ f : CharZeroFSpace L ρ₀, charZeroNormalFormV L ρ₀ (charZeroNormalFormU L ρ₀ f) = f) ∧
    (∀ f : CharZeroFSpace L ρ₀,
      applyOpOnF L L.initialForm ρ₀ (charZeroNormalFormU L ρ₀ f) = applyOpOnF L L ρ₀ f) ∧
    (∀ f : CharZeroFSpace L ρ₀,
      applyOpOnF L L ρ₀ (charZeroNormalFormV L ρ₀ f) = applyOpOnF L L.initialForm ρ₀ f) ∧
    (∀ (f : CharZeroFSpace L ρ₀) (n : ℕ),
      (∀ k < n, f k = 0) → charZeroNormalFormV L ρ₀ f n = f n) :=
  perturbation_lemma_graded
    (applyOpOnF L L ρ₀) (applyOpOnF L L.initialForm ρ₀) (applyOpOnF L L.tail ρ₀)
    (charZeroRightInv L ρ₀)
    (applyOpOnF_decomp L ρ₀)
    (applyOpOnF_initialForm_comp_rightInv_tail hχ ρ₀)
    (rightInv_comp_tail_strictlyOrderIncreasing L ρ₀)

/-! ### Part 4: Formal Fuchs–Frobenius Basis (`thm:sol0`) & Apparent Singularities -/

/-- Canonical monomial `x^{ρ₀ + k} z^i` inside `CharZeroFSpace L ρ₀`. -/
def eulerBasisElem (L : ShiftZeroDiffOp K) (ρ₀ : K) (idx : EulerSolIdx L ρ₀) :
    CharZeroFSpace L ρ₀ :=
  fun n =>
    if h : n = idx.1.1 then
      ⟨Polynomial.X ^ idx.1.2, by
        rw [h]
        have hle : (indicialPoly L).rootMultiplicity (ρ₀ + (idx.1.1 : K)) ≤ degBound L ρ₀ idx.1.1 := by
          unfold degBound
          exact Finset.single_le_sum
            (f := fun r : ℕ => (indicialPoly L).rootMultiplicity (ρ₀ + (r : K)))
            (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_self idx.1.1))
        have h1 : Polynomial.C (1 : K) * Polynomial.X ^ idx.1.2 ∈ PolyDegLT K (degBound L ρ₀ idx.1.1) :=
          C_mul_X_pow_mem_polyDegLT 1 (lt_of_lt_of_le idx.2 hle)
        simpa using h1⟩
    else 0

omit [CharZero K] in
lemma eulerBasisElem_mem_ker {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K)
    (idx : EulerSolIdx L ρ₀) :
    applyOpOnF L L.initialForm ρ₀ (eulerBasisElem L ρ₀ idx) = 0 := by
  funext n
  apply Subtype.ext
  rw [applyOpOnF_initialForm_val]
  by_cases hn : n = idx.1.1
  · rw [hn]
    have hmem : (eulerBasisElem L ρ₀ idx idx.1.1).1 ∈
        PolyDegLT K ((indicialPoly L).rootMultiplicity (ρ₀ + (idx.1.1 : K))) := by
      simp only [eulerBasisElem, ↓reduceDIte]
      have h1 := C_mul_X_pow_mem_polyDegLT (1 : K) idx.2
      simpa using h1
    exact eulerPolyOp_eq_zero_of_mem_polyDegLT_mult hχ _ hmem
  · simp [eulerBasisElem, hn]

omit [CharZero K] in
lemma eulerBasisElem_linearIndependent (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    LinearIndependent K (eulerBasisElem L ρ₀) := by
  rw [linearIndependent_iff']
  intro s g hg idx hidx
  have hdeg := congrArg (fun f : CharZeroFSpace L ρ₀ => ((f idx.1.1).1).coeff idx.1.2) hg
  simp only [Pi.zero_apply, Submodule.coe_zero, Polynomial.coeff_zero] at hdeg
  have hsum_val : ((∑ j ∈ s, g j • eulerBasisElem L ρ₀ j) idx.1.1).1 =
      ∑ j ∈ s, g j • (eulerBasisElem L ρ₀ j idx.1.1).1 := by
    simp [Finset.sum_apply]
  rw [hsum_val, Polynomial.finsetSum_coeff] at hdeg
  rw [Finset.sum_eq_single idx] at hdeg
  · simp [eulerBasisElem, Polynomial.coeff_X_pow] at hdeg
    exact hdeg
  · intro j _ hne
    rw [Polynomial.coeff_smul, smul_eq_mul]
    by_cases hk : idx.1.1 = j.1.1
    · have hi : idx.1.2 ≠ j.1.2 := by
        intro heq; apply hne; exact Subtype.ext (Prod.ext hk.symm heq.symm)
      simp [eulerBasisElem, hk, Polynomial.coeff_X_pow, hi]
    · simp [eulerBasisElem, hk]
  · intro hnot; exact absurd hidx hnot

/-- The index set `EulerSolIdx L ρ₀` is finite whenever `χ_L ≠ 0`. -/
lemma eulerSolIdx_finite {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    Finite (EulerSolIdx L ρ₀) := by
  classical
  let R : Finset K := (indicialPoly L).roots.toFinset
  have hfin_k : {k : ℕ | (indicialPoly L).rootMultiplicity (ρ₀ + (k : K)) ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun k : ℕ => ρ₀ + (k : K)) ?_ ?_
    · refine R.finite_toSet.subset ?_
      rintro a ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hχ,
        ← Polynomial.rootMultiplicity_pos hχ]
      exact Nat.pos_of_ne_zero hk
    · intro k₁ _ k₂ _ h
      exact Nat.cast_injective (add_left_cancel h)
  have hsub : Set.Finite {p : ℕ × ℕ | p.2 < (indicialPoly L).rootMultiplicity (ρ₀ + (p.1 : K))} := by
    refine (hfin_k.prod (Set.finite_lt_nat (L.order + 1))).subset ?_
    intro p hp
    refine ⟨?_, ?_⟩
    · exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hp)
    · have hle : (indicialPoly L).rootMultiplicity (ρ₀ + (p.1 : K)) ≤ L.order := by
        have h1 : (indicialPoly L).rootMultiplicity (ρ₀ + (p.1 : K)) ≤ (indicialPoly L).natDegree := by
          rw [← Polynomial.count_roots]
          exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
        exact h1.trans (natDegree_indicialPoly_le L)
      exact lt_of_lt_of_le hp (Nat.le_succ_of_le hle)
  exact hsub.to_subtype

/-- Explicit Fuchs–Frobenius solution `y_{k,i} = v(x^{ρ₀+k} z^i)` in `CharZeroFSpace L ρ₀`. -/
def fuchsFrobeniusSol (L : ShiftZeroDiffOp K) (ρ₀ : K) (idx : EulerSolIdx L ρ₀) :
    CharZeroFSpace L ρ₀ :=
  charZeroNormalFormV L ρ₀ (eulerBasisElem L ρ₀ idx)

/-- **`arXiv:2307.01712`, Theorem `thm:sol0` (Formal Fuchs–Frobenius Basis on `ℱ^Ω`)**:
for any `L` with `χ_L ≠ 0` and base exponent `ρ₀ ∈ K`, the pulled-back functions
`y_{k,i} = v(x^{ρ₀+k} z^i)` (`i < mult(χ_L, ρ₀ + k)`) form a `K`-basis of
`ker(L : ℱ^Ω → ℱ^Ω)`, and each `y_{k,i}` vanishes below degree `k` with exact leading term
`(y_{k,i})_k = z^i`. -/
theorem fuchs_frobenius_coset_basis_charZero {L : ShiftZeroDiffOp K}
    (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    (∀ idx : EulerSolIdx L ρ₀, applyOpOnF L L ρ₀ (fuchsFrobeniusSol L ρ₀ idx) = 0) ∧
    LinearIndependent K (fuchsFrobeniusSol L ρ₀) ∧
    (∀ f : CharZeroFSpace L ρ₀, applyOpOnF L L ρ₀ f = 0 →
      f ∈ Submodule.span K (Set.range (fuchsFrobeniusSol L ρ₀))) ∧
    (∀ idx : EulerSolIdx L ρ₀,
      (∀ n < idx.1.1, fuchsFrobeniusSol L ρ₀ idx n = 0) ∧
      (fuchsFrobeniusSol L ρ₀ idx idx.1.1).1 = Polynomial.X ^ idx.1.2) := by
  have hnft := normal_form_theorem_charZero_formal hχ ρ₀
  have hsol : ∀ idx : EulerSolIdx L ρ₀,
      applyOpOnF L L ρ₀ (fuchsFrobeniusSol L ρ₀ idx) = 0 := by
    intro idx
    unfold fuchsFrobeniusSol
    rw [hnft.2.2.2.1, eulerBasisElem_mem_ker hχ ρ₀ idx]
  have hli : LinearIndependent K (fuchsFrobeniusSol L ρ₀) := by
    have hinj : Function.Injective (charZeroNormalFormV L ρ₀) :=
      Function.LeftInverse.injective hnft.1
    exact (eulerBasisElem_linearIndependent L ρ₀).map' (charZeroNormalFormV L ρ₀)
      (LinearMap.ker_eq_bot.mpr hinj)
  have hspan_L0 : ∀ g : CharZeroFSpace L ρ₀, applyOpOnF L L.initialForm ρ₀ g = 0 →
      g ∈ Submodule.span K (Set.range (eulerBasisElem L ρ₀)) := by
    intro g hg
    let _ : Fintype (EulerSolIdx L ρ₀) := @Fintype.ofFinite _ (eulerSolIdx_finite hχ ρ₀)
    have hcoeff : ∀ n : ℕ, (g n).1 ∈ PolyDegLT K ((indicialPoly L).rootMultiplicity (ρ₀ + (n : K))) := by
      intro n
      have h0 : eulerPolyOp L (ρ₀ + (n : K)) (g n).1 = 0 := by
        rw [← applyOpOnF_initialForm_val, hg]; rfl
      exact (eulerPolyOp_eq_zero_iff hχ (ρ₀ + (n : K)) (g n).1).mp h0
    have hrepr : g = ∑ idx : EulerSolIdx L ρ₀,
        ((g idx.1.1).1.coeff idx.1.2) • eulerBasisElem L ρ₀ idx := by
      funext n
      apply Subtype.ext
      ext j
      have hsum_val : ((∑ idx : EulerSolIdx L ρ₀,
          ((g idx.1.1).1.coeff idx.1.2) • eulerBasisElem L ρ₀ idx) n).1 =
          ∑ idx : EulerSolIdx L ρ₀,
            ((g idx.1.1).1.coeff idx.1.2) • (eulerBasisElem L ρ₀ idx n).1 := by
        simp [Finset.sum_apply]
      rw [hsum_val, Polynomial.finsetSum_coeff]
      by_cases hj : j < (indicialPoly L).rootMultiplicity (ρ₀ + (n : K))
      · let idx₀ : EulerSolIdx L ρ₀ := ⟨(n, j), hj⟩
        rw [Finset.sum_eq_single idx₀]
        · simp [idx₀, eulerBasisElem, Polynomial.coeff_X_pow]
        · intro idx _ hne
          rw [Polynomial.coeff_smul, smul_eq_mul]
          by_cases hn : n = idx.1.1
          · have hjne : j ≠ idx.1.2 := by
              intro heq; apply hne; exact Subtype.ext (Prod.ext hn.symm heq.symm)
            simp [eulerBasisElem, hn, Polynomial.coeff_X_pow, hjne]
          · simp [eulerBasisElem, hn]
        · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
      · rw [hcoeff n j (not_lt.mp hj)]
        symm
        refine Finset.sum_eq_zero fun idx _ => ?_
        rw [Polynomial.coeff_smul, smul_eq_mul]
        by_cases hn : n = idx.1.1
        · have hjne : j ≠ idx.1.2 := by
            have hlt := idx.2
            rw [← hn] at hlt
            omega
          simp [eulerBasisElem, hn, Polynomial.coeff_X_pow, hjne]
        · simp [eulerBasisElem, hn]
    rw [hrepr]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hspan : ∀ f : CharZeroFSpace L ρ₀, applyOpOnF L L ρ₀ f = 0 →
      f ∈ Submodule.span K (Set.range (fuchsFrobeniusSol L ρ₀)) := by
    intro f hf
    have hu0 : applyOpOnF L L.initialForm ρ₀ (charZeroNormalFormU L ρ₀ f) = 0 := by
      rw [hnft.2.2.1, hf]
    have hmem := hspan_L0 (charZeroNormalFormU L ρ₀ f) hu0
    have hmap : charZeroNormalFormV L ρ₀ (charZeroNormalFormU L ρ₀ f) ∈
        Submodule.map (charZeroNormalFormV L ρ₀)
          (Submodule.span K (Set.range (eulerBasisElem L ρ₀))) :=
      Submodule.mem_map_of_mem hmem
    rw [hnft.2.1, Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  have hlead : ∀ idx : EulerSolIdx L ρ₀,
      (∀ n < idx.1.1, fuchsFrobeniusSol L ρ₀ idx n = 0) ∧
      (fuchsFrobeniusSol L ρ₀ idx idx.1.1).1 = Polynomial.X ^ idx.1.2 := by
    intro idx
    have hvan : ∀ n < idx.1.1, eulerBasisElem L ρ₀ idx n = 0 := by
      intro n hn
      simp [eulerBasisElem, ne_of_lt hn]
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [fuchsFrobeniusSol, charZeroNormalFormV, gradedNeumannInv_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hiter : ∀ (r : ℕ) (k : ℕ), k < idx.1.1 →
          (((charZeroRightInv L ρ₀).comp (applyOpOnF L L.tail ρ₀) :
            CharZeroFSpace L ρ₀ → CharZeroFSpace L ρ₀)^[r] (eulerBasisElem L ρ₀ idx)) k = 0 := by
        intro r
        induction r with
        | zero => intro k hk; exact hvan k hk
        | succ r ih =>
          intro k hk
          rw [Function.iterate_succ_apply']
          exact rightInv_comp_tail_strictlyOrderIncreasing L ρ₀ _ k fun j hj => ih j (lt_trans hj hk)
      exact hiter m n hn
    · have heq := hnft.2.2.2.2 (eulerBasisElem L ρ₀ idx) idx.1.1 hvan
      rw [fuchsFrobeniusSol, heq]
      simp [eulerBasisElem]
  exact ⟨hsol, hli, hspan, hlead⟩

/-- Total dimension of the Fuchs–Frobenius solution space over a complete system of minimal
coset representatives equals `L.order` when `L` is regular singular and `χ_L` splits over `K`. -/
theorem fuchs_frobenius_full_dimension_charZero {L : ShiftZeroDiffOp K}
    (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (bases : Finset K)
    (hdisj : ∀ ρ₁ ∈ bases, ∀ ρ₂ ∈ bases, ρ₁ ≠ ρ₂ → ∀ k₁ k₂ : ℕ, ρ₁ + (k₁ : K) ≠ ρ₂ + (k₂ : K))
    (hcover : ∀ a ∈ (indicialPoly L).roots, ∃ ρ₀ ∈ bases, ∃ k : ℕ, ρ₀ + (k : K) = a) :
    let hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
    let _ : ∀ ρ₀, Fintype (EulerSolIdx L ρ₀) :=
      fun ρ₀ => @Fintype.ofFinite _ (eulerSolIdx_finite hχ ρ₀)
    ∑ ρ₀ ∈ bases, Fintype.card (EulerSolIdx L ρ₀) = L.order := by
  classical
  intro hχ fInst
  have hcard_each : ∀ ρ₀ ∈ bases,
      Fintype.card (EulerSolIdx L ρ₀) =
        ∑ a ∈ (indicialPoly L).roots.toFinset.filter (fun a => ∃ k : ℕ, ρ₀ + (k : K) = a),
          (indicialPoly L).rootMultiplicity a := by
    intro ρ₀ _
    let S := (indicialPoly L).roots.toFinset.filter (fun a => ∃ k : ℕ, ρ₀ + (k : K) = a)
    let e : EulerSolIdx L ρ₀ ≃ Σ a : S, Fin ((indicialPoly L).rootMultiplicity a.1) :=
      { toFun := fun idx =>
          ⟨⟨ρ₀ + (idx.1.1 : K), Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hχ).mpr
              ((Polynomial.rootMultiplicity_pos hχ).mp (lt_of_le_of_lt (Nat.zero_le _) idx.2))),
             ⟨idx.1.1, rfl⟩⟩⟩,
           ⟨idx.1.2, idx.2⟩⟩
        invFun := fun s =>
          ⟨(Classical.choose (Finset.mem_filter.mp s.1.2).2, s.2.1), by
            have hk := Classical.choose_spec (Finset.mem_filter.mp s.1.2).2
            rw [hk]; exact s.2.2⟩
        left_inv := fun idx => by
          apply Subtype.ext
          apply Prod.ext
          · have hk := Classical.choose_spec (Finset.mem_filter.mp
              (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hχ).mpr
                ((Polynomial.rootMultiplicity_pos hχ).mp (lt_of_le_of_lt (Nat.zero_le _) idx.2))),
                ⟨idx.1.1, rfl⟩⟩ : ρ₀ + (idx.1.1 : K) ∈ S)).2
            exact Nat.cast_injective (add_left_cancel hk)
          · rfl
        right_inv := fun s => by
          rcases s with ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
          have hk := Classical.choose_spec (Finset.mem_filter.mp ha).2
          refine Sigma.ext (Subtype.ext hk) ?_
          exact (Fin.heq_ext_iff (by dsimp only; rw [hk])).mpr rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach S (fun a => (indicialPoly L).rootMultiplicity a)
  rw [Finset.sum_congr rfl hcard_each]
  have hbiUnion : bases.biUnion (fun ρ₀ =>
      (indicialPoly L).roots.toFinset.filter (fun a => ∃ k : ℕ, ρ₀ + (k : K) = a)) =
      (indicialPoly L).roots.toFinset := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨_, _, ha, _⟩; exact ha
    · intro ha
      obtain ⟨ρ₀, hρ₀, k, hk⟩ := hcover a ha
      exact ⟨ρ₀, hρ₀, ha, k, hk⟩
  have hpair : Set.PairwiseDisjoint (bases : Set K) (fun ρ₀ =>
      (indicialPoly L).roots.toFinset.filter (fun a => ∃ k : ℕ, ρ₀ + (k : K) = a)) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases (Finset.mem_filter.mp ha₁).2 with ⟨k₁, hk₁⟩
    rcases (Finset.mem_filter.mp ha₂).2 with ⟨k₂, hk₂⟩
    exact hdisj ρ₁ hρ₁ ρ₂ hρ₂ hne k₁ k₂ (hk₁.trans hk₂.symm)
  rw [← Finset.sum_biUnion hpair, hbiUnion]
  have hsum_roots : ∑ a ∈ (indicialPoly L).roots.toFinset, (indicialPoly L).rootMultiplicity a =
      (indicialPoly L).roots.card := by
    simp_rw [← Polynomial.count_roots]
    exact Multiset.toFinset_sum_count_eq (indicialPoly L).roots
  rw [hsum_roots, hsplit.natDegree_eq_card_roots.symm,
    natDegree_indicialPoly_of_isRegularSingular hreg]

/-! ### Part 5: Apparent Singularities Theorem (`arXiv:2307.01712`, Section 2.4) -/

omit [CharZero K] in
lemma applyOp_embedPureSeries (L : ShiftZeroDiffOp K) (ρ₀ : K) (a : ℕ → K) :
    applyOp L ρ₀ (embedPureSeries a) = embedPureSeries (applyOpPure L ρ₀ a) := by
  funext n
  simp only [applyOp, applyOpPure, embedPureSeries, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  rw [logDerivIter_eq_sum_hasseDeriv, Finset.sum_eq_single 0]
  · simp [hasseDeriv_zero, mul_assoc]
  · intro l _ hl0
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
    rw [Function.iterate_succ_apply, Polynomial.derivative_C]
    have h0 : ∀ r : ℕ, (Polynomial.derivative^[r]) (0 : K[X]) = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

omit [CharZero K] in
lemma applyOpPure_initialForm (L : ShiftZeroDiffOp K) (ρ₀ : K) (a : ℕ → K) (n : ℕ) :
    applyOpPure L.initialForm ρ₀ a n = (indicialPoly L).eval (ρ₀ + (n : K)) * a n := by
  simp only [applyOpPure, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.initialForm]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, Nat.sub_zero, indicialPoly, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
  · intro m _ hm; simp [hm]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

omit [CharZero K] in
lemma applyOpPure_decomp (L : ShiftZeroDiffOp K) (ρ₀ : K) :
    applyOpPure L ρ₀ = applyOpPure L.initialForm ρ₀ - applyOpPure L.tail ρ₀ := by
  ext a n : 2
  change applyOpPure L ρ₀ a n = applyOpPure L.initialForm ρ₀ a n - applyOpPure L.tail ρ₀ a n
  simp only [applyOpPure, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.initialForm,
    ShiftZeroDiffOp.tail]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- **`arXiv:2307.01712`, Theorem (Apparent Singularities, formal)**:
if `Im(T) ⊆ Im(L₀)` inside the pure power series space `x^{ρ₀} K⟦x⟧` (equivalently,
whenever `χ_L(ρ₀ + n) = 0`, `(T a) n = 0` for all `a : ℕ → K`), then `L` is already conjugated
to `L₀` by an explicit logarithm-free automorphism `u_pure, v_pure` of `K⟦x⟧`, and every root
`ρ₀ + k` of `χ_L` lifts to a logarithm-free solution `v_pure(x^{ρ₀ + k}) ∈ x^{ρ₀} K⟦x⟧` with
leading term `x^{ρ₀ + k}`! -/
theorem apparent_singularities_charZero_formal (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (hIm : ∀ (a : ℕ → K) (n : ℕ), (indicialPoly L).eval (ρ₀ + (n : K)) = 0 →
      applyOpPure L.tail ρ₀ a n = 0) :
    let s : (ℕ → K) →ₗ[K] (ℕ → K) :=
      { toFun := fun b n => ((indicialPoly L).eval (ρ₀ + (n : K)))⁻¹ * b n
        map_add' := fun b₁ b₂ => by funext n; simp [mul_add]
        map_smul' := fun c b => by funext n; simp; ring }
    let u : (ℕ → K) →ₗ[K] (ℕ → K) := LinearMap.id - s.comp (applyOpPure L.tail ρ₀)
    let v : (ℕ → K) →ₗ[K] (ℕ → K) := gradedNeumannInv (s.comp (applyOpPure L.tail ρ₀))
    (∀ a, u (v a) = a) ∧
    (∀ a, v (u a) = a) ∧
    (∀ a, applyOpPure L ρ₀ (v a) = applyOpPure L.initialForm ρ₀ a) ∧
    (∀ k : ℕ, (indicialPoly L).eval (ρ₀ + (k : K)) = 0 →
      let e_k : ℕ → K := fun n => if n = k then 1 else 0
      applyOpPure L ρ₀ (v e_k) = 0 ∧ (∀ n < k, v e_k n = 0) ∧ v e_k k = 1) := by
  intro s u v
  have hright : ∀ a, applyOpPure L.initialForm ρ₀ (s (applyOpPure L.tail ρ₀ a)) =
      applyOpPure L.tail ρ₀ a := by
    intro a
    funext n
    rw [applyOpPure_initialForm]
    change (indicialPoly L).eval (ρ₀ + (n : K)) *
      (((indicialPoly L).eval (ρ₀ + (n : K)))⁻¹ * applyOpPure L.tail ρ₀ a n) =
      applyOpPure L.tail ρ₀ a n
    by_cases h0 : (indicialPoly L).eval (ρ₀ + (n : K)) = 0
    · rw [h0, hIm a n h0, zero_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  have hinc : StrictlyOrderIncreasing (s.comp (applyOpPure L.tail ρ₀)) := by
    intro a n hvan
    change ((indicialPoly L).eval (ρ₀ + (n : K)))⁻¹ * applyOpPure L.tail ρ₀ a n = 0
    have ht0 : applyOpPure L.tail ρ₀ a n = 0 := by
      simp only [applyOpPure, LinearMap.coe_mk, AddHom.coe_mk, ShiftZeroDiffOp.tail]
      refine Finset.sum_eq_zero fun m hm => ?_
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hlt : n - m < n := by
          have := Finset.mem_range.mp hm; omega
        rw [hvan (n - m) hlt]; simp
    rw [ht0, mul_zero]
  have hpert := perturbation_lemma_graded
    (applyOpPure L ρ₀) (applyOpPure L.initialForm ρ₀) (applyOpPure L.tail ρ₀)
    s (applyOpPure_decomp L ρ₀) hright hinc
  refine ⟨hpert.1, hpert.2.1, hpert.2.2.2.1, fun k hk => ?_⟩
  intro e_k
  have hL0 : applyOpPure L.initialForm ρ₀ e_k = 0 := by
    funext n
    rw [applyOpPure_initialForm]
    by_cases hn : n = k
    · subst hn; simp [e_k, hk]
    · simp [e_k, hn]
  have hvan : ∀ n < k, e_k n = 0 := fun n hn => by simp [e_k, ne_of_lt hn]
  refine ⟨by rw [hpert.2.2.2.1, hL0], fun n hn => ?_, ?_⟩
  · rw [gradedNeumannInv_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hiter : ∀ (r j : ℕ), j < k →
        ((s.comp (applyOpPure L.tail ρ₀) : (ℕ → K) → (ℕ → K))^[r] e_k) j = 0 := by
      intro r
      induction r with
      | zero => intro j hj; exact hvan j hj
      | succ r ih =>
        intro j hj
        rw [Function.iterate_succ_apply']
        exact hinc _ j fun i hi => ih i (lt_trans hi hj)
    exact hiter m n hn
  · rw [hpert.2.2.2.2 e_k k hvan]; simp [e_k]

end CharZeroField

end FuchsArbitraryChar
end
