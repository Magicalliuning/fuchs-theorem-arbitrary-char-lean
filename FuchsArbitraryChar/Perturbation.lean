module

public import FuchsArbitraryChar.CoreDefs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Lemmas (`arXiv:2307.01712`, Lemma `lem:pert`)

Proves two reusable versions of Fürnsinn–Hauser's Perturbation Lemma:
1. `perturbation_lemma_banach`: Banach-space Neumann series automorphism `u = Id - s ∘ t`
   with inverse `v = ∑' k, (s ∘ t)^[k]` when `‖s (t f)‖ ≤ C * ‖f‖` (`0 ≤ C < 1`) and
   `ℓ₀ (s (t f)) = t f`, proving `ℓ ∘ v = ℓ₀` (used for the convergent characteristic-0
   normal form theorem `thm:nft0`(a)-(b)).
2. `perturbation_lemma_graded`: constructive graded / `x`-adic Neumann series automorphism
   for any strictly order-increasing `R`-linear operator `Φ = s ∘ t` on a graded module
   `∀ k : ℕ, V k`, proving `u ∘ v = id`, `v ∘ u = id`, `ℓ ∘ v = ℓ₀`, leading-term
   preservation, and commutation with any order-non-decreasing map commuting with `Φ`
   (used for the formal characteristic-0 and positive-characteristic normal form theorems
   `thm:nft0`(c) and `thm:nft`).
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar

open Finset

/-! ### Part 1: Banach-Space Perturbation Lemma (`lem:pert`) -/

section Banach

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Iterate norm bound for a continuous linear endomorphism with operator norm `≤ C`. -/
lemma norm_iterate_le_of_bound (Φ : E →L[𝕜] E) {C : ℝ} (hC0 : 0 ≤ C)
    (hΦ : ∀ f : E, ‖Φ f‖ ≤ C * ‖f‖) :
    ∀ (k : ℕ) (f : E), ‖(Φ : E → E)^[k] f‖ ≤ C ^ k * ‖f‖ := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [Function.iterate_succ_apply']
    calc ‖Φ ((Φ : E → E)^[k] f)‖
        ≤ C * ‖(Φ : E → E)^[k] f‖ := hΦ _
      _ ≤ C * (C ^ k * ‖f‖) := mul_le_mul_of_nonneg_left (ih f) hC0
      _ = C ^ (k + 1) * ‖f‖ := by rw [pow_succ']; ring

/-- Summability of the Neumann series `∑' k, Φ^[k] f` when `‖Φ f‖ ≤ C * ‖f‖` with `0 ≤ C < 1`. -/
lemma summable_iterate_of_contraction (Φ : E →L[𝕜] E) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hΦ : ∀ f : E, ‖Φ f‖ ≤ C * ‖f‖) (f : E) :
    Summable (fun k : ℕ => (Φ : E → E)^[k] f) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => C ^ k * ‖f‖) ?_
    (fun k => norm_iterate_le_of_bound Φ hC0 hΦ k f)
  exact (summable_geometric_of_lt_one hC0 hC1).mul_right ‖f‖

/-- Explicit Neumann series inverse `v(f) = ∑' k, Φ^[k] f` as a continuous linear map on a Banach space. -/
def banachNeumannInv (Φ : E →L[𝕜] E) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hΦ : ∀ f : E, ‖Φ f‖ ≤ C * ‖f‖) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' k : ℕ, (Φ : E → E)^[k] f
      map_add' := fun f g => by
        have hiter : ∀ k : ℕ, (Φ : E → E)^[k] (f + g) = (Φ : E → E)^[k] f + (Φ : E → E)^[k] g := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_add]
        simp_rw [hiter]
        exact (summable_iterate_of_contraction Φ hC0 hC1 hΦ f).tsum_add
          (summable_iterate_of_contraction Φ hC0 hC1 hΦ g)
      map_smul' := fun c f => by
        have hiter : ∀ k : ℕ, (Φ : E → E)^[k] (c • f) = c • (Φ : E → E)^[k] f := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
        simp_rw [hiter, RingHom.id_apply]
        exact ((summable_iterate_of_contraction Φ hC0 hC1 hΦ f).hasSum.const_smul c).tsum_eq }
    (1 - C)⁻¹
    (fun f => by
      have hsum_geom : Summable (fun k : ℕ => C ^ k * ‖f‖) :=
        (summable_geometric_of_lt_one hC0 hC1).mul_right ‖f‖
      have hnorm_sum : Summable (fun k : ℕ => ‖(Φ : E → E)^[k] f‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => norm_iterate_le_of_bound Φ hC0 hΦ k f) hsum_geom
      have hbound : ‖∑' k : ℕ, (Φ : E → E)^[k] f‖ ≤ ∑' k : ℕ, (C ^ k * ‖f‖) :=
        (norm_tsum_le_tsum_norm hnorm_sum).trans
          (Summable.tsum_le_tsum (fun k => norm_iterate_le_of_bound Φ hC0 hΦ k f)
            hnorm_sum hsum_geom)
      calc ‖∑' k : ℕ, (Φ : E → E)^[k] f‖
          ≤ ∑' k : ℕ, (C ^ k * ‖f‖) := hbound
        _ = (∑' k : ℕ, C ^ k) * ‖f‖ := tsum_mul_right
        _ = (1 - C)⁻¹ * ‖f‖ := by rw [tsum_geometric_of_lt_one hC0 hC1])

lemma banachNeumannInv_apply (Φ : E →L[𝕜] E) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hΦ : ∀ f : E, ‖Φ f‖ ≤ C * ‖f‖) (f : E) :
    banachNeumannInv Φ hC0 hC1 hΦ f = ∑' k : ℕ, (Φ : E → E)^[k] f := rfl

lemma id_sub_comp_banachNeumannInv (Φ : E →L[𝕜] E) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hΦ : ∀ f : E, ‖Φ f‖ ≤ C * ‖f‖) (f : E) :
    (ContinuousLinearMap.id 𝕜 E - Φ) (banachNeumannInv Φ hC0 hC1 hΦ f) = f := by
  have hs := summable_iterate_of_contraction Φ hC0 hC1 hΦ f
  change (∑' k : ℕ, (Φ : E → E)^[k] f) - Φ (∑' k : ℕ, (Φ : E → E)^[k] f) = f
  rw [Φ.map_tsum hs]
  have hshift : (∑' k : ℕ, Φ ((Φ : E → E)^[k] f)) = ∑' k : ℕ, (Φ : E → E)^[k + 1] f :=
    tsum_congr fun k => (Function.iterate_succ_apply' (Φ : E → E) k f).symm
  rw [hshift, hs.tsum_eq_zero_add]
  simp

lemma banachNeumannInv_comp_id_sub (Φ : E →L[𝕜] E) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hΦ : ∀ f : E, ‖Φ f‖ ≤ C * ‖f‖) (f : E) :
    banachNeumannInv Φ hC0 hC1 hΦ ((ContinuousLinearMap.id 𝕜 E - Φ) f) = f := by
  have hs := summable_iterate_of_contraction Φ hC0 hC1 hΦ f
  have h1 : (ContinuousLinearMap.id 𝕜 E - Φ) f = f - Φ f := rfl
  rw [h1, map_sub, banachNeumannInv_apply, banachNeumannInv_apply]
  have hshift : (∑' k : ℕ, (Φ : E → E)^[k] (Φ f)) = ∑' k : ℕ, (Φ : E → E)^[k + 1] f :=
    tsum_congr fun k => (Function.iterate_succ_apply (Φ : E → E) k f).symm
  rw [hshift, hs.tsum_eq_zero_add]
  simp

/-- **Banach-Space Perturbation Lemma (`arXiv:2307.01712`, Lemma `lem:pert`)**:
if `ℓ = ℓ₀ - t` on a Banach space `E`, `ℓ₀ (s (t f)) = t f` for all `f ∈ E`, and
`‖s (t f)‖ ≤ C * ‖f‖` for some `0 ≤ C < 1`, then `u = Id - s ∘ t` is a continuous linear
automorphism of `E` with inverse `v = ∑' k, (s ∘ t)^[k]`, transforming `ℓ` into `ℓ₀`
via `ℓ ∘ v = ℓ₀` (and `ℓ₀ ∘ u = ℓ`). -/
theorem perturbation_lemma_banach
    {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (ℓ ℓ₀ t : E →ₗ[𝕜] G) (s : G →ₗ[𝕜] E)
    (hdecomp : ℓ = ℓ₀ - t)
    (hright : ∀ f : E, ℓ₀ (s (t f)) = t f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hbound : ∀ f : E, ‖s (t f)‖ ≤ C * ‖f‖) :
    let Φ : E →L[𝕜] E := LinearMap.mkContinuous (s.comp t) C hbound
    let u : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - Φ
    let v : E →L[𝕜] E := banachNeumannInv Φ hC0 hC1 hbound
    (∀ f : E, u (v f) = f) ∧
    (∀ f : E, v (u f) = f) ∧
    (∀ f : E, ℓ₀ (u f) = ℓ f) ∧
    (∀ f : E, ℓ (v f) = ℓ₀ f) := by
  intro Φ u v
  have huv : ∀ f : E, u (v f) = f := id_sub_comp_banachNeumannInv Φ hC0 hC1 hbound
  have hvu : ∀ f : E, v (u f) = f := banachNeumannInv_comp_id_sub Φ hC0 hC1 hbound
  have hℓ₀u : ∀ f : E, ℓ₀ (u f) = ℓ f := by
    intro f
    have hu_eq : u f = f - s (t f) := rfl
    rw [hu_eq, map_sub, hright f, hdecomp]
    rfl
  refine ⟨huv, hvu, hℓ₀u, fun f => ?_⟩
  rw [← hℓ₀u (v f), huv f]

end Banach

/-! ### Part 2: Graded / `x`-Adic Perturbation Lemma (`lem:pert` for Formal Spaces) -/

section Graded

variable {R : Type*} [CommRing R]
variable {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]

lemma strictlyOrderIncreasing_congr {Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) {f g : ∀ k, V k} {n : ℕ}
    (hfg : ∀ k < n, f k = g k) : Φ f n = Φ g n := by
  have hsub : Φ (f - g) n = 0 := hΦ (f - g) n fun k hk => by simp [hfg k hk]
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at hsub
  exact hsub

lemma orderNonDecreasing_congr {M : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hM : OrderNonDecreasing M) {f g : ∀ k, V k} {n : ℕ}
    (hfg : ∀ k < n, f k = g k) : ∀ k < n, M f k = M g k := by
  intro k hk
  have hsub : M (f - g) k = 0 := hM (f - g) n (fun j hj => by simp [hfg j hj]) k hk
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at hsub
  exact hsub

lemma strictlyOrderIncreasing_iterate_eq_zero {Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) :
    ∀ (m : ℕ) (f : ∀ k, V k) (n : ℕ), n < m → (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n = 0 := by
  intro m
  induction m with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro f n hn
    rw [Function.iterate_succ_apply']
    exact hΦ ((Φ : (∀ k, V k) → (∀ k, V k))^[m] f) n fun k hk => ih f k (by omega)

/-- Explicit constructive Neumann series inverse `v(f)_n = ∑_{m=0}^n (Φ^[m] f)_n`
for a strictly order-increasing operator `Φ` on a graded module `∀ k : ℕ, V k`. -/
def gradedNeumannInv (Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)) :
    (∀ k, V k) →ₗ[R] (∀ k, V k) where
  toFun f n := ∑ m ∈ range (n + 1), (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n
  map_add' f g := by
    funext n
    have hiter : ∀ m : ℕ, (Φ : (∀ k, V k) → (∀ k, V k))^[m] (f + g) =
        (Φ : (∀ k, V k) → (∀ k, V k))^[m] f + (Φ : (∀ k, V k) → (∀ k, V k))^[m] g := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    simp only [Pi.add_apply, hiter, Finset.sum_add_distrib]
  map_smul' r f := by
    funext n
    have hiter : ∀ m : ℕ, (Φ : (∀ k, V k) → (∀ k, V k))^[m] (r • f) =
        r • (Φ : (∀ k, V k) → (∀ k, V k))^[m] f := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    simp only [Pi.smul_apply, RingHom.id_apply, hiter, Finset.smul_sum]

lemma gradedNeumannInv_apply (Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)) (f : ∀ k, V k) (n : ℕ) :
    gradedNeumannInv Φ f n = ∑ m ∈ range (n + 1), (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n := rfl

lemma gradedNeumannInv_apply_eq_sum_of_le {Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) (f : ∀ k, V k) {n N : ℕ} (hN : n ≤ N) :
    gradedNeumannInv Φ f n = ∑ m ∈ range (N + 1), (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n := by
  rw [gradedNeumannInv_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
  have hgt : n < m := by simp only [Finset.mem_range] at hm; omega
  exact strictlyOrderIncreasing_iterate_eq_zero hΦ m f n hgt

lemma id_sub_comp_gradedNeumannInv {Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) (f : ∀ k, V k) :
    ((LinearMap.id : (∀ k, V k) →ₗ[R] (∀ k, V k)) - Φ) (gradedNeumannInv Φ f) = f := by
  funext n
  change gradedNeumannInv Φ f n - Φ (gradedNeumannInv Φ f) n = f n
  set S : ∀ k, V k := ∑ m ∈ range (n + 1), (Φ : (∀ k, V k) → (∀ k, V k))^[m] f
  have hagree : ∀ k < n, gradedNeumannInv Φ f k = S k := by
    intro k hk
    rw [gradedNeumannInv_apply_eq_sum_of_le hΦ f hk.le]
    simp [S]
  rw [strictlyOrderIncreasing_congr hΦ hagree, gradedNeumannInv_apply]
  have hΦS : Φ S n = ∑ m ∈ range (n + 1), (Φ : (∀ k, V k) → (∀ k, V k))^[m + 1] f n := by
    simp only [S, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ =>
      (Function.iterate_succ_apply' (Φ : (∀ k, V k) → (∀ k, V k)) m f) ▸ rfl
  rw [hΦS, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m => (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n) (n + 1)]
  rw [Function.iterate_zero_apply,
    strictlyOrderIncreasing_iterate_eq_zero hΦ (n + 1) f n (Nat.lt_succ_self n), sub_zero]

lemma gradedNeumannInv_comp_id_sub {Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) (f : ∀ k, V k) :
    gradedNeumannInv Φ (((LinearMap.id : (∀ k, V k) →ₗ[R] (∀ k, V k)) - Φ) f) = f := by
  funext n
  rw [gradedNeumannInv_apply]
  have hterm : ∀ m : ℕ, (Φ : (∀ k, V k) → (∀ k, V k))^[m]
      (((LinearMap.id : (∀ k, V k) →ₗ[R] (∀ k, V k)) - Φ) f) n =
      (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n - (Φ : (∀ k, V k) → (∀ k, V k))^[m + 1] f n := by
    intro m
    have hlin : (Φ : (∀ k, V k) → (∀ k, V k))^[m] (f - Φ f) =
        (Φ : (∀ k, V k) → (∀ k, V k))^[m] f - (Φ : (∀ k, V k) → (∀ k, V k))^[m] (Φ f) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_sub]
    change (Φ : (∀ k, V k) → (∀ k, V k))^[m] (f - Φ f) n = _
    rw [hlin, Pi.sub_apply, Function.iterate_succ_apply (Φ : (∀ k, V k) → (∀ k, V k)) m f]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun m => (Φ : (∀ k, V k) → (∀ k, V k))^[m] f n) (n + 1),
    Function.iterate_zero_apply,
    strictlyOrderIncreasing_iterate_eq_zero hΦ (n + 1) f n (Nat.lt_succ_self n), sub_zero]

lemma gradedNeumannInv_preserves_leading {Φ : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) (f : ∀ k, V k) (n : ℕ) (hvan : ∀ k < n, f k = 0) :
    gradedNeumannInv Φ f n = f n := by
  rw [gradedNeumannInv_apply, Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    have h1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hvan' : ∀ k < n, (Φ : (∀ k, V k) → (∀ k, V k))^[m'] f k = 0 := by
      clear hm hm0 h1
      induction m' with
      | zero => exact hvan
      | succ r ih =>
        intro k hk
        rw [Function.iterate_succ_apply']
        exact hΦ _ k fun j hj => ih j (lt_trans hj hk)
    rw [Function.iterate_succ_apply']
    exact hΦ _ n hvan'
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

lemma gradedNeumannInv_comm {Φ M : (∀ k, V k) →ₗ[R] (∀ k, V k)}
    (hΦ : StrictlyOrderIncreasing Φ) (hM : OrderNonDecreasing M)
    (hcomm : ∀ f, Φ (M f) = M (Φ f)) (f : ∀ k, V k) :
    gradedNeumannInv Φ (M f) = M (gradedNeumannInv Φ f) := by
  funext n
  have hiter : ∀ m, (Φ : (∀ k, V k) → (∀ k, V k))^[m] (M f) =
      M ((Φ : (∀ k, V k) → (∀ k, V k))^[m] f) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm]
  set S : ∀ k, V k := ∑ m ∈ range (n + 1), (Φ : (∀ k, V k) → (∀ k, V k))^[m] f
  have hagree : ∀ k < n + 1, gradedNeumannInv Φ f k = S k := by
    intro k hk
    rw [gradedNeumannInv_apply_eq_sum_of_le hΦ f (Nat.lt_succ_iff.mp hk)]
    simp [S]
  rw [orderNonDecreasing_congr hM hagree n (Nat.lt_succ_self n)]
  rw [gradedNeumannInv_apply]
  simp only [S, map_sum, Finset.sum_apply, hiter]

/-- **Graded / `x`-Adic Perturbation Lemma (`arXiv:2307.01712`, Lemma `lem:pert`)**:
on any graded module `∀ k : ℕ, V k`, if `ℓ = ℓ₀ - t`, `ℓ₀ (s (t f)) = t f`, and `s ∘ t` is
strictly order-increasing, then `u = Id - s ∘ t` is an `R`-linear automorphism with explicit
inverse `v = gradedNeumannInv (s ∘ t)` satisfying `ℓ₀ ∘ u = ℓ`, `ℓ ∘ v = ℓ₀`, and preserving
leading terms. -/
theorem perturbation_lemma_graded
    {W : Type*} [AddCommGroup W] [Module R W]
    (ℓ ℓ₀ t : (∀ k, V k) →ₗ[R] W) (s : W →ₗ[R] (∀ k, V k))
    (hdecomp : ℓ = ℓ₀ - t)
    (hright : ∀ f, ℓ₀ (s (t f)) = t f)
    (hinc : StrictlyOrderIncreasing (s.comp t)) :
    let u : (∀ k, V k) →ₗ[R] (∀ k, V k) := LinearMap.id - s.comp t
    let v : (∀ k, V k) →ₗ[R] (∀ k, V k) := gradedNeumannInv (s.comp t)
    (∀ f, u (v f) = f) ∧
    (∀ f, v (u f) = f) ∧
    (∀ f, ℓ₀ (u f) = ℓ f) ∧
    (∀ f, ℓ (v f) = ℓ₀ f) ∧
    (∀ f n, (∀ k < n, f k = 0) → v f n = f n) := by
  intro u v
  have huv : ∀ f, u (v f) = f := id_sub_comp_gradedNeumannInv hinc
  have hvu : ∀ f, v (u f) = f := gradedNeumannInv_comp_id_sub hinc
  have hℓ₀u : ∀ f, ℓ₀ (u f) = ℓ f := by
    intro f
    change ℓ₀ (f - s (t f)) = ℓ f
    rw [map_sub, hright f, hdecomp]
    rfl
  refine ⟨huv, hvu, hℓ₀u, fun f => ?_, gradedNeumannInv_preserves_leading hinc⟩
  rw [← hℓ₀u (v f), huv f]

end Graded

end FuchsArbitraryChar
end
