module

public import FuchsArbitraryChar

/-!
# Proved Solution Module (`fuchs_theorem_arbitrary_char_lean`)

Proves all 21 target theorems of `Challenge.lean` verbatim from the pure-Mathlib library
`FuchsArbitraryChar`, completely verified with only standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar.Main

open Polynomial Finset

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
    ∃ u v : CharZeroFSpace L ρ₀ →ₗ[K] CharZeroFSpace L ρ₀,
      (∀ f, u (v f) = f) ∧
      (∀ f, v (u f) = f) ∧
      (∀ f, applyOpOnF L L.initialForm ρ₀ (u f) = applyOpOnF L L ρ₀ f) ∧
      (∀ f, applyOpOnF L L ρ₀ (v f) = applyOpOnF L L.initialForm ρ₀ f) ∧
      (∀ f n, (∀ k < n, f k = 0) → v f n = f n) :=
  ⟨charZeroNormalFormU L ρ₀, charZeroNormalFormV L ρ₀,
    FuchsArbitraryChar.normal_form_theorem_charZero_formal hχ ρ₀⟩

theorem fuchs_frobenius_coset_basis_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ y : EulerSolIdx L ρ₀ → CharZeroFSpace L ρ₀,
      (∀ idx, applyOpOnF L L ρ₀ (y idx) = 0) ∧
      LinearIndependent K y ∧
      (∀ f : CharZeroFSpace L ρ₀, applyOpOnF L L ρ₀ f = 0 →
        f ∈ Submodule.span K (Set.range y)) ∧
      (∀ idx, (∀ n < idx.1.1, y idx n = 0) ∧ (y idx idx.1.1).1 = Polynomial.X ^ idx.1.2) :=
  ⟨fuchsFrobeniusSol L ρ₀, FuchsArbitraryChar.fuchs_frobenius_coset_basis_charZero hχ ρ₀⟩

theorem fuchs_frobenius_full_dimension_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (bases : Finset K)
    (hdisj : ∀ ρ₁ ∈ bases, ∀ ρ₂ ∈ bases, ρ₁ ≠ ρ₂ → ∀ k₁ k₂ : ℕ, ρ₁ + (k₁ : K) ≠ ρ₂ + (k₂ : K))
    (hcover : ∀ a ∈ (indicialPoly L).roots, ∃ ρ₀ ∈ bases, ∃ k : ℕ, ρ₀ + (k : K) = a) :
    ∑ ρ₀ ∈ bases, Nat.card (EulerSolIdx L ρ₀) = L.order := by
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have h := FuchsArbitraryChar.fuchs_frobenius_full_dimension_charZero hreg hsplit bases hdisj hcover
  refine (Finset.sum_congr rfl fun ρ₀ _ => ?_).trans h
  let : Fintype (EulerSolIdx L ρ₀) := @Fintype.ofFinite _ (eulerSolIdx_finite hχ ρ₀)
  exact Nat.card_eq_fintype_card

theorem apparent_singularities_charZero_formal {K : Type*} [Field K] [CharZero K]
    (L : ShiftZeroDiffOp K) (ρ₀ : K)
    (hIm : ∀ (a : ℕ → K) (n : ℕ), (indicialPoly L).eval (ρ₀ + (n : K)) = 0 →
      applyOpPure L.tail ρ₀ a n = 0) :
    ∃ u v : (ℕ → K) →ₗ[K] (ℕ → K),
      (∀ a, u (v a) = a) ∧
      (∀ a, v (u a) = a) ∧
      (∀ a, applyOpPure L ρ₀ (v a) = applyOpPure L.initialForm ρ₀ a) ∧
      (∀ k : ℕ, (indicialPoly L).eval (ρ₀ + (k : K)) = 0 →
        let e_k : ℕ → K := fun n => if n = k then 1 else 0
        applyOpPure L ρ₀ (v e_k) = 0 ∧ (∀ n < k, v e_k n = 0) ∧ v e_k k = 1) :=
  ⟨_, _, FuchsArbitraryChar.apparent_singularities_charZero_formal L ρ₀ hIm⟩

theorem convergent_normal_form_charZero {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ (s C : ℝ), 0 < s ∧ s ≤ r ∧ 0 ≤ C ∧ C < 1 ∧
      ∃ (u_s v_s : CharZeroBanachSpace L ρ₀ →L[ℂ] CharZeroBanachSpace L ρ₀),
        (∀ f, u_s (v_s f) = f) ∧
        (∀ f, v_s (u_s f) = f) ∧
        (∀ f, applyOpOnF L L.initialForm ρ₀ (decodeBanach L ρ₀ s (u_s f)) =
          applyOpOnF L L ρ₀ (decodeBanach L ρ₀ s f)) ∧
        (∀ f, applyOpOnF L L ρ₀ (decodeBanach L ρ₀ s (v_s f)) =
          applyOpOnF L L.initialForm ρ₀ (decodeBanach L ρ₀ s f)) := by
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have hnft := FuchsArbitraryChar.normal_form_theorem_charZero_formal hχ ρ₀
  obtain ⟨s, C, hs0, hsr, hC0, hC1, u_s, v_s, huv, hvu, hu_dec, _, hv_op, _⟩ :=
    FuchsArbitraryChar.convergent_normal_form_charZero hreg hconv ρ₀
  refine ⟨s, C, hs0, hsr, hC0, hC1, u_s, v_s, huv, hvu, fun f => ?_, hv_op⟩
  rw [hu_dec, hnft.2.2.1]

theorem fuchs_frobenius_solutions_convergent_charZero {L : ShiftZeroDiffOp ℂ}
    (hreg : L.IsRegularSingular) {r : ℝ} (hconv : IsWienerConvergentOp L r) (ρ₀ : ℂ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      ∃ y : EulerSolIdx L ρ₀ → CharZeroFSpace L ρ₀,
        (∀ idx, applyOpOnF L L ρ₀ (y idx) = 0) ∧
        LinearIndependent ℂ y ∧
        (∀ f : CharZeroFSpace L ρ₀, applyOpOnF L L ρ₀ f = 0 →
          f ∈ Submodule.span ℂ (Set.range y)) ∧
        (∀ idx, (∀ n < idx.1.1, y idx n = 0) ∧ (y idx idx.1.1).1 = Polynomial.X ^ idx.1.2) ∧
        (∀ idx, IsWienerConvergentSeries s (y idx)) := by
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  obtain ⟨s, hs0, hsr, hconv_sol⟩ :=
    FuchsArbitraryChar.fuchs_frobenius_solutions_convergent_charZero hreg hconv ρ₀
  obtain ⟨hsol, hli, hspan, hlead⟩ :=
    FuchsArbitraryChar.fuchs_frobenius_coset_basis_charZero hχ ρ₀
  exact ⟨s, hs0, hsr, fuchsFrobeniusSol L ρ₀, hsol, hli, hspan, hlead, hconv_sol⟩

theorem eulerPrimClosure_not_isDomain {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ a b : EulerPrimClosure K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 :=
  FuchsArbitraryChar.eulerPrimClosure_not_isDomain p

theorem mem_epcConstants_iff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (y : EulerPrimClosure K) :
    y ∈ epcConstants K ↔
      ∀ (ρ : K) (k : ℤ), (y.coeff ρ).coeff k ≠ 0 →
        ρ + (k : K) = 0 ∧ IsZFieldPthPower p ((y.coeff ρ).coeff k) :=
  FuchsArbitraryChar.mem_epcConstants_iff (p := p) y

theorem isField_epcConstants {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsField (epcConstants K) :=
  FuchsArbitraryChar.isField_epcConstants p

theorem zEulerDeriv_iterate_zMonom_order {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (α : ℕ →₀ ℤ) :
    ((zEulerDeriv : ZField K → ZField K)^[eVal p α] (zMonom K α) ≠ 0) ∧
    (∀ j, eVal p α < j → (zEulerDeriv : ZField K → ZField K)^[j] (zMonom K α) = 0) :=
  FuchsArbitraryChar.zEulerDeriv_iterate_zMonom_order (p := p) α

theorem euler_solutions_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, epcApplyOp L.initialForm (y q) = 0) ∧
      LinearIndependent (epcConstants K) y ∧
      (∀ w : EulerPrimClosure K, epcApplyOp L.initialForm w = 0 →
        w ∈ Submodule.span (epcConstants K) (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  have hχ : indicialPoly L ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  let : Fintype (CharPEulerIdx L) := @Fintype.ofFinite _ (charPEulerIdx_finite hχ)
  obtain ⟨hsol, hli, hspan, hcard⟩ := FuchsArbitraryChar.euler_solutions_charP p hreg hsplit
  exact ⟨eulerBasisCharP p L, hsol, hli, hspan, Nat.card_eq_fintype_card.trans hcard⟩

theorem epcApplyOp_embedCharPFSpace {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L M : ShiftZeroDiffOp K) (ρ : K) (f : CharPFSpace K p L ρ) :
    epcApplyOp M (embedCharPFSpace p L ρ f) =
      embedCharPFSpace p L ρ (charPApplyOp (Fact.out : p.Prime).pos L M ρ f) :=
  FuchsArbitraryChar.epcApplyOp_embedCharPFSpace L M ρ f

theorem normal_form_theorem_charP {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ : K) :
    ∃ u v : CharPFSpace K p L ρ →ₗ[K] CharPFSpace K p L ρ,
      (∀ f, u (v f) = f) ∧
      (∀ f, v (u f) = f) ∧
      (∀ f, charPApplyOp (Fact.out : p.Prime).pos L L.initialForm ρ (u f) =
        charPApplyOp (Fact.out : p.Prime).pos L L ρ f) ∧
      (∀ f, charPApplyOp (Fact.out : p.Prime).pos L L ρ (v f) =
        charPApplyOp (Fact.out : p.Prime).pos L L.initialForm ρ f) ∧
      (∀ f n, (∀ k < n, f k = 0) → v f n = f n) ∧
      (∀ f, epcApplyOp L (embedCharPFSpace p L ρ (v f)) =
        epcApplyOp L.initialForm (embedCharPFSpace p L ρ f)) :=
  ⟨charPNormalFormU (p := p) hχ ρ, charPNormalFormV (p := p) hχ ρ,
    FuchsArbitraryChar.normal_form_theorem_charP (p := p) hχ ρ⟩

theorem fuchs_theorem_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, epcApplyOp L (y q) = 0) ∧
      LinearIndependent (epcConstants K) y ∧
      (∀ w : EulerPrimClosure K, epcApplyOp L w = 0 →
        w ∈ Submodule.span (epcConstants K) (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order :=
  ⟨fuchsBasisCharP p (indicialPoly_ne_zero_of_isRegularSingular hreg),
    FuchsArbitraryChar.fuchs_theorem_charP p hreg hsplit⟩

theorem expCharP_exists (p : ℕ) [Fact p.Prime] :
    ∃ y : EulerPrimClosure (ZMod p),
      epcApplyOp (expDiffOp (ZMod p)) y = 0 ∧
      (∀ σ : ZMod p, σ ≠ 0 → y.coeff σ = 0) ∧
      (∀ k : ℤ, k < 0 → (y.coeff 0).coeff k = 0) ∧
      (y.coeff 0).coeff 0 = 1 :=
  ⟨expCharP p, FuchsArbitraryChar.expCharP_spec p⟩

theorem fuchs_theorem_charP_prime_field {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (hprime : ∀ ρ : K, (indicialPoly L).IsRoot ρ → ∃ r : ℕ, r < p ∧ (r : K) = ρ) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, ∀ σ ≠ (0 : K), (y q).coeff σ = 0) ∧
      (∀ q, epcApplyOp L (y q) = 0) ∧
      LinearIndependent (epcConstants K) y ∧
      (∀ w : EulerPrimClosure K, epcApplyOp L w = 0 →
        w ∈ Submodule.span (epcConstants K) (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order :=
  FuchsArbitraryChar.fuchs_theorem_charP_prime_field p hreg hsplit hprime

theorem grothendieck_p_curvature_implies_bezivin (L : ShiftZeroDiffOp ℤ) (n : ℕ)
    (y : Fin n → (ℕ → ℤ))
    (hsol : ∀ i : Fin n, applyOpPure (L.map (Int.castRingHom ℚ)) 0 (fun k => (y i k : ℚ)) = 0)
    (hind : LinearIndependent ℚ (fun i : Fin n => fun k : ℕ => (y i k : ℚ))) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      let L_p := L.map (Int.castRingHom (ZMod p))
      let y_p : Fin n → EulerPrimClosure (ZMod p) := fun i => epcEmbedPureSeries (fun k => (y i k : ZMod p))
      (∀ i : Fin n, epcApplyOp L_p (y_p i) = 0) ∧
      LinearIndependent (epcConstants (ZMod p)) y_p :=
  FuchsArbitraryChar.grothendieck_p_curvature_implies_bezivin L n y hsol hind

theorem honda_no_logarithms_of_mod_p_bases (L : ShiftZeroDiffOp ℤ)
    (hreg : (L.map (Int.castRingHom ℚ)).IsRegularSingular)
    (hsplit : (indicialPoly (L.map (Int.castRingHom ℚ))).Splits)
    (hmodp : ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      ∃ y : Fin L.order → EulerPrimClosure (ZMod p),
        (∀ i, epcApplyOp (L.map (Int.castRingHom (ZMod p))) (y i) = 0) ∧
        LinearIndependent (epcConstants (ZMod p)) y ∧
        (∀ i σ k, ∃ c : ZMod p, ((y i).coeff σ).coeff k = algebraMap (ZMod p) (ZField (ZMod p)) c))
    (ρ : ℚ) (hρ : (indicialPoly (L.map (Int.castRingHom ℚ))).IsRoot ρ) :
    ∃ a : ℕ → ℚ, a 0 = 1 ∧ applyOpPure (L.map (Int.castRingHom ℚ)) ρ a = 0 := by
  let Lℚ := L.map (Int.castRingHom ℚ)
  have hχℚ : indicialPoly Lℚ ≠ 0 := indicialPoly_ne_zero_of_isRegularSingular hreg
  have hρ_pos : 0 < (indicialPoly Lℚ).rootMultiplicity (ρ + ((0 : ℕ) : ℚ)) := by
    simpa using (Polynomial.rootMultiplicity_pos hχℚ).mpr hρ
  let seed : CharZeroFSpace Lℚ ρ := eulerBasisElem Lℚ ρ ⟨(0, 0), hρ_pos⟩
  let f : CharZeroFSpace Lℚ ρ := charZeroNormalFormV Lℚ ρ seed
  have hf_deg : ∀ k : ℕ, (f k).1 ∈ PolyDegLT ℚ 1 :=
    FuchsArbitraryChar.honda_no_logarithms_of_mod_p_bases L hreg hsplit hmodp ρ hρ
  let a : ℕ → ℚ := fun k => (f k).1.coeff 0
  have hf_eq : charZeroFSpaceVal Lℚ ρ f = embedPureSeries a := by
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
    have h0' : (f 0).1 = 1 := by simpa [f, seed, eulerBasisElem] using congrArg Subtype.val h0
    simp [a, h0']
  · have hker : applyOpOnF Lℚ Lℚ ρ f = 0 := by
      rw [hnft.2.2.2.1, eulerBasisElem_mem_ker hχℚ ρ ⟨(0, 0), hρ_pos⟩]
    have h1 : applyOp Lℚ ρ (embedPureSeries a) = 0 := by
      rw [← hf_eq]
      funext n
      exact congrArg Subtype.val (congrFun hker n)
    rw [applyOp_embedPureSeries] at h1
    funext n
    have hn := congrArg (fun p : ℚ[X] => p.coeff 0) (congrFun h1 n)
    simpa [embedPureSeries] using hn

end FuchsArbitraryChar.Main
end
