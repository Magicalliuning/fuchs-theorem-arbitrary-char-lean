module

public import FuchsArbitraryChar.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Challenge Statements: Fuchs' Theorem on Linear Differential Equations in Arbitrary Characteristic
(`arXiv:2307.01712`)

Statement-only challenge module for Comparator and Palomar verification.
All shared definitions live in `FuchsArbitraryChar.Defs` (pure definitions, zero `sorry`, zero
target theorem proofs). Declares all 21 target theorems covering the full paper of
Florian Fürnsinn & Herwig Hauser (`arXiv:2307.01712`):
- Perturbation Lemmas (`lem:pert`: Banach & graded formal)
- Arbitrary-characteristic Hasse multiplicity criterion (`lem:vanishingHasse`)
- Characteristic-zero formal & convergent Normal Form and Fuchs–Frobenius Theorems (`thm:nft0`,
  `thm:sol0`, apparent singularities)
- Positive-characteristic Euler–primitive closure `ℛ` and field of constants `𝒞` (`prop:const`,
  Remark 3.2(i))
- Positive-characteristic Euler operator theory (`lem:order`, `prop:Euler`)
- Positive-characteristic Pyramid space closure (`lem:closed`), Normal Form Theorem (`thm:nft`),
  and Fuchs' Theorem (`thm:solp`)
- Applications: characteristic-`p` exponential (`ex:ex`), prime-field specialization (Section 4.2),
  Grothendieck `p`-curvature implies Bézivin (`lem:BG`), and Honda's no-logarithms criterion
  (`prop:nolog`(c)).
-/

@[expose] public section

noncomputable section
namespace FuchsArbitraryChar.Main

open Polynomial Finset

/-! ### Section 2.1: Perturbation Lemmas (`lem:pert`) & Hasse Multiplicity (`lem:vanishingHasse`) -/

/-- **Perturbation Lemma (Banach-space version, `lem:pert`)**: if `ℓ = ℓ₀ - t` on a Banach space
`E` with a right inverse `s` satisfying `ℓ₀ (s (t f)) = t f` and contraction bound
`‖s (t f)‖ ≤ C * ‖f‖` (`0 ≤ C < 1`), then there exist mutually inverse continuous linear
automorphisms `u, v : E →L[𝕜] E` conjugating `ℓ` to `ℓ₀`. -/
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
      (∀ f : E, ℓ (v f) = ℓ₀ f) := by
  sorry

/-- **Perturbation Lemma (graded formal version, `lem:pert`)**: if `ℓ = ℓ₀ - t` on a graded
formal module `∀ k, V k` with `ℓ₀ (s (t f)) = t f` and `s ∘ t` strictly order-increasing,
then there exist mutually inverse `R`-linear automorphisms `u, v` conjugating `ℓ` to `ℓ₀`
such that `v` preserves leading terms. -/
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
      (∀ f n, (∀ k < n, f k = 0) → v f n = f n) := by
  sorry

/-- **Lemma `lem:vanishingHasse`**: over any field `K` of arbitrary characteristic, a root `a` of
a nonzero polynomial `P ∈ K[X]` has multiplicity `m` iff its Hasse derivatives satisfy
`P^{[i]}(a) = 0` for all `i < m` and `P^{[m]}(a) ≠ 0`. -/
theorem rootMultiplicity_eq_iff_hasseDeriv {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    (a : K) (m : ℕ) :
    P.rootMultiplicity a = m ↔
      (∀ i < m, (hasseDeriv i P).eval a = 0) ∧ (hasseDeriv m P).eval a ≠ 0 := by
  sorry

/-! ### Section 2: Characteristic-Zero Formal & Convergent Normal Form and Fuchs–Frobenius -/

/-- **Theorem `thm:nft0`(c) (Formal Characteristic-Zero Normal Form)**: over any field `K` of
characteristic `0`, for any shift-zero operator `L` with `χ_L ≠ 0` and any base exponent `ρ₀ ∈ K`,
there exist mutually inverse `K`-linear automorphisms `u, v` of `CharZeroFSpace L ρ₀` transforming
`L` into its Euler initial form `L₀` and preserving leading terms. -/
theorem normal_form_theorem_charZero_formal {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ u v : CharZeroFSpace L ρ₀ →ₗ[K] CharZeroFSpace L ρ₀,
      (∀ f, u (v f) = f) ∧
      (∀ f, v (u f) = f) ∧
      (∀ f, applyOpOnF L L.initialForm ρ₀ (u f) = applyOpOnF L L ρ₀ f) ∧
      (∀ f, applyOpOnF L L ρ₀ (v f) = applyOpOnF L L.initialForm ρ₀ f) ∧
      (∀ f n, (∀ k < n, f k = 0) → v f n = f n) := by
  sorry

/-- **Theorem `thm:sol0` (Formal Fuchs–Frobenius Coset Basis)**: for any `L` with `χ_L ≠ 0` and
base exponent `ρ₀`, `ker(L : ℱ^Ω → ℱ^Ω)` admits a `K`-basis indexed by `EulerSolIdx L ρ₀`
with exact leading terms `x^{ρ₀ + k} z^i`. -/
theorem fuchs_frobenius_coset_basis_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hχ : indicialPoly L ≠ 0) (ρ₀ : K) :
    ∃ y : EulerSolIdx L ρ₀ → CharZeroFSpace L ρ₀,
      (∀ idx, applyOpOnF L L ρ₀ (y idx) = 0) ∧
      LinearIndependent K y ∧
      (∀ f : CharZeroFSpace L ρ₀, applyOpOnF L L ρ₀ f = 0 →
        f ∈ Submodule.span K (Set.range y)) ∧
      (∀ idx, (∀ n < idx.1.1, y idx n = 0) ∧ (y idx idx.1.1).1 = Polynomial.X ^ idx.1.2) := by
  sorry

/-- **Theorem `thm:sol0` (Full Dimension)**: over a complete system of `ℤ`-coset representatives
for the roots of `χ_L`, the total Fuchs–Frobenius solution dimension equals `L.order` when `L` is
regular singular and `χ_L` splits over `K`. -/
theorem fuchs_frobenius_full_dimension_charZero {K : Type*} [Field K] [CharZero K]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits)
    (bases : Finset K)
    (hdisj : ∀ ρ₁ ∈ bases, ∀ ρ₂ ∈ bases, ρ₁ ≠ ρ₂ → ∀ k₁ k₂ : ℕ, ρ₁ + (k₁ : K) ≠ ρ₂ + (k₂ : K))
    (hcover : ∀ a ∈ (indicialPoly L).roots, ∃ ρ₀ ∈ bases, ∃ k : ℕ, ρ₀ + (k : K) = a) :
    ∑ ρ₀ ∈ bases, Nat.card (EulerSolIdx L ρ₀) = L.order := by
  sorry

/-- **Section 2.2 (Apparent Singularities, Formal)**: if `Im(T) ⊆ Im(L₀)` on pure power series
`x^{ρ₀} K⟦x⟧`, then `L` is conjugated to `L₀` by logarithm-free automorphisms `u, v` of `K⟦x⟧`,
lifting every root `ρ₀ + k` of `χ_L` to a pure power-series solution with leading term `x^{ρ₀ + k}`. -/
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
        applyOpPure L ρ₀ (v e_k) = 0 ∧ (∀ n < k, v e_k n = 0) ∧ v e_k k = 1) := by
  sorry

/-- **Theorem `thm:nft0`(a)–(b) (Convergent Characteristic-Zero Normal Form over `ℂ`)**: for any
regular singular `L` with Wiener-convergent coefficients at radius `r > 0` and any `ρ₀ ∈ ℂ`, there
exist `0 < s ≤ r` and mutually inverse bounded linear automorphisms `u_s, v_s` of the Banach space
`CharZeroBanachSpace L ρ₀` transforming `L` into `L₀`. -/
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
  sorry

/-- **Theorem `thm:sol0` (Analytic Convergence of Fuchs–Frobenius Solutions over `ℂ`)**: under the
same hypotheses, there exists `0 < s ≤ r` and a complete `ℂ`-basis of `ker(L : ℱ^Ω → ℱ^Ω)` with
exact leading terms `x^{ρ₀ + k} z^i` whose every member is Wiener-convergent on the disc of radius `s`. -/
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
  sorry

/-! ### Section 3.2: Euler–Primitive Closure `ℛ` and Its Field of Constants `𝒞` -/

/-- **Remark 3.2(i)**: in prime characteristic `p`, the differential ring `ℛ = EulerPrimClosure K`
has zero divisors (`(1 - t)(1 + t + ⋯ + t^{p-1}) = 0`). -/
theorem eulerPrimClosure_not_isDomain {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ a b : EulerPrimClosure K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  sorry

/-- **Proposition `prop:const` (Part 1 — Description of Constants `𝒞`)**: an element `y ∈ ℛ`
satisfies `∂ y = 0` iff every nonzero coefficient `(y.coeff ρ).coeff k` has `ρ + k = 0` in `K`
and lies in `K(z^p)`. -/
theorem mem_epcConstants_iff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (y : EulerPrimClosure K) :
    y ∈ epcConstants K ↔
      ∀ (ρ : K) (k : ℤ), (y.coeff ρ).coeff k ≠ 0 →
        ρ + (k : K) = 0 ∧ IsZFieldPthPower p ((y.coeff ρ).coeff k) := by
  sorry

/-- **Proposition `prop:const` (Part 2 — Constants Form a Field)**: despite `ℛ` having zero
divisors, its subalgebra of constants `𝒞 = epcConstants K` is a field. -/
theorem isField_epcConstants {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsField (epcConstants K) := by
  sorry

/-! ### Sections 3.3–3.5: Positive-Characteristic Euler Equations, Normal Form, and Fuchs' Theorem -/

/-- **Lemma `lem:order`**: for every Laurent multi-index `α : ℕ →₀ ℤ` in characteristic `p`,
`(x ∂)^{e(α)} z^α ≠ 0` and `(x ∂)^j z^α = 0` for all `j > e(α)`. -/
theorem zEulerDeriv_iterate_zMonom_order {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (α : ℕ →₀ ℤ) :
    ((zEulerDeriv : ZField K → ZField K)^[eVal p α] (zMonom K α) ≠ 0) ∧
    (∀ j, eVal p α < j → (zEulerDeriv : ZField K → ZField K)^[j] (zMonom K α) = 0) := by
  sorry

/-- **Proposition `prop:Euler`**: over any field `K` of prime characteristic `p`, if `L` is regular
singular and `χ_L` splits over `K`, then `ker_ℛ(L₀)` has a `𝒞`-basis of cardinality `L.order`. -/
theorem euler_solutions_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, epcApplyOp L.initialForm (y q) = 0) ∧
      LinearIndependent (epcConstants K) y ∧
      (∀ w : EulerPrimClosure K, epcApplyOp L.initialForm w = 0 →
        w ∈ Submodule.span (epcConstants K) (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  sorry

/-- **Lemma `lem:closed`**: the pyramid function space `ℱ^ρ_L = CharPFSpace K p L ρ` is closed
under every shift-zero differential operator `M`, intertwining `charPApplyOp` with `epcApplyOp`. -/
theorem epcApplyOp_embedCharPFSpace {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L M : ShiftZeroDiffOp K) (ρ : K) (f : CharPFSpace K p L ρ) :
    epcApplyOp M (embedCharPFSpace p L ρ f) =
      embedCharPFSpace p L ρ (charPApplyOp (Fact.out : p.Prime).pos L M ρ f) := by
  sorry

/-- **Theorem `thm:nft` (Positive-Characteristic Normal Form Theorem)**: over any field `K` of
prime characteristic `p`, for any `L` with `χ_L ≠ 0` and any `ρ ∈ K`, there exist mutually inverse
`K`-linear automorphisms `u, v` of `CharPFSpace K p L ρ` transforming `L` into `L₀` and preserving
leading terms. -/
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
        epcApplyOp L.initialForm (embedCharPFSpace p L ρ f)) := by
  sorry

/-- **Theorem `thm:solp` (Fuchs' Theorem in Positive Characteristic)**: over any field `K` of prime
characteristic `p`, if `L` is regular singular at `0` and its indicial polynomial `χ_L` splits
over `K`, then the solution space `ker_ℛ(L)` in the Euler–primitive closure `ℛ` admits a `𝒞`-basis
of cardinality `L.order`. -/
theorem fuchs_theorem_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : ShiftZeroDiffOp K} (hreg : L.IsRegularSingular) (hsplit : (indicialPoly L).Splits) :
    ∃ y : CharPEulerIdx L → EulerPrimClosure K,
      (∀ q, epcApplyOp L (y q) = 0) ∧
      LinearIndependent (epcConstants K) y ∧
      (∀ w : EulerPrimClosure K, epcApplyOp L w = 0 →
        w ∈ Submodule.span (epcConstants K) (Set.range y)) ∧
      Nat.card (CharPEulerIdx L) = L.order := by
  sorry

/-! ### Section 4: Applications (`ex:ex`, Prime-Field Exponents, `lem:BG`, `prop:nolog`(c)) -/

/-- **Example `ex:ex` (Exponential Function in Characteristic `p`)**: for every prime `p`, there
exists a solution `y ∈ ℛ(𝔽_p)` of `(x ∂ - x) y = 0` with zero `t`-exponent, supported in `x^k`
for `k ≥ 0`, and constant term `1`. -/
theorem expCharP_exists (p : ℕ) [Fact p.Prime] :
    ∃ y : EulerPrimClosure (ZMod p),
      epcApplyOp (expDiffOp (ZMod p)) y = 0 ∧
      (∀ σ : ZMod p, σ ≠ 0 → y.coeff σ = 0) ∧
      (∀ k : ℤ, k < 0 → (y.coeff 0).coeff k = 0) ∧
      (y.coeff 0).coeff 0 = 1 := by
  sorry

/-- **Section 4.2 (Prime-Field Exponents)**: if every root of `χ_L` lies in the prime field `𝔽_p`,
then `ker_ℛ(L)` has a `𝒞`-basis of cardinality `L.order` lying entirely in the `t^0`-summand
`K(z)((x))`. -/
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
  sorry

/-- **Lemma `lem:BG` (Grothendieck `p`-Curvature Conjecture Implies Bézivin)**: if `L` over `ℤ`
has `n` `ℚ`-linearly independent integral power-series solutions, then for all sufficiently large
primes `p`, their mod-`p` reductions remain `𝒞`-linearly independent solutions of `L_p y = 0`. -/
theorem grothendieck_p_curvature_implies_bezivin (L : ShiftZeroDiffOp ℤ) (n : ℕ)
    (y : Fin n → (ℕ → ℤ))
    (hsol : ∀ i : Fin n, applyOpPure (L.map (Int.castRingHom ℚ)) 0 (fun k => (y i k : ℚ)) = 0)
    (hind : LinearIndependent ℚ (fun i : Fin n => fun k : ℕ => (y i k : ℚ))) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
      let L_p := L.map (Int.castRingHom (ZMod p))
      let y_p : Fin n → EulerPrimClosure (ZMod p) := fun i => epcEmbedPureSeries (fun k => (y i k : ZMod p))
      (∀ i : Fin n, epcApplyOp L_p (y_p i) = 0) ∧
      LinearIndependent (epcConstants (ZMod p)) y_p := by
  sorry

/-- **Proposition `prop:nolog`(c) (Honda's No-Logarithms Criterion)**: if a regular singular
operator `L` over `ℤ` (whose indicial polynomial splits over `ℚ`) admits a full `𝒞`-basis of
`z`-free (logarithm-free) solutions in `ℛ(𝔽_p)` for all sufficiently large primes `p`, then for
every local exponent `ρ ∈ ℚ`, `L_ℚ` admits a logarithm-free formal power-series solution
`x^ρ ∑_{k ≥ 0} a_k x^k` with `a_0 = 1`. -/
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
  sorry

end FuchsArbitraryChar.Main
end
