# Fuchs' Theorem on Linear Differential Equations in Arbitrary Characteristic (`arXiv:2307.01712`)

A self-contained, pure-Mathlib **Lean 4 (`v4.35.0`)** formalization of:

> Florian Fürnsinn and Herwig Hauser,
> *Fuchs' theorem on linear differential equations in arbitrary characteristic*,
> [`arXiv:2307.01712`](https://arxiv.org/abs/2307.01712).

## Highlights

- **Pure Mathlib (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`)**: zero external dependencies beyond Mathlib4, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- **21 target theorems** declared in `Challenge.lean` (importing only pure, theorem-free definitions from `FuchsArbitraryChar.Defs`) and proved verbatim in `Solution.lean` with only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- Covers the entire paper end-to-end:
  1. **Perturbation Lemmas (`lem:pert`)**: both Banach-space (`perturbation_lemma_banach`) and graded formal (`perturbation_lemma_graded`) Neumann-series automorphisms.
  2. **Arbitrary-Characteristic Hasse Multiplicity (`lem:vanishingHasse`)**: `rootMultiplicity_eq_iff_hasseDeriv`.
  3. **Characteristic-Zero Theory (Section 2)**: formal Normal Form Theorem (`thm:nft0`(c)), formal Fuchs–Frobenius coset basis & full dimension (`thm:sol0`), apparent singularities (Section 2.2), and full analytic Wiener-norm Banach convergence over `ℂ` (`thm:nft0`(a)–(b) and convergent `thm:sol0`).
  4. **Euler–Primitive Closure `ℛ` and Field of Constants `𝒞` (Section 3.2)**: zero divisors in `ℛ` (Remark 3.2(i)), exact characterization of `𝒞 = {y | ∂ y = 0}` (`prop:const` part 1), and proof that `𝒞` is a field (`prop:const` part 2).
  5. **Positive-Characteristic Euler Theory (Section 3.3)**: exact nilpotency index `e(α) + 1` (`lem:order`) and complete `𝒞`-basis of Euler solutions (`prop:Euler`).
  6. **Positive-Characteristic Normal Form & Fuchs' Theorem (Sections 3.4–3.5)**: closure of the pyramid polynomial space `ℱ^ρ_L` (`lem:closed`), constructive right inverse `S` via the pyramid-defect invariant (`lem:surjectivity`), Normal Form Theorem (`thm:nft`), and Fuchs' Theorem in prime characteristic `p` (`thm:solp`).
  7. **Applications (Section 4)**: characteristic-`p` exponential function (`ex:ex`), prime-field exponent specialization (Section 4.2), Grothendieck's `p`-curvature conjecture implies Bézivin (`lem:BG`), and Honda's no-logarithms criterion from mod-`p` bases (`prop:nolog`(c)).

## Repository Layout

| Path | Role |
| :--- | :--- |
| `FuchsArbitraryChar/CoreDefs.lean` | Core shift-zero operators, indicial polynomial, Hasse derivatives, graded order predicates |
| `FuchsArbitraryChar/CharZeroDefs.lean` | Formal logarithmic series `LogSeries`, `PolyDegLT`, `CharZeroFSpace`, `applyOpOnF`, `applyOpPure` |
| `FuchsArbitraryChar/CharZeroAnalyticDefs.lean` | Wiener `ℓ¹` polynomial norm, `CharZeroBanachSpace`, `decodeBanach` |
| `FuchsArbitraryChar/CharPDefs.lean` | `ZField`, `EulerPrimClosure`, `epcDeriv`, `epcConstants`, `eVal`, `epcApplyOp`, `PyramidPoly`, `CharPFSpace`, `charPApplyOp`, `embedCharPFSpace` |
| `FuchsArbitraryChar/Defs.lean` | Umbrella module re-exporting all pure definitions |
| `FuchsArbitraryChar/Perturbation.lean` | Banach & graded Perturbation Lemmas (`lem:pert`) |
| `FuchsArbitraryChar/DiffOp.lean` | Indicial polynomial & Hasse derivative multiplicity theory (`lem:vanishingHasse`) |
| `FuchsArbitraryChar/CharZeroNormalForm.lean` | Formal char-0 Normal Form, Fuchs–Frobenius basis, apparent singularities |
| `FuchsArbitraryChar/CharZeroConvergent.lean` | Convergent char-0 Normal Form & analytic Fuchs–Frobenius over `ℂ` |
| `FuchsArbitraryChar/EulerPrimitiveClosure.lean` | Zero divisors in `ℛ`, `prop:const` (`𝒞` characterization & field proof) |
| `FuchsArbitraryChar/CharPEuler.lean` | `lem:order` & `prop:Euler` in positive characteristic |
| `FuchsArbitraryChar/CharPNormalForm.lean` | `lem:closed`, `lem:surjectivity`, `thm:nft`, and `thm:solp` (Fuchs' theorem in char `p`) |
| `FuchsArbitraryChar/Applications.lean` | `ex:ex`, Section 4.2 prime-field basis, `lem:BG`, `prop:nolog`(c) |
| `Challenge.lean` | Statement-only module declaring all 21 target theorems (imports only `FuchsArbitraryChar.Defs` + Mathlib) |
| `Solution.lean` | Proved solution module proving all 21 target theorems of `Challenge.lean` |
| `comparator.json` | Comparator specification (`challenge_module`, `solution_module`, 21 `theorem_names`, `permitted_axioms`) |
| `formalization.yaml` | Palomar v0.4 metadata and source-to-Lean alignment manifest |
| `replay.sh` | Reproducible static, build, and `#print axioms` verification script |

## Reproducing the Verification

```bash
chmod +x replay.sh
./replay.sh
```

## License

Apache License 2.0 — see [LICENSE](LICENSE) and [NOTICE](NOTICE).
