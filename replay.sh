#!/usr/bin/env bash
# Verification script for Magicalliuning/fuchs-theorem-arbitrary-char-lean (Lean 4.35.0 pure Mathlib)
set -euo pipefail

export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== 1. Toolchain, module-header & static audit ==="
lean --version
for f in FuchsArbitraryChar/*.lean FuchsArbitraryChar.lean Challenge.lean Solution.lean; do
  if [ "$(head -n 1 "$f")" != "module" ]; then
    echo "FAIL: $f does not start with 'module' on line 1"
    exit 1
  fi
done
for f in FuchsArbitraryChar/*.lean FuchsArbitraryChar.lean Solution.lean; do
  if grep -nE '^\s*axiom\b|\b(sorry|admit|native_decide)\b' "$f"; then
    echo "FAIL: forbidden token found in $f"
    exit 1
  fi
done
echo "Static audit passed: all files start with 'module', 0 sorry, 0 admit, 0 native_decide, 0 custom axiom."

echo "=== 2. Build pure-Mathlib library, Challenge & Solution ==="
lake build FuchsArbitraryChar Challenge Solution

echo "=== 3. Axiom audit ==="
OUT=$(lake env lean --stdin <<'EOF' 2>&1
import Solution
#print axioms FuchsArbitraryChar.Main.perturbation_lemma_banach
#print axioms FuchsArbitraryChar.Main.perturbation_lemma_graded
#print axioms FuchsArbitraryChar.Main.rootMultiplicity_eq_iff_hasseDeriv
#print axioms FuchsArbitraryChar.Main.normal_form_theorem_charZero_formal
#print axioms FuchsArbitraryChar.Main.fuchs_frobenius_coset_basis_charZero
#print axioms FuchsArbitraryChar.Main.fuchs_frobenius_full_dimension_charZero
#print axioms FuchsArbitraryChar.Main.apparent_singularities_charZero_formal
#print axioms FuchsArbitraryChar.Main.convergent_normal_form_charZero
#print axioms FuchsArbitraryChar.Main.fuchs_frobenius_solutions_convergent_charZero
#print axioms FuchsArbitraryChar.Main.eulerPrimClosure_not_isDomain
#print axioms FuchsArbitraryChar.Main.mem_epcConstants_iff
#print axioms FuchsArbitraryChar.Main.isField_epcConstants
#print axioms FuchsArbitraryChar.Main.zEulerDeriv_iterate_zMonom_order
#print axioms FuchsArbitraryChar.Main.euler_solutions_charP
#print axioms FuchsArbitraryChar.Main.epcApplyOp_embedCharPFSpace
#print axioms FuchsArbitraryChar.Main.normal_form_theorem_charP
#print axioms FuchsArbitraryChar.Main.fuchs_theorem_charP
#print axioms FuchsArbitraryChar.Main.expCharP_exists
#print axioms FuchsArbitraryChar.Main.fuchs_theorem_charP_prime_field
#print axioms FuchsArbitraryChar.Main.grothendieck_p_curvature_implies_bezivin
#print axioms FuchsArbitraryChar.Main.honda_no_logarithms_of_mod_p_bases
EOF
)
echo "$OUT"
if echo "$OUT" | grep -qE 'sorryAx|error:'; then
  echo "FAIL: unexpected axiom or error in axiom audit"
  exit 1
fi
echo "ALL CHECKS PASSED."
