/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.HermiteAndSmith
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.PIDModules
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.WeyrNullity
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.JordanCanonicalForm
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.JordanChevalley

/-!
# Hermite Normal Form, PID Module Structure, Jordan Canonical Form, and Jordan–Chevalley Theory

Umbrella module re-exporting strictly zero-`Real` and zero-`Complex` canonical lattice, PID module,
and linear operator structure theory organized into five cohesive submodules under
`CslibFrontier/Foundations/LinearAlgebra/HermiteNormalForm/`:

## Main results

- `hermite_normal_form_int_existsUnique`, `isIntHermiteRowForm_eq_iff_rowSpan_eq`,
  `smith_normal_form_pid`: C. Hermite's (1851) strictly unique integer row-echelon normal form
  and non-Euclidean PID Smith normal form via Noetherian ascending-chain stabilization and
  `SL_2(R)` Bézout rotations (in `HermiteAndSmith`).
- `pid_fg_module_invariant_factors_exists`, `pid_fg_module_invariant_factors_unique`,
  `pid_fg_module_primary_decomposition_exists`, `pid_fg_module_primary_decomposition_unique`:
  existence and strict uniqueness of finitely generated PID module decompositions in both
  invariant-factor and primary elementary-divisor forms (in `PIDModules`).
- `matrixListBlockDiag`, `jordanBlockMatrix`, `jordanCanonicalMatrix`,
  `weyr_genEigenspace_finrank`, `jordan_block_count_eq_second_diff`: block-diagonal Jordan
  algebra and E. Weyr's (1885) generalized-eigenspace dimension and second-difference multiplicity
  formulas directly on Mathlib's `Module.End.genEigenspace` (in `WeyrNullity`).
- `exists_jordan_canonical_form_iff`, `jordan_canonical_form_existsUnique`,
  `jordan_canonical_form_algClosed`: C. Jordan's (1870) canonical form existence criterion, strict
  multiset uniqueness, and algebraically closed corollary in all characteristics via Mathlib's
  `IsConj` (in `JordanCanonicalForm`).
- `isGLDiagonalizable_iff_splits_squarefree_minpoly`, `jordan_chevalley_exists_poly`,
  `jordan_chevalley_existsUnique`: split-squarefree minimal-polynomial diagonalizability and
  C. Chevalley's (1951) all-characteristic additive polynomial Jordan–Chevalley decomposition
  `A = S + N` (`N ^ n = 0`, `P(0) = Q(0) = 0`), complementing Mathlib's
  `Module.End.exists_isNilpotent_isSemisimple` (in `JordanChevalley`).

## Implementation notes

- All five submodules share the namespace `Cslib.LinearAlgebra.HermitePIDAndJordanChevalley`, so
  importing this umbrella module provides the complete API surface under its original names while
  allowing downstream files to import only the narrower submodule they need.
-/

public section

assert_not_exists Real
assert_not_exists Complex
