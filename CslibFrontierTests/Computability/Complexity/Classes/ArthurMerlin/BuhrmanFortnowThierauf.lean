/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf

/-!
# Client tests for `MAEXP ⊄ P/poly` (Buhrman–Fortnow–Thierauf 1998)

Exercises the public surface of
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf` from a strict
`module` client:

* Non-vacuity and concrete separation witnesses: `∅` lies in both `MAEXP encBits` and
  `PPolyOn encBits`, while `not_MAEXP_subset_PPolyOn` separates `MAEXP encBits ≠ PPolyOn encBits`.
* Concrete fixed-polynomial escape witness at `c = 10`, `k = 3` from
  `exists_mem_MAEXP_notMem_SIZE_poly`, paired with `L ∉ PPoly`.
* Encoding boundary witness: on the empty instance type `Empty`, `MAEXP enc ⊆ PPolyOn enc` holds
  trivially, showing `encBits` (infinite instance domain) is essential.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Non-vacuity on both sides plus separation: `∅` is in both `MAEXP encBits` and
`PPolyOn encBits`, yet `MAEXP encBits ≠ PPolyOn encBits`. -/
example :
    (∅ : Set (List Bool)) ∈ MAEXP encBits ∧
    (∅ : Set (List Bool)) ∈ PPolyOn encBits ∧
    MAEXP encBits ≠ PPolyOn encBits := by
  refine ⟨EXP_subset_MAEXP (P_subset_EXP empty_mem_P),
    mem_PPolyOn_encBits_iff.mpr PPoly.zero_mem, ?_⟩
  intro heq
  exact not_MAEXP_subset_PPolyOn heq.subset

/-- Concrete fixed-polynomial circuit escape witness (`c = 10`, `k = 3`) and `L ∉ PPoly`. -/
example :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ MAEXP encBits ∧
      L ∉ SIZE (fun n => 10 * (n + 1) ^ 3) ∧
      L ∉ PPoly := by
  obtain ⟨L, hMA, hSIZE⟩ := exists_mem_MAEXP_notMem_SIZE_poly
  refine ⟨L, hMA, hSIZE 10 3, fun hP => ?_⟩
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hP
  exact hSIZE c c hc

/-- Encoding boundary witness: on `Empty`, every problem is in `PPolyOn`, so `MAEXP enc ⊆ PPolyOn
enc` holds trivially (explaining why `not_MAEXP_subset_PPolyOn` is stated for `encBits`). -/
example :
    let encEmpty : Empty ↪ List Bool := ⟨Empty.elim, fun a => a.elim⟩
    MAEXP encEmpty ⊆ PPolyOn encEmpty := fun _ _ =>
  ⟨0, PPoly.zero_mem, fun a => a.elim⟩

end CslibFrontierTests.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf
