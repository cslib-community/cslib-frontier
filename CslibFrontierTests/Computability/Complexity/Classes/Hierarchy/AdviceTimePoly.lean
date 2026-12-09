/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTimePoly

/-!
# Tests for the polynomial-time `i.o.` separation with `n + c log n` advice

Strict `module`, ordinary-`import` client checks for
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTimePoly`:

* concrete specializations of `DTIME_poly_not_subset_infinitelyOften_DTIMEWithAdvice_log` for
  `d = 1, c = 0` (exact `n` advice) and `d = 1, c = 1` (`n + ⌊log₂(n + 2)⌋` advice);
* extraction of an explicit separating language witness at `d = 2, c = 2`;
* derivation of the ordinary (non-`i.o.`) separation against `DTIMEWithAdvice`.
-/

public section

namespace CslibFrontierTests.AdviceTimePoly

open Cslib.Complexity Filter Turing.MultiTapeTM

/-- Concrete `d = 1, c = 0` specialization: `DTIME[(n + 1)^2]` is not contained in
`i.o.-DTIME[n + 1] / n`. -/
theorem not_DTIME_sq_subset_io_DTIMEWithAdvice_linear :
    ¬ DTIME encBits (fun n => (n + 1) ^ 2) ⊆
      InfinitelyOften encBits (DTIMEWithAdvice (fun n => n + 1) (fun n => n)) := by
  simpa only [pow_one, zero_mul, add_zero] using
    DTIME_poly_not_subset_infinitelyOften_DTIMEWithAdvice_log 1 0 le_rfl

/-- Concrete `d = 1, c = 1` specialization: `DTIME[(n + 1)^3]` is not contained in
`i.o.-DTIME[n + 1] / (n + ⌊log₂(n + 2)⌋)`. -/
theorem not_DTIME_cube_subset_io_DTIMEWithAdvice_log :
    ¬ DTIME encBits (fun n => (n + 1) ^ 3) ⊆
      InfinitelyOften encBits
        (DTIMEWithAdvice (fun n => n + 1) (fun n => n + Nat.log 2 (n + 2))) := by
  simpa only [pow_one, one_mul] using
    DTIME_poly_not_subset_infinitelyOften_DTIMEWithAdvice_log 1 1 le_rfl

/-- Explicit separating language witness at `d = 2, c = 2`. -/
theorem exists_sep_DTIME_pow5_notMem_io_DTIMEWithAdvice_sq :
    ∃ L : Set (List Bool),
      L ∈ DTIME encBits (fun n => (n + 1) ^ 5) ∧
      L ∉ InfinitelyOften encBits
        (DTIMEWithAdvice (fun n => (n + 1) ^ 2) (fun n => n + 2 * Nat.log 2 (n + 2))) :=
  Set.not_subset.mp (DTIME_poly_not_subset_infinitelyOften_DTIMEWithAdvice_log 2 2 (by decide))

/-- Every bit-language class embeds into its slice-inhabited `InfinitelyOften` closure, so the
`i.o.` separation implies ordinary non-containment `DTIME[(n + 1)^3] ⊄ DTIME[n + 1] / (n + log)`. -/
theorem not_DTIME_cube_subset_DTIMEWithAdvice_log :
    ¬ DTIME encBits (fun n => (n + 1) ^ 3) ⊆
      DTIMEWithAdvice (fun n => n + 1) (fun n => n + Nat.log 2 (n + 2)) := by
  intro hsub
  apply not_DTIME_cube_subset_io_DTIMEWithAdvice_log
  intro L hL
  refine ⟨L, hsub hL, Filter.Frequently.of_forall fun n => ?_⟩
  exact ⟨⟨List.replicate n false, by simp only [encBits_apply, List.length_replicate]⟩,
    fun _ _ => Iff.rfl⟩

end CslibFrontierTests.AdviceTimePoly
