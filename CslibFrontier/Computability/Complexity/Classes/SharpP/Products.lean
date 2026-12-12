/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products

/-!
# Uniform indexed sums and products of counting functions

A jointly uniform family on an encoded instance and a unary index admits sums and products over a
polynomial-time unary range. Each theorem specializes the relativized closure in
`CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products` to the empty oracle.

## Main results

* `SharpP.prod_range_mem`: uniform indexed products preserve `#P`.
* `GapP.prod_range_mem`: uniform indexed products preserve `GapP`.
* `SharpP.sum_range_mem`: uniform indexed sums preserve `#P`.
* `GapP.sum_range_mem`: uniform indexed sums preserve `GapP`.

## References

* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994].
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Finset

variable {α : Type} {enc : α ↪ List Bool}

/-- A jointly uniform `#P` family on an instance and unary index may be multiplied over a
polynomial-time unary range. -/
theorem SharpP.prod_range_mem {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpP (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∏ i ∈ range (r a), f (a, i)) ∈ SharpP enc := by
  rw [← SharpPWithOracle_eq_SharpP (A := ∅) empty_mem_P enc]
  exact SharpPWithOracle.prod_range_mem
    (SharpP_subset_SharpPWithOracle ∅ (encProd enc encUnary) hf) hr

/-- A jointly uniform `GapP` family on an instance and unary index may be multiplied over a
polynomial-time unary range. -/
theorem GapP.prod_range_mem {g : α × ℕ → ℤ} {r : α → ℕ}
    (hg : g ∈ GapP (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∏ i ∈ range (r a), g (a, i)) ∈ GapP enc := by
  rw [← GapPWithOracle_eq_GapP (A := ∅) empty_mem_P enc]
  exact GapPWithOracle.prod_range_mem
    (GapP_subset_GapPWithOracle ∅ (encProd enc encUnary) hg) hr

/-- A jointly uniform `#P` family on an instance and unary index may be summed over a
polynomial-time unary range. -/
theorem SharpP.sum_range_mem {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpP (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ range (r a), f (a, i)) ∈ SharpP enc := by
  rw [← SharpPWithOracle_eq_SharpP (A := ∅) empty_mem_P enc]
  exact SharpPWithOracle.sum_range_mem
    (SharpP_subset_SharpPWithOracle ∅ (encProd enc encUnary) hf) hr

/-- A jointly uniform `GapP` family on an instance and unary index may be summed over a
polynomial-time unary range. -/
theorem GapP.sum_range_mem {g : α × ℕ → ℤ} {r : α → ℕ}
    (hg : g ∈ GapP (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ range (r a), g (a, i)) ∈ GapP enc := by
  rw [← GapPWithOracle_eq_GapP (A := ∅) empty_mem_P enc]
  exact GapPWithOracle.sum_range_mem
    (GapP_subset_GapPWithOracle ∅ (encProd enc encUnary) hg) hr

end Cslib.Complexity
