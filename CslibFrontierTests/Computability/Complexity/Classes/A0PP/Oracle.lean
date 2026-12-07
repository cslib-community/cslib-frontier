/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle`

Strict `module` tests exercising `A0PPWithOracle`, its oracle-membership witness, the embedding
`A0PP ⊆ A0PP^A`, the inclusion `A0PP^A ⊆ PP^A`, collapse for oracles in `P`, and the `PSPACE`
upper bound for oracles in `PSPACE`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.A0PP.Oracle

open Cslib.Complexity _root_.Turing.MultiTapeTM

open Classical in
/-- Every oracle belongs to `A0PPWithOracle` (and hence `PPWithOracle`) relative to itself via
the indicator `0`/`2` and constant threshold `1`, and collapsing `∅` places `∅ ∈ A0PP`. -/
example (A : Set (List Bool)) :
    A ∈ A0PPWithOracle A encBits ∧
      A ∈ PPWithOracle A encBits ∧
      (∅ : Set (List Bool)) ∈ A0PP encBits := by
  have hself (B : Set (List Bool)) : B ∈ A0PPWithOracle B encBits := by
    let g : List Bool → ℤ := fun w => if decide (w ∈ B) then 2 else 0
    have hg_pt : ComputableInPolyTimeWithOracle B g encBits encIntBin :=
      (computableInPolyTimeWithOracle_mem B).map
        (g := fun b : Bool => if b then (2 : ℤ) else 0) (by fun_prop)
    refine ⟨g, mem_GapPWithOracle_of_polyTime hg_pt, fun _ => 1,
      (ComputableInPolyTime.const (1 : ℤ)).computableInPolyTimeWithOracle B, fun w => ?_⟩
    by_cases hw : w ∈ B <;> simp [g, hw]
  refine ⟨hself A, A0PPWithOracle_subset_PPWithOracle A encBits (hself A), ?_⟩
  rw [← A0PPWithOracle_eq_A0PP empty_mem_P encBits]
  exact hself ∅

/-- `A0PP_subset_A0PPWithOracle` lifts an ordinary `A0PP` language (`∅`) to every oracle. -/
example (A : Set (List Bool)) : (∅ : Set (List Bool)) ∈ A0PPWithOracle A encBits := by
  refine A0PP_subset_A0PPWithOracle A encBits ?_
  exact ⟨0, ⟨0, SharpP.zero_mem, 0, SharpP.zero_mem, fun _ => by simp⟩,
    fun _ => 1, .const (1 : ℤ), fun _ => by simp⟩

/-- A nonempty oracle in `P` collapses `A0PPWithOracle` to `A0PP`. -/
example : A0PPWithOracle {w : List Bool | w.isEmpty = true} encBits = A0PP encBits := by
  apply A0PPWithOracle_eq_A0PP
  exact ⟨List.isEmpty, by fun_prop, fun _ => Iff.rfl⟩

/-- `A0PPWithOracle_subset_PSPACE` places every language in `A0PP^A` into `PSPACE` for `A ∈ P`. -/
example {A L : Set (List Bool)} (hA : A ∈ P encBits) (hL : L ∈ A0PPWithOracle A encBits) :
    L ∈ PSPACE encBits :=
  A0PPWithOracle_subset_PSPACE (P_subset_PSPACE hA) encBits hL

/-- Boundary check on `A0PPWithOracle`: every `L ∈ A0PPWithOracle A encBits` has an `FP^A`
threshold `T` that is strictly positive on every nonmember `w ∉ L`. -/
example {A L : Set (List Bool)} (hL : L ∈ A0PPWithOracle A encBits) :
    ∃ T : List Bool → ℤ, ComputableInPolyTimeWithOracle A T encBits encIntBin ∧
      ∀ w, w ∉ L → 0 < T w := by
  obtain ⟨g, -, T, hT, h⟩ := hL
  refine ⟨T, hT, fun w hw => ?_⟩
  obtain ⟨hg, ht⟩ := (h w).2 hw
  omega

end CslibFrontierTests.Computability.Complexity.Classes.A0PP.Oracle
