/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant

/-!
# Tests for writing the quasilinear formula in quasilinear time

A module client of `CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime`:
the empty language is decided in constant time, so it is in nondeterministic linear time and reduces
to `ThreeSAT` within quasilinear time by a map whose formulas are never satisfiable.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.GenerationTime

open Cslib Cslib.Complexity Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL
  Turing.MultiTapeTM

/-- The empty language is in nondeterministic linear time. -/
theorem empty_mem_NTIME_id : (∅ : Set (List Bool)) ∈ NTIME encBits fun n => n := by
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const (encIn := encBits) (encOut := encBool) false
  exact DTIME_subset_NTIME ⟨0, c, fun _ => 0, decidableInTimeAndSpace_iff.mpr
    ⟨_, hc.mono (fun _ => by simp) fun _ => le_rfl, fun _ => by simp⟩⟩

example : ∃ (c d : ℕ) (f : List Bool → CNF ℕ),
    ComputableInO f encBits encCNF (fun x => (x.length + 2) * Nat.log 2 (x.length + 2) ^ d)
      (fun x => (x.length + 2) * Nat.log 2 (x.length + 2) ^ d) ∧
    ∀ x : List Bool, f x ∉ ThreeSAT ∧
      (f x).length ≤ c * (x.length + 2) * Nat.log 2 (x.length + 2) ^ 3 := by
  obtain ⟨c, d, f, hf, h⟩ := exists_cnf_quasilinear_of_mem_NTIME_id empty_mem_NTIME_id
  refine ⟨c, d, f, hf, fun x => ?_⟩
  obtain ⟨hmem, hsize, -⟩ := h x
  exact ⟨fun hs => hmem.2 hs, hsize⟩

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.GenerationTime
