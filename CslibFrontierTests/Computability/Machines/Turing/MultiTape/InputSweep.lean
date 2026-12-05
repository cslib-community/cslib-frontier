/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.Turing.MultiTape.InputSweep
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Tests for machines that sweep their input

A module client of `CslibFrontier.Computability.Machines.Turing.MultiTape.InputSweep`: the machine
with no work tapes that moves right while it reads a symbol and halts on the first blank sweeps its
input, and the empty language, which is in nondeterministic polynomial time, is decided by a
sweeping machine, which therefore accepts no word.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InputSweep

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-- The machine with no work tapes that moves right while it reads a symbol and halts on a blank. -/
def reader : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ s _ a := a = ⟨.pos, Fin.elim0, none, if s.isSome then some () else none⟩

example : reader.SweepsInput := by
  rintro q s w a rfl
  refine ⟨rfl, fun h => ?_⟩
  cases s <;> simp_all

/-- The empty language is decided by a sweeping machine, which accepts no word. -/
example : ∃ (k : ℕ) (State : Type) (ntm : MultiTapeNTM k Bool State),
    ntm.SweepsInput ∧ ∀ x, ¬ ntm.Accepts x := by
  obtain ⟨d, c₁, c₂, h⟩ :=
    mem_NP_iff_exists_mem_NTIME.1 (P_subset_NP (empty_mem_P (enc := encBits)))
  obtain ⟨k, State, -, ntm, hs, hdec⟩ := h.exists_sweepsInput
  exact ⟨k, State, ntm, hs, fun x hx => (hdec x).2.2 hx⟩

end CslibFrontierTests.InputSweep
