/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.Alternation.Unambiguous

/-!
# Tests: unambiguous alternating polynomial time

Checked `module`-client witnesses for `Turing.MultiTapeATM.UnambiguousWithin` and
`Cslib.Complexity.UAP`:

* A one-step existential machine emitting its move decides `Set.univ` inside `UAP`, witnessing
  that the constrained machine model is inhabited and exposed to `module` clients.
* An existential root accepting immediately on one move still fails `UnambiguousWithin` when its
  other move leads to a universal node with two rejecting children, witnessing the global
  all-children condition.
* `compl_mem_UAP_iff`, `P_subset_UAP`, and `UAP_subset_AP` apply cleanly from a `module` client.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Alternation.Unambiguous

open Cslib.Complexity Turing
open Turing.MultiTapeTM (encBits PolyBounded)

/-- One-state existential machine that emits its move bit and halts. -/
private def emitMove : MultiTapeATM 0 Bool Unit where
  toPTM :=
    { initial := ()
      tr := fun _ _ _ _ b => .step ⟨0, Fin.elim0, some b, none⟩ Empty.elim Empty.elim }
  universal _ := false

private theorem next_emitMove (b : Bool) (input : List Bool) :
    (emitMove.next b (emitMove.toPTM.toNTM.initCfg input)).state = none ∧
      (emitMove.next b (emitMove.toPTM.toNTM.initCfg input)).output = [b] := by
  rw [MultiTapeATM.next_of_state _ (q := ()) rfl]
  exact ⟨rfl, rfl⟩

private theorem runsInTime_emitMove (input : List Bool) :
    emitMove.toPTM.toNTM.RunsInTime input 1 := by
  refine MultiTapeATM.runsInTime_iff_stepCoins.mpr fun coins hlen => ?_
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact (next_emitMove b input).1

/-- The two moves emit distinct answers, so there is exactly one accepting move. -/
private theorem univ_mem_UAP : (Set.univ : Set (List Bool)) ∈ UAP encBits := by
  refine ⟨_, PolyBounded.const 1, 0, Unit, inferInstance, emitMove, fun a => ?_, fun input => ?_⟩
  · refine ⟨runsInTime_emitMove a, iff_of_true trivial ?_⟩
    exact ⟨1, (emitMove.acceptsWithin_succ_of_existential (q := ()) rfl rfl).mpr
      ⟨true, (next_emitMove true a).1, (next_emitMove true a).2⟩⟩
  · refine ⟨?_, fun _ => trivial⟩
    rintro ⟨h, _⟩
    rw [MultiTapeATM.AcceptsWithin] at h
    have out := h.2
    rw [(next_emitMove false (encBits input)).2] at out
    cases out

/-- The existential root can accept immediately. Its other move leads to a universal node
with two rejecting children, which violates global unambiguity. -/
private def hiddenAmbiguity : MultiTapeATM 0 Bool Bool where
  toPTM :=
    { initial := false
      tr := fun q _ _ _ b =>
        if q then .step ⟨0, Fin.elim0, some false, none⟩ Empty.elim Empty.elim
        else if b then .step ⟨0, Fin.elim0, some true, none⟩ Empty.elim Empty.elim
        else .step ⟨0, Fin.elim0, none, some true⟩ Empty.elim Empty.elim }
  universal := id

example (input : List Bool) :
    hiddenAmbiguity.AcceptsWithin 2 (hiddenAmbiguity.toPTM.toNTM.initCfg input) ∧
    ¬ hiddenAmbiguity.UnambiguousWithin 2 (hiddenAmbiguity.toPTM.toNTM.initCfg input) := by
  let init := hiddenAmbiguity.toPTM.toNTM.initCfg input
  let bad := hiddenAmbiguity.next false init
  have hbad : bad.state = some true := by
    dsimp only [bad]
    rw [hiddenAmbiguity.next_of_state (q := false) rfl]
    rfl
  have good : (hiddenAmbiguity.next true init).state = none ∧
      (hiddenAmbiguity.next true init).output = [true] := by
    rw [hiddenAmbiguity.next_of_state (q := false) rfl]
    exact ⟨rfl, rfl⟩
  have rejects (b : Bool) : ¬ hiddenAmbiguity.AcceptsWithin 0 (hiddenAmbiguity.next b bad) := by
    rw [MultiTapeATM.AcceptsWithin, hiddenAmbiguity.next_of_state hbad]
    rintro ⟨_, hout⟩
    have oldOut : bad.output = [] := by
      dsimp only [bad]
      rw [hiddenAmbiguity.next_of_state (q := false) rfl]
      rfl
    change bad.output ++ [false] = [true] at hout
    rw [oldOut] at hout
    cases hout
  constructor
  · refine ⟨true, ?_⟩
    rw [MultiTapeATM.AcceptsWithin, good.1]
    exact good.2
  · intro h
    have child := h.2 false
    change hiddenAmbiguity.UnambiguousWithin 1 bad at child
    rw [MultiTapeATM.UnambiguousWithin, hbad] at child
    rcases child.1 with h | h
    · exact rejects false h
    · exact rejects true h

/-- Complement closure, `P ⊆ UAP`, and `UAP ⊆ AP` apply directly from a `module` client. -/
example : (∅ : Set (List Bool)) ∈ UAP encBits ∧ (∅ : Set (List Bool)) ∈ AP encBits :=
  let h : (∅ : Set (List Bool)) ∈ UAP encBits :=
    Set.compl_univ ▸ compl_mem_UAP_iff.mpr univ_mem_UAP
  ⟨h, UAP_subset_AP h⟩

example {α : Type} (enc : α ↪ List Bool) : (∅ : Set α) ∈ UAP enc :=
  P_subset_UAP empty_mem_P

end CslibFrontierTests.Alternation.Unambiguous
