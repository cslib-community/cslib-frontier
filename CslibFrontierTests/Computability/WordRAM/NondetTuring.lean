/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.NondetTuring
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.ListOutput

/-!
# Tests for `CslibFrontier.Computability.WordRAM.NondetTuring`

Exercises `prefilterFrames`, `verifyAdditiveExec`, `verifyAdditiveExecList`, completeness,
soundness, single-valuedness, and the `RAMTIME .additive ⊆ NTIME ∩ coNTIME` simulation theorem.
-/

public section

namespace CslibFrontierTests.Computability.WordRAM.NondetTuring

open Cslib.WordRAM Cslib.Complexity

/-- Simple additive program returning constant `3` in `2` instructions. -/
@[expose] def constHaltProg : Program .additive 1 := [.op (.const 0 3), .halt 0]

/-- `constHaltProg` executes on empty input to output `3` in `2` steps at width `4`. -/
theorem constHaltProg_executes : Executes 4 constHaltProg (.init []) 3 2 :=
  Executes.head
    (show Next 4 constHaltProg (.init [])
      ⟨1, ⟨Function.update (fun _ => 0) 0 3, (Data.init [] : Data 1).mem⟩⟩ by
      simp [Next, Cslib.WordRAM.step, constHaltProg, State.init, Data.init, Op.eval, Data.put,
        Data.set, fits_iff])
    (Executes.halt rfl)

example :
    ∃ cert : List Bool,
      cert.length = additiveCertLen constHaltProg.length 1 4 2 ∧
        verifyAdditiveExec constHaltProg ⟨4, [], 3, 2⟩ cert = true :=
  verifyAdditiveExec_complete (q := ⟨4, [], 3, 2⟩) ⟨by decide, fun _ h => by simp at h⟩
    le_rfl constHaltProg_executes le_rfl

example (cert : List Bool) :
    verifyAdditiveExec constHaltProg ⟨4, [], 5, 2⟩ cert = false := by
  by_contra h
  have htrue : verifyAdditiveExec constHaltProg ⟨4, [], 5, 2⟩ cert = true := by
    cases hb : verifyAdditiveExec constHaltProg ⟨4, [], 5, 2⟩ cert <;> simp_all
  obtain ⟨cert', _, hok⟩ := verifyAdditiveExec_complete (q := ⟨4, [], 3, 2⟩)
    ⟨by decide, fun _ h => by simp at h⟩ le_rfl constHaltProg_executes le_rfl
  exact absurd (verifyAdditiveExec_unique hok htrue) (by decide)

/-- Minimal list-output additive program echoing its input list via address `0`. -/
@[expose] def echoListProg : Program .additive 1 := [.halt 0]

example :
    ∃ cert : List Bool,
      cert.length = additiveCertLen echoListProg.length 1 4 1 ∧
        verifyAdditiveExecList echoListProg ⟨4, [1, 2], [1, 2], 1⟩ cert = true := by
  have hfit : InputFits 4 [1, 2] := by
    refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  have hexec : ExecutesList 4 echoListProg (.init [1, 2]) [1, 2] 1 :=
    ⟨.init [1, 2], 0, 0, .refl _, rfl, outputList_init [1, 2], by decide, rfl⟩
  exact verifyAdditiveExecList_complete (q := ⟨4, [1, 2], [1, 2], 1⟩) hfit le_rfl hexec le_rfl

example : prefilterFrames 1 1 [true, true] = false := rfl

private theorem univ_mem_RAMTIME_const_one :
    (Set.univ : Set (List Bool)) ∈
      RAMTIME .additive (Function.Embedding.refl (List Bool)) (fun _ => 1) := by
  refine ⟨1, 1, Nat.zero_lt_one, 1, [.op (.const 0 1), .halt 0], fun a w hw _ => ?_,
    fun a => InputFits.exists_width _ _⟩
  have h1 : Fits w 1 := by
    rw [fits_iff]
    have hlog : 1 ≤ w := le_trans (by simp [logWidth]) hw
    exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hlog)
  refine ⟨1, 2, Executes.head
    (show Next w [.op (.const 0 1), .halt 0] (.init (a.map Bool.toNat))
      ⟨1, ⟨Function.update (fun _ => 0) 0 1, (Data.init (a.map Bool.toNat) : Data 1).mem⟩⟩ by
      simp [Next, Cslib.WordRAM.step, State.init, Data.init, Op.eval, Data.put, Data.set, h1])
    (Executes.halt rfl), le_rfl, le_rfl, by simp⟩

example :
    ∃ d, (Set.univ : Set (List Bool)) ∈
        NTIME (Function.Embedding.refl (List Bool))
          (fun n => (n + 1 + 1) * (Nat.size (n + 1 + 1) + 1) ^ d) ∧
      (Set.univ : Set (List Bool))ᶜ ∈
        NTIME (Function.Embedding.refl (List Bool))
          (fun n => (n + 1 + 1) * (Nat.size (n + 1 + 1) + 1) ^ d) :=
  mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive (timeConstructible_const 1)
    univ_mem_RAMTIME_const_one

end CslibFrontierTests.Computability.WordRAM.NondetTuring
