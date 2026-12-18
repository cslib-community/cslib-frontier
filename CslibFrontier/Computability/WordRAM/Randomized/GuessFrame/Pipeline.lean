/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Recovering an encoded entry from an installed guess frame

Suppose every assignment of the choice bits yields the encoded words of an entry.
The installed frame determines the entry, even when different choices produce the
same encoding. The proof reads the length and each word at the specified offset.
-/

public section

namespace Cslib.WordRAM

/-- A mixed frame containing an encoded entry fixes its length and every input word.
Consequently the entry depends only on the installed memory, even if several choices
give the same frame. -/
theorem GuessFrame.installed_spec {α : Type*} (enc : α ↪ List Bool) (r : ℕ)
    (pins : List GuessFrame.Pin) (m : ℕ → ℕ) (start : ℕ)
    (entry : (Fin (GuessFrame.choiceCount pins) → Fin 2) → α)
    (hwords : ∀ bits, GuessFrame.wordsOfPins pins (List.ofFn bits) m =
      (enc (entry bits)).map Bool.toNat) :
    let frame (bits : Fin (GuessFrame.choiceCount pins) → Fin 2) :=
      ScratchInput.installPrefix m
        ((Data.init (GuessFrame.wordsOfPins pins (List.ofFn bits) m) : Data r).mem)
        start (pins.length + 1)
    (∀ bits, (enc (entry bits)).length = pins.length) ∧
    (∀ bits j, j ≤ pins.length → frame bits (start + j) =
      (Data.init ((enc (entry bits)).map Bool.toNat) : Data r).mem j) ∧
    Function.FactorsThrough entry frame := by
  intro frame
  have hn (bits) : (enc (entry bits)).length = pins.length := by
    simpa only [GuessFrame.length_wordsOfPins, List.length_map] using
      (congrArg List.length (hwords bits)).symm
  have read (bits) (j : ℕ) (hj : j ≤ pins.length) : frame bits (start + j) =
      (Data.init ((enc (entry bits)).map Bool.toNat) : Data r).mem j := by
    dsimp only [frame]
    rw [ScratchInput.installPrefix_read (Nat.lt_succ_of_le hj), hwords]
  refine ⟨hn, read, ?_⟩
  intro a b heq
  apply enc.injective
  apply List.ext_getElem
  · rw [hn, hn]
  · intro j ha hb
    have h := congrFun heq (start + (j + 1))
    rw [read a (j + 1) (ha.trans_eq (hn a)), read b (j + 1) (hb.trans_eq (hn b)),
      Data.init_mem_succ, Data.init_mem_succ,
      ← List.getElem_eq_getD (h := by simpa only [List.length_map] using ha),
      ← List.getElem_eq_getD (h := by simpa only [List.length_map] using hb),
      List.getElem_map, List.getElem_map] at h
    exact Bool.toNat_inj.mp h

end Cslib.WordRAM

end
