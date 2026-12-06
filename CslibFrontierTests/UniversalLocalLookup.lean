/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LocalLookup

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace CslibFrontierTests.UniversalLocalLookup

private def shortAction : Act := ⟨0, [], none, some 0⟩
private def laterAction : Act := ⟨1, [(some none, -1)], some 2, none⟩

private def description : Desc :=
  ⟨2, 0, [(key 0 none ![some 0, none], shortAction), (key 0 none ![some 0, none], laterAction)]⟩

private def start (s : ℕ) (left right : Option ℕ) : Cfg (s + 9 + 1) Bool Unit [true, false] :=
  ⟨none, 2,
    Fin.snoc (fun i => tapeOfList (Fin.append (fun _ : Fin s => [])
      ![eDesc description, encUnary 0, eSym none, eSym left, eSym right, [], [], [], []] i))
      (Function.update (fun _ => none) (-22) (some true)),
    Fin.snoc (fun _ => 0) (-22), [false]⟩

private def finish (s : ℕ) (left right : Option ℕ) (result : Option Act)
    (instruction : Option TapeAct) : Cfg (s + 9 + 1) Bool Unit [true, false] :=
  let c := start s left right
  let tapes := Function.update
    (Function.update c.workTapes (Fin.natAdd s (5 : Fin 9)).castSucc
      (tapeOfList (encOption eAct result))) (Fin.natAdd s (6 : Fin 9)).castSucc
      (tapeOfList (encOption eTA instruction))
  { c with workTapes := tapes }

-- Both queries use the same controller and preserve the parked head at a negative address.
-- The first row wins among duplicates. Its absent work instruction defaults to no-write/stay.
-- Swapping the two sampled work symbols yields a genuine miss.
example : ∃ (s : ℕ) (State : Type) (tm : MultiTapeTM (s + 9 + 1) Bool State) (C : ℕ),
    let time := C * (descLen description + 1) ^ 3
    let space := C * (descLen description + 1)
    RunsBetween tm (start s (some 0) none)
      (finish s (some 0) none (some shortAction) (some (none, 0))) time space ∧
    RunsBetween tm (start s none (some 0)) (finish s none (some 0) none none) time space := by
  obtain ⟨s, h⟩ := LocalLookup.exists_lookup
  obtain ⟨State, _, tm, C, htm⟩ := h (Fin.castSuccEmb (n := s + 9))
  have hwords (left right : Option ℕ) (i : Fin (s + 9)) :
      (start s left right).workTapes i.castSucc =
        tapeOfList (Fin.append (fun _ : Fin s => [])
          ![eDesc description, encUnary 0, eSym none, eSym left, eSym right,
            [], [], [], []] i) := by
    simp only [start, Fin.snoc_castSucc]
  have hpos (left right : Option ℕ) (i : Fin (s + 9)) :
      (start s left right).workTapePos i.castSucc = 0 := by
    simp only [start, Fin.snoc_castSucc]
  have hhit := htm description 0 none (some 0) none (start s (some 0) none)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (hwords _ _) (hpos _ _)
  have hmiss := htm description 0 none none (some 0) (start s none (some 0))
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (hwords _ _) (hpos _ _)
  have hitEq : lookupAction (description, key 0 none ![some 0, none]) = some shortAction := rfl
  have missEq : lookupAction (description, key 0 none ![none, some 0]) = none := rfl
  rw [hitEq] at hhit
  rw [missEq] at hmiss
  exact ⟨s, State, tm, C, hhit, hmiss⟩

example :
    lookupAction (description,
      key 0 ((some 1000000).map (min (descLen description + 1))) ![some 0, none]) = none :=
  (lookupAction_clip description 0 (some 1000000) [some 0, none]).trans rfl

end CslibFrontierTests.UniversalLocalLookup
