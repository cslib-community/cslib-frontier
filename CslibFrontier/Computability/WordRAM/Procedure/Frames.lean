/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordStack

/-!
# Calling convention for recursive Word-RAM procedures

The client registers occupy the low bank. Eight more registers implement the dispatcher and
a register-top stack. A frame consists of one return label followed by the selected live
registers. Calls write into the first unused frame, so even the initial stack may contain
arbitrary memory. Returns restore only the selected registers and pass results back in all others.

## Main definitions

* `Frame` holds a return label and saved registers. `StackRep` locates the active frames in RAM.
* `pushFrame` and `popFrame` implement the two stack operations.

## Main results

* `pushFrame_exec` and `popFrame_exec` give the exact native costs and specify the registers
  and memory after each operation.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {r k w : ℕ}

/-- Address a client register in the callee or caller. -/
abbrev userReg (i : Fin r) : Fin (r + 8) := i.castAdd 8

/-- Client registers are disjoint from the dispatcher's scratch bank. -/
@[simp] theorem userReg_ne_control (i : Fin r) (d : Fin 8) : userReg i ≠ Fin.natAdd r d := by
  intro eq
  have h : i.val = r + d.val := congrArg Fin.val eq
  lia

/-- The address of the first frame. -/
abbrev baseReg : Fin (r + 8) := Fin.natAdd r 0
/-- Number of suspended callers. -/
abbrev topReg : Fin (r + 8) := Fin.natAdd r 1
/-- Scratch address for frame copies. -/
abbrev cursorReg : Fin (r + 8) := Fin.natAdd r 2
/-- Frame width in words. -/
abbrev widthReg : Fin (r + 8) := Fin.natAdd r 3
/-- Unit increment for frame copies. -/
abbrev oneReg : Fin (r + 8) := Fin.natAdd r 4
/-- Zero used by the dispatcher. -/
abbrev zeroReg : Fin (r + 8) := Fin.natAdd r 5
/-- Current block label. -/
abbrev phaseReg : Fin (r + 8) := Fin.natAdd r 6
/-- Scratch register for comparing block labels. -/
abbrev testReg : Fin (r + 8) := Fin.natAdd r 7

/-- A suspended call. Only its continuation and its chosen live words occupy stack space. -/
structure Frame (k : ℕ) where
  /-- Continuation label. -/
  label : ℕ
  /-- Values of the saved client registers, in calling-convention order. -/
  locals : Fin k → ℕ

/-- Physical layout, with the return label in word zero and the live locals after it. -/
@[expose] def frameSpec (k : ℕ) : RecordSpec (Frame k) (k + 1) where
  toWords f := Fin.cons f.label f.locals

/-- Runtime stack representation, including the register constants used to address frames. -/
structure StackRep (base : ℕ) (frames : List (Frame k)) (x : Data (r + 8)) : Prop where
  /-- First frame begins at the supplied address. -/
  base_eq : x.regs baseReg = base
  /-- Count in the stack register. -/
  top_eq : x.regs topReg = frames.length
  /-- Number of words in a frame. -/
  width_eq : x.regs widthReg = k + 1
  /-- Increment constant. -/
  one_eq : x.regs oneReg = 1
  /-- Zero constant. -/
  zero_eq : x.regs zeroReg = 0
  /-- Saved values are present in LIFO order. -/
  holds : WordStack.Holds (frameSpec k) base frames x.mem

/-- Register bank written to and read from a frame. -/
abbrev frameFields (saved : Fin k ↪ Fin r) : Fin (k + 1) → Fin (r + 8) :=
  Fin.cons phaseReg (userReg ∘ saved)

/-- Spill the return label and the chosen live words, in that order. -/
@[expose] def pushFrame (saved : Fin k ↪ Fin r) (label : ℕ) : Code .standard (r + 8) :=
  .seq (.op (.const phaseReg label))
    (WordStack.push baseReg topReg cursorReg widthReg oneReg (frameFields saved))

/-- Restore the continuation label and the caller's saved registers. -/
@[expose] def popFrame (saved : Fin k ↪ Fin r) : Code .standard (r + 8) :=
  WordStack.pop baseReg topReg cursorReg widthReg oneReg (frameFields saved)

private theorem fields_injective (saved : Fin k ↪ Fin r) :
    Function.Injective (frameFields saved) := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨i, hi⟩
    exact userReg_ne_control _ _ hi
  · exact (Fin.castAdd_injective r 8).comp saved.injective

private theorem fields_ne (saved : Fin k ↪ Fin r) (d : Fin 8) (hd : d ≠ 6) (i : Fin (k + 1)) :
    frameFields saved i ≠ Fin.natAdd r d := by
  refine Fin.cases ?_ (fun j => userReg_ne_control (saved j) d) i
  exact fun h => hd (((Fin.natAddEmb r).injective h).symm)

/-- Execute one call spill in exactly two instructions per frame word plus three. The write
is the physical record write to the newly occupied slot. -/
theorem pushFrame_exec {base : ℕ} {frames : List (Frame k)} (saved : Fin k ↪ Fin r)
    (label : ℕ) (x : Data (r + 8)) (hs : StackRep base frames x)
    (hlabel : Fits w label) (hroom : Fits w (base + (frames.length + 1) * (k + 1))) :
    let f : Frame k := ⟨label, fun i => x.regs (userReg (saved i))⟩
    ∃ y, Exec w (pushFrame saved label) x y (2 * (k + 1) + 3) ∧
      StackRep base (f :: frames) y ∧ y.regs phaseReg = label ∧
      (∀ i, y.regs (userReg i) = x.regs (userReg i)) ∧
      y.mem = (frameSpec k).write (base + frames.length * (k + 1)) f x.mem := by
  dsimp only
  let f : Frame k := ⟨label, fun i => x.regs (userReg (saved i))⟩
  let a := x.set phaseReg label
  have ha : Exec (B := .standard) w (.op (.const phaseReg label)) x a 1 := .const hlabel
  have hregs (i : Fin (r + 8)) (hi : i ≠ phaseReg) : a.regs i = x.regs i :=
    Data.set_regs_of_ne hi label
  obtain ⟨y, hy, htop, hstack, hmem, _, hkeep⟩ :=
    WordStack.push_exec (cap := frames.length + 1) (frameSpec k) baseReg topReg cursorReg
      widthReg oneReg (frameFields saved) frames f a (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (fields_ne saved 2 (by decide))
      ((hregs _ (by simp [Fin.ext_iff])).trans hs.base_eq)
      ((hregs _ (by simp [Fin.ext_iff])).trans hs.top_eq)
      ((hregs _ (by simp [Fin.ext_iff])).trans hs.width_eq)
      ((hregs _ (by simp [Fin.ext_iff])).trans hs.one_eq)
      (fun i => by
        induction i using Fin.cases with
        | zero => exact Data.set_regs_self _ _ _
        | succ i =>
          apply hregs
          exact userReg_ne_control _ _)
      hs.holds (by lia) hroom
  have keep (d : Fin 8) (hc : d ≠ 2) (ht : d ≠ 1) :
      y.regs (Fin.natAdd r d) = a.regs (Fin.natAdd r d) :=
    hkeep _ (by simpa [WordStack.PushLocal, Fin.ext_iff] using And.intro hc ht)
  have same (d : Fin 8) (h : d ≠ 6) : a.regs (Fin.natAdd r d) = x.regs (Fin.natAdd r d) :=
    hregs _ (by simpa [Fin.ext_iff] using h)
  refine ⟨y, ?_, ⟨?_, htop, ?_, ?_, ?_, hstack⟩, ?_, ?_, hmem⟩
  · rw [show 2 * (k + 1) + 3 = 1 + (2 * (k + 1) + 2) by lia]
    exact ha.seq hy
  · rw [keep 0 (by decide) (by decide), same 0 (by decide), hs.base_eq]
  · rw [keep 3 (by decide) (by decide), same 3 (by decide), hs.width_eq]
  · rw [keep 4 (by decide) (by decide), same 4 (by decide), hs.one_eq]
  · rw [keep 5 (by decide) (by decide), same 5 (by decide), hs.zero_eq]
  · exact (keep 6 (by decide) (by decide)).trans (Data.set_regs_self _ _ _)
  · intro i
    exact (hkeep _ (by simp [WordStack.PushLocal])).trans
      (hregs _ (userReg_ne_control i 6))

/-- Execute one return restore in exactly two instructions per frame word plus two. Memory and
each caller-visible register outside the saved set keep their callee-exit value. -/
theorem popFrame_exec {base : ℕ} {frame : Frame k} {frames : List (Frame k)}
    (saved : Fin k ↪ Fin r) (x : Data (r + 8)) (hs : StackRep base (frame :: frames) x)
    (hroom : Fits w (base + (frames.length + 1) * (k + 1))) :
    ∃ y, Exec w (popFrame saved) x y (2 * (k + 1) + 2) ∧ StackRep base frames y ∧
      y.regs phaseReg = frame.label ∧ (∀ i, y.regs (userReg (saved i)) = frame.locals i) ∧
      (∀ i, (∀ j, saved j ≠ i) → y.regs (userReg i) = x.regs (userReg i)) ∧ y.mem = x.mem := by
  obtain ⟨y, hy, htop, hstack, hload, hmem, hkeep⟩ :=
    WordStack.pop_exec (frameSpec k) baseReg topReg cursorReg widthReg oneReg (frameFields saved)
      frames frame x (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (fields_ne saved 1 (by decide)) (fields_ne saved 2 (by decide))
      (fields_ne saved 4 (by decide)) (fields_injective saved)
      hs.base_eq hs.top_eq hs.width_eq hs.one_eq hs.holds
      (hroom.of_le (by rw [Nat.succ_mul]; lia))
  have keep (d : Fin 8) (hc : d ≠ 2) (ht : d ≠ 1) (hp : d ≠ 6) :
      y.regs (Fin.natAdd r d) = x.regs (Fin.natAdd r d) :=
    hkeep _ (WordStack.not_popLocal (by simpa [Fin.ext_iff] using ht)
      (by simpa [Fin.ext_iff] using hc) fun j => (fields_ne saved d hp j).symm)
  refine ⟨y, hy, ⟨(keep 0 (by decide) (by decide) (by decide)).trans hs.base_eq,
    htop, (keep 3 (by decide) (by decide) (by decide)).trans hs.width_eq,
    (keep 4 (by decide) (by decide) (by decide)).trans hs.one_eq,
    (keep 5 (by decide) (by decide) (by decide)).trans hs.zero_eq, hstack⟩,
    hload 0, fun i => hload i.succ, ?_, hmem⟩
  intro i hi
  apply hkeep
  apply WordStack.not_popLocal
  · exact userReg_ne_control i 1
  · exact userReg_ne_control i 2
  · intro j
    induction j using Fin.cases with
    | zero => exact userReg_ne_control i 6
    | succ j => simpa [frameFields, userReg, Function.comp_def, ne_comm] using hi j

end Cslib.WordRAM.Procedure
