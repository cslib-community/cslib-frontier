/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Eval
public import CslibFrontier.Computability.WordRAM.Procedure.Frames
import CslibFrontier.Computability.WordRAM.BoundedExecReplay

/-!
# Physical states of a recursive Word-RAM procedure

The lower register bank and the heap below the stack base represent the source machine.
Bounded native fragments, calls and returns preserve that representation, even when children
write shared heap cells and the inactive part of the stack holds arbitrary words.

## Main definitions

* `Matches` identifies client-visible registers and memory in the physical state. `Ready`
  additionally represents the current stack.
* `setup` initializes the controller from the client register holding the stack base.

## Main results

* `initialize_exec` establishes an empty stack in six instructions.
* `Ready.exec`, `Ready.push` and `Ready.pop` maintain the physical representation across a
  client fragment, a call and a return, respectively.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {r k w base : ℕ}

/-- The program-visible registers and the accessible heap agree between source and target. -/
structure Matches (base : ℕ) (x : Data r) (u : Data (r + 8)) : Prop where
  /-- Source registers appear in the low target bank. -/
  regs : ∀ i, u.regs (userReg i) = x.regs i
  /-- The source can inspect every heap word below the stack base. -/
  mem : ∀ a < base, u.mem a = x.mem a

/-- Representation between dispatcher iterations, for a stack with room for `cap` frames
and the physical memory `initial` supplied at entry. -/
structure Ready (base cap : ℕ) (initial : ℕ → ℕ) (s : List (Frame k)) (x : Data r)
    (u : Data (r + 8)) : Prop
    extends Matches base x u, StackRep base s u where
  /-- All addresses beyond the reserved stack segment retain their entry values. -/
  high : ∀ a, base + cap * (k + 1) ≤ a → u.mem a = initial a

variable {cap : ℕ} {initial : ℕ → ℕ} {s : List (Frame k)} {x y : Data r} {u : Data (r + 8)}

theorem Ready.holds_iff (h : Ready base cap initial s x u) (cond : Cond r) :
    (cond.rename userReg).Holds u ↔ cond.Holds x := by
  cases cond <;> simp only [Cond.rename, Cond.Holds, h.regs]

private theorem Ready.setControl (h : Ready base cap initial s x u) (d : Fin 8) (v : ℕ)
    (hd : 6 ≤ d.val) : Ready base cap initial s x (u.set (Fin.natAdd r d) v) := by
  have keep (j : Fin 8) (hj : j.val < 6) :
      (u.set (Fin.natAdd r d) v).regs (Fin.natAdd r j) = u.regs (Fin.natAdd r j) :=
    Data.set_regs_of_ne (fun eq => (by lia : j.val ≠ d.val)
      (congrArg Fin.val ((Fin.natAddEmb r).injective eq))) _
  refine ⟨⟨fun i => ?_, h.mem⟩, ⟨(keep 0 (by decide)).trans h.base_eq,
    (keep 1 (by decide)).trans h.top_eq, (keep 3 (by decide)).trans h.width_eq,
    (keep 4 (by decide)).trans h.one_eq, (keep 5 (by decide)).trans h.zero_eq, h.holds⟩, h.high⟩
  exact (Data.set_regs_of_ne (userReg_ne_control i d) _).trans (h.regs i)

theorem Ready.setPhase (h : Ready base cap initial s x u) (v : ℕ) :
    Ready base cap initial s x (u.set phaseReg v) := h.setControl 6 v (by decide)

theorem Ready.setTest (h : Ready base cap initial s x u) (v : ℕ) :
    Ready base cap initial s x (u.set testReg v) := h.setControl 7 v (by decide)

/-- A native fragment executes with the same budget on the shared heap, preserving the
suspended frames above it. -/
theorem Ready.exec (h : Ready base cap initial s x u) {c : Code .standard r} {a : ℕ}
    (hc : ExecBounded w base c x y a) :
    ∃ v, ExecWithin w (c.rename userReg) u v a ∧ Ready base cap initial s y v := by
  obtain ⟨n, hn, he⟩ := hc
  obtain ⟨v, hv, regs, mem⟩ := he.replay (u := u.comap userReg) (funext h.regs) h.mem
  have inj : Function.Injective (@userReg r) := Fin.castAdd_injective r 8
  let z := v.extend userReg u
  have keep (j : Fin 8) : z.regs (Fin.natAdd r j) = u.regs (Fin.natAdd r j) :=
    Function.extend_apply' _ _ _ (by
      rintro ⟨i, hi⟩
      exact userReg_ne_control i j hi)
  refine ⟨z, ⟨n, hn, hv.toExec.rename inj⟩, ⟨fun i => ?_, mem⟩,
    ⟨(keep 0).trans h.base_eq, (keep 1).trans h.top_eq, (keep 3).trans h.width_eq,
      (keep 4).trans h.one_eq, (keep 5).trans h.zero_eq, ?_⟩, fun a ha => ?_⟩
  · exact (inj.extend_apply _ _ i).trans (congrFun regs i)
  · exact h.holds.frame fun a ha _ => hv.mem_eq_of_ge ha
  · exact (hv.mem_eq_of_ge (by lia)).trans (h.high a ha)

/-- Save the source locals and continuation above the current stack. -/
theorem Ready.push (h : Ready base cap initial s x u) (saved : Fin k ↪ Fin r) (label : ℕ)
    (hlabel : Fits w label) (hroom : Fits w (base + (s.length + 1) * (k + 1)))
    (hslot : s.length + 1 ≤ cap) :
    ∃ v, ExecWithin w (pushFrame saved label) u v (2 * (k + 1) + 3) ∧
      Ready base cap initial (⟨label, x.regs ∘ saved⟩ :: s) x v := by
  obtain ⟨v, hv, hs, _, hr, hm⟩ := pushFrame_exec saved label u h.toStackRep hlabel hroom
  have eq : (fun i => u.regs (userReg (saved i))) = x.regs ∘ saved := funext fun i => h.regs _
  rw [eq] at hs
  have keep (a : ℕ) (ha : ¬(Cslib.WordRAM.Block.mk (base + s.length * (k + 1)) (k + 1)).Owns a) :
      v.mem a = u.mem a := by rw [hm, RecordSpec.write, writeWords_of_not_owns ha]
  refine ⟨v, hv.within, ⟨fun i => (hr i).trans (h.regs i), fun a ha => ?_⟩, hs, fun a ha => ?_⟩
  · exact (keep a (by simp only [Block.Owns]; lia)).trans (h.mem a ha)
  · have room := Nat.mul_le_mul_right (k + 1) hslot
    rw [Nat.succ_mul] at room
    exact (keep a (by simp only [Block.Owns]; lia)).trans (h.high a ha)

/-- Returning feeds the callee's heap and unsaved registers into the caller's continuation. -/
theorem Ready.pop (bank : Fin k ↪ Fin r) {parent : Data r} {label : ℕ}
    (h : Ready base cap initial (⟨label, parent.regs ∘ bank⟩ :: s) x u)
    (hroom : Fits w (base + (s.length + 1) * (k + 1))) :
    ∃ v, ExecWithin w (popFrame bank) u v (2 * (k + 1) + 2) ∧
      Ready base cap initial s (restore bank parent x) v ∧ v.regs phaseReg = label := by
  obtain ⟨v, hv, hs, hp, hl, hr, hm⟩ := popFrame_exec bank u h.toStackRep hroom
  refine ⟨v, hv.within, ⟨⟨?_, fun a ha => ?_⟩, hs, ?_⟩, hp⟩
  · intro i
    by_cases hi : ∃ j, bank j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [restore_saved]
      exact hl j
    · have hout : ∀ j, bank j ≠ i := fun j hj => hi ⟨j, hj⟩
      rw [restore_other _ _ _ hout, hr _ hout, h.regs]
  · simpa only [hm, restore_mem] using h.mem a ha
  · simpa only [hm] using h.high

/-- Install the initial empty stack and start at control tag one. Stack contents may be dirty. -/
@[expose] def setup (k : ℕ) (stackBase : Fin r) : Code .standard (r + 8) :=
  let src := userReg stackBase
  ram[ baseReg ← src; topReg ← #0; widthReg ← #(k + 1);
       oneReg ← #1; zeroReg ← #0; phaseReg ← #1 ]

/-- Initializing the dispatcher takes six instructions and preserves the client state. -/
theorem initialize_exec (k : ℕ) (stackBase : Fin r) (u : Data (r + 8)) (hw : Fits w (k + 1)) :
    ∃ v, ExecWithin w (setup k stackBase) u v 6 ∧
      Ready (u.regs (userReg stackBase)) cap u.mem ([] : List (Frame k)) (u.comap userReg) v ∧
      v.regs phaseReg = 1 := by
  have hone : Fits w 1 := hw.of_le (by lia)
  wram_exec [setup]
  constructor
  · constructor
    · constructor
      · intro i
        wram_simp [userReg, Fin.ext_iff]
        rfl
      · intros; rfl
    · constructor <;> first | trivial | wram_simp [userReg, Fin.ext_iff, List.length_nil]
    · intro a _; rfl
  · wram_simp

end Cslib.WordRAM.Procedure
