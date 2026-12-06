/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.ReadMachine.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.StepMachine.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Dist

/-!
# Step machines simulating read machines

A read machine reads its input at an address; a `Turing.StepMachine` sees the cell under its head
and moves it by one cell per step. `Turing.ReadMachine.toStepMachine` keeps the position of the head
in its state: before each step of the read machine that reads the address `a`, it moves the head to
the cell of `a`, at position `a + 1`, and then takes that step on the bit there. It stops at the
blank after the input if `a` is beyond it, which reads as `false`, as for the read machine.

## Main definitions

* `Turing.ReadMachine.toStepMachine`: the simulating step machine.

## Main results

* `Turing.ReadMachine.computes_toStepMachine`: if the read machine halts with an output, the step
  machine computes that output.
-/

@[expose] public section

namespace Turing

namespace ReadMachine

variable {σ : Type*} (m : ReadMachine σ)

/-- The step of the read machine, keeping the head position `pos`. -/
def stepAt (q : σ) (pos : ℕ) (b : Bool) : StepMachine.Action (σ × ℕ) Bool :=
  let a := m.step q b
  ⟨(a.1, pos), 0, a.2⟩

/-- The step machine simulating `m`, with the position of its head in its state. -/
def toStepMachine : StepMachine (σ × ℕ) Bool Bool where
  init := (m.init, 1)
  halt q := m.halt q.1
  step q a :=
    match m.addr q.1 with
    | none => m.stepAt q.1 q.2 false
    | some A =>
      if q.2 = A + 1 then m.stepAt q.1 q.2 (a.getD false)
      else if q.2 < A + 1 then
        if a = none ∧ q.2 ≠ 0 then m.stepAt q.1 q.2 false
        else ⟨(q.1, q.2 + 1), 1, []⟩
      else ⟨(q.1, q.2 - 1), -1, []⟩

variable {m} {x : List Bool}

/-- The configurations of the step machine that represent `c`: the state of `c` with the head at
the position in the state, and the same output. -/
def Represents (c : Cfg σ) (d : StepMachine.Cfg (σ × ℕ) Bool x) : Prop :=
  d.state.1 = c.state ∧ d.state.2 = d.pos.val ∧ d.out = c.out

/-- The step of the read machine itself. -/
theorem stepCfg_read {d : StepMachine.Cfg (σ × ℕ) Bool x} (hhalt : m.halt d.state.1 = false)
    {b : Bool} (hb : (m.toStepMachine).step d.state (MultiTapeTM.inputSymbolAt x d.pos) =
      m.stepAt d.state.1 d.state.2 b) :
    m.toStepMachine.stepCfg d =
      ⟨((m.step d.state.1 b).1, d.state.2), d.pos, d.out ++ (m.step d.state.1 b).2⟩ := by
  have h : (m.toStepMachine).halt d.state = false := hhalt
  simp only [StepMachine.stepCfg, StepMachine.Action.apply,
    StepMachine.stepAt, h, Bool.false_eq_true, ↓reduceIte, hb,
    stepAt, moveInputPos_zero]

theorem readBit_eq {q : σ} {A : ℕ} (h : m.addr q = some A) : m.readBit x q = x.getD A false := by
  simp [readBit, h]

private theorem inputSymbolAt_getD {pos : Fin (x.length + 2)} {A : ℕ} (hpos : pos.val = A + 1) :
    (MultiTapeTM.inputSymbolAt x pos).getD false = x.getD A false := by
  simp only [MultiTapeTM.inputSymbolAt, hpos, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact List.getD_eq_getElem?_getD.symm

private theorem length_le_of_inputSymbolAt_eq_none {pos : Fin (x.length + 2)} {A : ℕ}
    (h : MultiTapeTM.inputSymbolAt x pos = none ∧ pos.val ≠ 0) (hlt : pos.val < A + 1) :
    x.length ≤ A := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [MultiTapeTM.inputSymbolAt, h₂, ↓reduceIte, List.getElem?_eq_none_iff] at h₁
  lia

private theorem val_moveInputPos_one {pos : Fin (x.length + 2)}
    (h : ¬(MultiTapeTM.inputSymbolAt x pos = none ∧ pos.val ≠ 0)) :
    (moveInputPos pos 1).val = pos.val + 1 := by
  rw [MultiTapeTM.val_moveInputPos_pos]
  have : pos.val ≤ x.length := by
    by_contra hc
    apply h
    refine ⟨?_, by lia⟩
    simp only [MultiTapeTM.inputSymbolAt, show pos.val ≠ 0 by lia, ↓reduceIte,
      List.getElem?_eq_none_iff]
    lia
  lia

/-- A live simulator step either performs the read machine's step or moves its head closer to
the requested address, representing the same read-machine configuration. -/
private theorem stepCfg_read_or_move {c : Cfg σ} {d : StepMachine.Cfg (σ × ℕ) Bool x}
    (h : Represents c d) (hhalt : m.halt c.state = false) :
    Represents (m.next x c) (m.toStepMachine.stepCfg d) ∨
      ∃ A, m.addr c.state = some A ∧ Represents c (m.toStepMachine.stepCfg d) ∧
        Nat.dist (m.toStepMachine.stepCfg d).pos.val (A + 1) < Nat.dist d.pos.val (A + 1) := by
  obtain ⟨hq, hp, ho⟩ := h
  have hs : d.state = (c.state, d.pos.val) := Prod.ext hq hp
  have hread {b : Bool} (hb : m.toStepMachine.step d.state (MultiTapeTM.inputSymbolAt x d.pos) =
      m.stepAt d.state.1 d.state.2 b) (hbit : b = m.readBit x c.state) :
      Represents (m.next x c) (m.toStepMachine.stepCfg d) := by
    rw [stepCfg_read (hq ▸ hhalt) hb]
    simp [Represents, next, hhalt, hs, ho, hbit]
  rcases hA : m.addr c.state with _ | A
  · exact Or.inl (hread (b := false) (by simp [toStepMachine, hs, hA]) (by simp [readBit, hA]))
  by_cases hpos : d.pos.val = A + 1
  · exact Or.inl (hread (by simp [toStepMachine, hs, hA, hpos, inputSymbolAt_getD hpos])
      (readBit_eq hA).symm)
  by_cases hlt : d.pos.val < A + 1
  · by_cases hend : MultiTapeTM.inputSymbolAt x d.pos = none ∧ d.pos.val ≠ 0
    · -- The right blank supplies false for a read past the end of the input.
      have hbit := List.getD_eq_default x false (length_le_of_inputSymbolAt_eq_none hend hlt)
      exact Or.inl (hread (b := false)
        (by
          simp only [toStepMachine, hs, hA, hpos, hlt, ↓reduceIte]
          rw [ite_eq_left hend])
        (by rw [readBit_eq hA, hbit]))
    · have hmove := val_moveInputPos_one hend
      have hstep : m.toStepMachine.stepCfg d =
          ⟨(c.state, d.pos.val + 1), moveInputPos d.pos 1, d.out⟩ := by
        simp only [StepMachine.stepCfg, StepMachine.Action.apply, StepMachine.stepAt,
          toStepMachine, hs, hhalt, hA,
          Bool.false_eq_true, ↓reduceIte, hpos, hlt, hend, List.append_nil]
      refine Or.inr ⟨A, rfl, ?_⟩
      simp only [hstep, Represents, hmove, true_and, Nat.dist]
      lia
  · have hmove := MultiTapeTM.val_moveInputPos_neg d.pos
    have hstep : m.toStepMachine.stepCfg d =
        ⟨(c.state, d.pos.val - 1), moveInputPos d.pos (-1), d.out⟩ := by
      simp only [StepMachine.stepCfg, StepMachine.Action.apply, StepMachine.stepAt,
        toStepMachine, hs, hhalt, hA]
      simp [hpos, hlt]
    refine Or.inr ⟨A, rfl, ?_⟩
    simp only [hstep, Represents, hmove, true_and, Nat.dist]
    lia

/-- The walk of the head to the cell of the address read next, and the step there. -/
theorem exists_iterate_stepCfg_some {q : σ} {A : ℕ} (hA : m.addr q = some A)
    (hhalt : m.halt q = false) (out : List Bool) :
    ∀ w (d : StepMachine.Cfg (σ × ℕ) Bool x), d.state = (q, d.pos.val) → d.out = out →
      (d.pos.val - (A + 1)) + ((A + 1) - d.pos.val) ≤ w →
      ∃ k, Represents (m.next x ⟨q, out⟩) ((m.toStepMachine).stepCfg^[k] d) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro d hs ho hw
    have h : Represents (⟨q, out⟩ : Cfg σ) d :=
      ⟨congrArg Prod.fst hs, congrArg Prod.snd hs, ho⟩
    rcases stepCfg_read_or_move h hhalt with hread | ⟨B, hB, ⟨hq, hp, ho'⟩, hmove⟩
    · exact ⟨1, by rwa [Function.iterate_one]⟩
    · have hBA : B = A := Option.some.inj (hB.symm.trans hA)
      subst B
      have hdist : Nat.dist (m.toStepMachine.stepCfg d).pos.val (A + 1) < w :=
        hmove.trans_le hw
      obtain ⟨k, hk⟩ := ih _ hdist _ (Prod.ext hq hp) ho' le_rfl
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- **One step of the read machine** is simulated by steps of the step machine; a halted read
machine stays put, in zero steps. -/
theorem exists_iterate_stepCfg {c : Cfg σ} {d : StepMachine.Cfg (σ × ℕ) Bool x}
    (h : Represents c d) : ∃ k, Represents (m.next x c) ((m.toStepMachine).stepCfg^[k] d) := by
  cases hhalt : m.halt c.state
  · rcases hA : m.addr c.state with _ | A
    · rcases stepCfg_read_or_move h hhalt with hread | ⟨_, haddr, _, _⟩
      · exact ⟨1, by rwa [Function.iterate_one]⟩
      · rw [hA] at haddr
        contradiction
    · obtain ⟨c, out⟩ := c
      obtain ⟨hq, hp, ho⟩ := h
      exact exists_iterate_stepCfg_some hA hhalt out _ d (Prod.ext hq hp) ho le_rfl
  · exact ⟨0, by simpa [next, hhalt] using h⟩

/-- The steps of the read machine are simulated by the step machine. -/
theorem exists_run_represents (x : List Bool) (n : ℕ) :
    ∃ t, Represents (m.run x n) ((m.toStepMachine).run x t) := by
  induction n with
  | zero => exact ⟨0, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨k, hk⟩ := exists_iterate_stepCfg ht
    refine ⟨k + t, ?_⟩
    rwa [run_add, runFrom_one, StepMachine.run, Function.iterate_add_apply]

/-- **The step machine computes the output of the read machine**, if it halts. -/
theorem computes_toStepMachine {x : List Bool} {n : ℕ} (h : m.halt (m.run x n).state = true) :
    (m.toStepMachine).Computes x (m.run x n).out := by
  obtain ⟨t, hq, -, ho⟩ := exists_run_represents (m := m) x n
  have hhalt : (m.toStepMachine).halt ((m.toStepMachine).run x t).state :=
    (congrArg m.halt hq).trans h
  obtain ⟨t', -, ht', hrun⟩ := StepMachine.exists_haltsAt_le _ hhalt
  exact ⟨t', ht', by rw [hrun, ho]⟩

/-- The configurations of the step machine on `x` that follow the read machine: the head at the
position in the state, and the state and the output of a configuration of the read machine. -/
def Follows (x : List Bool) (d : StepMachine.Cfg (σ × ℕ) Bool x) : Prop :=
  d.state.2 = d.pos.val ∧ ∃ j, d.state.1 = (m.run x j).state ∧ d.out = (m.run x j).out

/-- A step of the step machine keeps it following the read machine. -/
theorem Follows.stepCfg {d : StepMachine.Cfg (σ × ℕ) Bool x} (h : Follows (m := m) x d) :
    Follows (m := m) x ((m.toStepMachine).stepCfg d) := by
  obtain ⟨hp, j, hq, ho⟩ := h
  have hs : d.state = ((m.run x j).state, d.pos.val) := Prod.ext hq hp
  by_cases hhalt : m.halt (m.run x j).state
  · have hd : (m.toStepMachine).stepCfg d = d := by
      simp [StepMachine.stepCfg, toStepMachine, hs, hhalt]
    exact hd.symm ▸ ⟨hp, j, hq, ho⟩
  rcases stepCfg_read_or_move ⟨hq, hp, ho⟩ (Bool.eq_false_of_not_eq_true hhalt) with
    hread | ⟨_, _, ⟨hq', hp', ho'⟩, _⟩
  · rw [← runFrom_one, ← run_add] at hread
    exact ⟨hread.2.1, j + 1, hread.1, hread.2.2⟩
  · exact ⟨hp', j, hq', ho'⟩

/-- **The states of the step machine**: every state it reaches is a state of the read machine,
with a position at most the length of the input plus one. -/
theorem exists_state_run (x : List Bool) (t : ℕ) :
    ∃ j, ((m.toStepMachine).run x t).state = ((m.run x j).state,
      ((m.toStepMachine).run x t).state.2) ∧ ((m.toStepMachine).run x t).state.2 ≤ x.length + 1 :=
  by
  have h : Follows (m := m) x ((m.toStepMachine).run x t) := by
    induction t with
    | zero => exact ⟨rfl, 0, rfl, rfl⟩
    | succ t ih => rw [StepMachine.run_succ]; exact ih.stepCfg
  obtain ⟨hp, j, hq, -⟩ := h
  exact ⟨j, Prod.ext hq rfl, hp ▸ Nat.lt_succ_iff.mp ((m.toStepMachine).run x t).pos.isLt⟩

end ReadMachine

end Turing
