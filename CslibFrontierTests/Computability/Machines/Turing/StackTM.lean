/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.StackTM

/-!
# Plain-import client tests for `Turing.StackTM` and `Turing.StackProg`

Exercises the public API of `CslibFrontier.Computability.Machines.Turing.StackTM` without
`import all`:
- concrete evaluation of `StackTM.run` and fuel/empty-stack boundaries;
- parametric parity decision machine yielding `MultiTapeTM.DecidableInTimeAndSpace`, sharp
  stack-height space via `computesInTimeAndSpace_toMultiTapeTM`, and `ComputableInPolyTime`;
- structured `StackProg` programs (`whilePop`, `peekBranch`, `popBranch`, `seqList`), syntactic
  framing (`OnlyTouches` / `EvalProg.preserves_outside`), `StackProg.compile_run`, and end-to-end
  `StackProg.computableInTimeAndSpace` / `StackProg.computableInPolyTime`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.StackTM

open Cslib Cslib.Encoding Turing

/-! ### 1. Parity-checking `StackTM`: concrete evaluation, boundaries, and decision bridge -/

/-- Control states for a one-stack parity-checking machine (`even` tracks running parity). -/
private inductive ParityState where
  | scan (even : Bool)
  | done (even : Bool)
  deriving DecidableEq

private instance : Finite ParityState :=
  Finite.of_injective
    (fun s : ParityState => match s with | .scan b => Sum.inl b | .done b => Sum.inr b)
    fun a b h => by cases a <;> cases b <;> simp_all

private def parityMachine : StackTM 1 ParityState where
  initial := .scan true
  instr
    | .scan b => .pop 0 (.done b) (.scan b) (.scan (!b))
    | .done b => .halt b

-- Concrete evaluations and boundary checks (0 fuel, insufficient fuel, empty & non-empty inputs).
example : parityMachine.run 0 parityMachine.initial (initStacks 0 []) = none := rfl

example : parityMachine.run 1 parityMachine.initial (initStacks 0 []) = none := rfl

example :
    (parityMachine.run 2 parityMachine.initial (initStacks 0 [])).map
      (fun o => (o.flag, o.bank 0, o.steps)) = some (true, [], 2) := rfl

example :
    (parityMachine.run 3 parityMachine.initial (initStacks 0 [true])).map
      (fun o => (o.flag, o.bank 0, o.steps)) = some (false, [], 3) := rfl

example :
    (parityMachine.run 5 parityMachine.initial (initStacks 0 [true, false, true])).map
      (fun o => (o.flag, o.bank 0, o.steps)) = some (true, [], 5) := rfl

private def evenParity (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => cond b (!acc) acc) true

private theorem parityMachine_run_aux (xs : List Bool) (acc : Bool) :
    parityMachine.run (xs.length + 2) (.scan acc) (initStacks 0 xs) =
      some ⟨xs.foldl (fun a b => cond b (!a) a) acc, fun _ => [], xs.length + 2⟩ := by
  induction xs generalizing acc with
  | nil =>
    have hnil : initStacks (0 : Fin 1) [] = fun _ => [] := by
      funext i; fin_cases i; rfl
    rw [hnil]
    rfl
  | cons b rest ih =>
    have hupd : Function.update (initStacks (0 : Fin 1) (b :: rest)) 0 rest =
        initStacks 0 rest := by
      funext i; fin_cases i; rfl
    have hstep : parityMachine.instr (.scan acc) =
        .pop 0 (.done acc) (.scan acc) (.scan (!acc)) := rfl
    rw [show (b :: rest).length + 2 = (rest.length + 2) + 1 by simp, StackTM.run, hstep]
    simp only [initStacks_self, hupd, List.foldl_cons]
    cases b
    · rw [Bool.cond_false, ih acc]; rfl
    · rw [Bool.cond_true, ih (!acc)]; rfl

/-- Even-parity language decided by `parityMachine` via `StackTM.decidableInTimeAndSpace`. -/
example :
    MultiTapeTM.DecidableInTimeAndSpace {xs : List Bool | evenParity xs = true} encBits
      (fun xs => 3 * xs.length + 2 * (xs.length + 2) + 2)
      (fun xs => 1 * (xs.length + (xs.length + 2) + 1)) := by
  refine parityMachine.decidableInTimeAndSpace 0 fun xs => ?_
  exact ⟨_, parityMachine_run_aux xs true, Iff.rfl⟩

/-- Sharp stack-height space witness: `parityMachine` never grows stack `0` above `xs.length`, so
`computesInTimeAndSpace_toMultiTapeTM` yields space `1 * (xs.length + 1)`. -/
example (xs : List Bool) :
    (parityMachine.toMultiTapeTM 0 .flag).ComputesInTimeAndSpace
      xs [evenParity xs] (3 * xs.length + 2 * (xs.length + 2) + 2) (1 * (xs.length + 1)) := by
  have hrun := parityMachine_run_aux xs true
  have hS : ∀ s ≤ xs.length + 2, ∀ i : Fin 1,
      ((parityMachine.step^[s] (StackTM.Cfg.init parityMachine (initStacks 0 xs))).bank i).length ≤
        xs.length := by
    have hmono : ∀ (cfg : StackTM.Cfg 1 ParityState),
        ((parityMachine.step cfg).bank 0).length ≤ (cfg.bank 0).length := by
      rintro ⟨_ | q, flag, st⟩
      · simp [StackTM.step]
      · cases q with
        | done _ => simp [StackTM.step, parityMachine]
        | scan _ =>
          simp only [StackTM.step, parityMachine]
          cases hst : st 0 with
          | nil => simp [hst]
          | cons b rest => simp
    intro s hs i
    clear hs
    fin_cases i
    change ((parityMachine.step^[s]
      (StackTM.Cfg.init parityMachine (initStacks 0 xs))).bank 0).length ≤ xs.length
    induction s with
    | zero => simp [StackTM.Cfg.init]
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono _).trans ih
  exact parityMachine.computesInTimeAndSpace_toMultiTapeTM 0 .flag xs hrun hS

/-- Polynomial-time computability of `evenParity` directly via `StackTM.computableInPolyTime`. -/
example : MultiTapeTM.ComputableInPolyTime evenParity encBits encBool := by
  refine parityMachine.computableInPolyTime 0 .flag (T := fun n => n + 2)
    (polynomiallyBounded_iff_le.mpr ⟨2, 1, fun n => by simp; omega⟩) fun xs => ?_
  exact ⟨_, parityMachine_run_aux xs true, rfl⟩

/-! ### 2. Structured `StackProg`: `whilePop`, `peekBranch`, framing, and `ComputableInPolyTime` -/

/-- Two-stack program that pops stack `0` and pushes negated bits onto stack `1`, computing
`fun xs => xs.reverse.map (!·)`. -/
private def flipRevProg : StackProg 2 :=
  .whilePop 0 (.push 1 true) (.push 1 false)

private theorem eval_flipRevProg_aux (xs acc : List Bool) :
    EvalProg flipRevProg
      (Function.update (initStacks 1 acc) 0 xs)
      (initStacks 1 (xs.reverse.map (!·) ++ acc))
      (2 * xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
    have heq : Function.update (initStacks (1 : Fin 2) acc) 0 [] = initStacks 1 acc := by
      funext i; fin_cases i <;> rfl
    simpa [flipRevProg, heq] using
      EvalProg.whileEmpty 0 (.push 1 true) (.push 1 false) (initStacks 1 acc) rfl
  | cons b rest ih =>
    have htop : Function.update (initStacks (1 : Fin 2) acc) 0 (b :: rest) 0 = b :: rest := by
      simp
    have hpop :
        Function.update (Function.update (initStacks (1 : Fin 2) acc) 0 (b :: rest)) 0 rest =
          Function.update (initStacks 1 acc) 0 rest := by
      funext i; fin_cases i <;> rfl
    have hpush : Function.update (Function.update (initStacks (1 : Fin 2) acc) 0 rest) 1
        ((!b) :: Function.update (initStacks (1 : Fin 2) acc) 0 rest 1) =
        Function.update (initStacks 1 ((!b) :: acc)) 0 rest := by
      funext i; fin_cases i <;> rfl
    have hbody : EvalProg (cond b (.push 1 false) (.push 1 true))
        (Function.update (initStacks (1 : Fin 2) acc) 0 rest)
        (Function.update (initStacks (1 : Fin 2) ((!b) :: acc)) 0 rest) 1 := by
      rw [← hpush]
      cases b
      · exact EvalProg.push (1 : Fin 2) true _
      · exact EvalProg.push (1 : Fin 2) false _
    have hstep := EvalProg.whileCons 0 (.push 1 true) (.push 1 false)
      (Function.update (initStacks 1 acc) 0 (b :: rest)) _ _ b rest 1 (2 * rest.length + 1)
      htop (hpop ▸ hbody) (ih ((!b) :: acc))
    simpa [flipRevProg, List.reverse_cons, List.map_append, List.append_assoc,
      show 1 + 1 + (2 * rest.length + 1) = 2 * (rest.length + 1) + 1 by omega] using hstep

private theorem eval_flipRevProg (xs : List Bool) :
    EvalProg flipRevProg (initStacks 0 xs) (initStacks 1 (xs.reverse.map (!·)))
      (2 * xs.length + 1) := by
  have hinit : Function.update (initStacks (1 : Fin 2) []) 0 xs = initStacks 0 xs := by
    funext i; fin_cases i <;> rfl
  simpa [hinit] using eval_flipRevProg_aux xs []

/-- End-to-end `StackProg.compile_run` + `StackTM.run_eq_some_iff` verification. -/
example (xs : List Bool) :
    (flipRevProg.compile true).run (2 * xs.length + 2) (flipRevProg.compile true).initial
        (initStacks 0 xs) =
      some ⟨true, initStacks 1 (xs.reverse.map (!·)), 2 * xs.length + 2⟩ :=
  flipRevProg.compile_run true (eval_flipRevProg xs)

/-- End-to-end `StackProg.computableInPolyTime` for `xs ↦ xs.reverse.map (!·)`. -/
example :
    MultiTapeTM.ComputableInPolyTime (fun xs : List Bool => xs.reverse.map (!·)) encBits encBits :=
  flipRevProg.computableInPolyTime 0 1 (T := fun n => 2 * n + 1)
    (polynomiallyBounded_iff_le.mpr ⟨2, 1, fun n => by simp⟩)
    fun xs => ⟨_, _, le_rfl, eval_flipRevProg xs, initStacks_self 1 _⟩

/-- Non-destructive `peekBranch` and `OnlyTouches` framing on a 3-stack program: peeking stack `0`
and copying its top bit onto stack `1` leaves both stack `0` and stack `2` intact. -/
private def peekCopyProg : StackProg 3 :=
  .peekBranch 0 .nop (.push 1 false) (.push 1 true)

example (b : Bool) (rest witness : List Bool) :
    let st : Stacks 3 := fun i => match i with | 0 => b :: rest | 1 => [] | 2 => witness
    ∃ st' t, EvalProg peekCopyProg st st' t ∧
      st' 0 = b :: rest ∧ st' 1 = [b] ∧ st' 2 = witness := by
  intro st
  have htouch : peekCopyProg.OnlyTouches (fun i : Fin 3 => i ≠ 2) := by
    simp [peekCopyProg, StackProg.OnlyTouches]
  have heval : EvalProg peekCopyProg st (Function.update st 1 [b]) 2 := by
    refine EvalProg.peekCons 0 .nop (.push 1 false) (.push 1 true) st _ b rest 1 rfl ?_
    cases b <;> simpa [st] using EvalProg.push (1 : Fin 3) _ st
  refine ⟨Function.update st 1 [b], 2, heval, rfl, rfl, ?_⟩
  exact heval.preserves_outside htouch 2 (by simp)

/-- `seqList` composition test exercising empty, singleton, and multi-element lists. -/
example :
    EvalProg (StackProg.seqList [.push (0 : Fin 1) false, .push 0 true])
      (fun _ => []) (initStacks 0 [true, false]) 2 := by
  have h1 := EvalProg.push (0 : Fin 1) false (fun _ => [])
  have h2 := EvalProg.push (0 : Fin 1) true (Function.update (fun _ => []) 0 [false])
  have heq : Function.update (Function.update (fun _ : Fin 1 => []) 0 [false]) 0 [true, false] =
      initStacks 0 [true, false] := by funext i; fin_cases i; rfl
  have h0 : EvalProg (StackProg.seqList ([] : List (StackProg 1)))
      (initStacks 0 [true, false]) (initStacks 0 [true, false]) 0 :=
    EvalProg.nop _
  exact EvalProg.seqList_cons h1 (EvalProg.seqList_cons (heq ▸ h2) h0)

end CslibFrontierTests.StackTM
