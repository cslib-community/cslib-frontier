/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option

/-!
# Multi-stack Turing machines and structured stack programs

A `k`-bit-stack machine (`Turing.StackTM k State`) is a deterministic finite-control machine acting
on `k` binary stacks (`Turing.Stacks k := Fin k → List Bool`) via four primitive instructions
(`Turing.StackInstr`): halting with a Boolean flag, pushing a bit, popping a stack with three-way
branching, and peeking at the top of a stack without modifying it.

Structured stack programs (`Turing.StackProg k`) provide a composable imperative IR with no-op,
push, pop/peek branching, sequencing, and `whilePop` loops. Their big-step semantics
(`Turing.EvalProg`) tracks exact `StackTM` instruction counts, supports syntactic frame reasoning
(`Turing.StackProg.OnlyTouches`), and compiles directly to `StackTM` (`Turing.StackProg.compile`)
with step-exact soundness (`Turing.StackProg.compile_run`).

Unlike polynomial-overhead simulations of general Mathlib `TM2` configurations, a binary `StackTM`
compiles directly to a canonical binary `Turing.MultiTapeTM` (`Turing.StackTM.toMultiTapeTM`) with
one work tape per stack (bottom at cell `1`, top at cell `xs.length`, blank sentinel at cell `0`).
Each `StackTM` instruction executes in at most 2 `MultiTapeTM` steps, yielding linear time and
space overhead and direct bridges to `MultiTapeTM.ComputesInTimeAndSpace`,
`MultiTapeTM.ComputableInTimeAndSpace`, `MultiTapeTM.DecidableInTimeAndSpace`, and
`MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Turing.Stacks`, `Turing.initStacks`: banks of `k` binary stacks and single-input initialization.
* `Turing.StackInstr`, `Turing.StackTM`: instructions and deterministic `k`-bit-stack machines.
* `Turing.StackTM.Cfg`, `Turing.StackTM.step`, `Turing.SimOut`, `Turing.StackTM.run`: small-step
  configurations, single-step transition, genuine execution output, and computable fuel-bounded
  runner.
* `Turing.StackProg`, `Turing.StackProg.seqList`, `Turing.StackProg.size`,
  `Turing.StackProg.OnlyTouches`, `Turing.EvalProg`, `Turing.StackProg.compile`: structured stack
  programs, exact big-step operational semantics, frame predicate, and compiler to `StackTM`.
* `Turing.StackOutput`, `Turing.StackTM.SimState`, `Turing.StackTM.toMultiTapeTM`: output mode and
  direct linear-overhead compiler into canonical binary `Turing.MultiTapeTM`.

## Main results

* `Turing.StackTM.run_eq_some_iff`, `Turing.StackTM.run_mono`, `Turing.StackTM.run_unique`:
  `StackTM.run` returns the exact unique halting time and configuration of `StackTM.step`.
* `Turing.EvalProg.deterministic`, `Turing.EvalProg.preserves_outside`,
  `Turing.EvalProg.seqList_cons`, `Turing.EvalProg.seqList_append`: determinism, framing, and
  compositional sequencing for `StackProg`.
* `Turing.StackProg.compile_run`: exact step-preserving compilation of `StackProg` into `StackTM`.
* `Turing.StackTM.computesInTimeAndSpace_toMultiTapeTM`: exact linear-time and stack-height space
  simulation of `StackTM` on canonical `Turing.MultiTapeTM`.
* `Turing.StackTM.computableInTimeAndSpace`, `Turing.StackTM.decidableInTimeAndSpace`,
  `Turing.StackTM.computableInPolyTime`: complexity-class bridges from `StackTM` to
  `Turing.MultiTapeTM`.
* `Turing.StackProg.computableInTimeAndSpace`, `Turing.StackProg.computableInPolyTime`: end-to-end
  bridges from `EvalProg` derivations directly to `Turing.MultiTapeTM`.
-/

public section

namespace Turing

/-! ### Stacks, instructions, and small-step stack machines -/

/-- A bank of `k` binary stacks, with the head of each list representing the top of the stack. -/
abbrev Stacks (k : ℕ) : Type := Fin k → List Bool

/-- Initial stack bank placing `input` on stack `r` (top = `input.head?`) and leaving every other
stack empty. -/
@[expose] def initStacks {k : ℕ} (r : Fin k) (input : List Bool) : Stacks k :=
  Function.update (fun _ => []) r input

@[simp] theorem initStacks_self {k : ℕ} (r : Fin k) (input : List Bool) :
    initStacks r input r = input := by
  simp [initStacks]

@[simp] theorem initStacks_ne {k : ℕ} {r i : Fin k} (h : i ≠ r) (input : List Bool) :
    initStacks r input i = [] := by
  simp [initStacks, h]

/-- Single instruction of a deterministic `k`-bit-stack machine over control states `State`. -/
inductive StackInstr (k : ℕ) (State : Type*) where
  /-- Halt execution and report the Boolean flag `flag`. -/
  | halt (flag : Bool)
  /-- Push `bit` onto `stack` and transition to `next`. -/
  | push (stack : Fin k) (bit : Bool) (next : State)
  /-- Pop `stack`: jump to `onEmpty` if empty, or remove the top bit and jump to `onFalse` or
  `onTrue`. -/
  | pop (stack : Fin k) (onEmpty onFalse onTrue : State)
  /-- Inspect the top of `stack` without modifying it and branch to `onEmpty`, `onFalse`, or
  `onTrue`. -/
  | peek (stack : Fin k) (onEmpty onFalse onTrue : State)
  deriving DecidableEq

/-- Deterministic finite-control `k`-bit-stack machine. -/
structure StackTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  initial : State
  /-- Instruction executed at each control state. -/
  instr : State → StackInstr k State

/-- Halted execution result of a `k`-bit-stack machine: the halting flag, final stack bank, and
the exact number of `StackTM` instructions executed (including the halting instruction). -/
@[ext]
structure SimOut (k : ℕ) where
  /-- Boolean flag reported by the `.halt` instruction. -/
  flag : Bool
  /-- Final contents of all `k` binary stacks upon halting. -/
  bank : Stacks k
  /-- Exact number of small-step transitions executed up to and including the `.halt` step. -/
  steps : ℕ

namespace StackTM

variable {k : ℕ} {State : Type*}

/-- Instantaneous configuration of a `k`-bit-stack machine (`state = none` when halted). -/
@[ext]
structure Cfg (k : ℕ) (State : Type*) where
  /-- Current control state, or `none` once halted. -/
  state : Option State
  /-- Halting Boolean flag (`false` while running; set by `.halt`). -/
  flag : Bool
  /-- Current contents of all `k` binary stacks. -/
  bank : Stacks k

/-- Initial configuration of `M` on stack bank `st`. -/
@[expose] def Cfg.init (M : StackTM k State) (st : Stacks k) : Cfg k State :=
  ⟨some M.initial, false, st⟩

/-- Single small-step transition of `M` (halted configurations are fixed points). -/
@[expose] def step (M : StackTM k State) (cfg : Cfg k State) : Cfg k State :=
  match cfg.state with
  | none => cfg
  | some q =>
    match M.instr q with
    | .halt b => { cfg with state := none, flag := b }
    | .push r b next =>
      { cfg with state := some next, bank := Function.update cfg.bank r (b :: cfg.bank r) }
    | .pop r qE q0 q1 =>
      match cfg.bank r with
      | [] => { cfg with state := some qE }
      | b :: rest =>
        { cfg with state := some (cond b q1 q0), bank := Function.update cfg.bank r rest }
    | .peek r qE q0 q1 =>
      match cfg.bank r with
      | [] => { cfg with state := some qE }
      | b :: _ => { cfg with state := some (cond b q1 q0) }

/-- Computable fuel-bounded execution of `M` from state `q` and stack bank `st`. Returns
`some ⟨b, st', t⟩` when `M` halts in `t` instructions (`1 ≤ t ≤ fuel`, counting `.halt b`). -/
@[expose] def run (M : StackTM k State) : ℕ → State → Stacks k → Option (SimOut k)
  | 0, _, _ => none
  | fuel + 1, q, st =>
    match M.instr q with
    | .halt b => some ⟨b, st, 1⟩
    | .push r b next =>
      (M.run fuel next (Function.update st r (b :: st r))).map fun out =>
        { out with steps := out.steps + 1 }
    | .pop r qE q0 q1 =>
      let res :=
        match st r with
        | [] => M.run fuel qE st
        | b :: rest => M.run fuel (cond b q1 q0) (Function.update st r rest)
      res.map fun out => { out with steps := out.steps + 1 }
    | .peek r qE q0 q1 =>
      let res :=
        match st r with
        | [] => M.run fuel qE st
        | b :: _ => M.run fuel (cond b q1 q0) st
      res.map fun out => { out with steps := out.steps + 1 }

/-- Halted configurations are fixed by `StackTM.step`. -/
theorem step_of_halted (M : StackTM k State) {cfg : Cfg k State} (h : cfg.state = none) :
    M.step cfg = cfg := by
  simp [step, h]

/-- Halted configurations are fixed by every iterate of `StackTM.step`. -/
theorem iterate_step_of_halted (M : StackTM k State) {cfg : Cfg k State} (h : cfg.state = none)
    (t : ℕ) : M.step^[t] cfg = cfg :=
  Function.iterate_fixed (M.step_of_halted h) t

/-- One `StackTM` step increases each stack's length by at most `1`. -/
theorem stack_length_step_le (M : StackTM k State) (cfg : Cfg k State) (i : Fin k) :
    ((M.step cfg).bank i).length ≤ (cfg.bank i).length + 1 := by
  rcases cfg with ⟨_ | q, flag, st⟩
  · simp [step]
  · simp only [step]
    cases hi : M.instr q with
    | halt _ => simp
    | push r b _ => by_cases h : i = r <;> simp [h]
    | pop r _ _ _ =>
      cases hst : st r with
      | nil => simp [hst]
      | cons b rest =>
        simp only [hst]
        by_cases h : i = r
        · subst h; simp only [Function.update_self, hst, List.length_cons]; omega
        · simp [Function.update_of_ne h]
    | peek r _ _ _ => cases hst : st r <;> simp [hst]

/-- In `t` `StackTM` steps, each stack's length increases by at most `t`. -/
theorem stack_length_iterate_step_le (M : StackTM k State) (cfg : Cfg k State) (t : ℕ)
    (i : Fin k) : ((M.step^[t] cfg).bank i).length ≤ (cfg.bank i).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (M.stack_length_step_le _ i).trans (Nat.add_le_add_right ih 1)

/-- Fuel monotonicity: once `M.run` halts with `some out`, extra fuel returns the same `SimOut`. -/
theorem run_mono (M : StackTM k State) {fuel₁ fuel₂ : ℕ} (hle : fuel₁ ≤ fuel₂)
    {q : State} {st : Stacks k} {out : SimOut k}
    (h : M.run fuel₁ q st = some out) : M.run fuel₂ q st = some out := by
  induction fuel₁ generalizing fuel₂ q st out with
  | zero => cases h
  | succ n ih =>
    cases fuel₂ with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := Nat.le_of_succ_le_succ hle
      simp only [run] at h ⊢
      cases hi : M.instr q with
      | halt b => simpa only [hi] using h
      | push r b next =>
        simp only [hi, Option.map_eq_some_iff] at h ⊢
        rcases h with ⟨prev, hprev, rfl⟩
        exact ⟨prev, ih hnm hprev, rfl⟩
      | pop r qE q0 q1 =>
        simp only [hi] at h ⊢
        cases hst : st r <;> simp only [hst, Option.map_eq_some_iff] at h ⊢
        all_goals
          rcases h with ⟨prev, hprev, rfl⟩
          exact ⟨prev, ih hnm hprev, rfl⟩
      | peek r qE q0 q1 =>
        simp only [hi] at h ⊢
        cases hst : st r <;> simp only [hst, Option.map_eq_some_iff] at h ⊢
        all_goals
          rcases h with ⟨prev, hprev, rfl⟩
          exact ⟨prev, ih hnm hprev, rfl⟩

/-- Determinism of `StackTM.run`: any two halting runs from `(q, st)` return the same `SimOut`. -/
theorem run_unique (M : StackTM k State) {fuel₁ fuel₂ : ℕ} {q : State} {st : Stacks k}
    {out₁ out₂ : SimOut k} (h₁ : M.run fuel₁ q st = some out₁) (h₂ : M.run fuel₂ q st = some out₂) :
    out₁ = out₂ := by
  have hm₁ := M.run_mono (le_max_left fuel₁ fuel₂) h₁
  have hm₂ := M.run_mono (le_max_right fuel₁ fuel₂) h₂
  exact Option.some.inj (hm₁.symm.trans hm₂)

/-- Shift one non-halting `StackTM.step` off the front of a halting small-step trace. -/
private theorem step_shift_iff {M : StackTM k State} {q q' : State} {st st' : Stacks k}
    {fuel : ℕ} {out : SimOut k}
    (hstep : M.step ⟨some q, false, st⟩ = ⟨some q', false, st'⟩) :
    (1 ≤ out.steps ∧ out.steps ≤ fuel + 1 ∧
      M.step^[out.steps] ⟨some q, false, st⟩ = ⟨none, out.flag, out.bank⟩ ∧
      ∀ s < out.steps, (M.step^[s] ⟨some q, false, st⟩).state.isSome) ↔
    ∃ prev : SimOut k,
      (1 ≤ prev.steps ∧ prev.steps ≤ fuel ∧
        M.step^[prev.steps] ⟨some q', false, st'⟩ = ⟨none, prev.flag, prev.bank⟩ ∧
        ∀ s < prev.steps, (M.step^[s] ⟨some q', false, st'⟩).state.isSome) ∧
      { prev with steps := prev.steps + 1 } = out := by
  constructor
  · rintro ⟨hpos, hle, hend, hlive⟩
    rcases out with ⟨flag, bank, steps⟩
    simp only at hpos hle hend hlive
    cases steps with
    | zero => omega
    | succ t =>
      rw [Function.iterate_succ_apply, hstep] at hend
      have htpos : 1 ≤ t := by
        cases t with
        | zero => simp at hend
        | succ _ => exact Nat.succ_pos _
      refine ⟨⟨flag, bank, t⟩, ⟨htpos, by dsimp only; omega, hend, fun s hs => ?_⟩, rfl⟩
      have h := hlive (s + 1) (Nat.succ_lt_succ hs)
      rwa [Function.iterate_succ_apply, hstep] at h
  · rintro ⟨⟨flag, bank, t⟩, ⟨htpos, htle, hend, hlive⟩, rfl⟩
    simp only at htpos htle hend hlive ⊢
    refine ⟨by omega, by omega, ?_, fun s hs => ?_⟩
    · rw [Function.iterate_succ_apply, hstep]; exact hend
    · cases s with
      | zero => simp
      | succ s =>
        rw [Function.iterate_succ_apply, hstep]
        exact hlive s (Nat.lt_of_succ_lt_succ hs)

private theorem run_eq_some_step {M : StackTM k State} {n : ℕ} {q q' : State}
    {st st' : Stacks k} {out : SimOut k}
    (hstep : M.step ⟨some q, false, st⟩ = ⟨some q', false, st'⟩)
    (ih : ∀ prev : SimOut k, M.run n q' st' = some prev ↔
      1 ≤ prev.steps ∧ prev.steps ≤ n ∧
      M.step^[prev.steps] ⟨some q', false, st'⟩ = ⟨none, prev.flag, prev.bank⟩ ∧
      ∀ s < prev.steps, (M.step^[s] ⟨some q', false, st'⟩).state.isSome) :
    (M.run n q' st').map (fun o => { o with steps := o.steps + 1 }) = some out ↔
      1 ≤ out.steps ∧ out.steps ≤ n + 1 ∧
      M.step^[out.steps] ⟨some q, false, st⟩ = ⟨none, out.flag, out.bank⟩ ∧
      ∀ s < out.steps, (M.step^[s] ⟨some q, false, st⟩).state.isSome := by
  rw [step_shift_iff hstep, Option.map_eq_some_iff]
  exact exists_congr fun prev => and_congr_left fun _ => ih prev

/-- **Small-step soundness and completeness of `StackTM.run`:** `M.run fuel q st = some out` holds
iff `out.steps` is the exact first halting time of `M.step` (within `1 ≤ out.steps ≤ fuel`),
ending in `⟨none, out.flag, out.bank⟩`. -/
theorem run_eq_some_iff (M : StackTM k State) (fuel : ℕ) (q : State)
    (st : Stacks k) (out : SimOut k) :
    M.run fuel q st = some out ↔
      1 ≤ out.steps ∧ out.steps ≤ fuel ∧
      M.step^[out.steps] ⟨some q, false, st⟩ = ⟨none, out.flag, out.bank⟩ ∧
      ∀ s < out.steps, (M.step^[s] ⟨some q, false, st⟩).state.isSome := by
  induction fuel generalizing q st out with
  | zero =>
    simp only [run, reduceCtorEq, false_iff]
    omega
  | succ n ih =>
    simp only [run]
    cases hi : M.instr q with
    | halt b =>
      constructor
      · intro h; cases h
        refine ⟨le_rfl, Nat.succ_pos n, by simp [step, hi], fun s hs => ?_⟩
        simp only at hs
        obtain rfl : s = 0 := by omega
        simp
      · rintro ⟨hpos, _, hend, hlive⟩
        have ht1 : out.steps = 1 := by
          by_contra hne
          have h1 := hlive 1 (by omega)
          simp [step, hi] at h1
        rw [ht1, Function.iterate_one] at hend
        simp only [step, hi, Cfg.mk.injEq, true_and] at hend
        rcases out with ⟨flag, bank, steps⟩
        simp only at ht1 hend
        subst ht1; rcases hend with ⟨rfl, rfl⟩; rfl
    | push r b next =>
      exact run_eq_some_step (by simp [step, hi]) (ih next _)
    | pop r qE q0 q1 | peek r qE q0 q1 =>
      cases hst : st r <;> simp only [hst] <;>
        exact run_eq_some_step (by simp [step, hi, hst]) (ih _ _)

end StackTM

/-! ### Structured stack programs (`StackProg`), big-step semantics, and compiler -/

/-- Structured imperative DSL over `k` binary stacks. -/
inductive StackProg (k : ℕ) where
  /-- Do nothing (0 instructions). -/
  | nop
  /-- Push `bit` onto `stack` (1 instruction). -/
  | push (stack : Fin k) (bit : Bool)
  /-- Pop `stack` and execute `onEmpty`, `onFalse`, or `onTrue`. -/
  | popBranch (stack : Fin k) (onEmpty onFalse onTrue : StackProg k)
  /-- Peek at the top of `stack` (without popping) and execute `onEmpty`, `onFalse`, or `onTrue`. -/
  | peekBranch (stack : Fin k) (onEmpty onFalse onTrue : StackProg k)
  /-- Execute `first` followed by `second`. -/
  | seq (first second : StackProg k)
  /-- Repeatedly pop `stack` and execute `onFalse` or `onTrue` until `stack` is empty. -/
  | whilePop (stack : Fin k) (onFalse onTrue : StackProg k)
  deriving DecidableEq

namespace StackProg

/-- Right-associated sequential composition of a list of stack programs. -/
@[expose] def seqList {k : ℕ} : List (StackProg k) → StackProg k
  | [] => .nop
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- Number of non-halting `StackTM` states emitted when compiling `p`. -/
@[expose] def size {k : ℕ} : StackProg k → ℕ
  | .nop => 0
  | .push _ _ => 1
  | .popBranch _ pE p0 p1 => 1 + pE.size + p0.size + p1.size
  | .peekBranch _ pE p0 p1 => 1 + pE.size + p0.size + p1.size
  | .seq p₁ p₂ => p₁.size + p₂.size
  | .whilePop _ p0 p1 => 1 + p0.size + p1.size

/-- Syntactic frame predicate: every stack accessed by `p` satisfies `P`. -/
@[expose] def OnlyTouches {k : ℕ} (P : Fin k → Prop) : StackProg k → Prop
  | .nop => True
  | .push r _ => P r
  | .popBranch r pE p0 p1 => P r ∧ pE.OnlyTouches P ∧ p0.OnlyTouches P ∧ p1.OnlyTouches P
  | .peekBranch r pE p0 p1 => P r ∧ pE.OnlyTouches P ∧ p0.OnlyTouches P ∧ p1.OnlyTouches P
  | .seq p₁ p₂ => p₁.OnlyTouches P ∧ p₂.OnlyTouches P
  | .whilePop r p0 p1 => P r ∧ p0.OnlyTouches P ∧ p1.OnlyTouches P

/-- Monotonicity of `OnlyTouches` in the stack predicate. -/
theorem OnlyTouches.mono {k : ℕ} {P Q : Fin k → Prop} (hPQ : ∀ r, P r → Q r)
    {p : StackProg k} (h : p.OnlyTouches P) : p.OnlyTouches Q := by
  induction p with
  | nop => trivial
  | push r _ => exact hPQ r h
  | popBranch r _ _ _ ihE ih0 ih1 => exact ⟨hPQ r h.1, ihE h.2.1, ih0 h.2.2.1, ih1 h.2.2.2⟩
  | peekBranch r _ _ _ ihE ih0 ih1 => exact ⟨hPQ r h.1, ihE h.2.1, ih0 h.2.2.1, ih1 h.2.2.2⟩
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | whilePop r _ _ ih0 ih1 => exact ⟨hPQ r h.1, ih0 h.2.1, ih1 h.2.2⟩

/-- `seqList ps` touches only stacks touched by its elements. -/
theorem onlyTouches_seqList {k : ℕ} (P : Fin k → Prop) :
    ∀ ps : List (StackProg k), (∀ p ∈ ps, p.OnlyTouches P) → (seqList ps).OnlyTouches P
  | [], _ => trivial
  | [p], h => h p List.mem_cons_self
  | p₁ :: p₂ :: rest, h =>
    ⟨h p₁ List.mem_cons_self,
     onlyTouches_seqList P (p₂ :: rest) fun q hq => h q (List.mem_cons_of_mem p₁ hq)⟩

end StackProg

/-- Big-step operational semantics for `StackProg k`, tracking the exact number of `StackTM`
instructions executed by `StackProg.compile`. -/
inductive EvalProg {k : ℕ} : StackProg k → Stacks k → Stacks k → ℕ → Prop where
  | nop (st : Stacks k) :
      EvalProg .nop st st 0
  | push (r : Fin k) (b : Bool) (st : Stacks k) :
      EvalProg (.push r b) st (Function.update st r (b :: st r)) 1
  | popEmpty (r : Fin k) (pE p0 p1 : StackProg k) (st st' : Stacks k) (t : ℕ) :
      st r = [] → EvalProg pE st st' t →
      EvalProg (.popBranch r pE p0 p1) st st' (t + 1)
  | popCons (r : Fin k) (pE p0 p1 : StackProg k) (st st' : Stacks k)
      (b : Bool) (rest : List Bool) (t : ℕ) :
      st r = b :: rest → EvalProg (cond b p1 p0) (Function.update st r rest) st' t →
      EvalProg (.popBranch r pE p0 p1) st st' (t + 1)
  | peekEmpty (r : Fin k) (pE p0 p1 : StackProg k) (st st' : Stacks k) (t : ℕ) :
      st r = [] → EvalProg pE st st' t →
      EvalProg (.peekBranch r pE p0 p1) st st' (t + 1)
  | peekCons (r : Fin k) (pE p0 p1 : StackProg k) (st st' : Stacks k)
      (b : Bool) (rest : List Bool) (t : ℕ) :
      st r = b :: rest → EvalProg (cond b p1 p0) st st' t →
      EvalProg (.peekBranch r pE p0 p1) st st' (t + 1)
  | seq (p₁ p₂ : StackProg k) (st st₁ st₂ : Stacks k) (t₁ t₂ : ℕ) :
      EvalProg p₁ st st₁ t₁ → EvalProg p₂ st₁ st₂ t₂ →
      EvalProg (.seq p₁ p₂) st st₂ (t₁ + t₂)
  | whileEmpty (r : Fin k) (p0 p1 : StackProg k) (st : Stacks k) :
      st r = [] → EvalProg (.whilePop r p0 p1) st st 1
  | whileCons (r : Fin k) (p0 p1 : StackProg k) (st st₁ st₂ : Stacks k)
      (b : Bool) (rest : List Bool) (t₁ t₂ : ℕ) :
      st r = b :: rest →
      EvalProg (cond b p1 p0) (Function.update st r rest) st₁ t₁ →
      EvalProg (.whilePop r p0 p1) st₁ st₂ t₂ →
      EvalProg (.whilePop r p0 p1) st st₂ (1 + t₁ + t₂)

namespace EvalProg

/-- Frame theorem: stacks outside `OnlyTouches P` are unchanged by `EvalProg`. -/
theorem preserves_outside {k : ℕ} {P : Fin k → Prop} {p : StackProg k}
    {st st' : Stacks k} {t : ℕ} (hFrame : p.OnlyTouches P) (hEval : EvalProg p st st' t) :
    ∀ idx : Fin k, ¬ P idx → st' idx = st idx := by
  induction hEval with
  | nop _ => intro _ _; rfl
  | push r b st =>
    intro idx hOut
    have hne : idx ≠ r := fun h => hOut (h ▸ hFrame)
    exact Function.update_of_ne hne (b :: st r) st
  | popEmpty _ _ _ _ _ _ _ _ _ ih => intro idx hOut; exact ih hFrame.2.1 idx hOut
  | popCons r pE p0 p1 st _ b rest _ _ _ ih =>
    intro idx hOut
    have hb : (cond b p1 p0).OnlyTouches P := by
      cases b <;> [exact hFrame.2.2.1; exact hFrame.2.2.2]
    have hne : idx ≠ r := fun h => hOut (h ▸ hFrame.1)
    rw [ih hb idx hOut, Function.update_of_ne hne rest st]
  | peekEmpty _ _ _ _ _ _ _ _ _ ih => intro idx hOut; exact ih hFrame.2.1 idx hOut
  | peekCons _ _ p0 p1 _ _ b _ _ _ _ ih =>
    intro idx hOut
    have hb : (cond b p1 p0).OnlyTouches P := by
      cases b <;> [exact hFrame.2.2.1; exact hFrame.2.2.2]
    exact ih hb idx hOut
  | seq _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro idx hOut; rw [ih2 hFrame.2 idx hOut, ih1 hFrame.1 idx hOut]
  | whileEmpty _ _ _ _ _ => intro _ _; rfl
  | whileCons r p0 p1 st _ _ b rest _ _ _ _ _ ihBody ihLoop =>
    intro idx hOut
    have hb : (cond b p1 p0).OnlyTouches P := by cases b <;> [exact hFrame.2.1; exact hFrame.2.2]
    have hne : idx ≠ r := fun h => hOut (h ▸ hFrame.1)
    rw [ihLoop hFrame idx hOut, ihBody hb idx hOut, Function.update_of_ne hne rest st]

/-- Cons composition law for `StackProg.seqList`. -/
theorem seqList_cons {k : ℕ} {p : StackProg k} {ps : List (StackProg k)}
    {st₀ st₁ st₂ : Stacks k} {t₁ t₂ : ℕ}
    (h₁ : EvalProg p st₀ st₁ t₁) (h₂ : EvalProg (StackProg.seqList ps) st₁ st₂ t₂) :
    EvalProg (StackProg.seqList (p :: ps)) st₀ st₂ (t₁ + t₂) := by
  cases ps with
  | nil =>
    cases h₂
    simpa [StackProg.seqList] using h₁
  | cons p₂ rest =>
    exact .seq p (StackProg.seqList (p₂ :: rest)) st₀ st₁ st₂ t₁ t₂ h₁ h₂

/-- Append composition law for `StackProg.seqList`. -/
theorem seqList_append {k : ℕ} :
    ∀ {ps₁ ps₂ : List (StackProg k)} {st₀ st₁ st₂ : Stacks k} {t₁ t₂ : ℕ},
      EvalProg (StackProg.seqList ps₁) st₀ st₁ t₁ →
      EvalProg (StackProg.seqList ps₂) st₁ st₂ t₂ →
      EvalProg (StackProg.seqList (ps₁ ++ ps₂)) st₀ st₂ (t₁ + t₂)
  | [], _, _, _, _, _, _, h₁, h₂ => by cases h₁; simpa using h₂
  | [p], _, _, _, _, _, _, h₁, h₂ => seqList_cons h₁ h₂
  | p₁ :: p₂ :: rest, ps₂, _, _, _, _, _, h₁, h₂ => by
    cases h₁ with
    | seq _ _ _ stMid _ ta tb ha hb =>
      rw [Nat.add_assoc]
      exact seqList_cons ha (seqList_append hb h₂)

end EvalProg

/-! ### Compiling `StackProg` to `StackTM` -/

namespace StackProg

private def blockEntry {k : ℕ} (p : StackProg k) (base exitQ : ℕ) : ℕ :=
  if p.size = 0 then exitQ else base

private theorem blockEntry_lt {k nQ : ℕ} (p : StackProg k) (base exitQ : ℕ)
    (hRange : base + p.size ≤ nQ) (hExit : exitQ < nQ) :
    blockEntry p base exitQ < nQ := by
  unfold blockEntry; split <;> omega

private def blockBranchInstr {k nQ : ℕ} (isPop : Bool) (r : Fin k) (pE p0 p1 : StackProg k)
    (base exitQ : ℕ) (hRange : base + (1 + pE.size + p0.size + p1.size) ≤ nQ)
    (hExit : exitQ < nQ) (recE rec0 rec1 : ℕ → StackInstr k (Fin nQ)) (q : ℕ) :
    StackInstr k (Fin nQ) :=
  let bE := base + 1
  let b0 := bE + pE.size
  let b1 := b0 + p0.size
  if q = base then
    let qE : Fin nQ := ⟨blockEntry pE bE exitQ, blockEntry_lt pE bE exitQ (by omega) hExit⟩
    let q0 : Fin nQ := ⟨blockEntry p0 b0 exitQ, blockEntry_lt p0 b0 exitQ (by omega) hExit⟩
    let q1 : Fin nQ := ⟨blockEntry p1 b1 exitQ, blockEntry_lt p1 b1 exitQ (by omega) hExit⟩
    cond isPop (.pop r qE q0 q1) (.peek r qE q0 q1)
  else if q < b0 then recE q
  else if q < b1 then rec0 q
  else rec1 q

private def blockInstr {k nQ : ℕ} :
    (p : StackProg k) → (base exitQ : ℕ) →
    base + p.size ≤ nQ → exitQ < nQ → ℕ → StackInstr k (Fin nQ)
  | .nop, _, _, _, _, _ => .halt true
  | .push r b, _, exitQ, _, hExit, _ => .push r b ⟨exitQ, hExit⟩
  | .seq p₁ p₂, base, exitQ, hRange, hExit, q =>
    let mid := base + p₁.size
    have hR2 : mid + p₂.size ≤ nQ := by simp only [size] at hRange; omega
    let e2 := blockEntry p₂ mid exitQ
    have he2 : e2 < nQ := blockEntry_lt p₂ mid exitQ hR2 hExit
    if q < mid then blockInstr p₁ base e2 (by omega) he2 q
    else blockInstr p₂ mid exitQ hR2 hExit q
  | .popBranch r pE p0 p1, base, exitQ, hRange, hExit, q =>
    have hR : base + (1 + pE.size + p0.size + p1.size) ≤ nQ := by simpa only [size] using hRange
    blockBranchInstr true r pE p0 p1 base exitQ hR hExit
      (blockInstr pE (base + 1) exitQ (by omega) hExit)
      (blockInstr p0 (base + 1 + pE.size) exitQ (by omega) hExit)
      (blockInstr p1 (base + 1 + pE.size + p0.size) exitQ (by omega) hExit) q
  | .peekBranch r pE p0 p1, base, exitQ, hRange, hExit, q =>
    have hR : base + (1 + pE.size + p0.size + p1.size) ≤ nQ := by simpa only [size] using hRange
    blockBranchInstr false r pE p0 p1 base exitQ hR hExit
      (blockInstr pE (base + 1) exitQ (by omega) hExit)
      (blockInstr p0 (base + 1 + pE.size) exitQ (by omega) hExit)
      (blockInstr p1 (base + 1 + pE.size + p0.size) exitQ (by omega) hExit) q
  | .whilePop r p0 p1, base, exitQ, hRange, hExit, q =>
    let b0 := base + 1
    let b1 := b0 + p0.size
    have hBase : base < nQ := by simp only [size] at hRange; omega
    have hR0 : b0 + p0.size ≤ nQ := by simp only [size] at hRange; omega
    have hR1 : b1 + p1.size ≤ nQ := by simp only [size] at hRange; omega
    if q = base then
      .pop r ⟨exitQ, hExit⟩
        ⟨blockEntry p0 b0 base, blockEntry_lt p0 b0 base hR0 hBase⟩
        ⟨blockEntry p1 b1 base, blockEntry_lt p1 b1 base hR1 hBase⟩
    else if q < b1 then blockInstr p0 b0 base hR0 hBase q
    else blockInstr p1 b1 base hR1 hBase q

/-- Compile a structured stack program `p : StackProg k` into a `StackTM k (Fin (p.size + 1))`
that halts with flag `haltFlag` after executing `p`. -/
def compile {k : ℕ} (p : StackProg k) (haltFlag : Bool := true) : StackTM k (Fin (p.size + 1)) where
  initial := ⟨0, Nat.succ_pos _⟩
  instr q :=
    if q.val < p.size then
      blockInstr p 0 p.size (by omega) (Nat.lt_succ_self _) q.val
    else
      .halt haltFlag

private def ImplementsBlock {k nQ : ℕ} (M : StackTM k (Fin nQ)) (p : StackProg k)
    (base exitQ : ℕ) (hRange : base + p.size ≤ nQ) (hExit : exitQ < nQ) : Prop :=
  ∀ (q : ℕ) (_ : base ≤ q) (_ : q < base + p.size),
    M.instr ⟨q, by omega⟩ = blockInstr p base exitQ hRange hExit q

private theorem impl_branch {k nQ : ℕ} {M : StackTM k (Fin nQ)} {isPop : Bool}
    {r : Fin k} {pE p0 p1 : StackProg k} {base exitQ : ℕ}
    {hRange : base + (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1)).size ≤ nQ}
    {hExit : exitQ < nQ}
    (hImpl : ImplementsBlock M (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1))
      base exitQ hRange hExit) :
    ImplementsBlock M pE (base + 1) exitQ
      (by cases isPop <;> (simp only [cond, size] at hRange; omega)) hExit ∧
    ImplementsBlock M p0 (base + 1 + pE.size) exitQ
      (by cases isPop <;> (simp only [cond, size] at hRange; omega)) hExit ∧
    ImplementsBlock M p1 (base + 1 + pE.size + p0.size) exitQ
      (by cases isPop <;> (simp only [cond, size] at hRange; omega)) hExit := by
  cases isPop
  all_goals
    simp only [cond] at hRange hImpl
    have hSz : base + (1 + pE.size + p0.size + p1.size) ≤ nQ := by
      simpa only [size] using hRange
    refine ⟨fun q hq1 hq2 => ?_, fun q hq1 hq2 => ?_, fun q hq1 hq2 => ?_⟩
    · simpa [blockInstr, blockBranchInstr, show q ≠ base by omega,
        show q < base + 1 + pE.size by omega] using hImpl q (by omega) (by simp only [size]; omega)
    · simpa [blockInstr, blockBranchInstr, show q ≠ base by omega,
        show ¬ q < base + 1 + pE.size by omega,
        show q < base + 1 + pE.size + p0.size by omega] using
          hImpl q (by omega) (by simp only [size]; omega)
    · simpa [blockInstr, blockBranchInstr, show q ≠ base by omega,
        show ¬ q < base + 1 + pE.size by omega,
        show ¬ q < base + 1 + pE.size + p0.size by omega] using
          hImpl q (by omega) (by simp only [size]; omega)

private theorem impl_seq {k nQ : ℕ} {M : StackTM k (Fin nQ)} {p₁ p₂ : StackProg k}
    {base exitQ : ℕ} {hRange : base + (seq p₁ p₂).size ≤ nQ} {hExit : exitQ < nQ}
    (hImpl : ImplementsBlock M (.seq p₁ p₂) base exitQ hRange hExit) :
    let mid := base + p₁.size
    have hR2 : mid + p₂.size ≤ nQ := by simp only [size] at hRange; omega
    let e2 := blockEntry p₂ mid exitQ
    have he2 : e2 < nQ := blockEntry_lt p₂ mid exitQ hR2 hExit
    ImplementsBlock M p₁ base e2 (by simp only [size] at hRange; omega) he2 ∧
    ImplementsBlock M p₂ mid exitQ hR2 hExit := by
  simp only [size] at hRange
  refine ⟨fun q hq1 hq2 => ?_, fun q hq1 hq2 => ?_⟩
  · simpa [blockInstr, hq2] using hImpl q hq1 (by simp only [size]; omega)
  · simpa [blockInstr, show ¬ q < base + p₁.size by omega] using
      hImpl q (by omega) (by simp only [size]; omega)

private theorem impl_while {k nQ : ℕ} {M : StackTM k (Fin nQ)} {r : Fin k} {p0 p1 : StackProg k}
    {base exitQ : ℕ} {hRange : base + (whilePop r p0 p1).size ≤ nQ} {hExit : exitQ < nQ}
    (hImpl : ImplementsBlock M (.whilePop r p0 p1) base exitQ hRange hExit) :
    have hBase : base < nQ := by simp only [size] at hRange; omega
    ImplementsBlock M p0 (base + 1) base (by simp only [size] at hRange; omega) hBase ∧
    ImplementsBlock M p1 (base + 1 + p0.size) base
      (by simp only [size] at hRange; omega) hBase := by
  simp only [size] at hRange
  refine ⟨fun q hq1 hq2 => ?_, fun q hq1 hq2 => ?_⟩
  · simpa [blockInstr, show q ≠ base by omega, hq2] using
      hImpl q (by omega) (by simp only [size]; omega)
  · simpa [blockInstr, show q ≠ base by omega, show ¬ q < base + 1 + p0.size by omega] using
      hImpl q (by omega) (by simp only [size]; omega)

private theorem blockEntry_of_pos {k nQ : ℕ} (p : StackProg k) (base exitQ : ℕ)
    (hRange : base + p.size ≤ nQ) (hExit : exitQ < nQ) (hpos : 0 < p.size) :
    (⟨blockEntry p base exitQ, blockEntry_lt p base exitQ hRange hExit⟩ : Fin nQ) =
      ⟨base, by omega⟩ :=
  Fin.ext (by simp [blockEntry, Nat.ne_of_gt hpos])

private theorem sim_branch_empty {k nQ : ℕ} {M : StackTM k (Fin nQ)} {isPop : Bool}
    {r : Fin k} {pE p0 p1 : StackProg k} {st : Stacks k} {t base exitQ rem : ℕ}
    {out : SimOut k} (hEmpty : st r = [])
    {hRange : base + (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1)).size ≤ nQ}
    {hExit : exitQ < nQ}
    (hImpl : ImplementsBlock M (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1))
      base exitQ hRange hExit)
    (ih : ∀ (b : ℕ) (hR : b + pE.size ≤ nQ), ImplementsBlock M pE b exitQ hR hExit →
      M.run (t + rem) ⟨blockEntry pE b exitQ, blockEntry_lt pE b exitQ hR hExit⟩ st =
        some { out with steps := out.steps + t }) :
    M.run (t + 1 + rem)
      ⟨blockEntry (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1)) base exitQ,
        blockEntry_lt _ base exitQ hRange hExit⟩ st =
      some { out with steps := out.steps + (t + 1) } := by
  have hSub := ih (base + 1) _ (impl_branch (isPop := isPop) hImpl).1
  cases isPop
  all_goals
    have hIns := hImpl base le_rfl (by simp [size])
    rw [blockEntry_of_pos _ base exitQ hRange hExit (by simp [size]),
      show t + 1 + rem = t + rem + 1 by omega]
    simp [StackTM.run, hIns, blockInstr, blockBranchInstr, hEmpty, hSub, Nat.add_assoc]

private theorem sim_branch_cons {k nQ : ℕ} {M : StackTM k (Fin nQ)} {isPop : Bool}
    {r : Fin k} {pE p0 p1 : StackProg k} {st : Stacks k} {b : Bool} {rest : List Bool}
    {t base exitQ rem : ℕ} {out : SimOut k} (hCons : st r = b :: rest)
    {hRange : base + (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1)).size ≤ nQ}
    {hExit : exitQ < nQ}
    (hImpl : ImplementsBlock M (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1))
      base exitQ hRange hExit)
    (ih : ∀ (bBase : ℕ) (hR : bBase + (cond b p1 p0).size ≤ nQ),
      ImplementsBlock M (cond b p1 p0) bBase exitQ hR hExit →
      M.run (t + rem) ⟨blockEntry (cond b p1 p0) bBase exitQ, blockEntry_lt _ bBase exitQ hR hExit⟩
        (cond isPop (Function.update st r rest) st) =
          some { out with steps := out.steps + t }) :
    M.run (t + 1 + rem)
      ⟨blockEntry (cond isPop (popBranch r pE p0 p1) (peekBranch r pE p0 p1)) base exitQ,
        blockEntry_lt _ base exitQ hRange hExit⟩ st =
      some { out with steps := out.steps + (t + 1) } := by
  obtain ⟨_, hI0, hI1⟩ := impl_branch (isPop := isPop) hImpl
  cases isPop
  all_goals
    have hIns := hImpl base le_rfl (by simp [size])
    rw [blockEntry_of_pos _ base exitQ hRange hExit (by simp [size]),
      show t + 1 + rem = t + rem + 1 by omega]
    cases b
    · have hSub := ih (base + 1 + pE.size) _ hI0
      simp only [Bool.cond_false, Bool.cond_true] at hSub
      rw [StackTM.run, hIns]
      simp only [blockInstr, blockBranchInstr, ↓reduceIte, Bool.cond_false, Bool.cond_true, hCons,
        hSub, Option.map_some]
      exact congrArg some (SimOut.ext rfl rfl (by dsimp only; omega))
    · have hSub := ih (base + 1 + pE.size + p0.size) _ hI1
      simp only [Bool.cond_false, Bool.cond_true] at hSub
      rw [StackTM.run, hIns]
      simp only [blockInstr, blockBranchInstr, ↓reduceIte, Bool.cond_false, Bool.cond_true, hCons,
        hSub, Option.map_some]
      exact congrArg some (SimOut.ext rfl rfl (by dsimp only; omega))

private theorem sim_while_cons {k nQ : ℕ} {M : StackTM k (Fin nQ)} {r : Fin k}
    {p0 p1 : StackProg k} {st : Stacks k} {b : Bool} {rest : List Bool}
    {t₁ t₂ base exitQ rem : ℕ} {out : SimOut k} (hCons : st r = b :: rest)
    {hRange : base + (whilePop r p0 p1).size ≤ nQ} {hExit : exitQ < nQ}
    (hImpl : ImplementsBlock M (.whilePop r p0 p1) base exitQ hRange hExit)
    (ihBody : ∀ (bBase : ℕ) (hR : bBase + (cond b p1 p0).size ≤ nQ) (hB : base < nQ),
      ImplementsBlock M (cond b p1 p0) bBase base hR hB →
      M.run (t₁ + (t₂ + rem))
        ⟨blockEntry (cond b p1 p0) bBase base, blockEntry_lt _ bBase base hR hB⟩
        (Function.update st r rest) = some { out with steps := out.steps + t₂ + t₁ }) :
    M.run (1 + t₁ + t₂ + rem)
      ⟨blockEntry (.whilePop r p0 p1) base exitQ, blockEntry_lt _ base exitQ hRange hExit⟩ st =
      some { out with steps := out.steps + (1 + t₁ + t₂) } := by
  have hIns := hImpl base le_rfl (by simp [size])
  obtain ⟨hI0, hI1⟩ := impl_while hImpl
  rw [blockEntry_of_pos _ base exitQ hRange hExit (by simp [size])]
  rw [show 1 + t₁ + t₂ + rem = t₁ + (t₂ + rem) + 1 by omega]
  cases b
  · have hB := ihBody (base + 1) _ _ hI0
    simp only [Bool.cond_false] at hB
    rw [StackTM.run, hIns]; simp only [blockInstr, ↓reduceIte, hCons, Bool.cond_false]
    rw [hB, Option.map_some]
    exact congrArg some (SimOut.ext rfl rfl (by dsimp only; omega))
  · have hB := ihBody (base + 1 + p0.size) _ _ hI1
    simp only [Bool.cond_true] at hB
    rw [StackTM.run, hIns]; simp only [blockInstr, ↓reduceIte, hCons, Bool.cond_true]
    rw [hB, Option.map_some]
    exact congrArg some (SimOut.ext rfl rfl (by dsimp only; omega))

private theorem evalProg_simulates {k nQ : ℕ} (M : StackTM k (Fin nQ))
    {p : StackProg k} {st st' : Stacks k} {t : ℕ} (hEval : EvalProg p st st' t) :
    ∀ (base exitQ : ℕ) (hRange : base + p.size ≤ nQ) (hExit : exitQ < nQ),
      ImplementsBlock M p base exitQ hRange hExit →
      ∀ (rem : ℕ) (out : SimOut k),
        M.run rem ⟨exitQ, hExit⟩ st' = some out →
        M.run (t + rem) ⟨blockEntry p base exitQ, blockEntry_lt p base exitQ hRange hExit⟩ st =
          some { out with steps := out.steps + t } := by
  induction hEval with
  | nop _ => intro _ _ _ _ _ _ _ hCont; simpa [blockEntry, size] using hCont
  | push r b st =>
    intro base exitQ hRange hExit hImpl rem out hCont
    have hIns := hImpl base le_rfl (by simp [size])
    rw [blockEntry_of_pos _ base exitQ hRange hExit (by simp [size]), Nat.add_comm 1 rem]
    simp [StackTM.run, hIns, blockInstr, hCont]
  | popEmpty _ _ _ _ _ _ _ hE _ ih =>
    intro _ _ _ hEx hImpl rem out hCont
    exact sim_branch_empty (isPop := true) hE hImpl fun b hR hI => ih b _ hR hEx hI rem out hCont
  | popCons _ _ _ _ _ _ _ _ _ hC _ ih =>
    intro _ _ _ hEx hImpl rem out hCont
    exact sim_branch_cons (isPop := true) hC hImpl fun b hR hI => ih b _ hR hEx hI rem out hCont
  | peekEmpty _ _ _ _ _ _ _ hE _ ih =>
    intro _ _ _ hEx hImpl rem out hCont
    exact sim_branch_empty (isPop := false) hE hImpl fun b hR hI => ih b _ hR hEx hI rem out hCont
  | peekCons _ _ _ _ _ _ _ _ _ hC _ ih =>
    intro _ _ _ hEx hImpl rem out hCont
    exact sim_branch_cons (isPop := false) hC hImpl fun b hR hI => ih b _ hR hEx hI rem out hCont
  | seq p₁ p₂ st st₁ st₂ t₁ t₂ _ _ ih1 ih2 =>
    intro base exitQ hRange hExit hImpl rem out hCont
    obtain ⟨hI1, hI2⟩ := impl_seq hImpl
    have hRun2 := ih2 (base + p₁.size) exitQ _ hExit hI2 rem out hCont
    have hRun1 := ih1 base (blockEntry p₂ (base + p₁.size) exitQ) _ _ hI1 (t₂ + rem) _ hRun2
    have hEnt : (⟨blockEntry (.seq p₁ p₂) base exitQ,
        blockEntry_lt (.seq p₁ p₂) base exitQ hRange hExit⟩ : Fin nQ) =
        ⟨blockEntry p₁ base (blockEntry p₂ (base + p₁.size) exitQ),
          blockEntry_lt p₁ base (blockEntry p₂ (base + p₁.size) exitQ)
            (by simp only [size] at hRange; omega)
            (blockEntry_lt p₂ (base + p₁.size) exitQ (by simp only [size] at hRange; omega)
              hExit)⟩ := by
      apply Fin.ext; simp only [blockEntry, size]
      by_cases h1 : p₁.size = 0 <;> by_cases h2 : p₂.size = 0 <;> simp [h1, h2]
    rw [hEnt, Nat.add_assoc, hRun1]
    exact congrArg some (SimOut.ext rfl rfl (by dsimp only; omega))
  | whileEmpty r p0 p1 st hEmpty =>
    intro base exitQ hRange hExit hImpl rem out hCont
    have hIns := hImpl base le_rfl (by simp [size])
    rw [blockEntry_of_pos _ base exitQ hRange hExit (by simp [size]), Nat.add_comm 1 rem]
    simp [StackTM.run, hIns, blockInstr, hEmpty, hCont]
  | whileCons _ _ _ _ _ _ _ _ _ t₂ hC _ _ ihBody ihLoop =>
    intro base exitQ hRange hExit hImpl rem out hCont
    have hLoop := ihLoop base exitQ hRange hExit hImpl rem out hCont
    rw [blockEntry_of_pos _ base exitQ hRange hExit (by simp [size])] at hLoop
    exact sim_while_cons hC hImpl fun bBase hR hB hI =>
      ihBody bBase base hR hB hI (t₂ + rem) _ hLoop

/-- **Exact soundness of `StackProg.compile`:** an `EvalProg p st st' t` derivation executes on
`p.compile haltFlag` in exactly `t + 1` steps, halting with flag `haltFlag` and stacks `st'`. -/
theorem compile_run {k : ℕ} (p : StackProg k) (haltFlag : Bool)
    {st st' : Stacks k} {t : ℕ} (h : EvalProg p st st' t) :
    (p.compile haltFlag).run (t + 1) (p.compile haltFlag).initial st =
      some ⟨haltFlag, st', t + 1⟩ := by
  have hRange : 0 + p.size ≤ p.size + 1 := by omega
  have hExit : p.size < p.size + 1 := Nat.lt_succ_self _
  have hImpl : ImplementsBlock (p.compile haltFlag) p 0 p.size hRange hExit := fun q _ hq2 => by
    simp only [Nat.zero_add] at hq2
    simp [compile, hq2]
  have hCont : (p.compile haltFlag).run 1 ⟨p.size, hExit⟩ st' = some ⟨haltFlag, st', 1⟩ := by
    simp [StackTM.run, compile]
  have hSim := evalProg_simulates (p.compile haltFlag) h 0 p.size hRange hExit hImpl 1 _ hCont
  have hEnt : (⟨blockEntry p 0 p.size, blockEntry_lt p 0 p.size hRange hExit⟩ :
      Fin (p.size + 1)) = (p.compile haltFlag).initial := by
    apply Fin.ext; unfold blockEntry; split <;> [assumption; rfl]
  rw [hEnt] at hSim
  simpa [Nat.add_comm] using hSim

end StackProg

/-- Big-step evaluation of `StackProg` is deterministic in both final stacks and step count. -/
theorem EvalProg.deterministic {k : ℕ} {p : StackProg k} {st st₁ st₂ : Stacks k} {t₁ t₂ : ℕ}
    (h₁ : EvalProg p st st₁ t₁) (h₂ : EvalProg p st st₂ t₂) : st₁ = st₂ ∧ t₁ = t₂ := by
  have heq := (p.compile true).run_unique (p.compile_run true h₁) (p.compile_run true h₂)
  exact ⟨congrArg SimOut.bank heq, Nat.succ.inj (congrArg SimOut.steps heq)⟩

/-! ### Direct linear-overhead compilation `StackTM` → canonical `Turing.MultiTapeTM` -/

/-- Output mode when compiling a `StackTM k` into a canonical binary `Turing.MultiTapeTM`. -/
inductive StackOutput (k : ℕ) where
  /-- Emit the single halting flag `[out.flag]` (matching `Cslib.encBool`). -/
  | flag
  /-- Pop and emit stack `r` top-to-bottom (`out.bank r`). -/
  | stack (r : Fin k)
  deriving DecidableEq

namespace StackOutput

/-- Output bit string selected by `out` from a halted `SimOut`. -/
@[expose] def read {k : ℕ} : StackOutput k → SimOut k → List Bool
  | .flag, res => [res.flag]
  | .stack r, res => res.bank r

/-- Upper bound on the number of `MultiTapeTM` steps taken by `StackTM.toMultiTapeTM` on an input
of length `inputLen` for a `StackTM` run halting with `res`. -/
@[expose] def simTime {k : ℕ} (out : StackOutput k) (inputLen : ℕ) (res : SimOut k) : ℕ :=
  match out with
  | .flag => 3 * inputLen + 2 * res.steps + 2
  | .stack r => 3 * inputLen + 2 * res.steps + (res.bank r).length + 3

end StackOutput

namespace StackTM

variable {k : ℕ} {State : Type*}

/-- Control states of the binary `MultiTapeTM` simulating a `k`-bit-stack machine. -/
inductive SimState (k : ℕ) (State : Type*) where
  /-- Scan right to the end of the read-only input tape. -/
  | loadScan
  /-- Read one input symbol while moving left, advancing `inputStack`'s head to write it. -/
  | loadCopy
  /-- Write `b` at the newly advanced top cell of `inputStack` and step the input head left. -/
  | loadWrite (b : Bool)
  /-- Simulate the `StackTM` instruction at control state `q`. -/
  | exec (q : State)
  /-- Second step of `.push r b next`: write `b` at the advanced top cell of tape `r`. -/
  | pushWrite (r : Fin k) (b : Bool) (next : State)
  /-- Pop and emit stack `r` top-to-bottom onto the write-only output tape. -/
  | emit (r : Fin k)
  deriving DecidableEq

instance SimState.instFinite [Finite State] : Finite (SimState k State) := by
  refine Finite.of_injective
    (fun s : SimState k State =>
      (match s with
      | .loadScan => none
      | .loadCopy => some none
      | .loadWrite b => some (some (.inl b))
      | .exec q => some (some (.inr (.inl q)))
      | .pushWrite r b nq => some (some (.inr (.inr (.inl (r, b, nq)))))
      | .emit r => some (some (.inr (.inr (.inr r)))) :
        Option (Option (Bool ⊕ State ⊕ (Fin k × Bool × State) ⊕ Fin k)))) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

private def singleTapeAction (r : Fin k) (w : Option (Option Bool)) (d : SignType) :
    Fin k → Option (Option Bool) × SignType :=
  Function.update (fun _ => (none, 0)) r (w, d)

/-- Compile a `k`-bit-stack machine `M` into a canonical binary `MultiTapeTM k Bool _` with one
work tape per stack. It loads the read-only input onto `inputStack`, simulates each `StackTM`
instruction in at most 2 steps, and emits output according to `out`. -/
def toMultiTapeTM (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k) :
    MultiTapeTM k Bool (SimState k State) :=
  MultiTapeTM.ofTr .loadScan fun s inp ws =>
    match s with
    | .loadScan =>
      match inp with
      | some _ => ⟨.pos, fun _ => (none, 0), none, some .loadScan⟩
      | none => ⟨.neg, fun _ => (none, 0), none, some .loadCopy⟩
    | .loadCopy =>
      match inp with
      | some b => ⟨0, singleTapeAction inputStack none .pos, none, some (.loadWrite b)⟩
      | none => ⟨0, fun _ => (none, 0), none, some (.exec M.initial)⟩
    | .loadWrite b =>
      ⟨.neg, singleTapeAction inputStack (some (some b)) 0, none, some .loadCopy⟩
    | .exec q =>
      match M.instr q with
      | .halt b =>
        match out with
        | .flag => ⟨0, fun _ => (none, 0), some b, none⟩
        | .stack r => ⟨0, fun _ => (none, 0), none, some (.emit r)⟩
      | .push r b next =>
        ⟨0, singleTapeAction r none .pos, none, some (.pushWrite r b next)⟩
      | .pop r qE q0 q1 =>
        match ws r with
        | none => ⟨0, fun _ => (none, 0), none, some (.exec qE)⟩
        | some b => ⟨0, singleTapeAction r (some none) .neg, none, some (.exec (cond b q1 q0))⟩
      | .peek r qE q0 q1 =>
        match ws r with
        | none => ⟨0, fun _ => (none, 0), none, some (.exec qE)⟩
        | some b => ⟨0, fun _ => (none, 0), none, some (.exec (cond b q1 q0))⟩
    | .pushWrite r b next =>
      ⟨0, singleTapeAction r (some (some b)) 0, none, some (.exec next)⟩
    | .emit r =>
      match ws r with
      | none => ⟨0, fun _ => (none, 0), none, none⟩
      | some b => ⟨0, singleTapeAction r (some none) .neg, some b, some (.emit r)⟩

/-! #### Tape representation of binary stacks -/

private def stackTape (xs : List Bool) (z : ℤ) : Option Bool :=
  if 1 ≤ z then xs.reverse[(z - 1).toNat]? else none

private lemma stackTape_nil : stackTape [] = fun _ => none := by
  funext z; simp [stackTape]

private lemma stackTape_head (xs : List Bool) : stackTape xs (xs.length : ℤ) = xs.head? := by
  cases xs with
  | nil => simp [stackTape]
  | cons b rest =>
    simp only [stackTape, List.length_cons, List.reverse_cons, List.head?_cons]
    have h1 : (1 : ℤ) ≤ (rest.length + 1 : ℕ) := by omega
    simp only [h1, ↓reduceIte]
    have hidx : ((rest.length + 1 : ℕ) - 1 : ℤ).toNat = rest.reverse.length := by
      simp only [List.length_reverse]; omega
    rw [hidx, List.getElem?_append_right le_rfl]
    simp

private lemma stackTape_cons_ne (b : Bool) (xs : List Bool) {z : ℤ}
    (hz : z ≠ (xs.length : ℤ) + 1) : stackTape (b :: xs) z = stackTape xs z := by
  simp only [stackTape, List.reverse_cons]
  split_ifs with h1
  · by_cases hlt : (z - 1).toNat < xs.length
    · rw [List.getElem?_append_left (by simpa using hlt)]
    · have hlen1 : (xs.reverse ++ [b]).length ≤ (z - 1).toNat := by
        simp only [List.length_append, List.length_singleton, List.length_reverse]; omega
      have hlen2 : xs.reverse.length ≤ (z - 1).toNat := by simp only [List.length_reverse]; omega
      rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]
  · rfl

private lemma update_stackTape_push (xs : List Bool) (b : Bool) :
    Function.update (stackTape xs) ((xs.length : ℤ) + 1) (some b) = stackTape (b :: xs) := by
  funext z
  by_cases hz : z = (xs.length : ℤ) + 1
  · subst hz
    have h := stackTape_head (b :: xs)
    simpa [List.length_cons] using h.symm
  · rw [Function.update_of_ne hz, stackTape_cons_ne b xs hz]

private lemma update_stackTape_pop (b : Bool) (xs : List Bool) :
    Function.update (stackTape (b :: xs)) ((xs.length : ℤ) + 1) none = stackTape xs := by
  funext z
  by_cases hz : z = (xs.length : ℤ) + 1
  · subst hz
    rw [Function.update_self]
    simp only [stackTape, show (1 : ℤ) ≤ (xs.length : ℤ) + 1 by omega, ↓reduceIte]
    exact (List.getElem?_eq_none (by simp only [List.length_reverse]; omega)).symm
  · rw [Function.update_of_ne hz, stackTape_cons_ne b xs hz]

private def stackCfg (input : List Bool) (q : Option (SimState k State))
    (inputPos : Fin (input.length + 2)) (st : Stacks k) (output : List Bool) :
    Turing.Cfg k Bool (SimState k State) input where
  state := q
  inputPos := inputPos
  workTapes i := stackTape (st i)
  workTapePos i := (st i).length
  output := output

private lemma workTapeSymbols_stackCfg (input : List Bool) (q : Option (SimState k State))
    (pos : Fin (input.length + 2)) (st : Stacks k) (output : List Bool) (i : Fin k) :
    (stackCfg input q pos st output).workTapeSymbols i = (st i).head? :=
  stackTape_head (st i)

private lemma initCfg_eq_stackCfg (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) :
    (M.toMultiTapeTM inputStack out).initCfg input =
      stackCfg input (some .loadScan) 1 (fun _ => []) [] := by
  ext i z
  · rfl
  · rfl
  · simp [MultiTapeNTM.initCfg, stackCfg, stackTape_nil]
  · simp [MultiTapeNTM.initCfg, stackCfg]
  · rfl

private lemma step_singleTape_moveRight (input : List Bool) (s : SimState k State)
    (pos pos' : Fin (input.length + 2)) (st : Stacks k) (output : List Bool) (r : Fin k)
    (q' : Option (SimState k State)) (dIn : SignType) (hpos : moveInputPos pos dIn = pos') :
    (⟨dIn, singleTapeAction r none .pos, none, q'⟩ : Action k Bool (SimState k State)).apply
      (stackCfg input (some s) pos st output) =
      { stackCfg input q' pos' st output with
        workTapePos := Function.update (fun i => ((st i).length : ℤ)) r ((st r).length + 1) } := by
  refine Turing.Cfg.ext rfl hpos (funext fun i => funext fun z => ?_) (funext fun i => ?_)
    (by simp [Action.apply, stackCfg])
  · by_cases hi : i = r <;> simp [Action.apply, singleTapeAction, stackCfg, hi]
  · by_cases hi : i = r <;> simp [Action.apply, singleTapeAction, stackCfg, hi]

private lemma step_singleTape_write (input : List Bool) (s : SimState k State)
    (pos pos' : Fin (input.length + 2)) (st : Stacks k) (output : List Bool) (r : Fin k)
    (b : Bool) (q' : Option (SimState k State)) (dIn : SignType)
    (hpos : moveInputPos pos dIn = pos') :
    (⟨dIn, singleTapeAction r (some (some b)) 0, none, q'⟩ :
      Action k Bool (SimState k State)).apply
      { stackCfg input (some s) pos st output with
        workTapePos := Function.update (fun i => ((st i).length : ℤ)) r ((st r).length + 1) } =
      stackCfg input q' pos' (Function.update st r (b :: st r)) output := by
  refine Turing.Cfg.ext rfl hpos (funext fun i => funext fun z => ?_) (funext fun i => ?_)
    (by simp [Action.apply, stackCfg])
  · by_cases hi : i = r
    · subst hi; simp [Action.apply, singleTapeAction, stackCfg, update_stackTape_push]
    · simp [Action.apply, singleTapeAction, stackCfg, hi]
  · by_cases hi : i = r
    · subst hi; simp [Action.apply, singleTapeAction, stackCfg]
    · simp [Action.apply, singleTapeAction, stackCfg, hi]

private lemma step_singleTape_pop (input : List Bool) (s : SimState k State)
    (pos : Fin (input.length + 2)) (st : Stacks k) (output : List Bool) (r : Fin k) (b : Bool)
    (rest : List Bool) (hsr : st r = b :: rest) (em : Option Bool)
    (q' : Option (SimState k State)) :
    (⟨0, singleTapeAction r (some none) .neg, em, q'⟩ : Action k Bool (SimState k State)).apply
      (stackCfg input (some s) pos st output) =
      stackCfg input q' pos (Function.update st r rest) (output ++ em.toList) := by
  refine Turing.Cfg.ext rfl (moveInputPos_zero pos)
    (funext fun i => funext fun z => ?_) (funext fun i => ?_) rfl
  · by_cases hi : i = r
    · subst hi
      have hupd := update_stackTape_pop b rest
      simp only [Action.apply, singleTapeAction, Function.update_self, stackCfg, hsr,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      exact congrFun hupd z
    · simp [Action.apply, singleTapeAction, stackCfg, hi]
  · by_cases hi : i = r
    · subst hi
      simp only [Action.apply, singleTapeAction, Function.update_self, stackCfg, hsr,
        List.length_cons, Nat.cast_add, Nat.cast_one, SignType.neg_eq_neg_one, SignType.coe_neg,
        SignType.coe_one]
      omega
    · simp [Action.apply, singleTapeAction, stackCfg, hi]

/-! #### Phase 1: loading the read-only input onto `inputStack` -/

private lemma step_moveInput_only (input : List Bool) (s : SimState k State)
    (pos pos' : Fin (input.length + 2)) (dIn : SignType) (q' : Option (SimState k State))
    (hpos : moveInputPos pos dIn = pos') :
    (⟨dIn, fun _ => (none, 0), none, q'⟩ : Action k Bool (SimState k State)).apply
      (stackCfg input (some s) pos (fun _ => []) []) =
      stackCfg input q' pos' (fun _ => []) [] :=
  Turing.Cfg.ext rfl hpos rfl (funext fun _ => by simp [Action.apply, stackCfg])
    (by simp [Action.apply, stackCfg])

private lemma loadScan_step (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) {j : ℕ} (hj : j ≤ input.length) :
    (M.toMultiTapeTM inputStack out).step
      (stackCfg input (some .loadScan) ⟨1 + j, by omega⟩ (fun _ => []) []) =
      if hlt : j < input.length then
        stackCfg input (some .loadScan) ⟨1 + (j + 1), by omega⟩ (fun _ => []) []
      else
        stackCfg input (some .loadCopy) ⟨input.length, by omega⟩ (fun _ => []) [] := by
  split_ifs with hlt
  · have hsym := inputSymbolInner (cfg := stackCfg (k := k) (State := State) input (some .loadScan)
      ⟨1 + j, by omega⟩ (fun _ => []) []) j rfl hlt
    rw [MultiTapeTM.step_of_state rfl, hsym]
    simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr]
    refine step_moveInput_only input .loadScan _ _ .pos _ ?_
    rw [moveInputPos_pos_of_ne_right _ (by dsimp; omega)]
    exact Fin.ext (by dsimp; omega)
  · have hsym := inputSymbol_eq_none_of_boundary (cfg := stackCfg (k := k) (State := State) input
      (some .loadScan) ⟨1 + j, by omega⟩ (fun _ => []) []) (Or.inr (by simp [stackCfg]; omega))
    rw [MultiTapeTM.step_of_state rfl, hsym]
    simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr]
    refine step_moveInput_only input .loadScan _ _ .neg _ ?_
    rw [moveInputPos_neg_of_ne_left _ (by intro h0; have := congrArg Fin.val h0; simp at this)]
    exact Fin.ext (by dsimp; omega)

private lemma runFrom_loadScan (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) :
    ∀ (rem j : ℕ) (_ : j + rem = input.length),
      let tm := M.toMultiTapeTM inputStack out
      let c0 := stackCfg (State := State) input (some .loadScan) ⟨1 + j, by omega⟩ (fun _ => []) []
      tm.runFrom c0 (rem + 1) =
        stackCfg input (some .loadCopy) ⟨input.length, by omega⟩ (fun _ => []) [] ∧
      ∀ m ≤ rem + 1, ∀ i, (tm.runFrom c0 m).workTapePos i = 0 := by
  intro rem
  induction rem with
  | zero =>
    intro j hj
    have hstep := loadScan_step M inputStack out input (j := j) (by omega)
    simp only [show ¬ j < input.length by omega, ↓reduceDIte] at hstep
    refine ⟨by simpa [MultiTapeTM.runFrom_one] using hstep, fun m hm i => ?_⟩
    cases m with
    | zero => simp [MultiTapeTM.runFrom, stackCfg]
    | succ m =>
      obtain rfl : m = 0 := by omega
      rw [MultiTapeTM.runFrom_one, hstep]; rfl
  | succ rem ih =>
    intro j hj
    have hstep := loadScan_step M inputStack out input (j := j) (by omega)
    simp only [show j < input.length by omega, ↓reduceDIte] at hstep
    obtain ⟨hEnd, hPos⟩ := ih (j + 1) (by omega)
    refine ⟨?_, fun m hm i => ?_⟩
    · rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, MultiTapeTM.runFrom_add,
        MultiTapeTM.runFrom_one, hstep]
      exact hEnd
    · cases m with
      | zero => simp [MultiTapeTM.runFrom, stackCfg]
      | succ m =>
        rw [show m + 1 = 1 + m by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstep]
        exact hPos m (by omega) i

private lemma loadCopy_step_cons (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input pref suff : List Bool) (b : Bool) (hsuff : pref ++ [b] ++ suff = input) :
    have hlen : pref.length + 1 + suff.length = input.length := by
      have := congrArg List.length hsuff; simp at this; omega
    let tm := M.toMultiTapeTM inputStack out
    let c0 := stackCfg (State := State) input (some .loadCopy)
      ⟨(pref ++ [b]).length, by simp; omega⟩ (initStacks inputStack suff) []
    tm.runFrom c0 2 =
      stackCfg input (some .loadCopy) ⟨pref.length, by omega⟩
        (initStacks inputStack (b :: suff)) [] ∧
    ∀ i, (tm.step c0).workTapePos i ∈ Finset.Icc (0 : ℤ) (input.length : ℤ) := by
  have hlen : pref.length + 1 + suff.length = input.length := by
    have := congrArg List.length hsuff; simp at this; omega
  have hsym : (stackCfg (State := State) input (some .loadCopy)
      ⟨(pref ++ [b]).length, by simp; omega⟩ (initStacks inputStack suff) []).inputSymbol =
      some b := by
    have h1 := inputSymbolInner (cfg := stackCfg (State := State) input (some .loadCopy)
      ⟨(pref ++ [b]).length, by simp; omega⟩ (initStacks inputStack suff) []) pref.length
      (by simp [stackCfg]; omega) (by omega)
    have hget : input[pref.length]'(by omega) = b := by subst hsuff; simp
    rwa [hget] at h1
  have hstep1 : (M.toMultiTapeTM inputStack out).step
      (stackCfg input (some .loadCopy) ⟨(pref ++ [b]).length, by simp; omega⟩
        (initStacks inputStack suff) []) =
      { stackCfg input (some (.loadWrite b)) ⟨(pref ++ [b]).length, by simp; omega⟩
          (initStacks inputStack suff) [] with
        workTapePos := Function.update (fun i => ((initStacks inputStack suff i).length : ℤ))
          inputStack ((initStacks inputStack suff inputStack).length + 1) } := by
    rw [MultiTapeTM.step_of_state rfl, hsym]
    simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr]
    exact step_singleTape_moveRight input _ _ _ _ [] inputStack _ 0 (moveInputPos_zero _)
  have hstep2 : (M.toMultiTapeTM inputStack out).step
      { stackCfg input (some (.loadWrite b)) ⟨(pref ++ [b]).length, by simp; omega⟩
          (initStacks inputStack suff) [] with
        workTapePos := Function.update (fun i => ((initStacks inputStack suff i).length : ℤ))
          inputStack ((initStacks inputStack suff inputStack).length + 1) } =
      stackCfg input (some .loadCopy) ⟨pref.length, by omega⟩
        (initStacks inputStack (b :: suff)) [] := by
    rw [MultiTapeTM.step_of_state rfl]
    simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr]
    have hupd : Function.update (initStacks inputStack suff) inputStack
        (b :: initStacks inputStack suff inputStack) = initStacks inputStack (b :: suff) := by
      simp [initStacks]
    rw [← hupd]
    refine step_singleTape_write input _ _ _ _ [] inputStack b _ .neg ?_
    rw [moveInputPos_neg_of_ne_left _ (by intro h0; have := congrArg Fin.val h0; simp at this)]
    exact Fin.ext (by simp)
  refine ⟨by rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_one, hstep1, hstep2], fun i => ?_⟩
  rw [hstep1]
  simp only [Finset.mem_Icc]
  by_cases hi : i = inputStack
  · simp only [hi, Function.update_self, initStacks_self]; omega
  · simp [hi]

private lemma runFrom_loadCopy (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) :
    ∀ (pref suff : List Bool) (hsuff : pref ++ suff = input),
      let tm := M.toMultiTapeTM inputStack out
      let c0 := stackCfg (State := State) input (some .loadCopy)
        ⟨pref.length, by have := congrArg List.length hsuff; simp at this; omega⟩
        (initStacks inputStack suff) []
      tm.runFrom c0 (2 * pref.length + 1) =
        stackCfg input (some (.exec M.initial)) 0 (initStacks inputStack input) [] ∧
      ∀ m ≤ 2 * pref.length + 1, ∀ i,
        (tm.runFrom c0 m).workTapePos i ∈ Finset.Icc (0 : ℤ) (input.length : ℤ) := by
  intro pref
  induction pref using List.reverseRecOn with
  | nil =>
    intro suff hsuff; subst hsuff
    have hsym := inputSymbol_eq_none_of_boundary (cfg := stackCfg (State := State) suff
      (some .loadCopy) 0 (initStacks inputStack suff) []) (Or.inl rfl)
    have hstep : (M.toMultiTapeTM inputStack out).step
        (stackCfg suff (some .loadCopy) 0 (initStacks inputStack suff) []) =
        stackCfg suff (some (.exec M.initial)) 0 (initStacks inputStack suff) [] := by
      rw [MultiTapeTM.step_of_state rfl, hsym]
      simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr]
      ext i z <;> simp [Action.apply, stackCfg]
    have hlen : ∀ i, ((initStacks inputStack suff i).length : ℤ) ≤ suff.length := fun i => by
      by_cases hi : i = inputStack <;> simp [hi]
    refine ⟨by simpa [MultiTapeTM.runFrom_one] using hstep, fun m hm i => ?_⟩
    simp only [List.nil_append, List.length_nil] at hm ⊢
    cases m with
    | zero => simp [MultiTapeTM.runFrom, stackCfg, hlen i]
    | succ m =>
      obtain rfl : m = 0 := by omega
      have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (suff.length + 2)) = 0 := rfl
      rw [MultiTapeTM.runFrom_one, h0, hstep]
      simp [stackCfg, hlen i]
  | append_singleton pref b ih =>
    intro suff hsuff
    obtain ⟨h2, hmid⟩ := loadCopy_step_cons M inputStack out input pref suff b hsuff
    obtain ⟨hEnd, hPos⟩ := ih (b :: suff) (by simpa [List.append_assoc] using hsuff)
    have hlen : pref.length + 1 + suff.length = input.length := by
      have := congrArg List.length hsuff; simp at this; omega
    refine ⟨?_, fun m hm i => ?_⟩
    · rw [show 2 * (pref ++ [b]).length + 1 = 2 + (2 * pref.length + 1) by simp; omega,
        MultiTapeTM.runFrom_add, h2]
      exact hEnd
    · rcases m with _ | _ | m
      · simp only [MultiTapeTM.runFrom, Function.iterate_zero_apply, stackCfg, Finset.mem_Icc]
        by_cases hi : i = inputStack
        · simp only [hi, initStacks_self]; omega
        · simp [hi]
      · simpa [MultiTapeTM.runFrom_one] using hmid i
      · rw [show m + 2 = 2 + m by omega, MultiTapeTM.runFrom_add, h2]
        exact hPos m (by simp at hm; omega) i

private lemma runFrom_load (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) :
    let tm := M.toMultiTapeTM inputStack out
    tm.runFrom (tm.initCfg input) (3 * input.length + 2) =
      stackCfg input (some (.exec M.initial)) 0 (initStacks inputStack input) [] ∧
    ∀ m ≤ 3 * input.length + 2, ∀ i,
      (tm.runFrom (tm.initCfg input) m).workTapePos i ∈ Finset.Icc (0 : ℤ) (input.length : ℤ) := by
  intro tm
  have hinit : tm.initCfg input =
      stackCfg input (some .loadScan) ⟨1 + 0, by omega⟩ (fun _ => []) [] :=
    initCfg_eq_stackCfg M inputStack out input
  obtain ⟨hScanEnd, hScanPos⟩ := runFrom_loadScan M inputStack out input input.length 0 (by omega)
  have hnil : (fun _ : Fin k => ([] : List Bool)) = initStacks inputStack [] := by
    funext i; by_cases hi : i = inputStack <;> simp [hi]
  obtain ⟨hCopyEnd, hCopyPos⟩ := runFrom_loadCopy M inputStack out input input [] (by simp)
  rw [← hnil] at hCopyEnd hCopyPos
  refine ⟨?_, fun m hm i => ?_⟩
  · rw [hinit, show 3 * input.length + 2 = (input.length + 1) + (2 * input.length + 1) by omega,
      MultiTapeTM.runFrom_add, hScanEnd]
    exact hCopyEnd
  · rw [hinit]
    rcases le_or_gt m (input.length + 1) with hm1 | hm2
    · rw [hScanPos m hm1 i]; simp
    · rw [show m = (input.length + 1) + (m - (input.length + 1)) by omega,
        MultiTapeTM.runFrom_add, hScanEnd]
      exact hCopyPos (m - (input.length + 1)) (by omega) i

/-! #### Phase 3: emitting a stack top-to-bottom -/

private lemma runFrom_emit (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) (r : Fin k) :
    ∀ (xs : List Bool) (st : Stacks k), st r = xs → ∀ (acc : List Bool),
      let tm := M.toMultiTapeTM inputStack out
      let c0 := stackCfg (State := State) input (some (.emit r)) 0 st acc
      tm.runFrom c0 (xs.length + 1) =
        stackCfg input none 0 (Function.update st r []) (acc ++ xs) ∧
      ∀ m ≤ xs.length + 1, ∀ i,
        (tm.runFrom c0 m).workTapePos i ∈ Finset.Icc (0 : ℤ) ((st i).length : ℤ) := by
  intro xs
  induction xs with
  | nil =>
    intro st hsr acc
    have hupd : Function.update st r [] = st := Function.update_eq_self_iff.mpr hsr.symm
    have hstep : (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.emit r)) 0 st acc) =
        stackCfg input none 0 (Function.update st r []) (acc ++ []) := by
      rw [MultiTapeTM.step_of_state rfl]
      simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr, workTapeSymbols_stackCfg, hsr, List.head?_nil]
      rw [hupd]
      ext i z <;> simp [Action.apply, stackCfg]
    refine ⟨by simpa [MultiTapeTM.runFrom_one] using hstep, fun m hm i => ?_⟩
    cases m with
    | zero => simp [MultiTapeTM.runFrom, stackCfg]
    | succ m =>
      simp only [List.length_nil] at hm
      obtain rfl : m = 0 := by omega
      rw [MultiTapeTM.runFrom_one, hstep, hupd]
      simp [stackCfg]
  | cons b rest ih =>
    intro st hsr acc
    have hstep : (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.emit r)) 0 st acc) =
        stackCfg input (some (.emit r)) 0 (Function.update st r rest) (acc ++ [b]) := by
      rw [MultiTapeTM.step_of_state rfl]
      simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr, workTapeSymbols_stackCfg, hsr, List.head?_cons]
      exact step_singleTape_pop input _ 0 st acc r b rest hsr (some b) (some (.emit r))
    obtain ⟨hEnd, hPos⟩ :=
      ih (Function.update st r rest) (Function.update_self r rest st) (acc ++ [b])
    refine ⟨?_, fun m hm i => ?_⟩
    · rw [show (b :: rest).length + 1 = 1 + (rest.length + 1) by simp; omega,
        MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstep]
      simpa [List.append_assoc] using hEnd
    · cases m with
      | zero => simp [MultiTapeTM.runFrom, stackCfg]
      | succ m =>
        rw [show m + 1 = 1 + m by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstep]
        have hm' := hPos m (by simp at hm; omega) i
        simp only [Finset.mem_Icc] at hm' ⊢
        refine ⟨hm'.1, hm'.2.trans ?_⟩
        by_cases hi : i = r
        · subst hi; simp [hsr]
        · simp [hi]

/-! #### Phase 2: step-by-step simulation of `StackTM` instructions -/

private lemma exec_push_steps (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) {q next : State} {r : Fin k} {b : Bool} (hi : M.instr q = .push r b next)
    (st : Stacks k) :
    let tm := M.toMultiTapeTM inputStack out
    let c0 := stackCfg (State := State) input (some (.exec q)) 0 st []
    let st₁ := Function.update st r (b :: st r)
    tm.runFrom c0 2 = stackCfg input (some (.exec next)) 0 st₁ [] ∧
    ∀ i, (tm.step c0).workTapePos i = (st₁ i).length := by
  have h1 : (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.exec q)) 0 st []) =
      { stackCfg input (some (.pushWrite r b next)) 0 st [] with
        workTapePos := Function.update (fun i => ((st i).length : ℤ)) r ((st r).length + 1) } := by
    rw [MultiTapeTM.step_of_state rfl]
    simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr, hi]
    exact step_singleTape_moveRight input _ 0 0 st [] r _ 0 (moveInputPos_zero 0)
  have h2 : (M.toMultiTapeTM inputStack out).step
      { stackCfg input (some (.pushWrite r b next)) 0 st [] with
        workTapePos := Function.update (fun i => ((st i).length : ℤ)) r ((st r).length + 1) } =
      stackCfg input (some (.exec next)) 0 (Function.update st r (b :: st r)) [] := by
    rw [MultiTapeTM.step_of_state rfl]
    simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr]
    exact step_singleTape_write input _ 0 0 st [] r b _ 0 (moveInputPos_zero 0)
  refine ⟨by rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_one, h1, h2], fun i => ?_⟩
  rw [h1]
  by_cases hir : i = r <;> simp [hir]

private lemma exec_pop_step (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) {q qE q0 q1 : State} {r : Fin k} (hi : M.instr q = .pop r qE q0 q1)
    (st : Stacks k) :
    (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.exec q)) 0 st []) =
      match st r with
      | [] => stackCfg input (some (.exec qE)) 0 st []
      | b :: rest =>
        stackCfg input (some (.exec (cond b q1 q0))) 0 (Function.update st r rest) [] := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr, hi, workTapeSymbols_stackCfg]
  cases hsr : st r with
  | nil =>
    simp only [List.head?_nil]
    ext i z <;> simp [Action.apply, stackCfg]
  | cons b rest =>
    simp only [List.head?_cons]
    simpa using step_singleTape_pop input _ 0 st [] r b rest hsr none (some (.exec (cond b q1 q0)))

private lemma exec_peek_step (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) {q qE q0 q1 : State} {r : Fin k} (hi : M.instr q = .peek r qE q0 q1)
    (st : Stacks k) :
    (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.exec q)) 0 st []) =
      match st r with
      | [] => stackCfg input (some (.exec qE)) 0 st []
      | b :: _ => stackCfg input (some (.exec (cond b q1 q0))) 0 st [] := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr, hi, workTapeSymbols_stackCfg]
  cases st r with
  | nil =>
    simp only [List.head?_nil]
    ext i z <;> simp [Action.apply, stackCfg]
  | cons b rest =>
    simp only [List.head?_cons]
    ext i z <;> simp [Action.apply, stackCfg]

private def postExecCfg (input : List Bool) (out : StackOutput k) (res : SimOut k) :
    Turing.Cfg k Bool (SimState k State) input :=
  match out with
  | .flag => stackCfg input none 0 res.bank [res.flag]
  | .stack r => stackCfg input (some (.emit r)) 0 res.bank []

private lemma exec_halt_step (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) {q : State} {b : Bool} (hi : M.instr q = .halt b) (st : Stacks k) :
    (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.exec q)) 0 st []) =
      postExecCfg input out ⟨b, st, 1⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [toMultiTapeTM, MultiTapeTM.tr_ofTr, hi, postExecCfg]
  cases out with
  | flag => ext i z <;> simp [Action.apply, stackCfg]
  | stack r => ext i z <;> simp [Action.apply, stackCfg]

private lemma runFrom_exec_step1 {M : StackTM k State} {inputStack : Fin k} {out : StackOutput k}
    {input : List Bool} {q q' : State} {st st' : Stacks k} {prev : SimOut k} {S : ℕ}
    (hstepM : M.step ⟨some q, false, st⟩ = ⟨some q', false, st'⟩)
    (hstepTM : (M.toMultiTapeTM inputStack out).step (stackCfg input (some (.exec q)) 0 st []) =
      stackCfg input (some (.exec q')) 0 st' [])
    (hS : ∀ s ≤ prev.steps + 1, ∀ i,
      ((M.step^[s] ⟨some q, false, st⟩).bank i).length ≤ S)
    (hih : (∀ s ≤ prev.steps, ∀ i, ((M.step^[s] ⟨some q', false, st'⟩).bank i).length ≤ S) →
      ∃ d ≤ 2 * prev.steps,
        (M.toMultiTapeTM inputStack out).runFrom (stackCfg input (some (.exec q')) 0 st' []) d =
          postExecCfg input out prev ∧
        ∀ m ≤ d, ∀ i,
          ((M.toMultiTapeTM inputStack out).runFrom
            (stackCfg input (some (.exec q')) 0 st' []) m).workTapePos i ∈
              Finset.Icc (0 : ℤ) (S : ℤ)) :
    ∃ d ≤ 2 * (prev.steps + 1),
      (M.toMultiTapeTM inputStack out).runFrom (stackCfg input (some (.exec q)) 0 st []) d =
        postExecCfg input out { prev with steps := prev.steps + 1 } ∧
      ∀ m ≤ d, ∀ i,
        ((M.toMultiTapeTM inputStack out).runFrom
          (stackCfg input (some (.exec q)) 0 st []) m).workTapePos i ∈
            Finset.Icc (0 : ℤ) (S : ℤ) := by
  obtain ⟨d, hd, hEnd, hPos⟩ := hih fun s hs i => by
    have h := hS (s + 1) (Nat.succ_le_succ hs) i
    rwa [Function.iterate_succ_apply, hstepM] at h
  refine ⟨1 + d, by omega, ?_, fun m hm i => ?_⟩
  · rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstepTM]
    simpa [postExecCfg] using hEnd
  · cases m with
    | zero =>
      have h0 : (st i).length ≤ S := by simpa using hS 0 (Nat.zero_le _) i
      simp [MultiTapeTM.runFrom, stackCfg, h0]
    | succ m =>
      rw [show m + 1 = 1 + m by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstepTM]
      exact hPos m (by omega) i

private lemma runFrom_exec_push {M : StackTM k State} {inputStack : Fin k} {out : StackOutput k}
    {input : List Bool} {q next : State} {r : Fin k} {b : Bool} {st : Stacks k}
    {prev : SimOut k} {S : ℕ} (hi : M.instr q = .push r b next)
    (hS : ∀ s ≤ prev.steps + 1, ∀ i, ((M.step^[s] ⟨some q, false, st⟩).bank i).length ≤ S)
    (hih : (∀ s ≤ prev.steps, ∀ i,
        ((M.step^[s] ⟨some next, false, Function.update st r (b :: st r)⟩).bank i).length ≤ S) →
      ∃ d ≤ 2 * prev.steps,
        (M.toMultiTapeTM inputStack out).runFrom
          (stackCfg input (some (.exec next)) 0 (Function.update st r (b :: st r)) []) d =
          postExecCfg input out prev ∧
        ∀ m ≤ d, ∀ i,
          ((M.toMultiTapeTM inputStack out).runFrom
            (stackCfg input (some (.exec next)) 0 (Function.update st r (b :: st r)) [])
            m).workTapePos i ∈ Finset.Icc (0 : ℤ) (S : ℤ)) :
    ∃ d ≤ 2 * (prev.steps + 1),
      (M.toMultiTapeTM inputStack out).runFrom (stackCfg input (some (.exec q)) 0 st []) d =
        postExecCfg input out { prev with steps := prev.steps + 1 } ∧
      ∀ m ≤ d, ∀ i,
        ((M.toMultiTapeTM inputStack out).runFrom
          (stackCfg input (some (.exec q)) 0 st []) m).workTapePos i ∈
            Finset.Icc (0 : ℤ) (S : ℤ) := by
  have hstepM : M.step ⟨some q, false, st⟩ =
      ⟨some next, false, Function.update st r (b :: st r)⟩ := by simp [step, hi]
  obtain ⟨h2, hmid⟩ := exec_push_steps M inputStack out input hi st
  obtain ⟨d, hd, hEnd, hPos⟩ := hih fun s hs i => by
    have h := hS (s + 1) (Nat.succ_le_succ hs) i
    rwa [Function.iterate_succ_apply, hstepM] at h
  refine ⟨2 + d, by omega, ?_, fun m hm i => ?_⟩
  · rw [MultiTapeTM.runFrom_add, h2]; simpa [postExecCfg] using hEnd
  · rcases m with _ | _ | m
    · have h0 : (st i).length ≤ S := by simpa using hS 0 (Nat.zero_le _) i
      simp [MultiTapeTM.runFrom, stackCfg, h0]
    · have h1 : ((Function.update st r (b :: st r)) i).length ≤ S := by
        simpa [Function.iterate_one, hstepM] using hS 1 (by omega) i
      simp [MultiTapeTM.runFrom_one, hmid i, h1]
    · rw [show m + 2 = 2 + m by omega, MultiTapeTM.runFrom_add, h2]
      exact hPos m (by omega) i

private lemma runFrom_exec (M : StackTM k State) (inputStack : Fin k) (out : StackOutput k)
    (input : List Bool) {S : ℕ} :
    ∀ (fuel : ℕ) (q : State) (st : Stacks k) (res : SimOut k),
      M.run fuel q st = some res →
      (∀ s ≤ res.steps, ∀ i, ((M.step^[s] ⟨some q, false, st⟩).bank i).length ≤ S) →
      ∃ d ≤ 2 * res.steps,
        (M.toMultiTapeTM inputStack out).runFrom (stackCfg input (some (.exec q)) 0 st []) d =
          postExecCfg input out res ∧
        ∀ m ≤ d, ∀ i,
          ((M.toMultiTapeTM inputStack out).runFrom
            (stackCfg input (some (.exec q)) 0 st []) m).workTapePos i ∈
              Finset.Icc (0 : ℤ) (S : ℤ) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro q st res hrun hS
    simp only [run] at hrun
    cases hi : M.instr q with
    | halt b =>
      simp only [hi, Option.some.injEq] at hrun; subst hrun
      have hst := exec_halt_step M inputStack out input hi st
      refine ⟨1, by simp, by simpa [MultiTapeTM.runFrom_one] using hst, fun m hm i => ?_⟩
      have h0 : (st i).length ≤ S := by simpa using hS 0 (Nat.zero_le _) i
      cases m with
      | zero => simp [MultiTapeTM.runFrom, stackCfg, h0]
      | succ m =>
        obtain rfl : m = 0 := by omega
        rw [MultiTapeTM.runFrom_one, hst]
        cases out <;> simp [postExecCfg, stackCfg, h0]
    | push r b next =>
      simp only [hi, Option.map_eq_some_iff] at hrun
      rcases hrun with ⟨prev, hprev, rfl⟩
      exact runFrom_exec_push hi hS (ih next _ prev hprev)
    | pop r qE q0 q1 =>
      simp only [hi] at hrun
      cases hsr : st r with
      | nil =>
        simp only [hsr, Option.map_eq_some_iff] at hrun
        rcases hrun with ⟨prev, hprev, rfl⟩
        exact runFrom_exec_step1 (by simp [step, hi, hsr])
          (by simpa [hsr] using exec_pop_step M inputStack out input hi st) hS (ih qE st prev hprev)
      | cons b rest =>
        simp only [hsr, Option.map_eq_some_iff] at hrun
        rcases hrun with ⟨prev, hprev, rfl⟩
        exact runFrom_exec_step1 (by simp [step, hi, hsr])
          (by simpa [hsr] using exec_pop_step M inputStack out input hi st) hS
          (ih (cond b q1 q0) _ prev hprev)
    | peek r qE q0 q1 =>
      simp only [hi] at hrun
      cases hsr : st r with
      | nil =>
        simp only [hsr, Option.map_eq_some_iff] at hrun
        rcases hrun with ⟨prev, hprev, rfl⟩
        exact runFrom_exec_step1 (by simp [step, hi, hsr])
          (by simpa [hsr] using exec_peek_step M inputStack out input hi st) hS
          (ih qE st prev hprev)
      | cons b rest =>
        simp only [hsr, Option.map_eq_some_iff] at hrun
        rcases hrun with ⟨prev, hprev, rfl⟩
        exact runFrom_exec_step1 (by simp [step, hi, hsr])
          (by simpa [hsr] using exec_peek_step M inputStack out input hi st) hS
          (ih (cond b q1 q0) st prev hprev)

/-! #### End-to-end simulation and complexity-class bridges -/

private lemma space_le_of_Icc_bound {S : ℕ} {tm : MultiTapeTM k Bool (SimState k State)}
    {input : List Bool} {t : ℕ}
    (h : ∀ m ≤ t, ∀ i, (tm.runFrom (tm.initCfg input) m).workTapePos i ∈
      Finset.Icc (0 : ℤ) (S : ℤ)) :
    (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ k * (S + 1) := by
  calc (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space
      ≤ ∑ _ : Fin k, (Finset.Icc (0 : ℤ) (S : ℤ)).card :=
        Finset.sum_le_sum fun i _ => tm.spaceUsedByTape_le_card _ fun m hm => h m hm i
    _ = k * (S + 1) := by simp [Int.card_Icc]

private lemma workTapePos_Icc_add {S : ℕ} {tm : MultiTapeTM k Bool (SimState k State)}
    {input : List Bool} {c0 c1 : Turing.Cfg k Bool (SimState k State) input} {a b : ℕ}
    (hEnd : tm.runFrom c0 a = c1)
    (h1 : ∀ m ≤ a, ∀ i, (tm.runFrom c0 m).workTapePos i ∈ Finset.Icc (0 : ℤ) (S : ℤ))
    (h2 : ∀ m ≤ b, ∀ i, (tm.runFrom c1 m).workTapePos i ∈ Finset.Icc (0 : ℤ) (S : ℤ)) :
    ∀ m ≤ a + b, ∀ i, (tm.runFrom c0 m).workTapePos i ∈ Finset.Icc (0 : ℤ) (S : ℤ) := by
  intro m hm i
  rcases le_or_gt m a with hm1 | hm2
  · exact h1 m hm1 i
  · rw [show m = a + (m - a) by omega, MultiTapeTM.runFrom_add, hEnd]
    exact h2 (m - a) (by omega) i

private lemma computesInTimeAndSpace_of_stackCfg {S T B : ℕ}
    {tm : MultiTapeTM k Bool (SimState k State)} {input output : List Bool}
    {st : Stacks k} {pos : Fin (input.length + 2)}
    (hEnd : tm.runFrom (tm.initCfg input) T = stackCfg input none pos st output)
    (hTB : T ≤ B)
    (hPos : ∀ m ≤ T, ∀ i,
      (tm.runFrom (tm.initCfg input) m).workTapePos i ∈ Finset.Icc (0 : ℤ) (S : ℤ)) :
    tm.ComputesInTimeAndSpace input output B (k * (S + 1)) := by
  have hHalt : (tm.runFrom (tm.initCfg input) T).Halted := congrArg Turing.Cfg.state hEnd
  exact ⟨⟨T, hHalt, congrArg Turing.Cfg.output hEnd⟩,
    (MultiTapeTM.runsInTime_of_halted hHalt).mono hTB,
    MultiTapeTM.runsInSpace_of_halted hHalt (space_le_of_Icc_bound hPos)⟩

/-- **Master `StackTM` → `MultiTapeTM` bridge:** if `M` halts from `initStacks inputStack input`
with result `res` while keeping every stack of length at most `S`, then
`M.toMultiTapeTM inputStack out` computes `out.read res` on `input` within time
`out.simTime input.length res` and work space `k * (S + 1)`. -/
theorem computesInTimeAndSpace_toMultiTapeTM (M : StackTM k State) (inputStack : Fin k)
    (out : StackOutput k) (input : List Bool) {fuel S : ℕ} {res : SimOut k}
    (hrun : M.run fuel M.initial (initStacks inputStack input) = some res)
    (hS : ∀ s ≤ res.steps, ∀ i,
      ((M.step^[s] (Cfg.init M (initStacks inputStack input))).bank i).length ≤ S) :
    (M.toMultiTapeTM inputStack out).ComputesInTimeAndSpace
      input (out.read res) (out.simTime input.length res) (k * (S + 1)) := by
  let tm := M.toMultiTapeTM inputStack out
  have hInS : input.length ≤ S := by simpa [Cfg.init] using hS 0 (Nat.zero_le _) inputStack
  obtain ⟨hLoadEnd, hLoadPos⟩ := runFrom_load M inputStack out input
  obtain ⟨d, hd, hExecEnd, hExecPos⟩ := runFrom_exec M inputStack out input fuel M.initial
    (initStacks inputStack input) res hrun hS
  have hPrePos := workTapePos_Icc_add hLoadEnd (fun m hm i => by
    have h := Finset.mem_Icc.mp (hLoadPos m hm i)
    exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans (by exact_mod_cast hInS)⟩) hExecPos
  have hMid : tm.runFrom (tm.initCfg input) (3 * input.length + 2 + d) =
      postExecCfg input out res :=
    (MultiTapeTM.runFrom_add _ _ _).trans (hLoadEnd ▸ hExecEnd)
  cases out with
  | flag =>
    exact computesInTimeAndSpace_of_stackCfg hMid
      (by simp only [StackOutput.simTime]; omega) hPrePos
  | stack r =>
    obtain ⟨hEmitEnd, hEmitPos⟩ := runFrom_emit M inputStack (.stack r) input r (res.bank r)
      res.bank rfl []
    have hEnd : tm.runFrom (tm.initCfg input)
        (3 * input.length + 2 + d + ((res.bank r).length + 1)) =
        stackCfg input none 0 (Function.update res.bank r []) (res.bank r) := by
      rw [MultiTapeTM.runFrom_add, hMid]
      simpa [postExecCfg] using hEmitEnd
    have hResS : ∀ i, (res.bank i).length ≤ S := by
      have heq :=
        ((M.run_eq_some_iff fuel M.initial (initStacks inputStack input) res).mp hrun).2.2.1
      intro i
      simpa [Cfg.init, heq] using hS res.steps le_rfl i
    have hAllPos := workTapePos_Icc_add hMid hPrePos fun m hm i => by
      have h := Finset.mem_Icc.mp (hEmitPos m hm i)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans (by exact_mod_cast hResS i)⟩
    exact computesInTimeAndSpace_of_stackCfg hEnd
      (by simp only [StackOutput.simTime]; omega) hAllPos

private lemma stack_length_le_of_run {M : StackTM k State} {inputStack : Fin k}
    {input : List Bool} {fuel : ℕ} {res : SimOut k}
    (hrun : M.run fuel M.initial (initStacks inputStack input) = some res) :
    ∀ s ≤ res.steps, ∀ i,
      ((M.step^[s] (Cfg.init M (initStacks inputStack input))).bank i).length ≤
        input.length + fuel := by
  have hle := ((M.run_eq_some_iff fuel M.initial (initStacks inputStack input) res).mp hrun).2.1
  intro s hs i
  have hlen : ((Cfg.init M (initStacks inputStack input)).bank i).length ≤ input.length := by
    by_cases hi : i = inputStack <;> simp [Cfg.init, hi]
  exact (M.stack_length_iterate_step_le _ s i).trans (by omega)

/-- Any function computed by a finite-state `StackTM` in time `T a` is computable by a canonical
binary `MultiTapeTM` in linear time `4 |encIn a| + 3 T a + 3` and space
`k * (|encIn a| + T a + 1)`. -/
theorem computableInTimeAndSpace {State : Type} [Finite State] (M : StackTM k State)
    (inputStack : Fin k) (out : StackOutput k)
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T : α → ℕ}
    (h : ∀ a, ∃ res,
      M.run (T a) M.initial (initStacks inputStack (encIn a)) = some res ∧
      out.read res = encOut (f a)) :
    MultiTapeTM.ComputableInTimeAndSpace f encIn encOut
      (fun a => 4 * (encIn a).length + 3 * T a + 3)
      (fun a => k * ((encIn a).length + T a + 1)) := by
  refine ⟨k, SimState k State, inferInstance, M.toMultiTapeTM inputStack out, fun a => ?_⟩
  obtain ⟨res, hrun, hread⟩ := h a
  have hchar := (M.run_eq_some_iff (T a) M.initial (initStacks inputStack (encIn a)) res).mp hrun
  have hBound := stack_length_le_of_run hrun
  have hcomp := M.computesInTimeAndSpace_toMultiTapeTM inputStack out (encIn a) hrun hBound
  rw [hread] at hcomp
  refine ⟨hcomp.1, hcomp.2.1.mono ?_, hcomp.2.2⟩
  cases out with
  | flag => simp only [StackOutput.simTime]; omega
  | stack r =>
    have hrlen : (res.bank r).length ≤ (encIn a).length + T a := by
      simpa [Cfg.init, hchar.2.2.1] using hBound res.steps le_rfl r
    simp only [StackOutput.simTime]; omega

/-- Any language decided by a finite-state `StackTM` in time `T a` (via its halting flag) is
decidable on canonical `MultiTapeTM` in time `3 |enc a| + 2 T a + 2` and space
`k * (|enc a| + T a + 1)`. -/
theorem decidableInTimeAndSpace {State : Type} [Finite State] (M : StackTM k State)
    (inputStack : Fin k) {α : Type*} {L : Set α} {enc : α ↪ List Bool} {T : α → ℕ}
    (h : ∀ a, ∃ res,
      M.run (T a) M.initial (initStacks inputStack (enc a)) = some res ∧
      (res.flag = true ↔ a ∈ L)) :
    MultiTapeTM.DecidableInTimeAndSpace L enc
      (fun a => 3 * (enc a).length + 2 * T a + 2)
      (fun a => k * ((enc a).length + T a + 1)) := by
  classical
  refine ⟨k, SimState k State, inferInstance, M.toMultiTapeTM inputStack .flag, fun a => ?_⟩
  obtain ⟨res, hrun, hflag⟩ := h a
  have hle := ((M.run_eq_some_iff (T a) M.initial (initStacks inputStack (enc a)) res).mp hrun).2.1
  have hcomp := M.computesInTimeAndSpace_toMultiTapeTM inputStack .flag (enc a) hrun
    (stack_length_le_of_run hrun)
  have hind : [res.flag] = [MultiTapeTM.indicator L a] := by
    congr 1; simp only [MultiTapeTM.indicator]
    by_cases ha : a ∈ L
    · simp [ha, hflag.mpr ha]
    · simp only [ha, ↓reduceIte]
      cases hf : res.flag
      · rfl
      · exact absurd (hflag.mp hf) ha
  rw [show StackOutput.flag.read res = [res.flag] from rfl, hind] at hcomp
  exact ⟨hcomp.1, hcomp.2.1.mono (by simp only [StackOutput.simTime]; omega), hcomp.2.2⟩

/-- A finite-state `StackTM` halting within a polynomially bounded number of steps certifies
`MultiTapeTM.ComputableInPolyTime`. -/
theorem computableInPolyTime {State : Type} [Finite State] (M : StackTM k State)
    (inputStack : Fin k) (out : StackOutput k)
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T : ℕ → ℕ} (hT : Cslib.PolynomiallyBounded T)
    (h : ∀ a, ∃ res,
      M.run (T (encIn a).length) M.initial (initStacks inputStack (encIn a)) = some res ∧
      out.read res = encOut (f a)) :
    MultiTapeTM.ComputableInPolyTime f encIn encOut := by
  have hComp := M.computableInTimeAndSpace inputStack out (T := fun a => T (encIn a).length) h
  refine hComp.computableInPolyTime (t := fun n => 4 * n + 3 * T n + 3) ?_
  obtain ⟨c, d, hle⟩ := Cslib.polynomiallyBounded_iff_le.mp hT
  refine Cslib.polynomiallyBounded_iff_le.mpr ⟨3 * c + 7, max d 1, fun n => ?_⟩
  have h1 : n + 1 ≤ (n + 1) ^ max d 1 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d 1)
  have h2 : (n + 1) ^ d ≤ (n + 1) ^ max d 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d 1)
  have hTn := (hle n).trans (Nat.mul_le_mul_left c h2)
  have hmul : 4 * n + 3 ≤ 7 * (n + 1) ^ max d 1 := by omega
  have h3 : (3 * c + 7) * (n + 1) ^ max d 1 =
      3 * (c * (n + 1) ^ max d 1) + 7 * (n + 1) ^ max d 1 := by ring
  omega

end StackTM

/-! ### End-to-end bridges from `StackProg` to canonical `Turing.MultiTapeTM` -/

namespace StackProg

/-- Any function whose encoding is computed on `outStack` by `p : StackProg k` in at most `T a`
`EvalProg` steps is computable on canonical `MultiTapeTM` in time `4 |encIn a| + 3 T a + 6` and
space `k * (|encIn a| + T a + 2)`. -/
theorem computableInTimeAndSpace {k : ℕ} (p : StackProg k) (inputStack outStack : Fin k)
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T : α → ℕ}
    (h : ∀ a, ∃ st' t, t ≤ T a ∧
      EvalProg p (initStacks inputStack (encIn a)) st' t ∧
      st' outStack = encOut (f a)) :
    MultiTapeTM.ComputableInTimeAndSpace f encIn encOut
      (fun a => 4 * (encIn a).length + 3 * T a + 6)
      (fun a => k * ((encIn a).length + T a + 2)) := by
  have hComp := (p.compile true).computableInTimeAndSpace inputStack (.stack outStack)
    (T := fun a => T a + 1) fun a => by
      obtain ⟨st', t, ht, heval, hout⟩ := h a
      exact ⟨⟨true, st', t + 1⟩,
        (p.compile true).run_mono (Nat.succ_le_succ ht) (p.compile_run true heval), hout⟩
  exact hComp.mono (fun a => by omega) (fun a => Nat.mul_le_mul_left k (by omega))

/-- Any function whose encoding is computed on `outStack` by `p : StackProg k` in polynomially many
`EvalProg` steps is `MultiTapeTM.ComputableInPolyTime`. -/
theorem computableInPolyTime {k : ℕ} (p : StackProg k) (inputStack outStack : Fin k)
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T : ℕ → ℕ} (hT : Cslib.PolynomiallyBounded T)
    (h : ∀ a, ∃ st' t, t ≤ T (encIn a).length ∧
      EvalProg p (initStacks inputStack (encIn a)) st' t ∧
      st' outStack = encOut (f a)) :
    MultiTapeTM.ComputableInPolyTime f encIn encOut := by
  refine (p.compile true).computableInPolyTime inputStack (.stack outStack)
    (T := fun n => T n + 1) ?_ fun a => ?_
  · obtain ⟨c, d, hle⟩ := Cslib.polynomiallyBounded_iff_le.mp hT
    refine Cslib.polynomiallyBounded_iff_le.mpr ⟨c + 1, d, fun n => ?_⟩
    have hpos : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have hTn := hle n
    have : (c + 1) * (n + 1) ^ d = c * (n + 1) ^ d + (n + 1) ^ d := Nat.succ_mul c _
    omega
  · obtain ⟨st', t, ht, heval, hout⟩ := h a
    exact ⟨⟨true, st', t + 1⟩,
      (p.compile true).run_mono (Nat.succ_le_succ ht) (p.compile_run true heval), hout⟩

end StackProg

end Turing
