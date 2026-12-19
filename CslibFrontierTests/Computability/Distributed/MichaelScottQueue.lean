/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue
import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack
import Mathlib.Data.Fintype.EquivFin

/-! Concrete checked traces for the Michael–Scott lock-free FIFO queue and the Treiber stack ABA
counterexample + tagged-pointer recovery (checked as a `module` client with ordinary imports):
* Michael–Scott enqueue tail-lag helping (line E13): `false` links node `1` (`10`) and stalls at
  `.enqSwingTail 0 1`; `true` invokes `enq 20`, detects `heap[0].next = some 1`, helps advance
  `tail` to `1`, links node `2` (`20`), and subsequent dequeues return `10`, `20`, `none` in FIFO
  order, verified via `msQueue_tail_reachable_and_lag_le_one` and `msQueue_isLinearizable`;
* Michael–Scott dequeue tail-lag helping (line D10): `false` links `10` and stalls with
  `head = tail = 0`; `true` invokes `deq`, helps advance `tail` from `0` to `1`, retries, and
  dequeues `some 10` even before `false` emits `.enqAck`, verified linearizable via
  `msQueue_isLinearizable`;
* higher-order (`ℕ → ℕ`, non-`DecidableEq`) instantiation of `msQueue_isLockFree`,
  `msQueue_isLinearizable`, `treiberTagged_isLockFree`, and `treiberTagged_isLinearizable`;
* concrete `decide`-checked inspection of the explicit ABA counterexample `treiberAbaState`
  (duplicate pop of `2`, resurrected freed `1`, lost `3`) alongside
  `exists_treiber_reusableAddr_aba_not_linearizable`;
* exact same 2-thread ABA schedule executed on `treiberTaggedSystem Bool ℕ (fun _ => some 0)`:
  version mismatch (`5 ≠ 2`) rejects `false`'s stale `popCAS`, causing `false` to retry and pop
  `some 3` while `true`'s subsequent `pop` cleanly returns `none`, verified linearizable and
  lock-free under both FIFO (`fun _ => some 0`) and LIFO (`fun fl => some (fl.length - 1)`) reuse
  policies. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.ConcurrentObjects.MichaelScottQueue

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### 1. Executable trace drivers for `msQueueSystem` and `treiberTaggedSystem` -/

/-- Executable schedule action for `msQueueSystem`. -/
inductive MSAction (P V : Type) where
  | invokeEnq (p : P) (v : V)
  | invokeDeq (p : P)
  | step (p : P)

def applyMSAction {P V : Type} [DecidableEq P]
    (s : MSQueueState P V) : MSAction P V → MSQueueState P V
  | .invokeEnq p v =>
    match s.threads p with
    | .idle =>
      { s with
          threads := Function.update s.threads p (.enqAlloc v)
          history := s.history ++ [.inv p () (.enq v)] }
    | _ => s
  | .invokeDeq p =>
    match s.threads p with
    | .idle =>
      { s with
          threads := Function.update s.threads p .deqReadHead
          history := s.history ++ [.inv p () .deq] }
    | _ => s
  | .step p =>
    match s.threads p with
    | .idle => s
    | _ => (msQueueStep s p).1

def runMSTrace {P V : Type} [DecidableEq P]
    (acts : List (MSAction P V)) : MSQueueState P V :=
  acts.foldl applyMSAction (msQueueInit P V)

theorem applyMSAction_reachable {P V : Type} [DecidableEq P]
    {s : MSQueueState P V} (hs : (msQueueSystem P V).Reachable s) (act : MSAction P V) :
    (msQueueSystem P V).Reachable (applyMSAction s act) := by
  cases act with
  | invokeEnq p v =>
    cases htp : s.threads p <;> simp only [applyMSAction, htp]
    any_goals exact hs
    exact hs.step (lbl := .invoke p) ⟨htp, Or.inl ⟨v, rfl⟩⟩
  | invokeDeq p =>
    cases htp : s.threads p <;> simp only [applyMSAction, htp]
    any_goals exact hs
    exact hs.step (lbl := .invoke p) ⟨htp, Or.inr rfl⟩
  | step p =>
    cases htp : s.threads p <;> simp only [applyMSAction, htp]
    · exact hs
    all_goals
      exact hs.step (lbl := .exec p (msQueueStep s p).2)
        ⟨(by dsimp only [msQueueSystem]; rw [htp]; intro h; nomatch h), rfl⟩

theorem runMSTrace_reachable {P V : Type} [DecidableEq P] (acts : List (MSAction P V)) :
    (msQueueSystem P V).Reachable (runMSTrace acts) := by
  suffices ∀ s, (msQueueSystem P V).Reachable s →
      (msQueueSystem P V).Reachable (acts.foldl applyMSAction s) from
    this _ (ProgressSystem.Reachable.init _)
  intro s hs
  induction acts generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih _ (applyMSAction_reachable hs a)

/-- Executable schedule action for `treiberTaggedSystem` (reusing `TreiberReusableAct` shape). -/
def applyTaggedAction {P V : Type} [DecidableEq P] (chooseFree : List ℕ → Option ℕ)
    (s : TreiberTaggedState P V) : TreiberReusableAct P V → TreiberTaggedState P V
  | .invokePush p v =>
    match s.threads p with
    | .idle =>
      { s with
          threads := Function.update s.threads p (.pushAlloc v)
          history := s.history ++ [.inv p () (.push v)] }
    | _ => s
  | .invokePop p =>
    match s.threads p with
    | .idle =>
      { s with
          threads := Function.update s.threads p .popRead
          history := s.history ++ [.inv p () .pop] }
    | _ => s
  | .step p =>
    match s.threads p with
    | .idle => s
    | _ => (treiberTaggedStep chooseFree s p).1

def runTaggedTrace {P V : Type} [DecidableEq P] (chooseFree : List ℕ → Option ℕ)
    (acts : List (TreiberReusableAct P V)) : TreiberTaggedState P V :=
  acts.foldl (applyTaggedAction chooseFree) (treiberTaggedInit P V)

theorem applyTaggedAction_reachable {P V : Type} [DecidableEq P]
    (chooseFree : List ℕ → Option ℕ) {s : TreiberTaggedState P V}
    (hs : (treiberTaggedSystem P V chooseFree).Reachable s) (act : TreiberReusableAct P V) :
    (treiberTaggedSystem P V chooseFree).Reachable (applyTaggedAction chooseFree s act) := by
  cases act with
  | invokePush p v =>
    cases htp : s.threads p <;> simp only [applyTaggedAction, htp]
    any_goals exact hs
    exact hs.step (lbl := .invoke p) ⟨htp, Or.inl ⟨v, rfl⟩⟩
  | invokePop p =>
    cases htp : s.threads p <;> simp only [applyTaggedAction, htp]
    any_goals exact hs
    exact hs.step (lbl := .invoke p) ⟨htp, Or.inr rfl⟩
  | step p =>
    cases htp : s.threads p <;> simp only [applyTaggedAction, htp]
    · exact hs
    all_goals
      exact hs.step (lbl := .exec p (treiberTaggedStep chooseFree s p).2)
        ⟨(by dsimp only [treiberTaggedSystem]; rw [htp]; intro h; nomatch h), rfl⟩

theorem runTaggedTrace_reachable {P V : Type} [DecidableEq P] (chooseFree : List ℕ → Option ℕ)
    (acts : List (TreiberReusableAct P V)) :
    (treiberTaggedSystem P V chooseFree).Reachable (runTaggedTrace chooseFree acts) := by
  suffices ∀ s, (treiberTaggedSystem P V chooseFree).Reachable s →
      (treiberTaggedSystem P V chooseFree).Reachable
        (acts.foldl (applyTaggedAction chooseFree) s) from
    this _ (ProgressSystem.Reachable.init _)
  intro s hs
  induction acts generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih _ (applyTaggedAction_reachable chooseFree hs a)

/-! ### 2. Michael–Scott Queue: Enqueue Tail-Lag Helping (Line E13) & FIFO Dequeues -/

/-- Enqueue tail-lag helping prefix: `false` links node `1` (`10`) via E9 and stalls at
`.enqSwingTail 0 1`, leaving `tail = 0` lagging by 1 step behind last node `1`. -/
def msEnqLagPrefix : List (MSAction Bool ℕ) :=
  [ .invokeEnq false 10, .step false, .step false, .step false, .step false ]

theorem msEnqLagPrefix_state_lag_one :
    let s := runMSTrace msEnqLagPrefix
    s.head = 0 ∧ s.tail = 0 ∧ s.threads false = .enqSwingTail 0 1 ∧
      s.heap = [⟨none, some 1⟩, ⟨some 10, none⟩] := by
  decide

/-- Full enqueue-helping trace: `true` invokes `enq 20`, detects `heap[0].next = some 1`, executes
line E13 helping (`CAS(&tail, 0, 1)`), retries, links node `2` (`20`), swings `tail` to `2`, and
returns; `false` then executes its stale E17 `CAS(&tail, 0, 1)` (harmless no-op) and returns;
finally `true` dequeues `some 10`, `some 20`, and `none` in exact FIFO order. -/
def msEnqHelpActions : List (MSAction Bool ℕ) :=
  msEnqLagPrefix ++
  [ -- `true` invokes `enq 20`: alloc(2), readTail(0), readNext(some 1 -> enqHelpTail), helpTail(1)!
    .invokeEnq true 20, .step true, .step true, .step true, .step true,
    -- `true` retries: readTail(1), readNext(none), casNext(links 2), swingTail(2), returning
    .step true, .step true, .step true, .step true, .step true,
    -- `false` finishes stale `enqSwingTail 0 1` and emits `.enqAck`
    .step false, .step false,
    -- `true` dequeues `some 10` (6 steps: readHead, readTail, readNext, readVal, casHead, return)
    .invokeDeq true, .step true, .step true, .step true, .step true, .step true, .step true,
    -- `true` dequeues `some 20`
    .invokeDeq true, .step true, .step true, .step true, .step true, .step true, .step true,
    -- `true` dequeues `none` (4 steps: readHead, readTail, readNext empty, returning)
    .invokeDeq true, .step true, .step true, .step true, .step true ]

theorem msEnqHelp_fifo_history :
    (runMSTrace msEnqHelpActions).history =
      [.inv false () (.enq 10),
       .inv true () (.enq 20),
       .resp true () .enqAck,
       .resp false () .enqAck,
       .inv true () .deq, .resp true () (.deqRet (some 10)),
       .inv true () .deq, .resp true () (.deqRet (some 20)),
       .inv true () .deq, .resp true () (.deqRet none)] := by
  decide

theorem msEnqHelp_invariants_and_linearizable :
    (∃ spine : List ℕ,
      MSQueueChain (runMSTrace msEnqLagPrefix).heap (runMSTrace msEnqLagPrefix).head spine ∧
      spine.Nodup ∧
      ∃ k, spine[k]? = some (runMSTrace msEnqLagPrefix).tail ∧
        (k + 1 = spine.length ∨ k + 2 = spine.length)) ∧
    IsLinearizable (fun _ : Unit => queueSeqSpec ℕ) (runMSTrace msEnqHelpActions).history :=
  ⟨msQueue_tail_reachable_and_lag_le_one (runMSTrace_reachable msEnqLagPrefix),
   msQueue_isLinearizable (runMSTrace_reachable msEnqHelpActions)⟩

/-! ### 3. Michael–Scott Queue: Dequeue Tail-Lag Helping (Line D10) & Early Dequeue -/

/-- Dequeue tail-lag helping trace: from `msEnqLagPrefix` (`head = tail = 0`, `0.next = some 1`),
`true` invokes `deq`, observes `head = tail = 0` with `0.next = some 1`, helps advance `tail` to
`1` (line D10), retries, and dequeues `some 10` even while `false` is still paused at
`.enqSwingTail 0 1` (before emitting `.enqAck`). -/
def msDeqHelpActions : List (MSAction Bool ℕ) :=
  msEnqLagPrefix ++
  [ -- `true` invokes `deq`: readHead(0), readTail(0), readNext(some 1 -> deqHelpTail), helpTail(1)
    .invokeDeq true, .step true, .step true, .step true, .step true,
    -- `true` retries: readHead(0), readTail(1), readNext(-> deqReadVal), readVal, casHead, return
    .step true, .step true, .step true, .step true, .step true, .step true ]

theorem msDeqHelp_early_deq_history :
    (runMSTrace msDeqHelpActions).history =
      [.inv false () (.enq 10),
       .inv true () .deq,
       .resp true () (.deqRet (some 10))] ∧
    (runMSTrace msDeqHelpActions).head = 1 ∧
    (runMSTrace msDeqHelpActions).tail = 1 := by
  decide

theorem msDeqHelp_isLinearizable :
    IsLinearizable (fun _ : Unit => queueSeqSpec ℕ) (runMSTrace msDeqHelpActions).history :=
  msQueue_isLinearizable (runMSTrace_reachable msDeqHelpActions)

/-! ### 4. Treiber Stack: Explicit ABA Non-Linearizability vs Tagged-Pointer Recovery -/

/-- Inspect the exact observable ABA corruption in `treiberAbaState`: `2` pushed once and popped
twice, `1` pushed once and popped twice (resurrected from freed address `0`), `3` pushed and lost
(`head = none`). -/
theorem treiberAbaState_exact_corruption :
    treiberAbaState.head = none ∧
    treiberAbaState.history =
      [.inv true () (.push 1), .resp true () .pushAck,
       .inv true () (.push 2), .resp true () .pushAck,
       .inv false () .pop,
       .inv true () .pop, .resp true () (.popRet (some 2)),
       .inv true () .pop, .resp true () (.popRet (some 1)),
       .inv true () (.push 3), .resp true () .pushAck,
       .resp false () (.popRet (some 2)),
       .inv true () .pop, .resp true () (.popRet (some 1))] := by
  decide

/-- The explicit ABA counterexample theorem witnesses a reachable non-linearizable execution. -/
theorem treiberAba_counterexample_checked :
    ∃ s : TreiberReusableState Bool ℕ,
      (treiberReusableSystem Bool ℕ).Reachable s ∧
      ¬ IsLinearizable (fun _ : Unit => stackSeqSpec ℕ) s.history :=
  exists_treiber_reusableAddr_aba_not_linearizable

/-- Replaying the exact ABA schedule on `treiberTaggedSystem Bool ℕ (fun _ => some 0)` (FIFO reuse)
and letting `false` finish its retry:
* When `false` resumes `.popCAS 1 2 (some 0) 2`, `head = ⟨some 1, 5⟩` has matching address `some 1`
  but version `5 ≠ 2`, so the version-tagged `CAS` **fails** and `false` retries `.popRead`.
* `false` then pops **`some 3`** (no duplicate `2`, no lost `3`!), and `true`'s subsequent `pop`
  returns **`none`** (no resurrected `1`!). -/
def treiberTaggedRecoveryActions : List (TreiberReusableAct Bool ℕ) :=
  [ -- `true` pushes `1` (addr 0, ver 1) and `2` (addr 1, ver 2)
    .invokePush true 1, .step true, .step true, .step true, .step true,
    .invokePush true 2, .step true, .step true, .step true, .step true,
    -- `false` invokes `pop`, reads `⟨some 1, 2⟩` and `heap[1] = ⟨2, some 0⟩`, stalls before CAS
    .invokePop false, .step false, .step false,
    -- `true` pops `2` (ver 3, frees 1), pops `1` (ver 4, frees 0), pushes `3` at addr 1 (ver 5)
    .invokePop true, .step true, .step true, .step true, .step true,
    .invokePop true, .step true, .step true, .step true, .step true,
    .invokePush true 3, .step true, .step true, .step true, .step true,
    -- `false`'s stale `popCAS 1 2 (some 0) 2` FAILS (`5 ≠ 2`!), retries, pops `some 3` (ver 6)!
    .step false, .step false, .step false, .step false, .step false,
    -- `true` pops from empty stack (`none`)!
    .invokePop true, .step true, .step true ]

theorem treiberTaggedRecovery_fifo_exact :
    let fifo : List ℕ → Option ℕ := fun _ => some 0
    let s := runTaggedTrace fifo treiberTaggedRecoveryActions
    s.head = ⟨none, 6⟩ ∧
    s.history =
      [.inv true () (.push 1), .resp true () .pushAck,
       .inv true () (.push 2), .resp true () .pushAck,
       .inv false () .pop,
       .inv true () .pop, .resp true () (.popRet (some 2)),
       .inv true () .pop, .resp true () (.popRet (some 1)),
       .inv true () (.push 3), .resp true () .pushAck,
       .resp false () (.popRet (some 3)),
       .inv true () .pop, .resp true () (.popRet none)] := by
  decide

theorem treiberTaggedRecovery_linearizable_and_lockFree :
    let fifo : List ℕ → Option ℕ := fun _ => some 0
    let lifo : List ℕ → Option ℕ := fun fl => some (fl.length - 1)
    IsLinearizable (fun _ : Unit => stackSeqSpec ℕ)
      (runTaggedTrace fifo treiberTaggedRecoveryActions).history ∧
    (treiberTaggedSystem Bool ℕ fifo).IsLockFree ∧
    (treiberTaggedSystem Bool ℕ lifo).IsLockFree :=
  ⟨treiberTagged_isLinearizable (runTaggedTrace_reachable _ _),
   treiberTagged_isLockFree Bool ℕ _,
   treiberTagged_isLockFree Bool ℕ _⟩

/-! ### 5. Higher-order (`ℕ → ℕ`, non-`DecidableEq`) instantiations -/

theorem msQueue_and_treiberTagged_higherOrder :
    (msQueueSystem (Fin 4) (ℕ → ℕ)).IsLockFree ∧
    IsLinearizable (fun _ : Unit => queueSeqSpec (ℕ → ℕ))
      (runMSTrace [.invokeEnq (0 : Fin 4) Nat.succ, .step 0, .step 0, .step 0, .step 0,
        .step 0, .step 0]).history ∧
    (treiberTaggedSystem (Fin 4) (ℕ → ℕ) (fun _ => some 0)).IsLockFree ∧
    IsLinearizable (fun _ : Unit => stackSeqSpec (ℕ → ℕ))
      (runTaggedTrace (fun _ => some 0)
        [.invokePush (0 : Fin 4) Nat.succ, .step 0, .step 0, .step 0, .step 0]).history :=
  ⟨msQueue_isLockFree (Fin 4) (ℕ → ℕ),
   msQueue_isLinearizable (runMSTrace_reachable _),
   treiberTagged_isLockFree (Fin 4) (ℕ → ℕ) _,
   treiberTagged_isLinearizable (runTaggedTrace_reachable _ _)⟩

end CslibFrontierTests.Distributed.ConcurrentObjects.MichaelScottQueue
