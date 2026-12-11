/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-!
# Lamport's Bakery Algorithm over Safe Registers: Definitions and Semantics

This module defines the fine-grained labelled transition system (`bakeryLTS`) for Lamport's
`P`-process Bakery mutual-exclusion algorithm ([Lamport1974], pp. 453–455) over single-writer safe
registers `choosing : P → Bool` and `number : P → ℕ` with split-phase writes, arbitrary-order
doorway scans, and transient process failures.

## Main definitions

* `Cslib.Distributed.MutualExclusion.BakeryPhase`: per-process control state covering remainder,
  split-phase doorway writes and arbitrary-order ticket reads, `L2`/`L3` waiting polls, critical
  section, split-phase exit reset, and transient failure.
* `Cslib.Distributed.MutualExclusion.BakeryState`: global configuration `(phase, choosing, number)`
  with state predicates `isWritingChoosing`, `isWritingNumber`, `SafeReadChoosing`,
  `SafeReadNumber`, `inDoorway`, `inWaiting`, `inCS`, `inBakery`, `isTrying`,
  `beforeDoorwayScan`, `ticket`, `Reachable`, and `WeakFair`.
* `Cslib.Distributed.MutualExclusion.BakeryAction`: transition labels carrying the acting process
  and any nondeterministic safe-read value, plus `actor` and `NoFailAfter`.
* `Cslib.Distributed.MutualExclusion.bakeryStep?`,
  `Cslib.Distributed.MutualExclusion.bakeryStepTrace?`: computable single-step and multi-step
  transition evaluators.
* `Cslib.Distributed.MutualExclusion.bakeryLTS`: the `Cslib.LTS` of Lamport's Bakery algorithm.

## References

* [L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*][Lamport1974]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib Cslib.ωSequence

/-- Control phase of a single process in Lamport's Bakery algorithm ([Lamport1974], p. 454). -/
inductive BakeryPhase (P : Type*) where
  /-- Noncritical remainder section (`choosing[p] = false`, `number[p] = 0`). -/
  | remainder
  /-- Doorway (`L1`): mid-write setting `choosing[p] := true`. -/
  | writeChoosingTrue
  /-- Doorway (`L1`): reading `number[j]` in arbitrary order (`scanned` read so far, max `acc`). -/
  | readMax (scanned : Finset P) (acc : ℕ)
  /-- Doorway (`L1`): mid-write setting `number[p] := nextTicket`. -/
  | writeNumber (nextTicket : ℕ)
  /-- Doorway (`L1`): mid-write resetting `choosing[p] := false` after `number[p]` is written. -/
  | writeChoosingFalse
  /-- Waiting loop (`L2`): polling `choosing[target]` until a safe read returns `false`. -/
  | waitL2 (checked : Finset P) (target : P)
  /-- Waiting loop (`L3`): polling `number[target]` until `0` or `(number[p], p)` has priority. -/
  | waitL3 (checked : Finset P) (target : P)
  /-- Critical section (`CS`). -/
  | cs
  /-- Exit section: mid-write resetting `number[p] := 0`. -/
  | writeNumberZero
  /-- Transient failure state ([Lamport1974], p. 454): concurrent reads of `p`'s registers may
  return arbitrary values until recovery resets `choosing[p] = false` and `number[p] = 0`. -/
  | failed
  deriving @[expose] DecidableEq

namespace BakeryPhase

variable {P : Type*}

/-- Boolean test for doorway phases (`L1`). -/
@[expose]
def isDoorway : BakeryPhase P → Bool
  | .writeChoosingTrue | .readMax _ _ | .writeNumber _ | .writeChoosingFalse => true
  | _ => false

/-- Boolean test for waiting-loop phases (`L2`/`L3`). -/
@[expose]
def isWaiting : BakeryPhase P → Bool
  | .waitL2 _ _ | .waitL3 _ _ => true
  | _ => false

/-- Boolean test for phases prior to starting the doorway ticket scan. -/
@[expose]
def isBeforeDoorwayScan : BakeryPhase P → Bool
  | .remainder | .writeChoosingTrue | .writeNumberZero | .failed => true
  | _ => false

end BakeryPhase

/-- Global configuration of Lamport's `P`-process Bakery algorithm ([Lamport1974], p. 454). -/
@[ext]
structure BakeryState (P : Type*) where
  /-- Per-process control phase. -/
  phase : P → BakeryPhase P
  /-- Last completed value of each process's doorway flag `choosing[p]`. -/
  choosing : P → Bool
  /-- Last completed value of each process's ticket register `number[p]`. -/
  number : P → ℕ

instance {P : Type*} [Fintype P] [DecidableEq P] : DecidableEq (BakeryState P) :=
  fun a b =>
    decidable_of_iff
      ((∀ p, a.phase p = b.phase p) ∧
        (∀ p, a.choosing p = b.choosing p) ∧
        (∀ p, a.number p = b.number p))
      ⟨fun ⟨hp, hc, hn⟩ => BakeryState.ext (funext hp) (funext hc) (funext hn),
        fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

namespace BakeryState

variable {P : Type*}

/-- Initial quiescent configuration with all processes in `.remainder` and all registers `0`. -/
@[expose]
def init (P : Type*) : BakeryState P where
  phase _ := .remainder
  choosing _ := false
  number _ := 0

/-- Whether `p` is mid-write (or transiently failing) on `choosing[p]`. -/
@[expose]
def isWritingChoosing (s : BakeryState P) (p : P) : Bool :=
  match s.phase p with
  | .writeChoosingTrue | .writeChoosingFalse | .failed => true
  | _ => false

/-- Whether `p` is mid-write (or transiently failing) on `number[p]`. -/
@[expose]
def isWritingNumber (s : BakeryState P) (p : P) : Bool :=
  match s.phase p with
  | .writeNumber _ | .writeNumberZero | .failed => true
  | _ => false

/-- Safe-register read relation for `choosing[j]` ([Lamport1974], p. 454): returns `s.choosing j`
when no write overlaps, and allows any `Bool` value during an overlapping write or failure. -/
@[expose]
def SafeReadChoosing (s : BakeryState P) (j : P) (val : Bool) : Prop :=
  s.isWritingChoosing j = true ∨ val = s.choosing j

/-- Safe-register read relation for `number[j]` ([Lamport1974], p. 454): returns `s.number j`
when no write overlaps, and allows any `ℕ` value during an overlapping write or failure. -/
@[expose]
def SafeReadNumber (s : BakeryState P) (j : P) (val : ℕ) : Prop :=
  s.isWritingNumber j = true ∨ val = s.number j

instance (s : BakeryState P) (j : P) (val : Bool) : Decidable (s.SafeReadChoosing j val) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (s : BakeryState P) (j : P) (val : ℕ) : Decidable (s.SafeReadNumber j val) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Process `p` is in the doorway (`L1`, prior to completing `choosing[p] := false`). -/
@[expose]
def inDoorway (s : BakeryState P) (p : P) : Prop :=
  (s.phase p).isDoorway = true

/-- Process `p` is in the `L2`/`L3` waiting loop. -/
@[expose]
def inWaiting (s : BakeryState P) (p : P) : Prop :=
  (s.phase p).isWaiting = true

/-- Process `p` is in its critical section (`CS`). -/
@[expose]
def inCS (s : BakeryState P) (p : P) : Prop :=
  s.phase p = .cs

/-- Process `p` is *in the bakery* ([Lamport1974], p. 454): from completing `choosing[p] := false`
until leaving its critical section or failing. -/
@[expose]
def inBakery (s : BakeryState P) (p : P) : Prop :=
  s.inWaiting p ∨ s.inCS p

/-- Process `p` is trying to enter its critical section (in the doorway or waiting loop). -/
@[expose]
def isTrying (s : BakeryState P) (p : P) : Prop :=
  s.inDoorway p ∨ s.inWaiting p

/-- Process `q` has not yet started scanning tickets in its current doorway (`remainder`,
`writeChoosingTrue`, `writeNumberZero`, or `failed`). -/
@[expose]
def beforeDoorwayScan (s : BakeryState P) (q : P) : Prop :=
  (s.phase q).isBeforeDoorwayScan = true

instance (s : BakeryState P) (p : P) : Decidable (s.inDoorway p) :=
  inferInstanceAs (Decidable (_ = true))

instance (s : BakeryState P) (p : P) : Decidable (s.inWaiting p) :=
  inferInstanceAs (Decidable (_ = true))

instance [DecidableEq P] (s : BakeryState P) (p : P) : Decidable (s.inCS p) :=
  inferInstanceAs (Decidable (s.phase p = .cs))

instance [DecidableEq P] (s : BakeryState P) (p : P) : Decidable (s.inBakery p) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (s : BakeryState P) (p : P) : Decidable (s.isTrying p) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (s : BakeryState P) (q : P) : Decidable (s.beforeDoorwayScan q) :=
  inferInstanceAs (Decidable (_ = true))

/-- Lexicographic pair `(s.number p, p)` ordered as in [Lamport1974], p. 454. -/
@[expose]
def ticket (s : BakeryState P) (p : P) : ℕ ×ₗ P :=
  toLex (s.number p, p)

@[simp]
theorem ticket_lt_iff [LT P] (s₁ s₂ : BakeryState P) (p q : P) :
    s₁.ticket p < s₂.ticket q ↔
      s₁.number p < s₂.number q ∨ s₁.number p = s₂.number q ∧ p < q :=
  Prod.Lex.lt_iff

@[simp]
theorem beforeDoorwayScan_of_remainder {s : BakeryState P} {q : P} (h : s.phase q = .remainder) :
    s.beforeDoorwayScan q := by
  simp [beforeDoorwayScan, BakeryPhase.isBeforeDoorwayScan, h]

theorem inBakery_of_inWaiting {s : BakeryState P} {p : P} (h : s.inWaiting p) : s.inBakery p :=
  Or.inl h

theorem inBakery_of_inCS {s : BakeryState P} {p : P} (h : s.inCS p) : s.inBakery p :=
  Or.inr h

end BakeryState

/-- Transition labels of Lamport's Bakery LTS, carrying the acting process and any safe-read
value observed during an overlapping read. -/
inductive BakeryAction (P : Type*) where
  /-- Process `p` leaves `.remainder` and begins writing `choosing[p] := true`. -/
  | enterDoorway (p : P)
  /-- Process `p` completes writing `choosing[p] := true` and begins scanning `number`. -/
  | finishChoosingTrue (p : P)
  /-- Process `p` reads `number[j]` (observing safe-read value `val`) during the doorway `max`. -/
  | readTicket (p j : P) (val : ℕ)
  /-- Process `p` finishes scanning all `j : P` and begins writing `number[p] := acc + 1`. -/
  | beginWriteNumber (p : P)
  /-- Process `p` completes writing `number[p]` and begins writing `choosing[p] := false`. -/
  | finishWriteNumber (p : P)
  /-- Process `p` completes writing `choosing[p] := false` and enters the waiting loop (`L2`). -/
  | finishChoosingFalse (p : P)
  /-- Process `p` polls `choosing[target]` at `L2`, observing safe-read value `val`. -/
  | pollChoosing (p : P) (val : Bool)
  /-- Process `p` polls `number[target]` at `L3`, observing safe-read value `val`. -/
  | pollNumber (p : P) (val : ℕ)
  /-- Process `p` leaves `CriticalSection` and begins resetting `number[p] := 0`. -/
  | exitCS (p : P)
  /-- Process `p` completes resetting `number[p] := 0` and returns to `.remainder`. -/
  | finishResetNumber (p : P)
  /-- Process `p` fails into transient `.failed` state ([Lamport1974], p. 454). -/
  | fail (p : P)
  /-- Process `p` recovers from `.failed` to `.remainder` with zeroed registers. -/
  | recover (p : P)
  /-- Stuttering step leaving the global state unchanged. -/
  | stutter
  deriving @[expose] DecidableEq

namespace BakeryAction

variable {P : Type*}

/-- Acting process of a `BakeryAction` (`none` for `.stutter`). -/
@[expose]
def actor : BakeryAction P → Option P
  | .enterDoorway p | .finishChoosingTrue p | .readTicket p _ _ | .beginWriteNumber p
  | .finishWriteNumber p | .finishChoosingFalse p | .pollChoosing p _ | .pollNumber p _
  | .exitCS p | .finishResetNumber p | .fail p | .recover p => some p
  | .stutter => none

/-- Bounded-failure condition ([Lamport1974], Assertion 3, p. 455): no `.fail` action occurs at or
after step index `N`. -/
@[expose]
def NoFailAfter (μs : ωSequence (BakeryAction P)) (N : ℕ) : Prop :=
  ∀ k ≥ N, ∀ q, μs k ≠ .fail q

end BakeryAction

/-- Computable single-step transition function of Lamport's Bakery algorithm over safe registers. -/
@[expose]
def bakeryStep? {P : Type*} [Fintype P] [LinearOrder P]
    (s : BakeryState P) (μ : BakeryAction P) : Option (BakeryState P) :=
  match μ with
  | .enterDoorway p =>
    if s.phase p = .remainder then
      some { s with phase := Function.update s.phase p .writeChoosingTrue }
    else none
  | .finishChoosingTrue p =>
    if s.phase p = .writeChoosingTrue then
      some { s with
        phase := Function.update s.phase p (.readMax ∅ 0)
        choosing := Function.update s.choosing p true }
    else none
  | .readTicket p j val =>
    match s.phase p with
    | .readMax scanned acc =>
      if j ∉ scanned ∧ s.SafeReadNumber j val then
        let phase' := Function.update s.phase p (.readMax (insert j scanned) (max acc val))
        some { s with phase := phase' }
      else none
    | _ => none
  | .beginWriteNumber p =>
    match s.phase p with
    | .readMax scanned acc =>
      if scanned = Finset.univ then
        some { s with phase := Function.update s.phase p (.writeNumber (acc + 1)) }
      else none
    | _ => none
  | .finishWriteNumber p =>
    match s.phase p with
    | .writeNumber nextTicket =>
      some { s with
        phase := Function.update s.phase p .writeChoosingFalse
        number := Function.update s.number p nextTicket }
    | _ => none
  | .finishChoosingFalse p =>
    if s.phase p = .writeChoosingFalse then
      let firstTarget := (Finset.univ : Finset P).min' ⟨p, Finset.mem_univ p⟩
      some { s with
        phase := Function.update s.phase p (.waitL2 ∅ firstTarget)
        choosing := Function.update s.choosing p false }
    else none
  | .pollChoosing p val =>
    match s.phase p with
    | .waitL2 checked target =>
      if s.SafeReadChoosing target val then
        if val then some s
        else some { s with phase := Function.update s.phase p (.waitL3 checked target) }
      else none
    | _ => none
  | .pollNumber p val =>
    match s.phase p with
    | .waitL3 checked target =>
      if s.SafeReadNumber target val then
        if val ≠ 0 ∧ toLex (val, target) < s.ticket p then
          some s
        else
          let checked' := insert target checked
          if hrem : (Finset.univ \ checked').Nonempty then
            let nextTarget := (Finset.univ \ checked').min' hrem
            some { s with phase := Function.update s.phase p (.waitL2 checked' nextTarget) }
          else
            some { s with phase := Function.update s.phase p .cs }
      else none
    | _ => none
  | .exitCS p =>
    if s.phase p = .cs then
      some { s with phase := Function.update s.phase p .writeNumberZero }
    else none
  | .finishResetNumber p =>
    if s.phase p = .writeNumberZero then
      some { s with
        phase := Function.update s.phase p .remainder
        number := Function.update s.number p 0 }
    else none
  | .fail p =>
    some { s with phase := Function.update s.phase p .failed }
  | .recover p =>
    if s.phase p = .failed then
      some { s with
        phase := Function.update s.phase p .remainder
        choosing := Function.update s.choosing p false
        number := Function.update s.number p 0 }
    else none
  | .stutter => some s

/-- Computable multi-step trace evaluator for `bakeryStep?`. -/
@[expose]
def bakeryStepTrace? {P : Type*} [Fintype P] [LinearOrder P]
    (s : BakeryState P) (μs : List (BakeryAction P)) : Option (BakeryState P) :=
  μs.foldlM bakeryStep? s

/-- Labelled transition system of Lamport's `P`-process Bakery algorithm ([Lamport1974]). -/
@[expose]
def bakeryLTS (P : Type*) [Fintype P] [LinearOrder P] : LTS (BakeryState P) (BakeryAction P) where
  Tr s μ s' := bakeryStep? s μ = some s'

theorem bakeryStepTrace?_eq_some_iff {P : Type*} [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μs : List (BakeryAction P)} :
    bakeryStepTrace? s μs = some s' ↔ (bakeryLTS P).MTr s μs s' :=
  LTS.foldlM_eq_some_iff_mTr bakeryStep? s s' μs

namespace BakeryState

variable {P : Type*}

/-- A `BakeryState` is reachable if it is reachable from `BakeryState.init P` in `bakeryLTS P`. -/
@[expose]
def Reachable [Fintype P] [LinearOrder P] (s : BakeryState P) : Prop :=
  (bakeryLTS P).CanReach (BakeryState.init P) s

theorem Reachable.init [Fintype P] [LinearOrder P] : (BakeryState.init P).Reachable :=
  LTS.CanReach.refl (bakeryLTS P) (BakeryState.init P)

theorem Reachable.step [Fintype P] [LinearOrder P] {s s' : BakeryState P} {μ : BakeryAction P}
    (hr : s.Reachable) (htr : (bakeryLTS P).Tr s μ s') : s'.Reachable :=
  hr.elim fun μs hmtr => ⟨μs ++ [μ], hmtr.stepR (bakeryLTS P) htr⟩

theorem Reachable.mTr [Fintype P] [LinearOrder P] {s s' : BakeryState P}
    {μs : List (BakeryAction P)} (hr : s.Reachable) (hmtr : (bakeryLTS P).MTr s μs s') :
    s'.Reachable :=
  hr.elim fun μs₀ hmtr₀ => ⟨μs₀ ++ μs, hmtr₀.comp (bakeryLTS P) hmtr⟩

/-- Weak per-process step fairness: every process that remains continuously outside `.remainder`
eventually executes a step (completing writes/recoveries, exiting `CS`, or polling in waiting). -/
@[expose]
def WeakFair (ss : ωSequence (BakeryState P)) (μs : ωSequence (BakeryAction P)) : Prop :=
  ∀ q i, (∀ k ≥ i, (ss k).phase q ≠ .remainder) → ∃ k ≥ i, (μs k).actor = some q

end BakeryState

end Cslib.Distributed.MutualExclusion
