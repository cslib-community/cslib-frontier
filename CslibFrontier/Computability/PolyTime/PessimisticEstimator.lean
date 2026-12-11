/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Capabilities
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Combinatorics.PessimisticEstimator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time transfer for greedy pessimistic-estimator and multi-choice derandomization

`PolyTimeGreedyInput` packages an input-parameterized instance of
`Cslib.PessimisticEstimator.greedy` (round list, initial state, binary branch transition, and
pessimistic estimator / conditional expectation) and proves plain multi-tape polynomial-time
computability (`Turing.MultiTapeTM.ComputableInPolyTime`) whenever:
1. `rounds`, `init`, `branch`, `estimate`, and the order comparison `(· ≤ ·)` on `M` are
   `ComputableInPolyTime`; and
2. taking either branch on any round `r ∈ rounds x` grows the encoded state by at most a
   polynomially bounded additive budget `growth x`.

`run_polyTime_spec` and `run_polyTime_spec_of_add_le` pair this plain complexity certificate with
the invariant and deterministic objective bound `estimate x (run x) ≤ estimate x (init x)` from
`Cslib.PessimisticEstimator.greedy_spec`.

`PolyTimeChoiceGreedyInput` generalizes the transfer from binary choices to arbitrary finite
per-round candidate lists `choices : I → R → List A` (such as finite-product coordinate fixing in
`Cslib.Algorithms.Lean.PessimisticEstimator.ProductDerandomizer`), certifying
`ComputableInPolyTime` via `ComputableInPolyTime.foldlWith` and `foldlWithInput_of_bounded_growth`.

## Main definitions

* `Cslib.Computability.PolyTimeGreedyInput`: input-parameterized binary greedy /
  pessimistic-estimator specification.
* `Cslib.Computability.PolyTimeGreedyInput.encBranchInput`: tuple encoding for binary branch
  transitions.
* `Cslib.Computability.PolyTimeGreedyInput.run`: execute `Cslib.PessimisticEstimator.greedy` on an
  input `x`.
* `Cslib.Computability.PolyTimeChoiceGreedyInput`: input-parameterized multi-choice greedy /
  conditional-expectation specification.
* `Cslib.Computability.PolyTimeChoiceGreedyInput.encChoiceInput`: tuple encoding for candidate
  branch transitions.
* `Cslib.Computability.PolyTimeChoiceGreedyInput.scanStep`,
  `Cslib.Computability.PolyTimeChoiceGreedyInput.stepRound`,
  `Cslib.Computability.PolyTimeChoiceGreedyInput.run`: execute multi-choice greedy rounds on an
  input `x`.

## Main results

* `Cslib.Computability.PolyTimeGreedyInput.computableInPolyTime_run`: plain polynomial-time
  transfer for general order encodings `encM`.
* `Cslib.Computability.PolyTimeGreedyInput.computableInPolyTime_run_nat`: specialization to binary
  natural-number estimators (`encNat`).
* `Cslib.Computability.PolyTimeGreedyInput.run_polyTime_spec`,
  `Cslib.Computability.PolyTimeGreedyInput.run_polyTime_spec_of_add_le`: combined polynomial-time
  and pessimistic-estimator correctness specifications.
* `Cslib.Computability.PolyTimeChoiceGreedyInput.computableInPolyTime_run`,
  `Cslib.Computability.PolyTimeChoiceGreedyInput.computableInPolyTime_run_nat`: plain
  polynomial-time transfer for multi-choice candidate scanning.
* `Cslib.Computability.PolyTimeChoiceGreedyInput.run_spec`,
  `Cslib.Computability.PolyTimeChoiceGreedyInput.run_polyTime_spec`: minimizing invariant and
  objective guarantee (`G.estimate x (G.run x) ≤ G.estimate x (G.init x)`), pure and paired with
  `ComputableInPolyTime`.
-/

public section

namespace Cslib.Computability

open Cslib.PessimisticEstimator Turing.MultiTapeTM ComputableInPolyTime

/-- Input-parameterized greedy binary-choice derandomization bundle. -/
structure PolyTimeGreedyInput (I R S M : Type) [LE M] [DecidableRel (α := M) (· ≤ ·)] where
  /-- Ordered list of decision rounds extracted from input `x`. -/
  rounds : I → List R
  /-- Initial state constructed from input `x`. -/
  init : I → S
  /-- Branch transition for input `x`, round `r`, choice `b`, and state `s`. -/
  branch : I → R → Bool → S → S
  /-- Pessimistic-estimator / conditional-expectation value on state `s` under input `x`. -/
  estimate : I → S → M

/-- Single-round input `(input, state, round)` for greedy pessimistic-estimator steps. -/
private structure GreedyRoundIn (I R S : Type) where
  /-- Problem instance input. -/
  input : I
  /-- Current partial state. -/
  state : S
  /-- Current decision round. -/
  round : R

private enc_structure encGreedyRoundIn (I : Type) (R : Type) (S : Type) (encI : I ↪ List Bool)
    (encS : S ↪ List Bool) (encR : R ↪ List Bool) : GreedyRoundIn I R S where
  input : encI,
  state : encS,
  round : encR

namespace PolyTimeGreedyInput

/-- Tuple encoding `(((I × S) × R) × Bool)` for input-parameterized greedy branch transitions. -/
abbrev encBranchInput {I R S : Type}
    (encI : I ↪ List Bool) (encS : S ↪ List Bool) (encR : R ↪ List Bool) :
    (((I × S) × R) × Bool) ↪ List Bool :=
  encProd (encProd (encProd encI encS) encR) encBool

section Execution

variable {I R S M : Type} [LE M] [DecidableRel (α := M) (· ≤ ·)]
  (G : PolyTimeGreedyInput I R S M)

/-- Run `Cslib.PessimisticEstimator.greedy` on input `x`. -/
@[expose] def run (x : I) : S :=
  greedy (G.branch x) (G.estimate x) (G.rounds x) (G.init x)

/-- Plain `ComputableInPolyTime` transfer for `G.run` when `rounds`, `init`, `branch`, `estimate`,
and `(· ≤ ·)` are polynomial-time and each round increases `(encS s).length` by at most a
polynomially bounded `growth x`. -/
theorem computableInPolyTime_run
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encL : List R ↪ List Bool}
    [ListEncoding encR encL] [SizedListEncoding encR encL]
    {encS : S ↪ List Bool} {encM : M ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encL)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encBranchInput encI encS encR) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encM)
    (hle : ComputableInPolyTime (fun (m₁, m₂) => decide (m₁ ≤ m₂))
      (encProd encM encM) encBool)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r b, r ∈ G.rounds x →
      (encS (G.branch x r b s)).length ≤ (encS s).length + growth x) :
    ComputableInPolyTime G.run encI encS := by
  let encRound := encGreedyRoundIn I R S encI encS encR
  have hbr (b : Bool) : ComputableInPolyTime
      (fun p : GreedyRoundIn I R S => G.branch p.input p.round b p.state) encRound encS :=
    (hbranch.comp (g := fun p : GreedyRoundIn I R S => (((p.input, p.state), p.round), b))
      (by polytime [encBranchInput]))
  have hest (b : Bool) : ComputableInPolyTime
      (fun p : GreedyRoundIn I R S =>
        G.estimate p.input (G.branch p.input p.round b p.state))
      encRound encM :=
    hestimate.comp
      (g := fun p : GreedyRoundIn I R S =>
        (p.input, G.branch p.input p.round b p.state))
      (by polytime)
  have hstepStruct : ComputableInPolyTime
      (fun p : GreedyRoundIn I R S =>
        if G.estimate p.input (G.branch p.input p.round true p.state) ≤
            G.estimate p.input (G.branch p.input p.round false p.state) then
          G.branch p.input p.round true p.state
        else
          G.branch p.input p.round false p.state)
      encRound encS := by
    simpa only [decide_eq_true_eq, Function.comp_def] using
      ite (hle.comp ((hest true).prod (hest false))) (hbr true) (hbr false)
  have hstep : ComputableInPolyTime
      (fun p : (I × S) × R =>
        if G.estimate p.1.1 (G.branch p.1.1 p.2 true p.1.2) ≤
            G.estimate p.1.1 (G.branch p.1.1 p.2 false p.1.2) then
          G.branch p.1.1 p.2 true p.1.2
        else
          G.branch p.1.1 p.2 false p.1.2)
      (encProd (encProd encI encS) encR) encS :=
    hstepStruct.comp (g := fun ((x, s), r) => GreedyRoundIn.mk x s r) (by fun_prop)
  refine foldlWithInput_of_bounded_growth hinit ⟨hrounds, hstep, inferInstance, inferInstance⟩
    ⟨hpoly, fun x s r hr => ?_⟩
  dsimp only [greedyStep]
  split_ifs <;> exact hgrowth x s r _ hr

end Execution

section NatSpecialization

variable {I R S : Type} (G : PolyTimeGreedyInput I R S ℕ)

/-- Specialization of `computableInPolyTime_run` to `ℕ`-valued estimators encoded in binary
(`encNat`). -/
theorem computableInPolyTime_run_nat
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encL : List R ↪ List Bool}
    [ListEncoding encR encL] [SizedListEncoding encR encL]
    {encS : S ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encL)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encBranchInput encI encS encR) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encNat)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r b, r ∈ G.rounds x →
      (encS (G.branch x r b s)).length ≤ (encS s).length + growth x) :
    ComputableInPolyTime G.run encI encS :=
  G.computableInPolyTime_run hrounds hinit hbranch hestimate (by polytime) hpoly hgrowth

end NatSpecialization

section CombinedSpec

variable {I R S M : Type} [LinearOrder M] (G : PolyTimeGreedyInput I R S M)

/-- Pairs the plain `ComputableInPolyTime` certificate for `G.run` with the terminal invariant and
deterministic bound `G.estimate x (G.run x) ≤ G.estimate x (G.init x)`. -/
theorem run_polyTime_spec
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encL : List R ↪ List Bool}
    [ListEncoding encR encL] [SizedListEncoding encR encL]
    {encS : S ↪ List Bool} {encM : M ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encL)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encBranchInput encI encS encR) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encM)
    (hle : ComputableInPolyTime (fun (m₁, m₂) => decide (m₁ ≤ m₂))
      (encProd encM encM) encBool)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r b, r ∈ G.rounds x →
      (encS (G.branch x r b s)).length ≤ (encS s).length + growth x)
    (Inv : I → List R → S → Prop)
    (hinv_init : ∀ x, Inv x (G.rounds x) (G.init x))
    (hinv_branch : ∀ x r rs s b, Inv x (r :: rs) s → Inv x rs (G.branch x r b s))
    (hmin : ∀ x r rs s, Inv x (r :: rs) s →
      min (G.estimate x (G.branch x r true s)) (G.estimate x (G.branch x r false s)) ≤
        G.estimate x s) :
    ComputableInPolyTime G.run encI encS ∧
      ∀ x, Inv x [] (G.run x) ∧ G.estimate x (G.run x) ≤ G.estimate x (G.init x) :=
  ⟨G.computableInPolyTime_run hrounds hinit hbranch hestimate hle hpoly hgrowth, fun x =>
    greedy_spec (G.branch x) (G.estimate x) (Inv x) (hinv_branch x) (hmin x)
      (G.rounds x) (G.init x) (hinv_init x)⟩

/-- Averaging form of `run_polyTime_spec` when the two branch estimates sum to at most twice the
current estimate. -/
theorem run_polyTime_spec_of_add_le [AddCommMonoid M] [IsOrderedCancelAddMonoid M]
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encL : List R ↪ List Bool}
    [ListEncoding encR encL] [SizedListEncoding encR encL]
    {encS : S ↪ List Bool} {encM : M ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encL)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encBranchInput encI encS encR) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encM)
    (hle : ComputableInPolyTime (fun (m₁, m₂) => decide (m₁ ≤ m₂))
      (encProd encM encM) encBool)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r b, r ∈ G.rounds x →
      (encS (G.branch x r b s)).length ≤ (encS s).length + growth x)
    (Inv : I → List R → S → Prop)
    (hinv_init : ∀ x, Inv x (G.rounds x) (G.init x))
    (hinv_branch : ∀ x r rs s b, Inv x (r :: rs) s → Inv x rs (G.branch x r b s))
    (havg : ∀ x r rs s, Inv x (r :: rs) s →
      G.estimate x (G.branch x r true s) + G.estimate x (G.branch x r false s) ≤
        G.estimate x s + G.estimate x s) :
    ComputableInPolyTime G.run encI encS ∧
      ∀ x, Inv x [] (G.run x) ∧ G.estimate x (G.run x) ≤ G.estimate x (G.init x) :=
  G.run_polyTime_spec hrounds hinit hbranch hestimate hle hpoly hgrowth Inv hinv_init hinv_branch
    fun x r rs s h => min_le_of_add_le_two_nsmul ((havg x r rs s h).trans_eq (two_nsmul _).symm)

end CombinedSpec

end PolyTimeGreedyInput

/-- Input-parameterized multi-choice greedy / conditional-expectation derandomization bundle:
at each round `r ∈ rounds x`, evaluates `estimate x (branch x r a s)` across `a ∈ choices x r`
and selects a minimizing choice. -/
structure PolyTimeChoiceGreedyInput (I R A S M : Type) [LE M] [DecidableRel (α := M) (· ≤ ·)] where
  /-- Ordered list of decision rounds extracted from input `x`. -/
  rounds : I → List R
  /-- Candidate domain choices tested at round `r` on input `x`. -/
  choices : I → R → List A
  /-- Initial state constructed from input `x`. -/
  init : I → S
  /-- State transition for input `x`, round `r`, candidate `a`, and state `s`. -/
  branch : I → R → A → S → S
  /-- Pessimistic-estimator / conditional-expectation value on state `s` under input `x`. -/
  estimate : I → S → M

namespace PolyTimeChoiceGreedyInput

/-- Left-associated pair encoding `(((I × S) × R) × A)` for candidate branch transitions: encodes
`(((input, state), round), choice)` as
`delimit (delimit (delimit (encI input) ++ encS state) ++ encR round) ++ encA choice`, framing each
nested left component with `Cslib.Encoding.delimit` followed by the unframed `encA choice`. -/
abbrev encChoiceInput {I R A S : Type}
    (encI : I ↪ List Bool) (encS : S ↪ List Bool) (encR : R ↪ List Bool) (encA : A ↪ List Bool) :
    (((I × S) × R) × A) ↪ List Bool :=
  encProd (encProd (encProd encI encS) encR) encA

section Execution

variable {I R A S M : Type} [LE M] [DecidableRel (α := M) (· ≤ ·)]
  (G : PolyTimeChoiceGreedyInput I R A S M)

/-- Fold step updating the best `(candidate, estimate)` pair seen so far at round `r`. -/
@[expose] def scanStep (x : I) (s : S) (r : R) (best : Option (A × M)) (a : A) : Option (A × M) :=
  let val := G.estimate x (G.branch x r a s)
  best.elim (some (a, val)) fun bm => if val ≤ bm.2 then some (a, val) else some bm

/-- Execute one multi-choice round `r` on state `s` (leaving `s` unchanged if `G.choices x r` is
empty). -/
@[expose] def stepRound (x : I) (s : S) (r : R) : S :=
  ((G.choices x r).foldl (G.scanStep x s r) none).elim s fun bm => G.branch x r bm.1 s

/-- Execute all rounds in `G.rounds x` sequentially starting from `G.init x`. -/
@[expose] def run (x : I) : S :=
  (G.rounds x).foldl (G.stepRound x) (G.init x)

private theorem scanStep_foldl_mem (x : I) (s : S) (r : R) (all : List A) :
    ∀ (cs : List A) (best : Option (A × M)),
      (best = none ∨ ∃ a ∈ all, best = some (a, G.estimate x (G.branch x r a s))) →
      (∀ a ∈ cs, a ∈ all) →
      let out := cs.foldl (G.scanStep x s r) best
      out = none ∨ ∃ a ∈ all, out = some (a, G.estimate x (G.branch x r a s))
  | [], _, hbest, _ => hbest
  | a :: cs, best, hbest, hsub => by
    have ha : a ∈ all := hsub a List.mem_cons_self
    refine scanStep_foldl_mem x s r all cs _ ?_ fun c hc => hsub c (List.mem_cons_of_mem a hc)
    rcases hbest with rfl | ⟨b, hb, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · dsimp only [scanStep, Option.elim]
      split_ifs
      exacts [Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨b, hb, rfl⟩]

/-- Step input `(roundIn, best, cand)` to `scanStep`. -/
private structure ScanStepIn (I R A S M : Type) where
  /-- Current round input `(input, state, round)`. -/
  roundIn : GreedyRoundIn I R S
  /-- Best `(candidate, estimate)` pair found so far, if any. -/
  best : Option (A × M)
  /-- Next candidate choice to evaluate. -/
  cand : A

private enc_structure encScanStepIn (I : Type) (R : Type) (A : Type) (S : Type) (M : Type)
    (encI : I ↪ List Bool) (encS : S ↪ List Bool) (encR : R ↪ List Bool)
    (encA : A ↪ List Bool) (encM : M ↪ List Bool) : ScanStepIn I R A S M where
  roundIn : (encGreedyRoundIn I R S encI encS encR),
  best : (encSilentOption (encProd encA encM)),
  cand : encA

private theorem computableInPolyTime_scanStep
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encA : A ↪ List Bool}
    {encS : S ↪ List Bool} {encM : M ↪ List Bool}
    (hval_pa : ComputableInPolyTime
      (fun pa : GreedyRoundIn I R S × A =>
        G.estimate pa.1.input (G.branch pa.1.input pa.1.round pa.2 pa.1.state))
      (encProd (encGreedyRoundIn I R S encI encS encR) encA) encM)
    (hle : ComputableInPolyTime (fun (m₁, m₂) => decide (m₁ ≤ m₂))
      (encProd encM encM) encBool) :
    ComputableInPolyTime
      (fun q : ScanStepIn I R A S M =>
        G.scanStep q.roundIn.input q.roundIn.state q.roundIn.round q.best q.cand)
      (encScanStepIn I R A S M encI encS encR encA encM)
      (encSilentOption (encProd encA encM)) := by
  let encScanIn := encScanStepIn I R A S M encI encS encR encA encM
  let encAM := encProd encA encM
  let encOpt := encSilentOption encAM
  have hval_scan : ComputableInPolyTime
      (fun q : ScanStepIn I R A S M =>
        G.estimate q.roundIn.input
          (G.branch q.roundIn.input q.roundIn.round q.cand q.roundIn.state))
      encScanIn encM :=
    hval_pa.comp (g := fun q : ScanStepIn I R A S M => (q.roundIn, q.cand)) (by fun_prop)
  have hnew_some : ComputableInPolyTime
      (fun q : ScanStepIn I R A S M =>
        some (q.cand, G.estimate q.roundIn.input
          (G.branch q.roundIn.input q.roundIn.round q.cand q.roundIn.state)))
      encScanIn encOpt := by
    fun_prop
  refine optionElimWithInput (by fun_prop) hnew_some ?_
  have hcmp : ComputableInPolyTime
      (fun w : ScanStepIn I R A S M × (A × M) =>
        decide (G.estimate w.1.roundIn.input
          (G.branch w.1.roundIn.input w.1.roundIn.round w.1.cand w.1.roundIn.state) ≤ w.2.2))
      (encProd encScanIn encAM) encBool :=
    hle.comp ((hval_scan.comp (fst encScanIn encAM)).prod (by fun_prop))
  simpa only [decide_eq_true_eq, Function.comp_def] using
    ite hcmp (hnew_some.comp (fst encScanIn encAM)) (by fun_prop)

/-- Plain `ComputableInPolyTime` transfer for `G.run` when `rounds`, `choices`, `init`, `branch`,
`estimate`, and `(· ≤ ·)` are polynomial-time and taking any candidate `a ∈ G.choices x r` on any
round `r ∈ G.rounds x` increases `(encS s).length` by at most a polynomially bounded `growth x`. -/
theorem computableInPolyTime_run
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encLR : List R ↪ List Bool}
    [ListEncoding encR encLR] [SizedListEncoding encR encLR]
    {encA : A ↪ List Bool} {encLA : List A ↪ List Bool}
    [ListEncoding encA encLA] [hSA : SizedListEncoding encA encLA]
    {encS : S ↪ List Bool} {encM : M ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encLR)
    (hchoices : ComputableInPolyTime (fun (input, round) => G.choices input round)
      (encProd encI encR) encLA)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encChoiceInput encI encS encR encA) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encM)
    (hle : ComputableInPolyTime (fun (m₁, m₂) => decide (m₁ ≤ m₂))
      (encProd encM encM) encBool)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r a, r ∈ G.rounds x → a ∈ G.choices x r →
      (encS (G.branch x r a s)).length ≤ (encS s).length + growth x) :
    ComputableInPolyTime G.run encI encS := by
  let encRound := encGreedyRoundIn I R S encI encS encR
  let encAM := encProd encA encM
  let encOpt := encSilentOption encAM
  have hbranchR : ComputableInPolyTime
      (fun pa : GreedyRoundIn I R S × A =>
        G.branch pa.1.input pa.1.round pa.2 pa.1.state)
      (encProd encRound encA) encS :=
    hbranch.comp (g := fun pa : GreedyRoundIn I R S × A =>
        (((pa.1.input, pa.1.state), pa.1.round), pa.2))
      (by polytime [encChoiceInput])
  have hlist_p : ComputableInPolyTime
      (fun p : GreedyRoundIn I R S => G.choices p.input p.round) encRound encLA := by
    fun_prop
  have hval_pa : ComputableInPolyTime
      (fun pa : GreedyRoundIn I R S × A =>
        G.estimate pa.1.input (G.branch pa.1.input pa.1.round pa.2 pa.1.state))
      (encProd encRound encA) encM := by
    fun_prop
  have hscan_step : ComputableInPolyTime
      (fun q : (GreedyRoundIn I R S × Option (A × M)) × A =>
        G.scanStep q.1.1.input q.1.1.state q.1.1.round q.1.2 q.2)
      (encProd (encProd encRound encOpt) encA) encOpt :=
    (G.computableInPolyTime_scanStep hval_pa hle).comp
      (g := fun ((r, b), a) => ScanStepIn.mk r b a) (by fun_prop)
  obtain ⟨cV, dV, hV⟩ := hval_pa.polyBounded_length.exists_le
  let B_opt (p : GreedyRoundIn I R S) : ℕ :=
    let L := (encLA (G.choices p.input p.round)).length
    2 * L + cV * (2 * (encRound p).length + 1 + L + 1) ^ dV + 2
  have hB_opt : PolyBounded (fun p => (encRound p).length) B_opt := by growth_poly
  have hscan_fold : ComputableInPolyTime
      (fun p : GreedyRoundIn I R S =>
        (G.choices p.input p.round).foldl (G.scanStep p.input p.state p.round) none)
      encRound encOpt := by
    refine foldlWith id' hlist_p (const none) hscan_step hB_opt fun p k _ => ?_
    rcases G.scanStep_foldl_mem p.input p.state p.round (G.choices p.input p.round)
        ((G.choices p.input p.round).take k) none (Or.inl rfl)
        (fun a ha => List.mem_of_mem_take ha) with hnone | ⟨a, ha, hsome⟩
    · simp [hnone, encOpt, B_opt]
    · rw [hsome]
      have ha_len : (encA a).length ≤ (encLA (G.choices p.input p.round)).length :=
        hSA.length_elem_le (G.choices p.input p.round) a ha
      have hpa_len : (encProd encRound encA (p, a)).length ≤
          2 * (encRound p).length + 1 + (encLA (G.choices p.input p.round)).length := by
        enc_len
      have hv_len : (encM (G.estimate p.input
            (G.branch p.input p.round a p.state))).length ≤
          cV * (2 * (encRound p).length + 1 +
            (encLA (G.choices p.input p.round)).length + 1) ^ dV :=
        (hV (p, a)).trans
          (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (Nat.add_le_add_right hpa_len 1) dV))
      enc_len [encOpt, encAM, B_opt]
  have hstep_round : ComputableInPolyTime
      (fun p : (I × S) × R => G.stepRound p.1.1 p.1.2 p.2)
      (encProd (encProd encI encS) encR) encS :=
    (by polytime [stepRound] : ComputableInPolyTime
      (fun p : GreedyRoundIn I R S => G.stepRound p.input p.state p.round)
      encRound encS).comp (g := fun ((x, s), r) => GreedyRoundIn.mk x s r) (by fun_prop)
  refine foldlWithInput_of_bounded_growth hinit ⟨hrounds, hstep_round, inferInstance, inferInstance⟩
    ⟨hpoly, fun x s r hr => ?_⟩
  dsimp only [stepRound]
  rcases G.scanStep_foldl_mem x s r (G.choices x r) (G.choices x r) none (Or.inl rfl)
      (fun _ h => h) with hnone | ⟨a, ha, hsome⟩
  · simp [hnone]
  · simpa only [hsome, Option.elim_some] using hgrowth x s r a hr ha

end Execution

section NatSpecialization

variable {I R A S : Type} (G : PolyTimeChoiceGreedyInput I R A S ℕ)

/-- Specialization of `computableInPolyTime_run` to `ℕ`-valued estimators encoded in binary
(`encNat`). -/
theorem computableInPolyTime_run_nat
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encLR : List R ↪ List Bool}
    [ListEncoding encR encLR] [SizedListEncoding encR encLR]
    {encA : A ↪ List Bool} {encLA : List A ↪ List Bool}
    [ListEncoding encA encLA] [SizedListEncoding encA encLA]
    {encS : S ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encLR)
    (hchoices : ComputableInPolyTime (fun (input, round) => G.choices input round)
      (encProd encI encR) encLA)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encChoiceInput encI encS encR encA) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encNat)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r a, r ∈ G.rounds x → a ∈ G.choices x r →
      (encS (G.branch x r a s)).length ≤ (encS s).length + growth x) :
    ComputableInPolyTime G.run encI encS :=
  G.computableInPolyTime_run hrounds hchoices hinit hbranch hestimate (by polytime) hpoly hgrowth

end NatSpecialization

section CombinedSpec

variable {I R A S M : Type} [LinearOrder M] (G : PolyTimeChoiceGreedyInput I R A S M)

private theorem scanStep_foldl_spec (x : I) (s : S) (r : R) (all : List A) :
    ∀ (cs : List A) (a₀ : A) (m₀ : M),
      a₀ ∈ all →
      m₀ = G.estimate x (G.branch x r a₀ s) →
      (∀ a ∈ cs, a ∈ all) →
      ∃ b ∈ all,
        cs.foldl (G.scanStep x s r) (some (a₀, m₀)) =
          some (b, G.estimate x (G.branch x r b s)) ∧
        G.estimate x (G.branch x r b s) ≤ m₀ ∧
        ∀ a ∈ cs, G.estimate x (G.branch x r b s) ≤ G.estimate x (G.branch x r a s)
  | [], a₀, m₀, ha₀, hm₀, _ =>
    ⟨a₀, ha₀, congrArg (fun m => some (a₀, m)) hm₀, hm₀.symm.le, by simp⟩
  | c :: cs, a₀, m₀, ha₀, hm₀, hsub => by
    have hc : c ∈ all := hsub c List.mem_cons_self
    have hsub' : ∀ a ∈ cs, a ∈ all := fun a ha => hsub a (List.mem_cons_of_mem c ha)
    dsimp only [List.foldl_cons, scanStep, Option.elim]
    let val := G.estimate x (G.branch x r c s)
    split_ifs with hle
    · obtain ⟨b, hb, hout, hle_c, hforall⟩ := scanStep_foldl_spec x s r all cs c val hc rfl hsub'
      exact ⟨b, hb, hout, hle_c.trans hle, List.forall_mem_cons.mpr ⟨hle_c, hforall⟩⟩
    · obtain ⟨b, hb, hout, hle_0, hforall⟩ := scanStep_foldl_spec x s r all cs a₀ m₀ ha₀ hm₀ hsub'
      exact ⟨b, hb, hout, hle_0,
        List.forall_mem_cons.mpr ⟨hle_0.trans (le_of_not_ge hle), hforall⟩⟩

private theorem foldl_stepRound_spec
    (Inv : I → List R → S → Prop)
    (hinv_branch : ∀ x r rs s a,
      Inv x (r :: rs) s → a ∈ G.choices x r → Inv x rs (G.branch x r a s))
    (hmin : ∀ x r rs s, Inv x (r :: rs) s →
      ∃ a ∈ G.choices x r, G.estimate x (G.branch x r a s) ≤ G.estimate x s)
    (x : I) :
    ∀ (rs : List R) (s : S), Inv x rs s →
      Inv x [] (rs.foldl (G.stepRound x) s) ∧
        G.estimate x (rs.foldl (G.stepRound x) s) ≤ G.estimate x s
  | [], _, hinv => ⟨hinv, le_rfl⟩
  | r :: rs, s, hinv => by
    obtain ⟨a_star, ha_star, ha_le⟩ := hmin x r rs s hinv
    cases hcs : G.choices x r with
    | nil => simp [hcs] at ha_star
    | cons a₀ cs =>
      obtain ⟨b, hb, hout, hle_0, hforall⟩ :=
        G.scanStep_foldl_spec x s r (a₀ :: cs) cs a₀
          (G.estimate x (G.branch x r a₀ s)) List.mem_cons_self rfl
          fun a ha => List.mem_cons_of_mem a₀ ha
      have hstep : G.stepRound x s r = G.branch x r b s := by
        simp [stepRound, hcs, scanStep, hout]
      have hle_star : G.estimate x (G.branch x r b s) ≤ G.estimate x (G.branch x r a_star s) :=
        (List.mem_cons.mp (hcs ▸ ha_star : a_star ∈ a₀ :: cs)).elim
          (fun h => h ▸ hle_0) (hforall a_star)
      obtain ⟨hinv_end, hest_end⟩ :=
        foldl_stepRound_spec Inv hinv_branch hmin x rs (G.branch x r b s)
          (hinv_branch x r rs s b hinv (hcs ▸ hb))
      simpa only [List.foldl_cons, hstep] using
        ⟨hinv_end, hest_end.trans (hle_star.trans ha_le)⟩

/-- Minimizing correctness specification for `G.run`: if `Inv` holds initially, is preserved by
taking any candidate `a ∈ G.choices x r`, and each round admits at least one candidate in
`G.choices x r` not increasing `G.estimate x`, then `G.run x` satisfies `Inv x []` and
`G.estimate x (G.run x) ≤ G.estimate x (G.init x)`. -/
theorem run_spec
    (Inv : I → List R → S → Prop)
    (hinv_init : ∀ x, Inv x (G.rounds x) (G.init x))
    (hinv_branch : ∀ x r rs s a,
      Inv x (r :: rs) s → a ∈ G.choices x r → Inv x rs (G.branch x r a s))
    (hmin : ∀ x r rs s, Inv x (r :: rs) s →
      ∃ a ∈ G.choices x r, G.estimate x (G.branch x r a s) ≤ G.estimate x s)
    (x : I) :
    Inv x [] (G.run x) ∧ G.estimate x (G.run x) ≤ G.estimate x (G.init x) :=
  G.foldl_stepRound_spec Inv hinv_branch hmin x (G.rounds x) (G.init x) (hinv_init x)

/-- Pairs the plain `ComputableInPolyTime` certificate for `G.run` with the terminal invariant and
minimizing bound `G.estimate x (G.run x) ≤ G.estimate x (G.init x)` from `run_spec`. -/
theorem run_polyTime_spec
    {encI : I ↪ List Bool} {encR : R ↪ List Bool} {encLR : List R ↪ List Bool}
    [ListEncoding encR encLR] [SizedListEncoding encR encLR]
    {encA : A ↪ List Bool} {encLA : List A ↪ List Bool}
    [ListEncoding encA encLA] [SizedListEncoding encA encLA]
    {encS : S ↪ List Bool} {encM : M ↪ List Bool}
    (hrounds : ComputableInPolyTime G.rounds encI encLR)
    (hchoices : ComputableInPolyTime (fun (input, round) => G.choices input round)
      (encProd encI encR) encLA)
    (hinit : ComputableInPolyTime G.init encI encS)
    (hbranch : ComputableInPolyTime
      (fun (((input, state), round), choice) => G.branch input round choice state)
      (encChoiceInput encI encS encR encA) encS)
    (hestimate : ComputableInPolyTime (fun (input, state) => G.estimate input state)
      (encProd encI encS) encM)
    (hle : ComputableInPolyTime (fun (m₁, m₂) => decide (m₁ ≤ m₂))
      (encProd encM encM) encBool)
    {growth : I → ℕ} (hpoly : PolyBounded (fun x => (encI x).length) growth)
    (hgrowth : ∀ x s r a, r ∈ G.rounds x → a ∈ G.choices x r →
      (encS (G.branch x r a s)).length ≤ (encS s).length + growth x)
    (Inv : I → List R → S → Prop)
    (hinv_init : ∀ x, Inv x (G.rounds x) (G.init x))
    (hinv_branch : ∀ x r rs s a,
      Inv x (r :: rs) s → a ∈ G.choices x r → Inv x rs (G.branch x r a s))
    (hmin : ∀ x r rs s, Inv x (r :: rs) s →
      ∃ a ∈ G.choices x r, G.estimate x (G.branch x r a s) ≤ G.estimate x s) :
    ComputableInPolyTime G.run encI encS ∧
      ∀ x, Inv x [] (G.run x) ∧ G.estimate x (G.run x) ≤ G.estimate x (G.init x) :=
  ⟨G.computableInPolyTime_run hrounds hchoices hinit hbranch hestimate hle hpoly hgrowth,
    G.run_spec Inv hinv_init hinv_branch hmin⟩

end CombinedSpec

end PolyTimeChoiceGreedyInput

end Cslib.Computability
