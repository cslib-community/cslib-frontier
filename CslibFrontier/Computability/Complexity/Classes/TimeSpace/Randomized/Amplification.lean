/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Randomized.Verdict
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Space
import CslibFrontier.Foundations.Analysis.ENNRealFraction
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Ring

/-!
# Space-preserving majority-vote error amplification on fair-coin machines

Given a fair-coin multi-tape Turing machine `machine : Turing.MultiTapePTM k Bool State` halting
within time `T` and work space `S`, `Turing.MultiTapePTM.repeatMajority` executes `m` independent
trials on disjoint `k`-tape slices (`m * k` work tapes total), rewinding the input head between
trials in at most `T + 2` steps (independently of the input length), counting accepting runs in
the finite control state `Fin (m + 1)`, and emitting `[true]` iff strictly more than `threshold`
trials accept [AroraBarak09].

With `m = 2 * (6 * r)` and `threshold = 6 * r`, `Cslib.card_filter_card_filter_le_le` reduces
two-sided error `≤ 1 / 3` to `≤ 2 ^ (-r)` in time `(2 * (6 * r)) * (2 * T + 2)` and work space
`(2 * (6 * r) * k) * (2 * S + 1)`, preserving both sublinear time and sublinear space bounds up to
a constant factor depending only on `r` and `k`.

## Main definitions

* `Turing.MultiTapePTM.MajorityState`: finite control states for `repeatMajority`.
* `Turing.MultiTapePTM.repeatMajority`: space-preserving `m`-trial majority-vote repetition.

## Main results

* `Turing.MultiTapePTM.runsInSpace_toNTM_repeatMajority`: work-space preservation.
* `Turing.MultiTapePTM.repeatMajority_amplifies`: halting time and `≤ 2 ^ (-r)` error bound.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.4][AroraBarak09]
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine
open scoped ENNReal

variable {k : ℕ} {State : Type} {input : List Bool}

/-- Control states for `repeatMajority`. -/
inductive MajorityState (State : Type) (m : ℕ) : Type
  | run (trial : Fin m) (acc : Fin (m + 1)) (q : State) (out : Option Bool)
  | rewind (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool)
  deriving DecidableEq

instance [Finite State] (m : ℕ) : Finite (MajorityState State m) :=
  Finite.of_equiv ((Fin m × Fin (m + 1) × State × Option Bool) ⊕ (Fin m × Fin (m + 1) × Bool))
    { toFun
        | .inl (t, a, q, o) => .run t a q o
        | .inr (t, a, b) => .rewind t a b
      invFun
        | .run t a q o => .inl (t, a, q, o)
        | .rewind t a b => .inr (t, a, b)
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def sliceUpdate {m : ℕ} {β : Type*} (W : Fin (m * k) → β) (trial : Fin m)
    (v : Fin k → β) : Fin (m * k) → β :=
  fun l => if (finProdFinEquiv.symm l).1 = trial then v (finProdFinEquiv.symm l).2 else W l

private def sliceAction {m : ℕ} (trial : Fin m) (v : Fin k → Option (Option Bool) × SignType) :
    Fin (m * k) → Option (Option Bool) × SignType :=
  fun l => if (finProdFinEquiv.symm l).1 = trial then v (finProdFinEquiv.symm l).2 else (none, 0)

private def nextAcc {m : ℕ} (acc : Fin (m + 1)) (inc : Bool) : Fin (m + 1) :=
  if inc then ⟨min (acc.val + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ else acc

private def majorityStepAction {m : ℕ} (threshold : ℕ) (trial : Fin m) (acc : Fin (m + 1))
    (o : Option Bool) (a : Turing.Action k Bool State) :
    Turing.Action (m * k) Bool (MajorityState State m) :=
  let nextOut := (OutputSummary.ofList (o.toList ++ a.output.toList)).toOption
  match a.state with
  | some q' =>
    ⟨a.inputTape, sliceAction trial a.workTapes, none, some (.run trial acc q' nextOut)⟩
  | none =>
    let acc' := nextAcc acc (decide (nextOut = some true))
    if h : trial.val + 1 < m then
      ⟨a.inputTape, sliceAction trial a.workTapes, none,
        some (.rewind ⟨trial.val + 1, h⟩ acc' false)⟩
    else
      ⟨a.inputTape, sliceAction trial a.workTapes, some (decide (threshold < acc'.val)), none⟩

/-- **Space-preserving majority-vote repetition**: runs `machine` independently `m` times on
disjoint `k`-tape slices, rewinding the input head between trials in `≤ T + 2` steps (with no
dependence on input length), counting accepting runs in finite control, and emitting `[true]` iff
strictly more than `threshold` trials accept. -/
def repeatMajority (machine : MultiTapePTM k Bool State) (m threshold : ℕ) (hm : 0 < m) :
    MultiTapePTM (m * k) Bool (MajorityState State m) where
  initial := .run ⟨0, hm⟩ 0 machine.initial none
  tr state symbol work _ bit :=
    match state with
    | .run trial acc q out =>
      let a := Action.emptyOracleEquiv
        (machine.tr q symbol (fun i => work (finProdFinEquiv (trial, i))) Empty.elim bit)
      .step (majorityStepAction threshold trial acc out a) Empty.elim Empty.elim
    | .rewind trial acc false =>
      .step ⟨-1, fun _ => (none, 0), none, some (.rewind trial acc true)⟩ Empty.elim Empty.elim
    | .rewind trial acc true =>
      match symbol with
      | some _ =>
        .step ⟨-1, fun _ => (none, 0), none, some (.rewind trial acc true)⟩ Empty.elim Empty.elim
      | none =>
        .step ⟨1, fun _ => (none, 0), none, some (.run trial acc machine.initial none)⟩
          Empty.elim Empty.elim

private def majEmbed {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1)) (c : Cfg k Bool State input) :
    Cfg (m * k) Bool (MajorityState State m) input :=
  let acc' := nextAcc acc (decide (c.output = [true]))
  match c.state with
  | some q =>
    ⟨some (.run trial acc q (OutputSummary.ofList c.output).toOption), c.inputPos,
      sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩
  | none =>
    if h : trial.val + 1 < m then
      ⟨some (.rewind ⟨trial.val + 1, h⟩ acc' false), c.inputPos,
        sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩
    else
      ⟨none, c.inputPos, sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos,
        [decide (threshold < acc'.val)]⟩

private def majConfig {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1))
    (c : Config k Bool State Empty input) :
    Config (m * k) Bool (MajorityState State m) Empty input :=
  ⟨majEmbed threshold W P trial acc c.tapes, Empty.elim⟩

private theorem apply_majorityStepAction {m : ℕ} (threshold : ℕ)
    (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1))
    (c : Cfg k Bool State input) (q : State) (a : Turing.Action k Bool State) :
    (majorityStepAction threshold trial acc (OutputSummary.ofList c.output).toOption a).apply
        ⟨some (.run trial acc q (OutputSummary.ofList c.output).toOption), c.inputPos,
          sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩ =
      majEmbed threshold W P trial acc (a.apply c) := by
  have hwt (out : Option Bool) (st : Option (MajorityState State m)) :
      ((⟨a.inputTape, sliceAction trial a.workTapes, out, st⟩ :
        Turing.Action (m * k) Bool (MajorityState State m)).apply
          ⟨some (.run trial acc q (OutputSummary.ofList c.output).toOption), c.inputPos,
            sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩).workTapes =
        sliceUpdate W trial (a.apply c).workTapes := by
    funext l z
    simp only [Turing.Action.apply_workTapes, sliceAction, sliceUpdate]
    split_ifs with h1
    · cases (a.workTapes (finProdFinEquiv.symm l).2).1 <;> rfl
    · rfl
  have hwp : (fun l => sliceUpdate P trial c.workTapePos l +
      ((sliceAction trial a.workTapes l).2 : ℤ)) =
      sliceUpdate P trial (a.apply c).workTapePos := by
    funext l
    simp only [Turing.Action.apply_workTapePos, sliceAction, sliceUpdate]
    split_ifs <;> simp
  have hout_eq : decide ((OutputSummary.ofList ((OutputSummary.ofList c.output).toOption.toList ++
        a.output.toList)).toOption = some true) =
      decide (c.output ++ a.output.toList = [true]) := by
    simp only [OutputSummary.ofList_toOption_append, OutputSummary.toOption_eq_some_true_iff,
      OutputSummary.ofList_eq_accept_iff]
  simp only [majorityStepAction]
  cases ha : a.state with
  | some q' =>
    refine Cfg.ext (by simp [majEmbed, ha, OutputSummary.ofList_toOption_append])
      (by simp [majEmbed, ha]) ?_ ?_ (by simp [majEmbed, ha])
    · simpa only [majEmbed, Turing.Action.apply_state, ha] using hwt _ _
    · simpa only [Turing.Action.apply_workTapePos, majEmbed, Turing.Action.apply_state, ha]
        using hwp
  | none =>
    by_cases hlt : trial.val + 1 < m
    · refine Cfg.ext (by simp [majEmbed, ha, hlt, hout_eq])
        (by simp [majEmbed, ha, hlt]) ?_ ?_ (by simp [majEmbed, ha, hlt])
      · simpa only [hlt, ↓reduceDIte, majEmbed, Turing.Action.apply_state, ha] using hwt _ _
      · simpa only [hlt, ↓reduceDIte, Turing.Action.apply_workTapePos, majEmbed,
          Turing.Action.apply_state, ha] using hwp
    · refine Cfg.ext (by simp [majEmbed, ha, hlt])
        (by simp [majEmbed, ha, hlt]) ?_ ?_
        (by simp [majEmbed, ha, hlt, hout_eq])
      · simpa only [hlt, ↓reduceDIte, majEmbed, Turing.Action.apply_state, ha] using hwt _ _
      · simpa only [hlt, ↓reduceDIte, Turing.Action.apply_workTapePos, majEmbed,
          Turing.Action.apply_state, ha] using hwp

private theorem step_repeatMajority_run {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) {c : Config k Bool State Empty input} {q : State}
    (hs : c.tapes.state = some q) (bit : Bool) :
    ((repeatMajority machine m threshold hm).withCoin bit).step
        (majConfig threshold W P trial acc c) =
      majConfig threshold W P trial acc ((machine.withCoin bit).step c) := by
  have hm_step := step_withCoin_of_state machine hs bit
  have hwork : (fun i : Fin k => (majEmbed threshold W P trial acc c.tapes).workTapeSymbols
      (finProdFinEquiv (trial, i))) = c.tapes.workTapeSymbols := by
    funext i
    simp [Cfg.workTapeSymbols, majEmbed, hs, sliceUpdate]
  have hin : (majEmbed threshold W P trial acc c.tapes).inputSymbol = c.tapes.inputSymbol := by
    simp [Cfg.inputSymbol, majEmbed, hs]
  have hstep := step_withCoin_of_state (repeatMajority machine m threshold hm)
    (c := majConfig threshold W P trial acc c)
    (q := .run trial acc q (OutputSummary.ofList c.tapes.output).toOption)
    (by simp [majConfig, majEmbed, hs]) bit
  rw [Config.eq_iff_tapes_eq, hstep]
  simp only [repeatMajority, majConfig, hin, hwork, emptyOracleEquiv_step]
  rw [hm_step]
  have hcfg_eq : majEmbed threshold W P trial acc c.tapes =
      ⟨some (.run trial acc q (OutputSummary.ofList c.tapes.output).toOption), c.tapes.inputPos,
        sliceUpdate W trial c.tapes.workTapes, sliceUpdate P trial c.tapes.workTapePos, []⟩ := by
    simp [majEmbed, hs]
  rw [hcfg_eq]
  exact apply_majorityStepAction threshold W P trial acc c.tapes q _

private theorem step_repeatMajority_rewind_left {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool) (p : Fin (input.length + 2))
    (hcond : moved = false ∨ ∃ b, (⟨some (.rewind trial acc true), p, W, P, []⟩ :
      Cfg (m * k) Bool (MajorityState State m) input).inputSymbol = some b) (bit : Bool) :
    ((repeatMajority machine m threshold hm).withCoin bit).step
        ⟨⟨some (.rewind trial acc moved), p, W, P, []⟩, Empty.elim⟩ =
      ⟨⟨some (.rewind trial acc true), moveInputPos p (-1), W, P, []⟩, Empty.elim⟩ := by
  have hact : (⟨-1, fun _ => (none, 0), none, some (.rewind trial acc true)⟩ :
      Turing.Action (m * k) Bool (MajorityState State m)).apply
        ⟨some (.rewind trial acc moved), p, W, P, []⟩ =
      ⟨some (.rewind trial acc true), moveInputPos p (-1), W, P, []⟩ :=
    Cfg.ext rfl rfl (by funext l z; simp [Turing.Action.apply_workTapes])
      (by funext l; simp [Turing.Action.apply_workTapePos]) (by simp)
  rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
  rcases hcond with rfl | ⟨b, hsym⟩
  · simpa only [repeatMajority, emptyOracleEquiv_step] using hact
  · cases moved with
    | false => simpa only [repeatMajority, emptyOracleEquiv_step] using hact
    | true => simpa only [repeatMajority, hsym, emptyOracleEquiv_step] using hact

private theorem eval_repeatMajority_rewind_walk {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (rem : ℕ) :
    ∀ (p : Fin (input.length + 2)), p.val ≤ input.length →
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom (p.val + 1 + rem)
        ⟨⟨some (.rewind trial acc true), p, W, P, []⟩, Empty.elim⟩) =
      ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rem
        ⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩) := by
  intro p hp
  induction hj : p.val generalizing p with
  | zero =>
    obtain rfl : p = 0 := Fin.ext hj
    rw [show 0 + 1 + rem = rem + 1 by omega]
    refine eval_runClosedConfigFrom_succ_of_step _ (fun bit => ?_) rem
    rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
    have hsym : (⟨some (.rewind trial acc true), (0 : Fin (input.length + 2)), W, P, []⟩ :
        Cfg (m * k) Bool (MajorityState State m) input).inputSymbol = none := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp
    simp only [repeatMajority, hsym, emptyOracleEquiv_step]
    refine Cfg.ext rfl (Fin.ext (by simp [← SignType.pos_eq_one, val_moveInputPos_pos]))
      (by funext l z; simp [Turing.Action.apply_workTapes])
      (by funext l; simp [Turing.Action.apply_workTapePos]) (by simp)
  | succ j ih =>
    rw [show j + 1 + 1 + rem = (j + 1 + rem) + 1 by omega]
    have hsym : (⟨some (.rewind trial acc true), p, W, P, []⟩ :
        Cfg (m * k) Bool (MajorityState State m) input).inputSymbol = some input[j] := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp [hj, List.getElem?_eq_getElem (by omega : j < input.length)]
    rw [eval_runClosedConfigFrom_succ_of_step _
      (step_repeatMajority_rewind_left machine threshold hm W P trial acc true p
        (Or.inr ⟨input[j], hsym⟩))]
    have hval : (moveInputPos p (-1)).val = j := by
      rw [← SignType.neg_eq_neg_one, val_moveInputPos_neg, hj]
      omega
    exact ih (moveInputPos p (-1)) (by omega) hval

private theorem eval_repeatMajority_rewind {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (p : Fin (input.length + 2)) (rem : ℕ) :
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        (p.val - 1 + 2 + rem) ⟨⟨some (.rewind trial acc false), p, W, P, []⟩, Empty.elim⟩) =
      ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rem
        ⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩) := by
  have hval : (moveInputPos p (-1)).val = p.val - 1 := by
    rw [← SignType.neg_eq_neg_one, val_moveInputPos_neg]
  have hp_lt := p.isLt
  rw [show p.val - 1 + 2 + rem = (p.val - 1 + 1 + rem) + 1 by omega,
    eval_runClosedConfigFrom_succ_of_step _
      (step_repeatMajority_rewind_left machine threshold hm W P trial acc false p (Or.inl rfl)),
    ← hval]
  exact eval_repeatMajority_rewind_walk machine threshold hm W P trial acc rem _ (by omega)

private theorem repeatMajority_trial {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) :
    ∀ (fuel rest : ℕ) (c : Config k Bool State Empty input),
    (∀ fin ∈ (ProbComp.eval (machine.runClosedConfigFrom fuel c)).support,
      fin.tapes.state = none ∧
      ∀ fin' ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rest
          (majConfig threshold W P trial acc fin))).support,
        fin'.tapes.state = none) →
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom (fuel + rest)
        (majConfig threshold W P trial acc c)) =
      (ProbComp.eval (machine.runClosedConfigFrom fuel c)).bind fun fin =>
        ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rest
          (majConfig threshold W P trial acc fin)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rest c _
    simp [runClosedConfigFrom, runConfigFrom]
  | succ fuel ih =>
    intro rest c hfin
    cases hs : c.tapes.state with
    | none =>
      have hc_mem : c ∈ (ProbComp.eval (machine.runClosedConfigFrom (fuel + 1) c)).support := by
        rw [machine.eval_runClosedConfigFrom_eq_of_halted c (Nat.zero_le _)
          (by simp [runClosedConfigFrom, runConfigFrom, hs])]
        simp [runClosedConfigFrom, runConfigFrom]
      rw [machine.eval_runClosedConfigFrom_eq_of_halted c (Nat.zero_le _)
          (by simp [runClosedConfigFrom, runConfigFrom, hs]),
        show ProbComp.eval (machine.runClosedConfigFrom 0 c) = PMF.pure c by
          simp [runClosedConfigFrom, runConfigFrom], PMF.pure_bind]
      exact (repeatMajority machine m threshold hm).eval_runClosedConfigFrom_eq_of_halted _
        (Nat.le_add_left rest _) (hfin c hc_mem).2
    | some q =>
      rw [show fuel + 1 + rest = (fuel + rest) + 1 by omega,
        eval_runClosedConfigFrom_succ, eval_runClosedConfigFrom_succ, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun bit => ?_)
      rw [step_repeatMajority_run machine threshold hm W P trial acc hs bit]
      exact ih rest _ fun fin hmem => hfin fin (by
        rw [eval_runClosedConfigFrom_succ, PMF.mem_support_bind_iff]
        exact ⟨bit, by simp, hmem⟩)

private noncomputable def countTrials (p : PMF Bool) : ℕ → ℕ → PMF ℕ
  | 0, acc => PMF.pure acc
  | n + 1, acc => p.bind fun b => countTrials p n (if b then acc + 1 else acc)

private theorem countTrials_eq_map {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → Bool)
    (m acc : ℕ) :
    countTrials ((PMF.uniformOfFintype Ω).map f) m acc =
      (PMF.uniformOfFintype (Fin m → Ω)).map fun ω =>
        acc + (Finset.univ.filter fun i => f (ω i) = true).card := by
  induction m generalizing acc with
  | zero =>
    simp [countTrials, PMF.map, Function.comp_def]
  | succ m ih =>
    rw [countTrials, PMF.bind_map, ← PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ => Ω),
      PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    dsimp only [Function.comp_apply]
    rw [ih, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun rest => ?_)
    simp only [Function.comp_apply, Fin.consEquiv_apply, Finset.card_filter, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    cases f x
    · simp
    · simp
      omega

private theorem inputPos_le_of_mem_support_runClosed (machine : MultiTapePTM k Bool State) (T : ℕ)
    {fin : Config k Bool State Empty input}
    (hfin : fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support) :
    fin.tapes.inputPos.val ≤ T + 1 := by
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.mem_support_map_iff] at hfin
  obtain ⟨cs, hcs, rfl⟩ := hfin
  have hlen := BitString.mem_support_uniformList_iff.mp hcs
  have hstep_pos : ∀ (l : List Bool) (c : Config k Bool State Empty input),
      (machine.runClosedConfigFromCoins l c).tapes.inputPos.val ≤
        c.tapes.inputPos.val + l.length := by
    intro l
    induction l with
    | nil =>
      intro c
      simp [runClosedConfigFromCoins]
    | cons b l ihl =>
      intro c
      have h1 := ihl ((machine.withCoin b).step c)
      have h2 := inputPos_step_le machine b c
      simp only [runClosedConfigFromCoins, List.foldl_cons, List.length_cons] at h1 ⊢
      omega
  have h0 := hstep_pos cs (machine.initialConfig input)
  have hi : (machine.initialConfig input).tapes.inputPos.val = 1 := by
    simp only [MultiTapeMachine.initialConfig, Cfg.init, Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem majConfig_init_eq {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ)
    (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1))
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) :
    (⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩ :
      Config (m * k) Bool (MajorityState State m) Empty input) =
      majConfig threshold W P trial acc (machine.initialConfig input) := by
  rw [Config.eq_iff_tapes_eq]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext l
    simp only [majConfig, majEmbed, MultiTapeMachine.initialConfig, Cfg.init, sliceUpdate]
    split_ifs with hl
    · exact (hblank l (by rw [hl])).1
    · rfl
  · funext l
    simp only [majConfig, majEmbed, MultiTapeMachine.initialConfig, Cfg.init, sliceUpdate]
    split_ifs with hl
    · exact (hblank l (by rw [hl])).2
    · rfl

private theorem nextAcc_val_of_lt {m : ℕ} {acc : Fin (m + 1)} (h : acc.val < m) (b : Bool) :
    (nextAcc acc b).val = if b then acc.val + 1 else acc.val := by
  cases b <;> simp [nextAcc, Nat.min_eq_left (by omega : acc.val + 1 ≤ m)]

private theorem repeatMajority_cont_step {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {T rem : ℕ} (trial : Fin m) (hrem : trial.val + (rem + 1) = m)
    (acc : Fin (m + 1)) (hacc : acc.val ≤ trial.val) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ)
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0)
    (ih : ∀ (t' : Fin m), t'.val + rem = m → ∀ (a' : Fin (m + 1)), a'.val ≤ t'.val →
      ∀ (W' : Fin (m * k) → ℤ → Option Bool) (P' : Fin (m * k) → ℤ),
      (∀ l, t'.val ≤ (finProdFinEquiv.symm l).1.val → W' l = (fun _ => none) ∧ P' l = 0) →
      (∀ fin ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
          (rem * (2 * T + 2))
          (majConfig threshold W' P' t' a' (machine.initialConfig input)))).support,
        fin.tapes.state = none) ∧
      (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
          (rem * (2 * T + 2))
          (majConfig threshold W' P' t' a' (machine.initialConfig input)))).map
          (fun c => c.tapes.output) =
        (countTrials ((ProbComp.eval (machine.runClosed T input)).map fun w => decide (w = [true]))
          rem a'.val).map fun cnt => [decide (threshold < cnt)])
    {fin : Config k Bool State Empty input}
    (hfin : fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support)
    (hst : fin.tapes.state = none) :
    (∀ fin' ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        ((T + 2) + rem * (2 * T + 2)) (majConfig threshold W P trial acc fin))).support,
      fin'.tapes.state = none) ∧
    (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        ((T + 2) + rem * (2 * T + 2)) (majConfig threshold W P trial acc fin))).map
        (fun c => c.tapes.output) =
      (countTrials ((ProbComp.eval (machine.runClosed T input)).map fun w =>
          decide (w = [true])) rem
        (if decide (fin.tapes.output = [true]) then acc.val + 1 else acc.val)).map
        fun cnt => [decide (threshold < cnt)] := by
  have hacc_lt : acc.val < m := by omega
  rcases Nat.eq_zero_or_pos rem with rfl | hrem_pos
  · have hnot : ¬ trial.val + 1 < m := by omega
    have hmaj : (majConfig threshold W P trial acc fin).tapes.state = none := by
      simp [majConfig, majEmbed, hst, hnot]
    rw [(repeatMajority machine m threshold hm).eval_runClosedConfigFrom_eq_of_halted _
      (Nat.zero_le _) (by simp [runClosedConfigFrom, runConfigFrom, hmaj])]
    refine ⟨fun fin' hfin' => ?_, ?_⟩
    · rw [runClosedConfigFrom, runConfigFrom, MultiTapeMachine.runConfigFrom_zero,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hfin'
      exact hfin' ▸ hmaj
    · simp [runClosedConfigFrom, runConfigFrom, majConfig, majEmbed, hst, hnot, countTrials,
        nextAcc_val_of_lt hacc_lt]
  · have hlt : trial.val + 1 < m := by omega
    let nextTrial : Fin m := ⟨trial.val + 1, hlt⟩
    let acc' := nextAcc acc (decide (fin.tapes.output = [true]))
    let W' := sliceUpdate W trial fin.tapes.workTapes
    let P' := sliceUpdate P trial fin.tapes.workTapePos
    have hacc'_val : acc'.val =
        if decide (fin.tapes.output = [true]) then acc.val + 1 else acc.val :=
      nextAcc_val_of_lt hacc_lt _
    have hblank' : ∀ l, nextTrial.val ≤ (finProdFinEquiv.symm l).1.val →
        W' l = (fun _ => none) ∧ P' l = 0 := by
      intro l hl
      have hne : (finProdFinEquiv.symm l).1 ≠ trial := fun heq => by
        dsimp only [nextTrial] at hl
        omega
      simpa only [W', P', sliceUpdate, hne, ↓reduceIte] using
        hblank l (by dsimp only [nextTrial] at hl; omega)
    have hrec := ih nextTrial (by dsimp only [nextTrial]; omega) acc'
      (by rw [hacc'_val]; dsimp only [nextTrial]; split_ifs <;> omega) W' P' hblank'
    have hp := inputPos_le_of_mem_support_runClosed machine T hfin
    have hfuel : fin.tapes.inputPos.val - 1 + 2 +
        ((T + 2 - (fin.tapes.inputPos.val - 1 + 2)) + rem * (2 * T + 2)) =
        (T + 2) + rem * (2 * T + 2) := by omega
    have hmaj : majConfig threshold W P trial acc fin =
        ⟨⟨some (.rewind nextTrial acc' false), fin.tapes.inputPos, W', P', []⟩, Empty.elim⟩ := by
      simp [majConfig, majEmbed, hst, hlt, nextTrial, acc', W', P']
    rw [hmaj, ← hfuel, eval_repeatMajority_rewind, majConfig_init_eq machine threshold W' P'
      nextTrial acc' hblank',
      (repeatMajority machine m threshold hm).eval_runClosedConfigFrom_eq_of_halted _
        (Nat.le_add_left _ _) hrec.1]
    exact ⟨hrec.1, by simpa only [hacc'_val] using hrec.2⟩

private theorem repeatMajority_from {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {T : ℕ}
    (hhalt : ∀ fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support,
      fin.tapes.state = none) :
    ∀ (rem : ℕ) (trial : Fin m), trial.val + rem = m → ∀ (acc : Fin (m + 1)),
      acc.val ≤ trial.val → ∀ (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ),
      (∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) →
      (∀ fin ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
          (rem * (2 * T + 2))
          (majConfig threshold W P trial acc (machine.initialConfig input)))).support,
        fin.tapes.state = none) ∧
      (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
          (rem * (2 * T + 2))
          (majConfig threshold W P trial acc (machine.initialConfig input)))).map
          (fun c => c.tapes.output) =
        (countTrials ((ProbComp.eval (machine.runClosed T input)).map fun w => decide (w = [true]))
          rem acc.val).map fun cnt => [decide (threshold < cnt)] := by
  intro rem
  induction rem with
  | zero =>
    intro trial hrem
    omega
  | succ rem ih =>
    intro trial hrem acc hacc W P hblank
    have hstep_eq : (rem + 1) * (2 * T + 2) = T + ((T + 2) + rem * (2 * T + 2)) := by ring
    have hcont (fin) (hfin : fin ∈ (ProbComp.eval
        (machine.runClosedConfigFrom T (machine.initialConfig input))).support) :=
      repeatMajority_cont_step machine threshold hm trial hrem acc hacc W P hblank ih hfin
        (hhalt fin hfin)
    rw [hstep_eq, repeatMajority_trial machine threshold hm W P trial acc T _ _
      (fun fin hfin => ⟨hhalt fin hfin, (hcont fin hfin).1⟩)]
    refine ⟨fun fin' hfin' => ?_, ?_⟩
    · rw [PMF.mem_support_bind_iff] at hfin'
      obtain ⟨fin, hfin, hmem⟩ := hfin'
      exact (hcont fin hfin).1 fin' hmem
    · rw [PMF.map_bind, countTrials, PMF.map_bind]
      conv_rhs =>
        arg 1
        rw [runClosed_eq_map, ProbComp.eval_map, PMF.map_comp]
      rw [PMF.bind_map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun fin hfin => by
        simpa only [Function.comp_apply, decide_eq_true_eq] using (hcont fin hfin).2

private def MajReach {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ) (S : ℕ)
    (d : Config (m * k) Bool (MajorityState State m) Empty input) : Prop :=
  (∀ l, d.tapes.workTapePos l ∈ window S) ∧
  ((∃ (trial : Fin m) (acc : Fin (m + 1)) (W : Fin (m * k) → ℤ → Option Bool)
      (P : Fin (m * k) → ℤ) (coins : List Bool),
      (∀ l, P l ∈ window S) ∧
      (∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) ∧
      d = majConfig threshold W P trial acc
        (machine.runClosedConfigFromCoins coins (machine.initialConfig input))) ∨
   (∃ (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool) (p : Fin (input.length + 2))
      (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ),
      (moved = true → p.val ≤ input.length) ∧
      (∀ l, P l ∈ window S) ∧
      (∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) ∧
      d = ⟨⟨some (.rewind trial acc moved), p, W, P, []⟩, Empty.elim⟩) ∨
   d.tapes.state = none)

private theorem majReach_step_rewind {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ)
    (hm : 0 < m) {S : ℕ} (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool)
    (p : Fin (input.length + 2)) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (hple : moved = true → p.val ≤ input.length) (hP : ∀ l, P l ∈ window S)
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0)
    (bit : Bool) :
    MajReach machine threshold S (((repeatMajority machine m threshold hm).withCoin bit).step
      ⟨⟨some (.rewind trial acc moved), p, W, P, []⟩, Empty.elim⟩) := by
  have hp_lt := p.isLt
  have hneg_le : (moveInputPos p (-1)).val ≤ input.length := by
    rw [← SignType.neg_eq_neg_one, val_moveInputPos_neg]
    omega
  cases moved with
  | false =>
    rw [step_repeatMajority_rewind_left machine threshold hm W P trial acc false p (Or.inl rfl)]
    exact ⟨hP, Or.inr (Or.inl ⟨trial, acc, true, _, W, P, fun _ => hneg_le, hP, hblank, rfl⟩)⟩
  | true =>
    cases hsym : (⟨some (.rewind trial acc true), p, W, P, []⟩ :
        Cfg (m * k) Bool (MajorityState State m) input).inputSymbol with
    | some b =>
      rw [step_repeatMajority_rewind_left machine threshold hm W P trial acc true p
        (Or.inr ⟨b, hsym⟩)]
      exact ⟨hP, Or.inr (Or.inl ⟨trial, acc, true, _, W, P, fun _ => hneg_le, hP, hblank, rfl⟩)⟩
    | none =>
      have hp0 : p = 0 := by
        have hle := hple rfl
        rw [Cfg.inputSymbol_eq_inputAt, inputAt] at hsym
        split_ifs at hsym with h0
        · exact Fin.ext h0
        · have hge : input.length ≤ p.val - 1 := List.getElem?_eq_none_iff.mp hsym
          have : 0 < p.val := Nat.pos_of_ne_zero h0
          omega
      subst hp0
      have hstep : ((repeatMajority machine m threshold hm).withCoin bit).step
          (⟨⟨some (.rewind trial acc true), 0, W, P, []⟩, Empty.elim⟩ :
            Config (m * k) Bool (MajorityState State m) Empty input) =
          ⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩ := by
        rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
        simp only [repeatMajority, hsym, emptyOracleEquiv_step]
        refine Cfg.ext rfl (Fin.ext (by simp [← SignType.pos_eq_one, val_moveInputPos_pos]))
          ?_ ?_ (by simp)
        · funext l z
          simp [Turing.Action.apply_workTapes]
        · funext l
          simp [Turing.Action.apply_workTapePos]
      rw [hstep]
      exact ⟨hP, Or.inl ⟨trial, acc, W, P, [], hP, hblank,
        majConfig_init_eq machine threshold W P trial acc hblank⟩⟩

private theorem majReach_step {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ)
    (hm : 0 < m) {S : ℕ} (hs : machine.toNTM.RunsInSpace input S) (bit : Bool)
    {d : Config (m * k) Bool (MajorityState State m) Empty input}
    (hd : MajReach machine threshold S d) :
    MajReach machine threshold S
      (((repeatMajority machine m threshold hm).withCoin bit).step d) := by
  have hwin_slice (P : Fin (m * k) → ℤ) (hP : ∀ l, P l ∈ window S) (trial : Fin m)
      (coins : List Bool) (l : Fin (m * k)) :
      sliceUpdate P trial
        (machine.runClosedConfigFromCoins coins (machine.initialConfig input)).tapes.workTapePos
        l ∈ window S := by
    simp only [sliceUpdate]
    split_ifs
    · exact workTapePos_runClosedCoins_mem_window machine hs coins _
    · exact hP l
  rcases hd with ⟨hwin, ⟨trial, acc, W, P, coins, hP, hblank, rfl⟩ |
    ⟨trial, acc, moved, p, W, P, hple, hP, hblank, rfl⟩ | hst⟩
  · set c := machine.runClosedConfigFromCoins coins (machine.initialConfig input)
    cases hcs : c.tapes.state with
    | some q =>
      rw [step_repeatMajority_run machine threshold hm W P trial acc hcs bit]
      have hnext : (machine.withCoin bit).step c =
          machine.runClosedConfigFromCoins (coins ++ [bit]) (machine.initialConfig input) :=
        (replay_append machine coins [bit] _).symm
      rw [hnext]
      refine ⟨fun l => ?_, Or.inl ⟨trial, acc, W, P, coins ++ [bit], hP, hblank, rfl⟩⟩
      simp only [majConfig, majEmbed]
      cases (machine.runClosedConfigFromCoins (coins ++ [bit])
        (machine.initialConfig input)).tapes.state with
      | some _ => exact hwin_slice P hP trial (coins ++ [bit]) l
      | none =>
        split_ifs
        · exact hwin_slice P hP trial (coins ++ [bit]) l
        · exact hwin_slice P hP trial (coins ++ [bit]) l
    | none =>
      by_cases hlt : trial.val + 1 < m
      · have hrew : majConfig threshold W P trial acc c =
            ⟨⟨some (.rewind ⟨trial.val + 1, hlt⟩ (nextAcc acc (decide (c.tapes.output = [true])))
              false), c.tapes.inputPos, sliceUpdate W trial c.tapes.workTapes,
              sliceUpdate P trial c.tapes.workTapePos, []⟩, Empty.elim⟩ := by
          simp [majConfig, majEmbed, hcs, hlt]
        rw [hrew]
        refine majReach_step_rewind machine threshold hm ⟨trial.val + 1, hlt⟩ _ false
          c.tapes.inputPos _ _ (by simp) (hwin_slice P hP trial coins) (fun l hl => ?_) bit
        have hne : (finProdFinEquiv.symm l).1 ≠ trial := fun heq => by
          rw [heq] at hl
          exact Nat.not_succ_le_self trial.val hl
        simpa only [sliceUpdate, hne, ↓reduceIte] using
          hblank l ((Nat.le_succ trial.val).trans hl)
      · have hst' : (majConfig threshold W P trial acc c).tapes.state = none := by
          simp [majConfig, majEmbed, hcs, hlt]
        rw [show ((repeatMajority machine m threshold hm).withCoin bit).step
            (majConfig threshold W P trial acc c) = majConfig threshold W P trial acc c by
          rw [Config.eq_iff_tapes_eq, step_withCoin_tapes_eq, MultiTapeTM.step_of_halt hst']]
        exact ⟨hwin, Or.inr (Or.inr hst')⟩
  · exact majReach_step_rewind machine threshold hm trial acc moved p W P hple hP hblank bit
  · rw [show ((repeatMajority machine m threshold hm).withCoin bit).step d = d by
      rw [Config.eq_iff_tapes_eq, step_withCoin_tapes_eq, MultiTapeTM.step_of_halt hst]]
    exact ⟨hwin, Or.inr (Or.inr hst)⟩

/-- `repeatMajority` preserves work space up to the constant factor `(m * k) * (2 * S + 1)`. -/
theorem runsInSpace_toNTM_repeatMajority {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {S : ℕ} (hs : machine.toNTM.RunsInSpace input S) :
    (repeatMajority machine m threshold hm).toNTM.RunsInSpace input ((m * k) * (2 * S + 1)) := by
  intro p
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨j, rfl⟩ l
  obtain ⟨coins, -, hcoins⟩ := ((repeatMajority machine m threshold hm).exists_runPath_toNTM_iff).mp
    ⟨p.toRunPath.take j, RelSeries.head_take _ _, rfl, RelSeries.last_take _ _⟩
  rw [← hcoins, p.head_eq, initCfg_toNTM, ← tapes_runClosedConfigFromCoins]
  have hreach : ∀ cs (d : Config (m * k) Bool (MajorityState State m) Empty input),
      MajReach machine threshold S d →
      MajReach machine threshold S
        ((repeatMajority machine m threshold hm).runClosedConfigFromCoins cs d) := by
    intro cs
    induction cs with
    | nil => exact fun _ h => h
    | cons b cs ih => exact fun d hd => ih _ (majReach_step machine threshold hm hs b hd)
  have hinit_cfg : (repeatMajority machine m threshold hm).initialConfig input =
      ⟨⟨some (.run ⟨0, hm⟩ 0 machine.initial none), 1, fun _ _ => none, fun _ => 0, []⟩,
        Empty.elim⟩ := by
    rw [Config.eq_iff_tapes_eq]
    rfl
  have hinit : MajReach machine threshold S
      ((repeatMajority machine m threshold hm).initialConfig input) :=
    ⟨fun _ => by simp [MultiTapeMachine.initialConfig, Cfg.init, mem_window],
      Or.inl ⟨⟨0, hm⟩, 0, fun _ _ => none, fun _ => 0, [], fun _ => by simp [mem_window],
        fun _ _ => ⟨rfl, rfl⟩,
        hinit_cfg.trans (majConfig_init_eq (input := input) machine threshold (fun _ _ => none)
          (fun _ => 0) ⟨0, hm⟩ 0 (fun _ _ => ⟨rfl, rfl⟩))⟩⟩
  exact (hreach coins _ hinit).1 l

private theorem majority_eval_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {r : ℕ}
    (f : Ω → Bool) (b : Bool) (G : Finset Ω) (hG : 2 * Fintype.card Ω ≤ 3 * G.card)
    (hsub : ∀ ω : Fin (2 * (6 * r)) → Ω,
      decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) ≠ b →
        (Finset.univ.filter fun i => ω i ∈ G).card ≤ 6 * r) :
    ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r ≤
      ((PMF.uniformOfFintype (Fin (2 * (6 * r)) → Ω)).map fun ω =>
        [decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card)]) [b] := by
  classical
  have hpow : 2 ^ r * 8 ^ (6 * r) ≤ 9 ^ (6 * r) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) r
  have hbound := Cslib.card_filter_card_filter_le_le G hG (6 * r)
  set N := Fintype.card (Fin (2 * (6 * r)) → Ω)
  have hN : N = Fintype.card Ω ^ (2 * (6 * r)) := by simp [N]
  have hNpos : N ≠ 0 := Fintype.card_ne_zero
  set good := Finset.univ.filter fun ω : Fin (2 * (6 * r)) → Ω =>
    decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) = b
  set bad := Finset.univ.filter fun ω : Fin (2 * (6 * r)) → Ω =>
    decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) ≠ b
  have hbad_le : bad.card ≤ (Finset.univ.filter fun ω : Fin (2 * (6 * r)) → Ω =>
      (Finset.univ.filter fun i => ω i ∈ G).card ≤ 6 * r).card :=
    Finset.card_le_card fun ω hω => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub ω (Finset.mem_filter.mp hω).2⟩
  have hbad_mul : 2 ^ r * bad.card ≤ N := by
    have h1 : 9 ^ (6 * r) * (2 ^ r * bad.card) ≤ 9 ^ (6 * r) * N := by
      calc 9 ^ (6 * r) * (2 ^ r * bad.card)
          = 2 ^ r * (9 ^ (6 * r) * bad.card) := by ring
        _ ≤ 2 ^ r * (8 ^ (6 * r) * Fintype.card Ω ^ (2 * (6 * r))) :=
            Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hbad_le).trans hbound)
        _ = (2 ^ r * 8 ^ (6 * r)) * N := by rw [hN]; ring
        _ ≤ 9 ^ (6 * r) * N := Nat.mul_le_mul_right _ hpow
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hsum_gb : good.card + bad.card = N := by
    simpa [good, bad, N] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * (6 * r)) → Ω)))
      (fun ω => decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) = b)
  have hgood_mul : (2 ^ r - 1) * N ≤ good.card * 2 ^ r := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have hmul : 2 ^ r * good.card + 2 ^ r * bad.card = 2 ^ r * N := by
      rw [← Nat.mul_add, hsum_gb]
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm good.card]
    omega
  have hmap : ((PMF.uniformOfFintype (Fin (2 * (6 * r)) → Ω)).map fun ω =>
        [decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card)]) [b] =
      (good.card : ℝ≥0∞) / N := by
    rw [PMF.map_apply]
    simp only [tsum_fintype, List.cons.injEq, and_true, PMF.uniformOfFintype_apply,
      eq_comm (a := b)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hmap]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    ennreal_nat_div_le_div (b := 2 ^ r) (by positivity) hNpos hgood_mul

/-- **Majority-vote amplification on `MultiTapePTM`**: repeating `machine` `2 * (6 * r)` times and
taking a strict majority amplifies two-sided error `≤ 1 / 3` to error `≤ 2 ^ (-r)` in time
`(2 * (6 * r)) * (2 * T + 2)`. -/
theorem repeatMajority_amplifies (machine : MultiTapePTM k Bool State) {T r : ℕ} (hr : 1 ≤ r)
    (hhalt : ∀ fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support,
      fin.tapes.state = none) :
    let hm : 0 < 2 * (6 * r) := by omega
    let M' := repeatMajority machine (2 * (6 * r)) (6 * r) hm
    let T' := (2 * (6 * r)) * (2 * T + 2)
    (∀ fin ∈ (ProbComp.eval (M'.runClosedConfigFrom T' (M'.initialConfig input))).support,
      fin.tapes.state = none) ∧
    (2 * 2 ^ T ≤ 3 * machine.acceptCoins input T →
      ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r ≤ ProbComp.eval (M'.runClosed T' input) [true]) ∧
    (3 * machine.acceptCoins input T ≤ 2 ^ T →
      ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r ≤ ProbComp.eval (M'.runClosed T' input) [false]) := by
  classical
  have hm : 0 < 2 * (6 * r) := by omega
  set M' := repeatMajority machine (2 * (6 * r)) (6 * r) hm
  set T' := (2 * (6 * r)) * (2 * T + 2)
  have hinit : M'.initialConfig input =
      majConfig (6 * r) (fun _ _ => none) (fun _ => 0) ⟨0, hm⟩ 0 (machine.initialConfig input) :=
    (show M'.initialConfig input =
      ⟨⟨some (.run ⟨0, hm⟩ 0 machine.initial none), 1, fun _ _ => none, fun _ => 0, []⟩,
        Empty.elim⟩ from Config.eq_iff_tapes_eq.mpr rfl).trans
      (majConfig_init_eq (input := input) machine (6 * r) (fun _ _ => none) (fun _ => 0)
        ⟨0, hm⟩ 0 (fun _ _ => ⟨rfl, rfl⟩))
  have hrun := repeatMajority_from machine (6 * r) hm hhalt (2 * (6 * r)) ⟨0, hm⟩ (by simp) 0
    (by simp) (fun _ _ => none) (fun _ => 0) (fun _ _ => ⟨rfl, rfl⟩)
  rw [← hinit] at hrun
  let f : (Fin T → Bool) → Bool := fun c =>
    decide (machine.runClosedCoins (List.ofFn c) input = [true])
  have heval_eq : ProbComp.eval (M'.runClosed T' input) =
      (PMF.uniformOfFintype (Fin (2 * (6 * r)) → (Fin T → Bool))).map fun ω =>
        [decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card)] := by
    have hp_eq : (ProbComp.eval (machine.runClosed T input)).map (fun w => decide (w = [true])) =
        (PMF.uniformOfFintype (Fin T → Bool)).map f := by
      rw [eval_runClosed_eq_map_coins, BitString.uniformList, PMF.map_comp, PMF.map_comp]
      rfl
    rw [runClosed_eq_map, ProbComp.eval_map, hrun.2, hp_eq, countTrials_eq_map, PMF.map_comp]
    simp [Function.comp_def]
  have hacc_card : (Finset.univ.filter fun c : Fin T → Bool => f c = true).card =
      machine.acceptCoins input T := by
    have hntm := (machine.runsInTime_toNTM_iff).mpr hhalt
    rw [acceptCoins]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq,
      runClosedCoins, tapes_runClosedConfigFromCoins]
    exact (and_iff_right_of_imp fun _ =>
      machine.halted_stepCoins (coins := List.ofFn c) hntm (by simp)).symm
  have hcard_Ω : Fintype.card (Fin T → Bool) = 2 ^ T := by simp
  refine ⟨hrun.1, fun hyes => ?_, fun hno => ?_⟩
  · rw [heval_eq]
    refine majority_eval_bound f true (Finset.univ.filter fun c => f c = true) ?_ fun ω hω => ?_
    · rw [hcard_Ω, hacc_card]
      exact hyes
    · simp only [ne_eq, decide_eq_true_eq, not_lt] at hω
      simpa [Finset.mem_filter] using hω
  · rw [heval_eq]
    refine majority_eval_bound f false (Finset.univ.filter fun c => f c = false) ?_ fun ω hω => ?_
    · have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin T → Bool))) (fun c => f c = true)
      simp only [Finset.card_univ, hcard_Ω, hacc_card, Bool.not_eq_true] at hsum
      omega
    · simp only [ne_eq, decide_eq_false_iff_not, not_not] at hω
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * (6 * r))))) (fun i => f (ω i) = true)
      simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hsum
      have heq : (Finset.univ.filter fun i => ω i ∈ Finset.univ.filter fun c => f c = false) =
          Finset.univ.filter fun i => f (ω i) = false := by
        ext i
        simp
      rw [heq]
      omega

/-- On an input where every `t`-step branch halts and `[true]` occurs with probability at least
`2 / 3`, at least `2 / 3` of all `2 ^ t` coin strings accept. -/
theorem two_mul_two_pow_le_acceptCoins_of_eval {machine : MultiTapePTM k Bool State}
    {t : ℕ} (ht : machine.toNTM.RunsInTime input t)
    (hprob : (2 / 3 : ℝ≥0∞) ≤ ProbComp.eval (machine.runClosed t input) [true]) :
    2 * 2 ^ t ≤ 3 * machine.acceptCoins input t := by
  have hacc := machine.acceptCoins_eq_mul_eval ht
  have hdiv : ProbComp.eval (machine.runClosed t input) [true] =
      (machine.acceptCoins input t : ℝ≥0∞) / 2 ^ t := by
    rw [hacc, div_eq_mul_inv, mul_comm (2 ^ t : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  rw [hdiv] at hprob
  exact ENNReal.two_div_three_le_natCast_div_two_pow_iff.mp hprob

/-- On an input where every `t`-step branch halts and `[false]` occurs with probability at least
`2 / 3`, at most `1 / 3` of all `2 ^ t` coin strings accept. -/
theorem three_mul_acceptCoins_le_two_pow_of_eval {machine : MultiTapePTM k Bool State}
    {t : ℕ} (ht : machine.toNTM.RunsInTime input t)
    (hprob : (2 / 3 : ℝ≥0∞) ≤ ProbComp.eval (machine.runClosed t input) [false]) :
    3 * machine.acceptCoins input t ≤ 2 ^ t := by
  have hsum : ProbComp.eval (machine.runClosed t input) [true] +
      ProbComp.eval (machine.runClosed t input) [false] ≤ 1 := by
    have hpair : ∑ x ∈ ({[true], [false]} : Finset (List Bool)),
        ProbComp.eval (machine.runClosed t input) x ≤ 1 := by
      rw [← (ProbComp.eval (machine.runClosed t input)).tsum_coe]
      exact sum_le_tsum _
    simpa [Finset.sum_pair (by decide : ([true] : List Bool) ≠ [false])] using hpair
  have h3p : (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] ≤ 1 := by
    have h3 : (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] +
        3 * (2 / 3 : ℝ≥0∞) ≤ 3 := by
      calc (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] + 3 * (2 / 3 : ℝ≥0∞)
          ≤ 3 * ProbComp.eval (machine.runClosed t input) [true] +
            3 * ProbComp.eval (machine.runClosed t input) [false] := by gcongr
        _ = 3 * (ProbComp.eval (machine.runClosed t input) [true] +
            ProbComp.eval (machine.runClosed t input) [false]) := by rw [← mul_add]
        _ ≤ 3 * 1 := by gcongr
        _ = 3 := mul_one 3
    have h32 : (3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) = 2 := by
      rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        mul_one]
    rw [h32] at h3
    have hle : (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] + 2 ≤ 1 + 2 := by
      norm_num at h3 ⊢
      exact h3
    exact (ENNReal.add_le_add_iff_right (by norm_num)).mp hle
  have hmul : (3 * machine.acceptCoins input t : ℝ≥0∞) ≤ (2 ^ t : ℝ≥0∞) := by
    calc (3 * machine.acceptCoins input t : ℝ≥0∞)
        = 3 * (2 ^ t * ProbComp.eval (machine.runClosed t input) [true]) := by
          rw [machine.acceptCoins_eq_mul_eval ht]
      _ = 2 ^ t * (3 * ProbComp.eval (machine.runClosed t input) [true]) := by ring
      _ ≤ 2 ^ t * 1 := by gcongr
      _ = 2 ^ t := mul_one _
  exact_mod_cast hmul

/-- For every `r ≥ 2`, `(2 ^ r - 1) / 2 ^ r` exceeds `2 / 3`. -/
theorem two_div_three_le_one_sub_two_pow_inv {r : ℕ} (hr : 2 ≤ r) :
    (2 / 3 : ℝ≥0∞) ≤ ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r := by
  have h4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hmul : 2 * 2 ^ r ≤ (2 ^ r - 1) * 3 := by omega
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    ennreal_nat_div_le_div (b := 3) (d := 2 ^ r) (by norm_num) (by positivity) hmul

end Turing.MultiTapePTM
