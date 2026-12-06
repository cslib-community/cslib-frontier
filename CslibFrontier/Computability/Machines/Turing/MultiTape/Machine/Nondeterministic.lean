/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape

/-!
# Fair-coin machines as nondeterministic machines

A closed fair-coin table offers one action for each coin at every running configuration. Keeping
the set of these actions gives a table with `Set`-valued choices
(`Turing.MultiTapePTM.branches`), and hence, through `Turing.MultiTapeMachine.toNTM`, the
nondeterministic machine `Turing.MultiTapePTM.toNTM`, which may take either action. A step of this
machine is a step of the table under some coin, and a halted configuration steps only to itself
on both sides. Hence the run paths of length `n` are exactly the replays of coin lists of length
`n`, and the configurations supported by a closed fair-coin run with clock `n` are exactly the
last configurations of these run paths.

In particular, a fair-coin machine that halts on every supported branch within its clock runs
within the same time as a nondeterministic machine. Its supported outputs at that clock are
exactly the outputs of its halted computation paths; halted self-loops allow their lengths to
differ without changing their endpoints.

## Main definitions

* `Turing.MultiTapePTM.branches`: the table permitting the action of either coin.
* `Turing.MultiTapePTM.toNTM`: the nondeterministic machine of a closed fair-coin table.

## Main results

* `Turing.MultiTapePTM.step_toNTM_iff`: a step is a deterministic step under some coin.
* `Turing.MultiTapePTM.exists_step_toNTM`: no configuration is stuck.
* `Turing.MultiTapePTM.exists_runPath_toNTM_iff`: run paths are the replays of coin lists.
* `Turing.MultiTapePTM.mem_support_runClosedConfigFrom_iff`: supported configurations are the last
  configurations of run paths of clock length.
* `Turing.MultiTapePTM.stepCoins_of_halted`: a halted configuration ignores its coins.
* `Turing.MultiTapePTM.halted_stepCoins`, `Turing.MultiTapePTM.runsInTime_iff_stepCoins`: time
  bounds through coin replay.
* `Turing.MultiTapePTM.runsInTime_toNTM_iff`: time bounds through the support of a closed run.
* `Turing.MultiTapePTM.exists_computationPath_toNTM_iff`: computation paths of clock length end
  in exactly the supported configurations.
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {Symbol State : Type} {input : List Symbol}

/-- The table of a closed fair-coin machine with `Set`-valued choices: the actions of both
coins. -/
def branches (machine : MultiTapePTM k Symbol State) :
    MultiTapeMachine k Symbol State Empty Set where
  initial := machine.initial
  tr state symbol work answer := Set.range fun bit => machine.tr state symbol work answer bit

/-- The nondeterministic machine of a closed fair-coin table: at a running configuration, it may
take the action selected by either coin. -/
def toNTM (machine : MultiTapePTM k Symbol State) : MultiTapeNTM k Symbol State :=
  machine.branches.toNTM

/-- The nondeterministic view of a deterministic machine run as a fair-coin machine is the
deterministic machine itself. -/
theorem toNTM_ofDeterministic (tm : MultiTapeTM k Bool State) :
    (ofDeterministic tm : MultiTapePTM k Bool State).toNTM = tm.toMultiTapeNTM := by
  cases tm with
  | mk ntm det =>
  simp only [toNTM, branches, MultiTapeMachine.toNTM, ofDeterministic]
  congr with q s w a : 4
  simp only [Set.mem_range, exists_const]
  apply propext
  rw [eq_comm, Equiv.symm_apply_eq]
  exact eq_comm.trans (MultiTapeTM.tr_iff (tm := ⟨ntm, det⟩)).symm

variable (machine : MultiTapePTM k Symbol State)

/-- The nondeterministic machine starts where the fair-coin table does. -/
theorem initCfg_toNTM (input : List Symbol) :
    machine.toNTM.initCfg input = (machine.initialConfig input).tapes := rfl

/-- A transition of the nondeterministic machine is the transition of the table under some
coin. -/
theorem tr_toNTM_iff {state : State} {symbol : Option Symbol} {work : Fin k → Option Symbol}
    {action : Turing.Action k Symbol State} :
    machine.toNTM.Tr state symbol work action ↔
      ∃ bit, (machine.withCoin bit).toTM.Tr state symbol work action := by
  simp only [toNTM, MultiTapeMachine.toNTM, branches, Set.mem_range, toTM, MultiTapeTM.ofTr,
    withCoin]
  exact exists_congr fun bit => Action.emptyOracleEquiv.eq_symm_apply

/-- A step of the nondeterministic machine is a deterministic step under some coin. -/
theorem step_toNTM_iff {c c' : Cfg k Symbol State input} :
    machine.toNTM.Step c c' ↔ ∃ bit, (machine.withCoin bit).toTM.step c = c' := by
  simp only [← MultiTapeTM.step_iff, MultiTapeNTM.Step]
  cases c.state with
  | none => simp
  | some state => simp only [tr_toNTM_iff]; grind

/-- The nondeterministic machine of a fair-coin table is never stuck: every configuration has a
successor. -/
theorem exists_step_toNTM (c : Cfg k Symbol State input) : ∃ c', machine.toNTM.Step c c' :=
  ⟨_, (machine.step_toNTM_iff).mpr ⟨false, rfl⟩⟩

/-- One deterministic step under each coin of a list, on upstream configurations. -/
noncomputable def stepCoins (coins : List Bool) (c : Cfg k Symbol State input) :
    Cfg k Symbol State input :=
  coins.foldl (fun c bit => (machine.withCoin bit).toTM.step c) c

@[simp] theorem stepCoins_nil (c : Cfg k Symbol State input) : machine.stepCoins [] c = c := rfl

theorem stepCoins_cons (bit : Bool) (coins : List Bool) (c : Cfg k Symbol State input) :
    machine.stepCoins (bit :: coins) c =
      machine.stepCoins coins ((machine.withCoin bit).toTM.step c) := rfl

/-- Replaying concatenated coins pauses and resumes. -/
theorem stepCoins_append (coins more : List Bool) (c : Cfg k Symbol State input) :
    machine.stepCoins (coins ++ more) c = machine.stepCoins more (machine.stepCoins coins c) :=
  List.foldl_append

/-- A halted configuration ignores any further coins. -/
theorem stepCoins_of_halted {c : Cfg k Symbol State input} (h : c.Halted) (coins : List Bool) :
    machine.stepCoins coins c = c := by
  induction coins with
  | nil => rfl
  | cons bit coins ih => rw [stepCoins_cons, MultiTapeTM.step_of_halt h, ih]

/-- Replaying coins acts on the tapes by upstream deterministic steps. -/
theorem tapes_runClosedConfigFromCoins (coins : List Bool)
    (cfg : Config k Symbol State Empty input) :
    (machine.runClosedConfigFromCoins coins cfg).tapes = machine.stepCoins coins cfg.tapes := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    rw [stepCoins, List.foldl_cons, ← step_toTM]
    exact ih _

/-- **Run paths are coin replays.** The nondeterministic machine has a run path of length `n` from
`c` to `c'` exactly when some coin list of length `n` replays `c` to `c'`. Halted configurations
ignore their coins and step only to themselves. -/
theorem exists_runPath_toNTM_iff {c c' : Cfg k Symbol State input} {n : ℕ} :
    (∃ p : machine.toNTM.RunPath input, p.head = c ∧ p.length = n ∧ p.last = c') ↔
      ∃ coins : List Bool, coins.length = n ∧ machine.stepCoins coins c = c' := by
  constructor
  · rintro ⟨p, rfl, rfl, rfl⟩
    induction p using RelSeries.inductionOn' with
    | singleton c => exact ⟨[], rfl, rfl⟩
    | snoc p c hc ih =>
      obtain ⟨coins, hlen, hcoins⟩ := ih
      obtain ⟨bit, hbit⟩ := (machine.step_toNTM_iff).mp hc
      refine ⟨coins ++ [bit], by simp [hlen], ?_⟩
      simp only [RelSeries.head_snoc, RelSeries.last_snoc, stepCoins, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at hcoins ⊢
      rw [hcoins, hbit]
  · rintro ⟨coins, rfl, rfl⟩
    induction coins generalizing c with
    | nil => exact ⟨RelSeries.singleton _ c, rfl, rfl, rfl⟩
    | cons bit coins ih =>
      obtain ⟨p, hhead, hlen, hlast⟩ := ih (c := (machine.withCoin bit).toTM.step c)
      have hstep : machine.toNTM.Step c p.head :=
        (machine.step_toNTM_iff).mpr ⟨bit, hhead.symm⟩
      exact ⟨p.cons c hstep, rfl, by simp [hlen], by simp [hlast, stepCoins]⟩

/-- **Supported configurations are endpoints of run paths.** A configuration is supported by the
closed fair-coin run with clock `fuel` exactly when the nondeterministic machine has a run path of
length `fuel` to it. -/
theorem mem_support_runClosedConfigFrom_iff {fuel : ℕ}
    {cfg final : Config k Symbol State Empty input} :
    final ∈ (ProbComp.eval (machine.runClosedConfigFrom fuel cfg)).support ↔
      ∃ p : machine.toNTM.RunPath input, p.head = cfg.tapes ∧ p.length = fuel ∧
        p.last = final.tapes := by
  rw [exists_runPath_toNTM_iff, eval_runClosedConfigFrom_eq_map_coins, PMF.mem_support_map_iff]
  simp only [BitString.mem_support_uniformList_iff, MultiTapeMachine.Config.eq_iff_tapes_eq,
    tapes_runClosedConfigFromCoins]

/-- Under a time bound `t`, every replay of `t` or more coins ends halted. -/
theorem halted_stepCoins {t : ℕ} (ht : machine.toNTM.RunsInTime input t)
    {coins : List Bool} (hlen : t ≤ coins.length) :
    (machine.stepCoins coins (machine.toNTM.initCfg input)).Halted := by
  obtain ⟨p, hhead, hp, hlast⟩ := machine.exists_runPath_toNTM_iff.mpr ⟨coins, rfl, rfl⟩
  exact hlast ▸ ht ⟨p, hhead⟩ (show t ≤ p.length from hp.symm ▸ hlen)

/-- A time bound `t` holds exactly when every replay of `t` coins from the initial
configuration ends halted. -/
theorem runsInTime_iff_stepCoins {t : ℕ} :
    machine.toNTM.RunsInTime input t ↔
      ∀ coins : List Bool, coins.length = t →
        (machine.stepCoins coins (machine.toNTM.initCfg input)).Halted := by
  refine ⟨fun ht _ hlen => machine.halted_stepCoins ht hlen.ge, fun h p hp => ?_⟩
  let i : Fin (p.length + 1) := ⟨t, Nat.lt_succ_of_le hp⟩
  obtain ⟨coins, hlen, hlast⟩ := machine.exists_runPath_toNTM_iff.mp
    ⟨p.toRunPath.take i, (RelSeries.head_take ..).trans p.head_eq, rfl, RelSeries.last_take ..⟩
  have hhalt : (p.toRunPath i).Halted := hlast ▸ h coins hlen
  exact MultiTapeNTM.RunPath.last_eq_of_halted p.toRunPath i hhalt ▸ hhalt

/-- The nondeterministic view halts within `t` steps exactly when every configuration in the
support of the closed fair-coin run with clock `t` is halted. -/
theorem runsInTime_toNTM_iff {t : ℕ} :
    machine.toNTM.RunsInTime input t ↔
      ∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom t
        (machine.initialConfig input))).support, final.tapes.state = none := by
  rw [machine.runsInTime_iff_stepCoins, eval_runClosedConfigFrom_eq_map_coins, PMF.support_map,
    Set.forall_mem_image]
  simp only [BitString.mem_support_uniformList_iff, tapes_runClosedConfigFromCoins, initCfg_toNTM]

/-- Halting on every supported branch of the closed fair-coin run gives a time bound on the
nondeterministic view. -/
theorem runsInTime_toNTM {t : ℕ}
    (h : ∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom t
      (machine.initialConfig input))).support, final.tapes.state = none) :
    machine.toNTM.RunsInTime input t :=
  machine.runsInTime_toNTM_iff.mpr h

/-- The last configurations of computation paths of length `t` are the configurations supported
by the closed fair-coin run with clock `t`. -/
theorem exists_computationPath_toNTM_iff {t : ℕ} {P : Cfg k Symbol State input → Prop} :
    (∃ p : machine.toNTM.ComputationPath input, p.time = t ∧ P p.last) ↔
      ∃ final ∈ (ProbComp.eval (machine.runClosedConfigFrom t
        (machine.initialConfig input))).support, P final.tapes := by
  constructor
  · rintro ⟨p, rfl, hP⟩
    exact ⟨Config.emptyOracleEquiv.symm p.last, (machine.mem_support_runClosedConfigFrom_iff).mpr
      ⟨p.toRunPath, p.head_eq, rfl, rfl⟩, hP⟩
  · rintro ⟨final, hfinal, hP⟩
    obtain ⟨p, hhead, hlen, hlast⟩ := (machine.mem_support_runClosedConfigFrom_iff).mp hfinal
    exact ⟨⟨p, hhead⟩, hlen, hlast ▸ hP⟩

end Turing.MultiTapePTM
