/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# Concrete UC execution budgets, simulation, and statistical sharpness tests

Purposeful usability-client and quantitative separation checks for
`CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete`:

1. **Tight execution budgets & zero-external-query invariance (`isBounded_execMachine`,
   `isQueryBounded_exec`, `isQueryBounded_permuteEnv`, `isExtQueryBounded_permuteEnv`,
   `eval_exec_eq_of_isExtQueryBounded_zero`):** witnesses `tP + tA * max 1 tP = 2` and
   `tP + tA + qZ * max (max 1 tP) (tA * max 1 tP) = 3` alongside a `¬ IsQueryBounded ... 0`
   lower bound on the executed `ProbComp`, party-permutation invariance under `Equiv.swap 0 1`,
   and exact `0`-advantage invariance for a private-coin environment contrasted against a `1`-query
   `Game.IndistinguishableWithin.not_of_lt` separation.
2. **Port-asymmetric closeness & unbounded representation
   (`closeTo_closeEval_execMachine_handle_of_protocol`, `eval_exec_eq_of_protocol_represent`):**
   separates corrupted (`0`) vs honest (`1 / 4`) vs adversary (`qA * (1 / 4)`) step bounds and
   transfers unbounded-query `0`-error simulation across `Bool` vs `Fin 2` toggle states.
3. **Hybrid protocol/adversary closeness & `< 1` UC `Game.IndistinguishableWithin` sharpness
   (`closeTo_eval_exec_of_protocol`, `closeTo_eval_exec_of_adversary`,
   `ucGame_indistinguishableWithin_of_protocol_closeTo`,
   `ucGame_indistinguishableWithin_of_adversary_closeTo`):** combines protocol and adversary
   hops into a `≤ 3 / 4 < 1` hybrid bound alongside a `7 / 16` witness (`d = 4, q = 2`,
   refuting `1 / 4` via `Game.IndistinguishableWithin.not_of_lt`), and verifies free party calls
   (`0` error at `qAdv = 0`) vs sharp `1 / 4` adversary-query separation.

All declarations are `private` or anonymous `example`s; this module exports nothing.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcExecution

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

section Helpers

/-- Fair `1 / 4` Bernoulli draw over `Fin 4`: returns `true` iff `x.val = 0`. -/
private noncomputable def flip4Coin : ProbComp Bool := do
  let x ← ProbComp.unifFin 3
  pure (decide (x.val = 0))

private theorem ennreal_inv_four : (4 : ℝ≥0∞)⁻¹ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_inv (by norm_num)]
  congr 1
  norm_num

private theorem flip4Coin_eval_true : flip4Coin.eval true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [flip4Coin]
  rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply]
  simp only [ProbComp.eval_pure, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  have h10 : (true = decide ((1 : Fin 4).val = 0)) = False := by decide
  have h20 : (true = decide ((2 : Fin 4).val = 0)) = False := by decide
  have h30 : (true = decide ((3 : Fin 4).val = 0)) = False := by decide
  simp only [Fin.val_zero, decide_true, h10, h20, h30, ↓reduceIte, mul_one, mul_zero, add_zero]
  exact ennreal_inv_four

private theorem flip4Coin_eval_false : flip4Coin.eval false = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [flip4Coin]
  rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply]
  simp only [ProbComp.eval_pure, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  have h00 : (false = decide ((0 : Fin 4).val = 0)) = False := by decide
  have h10 : (false = decide ((1 : Fin 4).val = 0)) = True := by decide
  have h20 : (false = decide ((2 : Fin 4).val = 0)) = True := by decide
  have h30 : (false = decide ((3 : Fin 4).val = 0)) = True := by decide
  simp only [h00, h10, h20, h30, ↓reduceIte, mul_zero, mul_one, zero_add]
  rw [show ((3 + 1 : ℕ) : ℝ≥0∞) = (4 : ℝ≥0∞) by norm_num, ennreal_inv_four,
    ← ENNReal.coe_add, ← ENNReal.coe_add]
  congr 1
  norm_num

private theorem flip4Coin_closeTo_pure_false :
    CloseTo (PMF.pure false) flip4Coin.eval ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  refine CloseTo.symm ?_
  have hle : CloseTo flip4Coin.eval (PMF.pure false) (flip4Coin.eval.toOuterMeasure {true}) := by
    refine CloseTo.of_le_off_event ({true} : Set Bool) fun b hb => ?_
    cases b
    · rw [flip4Coin_eval_false, PMF.pure_apply, show (false = false) = True by decide]
      simp only [ite_true]
      rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.mp (by norm_num)
    · exact False.elim (hb rfl)
  refine hle.mono (le_of_eq ?_)
  rw [PMF.toOuterMeasure_apply, tsum_bool]
  simp only [Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
    Set.indicator_of_mem (by decide : true ∈ ({true} : Set Bool)), zero_add]
  exact flip4Coin_eval_true

private theorem probComp_eval_true_zero_or_one {p : ProbComp Bool}
    (h : OracleComp.IsQueryBounded p 0) : p.eval true = 0 ∨ p.eval true = 1 := by
  cases h with
  | pure b _ =>
    rw [ProbComp.eval_pure, PMF.pure_apply]
    cases b <;> simp

private theorem exec_eval_of_init_pure_state
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (s₀ : (execMachine π A κ C).State)
    (hinit : (execMachine π A κ C).init.eval = PMF.pure s₀) :
    (exec π A C Z κ z).eval =
      (ProbOracleComp.runWith
        (fun q t => Machine.closeEval (((execMachine π A κ C).handle q).run t))
        (Z κ z) s₀).map Prod.fst := by
  rw [exec, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, Machine.closeEval_runFrom]

private theorem closeEval_handle_inl_of_pure
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In)
    (s : (execMachine π A κ C).State) {o : Option Out} {sP' : (π κ C).State}
    (hp : ((π κ C).handle (.inl (i, x))).run s.2 = pure (o, sP')) :
    Machine.closeEval (((execMachine π A κ C).handle (.inl (i, x))).run s) =
      PMF.pure (o, (s.1, sP')) := by
  rw [execMachine_handle_inl_of_notMem π A κ C hi, hp]
  uc_norm

end Helpers

section BudgetTightnessAndZeroQueryInvariance

/-- Protocol `zeroProto`: deterministic `false` responder on party ports and `(false, ())` on
network queries. -/
private def zeroProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, _) => fun () => pure (some false, ())
        | .inr () => fun () => pure (false, ()) }

/-- Protocol `flipProto`: returns a fresh `1 / 4` coin on honest party `0`, `false` elsewhere. -/
private noncomputable def flipProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, _) => fun () =>
          if i = 0 then do
            let b ← ProbOracleComp.sample flip4Coin
            return (some b, ())
          else
            return (some false, ())
        | .inr () => fun () => pure (false, ()) }

/-- Protocol `oneProto`: deterministic `true` on party `0`, `false` elsewhere. -/
private def oneProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, _) => fun () => pure (some (decide (i = 0)), ())
        | .inr () => fun () => pure (false, ()) }

private theorem flipProto_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (flipProto κ C).IsBounded 1 := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun q () => ?_⟩
  rcases q with ⟨i, _⟩ | ⟨⟩
  · by_cases hi : i = 0
    · simp only [flipProto, hi, ↓reduceIte, flip4Coin]
      exact ((OracleComp.IsCostBounded.query (Sum.inl 3)).bind fun x =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
    · simp only [flipProto, hi, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- Adversary `idleAdv`: makes `0` network queries and returns `false`. -/
private def idleAdv : ExecAdversary 2 Unit Bool Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () => pure (false, ()) }

/-- Adversary `probeParty0Adv`: forwards party `0` via `.inl (0, ())` (`1` network call). -/
private noncomputable def probeParty0Adv : ExecAdversary 2 Unit Bool Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () => do
        let r ← queryNet (NetR := RoutedNetR Bool Bool) (Sum.inl (0, ()))
        return (match r with | .inl (some b) => b | _ => false, ()) }

private theorem probeParty0Adv_bounds (κ : ℕ) (C : Finset (Fin 2)) :
    (probeParty0Adv κ C).IsBounded 1 ∧
      ∀ a sA, ProbOracleComp.IsQueryBounded (((probeParty0Adv κ C).handle a).run sA) 1 := by
  refine ⟨⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun () () => ?_⟩,
    fun () () => ?_⟩ <;>
  · dsimp only [probeParty0Adv, queryNet, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun r =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private noncomputable def privateCoinEnv : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let u ← ProbOracleComp.sample (ProbComp.unifFin 1)
  pure (decide (u.val = 0))

private noncomputable def party0Env : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r ← queryParty (0 : Fin 2) ()
  return r.getD false

private noncomputable def oneAdvEnv : Environment 2 Unit Bool Unit Bool := fun _ _ =>
  queryAdv ()

private theorem privateCoinEnv_bounds (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (privateCoinEnv κ z) 1 ∧
      ProbOracleComp.IsQueryBounded (privateCoinEnv κ z) 0 := by
  dsimp only [privateCoinEnv, ProbOracleComp.sample]
  exact ⟨((OracleComp.IsCostBounded.query (Sum.inl 1)).bind fun _ => .pure _ 0).mono (by simp),
    ((OracleComp.IsCostBounded.query (Sum.inl 1)).bind fun _ => .pure _ 0).mono (by simp)⟩

private theorem party0Env_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (party0Env κ z) 1 := by
  dsimp only [party0Env, queryParty, ProbOracleComp.query]
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    .pure _ 0).mono (by simp)

private theorem oneAdvEnv_bounds (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (oneAdvEnv κ z) 1 ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (oneAdvEnv κ z) 1 := by
  dsimp only [oneAdvEnv, queryAdv, ProbOracleComp.query]
  exact ⟨((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
      (by simp),
    ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
      (by simp)⟩

private theorem exec_flipProto_probeParty0Adv_oneAdvEnv :
    (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []).eval = flip4Coin.eval := by
  let s₀ : (execMachine flipProto probeParty0Adv 0 {0}).State := ((), ())
  have hinit : (execMachine flipProto probeParty0Adv 0 {0}).init.eval = PMF.pure s₀ := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      flipProto, probeParty0Adv, s₀]
    uc_norm
  rw [exec_eval_of_init_pure_state flipProto probeParty0Adv {0} oneAdvEnv 0 [] s₀ hinit]
  dsimp only [oneAdvEnv, queryAdv]
  have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hinr : ∀ s : (execMachine flipProto probeParty0Adv 0 {0}).State,
      Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {0}).handle (.inr ())).run s) =
        flip4Coin.eval.map fun b => (b, ((), ())) := fun s => by
    rw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
    have hinner (sA : Unit) (sP : (corruptRouter ({0} : Finset (Fin 2)) (flipProto 0 {0})).State) :
        ProbOracleComp.runWith
          (fun q t => Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
            (flipProto 0 {0})).handle (.inr q)).run t))
          (((probeParty0Adv 0 {0}).handle ()).run sA) sP =
          flip4Coin.eval.map fun b => ((b, ()), ()) := by
      dsimp only [probeParty0Adv, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      dsimp only [corruptRouter, routeNet, flipProto, Functor.map, StateT.run]
      simp only [h0mem, ↓reduceIte, StateT.map]
      uc_norm [ProbOracleComp.runWith_pure]
    have hm := congrArg (PMF.map fun p : (Bool × (probeParty0Adv 0 {0}).State) ×
        (flipProto 0 {0}).State => (p.1.1, (p.1.2, p.2))) (hinner s.1 s.2)
    uc_norm at hm
    exact hm
  rw [ProbOracleComp.runWith_query]
  uc_norm [hinr]
  exact PMF.map_id _

/-- Tight execution budgets `isBounded_execMachine` (`1 + 1 * max 1 1 = 2`) and
`isQueryBounded_exec` (`1 + 1 + 1 * max (max 1 1) (1 * max 1 1) = 3`), paired with a sharp
`¬ OracleComp.IsQueryBounded ... 0` witness since `(exec ...).eval true = 1 / 4`. -/
example :
    (execMachine flipProto probeParty0Adv 0 {0}).IsBounded 2 ∧
      OracleComp.IsQueryBounded (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []) 3 ∧
      ¬ OracleComp.IsQueryBounded (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []) 0 := by
  have hM : (execMachine flipProto probeParty0Adv 0 {0}).IsBounded 2 := by
    simpa only [Nat.max_self, Nat.one_mul] using
      isBounded_execMachine (flipProto_isBounded 0 {0}) (probeParty0Adv_bounds 0 {0}).1
  have hE : OracleComp.IsQueryBounded (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []) 3 := by
    simpa only [Nat.max_self, Nat.one_mul] using
      isQueryBounded_exec (flipProto_isBounded 0 {0}) (probeParty0Adv_bounds 0 {0}).1
        (oneAdvEnv_bounds 0 []).1
  refine ⟨hM, hE, fun h0 => ?_⟩
  rcases probComp_eval_true_zero_or_one h0 with hz | ho
  · rw [exec_flipProto_probeParty0Adv_oneAdvEnv, flip4Coin_eval_true] at hz
    have : (1 / 4 : ℝ≥0) = 0 := ENNReal.coe_injective hz
    norm_num at this
  · rw [exec_flipProto_probeParty0Adv_oneAdvEnv, flip4Coin_eval_true] at ho
    have : (1 / 4 : ℝ≥0) = 1 := ENNReal.coe_injective (by simp at ho)
    norm_num at this

/-- Party permutation `Equiv.swap 0 1` preserves both `OracleComp.IsQueryBounded` (`1`) and
`ProbOracleComp.IsQueryBounded` (`0`) for `privateCoinEnv`; hence
`eval_exec_eq_of_isExtQueryBounded_zero` gives `0` advantage across arbitrary `(π, A, C)`, whereas
the `1`-query distinguisher `party0Env` separates `{1}` executions with advantage `1`,
refuting `< 1` via `Game.IndistinguishableWithin.not_of_lt`. -/
example :
    OracleComp.IsQueryBounded (permuteEnv (Equiv.swap 0 1) privateCoinEnv 0 []) 1 ∧
      ProbOracleComp.IsQueryBounded (permuteEnv (Equiv.swap 0 1) privateCoinEnv 0 []) 0 ∧
      Game.advantage
        (exec flipProto probeParty0Adv {0} (permuteEnv (Equiv.swap 0 1) privateCoinEnv) 0 []).eval
        (exec oneProto idleAdv {1} (permuteEnv (Equiv.swap 0 1) privateCoinEnv) 0 []).eval = 0 ∧
      ¬ Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame oneProto idleAdv)
        (fun κ (_ : Unit) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hQ : OracleComp.IsQueryBounded (permuteEnv (Equiv.swap 0 1) privateCoinEnv 0 []) 1 :=
    isQueryBounded_permuteEnv _ (privateCoinEnv_bounds 0 []).1
  have hExt : ProbOracleComp.IsQueryBounded (permuteEnv (Equiv.swap 0 1) privateCoinEnv 0 []) 0 :=
    isExtQueryBounded_permuteEnv _ (privateCoinEnv_bounds 0 []).2
  have hEq :=
    eval_exec_eq_of_isExtQueryBounded_zero flipProto oneProto probeParty0Adv idleAdv {0} {1} hExt
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hzeroEval : (exec zeroProto idleAdv {1} party0Env 0 []).eval = PMF.pure false := by
    let s₀ : (execMachine zeroProto idleAdv 0 {1}).State := ((), ())
    have hinit : (execMachine zeroProto idleAdv 0 {1}).init.eval = PMF.pure s₀ := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        zeroProto, idleAdv, s₀]
      uc_norm
    rw [exec_eval_of_init_pure_state zeroProto idleAdv {1} party0Env 0 [] s₀ hinit]
    dsimp only [party0Env, queryParty]
    have hs := closeEval_handle_inl_of_pure zeroProto idleAdv 0 {1} h0 () s₀
      (o := some false) (sP' := ()) rfl
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hs, ProbOracleComp.runWith_pure]
  have honeEval : (exec oneProto idleAdv {1} party0Env 0 []).eval = PMF.pure true := by
    let s₀ : (execMachine oneProto idleAdv 0 {1}).State := ((), ())
    have hinit : (execMachine oneProto idleAdv 0 {1}).init.eval = PMF.pure s₀ := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        oneProto, idleAdv, s₀]
      uc_norm
    rw [exec_eval_of_init_pure_state oneProto idleAdv {1} party0Env 0 [] s₀ hinit]
    dsimp only [party0Env, queryParty]
    have hs := closeEval_handle_inl_of_pure oneProto idleAdv 0 {1} h0 () s₀
      (o := some true) (sP' := ()) rfl
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hs, ProbOracleComp.runWith_pure]
  refine ⟨hQ, hExt, by rw [hEq, Game.advantage_self], ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt (Resource := Unit) 0 () ⟨{1}, party0Env, []⟩
    (party0Env_extBounded 0 []) ?_
  change ((1 / 2 : ℝ≥0) : ℝ) < _
  rw [ucGame, ucGame, hzeroEval, honeEval, Game.advantage_pure_false_left,
    Game.succProbability, PMF.pure_apply]
  norm_num

end BudgetTightnessAndZeroQueryInvariance

section PortClosenessAndRepresentation

private theorem zero_flip_step_closeTo (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × Unit) ⊕ Unit) (s : (zeroProto κ C).State) :
    CloseTo
      ((Machine.closeEval (((zeroProto κ C).handle q).run s)).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((flipProto κ C).handle q).run s))
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [zeroProto, flipProto] at *
  rcases s with ⟨⟩
  rcases q with ⟨i, _⟩ | ⟨⟩
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, StateT.run]
      have hL :
          (Machine.closeEval (pure ((some false : Option Bool), ()))).map
              (Prod.map _root_.id _root_.id) =
            (PMF.pure false).map fun b : Bool => ((some b : Option Bool), ()) := by
        uc_norm
      have hR :
          Machine.closeEval (do let b ← ProbOracleComp.sample flip4Coin; return (some b, ())) =
            flip4Coin.eval.map fun b : Bool => ((some b : Option Bool), ()) := by
        uc_norm
      rw [hL, hR]
      exact flip4Coin_closeTo_pure_false.map _
    · simp only [hi, ↓reduceIte, StateT.run]
      uc_norm
      exact (CloseTo.refl _).mono zero_le
  · simp only [StateT.run]
    uc_norm
    exact (CloseTo.refl _).mono zero_le

/-- Per-port statistical closeness of `execMachine` activations via
`closeTo_closeEval_execMachine_handle_of_protocol`: corrupted party `0` (`0 ∈ {0}`) has error `0`,
honest party `0` (`0 ∉ {1}`) has error `1 / 4`, and adversary queries under `probeParty0Adv`
(`qA = 1`) have error `1 * (1 / 4) = 1 / 4`. -/
example (s0 : (execMachine zeroProto probeParty0Adv 0 {0}).State)
    (s1 : (execMachine zeroProto probeParty0Adv 0 {1}).State) :
    CloseTo
        ((Machine.closeEval (((execMachine zeroProto probeParty0Adv 0 {0}).handle
          (.inl (0, ()))).run s0)).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
        (Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {0}).handle
          (.inl (0, ()))).run (Prod.map _root_.id _root_.id s0))) 0 ∧
      CloseTo
        ((Machine.closeEval (((execMachine zeroProto probeParty0Adv 0 {1}).handle
          (.inl (0, ()))).run s1)).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
        (Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {1}).handle
          (.inl (0, ()))).run (Prod.map _root_.id _root_.id s1))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      CloseTo
        ((Machine.closeEval (((execMachine zeroProto probeParty0Adv 0 {0}).handle
          (.inr ())).run s0)).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
        (Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {0}).handle
          (.inr ())).run (Prod.map _root_.id _root_.id s0))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hC0 := closeTo_closeEval_execMachine_handle_of_protocol zeroProto flipProto probeParty0Adv
    0 {0} (id : (zeroProto 0 {0}).State → (flipProto 0 {0}).State)
    (probeParty0Adv_bounds 0 {0}).2 (zero_flip_step_closeTo 0 {0})
  have hC1 := closeTo_closeEval_execMachine_handle_of_protocol zeroProto flipProto probeParty0Adv
    0 {1} (id : (zeroProto 0 {1}).State → (flipProto 0 {1}).State)
    (probeParty0Adv_bounds 0 {1}).2 (zero_flip_step_closeTo 0 {1})
  have h0m : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h0nm : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  refine ⟨(hC0 (.inl (0, ())) s0).mono (le_of_eq (by simp [h0m])),
    (hC1 (.inl (0, ())) s1).mono (le_of_eq (by simp [h0nm])),
    (hC0 (.inr ()) s0).mono (le_of_eq (by simp))⟩

private def toggleBoolProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl (_, _) => fun b => pure (some b, !b)
        | .inr () => fun b => pure (b, b) }

private def toggleFinProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Fin 2
      init := pure 0
      handle
        | .inl (_, _) => fun k => pure (some (decide (k = 1)), 1 - k)
        | .inr () => fun k => pure (decide (k = 1), k) }

private def repBoolFin : Bool → Fin 2 := fun b => if b then 1 else 0

/-- Unbounded-query `0`-error simulation `eval_exec_eq_of_protocol_represent`: equates
`toggleBoolProto` (`State := Bool`) and `toggleFinProto` (`State := Fin 2`) for any adversary `A`
and environment `Z` without any query bound. -/
example (A : ExecAdversary 2 Unit Bool Unit Bool Unit Bool) (C : Finset (Fin 2))
    (Z : Environment 2 Unit Bool Unit Bool) (κ : ℕ) (z : List Bool) :
    (exec toggleBoolProto A C Z κ z).eval = (exec toggleFinProto A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent toggleBoolProto toggleFinProto A C Z κ z repBoolFin
    (by dsimp only [toggleBoolProto, toggleFinProto, repBoolFin]; uc_norm) fun q b => ?_
  dsimp only [toggleBoolProto, toggleFinProto, StateT.run] at b ⊢
  rcases q with ⟨i, _⟩ | ⟨⟩ <;> cases b <;> uc_norm [repBoolFin]

end PortClosenessAndRepresentation

section HybridExecTransfersAndSharpness

/-- Adversary `flipAdv`: flips a fresh `1 / 4` coin on every `.inr ()` query (`0` network
calls). -/
private noncomputable def flipAdv : ExecAdversary 2 Unit Bool Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () => do
        let b ← ProbOracleComp.sample flip4Coin
        return (b, ()) }

private theorem flipAdv_step_closeTo {σ : Type}
    (O : (q : RoutedNetQ 2 Unit Unit) → StateT σ PMF (RoutedNetR Bool Bool))
    (a : Unit) (sA : Unit) (sσ : σ) :
    CloseTo
      ((ProbOracleComp.runWith O (((idleAdv 0 {1}).handle a).run sA) sσ).map
        (Prod.map (Prod.map _root_.id _root_.id) _root_.id))
      (ProbOracleComp.runWith O (((flipAdv 0 {1}).handle a).run sA) sσ)
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [idleAdv, flipAdv, StateT.run]
  rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample_bind]
  simp only [ProbOracleComp.runWith_pure]
  have h := (flip4Coin_closeTo_pure_false).map fun b => ((b, ()), sσ)
  uc_norm at h
  uc_norm
  exact h

private noncomputable def partyAndAdvEnv : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r₁ ← queryParty (0 : Fin 2) ()
  let r₂ ← queryAdv ()
  return r₁.getD false || r₂

private noncomputable def twoParty0Env : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r₁ ← queryParty (0 : Fin 2) ()
  let r₂ ← queryParty (0 : Fin 2) ()
  return r₁.getD false || r₂.getD false

private noncomputable def threeParty0Env : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r₁ ← queryParty (0 : Fin 2) ()
  let r₂ ← queryParty (0 : Fin 2) ()
  let r₃ ← queryParty (0 : Fin 2) ()
  return r₁.getD false || r₂.getD false || r₃.getD false

private theorem twoParty0Env_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (twoParty0Env κ z) 2 := by
  dsimp only [twoParty0Env, queryParty, ProbOracleComp.query]
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      .pure _ 0).mono (by simp)

private theorem threeParty0Env_advCostZero (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (threeParty0Env κ z) 0 := by
  dsimp only [threeParty0Env, queryParty, ProbOracleComp.query]
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
        .pure _ 0).mono (by simp)

private theorem closeTo_exec_twoParty0 :
    Game.advantage
      (ucGame zeroProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0)
      (ucGame flipProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0) = (7 / 16 : ℝ≥0) := by
  have h0not : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hzero : ucGame zeroProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0 = PMF.pure false := by
    let s₀ : (execMachine zeroProto idleAdv 0 {1}).State := ((), ())
    have hinit : (execMachine zeroProto idleAdv 0 {1}).init.eval = PMF.pure s₀ := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        zeroProto, idleAdv, s₀]
      uc_norm
    rw [ucGame, exec_eval_of_init_pure_state zeroProto idleAdv {1} twoParty0Env 0 [] s₀ hinit]
    dsimp only [twoParty0Env, queryParty]
    have hs : ∀ s : (execMachine zeroProto idleAdv 0 {1}).State,
        Machine.closeEval (((execMachine zeroProto idleAdv 0 {1}).handle (.inl (0, ()))).run s) =
          PMF.pure (some false, (s.1, ())) := fun s =>
      closeEval_handle_inl_of_pure zeroProto idleAdv 0 {1} h0not () s
        (o := some false) (sP' := ()) rfl
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
  have hflipStep : ∀ s : (execMachine flipProto idleAdv 0 {1}).State,
      Machine.closeEval (((execMachine flipProto idleAdv 0 {1}).handle (.inl (0, ()))).run s) =
        flip4Coin.eval.map fun b => (some b, (s.1, ())) := fun s => by
    rw [execMachine_handle_inl_of_notMem flipProto idleAdv 0 {1} h0not]
    dsimp only [flipProto, StateT.run]
    simp only [ite_true]
    uc_norm
  have hflip : ucGame flipProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0 =
      (flip4Coin.eval.bind fun b₁ => flip4Coin.eval.bind fun b₂ => PMF.pure (b₁ || b₂)) := by
    let s₀ : (execMachine flipProto idleAdv 0 {1}).State := ((), ())
    have hinit : (execMachine flipProto idleAdv 0 {1}).init.eval = PMF.pure s₀ := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        flipProto, idleAdv, s₀]
      uc_norm
    rw [ucGame, exec_eval_of_init_pure_state flipProto idleAdv {1} twoParty0Env 0 [] s₀ hinit]
    dsimp only [twoParty0Env, queryParty]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hflipStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
  rw [hzero, hflip, Game.advantage_pure_false_left, Game.succProbability]
  have htrue : (flip4Coin.eval.bind fun b₁ => flip4Coin.eval.bind fun b₂ =>
      PMF.pure (b₁ || b₂)) true = ((7 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_bool]
    simp only [PMF.bind_apply, tsum_bool, PMF.pure_apply, Bool.true_or, Bool.false_or,
      ite_true, mul_one]
    rw [flip4Coin_eval_true, flip4Coin_eval_false]
    norm_cast
    norm_num
  rw [htrue, ENNReal.toNNReal_coe]

/-- Two-hop `< 1` statistical hybrid (`closeTo_eval_exec_of_protocol` +
`closeTo_eval_exec_of_adversary`): replacing `zeroProto` by `flipProto` costs `2 * (1 / 4) = 1 / 2`
for `2` external queries of `partyAndAdvEnv`, and replacing `idleAdv` by `flipAdv` costs `1 / 4`
since `.inl` is free and `.inr` is queried `1` time, giving combined closeness `3 / 4 < 1`. -/
example :
    CloseTo (exec zeroProto idleAdv {1} partyAndAdvEnv 0 []).eval
      (exec flipProto flipAdv {1} partyAndAdvEnv 0 []).eval ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hZ2 : ProbOracleComp.IsQueryBounded (partyAndAdvEnv 0 []) 2 := by
    dsimp only [partyAndAdvEnv, queryParty, queryAdv, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
        (by simp)
  have hZAdv1 : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (partyAndAdvEnv 0 []) 1 := by
    dsimp only [partyAndAdvEnv, queryParty, queryAdv, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
        (by simp)
  have hop1 := closeTo_eval_exec_of_protocol zeroProto flipProto idleAdv {1} partyAndAdvEnv 0 []
    _root_.id (by uc_norm [zeroProto, flipProto]; exact CloseTo.refl _)
    (zero_flip_step_closeTo 0 {1})
    (fun () () =>
      (OracleComp.IsCostBounded.pure _ 0 : ProbOracleComp.IsQueryBounded _ _)) hZ2
  have hop2 := closeTo_eval_exec_of_adversary flipProto idleAdv flipAdv {1} partyAndAdvEnv 0 []
    _root_.id (by uc_norm [idleAdv, flipAdv]; exact CloseTo.refl _)
    (fun {σ} O a sA sσ => flipAdv_step_closeTo O a sA sσ) hZAdv1
  have h34 : 0 + (2 : ℕ) * (((max 1 0 : ℕ) : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) +
      (0 + (1 : ℕ) * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    simp only [Nat.cast_ofNat, max_eq_left (Nat.zero_le 1), Nat.cast_one, zero_add, one_mul]
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    norm_num
  exact h34 ▸ (hop1.trans hop2)

/-- `{Resource : Type*}`-polymorphic UC protocol transfer
`ucGame_indistinguishableWithin_of_protocol_closeTo`: proves `(q : ℝ≥0) * (1 / 4)` closeness
(`1 / 2` at `q = 2`), while `twoParty0Env` witnesses exact `Game.advantage = 7 / 16` (`≤ 1 / 2`),
refuting any bound `1 / 4 < 7 / 16` via `Game.IndistinguishableWithin.not_of_lt`. -/
example :
    Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame flipProto idleAdv)
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ (q : ℕ) => (q : ℝ≥0) * (1 / 4)) ∧
      ¬ Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame flipProto idleAdv)
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ (_ : ℕ) => (1 / 4 : ℝ≥0)) := by
  have hUpper :
      Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame flipProto idleAdv)
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ (q : ℕ) => (q : ℝ≥0) * (1 / 4)) := by
    have h := ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ℕ)
      (π₁ := zeroProto) (π₂ := flipProto) (A := idleAdv)
      (Within := fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
      (qZ := fun _ q => q) (qA := fun _ => 0) (δ := fun _ => 0) (ε := fun _ => 1 / 4)
      (fun _ _ => _root_.id)
      (fun _ _ => by uc_norm [zeroProto, flipProto]; exact CloseTo.refl _)
      zero_flip_step_closeTo
      (fun _ _ () () =>
        (OracleComp.IsCostBounded.pure _ 0 : ProbOracleComp.IsQueryBounded _ _))
      (fun _ _ _ hw => hw)
    simpa only [zero_add, max_eq_left (Nat.zero_le 1), Nat.cast_one, one_mul] using h
  refine ⟨hUpper, Game.IndistinguishableWithin.not_of_lt (Resource := ℕ) 0 2
    ⟨{1}, twoParty0Env, []⟩ (twoParty0Env_extBounded 0 []) ?_⟩
  change ((1 / 4 : ℝ≥0) : ℝ) < _
  rw [closeTo_exec_twoParty0]
  norm_num

private theorem adv_oneAdvEnv_advantage :
    Game.advantage
      (ucGame zeroProto idleAdv ⟨{1}, oneAdvEnv, []⟩ 0)
      (ucGame zeroProto flipAdv ⟨{1}, oneAdvEnv, []⟩ 0) = (1 / 4 : ℝ≥0) := by
  have hI : ucGame zeroProto idleAdv ⟨{1}, oneAdvEnv, []⟩ 0 = PMF.pure false := by
    let s₀ : (execMachine zeroProto idleAdv 0 {1}).State := ((), ())
    have hinit : (execMachine zeroProto idleAdv 0 {1}).init.eval = PMF.pure s₀ := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        zeroProto, idleAdv, s₀]
      uc_norm
    rw [ucGame, exec_eval_of_init_pure_state zeroProto idleAdv {1} oneAdvEnv 0 [] s₀ hinit]
    dsimp only [oneAdvEnv, queryAdv]
    have hinr : ∀ s : (execMachine zeroProto idleAdv 0 {1}).State,
        Machine.closeEval (((execMachine zeroProto idleAdv 0 {1}).handle (.inr ())).run s) =
          PMF.pure (false, s) := fun s => by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        idleAdv, zeroProto, liftNet, StateT.run]
      uc_norm
    rw [ProbOracleComp.runWith_query]
    uc_norm [hinr]
  have hF : ucGame zeroProto flipAdv ⟨{1}, oneAdvEnv, []⟩ 0 = flip4Coin.eval := by
    let s₀ : (execMachine zeroProto flipAdv 0 {1}).State := ((), ())
    have hinit : (execMachine zeroProto flipAdv 0 {1}).init.eval = PMF.pure s₀ := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        zeroProto, flipAdv, s₀]
      uc_norm
    rw [ucGame, exec_eval_of_init_pure_state zeroProto flipAdv {1} oneAdvEnv 0 [] s₀ hinit]
    dsimp only [oneAdvEnv, queryAdv]
    have hinr : ∀ s : (execMachine zeroProto flipAdv 0 {1}).State,
        Machine.closeEval (((execMachine zeroProto flipAdv 0 {1}).handle (.inr ())).run s) =
          flip4Coin.eval.map fun b => (b, s) := fun s => by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        flipAdv, zeroProto, liftNet, StateT.run]
      uc_norm
    rw [ProbOracleComp.runWith_query]
    uc_norm [hinr]
    exact PMF.map_id _
  rw [hI, hF, Game.advantage_pure_false_left, Game.succProbability, flip4Coin_eval_true,
    ENNReal.toNNReal_coe]

/-- `{Resource : Type*}`-polymorphic UC adversary transfer
`ucGame_indistinguishableWithin_of_adversary_closeTo`: adversary error `(qAdv : ℝ≥0) * (1 / 4)`
charges `.inr` queries only, leaving `threeParty0Env` (`3` `.inl` party queries, `qAdv = 0`) at `0`
advantage while `oneAdvEnv` (`qAdv = 1`) achieves `1 / 4`, refuting `1 / 8` via
`Game.IndistinguishableWithin.not_of_lt`. -/
example :
    Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame zeroProto flipAdv)
        (fun κ qAdv test => OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
          (test.env κ test.aux) qAdv)
        (fun _ (qAdv : ℕ) => (qAdv : ℝ≥0) * (1 / 4)) ∧
      Game.advantage
        (ucGame zeroProto idleAdv ⟨{1}, threeParty0Env, []⟩ 0)
        (ucGame zeroProto flipAdv ⟨{1}, threeParty0Env, []⟩ 0) = 0 ∧
      ¬ Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame zeroProto flipAdv)
        (fun κ qAdv test => OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
          (test.env κ test.aux) qAdv)
        (fun _ (_ : ℕ) => (1 / 8 : ℝ≥0)) := by
  have hUpper :
      Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame zeroProto flipAdv)
        (fun κ qAdv test => OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
          (test.env κ test.aux) qAdv)
        (fun _ (qAdv : ℕ) => (qAdv : ℝ≥0) * (1 / 4)) := by
    have h := ucGame_indistinguishableWithin_of_adversary_closeTo (Resource := ℕ)
      (π := zeroProto) (A₁ := idleAdv) (A₂ := flipAdv)
      (Within := fun κ qAdv test => OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (test.env κ test.aux) qAdv)
      (qAdv := fun _ qAdv => qAdv) (δA := fun _ => 0) (εA := fun _ => 1 / 4)
      (fun _ _ => _root_.id)
      (fun _ _ => by uc_norm [idleAdv, flipAdv]; exact CloseTo.refl _)
      (fun _ _ {σ} O a sA sσ => flipAdv_step_closeTo O a sA sσ)
      (fun _ _ _ hw => hw)
    simpa only [zero_add] using h
  have hZero :
      Game.advantage
        (ucGame zeroProto idleAdv ⟨{1}, threeParty0Env, []⟩ 0)
        (ucGame zeroProto flipAdv ⟨{1}, threeParty0Env, []⟩ 0) = 0 := by
    have hle := hUpper 0 0 ⟨{1}, threeParty0Env, []⟩ (threeParty0Env_advCostZero 0 [])
    simp only [CharP.cast_eq_zero, zero_mul] at hle
    exact le_antisymm hle zero_le
  refine ⟨hUpper, hZero, Game.IndistinguishableWithin.not_of_lt (Resource := ℕ) 0 1
    ⟨{1}, oneAdvEnv, []⟩ (oneAdvEnv_bounds 0 []).2 ?_⟩
  change ((1 / 8 : ℝ≥0) : ℝ) < _
  rw [adv_oneAdvEnv_advantage]
  norm_num

end HybridExecTransfersAndSharpness

end CslibFrontierTests.Crypto.ConcreteUcExecution
