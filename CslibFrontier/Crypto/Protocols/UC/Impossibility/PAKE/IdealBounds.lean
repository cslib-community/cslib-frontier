/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.DummyZero
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Single-Guess Secrecy of `fpake` at `C = {0}`

This module re-exports the pre-guess view and `noGuess1` coupling from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep` and proves the sharp `2 * epsPwd`
single-online-guess secrecy bound `fpake_single_guess_secrecy_corrupt0` against arbitrary (even
unbounded) simulators `S0`.

All definitions and theorems are original library infrastructure (`sources := []`) in the
statistical, unbounded-local-computation, static-corruption, pull-based UC port model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.fpake_single_guess_secrecy_corrupt0`: sharp `2 * epsPwd`
  single-online-guess secrecy bound for `fpake` at `C = {0}`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

variable {Key : Type}

private def toNetProg {α : Type} :
    (p : ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) →
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) p →
    ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α
  | .pure a, _ => pure a
  | .liftBind (.inl n) cont, hp =>
    ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r =>
      toNetProg (cont r) ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 r)
  | .liftBind (.inr (.inl _)) _, hp =>
    (OracleComp.QueriesSatisfy.liftBind_iff.mp hp).1.elim
  | .liftBind (.inr (.inr q)) cont, hp =>
    ProbOracleComp.query q >>= fun r =>
      toNetProg (cont r) ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 r)

private theorem liftNet_toNetProg {α : Type}
    (p : ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (hp : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) p) :
    liftNet (toNetProg p hp) = p := by
  induction p using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind n cont ih =>
    have hp' : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
        (Sum.elim (fun _ => False) (fun _ => True)))
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) := hp
    rw [ProbOracleComp.sample_unifFin] at hp'
    have hc : ∀ r, ProbOracleComp.QueriesSatisfy _ (cont r) := fun r => by
      simpa using (OracleComp.QueriesSatisfy.liftBind_iff.mp hp').2 r
    change liftNet (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r =>
      toNetProg (cont r) (hc r)) = _
    rw [liftNet_sample_bind]
    exact congrArg _ (funext fun r => ih r (hc r))
  | query_bind q _ ih =>
    rcases q with _ | rq
    · exact (OracleComp.QueriesSatisfy.liftBind_iff.mp hp).1.elim
    · exact congrArg _ (funext fun r => ih r ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 r))

private theorem queriesSatisfy_liftRightProgram {α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key)) p) := by
  induction p using ProbOracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | sample_bind _ _ ih =>
    rw [show Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key))
        (ProbOracleComp.sample _ >>= _) = ProbOracleComp.sample _ >>= fun r =>
          Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key)) _ from
      liftNet_sample_bind _ _]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) ih
  | query_bind _ _ ih =>
    simp only [Machine.liftRightProgram, OracleComp.interpret_bind]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) ih

private theorem queriesSatisfy_liftAdversary_runFrom {AdvQ AdvR α : Type}
    (M : Machine (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) (netSpec AdvQ AdvR))
    (prog : ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) α)
    (sM : M.State)
    (hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) prog) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).runFrom prog sM) := by
  induction prog using ProbOracleComp.induction generalizing sM with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | sample_bind n cont ih =>
    have hno' : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
        (Sum.elim (fun _ => False) (fun _ => True)))
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) := hno
    rw [ProbOracleComp.sample_unifFin] at hno'
    have hc : ∀ r, ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
        (cont r) := fun r =>
      (LawfulMonad.pure_bind r cont) ▸ (OracleComp.QueriesSatisfy.liftBind_iff.mp hno').2 r
    let sM' : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).State := sM
    rw [Machine.runFrom_bind (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M)
        (ProbOracleComp.sample (ProbComp.unifFin n)) cont sM', Machine.runFrom_sample,
      map_eq_bind_pure_comp]
    exact OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun _ => OracleComp.QueriesSatisfy.pure _)
      fun r => ih r.1 r.2 (hc r.1)
  | query_bind q _ ih =>
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hno
    rcases q with _ | a
    · exact hq.elim
    · refine OracleComp.QueriesSatisfy.bind ?_ fun x => ih x.1 x.2 (hc x.1)
      have hl := liftAdversary_handle_inr (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M a sM
      change ProbOracleComp.QueriesSatisfy _
        (((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).handle
          (.inr a)).run sM)
      rw [hl]
      exact queriesSatisfy_liftRightProgram _

private theorem tsum_two_guesses_le {samplePwd : PMF (List Bool)}
    {ν : PMF (Option (List Bool) × Option (List Bool))} {εPwd : ℝ≥0∞}
    (hPwd : ∀ pw, samplePwd pw ≤ εPwd) :
    (∑' pw, samplePwd pw * (ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw)) true) ≤
      2 * εPwd := by
  have hpt : ∀ a? : Option (List Bool),
      (∑' pw, samplePwd pw * if a? = some pw then (1 : ℝ≥0∞) else 0) ≤ εPwd := fun
    | none => by simp
    | some w => by rw [tsum_eq_single w (fun x hx => by simp [Ne.symm hx])]; simp [hPwd w]
  calc _ ≤ ∑' pw, samplePwd pw * ∑' p, ν p *
          ((if p.1 = some pw then 1 else 0) + (if p.2 = some pw then 1 else 0)) :=
        tsum_le_tsum fun pw => mul_le_mul_right (by
          rw [PMF.map_apply]
          refine tsum_le_tsum fun ⟨g?, fg?⟩ => ?_
          by_cases h1 : g? = some pw <;> by_cases h2 : fg? = some pw
          · simp only [h1, h2, decide_true, Bool.or_self, one_add_one_eq_two, ↓reduceIte]
            exact (mul_one _).symm.le.trans (mul_le_mul_right (one_le_two : (1 : ℝ≥0∞) ≤ 2) _)
          all_goals simp only [h1, h2, decide_true, decide_false, Bool.true_or, Bool.false_or,
            Bool.or_self, add_zero, zero_add, mul_zero, mul_one, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte, le_rfl]) _
    _ = ∑' p, ν p * ((∑' pw, samplePwd pw * if p.1 = some pw then 1 else 0) +
          (∑' pw, samplePwd pw * if p.2 = some pw then 1 else 0)) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun p => by
          simp_rw [mul_add, ← mul_assoc, mul_comm (samplePwd _) (ν p), mul_assoc]
          rw [tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    _ ≤ ∑' p, ν p * (εPwd + εPwd) :=
        tsum_le_tsum fun p => mul_le_mul_right (add_le_add (hpt p.1) (hpt p.2)) _
    _ = 2 * εPwd := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, two_mul]

/-- **Sharp `2 * epsPwd` single-online-guess secrecy of `fpake` at `C = {0}`:** for any
`sampleKey`, any `samplePwd` with max point mass `<= epsPwd`, any (even unbounded) simulator `S0`,
and any continuation `prog` making no honest party-`1` queries after `newSession sid pw`, guessing
`pw` succeeds with probability at most `2 * epsPwd`. -/
public theorem fpake_single_guess_secrecy_corrupt0 {AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key) (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId)
    (S₀ : Adversary 2 AdvQ AdvR (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR))
    (prog : ℕ → List Bool →
      ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (Option (List Bool)))
    (κ : ℕ) (z : List Bool)
    (hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) (prog κ z))
    {εPwd : ℝ≥0} (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd) :
    Game.succProbability (exec (fpake sampleKey).toProtocol S₀ {0}
      (pakeGuessEnv samplePwd sid prog) κ z).eval ≤ 2 * εPwd := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, Game.coe_succProbability_ennreal]
  let M := S₀ κ {0}
  let E := execMachine (fpake sampleKey).toProtocol S₀ κ {0}
  let sF0 : (corruptRouter {0} ((fpake sampleKey).toProtocol κ {0})).State :=
    { secParam := κ, corrupt0 := true, corrupt1 := false }
  let s0 (pw : List Bool) : PAKEState Key :=
    { secParam := κ, corrupt0 := true, corrupt1 := false,
      sessions := [({ party := 1, sid := sid }, { password := pw })] }
  let np (sM : M.State) := toNetProg ((liftAdversary M).runFrom (prog κ z) sM)
    (queriesSatisfy_liftAdversary_runFrom M (prog κ z) sM hno)
  have hinit : E.init.eval = M.init.eval.map fun sM => ((sM, sF0) : E.State) := by
    change (do let sP ← (pure sF0 : ProbComp _); let sA ← M.init; pure (sA, sP)).eval = _
    simp only [pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  have hexec : (exec (fpake sampleKey).toProtocol S₀ {0} (pakeGuessEnv samplePwd sid prog) κ z).eval
      = M.init.eval.bind fun sM => (samplePwd κ).eval.bind fun pw =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) (np sM) (s0 pw)).map
          fun x => decide (x.1.1 = some pw) := by
    dsimp only [exec]
    rw [Machine.eval_run_eq_bind_closeEval, hinit]
    refine (PMF.bind_map M.init.eval (fun sM => ((sM, sF0) : E.State)) _).trans
      (congrArg (PMF.bind M.init.eval) (funext fun sM => ?_))
    let sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).State := sM
    simp only [pakeGuessEnv, Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind (samplePwd κ).eval) (funext fun pw => ?_)
    have hnew := closeEval_fpake_newSession sampleKey sid 1 S₀ κ pw true false {0}
      (by decide) rfl sA
    dsimp only [Function.comp_def]
    rw [show Machine.closeEval (E.runFrom (queryParty 1 (.newSession sid pw)) ((sA, sF0) :
        E.State)) = PMF.pure (none, ((sA, s0 pw) : E.State)) from hnew]
    refine (congrArg (PMF.map Prod.fst) (PMF.pure_bind (none, ((sA, s0 pw) : E.State)) _)).trans ?_
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
    refine (execMachine_fpake_runFrom_map sampleKey S₀ κ {0} (prog κ z) sA (s0 pw)
        (fun x => decide (x.1 = some pw))).trans ?_
    have hl := liftNet_toNetProg ((liftAdversary M).runFrom (prog κ z) sA)
      (queriesSatisfy_liftAdversary_runFrom M (prog κ z) sM hno)
    exact (congrArg (fun p => PMF.map _ (ProbOracleComp.runWith (fpakeRouterStep sampleKey {0})
      p (s0 pw))) hl.symm).trans (by rw [runWith_fpake_inr])
  rw [hexec, PMF.bind_apply]
  refine (tsum_le_tsum fun sM => mul_le_mul_right ?_ _).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  obtain ⟨ν, hν⟩ := exists_dummy0_guess_pair sampleKey κ sid (Prod.fst <$> np sM)
  have hmap : ∀ pw, (ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) (np sM) (s0 pw)).map
      (fun x => decide (x.1.1 = some pw)) =
    (ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) (Prod.fst <$> np sM) (s0 pw)).map
      (fun x => decide (x.1 = some pw)) := fun pw => by
    rw [map_eq_bind_pure_comp, ProbOracleComp.runWith_bind]
    simp only [Function.comp_def, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [PMF.bind_apply]
  exact (tsum_le_tsum fun pw => mul_le_mul_right (by rw [hmap pw]; exact hν pw) _).trans
    (tsum_two_guesses_le hPwd)

end Cslib.Crypto.Protocols.UC.PAKE
