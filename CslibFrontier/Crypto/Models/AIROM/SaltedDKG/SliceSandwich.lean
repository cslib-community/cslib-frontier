/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Uniform

/-!
# Slice-Planting Sandwich Helpers for Salted DKG (`Internal`)

Provides the DKG-specific two-round latch wiring over `SaltedSlice.plantOracle`,
`OracleComp.latchHandler`, and `SimulateState.logHandler` used by
`CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM` to prove `bfrom_saltedDKG_le_hit` without a
factor-of-2 loss. Generic latch and log-emptiness lemmas live in
`CslibFrontier.Languages.Probabilistic.Oracle.Latch` and
`CslibFrontier.Languages.Probabilistic.Oracle.SimulateState`.
-/

namespace Cslib.Crypto.AIROM.SaltedDKG.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped Probability

variable {Salt F Info Out : Type} [DecidableEq Salt] [DecidableEq F]

private noncomputable def runLatch {α : Type} (H : SaltedDKGDomain Salt F Info → Out)
    (a : Salt) (sk : F) (s : Bool)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α) : PMF (α × Bool) :=
  ProbOracleComp.runWith
    (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => decide (q.1 = a ∧ q.2.1 = sk)))
    p s

private noncomputable def twoRoundLatch {Party G State : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (keyDist : Info → PMF Out) : PMF (Bool × Bool) :=
  (runLatch H a sk false (B ⟨view, none⟩)).bind fun (r, b₁) =>
    match r with
    | .guess b => PMF.pure (b, b₁)
    | .derive info st' =>
      (keyDist info).bind fun k =>
        (runLatch H a sk b₁ (B ⟨view, some (st', k)⟩)).bind fun
          | (.guess b, b₂) => PMF.pure (b, b₂)
          | (.derive _ _, b₂) => PMF.pure (false, b₂)

private theorem twoRoundLatch_map_fst {Party G State : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (keyDist : Info → PMF Out) :
    (twoRoundLatch params I a sk view B H keyDist).map Prod.fst =
      (ProbComp.eval ((B ⟨view, none⟩).run fun x => pure (H x))).bind fun
        | .guess b => PMF.pure b
        | .derive info st' =>
          (keyDist info).bind fun k =>
            (ProbComp.eval ((B ⟨view, some (st', k)⟩).run fun x => pure (H x))).bind fun
              | .guess b => PMF.pure b
              | .derive _ _ => PMF.pure false := by
  rw [twoRoundLatch, PMF.map_bind, runLatch, ← runWith_latchHandler_pure_map_fst H _ _ false,
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨r, b₁⟩ => ?_)
  cases r with
  | guess b => simp [PMF.pure_map]
  | derive info st' =>
    refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun k => ?_))
    rw [PMF.map_bind, runLatch, ← runWith_latchHandler_pure_map_fst H _ _ b₁, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨r', _⟩ => by cases r' <;> simp [PMF.pure_map])

private theorem twoRoundLatch_apply_false_eq {Party G State : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    {H₁ H₂ : SaltedDKGDomain Salt F Info → Out}
    (hagree : ∀ q, decide (q.1 = a ∧ q.2.1 = sk) = false → H₁ q = H₂ q)
    (keyDist : Info → PMF Out) (x : Bool) :
    twoRoundLatch params I a sk view B H₁ keyDist (x, false) =
      twoRoundLatch params I a sk view B H₂ keyDist (x, false) := by
  have hlag {α} p r := runWith_latchHandler_apply_false_eq
    (fun q => PMF.pure (H₁ q)) (fun q => PMF.pure (H₂ q))
    (fun q _ => decide (q.1 = a ∧ q.2.1 = sk)) (fun q _ hq => by rw [hagree q hq]) p r (α := α)
  simp only [twoRoundLatch, PMF.bind_apply]
  refine tsum_congr fun ⟨r, b₁⟩ => ?_
  cases b₁ with
  | true =>
    cases r with
    | guess _ => simp [PMF.pure_apply]
    | derive _ st' =>
      have h0 (H : SaltedDKGDomain Salt F Info → Out) (k : Out) :
          (runLatch H a sk true (B ⟨view, some (st', k)⟩)).bind (fun
            | (.guess b, b₂) => PMF.pure (b, b₂)
            | (.derive _ _, b₂) => PMF.pure (false, b₂)) (x, false) = 0 :=
        (PMF.bind_apply ..).trans <| tsum_eq_zero_iff.mpr fun ⟨r', b₂⟩ => by
          cases b₂ <;> cases r' <;>
            simp [runLatch, runWith_latchHandler_true_apply_false, PMF.pure_apply]
      simp [PMF.bind_apply, h0]
  | false =>
    rw [runLatch, runLatch, hlag]
    cases r with
    | guess _ => rfl
    | derive _ _ =>
      refine congrArg (_ * ·) (by
        simp only [PMF.bind_apply]
        exact tsum_congr fun _ => congrArg (_ * ·) (tsum_congr fun ⟨r', b₂⟩ => by
          cases b₂
          · rw [runLatch, runLatch, hlag]
          · cases r' <;> simp [PMF.pure_apply]))

private theorem bind_uniformOracle_twoRoundLatch {Party G State : Type}
    [Field F] [Fintype Party] [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) :
    ((uniformOracle Info Out).bind fun f =>
        twoRoundLatch params I a sk view B H fun info => PMF.pure (f info)) =
      twoRoundLatch params I a sk view B H fun _ => PMF.uniformOfFintype Out := by
  simp only [twoRoundLatch]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨r, b₁⟩ => ?_)
  cases r with
  | guess _ => simp [PMF.bind_const]
  | derive info st' =>
    have hm := Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Info => Out) info
    change (uniformOracle Info Out).bind (fun f =>
        (PMF.pure (f info)).bind fun k =>
          (runLatch H a sk b₁ (B ⟨view, some (st', k)⟩)).bind _) = _
    simp only [PMF.pure_bind]
    rw [show uniformOracle Info Out = PMF.uniformOfFintype (Info → Out) from rfl, ← hm,
      PMF.bind_map]
    rfl

private theorem runLatch_eq_log {α : Type}
    (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (log : List (SaltedDKGDomain Salt F Info × Out)) :
    runLatch H a sk (log.any fun p => decide (p.1.1 = a ∧ p.1.2.1 = sk)) p =
      (ProbComp.eval (((simulateState logHandler p).run log).run fun x => pure (H x))).map
        (fun (v, l) => (v, l.any fun p => decide (p.1.1 = a ∧ p.1.2.1 = sk))) := by
  rw [run_simulateState, runLatch]
  simpa only [ProbComp.eval_pure, StateT.run, logHandler, bind_pure_comp, run_map, run_query] using
    runWith_latchHandler_eq_eval_runState_log
      (fun x => pure (H x)) (fun q _ => decide (q.1 = a ∧ q.2.1 = sk)) p log

private theorem twoRoundLatch_map_snd_eq_log {Party G State : Type}
    [Field F] [Fintype Party] [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) :
    (twoRoundLatch params I a sk view B H fun _ => PMF.uniformOfFintype Out).map Prod.snd =
      ProbComp.eval ((saltedDKGLogBody params I view
        (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)) := by
  simp only [saltedDKGLogBody, run_bind, ProbComp.eval_bind, PMF.map_bind, twoRoundLatch]
  rw [show false = ([] : List (SaltedDKGDomain Salt F Info × Out)).any
      (fun p => decide (p.1.1 = a ∧ p.1.2.1 = sk)) from rfl, runLatch_eq_log, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨r, log₁⟩ => ?_)
  cases r with
  | guess _ => simp [run_pure, ProbComp.eval_pure, PMF.pure_map]
  | derive _ _ =>
    simp only [Function.comp_def, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [runLatch_eq_log H a sk _ log₁, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨r', _⟩ => by
      cases r' <;> simp [run_pure, ProbComp.eval_pure, PMF.pure_map])

/-- Tight slice-averaging bound comparing real and ideal DKG continuations on a planted
`(a, sk, .)` slice without a factor-of-2 loss. -/
public theorem abs_avg_real_sub_ideal_le_hit {Party G State : Type}
    [Field F] [Fintype Party]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) :
    |∑ f : Info → Out, ((Fintype.card (Info → Out) : ℕ) : ℝ)⁻¹ *
        (Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (plantOracle a sk H f x)] -
         Pr[(saltedDKGIdealBody params I view B).run fun x => pure (plantOracle a sk H f x)])| ≤
      Pr[(saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run
        fun x => pure (H x)] := by
  let ν₂ := twoRoundLatch params I a sk view B H fun _ => PMF.uniformOfFintype Out
  let μ (k : (Info → Out) → Info → PMF Out) :=
    (uniformOracle Info Out).bind fun f =>
      twoRoundLatch params I a sk view B (plantOracle a sk H f) (k f)
  have hagree (k : (Info → Out) → Info → PMF Out)
      (havg : ((uniformOracle Info Out).bind fun f =>
        twoRoundLatch params I a sk view B H (k f)) = ν₂) (x : Bool) :
      μ k (x, false) = ν₂ (x, false) := by
    rw [← havg, PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun f => congrArg (_ * ·)
      (twoRoundLatch_apply_false_eq params I a sk view B (H₁ := plantOracle a sk H f) (H₂ := H)
        (fun q hq => by simp [plantOracle, of_decide_eq_false hq]) (k f) x)
  have h2 (r' : SaltedDKGQuery Info State) (H' : SaltedDKGDomain Salt F Info → Out) :
      ProbComp.eval ((match r' with
        | .guess b => (pure b : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool)
        | .derive _ _ => pure false).run fun x => pure (H' x)) =
      match r' with | .guess b => PMF.pure b | .derive _ _ => PMF.pure false := by
    cases r' <;> simp [run_pure, ProbComp.eval_pure]
  have hfst (k : (Info → Out) → Info → PMF Out)
      (body : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool) (hbody : ∀ f,
      (twoRoundLatch params I a sk view B (plantOracle a sk H f) (k f)).map Prod.fst =
        ProbComp.eval (body.run fun x => pure (plantOracle a sk H f x))) :
      ∑ f, ((Fintype.card (Info → Out) : ℕ) : ℝ)⁻¹ *
        Pr[body.run fun x => pure (plantOracle a sk H f x)] =
      ((μ k).map Prod.fst true).toReal := by
    rw [PMF.map_bind, Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun f _ => by simp [uniformOracle, hbody f]
  have hR_eq := hfst (fun f info => PMF.pure (f info)) (saltedDKGRealBody params I a sk view B)
    fun f => (twoRoundLatch_map_fst params I a sk view B _ _).trans <| by
      rw [saltedDKGRealBody, run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun
        | .guess _ => by simp [run_pure, ProbComp.eval_pure]
        | .derive _ _ => by
          simp only [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
            plantOracle, and_self, ↓reduceIte]
          exact congrArg (PMF.bind _) (funext fun r' => (h2 r' _).symm))
  have hI_eq := hfst (fun _ _ => PMF.uniformOfFintype Out) (saltedDKGIdealBody params I view B)
    fun f => (twoRoundLatch_map_fst params I a sk view B _ _).trans <| by
      rw [saltedDKGIdealBody, run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun
        | .guess _ => by simp [run_pure, ProbComp.eval_pure]
        | .derive _ _ => by
          simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
          exact congrArg (PMF.bind _) (funext fun _ =>
            congrArg (PMF.bind _) (funext fun r' => (h2 r' _).symm)))
  simp_rw [mul_sub, Finset.sum_sub_distrib, hR_eq, hI_eq]
  rw [← congrArg (· true) (twoRoundLatch_map_snd_eq_log params I a sk view B H)]
  exact abs_pmf_map_fst_sub_le_map_snd
    (hagree _ (bind_uniformOracle_twoRoundLatch params I a sk view B H))
    (hagree _ (PMF.bind_const _ _))

end Cslib.Crypto.AIROM.SaltedDKG.Internal
