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
import Mathlib.Tactic.Linarith

/-!
# Slice-Planting Sandwich Helpers for Salted DKG (`Internal`)

Provides the two-sided latch sandwich over `SaltedSlice.plantOracle` and
`SimulateState.logHandler` (built directly on `Cslib.OracleComp.latchHandler`) used by
`CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM` to prove `bfrom_saltedDKG_le_hit` without a
factor-of-2 loss.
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

private theorem runLatch_true_apply_false {α : Type} (H : SaltedDKGDomain Salt F Info → Out)
    (a : Salt) (sk : F) (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (r : α) : runLatch H a sk true p (r, false) = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
    Bool.noConfusion <| ProbOracleComp.runWith_invariant
      (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => decide (q.1 = a ∧ q.2.1 = sk)))
      (fun b => b = true)
      (fun _ _ hb _ _ hm => by
        obtain ⟨_, -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        simp only [hb, Bool.true_or, Prod.mk.injEq] at heq
        exact heq.2.symm)
      p true rfl r false hmem

private theorem runLatch_apply_false_eq {α : Type} {H₁ H₂ : SaltedDKGDomain Salt F Info → Out}
    (a : Salt) (sk : F)
    (hagree : ∀ q, decide (q.1 = a ∧ q.2.1 = sk) = false → H₁ q = H₂ q)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α) (r : α) :
    runLatch H₁ a sk false p (r, false) = runLatch H₂ a sk false p (r, false) :=
  (ProbOracleComp.identicalUntilBad_latchHandler
    (fun q => PMF.pure (H₁ q)) (fun q => PMF.pure (H₂ q))
    (fun q _ => decide (q.1 = a ∧ q.2.1 = sk)) fun q _ hq => by rw [hagree q hq]).run_apply
    p false r false (by decide)

private theorem runWith_logHandler_map_any {α : Type}
    (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (log : List (SaltedDKGDomain Salt F Info × Out)) :
    (ProbComp.eval (((simulateState logHandler p).run log).run fun x => pure (H x))).map
        (fun (v, l) => (v, l.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk))) =
      runLatch H a sk (log.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)) p := by
  rw [run_simulateState, eval_runState, runLatch]
  refine ProbOracleComp.runWith_map_state _ _ (fun l : List (SaltedDKGDomain Salt F Info × Out) =>
      l.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)) (fun q l => ?_) p log
  simp only [OracleComp.latchHandler_apply, StateT.run, logHandler, bind_pure_comp, run_map,
    run_query, ProbComp.eval_map, ProbComp.eval_pure, PMF.monad_map_eq_map, PMF.map_comp,
    Function.comp_def, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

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
  have hfst {α} s p : (runLatch H a sk s p).map (Prod.fst : α × Bool → α) =
      ProbComp.eval (p.run fun x => pure (H x)) := by
    rw [runLatch, runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret]
  rw [twoRoundLatch, PMF.map_bind, ← hfst false (B ⟨view, none⟩), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨r, b₁⟩ => ?_)
  cases r with
  | guess b => simp [PMF.pure_map]
  | derive info st' =>
    dsimp only [Function.comp_def]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    rw [PMF.map_bind, ← hfst b₁ (B ⟨view, some (st', k)⟩), PMF.bind_map]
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
  simp only [twoRoundLatch, PMF.bind_apply]
  refine tsum_congr fun ⟨r, b₁⟩ => ?_
  cases b₁ with
  | true =>
    have hzero (H : SaltedDKGDomain Salt F Info → Out) :
        (match r with
        | .guess b => PMF.pure (b, true)
        | .derive info st' => (keyDist info).bind fun k =>
            (runLatch H a sk true (B ⟨view, some (st', k)⟩)).bind fun
              | (.guess b, b₂) => PMF.pure (b, b₂)
              | (.derive _ _, b₂) => PMF.pure (false, b₂)) (x, false) = 0 := by
      cases r with
      | guess b => simp [PMF.pure_apply]
      | derive _ _ =>
        simp only [PMF.bind_apply]
        exact tsum_eq_zero_iff.mpr fun _ => mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr
          fun ⟨r', b₂⟩ => by
            cases b₂
            · simp [runLatch_true_apply_false]
            · cases r' <;> simp [PMF.pure_apply])
    simp [hzero]
  | false =>
    rw [runLatch_apply_false_eq a sk hagree]
    refine congrArg (_ * ·) (by cases r with
      | guess _ => rfl
      | derive _ _ =>
        simp only [PMF.bind_apply]
        exact tsum_congr fun _ => congrArg (_ * ·) (tsum_congr fun ⟨r', b₂⟩ => by
          cases b₂
          · rw [runLatch_apply_false_eq a sk hagree]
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
  | guess b => simp [PMF.bind_const]
  | derive info st' =>
    have hm := Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Info => Out) info
    change (uniformOracle Info Out).bind (fun f =>
        (PMF.pure (f info)).bind fun k =>
          (runLatch H a sk b₁ (B ⟨view, some (st', k)⟩)).bind _) = _
    simp only [PMF.pure_bind]
    rw [show uniformOracle Info Out = PMF.uniformOfFintype (Info → Out) from rfl, ← hm,
      PMF.bind_map]
    rfl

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
  have h1 := runWith_logHandler_map_any H a sk (B ⟨view, none⟩) []
  rw [List.any_nil] at h1
  rw [← h1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨r, log₁⟩ => ?_)
  cases r with
  | guess _ => simp [run_pure, ProbComp.eval_pure, PMF.pure_map]
  | derive _ st' =>
    dsimp only [Function.comp_def]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    rw [← runWith_logHandler_map_any H a sk (B ⟨view, some (st', u)⟩) log₁, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨r', _⟩ => by
      cases r' <;> simp [run_pure, ProbComp.eval_pure, PMF.pure_map])

private theorem mem_Icc_of_apply_false_eq {μ ν : PMF (Bool × Bool)}
    (h : ∀ x, μ (x, false) = ν (x, false)) :
    μ.map Prod.fst true ∈ Set.Icc (ν (true, false)) (ν (true, false) + ν.map Prod.snd true) := by
  have hm (ρ : PMF (Bool × Bool)) :
      ρ.map Prod.snd true = 1 - (ρ (true, false) + ρ (false, false)) :=
    ENNReal.eq_sub_of_add_eq (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      (by
        have hs := ρ.tsum_coe
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        rw [tsum_fintype, Fintype.sum_prod_type] at hs
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, add_zero] at hs ⊢
        rw [← hs]
        ac_rfl)
  rw [show μ.map Prod.fst true = μ (true, false) + μ (true, true) by
        simp [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, add_comm], h true]
  exact ⟨le_self_add, add_le_add le_rfl (by
    simp [hm ν, ← h true, ← h false, ← hm μ, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type])⟩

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
  have hbd (k : (Info → Out) → Info → PMF Out)
      (havg : ((uniformOracle Info Out).bind fun f =>
        twoRoundLatch params I a sk view B H (k f)) = ν₂) :
      (ν₂ (true, false)).toReal ≤ ((μ k).map Prod.fst true).toReal ∧
        ((μ k).map Prod.fst true).toReal ≤
          (ν₂ (true, false)).toReal + (ν₂.map Prod.snd true).toReal := by
    have hIcc := mem_Icc_of_apply_false_eq (μ := μ k) (ν := ν₂) fun x => by
      rw [← havg, PMF.bind_apply, PMF.bind_apply]
      exact tsum_congr fun f => congrArg (_ * ·)
        (twoRoundLatch_apply_false_eq params I a sk view B (H₁ := plantOracle a sk H f) (H₂ := H)
          (fun q hq => by simp [plantOracle, of_decide_eq_false hq]) (k f) x)
    exact ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) hIcc.1,
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
        hIcc.2).trans_eq (ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))⟩
  have hR := hbd (fun f info => PMF.pure (f info))
    (bind_uniformOracle_twoRoundLatch params I a sk view B H)
  have hI := hbd (fun _ _ => PMF.uniformOfFintype Out) (PMF.bind_const _ _)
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
        | .derive _ _ => ?_)
      simp only [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        plantOracle, and_self, ↓reduceIte]
      exact congrArg (PMF.bind _) (funext fun r' => (h2 r' _).symm)
  have hI_eq := hfst (fun _ _ => PMF.uniformOfFintype Out) (saltedDKGIdealBody params I view B)
    fun f => (twoRoundLatch_map_fst params I a sk view B _ _).trans <| by
      rw [saltedDKGIdealBody, run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun
        | .guess _ => by simp [run_pure, ProbComp.eval_pure]
        | .derive _ _ => ?_)
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun r' => (h2 r' _).symm))
  simp_rw [mul_sub, Finset.sum_sub_distrib, hR_eq, hI_eq]
  rw [← congrArg (· true) (twoRoundLatch_map_snd_eq_log params I a sk view B H)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq Salt] [DecidableEq F] in
/-- A `0`-query computation run with `logHandler` from `[]` always leaves `[]` logged. -/
public theorem prob_simulateState_log_nil_of_zero {α : Type}
    {p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α}
    (hp : p.IsQueryBounded 0) (H : SaltedDKGDomain Salt F Info → Out)
    (next : α → List (SaltedDKGDomain Salt F Info × Out) →
      ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool)
    (hnext : ∀ v, Pr[(next v []).run fun x => pure (H x)] = 0) :
    Pr[((simulateState logHandler p).run [] >>= fun (v, l) => next v l).run
        fun x => pure (H x)] = 0 := by
  rw [run_bind, run_simulateState_log, ProbComp.eval_bind, PMF.bind_apply,
    ENNReal.toReal_eq_zero_iff]
  left
  refine tsum_eq_zero_iff.mpr fun ⟨v, l⟩ => ?_
  by_cases hz : (v, l) ∈ (ProbComp.eval (p.runLog fun x => pure (H x))).support
  · have hnil : l = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hp.length_runLog_le _ (v, l) hz))
    have hn : ProbComp.eval ((next v []).run fun x => pure (H x)) true = 0 := by
      have h0 := hnext v
      rw [ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (PMF.apply_ne_top _ _)
    rw [hnil, hn, mul_zero]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]

end Cslib.Crypto.AIROM.SaltedDKG.Internal
