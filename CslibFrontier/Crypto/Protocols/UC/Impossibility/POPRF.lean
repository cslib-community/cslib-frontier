/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.Scheme
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.Extract
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Plain-Model Impossibility and Extraction Trade-Off for UC POPRF

This module proves an original plain-model impossibility theorem and quantitative straight-line
extraction trade-off against the ideal partially oblivious PRF functionality `fpoprf`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.POPRF`): no two-message plain-model POPRF
protocol (no programmable random oracle, no common reference string or other simulator trapdoor in
`gen`) with polynomial call budgets for `blind` and `finalize` can UC-realize
`fpoprf scheme.gen outBits` in the statistical call-bounded model `UC.Realizes`. Non-programmable
setup `gen : Nat -> ProbComp Param` is included; the pure plain model is `Param := Unit`,
`gen := fun _ => pure ()`.

## Proof overview

Fix `scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg`,
`outBits : Nat -> Nat`, public metadata `info : List Bool`, and any finite input set
`X : Finset (List Bool)`.

1. **Corrupted-client ticket extraction (`C = {1}`, `corruptClientEnv`):** honest server `0`
   exposes `param` and grants one ticket via `allow info`. Corrupted client `1` samples
   `(m1, st1) <- blind kappa p info x`, delivers `(info, m1)`, reads the response `m2`, runs
   `finalize`, and compares against `serverEval info x`. Real execution with `dummyAdversary`
   equals `scheme.correctProb kappa info x` (`eval_exec_real_corruptClientEnv`). In the ideal
   world, per-`info` ticket counting (`allowedLog = [info]`, `serverCorrupt = false`) lets any
   simulator `S1` evaluate the honest table at most once, determining
   `simExtract outBits S1 kappa p info m1 : Option (List Bool)`; missing `some x` forces a fresh
   `outBits kappa`-bit digest (`succProbability_exec_fpoprf_corruptClientEnv_le`).
2. **Corrupted-server input hiding (`C = {0}`, `corruptServerEnv`):** honest client `1` exposes
   `param` and receives `eval info x`. The environment reads the posted request `(info', m1)`, runs
   `simExtract outBits S1 kappa p info' m1`, and tests equality with `some x`. Real execution equals
   `extractedGame` (`eval_exec_real_corruptServerEnv`). In the ideal world `fpoprf` leaks only the
   public status (`pendingInfo = some info`, never `x`), and unobserved pre-sampling in `deliver`
   commutes with later table queries (`exec_fpoprf_corruptServerEnv_eq`). Since `simExtract`
   yields at most one input per run, the sum over `X` is at most `1`
   (`sum_succProbability_exec_fpoprf_corruptServerEnv_le_one`).

Combining both experiments gives `sum_{x in X} scheme.correctProb kappa info x <= 1 + |X| *
2^(-outBits kappa) + err` (`sum_correctProb_le_one_add_advantage`,
`sum_correctProb_le_of_indistinguishableWithin`). For `outBits kappa >= 1`,
`X = {[], [false], [true]}` gives `5/2 < 3`, refuting perfect correctness unconditionally.

## Scope and model boundaries

- `PlainPOPRFScheme` covers two-message private-coin protocols with no programmable random oracle
  and no simulator trapdoor in `gen` (so CRS-with-trapdoor and programmable-RO protocols such as
  `3HashSDHI` are unaffected).
- `Realizes`, `RealizesWithin`, and `EmulatesDummyWithin` are statistical and call-bounded
  (unbounded local computation, static corruptions, simulator fixed before the environment,
  receiving `C`). Computational strict-PPT impossibility and multi-round protocols remain open.

## Main definitions

* `idealBlindedExtractDist` (in namespace `Cslib.Crypto.Protocols.UC.POPRF`; see `POPRF.Scheme`
  and `POPRF.Extract` for `PlainPOPRFScheme`, `simExtract`, `corruptClientEnv`, `corruptServerEnv`).

## Main results

* Ideal bounds: `succProbability_exec_fpoprf_corruptClientEnv_le`,
  `exec_fpoprf_corruptServerEnv_eq`, `sum_succProbability_exec_fpoprf_corruptServerEnv_le_one`.
* Trade-offs and impossibility: `correctProb_le_ideal_add_advantage`,
  `sum_correctProb_le_one_add_advantage`, `sum_correctProb_le_of_indistinguishableWithin`,
  `not_emulatesDummyWithin_fpoprf`, `not_realizesWithin_fpoprf`, `not_realizes_fpoprf`,
  `not_realizes_fpoprf_of_perfectlyCorrect`.

## References

* Original library formalization against `Cslib.Crypto.Protocols.UC.POPRF.fpoprf`; no external
  theorem statement is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

section

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

private theorem eval_init_execMachine_fpoprf
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainPOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fpoprf gen outBits).toProtocol S κ C).init.eval =
      (gen κ).eval.bind fun p =>
        (S κ C).init.eval.bind fun (stS : (S κ C).State) =>
          PMF.pure ((stS,
            ({ secParam := κ, param := p, serverCorrupt := decide ((0 : Fin 2) ∈ C),
                clientCorrupt := decide ((1 : Fin 2) ∈ C) } : POPRFState Param)) :
            (execMachine (fpoprf gen outBits).toProtocol S κ C).State) := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    fpoprf, IdealFunctionality.toProtocol, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure]

private noncomputable def fpoprfExecStep
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainPOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
    (t : (S κ C).State × POPRFState Param) :
    PMF (execSpec 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) q ×
      ((S κ C).State × POPRFState Param)) :=
  Machine.closeEval (((execMachine (fpoprf gen outBits).toProtocol S κ C).handle q).run t)

private theorem fpoprfExecStep_inl
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainPOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : POPRFInput) (hi : i ∉ C)
    (stS : (S κ C).State) (s : POPRFState Param) :
    fpoprfExecStep gen outBits S κ C (.inl (i, x)) (stS, s) =
      (fpoprfOnInput outBits i x s).eval.map fun r => (r.1, (stS, r.2)) := by
  unfold fpoprfExecStep
  refine (congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (fpoprf gen outBits).toProtocol S κ C hi x (stS, s))).trans
    ?_
  change Machine.closeEval
    ((fun r => (r.1, (stS, r.2))) <$> ProbOracleComp.sample (fpoprfOnInput outBits i x s)) = _
  rw [Machine.closeEval_map, Machine.closeEval_sample]

private theorem fpoprfExecStep_inr
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainPOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
    (stS : (S κ C).State) (s : POPRFState Param) :
    fpoprfExecStep gen outBits S κ C (.inr q) (stS, s) =
      (Machine.closeEval ((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).runFrom
        (liftNet (((S κ C).handle q).run stS)) s)).map
          fun ⟨⟨res, stS'⟩, s'⟩ => (res, (stS', s')) := by
  unfold fpoprfExecStep
  refine (congrArg Machine.closeEval
    (execMachine_handle_inr (fpoprf gen outBits).toProtocol S κ C q (stS, s))).trans ?_
  exact Machine.closeEval_map _ _

private theorem eval_runFrom_fpoprf_corruptClientEnv
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) (p : Param)
    (st₀ : (S₁ κ {1}).State)
    (s₀ : (corruptRouter {1} ((fpoprf scheme.gen outBits).toProtocol κ {1})).State)
    (hs₀ : (s₀ : POPRFState Param) =
      { secParam := κ, param := p, serverCorrupt := false, clientCorrupt := true }) :
    PMF.map Prod.fst (Machine.closeEval
      ((execMachine (fpoprf scheme.gen outBits).toProtocol S₁ κ {1}).runFrom
        (corruptClientEnv scheme info x κ z) (st₀, s₀))) =
    (scheme.blind κ p info x).eval.bind fun ⟨m₁, st₁⟩ =>
      (Machine.closeEval ((corruptRouter {1} ((fpoprf (fun _ => pure p) outBits).toProtocol κ
          {1})).runFrom
          (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer info m₁))).run st₀))
          { secParam := κ, param := p, serverCorrupt := false, clientCorrupt := true,
            allowedLog := [info] })).bind fun ⟨⟨_, stS₁⟩, s₁⟩ =>
        (Machine.closeEval ((corruptRouter {1} ((fpoprf (fun _ => pure p) outBits).toProtocol κ
            {1})).runFrom (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run stS₁))
            s₁)).bind fun ⟨⟨r₂, _⟩, s₂⟩ =>
          match r₂ with
          | .inr (.responseMsg (some m₂)) =>
            (scheme.finalize κ p st₁ m₂).eval.bind fun y =>
              match y with
              | some v =>
                (evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
                  fun (vs : ℕ × POPRFState Param) => decide (v = vs.1)
              | none => PMF.pure false
          | _ => PMF.pure false := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hinl (inp : POPRFInput) := fpoprfExecStep_inl scheme.gen outBits S₁ κ {1} 0 inp h01
  have hinr := fpoprfExecStep_inr scheme.gen outBits S₁ κ {1}
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom
    (execMachine (fpoprf scheme.gen outBits).toProtocol S₁ κ {1})
    (corruptClientEnv scheme info x κ z) (st₀, s₀))).trans ?_
  change PMF.map Prod.fst (ProbOracleComp.runWith (fpoprfExecStep scheme.gen outBits S₁ κ {1})
    (corruptClientEnv scheme info x κ z) (st₀, s₀)) = _
  simp only [corruptClientEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, hinl, hs₀, fpoprfOnInput,
    ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)
  rw [hinr]; refine (PMF.bind_map _ _ _).trans ?_
  refine congrArg (PMF.bind _) (funext fun ⟨⟨_, stS₁⟩, s₁⟩ => ?_)
  rw [Function.comp_apply]; dsimp only
  rw [fpoprfExecStep_inr scheme.gen outBits S₁ κ {1} (.inr .readResponse) stS₁ s₁]
  refine (PMF.bind_map _ _ _).trans (congrArg (PMF.bind _) (funext fun ⟨⟨r₂v, _⟩, s₂⟩ => ?_))
  rw [Function.comp_apply]
  rcases r₂v with _ | (_ | _ | (_ | m₂) | _)
  case inr.responseMsg.some =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    cases y with
    | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | some v =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      refine (congrArg (fun d => PMF.bind d _) (hinl (.serverEval info x) _ s₂)).trans ?_
      simp only [fpoprfOnInput, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.map]
  all_goals simp only [ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem eval_exec_fpoprf_corruptClientEnv_eq
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (fpoprf scheme.gen outBits).toProtocol S₁ {1}
      (corruptClientEnv scheme info x) κ z).eval =
      (scheme.gen κ).eval.bind fun p =>
        (scheme.blind κ p info x).eval.bind fun (m₁, st₁) =>
          (simExtractRaw outBits S₁ κ p info m₁).eval.bind fun (r₂, s₂) =>
            match r₂ with
            | .inr (.responseMsg (some m₂)) =>
              (scheme.finalize κ p st₁ m₂).eval.bind fun y =>
                match y with
                | some v =>
                  (evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
                    fun (vs : ℕ × POPRFState Param) => decide (v = vs.1)
                | none => PMF.pure false
            | _ => PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval, eval_init_execMachine_fpoprf]
  refine Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _) (funext fun p => ?_))
  refine Eq.trans (PMF.bind_bind _ _ _) ?_
  refine Eq.trans (congrArg (PMF.bind _) (funext fun st₀ => (PMF.pure_bind _ _).trans
    (eval_runFrom_fpoprf_corruptClientEnv scheme outBits S₁ info x κ z p st₀ _ rfl))) ?_
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)
  dsimp only
  rw [eval_simExtractRaw_bind]
  rfl

private theorem coe_succProb_ennreal (g : Game) :
    ((Game.succProbability g : ℝ≥0) : ℝ≥0∞) = g true := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top g true)]

private theorem fpoprf_corruptClient_resp_le
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (p : Param) (m₁ : BlindedMsg) (st₁ : ClientState)
    (r₂ : RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg))
    (s₂ : POPRFState Param)
    (hmem : (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ p info m₁).eval.support) :
    (match r₂ with
    | .inr (.responseMsg (some m₂)) =>
      (scheme.finalize κ p st₁ m₂).eval.bind fun y =>
        match y with
        | some v => (evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
            fun (vs : ℕ × POPRFState Param) => decide (v = vs.1)
        | none => PMF.pure false
    | _ => PMF.pure false) true ≤
    (if extractedInput s₂ = some x then (1 : ℝ≥0∞) else 0) + ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
  by_cases hext : extractedInput s₂ = some x
  · simp only [hext, ↓reduceIte]; exact (PMF.coe_le_one _ true).trans le_self_add
  · simp only [hext, ↓reduceIte, zero_add]
    have ⟨hsec, hlu_fn⟩ := simExtractRaw_mem_support_spec outBits S₁ κ p info m₁ hmem x
    have hlu := hlu_fn hext
    have hzero : (PMF.pure false : PMF Bool) true ≤ ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    rcases r₂ with _ | (_ | _ | (_ | m₂) | _)
    case inr.responseMsg.some =>
      calc ∑' y, (scheme.finalize κ p st₁ m₂).eval y * _
          ≤ ∑' y, (scheme.finalize κ p st₁ m₂).eval y * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
            refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
            cases y with
            | none => exact hzero
            | some v =>
              dsimp only
              rw [show ((evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
                fun vs : ℕ × POPRFState Param => decide (v = vs.1)) =
                ((evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
                  Prod.fst).map (fun vs => decide (v = vs)) from (PMF.map_comp _ _ _).symm,
                eval_evalTable_fst_of_none outBits _ hlu, hsec]
              rw [PMF.map_apply, tsum_eq_single v]
              · simp only [decide_true, ↓reduceIte]; exact eval_dyadicSample_le outBits κ v
              · intro w hw; simp [Ne.symm hw]
        _ = ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    all_goals exact hzero

/-- **Ideal-world ticket-extraction bound (`C = {1}`):** missing `some x` forces a fresh digest. -/
theorem succProbability_exec_fpoprf_corruptClientEnv_le
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fpoprf scheme.gen outBits).toProtocol S₁ {1}
        (corruptClientEnv scheme info x) κ z).eval ≤
      Game.succProbability (extractedGame scheme outBits S₁ κ info x) +
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [coe_succProb_ennreal, eval_exec_fpoprf_corruptClientEnv_eq, extractedGame,
    simExtract, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  have hsum_add : ∀ {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞),
      (∑' a, μ a * (f a + c)) = (∑' a, μ a * f a) + c := fun μ f c => by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (hsum_add _ _ _)
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (tsum_le_tsum fun ms => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (hsum_add _ _ _)
  rw [PMF.bind_apply, PMF.bind_map, PMF.bind_apply]
  refine (tsum_le_tsum fun rs => ?_).trans_eq (hsum_add _ _ _)
  by_cases hm : (rs.1, rs.2) ∈ (simExtractRaw outBits S₁ κ p info ms.1).eval.support
  · simpa only [PMF.pure_apply, Function.comp_def, eq_comm (a := true),
      decide_eq_true_eq, eq_comm (a := some x)] using
      mul_le_mul_of_nonneg_left
        (fpoprf_corruptClient_resp_le scheme outBits S₁ info x κ p ms.1 ms.2 rs.1 rs.2 hm) zero_le
  · have hzero : (simExtractRaw outBits S₁ κ p info ms.1).eval rs = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hm
    simp [hzero]

/-- Input-independent ideal distribution of the extracted input (`C = {0}`, metadata `info`). -/
@[expose] noncomputable def idealBlindedExtractDist
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (info : List Bool) :
    PMF (Option (List Bool)) :=
  (gen κ).eval.bind fun p =>
    (S₀ κ {0}).init.eval.bind fun st₀ =>
      ((ProbOracleComp.runWith (fpoprfCorruptServerFn outBits κ)
          (((S₀ κ {0}).handle (.inr .readBlinded)).run st₀)
          ({ param := p, committedKey := none, allowedLog := [], pendingInfo := some info },
            fun _ => none)).map Prod.fst).bind fun (r₁, _) =>
        match r₁ with
        | .inr (.blindedMsg (some (info', m₁))) => (simExtract outBits S₁ κ p info' m₁).eval
        | _ => PMF.pure none

/-- **Ideal-world input hiding (`C = {0}`):** depends on `x` only via `decide (xExt = some x)`. -/
theorem exec_fpoprf_corruptServerEnv_eq
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (fpoprf gen outBits).toProtocol S₀ {0} (corruptServerEnv outBits S₁ info x) κ z).eval =
      (idealBlindedExtractDist gen outBits S₁ S₀ κ info).bind fun xExt =>
        PMF.pure (decide (xExt = some x)) := by
  have h1n0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinl (inp : POPRFInput) := fpoprfExecStep_inl gen outBits S₀ κ {0} 1 inp h1n0
  have hinr := fpoprfExecStep_inr gen outBits S₀ κ {0}
  rw [exec, Machine.eval_run_eq_bind_closeEval, eval_init_execMachine_fpoprf]
  simp only [idealBlindedExtractDist, PMF.bind_bind]
  refine Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _) (funext fun p =>
    Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _)
      (funext fun (st₀ : (S₀ κ {0}).State) => ?_))))
  refine Eq.trans (PMF.pure_bind _ _) ?_
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom
    (execMachine (fpoprf gen outBits).toProtocol S₀ κ {0})
    (corruptServerEnv outBits S₁ info x κ z) _)).trans ?_
  change PMF.map Prod.fst (ProbOracleComp.runWith (fpoprfExecStep gen outBits S₀ κ {0})
    (corruptServerEnv outBits S₁ info x κ z)
    (st₀, ({ secParam := κ, param := p, serverCorrupt := true,
             clientCorrupt := false } : POPRFState Param))) = _
  simp only [corruptServerEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.bind_map, hinl, hinr, fpoprfOnInput, h10, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  have hview := eval_fst_runFrom_fpoprf_corruptServer gen outBits κ
    (((S₀ κ {0}).handle (.inr .readBlinded)).run st₀)
    { secParam := κ, param := p, serverCorrupt := true, clientCorrupt := false,
      pending := some { info := info, input := x } } rfl rfl
  simp only [POPRFState.toStatus, Option.map_some, RandomOracle.ofList_nil] at hview
  refine (PMF.map_bind _ _ _).trans ?_
  have hcont : ∀ r : (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg) ×
      (S₀ κ {0}).State) × POPRFState Param,
      let ⟨⟨r₁, st₁⟩, s₁⟩ := r
      PMF.map Prod.fst (ProbOracleComp.runWith (fpoprfExecStep gen outBits S₀ κ {0})
        (match r₁ with
        | .inr (.blindedMsg (some (info', m₁))) => do
          let xExt ← ProbOracleComp.sample (simExtract outBits S₁ κ p info' m₁)
          pure (decide (xExt = some x))
        | _ => pure false) (st₁, s₁)) =
      (match r₁ with
      | .inr (.blindedMsg (some (info', m₁))) => (simExtract outBits S₁ κ p info' m₁).eval
      | _ => PMF.pure none).bind fun xExt => PMF.pure (decide (xExt = some x)) :=
    fun ⟨⟨r₁, _⟩, _⟩ => by
      rcases r₁ with _ | (_ | (_ | ⟨_, _⟩) | _ | _) <;> simp [PMF.map, Function.comp_def]
  let g : (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg) ×
      (S₀ κ {0}).State) → PMF Bool := fun y =>
    (match y.1 with
    | .inr (.blindedMsg (some (info', m₁))) => (simExtract outBits S₁ κ p info' m₁).eval
    | _ => PMF.pure none).bind fun xExt => PMF.pure (decide (xExt = some x))
  refine (congrArg (PMF.bind _) (funext hcont)).trans ?_
  refine (PMF.bind_map _ Prod.fst g).symm.trans ?_
  rw [hview, PMF.bind_map]
  rfl

/-- **Ideal-world multi-input hiding bound (`C = {0}`):** summed over any `X`, at most `1`. -/
theorem sum_succProbability_exec_fpoprf_corruptServerEnv_le_one
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info : List Bool) (X : Finset (List Bool)) (κ : ℕ) (z : List Bool) :
    ∑ x ∈ X, Game.succProbability
      (exec (fpoprf gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ info x) κ z).eval ≤ 1 := by
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [coe_succProb_ennreal, exec_fpoprf_corruptServerEnv_eq, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  calc ∑' xExt, ∑ x ∈ X, idealBlindedExtractDist gen outBits S₁ S₀ κ info xExt *
          PMF.pure (decide (xExt = some x)) true
      = ∑' xExt, idealBlindedExtractDist gen outBits S₁ S₀ κ info xExt *
          ∑ x ∈ X, (if xExt = some x then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [PMF.pure_apply]
    _ ≤ ∑' xExt, idealBlindedExtractDist gen outBits S₁ S₀ κ info xExt * 1 :=
        tsum_le_tsum fun xExt => mul_le_mul_of_nonneg_left (by
          cases xExt with
          | none => simp
          | some v => by_cases hv : v ∈ X <;> simp [hv]) zero_le
    _ = 1 := by simp [PMF.tsum_coe]

/-! ### Quantitative trade-off and plain-model UC POPRF impossibility -/

/-- Per-input trade-off relating honest correctness to ideal hiding and advantages. -/
theorem correctProb_le_ideal_add_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    scheme.correctProb κ info x ≤
      Game.succProbability (exec (fpoprf scheme.gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ info x) κ z).eval + ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme info x) κ z +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ info x) κ z := by
  have h1 : scheme.correctProb κ info x ≤
      Game.succProbability (exec (fpoprf scheme.gen outBits).toProtocol S₁ {1}
        (corruptClientEnv scheme info x) κ z).eval +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme info x) κ z := by
    rw [PlainPOPRFScheme.correctProb, ← eval_exec_real_corruptClientEnv scheme info x κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have h2 := succProbability_exec_fpoprf_corruptClientEnv_le scheme outBits S₁ info x κ z
  have h3 : Game.succProbability (extractedGame scheme outBits S₁ κ info x) ≤
      Game.succProbability (exec (fpoprf scheme.gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ info x) κ z).eval +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ info x) κ z := by
    rw [← eval_exec_real_corruptServerEnv scheme outBits S₁ info x κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  rw [← NNReal.coe_le_coe] at h1 h2 h3 ⊢; push_cast at h1 h2 h3 ⊢; linarith

/-- **Quantitative Plain-Model UC POPRF Extraction Trade-Off** summed over `X` at fixed `info`. -/
theorem sum_correctProb_le_one_add_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info : List Bool) (X : Finset (List Bool)) (κ : ℕ) (z : List Bool) :
    ∑ x ∈ X, scheme.correctProb κ info x ≤
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      ∑ x ∈ X, (advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
          (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme info x) κ z +
        advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
          (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ info x) κ z) := by
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ X) =>
    correctProb_le_ideal_add_advantage scheme outBits S₁ S₀ info x κ z
  have hhide :=
    sum_succProbability_exec_fpoprf_corruptServerEnv_le_one scheme.gen outBits S₁ S₀ info X κ z
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at hsum
  rw [Finset.sum_add_distrib]
  rw [← NNReal.coe_le_coe] at hsum hhide ⊢; push_cast at hsum hhide ⊢; linarith

/-- **Concrete `Game.IndistinguishableWithin` Trade-Off for Plain-Model UC POPRF.** -/
theorem sum_correctProb_le_of_indistinguishableWithin
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info : List Bool} {X : Finset (List Bool)} {κ pB pF tS : ℕ} (z : List Bool)
    (hB : ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF)
    (hS : (S₁ κ {1}).IsBounded tS) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 POPRFInput (POPRFOutput Param)
        (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
        (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fpoprf scheme.gen outBits).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 POPRFInput (POPRFOutput Param)
        (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
        (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fpoprf scheme.gen outBits).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    ∑ x ∈ X, scheme.correctProb κ info x ≤ 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε₁ κ (pB + pF + 5) + (X.card : ℝ≥0) * ε₀ κ (5 * tS + 3) := by
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S₁ S₀ info X κ z
  have hadv : ∑ x ∈ X,
      (advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme info x) κ z +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ info x) κ z) ≤
      (X.card : ℝ≥0) * (ε₁ κ (pB + pF + 5) + ε₀ κ (5 * tS + 3)) := by
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (h1 κ (pB + pF + 5) _ (isQueryBounded_corruptClientEnv (hB x hx) hF z))
      (h0 κ (5 * tS + 3) _ (isQueryBounded_corruptServerEnv hS info x z))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hadv ⊢; push_cast at htr hadv ⊢; linarith

/-- **Concrete Impossibility against the Dummy Adversary** for `fpoprf`. -/
theorem not_emulatesDummyWithin_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (info : List Bool) (X : Finset (List Bool)) (pD : Polynomial ℕ)
    (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε (pB + pF + 5) κ + (X.card : ℝ≥0) * ε (5 * pD + 3) κ <
        ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ EmulatesDummyWithin scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S S info X κ []
  have hsum : ∑ x ∈ X,
      (advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {1} (corruptClientEnv scheme info x) κ [] +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {0} (corruptServerEnv outBits S info x) κ []) ≤
      (X.card : ℝ≥0) * (ε (pB + pF + 5) κ + ε (5 * pD + 3) κ) := by
    refine (Finset.sum_le_sum fun x _ => add_le_add
      (hadv {1} _ _ (corruptClientEnv_polyBounded hB hF info x) κ [])
      (hadv {0} _ _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) info x) κ
        [])).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hsum ⊢; push_cast at htr hsum ⊢; linarith

/-- **Concrete Impossibility of Plain-Model UC POPRF (`RealizesWithin`)** for `fpoprf`. -/
theorem not_realizesWithin_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (info : List Bool) (X : Finset (List Bool)) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
        (X.card : ℝ≥0) * ε 1 (pB + pF + 5) κ +
        (X.card : ℝ≥0) * ε 1 (5 * pD + 3) κ < ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ RealizesWithin scheme.toProtocol (fpoprf scheme.gen outBits) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fpoprf hB hF info X pD (ε 1) κ (hgap pD hg) hd

/-- **Asymptotic Plain-Model UC POPRF Impossibility** for `fpoprf`. -/
theorem not_realizes_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (info : List Bool) (X : Finset (List Bool)) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop,
      1 + c + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤
        ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ Realizes scheme.toProtocol (fpoprf scheme.gen outBits) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pB + pF + 5)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (5 * pD + 3)
  have ht : Filter.Tendsto (fun κ => (X.card : ℝ≥0) * (ε₁ κ + ε₀ κ)) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.add hε₀_neg).const_mul (X.card : ℝ≥0)) 0
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and (ht.eventually_lt_const hc)).exists
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S S info X κ []
  have hsum : ∑ x ∈ X,
      (advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {1} (corruptClientEnv scheme info x) κ [] +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {0} (corruptServerEnv outBits S info x) κ []) ≤
      (X.card : ℝ≥0) * (ε₁ κ + ε₀ κ) := by
    refine (Finset.sum_le_sum fun x _ => add_le_add
      (hε₁ {1} _ (corruptClientEnv_polyBounded hB hF info x) κ [])
      (hε₀ {0} _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) info x) κ
        [])).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at hκ_corr htr hsum; rw [← NNReal.coe_lt_coe] at hκ_lt
  push_cast at hκ_corr htr hsum hκ_lt; linarith

/-- **Plain-Model Impossibility for Perfectly Correct Schemes** (`{[], [false], [true]}`). -/
theorem not_realizes_fpoprf_of_perfectlyCorrect [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ) (hcorr : scheme.PerfectlyCorrect) :
    ¬ Realizes scheme.toProtocol (fpoprf scheme.gen outBits) := by
  let X : Finset (List Bool) := {[], [false], [true]}
  have hcard : X.card = 3 := by decide
  refine not_realizes_fpoprf hB hF [] X (c := (1 : ℝ≥0) / 2) (by norm_num) ?_
  filter_upwards [hout] with κ hκ
  have hsum : ∑ x ∈ X, scheme.correctProb κ [] x = 3 := by
    calc ∑ x ∈ X, scheme.correctProb κ [] x = ∑ _x ∈ X, (1 : ℝ≥0) :=
          Finset.sum_congr rfl fun x _ => hcorr κ [] x
      _ = 3 := by simp [hcard]
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outBits κ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
  have hinv : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := inv_anti₀ (by norm_num) hpow
  rw [hsum, hcard]; rw [← NNReal.coe_le_coe] at hinv ⊢; push_cast at hinv ⊢; linarith

end

/-! ### Closed non-vacuous witnesses -/

private def trivialPlainPOPRF : PlainPOPRFScheme Unit ℕ (List Bool × List Bool) (List Bool) ℕ where
  gen _ := pure ()
  keygen _ _ := pure 0
  pubKey _ _ _ := []
  serverEval _ _ k info x := pure (k + info.length + x.length)
  blind _ _ info x := pure (x, (info, x))
  serverResp _ _ k info m := pure (k + info.length + m.length)
  finalize _ _ _ r := pure (some r)

private example :
    ¬ Realizes trivialPlainPOPRF.toProtocol (fpoprf trivialPlainPOPRF.gen (fun _ => 1)) :=
  not_realizes_fpoprf_of_perfectlyCorrect (pB := 0) (pF := 0)
    (fun _ _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (fun _ _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    fun _ _ _ => by
      simp [PlainPOPRFScheme.correctProb, PlainPOPRFScheme.correctGame, trivialPlainPOPRF,
        Game.succProbability_pure_true]

/-- Two consecutive honest sessions on one protocol instance (multi-session fidelity check). -/
private def twoSessionPOPRFEnv (info x₁ x₂ : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Unit)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ (List Bool) ℕ))
      (RoutedNetR (POPRFOutput Unit) (PlainPOPRFNetR (List Bool) ℕ)) := fun κ z => do
  let b₁ ← honestPOPRFEnv info x₁ κ z
  let b₂ ← honestPOPRFEnv info x₂ κ z
  return (b₁ && b₂)

/-- `trivialPlainPOPRF.toProtocol` completes two sequential honest sessions correctly: delivery
clears the response and pending slots, so the second session is not blocked. -/
private example (κ : ℕ) (z : List Bool) :
    (exec trivialPlainPOPRF.toProtocol (dummyAdversary 2 _ _) ∅
      (twoSessionPOPRFEnv [] [true] [false, true]) κ z).eval = PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [twoSessionPOPRFEnv, honestPOPRFEnv, exec_dummyAdversary, Machine.run, Machine.link,
    PlainPOPRFScheme.toProtocol, trivialPlainPOPRF, corruptRouter, routeNet, Finset.notMem_empty,
    ↓reduceIte, h10, StateT.run, bind_pure_comp, List.count_cons_self, List.count_nil,
    Option.isNone_none, Option.map_some, true_or, zero_add, Nat.lt_add_one, false_or, and_self,
    true_and, and_true, List.length_cons, List.length_nil, Option.some.injEq, decide_true,
    Bool.and_self]

private def singleInputPOPRF : PlainPOPRFScheme Unit Unit (List Bool) Unit Bool where
  gen _ := pure ()
  keygen _ _ := pure ()
  pubKey _ _ _ := []
  serverEval _ _ _ _ _ := pure 1
  blind _ _ _ x := pure ((), x)
  serverResp _ _ _ _ _ := pure true
  finalize _ _ x _ := pure (if x = [false] then some 1 else none)

private example (κ : ℕ) (info : List Bool) :
    ∑ x ∈ ({[false], [true]} : Finset (List Bool)), singleInputPOPRF.correctProb κ info x = 1 := by
  have hne : ([false] : List Bool) ≠ [true] := by decide
  rw [Finset.sum_pair hne]
  simp [PlainPOPRFScheme.correctProb, PlainPOPRFScheme.correctGame, singleInputPOPRF,
    Game.succProbability_pure_true, Game.succProbability_pure_false]

end Cslib.Crypto.Protocols.UC.POPRF
