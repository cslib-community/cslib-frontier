/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.Scheme
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.Extract
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.POPRFConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Plain-Model Impossibility and Extraction Trade-Off for UC POPRF

This module proves an original plain-model impossibility theorem and quantitative straight-line
extraction trade-off against the ideal partially oblivious PRF functionality `fpoprf`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.POPRF`): no two-message plain-model POPRF
protocol (no programmable random oracle, no programmable common reference string or other simulator
trapdoor in `gen`) with polynomial call budgets for `blind` and `finalize` can UC-realize
`fpoprf scheme.gen outBits` in the statistical call-bounded model `UC.Realizes`. Non-programmable
setup `gen : Nat -> ProbComp Param` is included; the pure plain model is `Param := Unit`,
`gen := fun _ => pure ()`.

## Proof overview

Fix `scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg`,
`outBits : Nat -> Nat`, public metadata `info : List Bool`, and any finite input set
`X : Finset (List Bool)`.

1. **Corrupted-client ticket extraction (`C = {1}`, `corruptClientEnv`):** honest server `0`
   exposes `param`, grants one ticket via `allow info`, and publishes its committed public key `pk`
   via `publishPK`. Corrupted client `1` samples `(m1, st1) <- blind kappa p info x`, reads `pk`
   from server `0`, delivers `(info, m1)`, reads the response `m2`, runs `finalize kappa p pk st1
   m2`, and compares against `serverEval info x`. Real execution with `dummyAdversary` equals
   `scheme.correctProb kappa info x` (`eval_exec_real_corruptClientEnv`). In the ideal world,
   per-`info` ticket counting (`allowedLog = [info]`, `serverCorrupt = false`) lets any simulator
   `S1` evaluate the honest table at most once across `publishPK`, `deliverToServer`, and
   `readResponse`, determining `simExtract outBits S1 kappa p info m1 : Option (List Bool)`;
   missing `some x` forces a fresh `outBits kappa`-bit digest
   (`succProbability_exec_fpoprf_corruptClientEnv_le`).
2. **Corrupted-server input hiding (`C = {0}`, `corruptServerEnv`):** honest client `1` exposes
   `param` and receives `eval info x`. The environment reads the posted request `(info', m1)`, runs
   `simExtract outBits S1 kappa p info' m1`, and tests equality with `some x`. Real execution equals
   `extractedGame` (`eval_exec_real_corruptServerEnv`). In the ideal world `fpoprf` depends on
   honest client `1`'s input only through the public metadata `info` (never `x`, via
   `eval_exec_fpoprf_mapPOPRFClientEvalEnv_eq`, giving `exec_fpoprf_corruptServerEnv_eq`). Since
   `simExtract` yields at most one input per run, the sum over `X` is at most `1`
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

* `corruptServerExtractProg`, `idealBlindedExtractDist`: input-independent extraction program and
  blinded ideal extraction distribution in namespace `Cslib.Crypto.Protocols.UC.POPRF` (see
  `POPRF.Scheme` and `POPRF.Extract` for `PlainPOPRFScheme`, `simExtract`, `corruptClientEnv`,
  `corruptServerEnv`).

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

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

section

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

private theorem eval_exec_fpoprf_corruptClientEnv_eq
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (fpoprf scheme.gen outBits).toProtocol S₁ {1}
      (corruptClientEnv scheme info x) κ z).eval =
      (scheme.gen κ).eval.bind fun p =>
        (scheme.blind κ p info x).eval.bind fun (m₁, st₁) =>
          (simExtractRaw outBits S₁ κ p info m₁).eval.bind fun (res, s₂) =>
            match res with
            | some (pk, .inr (.responseMsg (some m₂))) =>
              (scheme.finalize κ p pk st₁ m₂).eval.bind fun y =>
                match y with
                | some v =>
                  (evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
                    fun (vs : ℕ × POPRFState Param) => decide (v = vs.1)
                | none => PMF.pure false
            | _ => PMF.pure false := by
  let step : (q : _) → StateT ((S₁ κ {1}).State × POPRFState Param) PMF _ := fun q t =>
    Machine.closeEval
      (((execMachine (fpoprf scheme.gen outBits).toProtocol S₁ κ {1}).handle q).run t)
  have hinl (inp : POPRFInput) (stS : (S₁ κ {1}).State) (s : POPRFState Param) :
      step (.inl (0, inp)) (stS, s) =
        (fpoprfOnInput outBits 0 inp s).eval.map fun r => (r.1, (stS, r.2)) :=
    (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem (fpoprf scheme.gen
      outBits).toProtocol S₁ κ {1} (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) inp
      (stS, s))).trans ((Machine.closeEval_map _ _).trans (congrArg _ (Machine.closeEval_sample _)))
  have hinr (q) (stS : (S₁ κ {1}).State) (s : POPRFState Param) :
      step (.inr q) (stS, s) = (Machine.closeEval ((corruptRouter {1} ((fpoprf scheme.gen
        outBits).toProtocol κ {1})).runFrom (liftNet (((S₁ κ {1}).handle q).run stS)) s)).map
          fun ⟨⟨res, stS'⟩, s'⟩ => (res, (stS', s')) := Machine.closeEval_map _ _
  have hinit : (execMachine (fpoprf scheme.gen outBits).toProtocol S₁ κ {1}).init.eval =
      (scheme.gen κ).eval.bind fun p => (S₁ κ {1}).init.eval.bind fun (stS : (S₁ κ {1}).State) =>
        PMF.pure ((stS, POPRFState.mk κ p false true none [] [] none none []) :
          (execMachine (fpoprf scheme.gen outBits).toProtocol S₁ κ {1}).State) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, fpoprf,
      IdealFunctionality.toProtocol, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [exec, Machine.eval_run_eq_bind_closeEval, hinit]
  refine Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _) (funext fun p => ?_))
  simp only [simExtractRaw, ProbComp.eval_bind, PMF.bind_bind]
  rw [PMF.bind_comm (scheme.blind κ p info x).eval]
  refine Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _)
    (funext fun (st₀ : (S₁ κ {1}).State) => ?_))
  refine Eq.trans (PMF.pure_bind _ _) ((congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom
    (execMachine (fpoprf scheme.gen outBits).toProtocol S₁ κ {1})
    (corruptClientEnv scheme info x κ z) _)).trans ?_)
  change PMF.map Prod.fst (ProbOracleComp.runWith step (corruptClientEnv scheme info x κ z)
    (st₀, POPRFState.mk κ p false true none [] [] none none [])) = _
  simp only [corruptClientEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, hinl, fpoprfOnInput,
    ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)
  rw [hinr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨_, stS₁⟩, (s₁ : POPRFState Param)⟩ => by
    dsimp only [Function.comp_def]
    cases s₁.committedKey with
    | none => simp only [Option.map_none, ProbOracleComp.runWith_pure, PMF.pure_map,
        ProbComp.eval_pure, PMF.pure_bind]
    | some pk =>
      simp only [Option.map_some, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.map_bind, hinr, PMF.bind_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun ⟨⟨_, stS₂⟩, (s₂ : POPRFState Param)⟩ =>
        congrArg (PMF.bind _) (funext fun ⟨⟨r₃, _⟩, (s₃ : POPRFState Param)⟩ => by
          rcases r₃ with _ | (_ | _ | (_ | m₂) | _)
          case inr.responseMsg.some =>
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
              PMF.bind_map, Function.comp_def]
            refine congrArg (PMF.bind _) (funext fun
              | none => by simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
              | some v => by simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                  hinl (.serverEval info x), fpoprfOnInput, ↓reduceIte, ProbComp.eval_bind,
                  ProbComp.eval_pure, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
                  ProbOracleComp.runWith_pure, PMF.map])
          all_goals simp only [ProbOracleComp.runWith_pure, PMF.pure_map])))

private theorem fpoprf_corruptClient_resp_le
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (p : Param) (m₁ : BlindedMsg) (st₁ : ClientState)
    (res : Option (List Bool ×
      RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)))
    (s₂ : POPRFState Param)
    (hmem : (res, s₂) ∈ (simExtractRaw outBits S₁ κ p info m₁).eval.support) :
    (match res with
    | some (pk, .inr (.responseMsg (some m₂))) =>
      (scheme.finalize κ p pk st₁ m₂).eval.bind fun y =>
        match y with
        | some v => (evalTable outBits { keyTag := none, info := info, input := x } s₂).eval.map
            fun (vs : ℕ × POPRFState Param) => decide (v = vs.1)
        | none => PMF.pure false
    | _ => PMF.pure false) true ≤
    (if extractedInput s₂ = some x then (1 : ℝ≥0∞) else 0) + ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
  by_cases hext : extractedInput s₂ = some x
  · exact (PMF.coe_le_one _ true).trans (by simp [hext])
  · simp only [hext, ↓reduceIte, zero_add]
    have ⟨hsec, hlu_fn⟩ := simExtractRaw_mem_support_spec outBits S₁ κ p info m₁ hmem x
    have hzero : (PMF.pure false : PMF Bool) true ≤ ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
      simp [PMF.pure_apply]
    rcases res with _ | ⟨pk, _ | (_ | _ | (_ | m₂) | _)⟩
    case some.inr.responseMsg.some =>
      calc ∑' y, (scheme.finalize κ p pk st₁ m₂).eval y * _
          ≤ ∑' y, (scheme.finalize κ p pk st₁ m₂).eval y * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
            refine tsum_le_tsum fun
              | none => mul_le_mul_of_nonneg_left hzero zero_le
              | some v => mul_le_mul_of_nonneg_left (by
                  dsimp only
                  rw [show (fun vs : ℕ × POPRFState Param => decide (v = vs.1)) =
                    (fun vs => decide (v = vs)) ∘ Prod.fst from rfl, ← PMF.map_comp,
                    eval_evalTable_fst_of_none outBits _ (hlu_fn hext), hsec, PMF.map_apply,
                    tsum_eq_single v]
                  · simpa only [decide_true, ↓reduceIte] using eval_dyadicSample_le outBits κ v
                  · exact fun w hw => by
                      simp only [decide_eq_false hw.symm, Bool.true_eq_false, ↓reduceIte]) zero_le
        _ = ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    all_goals exact hzero

/-- **Ideal-world ticket-extraction bound (`C = {1}`):** missing `some x` forces a fresh digest. -/
public theorem succProbability_exec_fpoprf_corruptClientEnv_le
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
  simp only [Game.coe_succProbability_ennreal, eval_exec_fpoprf_corruptClientEnv_eq, extractedGame,
    simExtract, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  have hsum_add : ∀ {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞), (∑' a, μ a * (f a + c)) =
      (∑' a, μ a * f a) + c := fun μ f c => by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (hsum_add _ _ _)
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (tsum_le_tsum fun ms => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (hsum_add _ _ _)
  rw [PMF.bind_apply, PMF.bind_map, PMF.bind_apply]
  refine (tsum_le_tsum fun rs => ?_).trans_eq (hsum_add _ _ _)
  by_cases hm : (rs.1, rs.2) ∈ (simExtractRaw outBits S₁ κ p info ms.1).eval.support
  · simpa only [PMF.pure_apply, Function.comp_def, eq_comm (a := true), decide_eq_true_eq,
      eq_comm (a := some x)] using mul_le_mul_of_nonneg_left
      (fpoprf_corruptClient_resp_le scheme outBits S₁ info x κ p ms.1 ms.2 rs.1 rs.2 hm) zero_le
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hm]

/-- Input-independent corrupted-server (`C = {0}`) extraction program querying `.eval info []`
and running `simExtract` on the blinded message posted by `S0`. -/
@[expose] public def corruptServerExtractProg (outBits : ℕ → ℕ)
    (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg) (info : List Bool) (κ : ℕ) :
    ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)))
      (Option (List Bool)) := do
  match ← queryParty 1 .params with
  | some (.params p) =>
    let _ ← queryParty 1 (.eval info [])
    match ← queryAdv (.inr .readBlinded) with
    | .inr (.blindedMsg (some (info', m₁))) =>
      ProbOracleComp.sample (simExtract outBits S₁ κ p info' m₁)
    | _ => return none
  | _ => return none

/-- Input-independent ideal distribution of the extracted input (`C = {0}`, metadata `info`). -/
@[expose] public noncomputable def idealBlindedExtractDist
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (info : List Bool) :
    PMF (Option (List Bool)) :=
  ((execMachine (fpoprf gen outBits).toProtocol S₀ κ {0}).run
    (corruptServerExtractProg outBits S₁ info κ)).eval

/-- **Ideal-world input hiding (`C = {0}`):** depends on `x` only via `decide (xExt = some x)`. -/
public theorem exec_fpoprf_corruptServerEnv_eq
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (fpoprf gen outBits).toProtocol S₀ {0} (corruptServerEnv outBits S₁ info x) κ z).eval =
      (idealBlindedExtractDist gen outBits S₁ S₀ κ info).bind fun xExt =>
        PMF.pure (decide (xExt = some x)) := by
  have hpoll : POPRFAvoidsPoll (corruptServerEnv outBits S₁ info x κ z) :=
    .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun
      | some (.params _) =>
        .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
          .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun
            | .inr (.blindedMsg (some _)) =>
              (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
            | .inl _ | .inr (.pubKey _) | .inr (.blindedMsg none)
            | .inr (.responseMsg _) | .inr .ack => .pure _
      | none | some (.publicKey _) | some (.value _) => .pure _
  have hprog : mapPOPRFClientEvalEnv (fun _ _ => []) (corruptServerEnv outBits S₁ info x) κ z =
      (fun xExt => decide (xExt = some x)) <$> corruptServerExtractProg outBits S₁ info κ := by
    simp only [mapPOPRFClientEvalEnv, corruptServerEnv, corruptServerExtractProg, queryParty,
      queryAdv, ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.sumHandler, mapPOPRFClientEvalInput, map_bind]
    refine congrArg (Bind.bind _) (funext fun
      | some (.params p) =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun
          | .inr (.blindedMsg (some (info', m₁))) => by
            simp only [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.map_eq_map, pure_bind]
            change OracleComp.interpret _ _ = _
            simp only [bind_pure_comp]
            rw [OracleComp.interpret_map, ProbOracleComp.interpret_sample,
              ← OracleComp.substitute_eq_interpret]
            rfl
          | .inl _ | .inr (.pubKey _) | .inr (.blindedMsg none)
          | .inr (.responseMsg _) | .inr .ack => by
            simp only [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.map_eq_map, pure_bind,
              map_pure]
            exact congrArg pure (decide_eq_false (Option.some_ne_none _).symm).symm))
      | none | some (.publicKey _) | some (.value _) => by
        simp only [OracleComp.interpret_pure, map_pure]
        exact congrArg pure (decide_eq_false (Option.some_ne_none _).symm).symm)
  rw [← eval_exec_fpoprf_mapPOPRFClientEvalEnv_eq gen outBits S₀ {0} (fun _ _ => [])
    (corruptServerEnv outBits S₁ info x) κ z fun _ => hpoll, exec, hprog]
  have hlink : (execMachine (fpoprf gen outBits).toProtocol S₀ κ {0}).link
      ((fun xExt => decide (xExt = some x)) <$> corruptServerExtractProg outBits S₁ info κ) =
      (fun xExt => decide (xExt = some x)) <$>
        (execMachine (fpoprf gen outBits).toProtocol S₀ κ {0}).link
          (corruptServerExtractProg outBits S₁ info κ) := by
    simp only [Machine.link, Machine.runFrom_map, map_bind, Functor.map_map]
    rfl
  rw [Machine.run, hlink, Machine.closeProgram_map, ProbComp.eval_map, ← PMF.bind_pure_comp]
  rfl

/-- **Ideal-world multi-input hiding bound (`C = {0}`):** summed over any `X`, at most `1`. -/
public theorem sum_succProbability_exec_fpoprf_corruptServerEnv_le_one
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info : List Bool) (X : Finset (List Bool)) (κ : ℕ) (z : List Bool) :
    ∑ x ∈ X, Game.succProbability
      (exec (fpoprf gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ info x) κ z).eval ≤ 1 := by
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [Game.coe_succProbability_ennreal, exec_fpoprf_corruptServerEnv_eq, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  calc ∑' xExt, ∑ x ∈ X, idealBlindedExtractDist gen outBits S₁ S₀ κ info xExt *
          PMF.pure (decide (xExt = some x)) true
      = ∑' xExt, idealBlindedExtractDist gen outBits S₁ S₀ κ info xExt *
          ∑ x ∈ X, (if xExt = some x then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by simp [PMF.pure_apply]
    _ ≤ ∑' xExt, idealBlindedExtractDist gen outBits S₁ S₀ κ info xExt * 1 :=
        tsum_le_tsum fun xExt => mul_le_mul_of_nonneg_left (by
          cases xExt with
          | none => simp
          | some v => by_cases hv : v ∈ X <;> simp [hv]) zero_le
    _ = 1 := by simp [PMF.tsum_coe]

/-! ### Quantitative trade-off and plain-model UC POPRF impossibility -/

/-- Per-input trade-off relating honest correctness to ideal hiding and advantages. -/
public theorem correctProb_le_ideal_add_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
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
  rw [← NNReal.coe_le_coe] at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

/-- **Quantitative Plain-Model UC POPRF Extraction Trade-Off** summed over `X` at fixed `info`. -/
public theorem sum_correctProb_le_one_add_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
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
  rw [← NNReal.coe_le_coe] at hsum hhide ⊢
  push_cast at hsum hhide ⊢
  linarith

/-- **Concrete `Game.IndistinguishableWithin` Trade-Off for Plain-Model UC POPRF.** -/
public theorem sum_correctProb_le_of_indistinguishableWithin
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info : List Bool} {X : Finset (List Bool)} {κ pB pF tS : ℕ} (z : List Bool)
    (hB : ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded pB)
    (hF : ∀ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded pF)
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
      (X.card : ℝ≥0) * ε₁ κ (pB + pF + 7) + (X.card : ℝ≥0) * ε₀ κ (7 * tS + 3) := by
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S₁ S₀ info X κ z
  have hadv : ∑ x ∈ X,
      (advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme info x) κ z +
      advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ info x) κ z) ≤
      (X.card : ℝ≥0) * (ε₁ κ (pB + pF + 7) + ε₀ κ (7 * tS + 3)) := by
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (h1 κ (pB + pF + 7) _ (isQueryBounded_corruptClientEnv (hB x hx) hF z))
      (h0 κ (7 * tS + 3) _ (isQueryBounded_corruptServerEnv hS info x z))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hadv ⊢
  push_cast at htr hadv ⊢
  linarith

/-- **Concrete Impossibility against the Dummy Adversary** for `fpoprf`. -/
public theorem not_emulatesDummyWithin_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (info : List Bool) (X : Finset (List Bool))
    (hB : ∀ κ, ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε (pB + pF + 7) κ + (X.card : ℝ≥0) * ε (7 * pD + 3) κ <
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
      (X.card : ℝ≥0) * (ε (pB + pF + 7) κ + ε (7 * pD + 3) κ) := by
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (hadv {1} _ _ (corruptClientEnv_polyBounded info x (fun κ' p => hB κ' x hx p) hF) κ [])
      (hadv {0} _ _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) info x) κ
        [])).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hsum ⊢
  push_cast at htr hsum ⊢
  linarith

/-- **Concrete Impossibility of Plain-Model UC POPRF (`RealizesWithin`)** for `fpoprf`. -/
public theorem not_realizesWithin_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (info : List Bool) (X : Finset (List Bool))
    (hB : ∀ κ, ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
        (X.card : ℝ≥0) * ε 1 (pB + pF + 7) κ +
        (X.card : ℝ≥0) * ε 1 (7 * pD + 3) κ < ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ RealizesWithin scheme.toProtocol (fpoprf scheme.gen outBits) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fpoprf info X hB hF pD (ε 1) κ (hgap pD hg) hd

/-- **Asymptotic Plain-Model UC POPRF Impossibility** for `fpoprf`. -/
public theorem not_realizes_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (info : List Bool) (X : Finset (List Bool))
    (hB : ∀ κ, ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop,
      1 + c + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤
        ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ Realizes scheme.toProtocol (fpoprf scheme.gen outBits) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pB + pF + 7)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (7 * pD + 3)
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
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (hε₁ {1} _ (corruptClientEnv_polyBounded info x (fun κ' p => hB κ' x hx p) hF) κ [])
      (hε₀ {0} _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) info x) κ
        [])).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at hκ_corr htr hsum
  rw [← NNReal.coe_lt_coe] at hκ_lt
  push_cast at hκ_corr htr hsum hκ_lt
  linarith

/-- **Plain-Model Impossibility for Perfectly Correct Schemes** (`{[], [false], [true]}`). -/
public theorem not_realizes_fpoprf_of_perfectlyCorrect
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ) (hcorr : scheme.PerfectlyCorrect) :
    ¬ Realizes scheme.toProtocol (fpoprf scheme.gen outBits) := by
  let X : Finset (List Bool) := {[], [false], [true]}
  have hcard : X.card = 3 := by decide
  refine not_realizes_fpoprf [] X (fun κ x _ p => hB κ p [] x) hF (c := (1 : ℝ≥0) / 2)
    (by norm_num) ?_
  filter_upwards [hout] with κ hκ
  have hsum : ∑ x ∈ X, scheme.correctProb κ [] x = 3 := by
    calc ∑ x ∈ X, scheme.correctProb κ [] x = ∑ _x ∈ X, (1 : ℝ≥0) :=
          Finset.sum_congr rfl fun x _ => hcorr κ [] x
      _ = 3 := by simp [hcard]
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outBits κ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
  have hinv : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := inv_anti₀ (by norm_num) hpow
  rw [hsum, hcard]
  rw [← NNReal.coe_le_coe] at hinv ⊢
  push_cast at hinv ⊢
  linarith

end

/-! ### Closed non-vacuous witnesses -/

private def trivialPlainPOPRF : PlainPOPRFScheme Unit ℕ (List Bool × List Bool) (List Bool) ℕ where
  gen _ := pure ()
  keygen _ _ := pure 0
  pubKey _ _ _ := []
  serverEval _ _ k info x := pure (k + info.length + x.length)
  blind _ _ info x := pure (x, (info, x))
  serverResp _ _ k info m := pure (k + info.length + m.length)
  finalize _ _ _ _ r := pure (some r)

private example :
    ¬ Realizes trivialPlainPOPRF.toProtocol (fpoprf trivialPlainPOPRF.gen (fun _ => 1)) :=
  not_realizes_fpoprf_of_perfectlyCorrect (pB := 0) (pF := 0)
    (fun κ _ _ _ => (Polynomial.eval_zero (R := ℕ) (x := κ)).symm ▸ .pure _ 0)
    (fun κ _ _ _ _ => (Polynomial.eval_zero (R := ℕ) (x := κ)).symm ▸ .pure _ 0)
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
clears the response and pending slots, and repeated `publishPK` is a no-op once `pk` is set. -/
private example (κ : ℕ) (z : List Bool) :
    (exec trivialPlainPOPRF.toProtocol (dummyAdversary 2 _ _) ∅
      (twoSessionPOPRFEnv [] [true] [false, true]) κ z).eval = PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [twoSessionPOPRFEnv, honestPOPRFEnv, exec_dummyAdversary, Machine.run, Machine.link,
    PlainPOPRFScheme.toProtocol, trivialPlainPOPRF, corruptRouter, routeNet, Finset.notMem_empty,
    not_false_eq_true, ↓reduceIte, h10, StateT.run, bind_pure_comp, List.count_cons_self,
    List.count_nil, Option.isNone_none, Option.isSome_some, Option.map_some, true_or, zero_add,
    Nat.lt_add_one, false_or, and_self, true_and, and_true, List.length_cons, List.length_nil,
    Option.some.injEq, Option.some_ne_none, decide_true, Bool.and_self]

private def singleInputPOPRF : PlainPOPRFScheme Unit Unit (List Bool) Unit Bool where
  gen _ := pure ()
  keygen _ _ := pure ()
  pubKey _ _ _ := []
  serverEval _ _ _ _ _ := pure 1
  blind _ _ _ x := pure ((), x)
  serverResp _ _ _ _ _ := pure true
  finalize _ _ _ x _ := pure (if x = [false] then some 1 else none)

private example (κ : ℕ) (info : List Bool) :
    ∑ x ∈ ({[false], [true]} : Finset (List Bool)), singleInputPOPRF.correctProb κ info x = 1 := by
  have hne : ([false] : List Bool) ≠ [true] := by decide
  rw [Finset.sum_pair hne]
  simp [PlainPOPRFScheme.correctProb, PlainPOPRFScheme.correctGame, singleInputPOPRF,
    Game.succProbability_pure_true, Game.succProbability_pure_false]

end Cslib.Crypto.Protocols.UC.POPRF
