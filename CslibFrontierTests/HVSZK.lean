/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (subsystem tests for HVSZK and general-arity Statistical Difference)

import CslibFrontier.Computability.Complexity.Classes.BPP.Countable
import CslibFrontier.Computability.Complexity.Classes.IP.PSPACE
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.HVSZK
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subsystem tests for `HVSZK` and general-arity `StatisticalDifference`

External `module`-mode boundary, non-vacuity, and falsifiability checks (without `import all`) for:

* `BooleanSampler.pad`, `GeneralSDInstance`, and `GeneralStatisticalDifference` on `0`-input,
  `0`-output, mismatched-input, mismatched-output (sentinel-padding necessity), equal, disjoint,
  and off-promise (gap-interior) circuits, plus raw-word polarization.
* `partialDecoderBooleanSampler`, `partialDecoderGeneralSDInstance`, and `partialDecoderSDInstance`
  rejecting malformed words (empty, truncated framing, wrong gate arity, out-of-bounds gate wire,
  wrong output count, out-of-bounds output wire) and inverting canonical encodings.
* `VerifierView` encoding compatibility with `Interaction.encHistory`, chronological ordering of
  `ExplicitCoinVerifier.view` across two rounds, concrete quantitative protocol bounds on
  `StatisticalDifference`, and unconditional falsifiability of `HasHonestVerifierSimulation` (for
  1-bit replies of a language outside `BPP` recorded only in the transcript history, even when the
  verifier always accepts) and of `HVSZK`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HVSZK

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete samplers -/

private def emptySampler (n : ℕ) : BooleanSampler :=
  ⟨n, 0, Circuit.wiring signature Fin.elim0⟩

private def constSampler (n : ℕ) (b : Bool) : BooleanSampler :=
  ⟨n, 1, Circuit.oneGate (Op.const b) Fin.elim0⟩

private def idSampler : BooleanSampler :=
  ⟨1, 1, Circuit.id signature 1⟩

private def binOpSampler (op : Op) (h : signature.Arity op = 2) : BooleanSampler :=
  ⟨2, 1, Circuit.oneGate op (fun i => Fin.cast h i)⟩

private theorem outputDist_const (n : ℕ) (b : Bool) :
    (Circuit.oneGate (σ := signature) (n := n) (Op.const b) Fin.elim0).outputDist interpretation =
      PMF.pure (fun _ : Fin 1 => b) := by
  rw [Circuit.outputDist, show (Circuit.oneGate (σ := signature) (n := n)
    (Op.const b) Fin.elim0).eval interpretation =
    Function.const _ (fun _ : Fin 1 => b) from funext fun _ => funext fun _ => rfl, PMF.map_const]

private theorem dist_constFalse_of_card {n k : ℕ} (C : Circuit signature n 1)
    (hc : (Finset.univ.filter fun r : BitString n =>
      C.eval interpretation r = fun _ => false).card = k) :
    (GeneralSDInstance.mk (constSampler 0 false) ⟨n, 1, C⟩).distance = 1 - (k : ℝ) / 2 ^ n := by
  rw [constSampler, GeneralSDInstance.distance_mk_same_outputs, outputDist_const,
    Probability.PMF.dist_pure_left, Circuit.outputDist,
    Probability.PMF.map_apply_eq_toOuterMeasure,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, hc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

/-! ### Boundary dimensions, padding, and promise separation -/

-- Zero-input, zero-output pair and mismatched-input zero-output pair both have distance 0.
example :
    let z00 : GeneralSDInstance := ⟨emptySampler 0, emptySampler 0⟩
    let z02 : GeneralSDInstance := ⟨emptySampler 0, emptySampler 2⟩
    z00.distance = 0 ∧ z00.pad.inputs = 0 ∧ z00.pad.outputs = 1 ∧ z00.pad.distance = 0 ∧
      z02.distance = 0 ∧ z02.pad.inputs = 2 ∧ z02.pad.outputs = 1 ∧ z02.pad.distance = 0 ∧
      z00 ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).no ∧
      z00 ∉ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes := by
  have hz (n : ℕ) : (GeneralSDInstance.mk (emptySampler 0) (emptySampler n)).distance = 0 := by
    rw [emptySampler, emptySampler, GeneralSDInstance.distance_mk_same_outputs]
    have hsub (p : PMF (BitString 0)) : p = PMF.pure Fin.elim0 := by
      ext x
      rw [Subsingleton.elim x Fin.elim0, PMF.pure_apply_self, ← p.tsum_coe, tsum_fintype,
        Fintype.sum_unique]
      rfl
    exact (congrArg₂ dist (hsub _) (hsub _)).trans (dist_self _)
  refine ⟨hz 0, by simp [emptySampler], by simp [emptySampler],
    (GeneralSDInstance.distance_pad _).trans (hz 0),
    hz 2, by simp [emptySampler], by simp [emptySampler],
    (GeneralSDInstance.distance_pad _).trans (hz 2), ?_, ?_⟩
  · rw [mem_no_generalStatisticalDifference (by norm_num), hz 0]
    norm_num
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, hz 0]
    norm_num

-- Sentinel-padding necessity: `[]` (0 outputs) vs `[false]` (1 output) stays at distance 1,
-- and padded evaluations explicitly emit `[true, false]` vs `[false, true]`.
example :
    let mm : GeneralSDInstance := ⟨emptySampler 0, constSampler 0 false⟩
    mm.distance = 1 ∧ mm.pad.distance = 1 ∧ mm.pad.inputs = 0 ∧ mm.pad.outputs = 2 ∧
      mm ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes ∧
      List.ofFn (((emptySampler 0).pad (N := 0) (M := 1) (by decide) (by decide)).eval
        interpretation Fin.elim0) = [true, false] ∧
      List.ofFn (((constSampler 0 false).pad (N := 0) (M := 1) (by decide) (by decide)).eval
        interpretation Fin.elim0) = [false, true] := by
  have h1 : (GeneralSDInstance.mk (emptySampler 0) (constSampler 0 false)).distance = 1 :=
    GeneralSDInstance.distance_eq_one_of_outputs_ne (by decide)
  refine ⟨h1, (GeneralSDInstance.distance_pad _).trans h1,
    by simp [emptySampler, constSampler], by simp [emptySampler, constSampler], ?_, ?_, ?_⟩
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, h1]
    norm_num
  · rw [BooleanSampler.eval_pad]
    decide
  · rw [BooleanSampler.eval_pad]
    decide

-- Equal vs disjoint constant circuits, plus mismatched-input `AND` (1/4, NO), `id` (1/2, gap),
-- and `OR` (3/4, YES).
example :
    let eqC : GeneralSDInstance := ⟨constSampler 0 false, constSampler 2 false⟩
    let neC : GeneralSDInstance := ⟨constSampler 0 false, constSampler 0 true⟩
    let andC : GeneralSDInstance := ⟨constSampler 0 false, binOpSampler .and rfl⟩
    let idC : GeneralSDInstance := ⟨constSampler 0 false, idSampler⟩
    let orC : GeneralSDInstance := ⟨constSampler 0 false, binOpSampler .or rfl⟩
    eqC.distance = 0 ∧ neC.distance = 1 ∧
      andC.distance = 1 / 4 ∧ idC.distance = 1 / 2 ∧ orC.distance = 3 / 4 ∧
      andC ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).no ∧
      idC ∉ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes ∧
      idC ∉ (GeneralStatisticalDifference (2 / 3) (1 / 3)).no ∧
      orC ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes := by
  have heq : (GeneralSDInstance.mk (constSampler 0 false) (constSampler 2 false)).distance = 0 := by
    rw [constSampler, constSampler, GeneralSDInstance.distance_mk_same_outputs,
      outputDist_const, outputDist_const, dist_self]
  have hne : (GeneralSDInstance.mk (constSampler 0 false) (constSampler 0 true)).distance = 1 := by
    rw [show constSampler 0 true = ⟨0, 1, Circuit.oneGate (Op.const true) Fin.elim0⟩ from rfl,
      dist_constFalse_of_card _ (k := 0) (by decide)]
    norm_num
  have hand : (GeneralSDInstance.mk (constSampler 0 false) (binOpSampler .and rfl)).distance =
      1 / 4 := by
    rw [binOpSampler, dist_constFalse_of_card _ (k := 3) (by decide)]
    norm_num
  have hid : (GeneralSDInstance.mk (constSampler 0 false) idSampler).distance = 1 / 2 := by
    rw [idSampler, dist_constFalse_of_card _ (k := 1) (by decide)]
    norm_num
  have hor : (GeneralSDInstance.mk (constSampler 0 false) (binOpSampler .or rfl)).distance =
      3 / 4 := by
    rw [binOpSampler, dist_constFalse_of_card _ (k := 1) (by decide)]
    norm_num
  refine ⟨heq, hne, hand, hid, hor, ?_, ?_, ?_, ?_⟩
  · rw [mem_no_generalStatisticalDifference (by norm_num), hand]
    norm_num
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, hid]
    norm_num
  · rw [mem_no_generalStatisticalDifference (by norm_num), hid]
    norm_num
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, hor]
    norm_num

/-! ### Malformed-encoding rejection and raw-word polarization -/

private theorem decode_sampler_none_of_bad_code (n m : ℕ) (c : List (Op × List ℕ) × List ℕ)
    (hbad : Circuit.ofCode (σ := signature) n m c = none) :
    partialDecoderBooleanSampler.decode
      (encProd encUnary (encProd encUnary encCode) (n, m, c)) = none := by
  rw [partialDecoderBooleanSampler.decode_eq_none_iff]
  rintro ⟨s, hs⟩
  rw [encBooleanSampler_apply, encBooleanSamplerFields] at hs
  have hinj := (encProd encUnary (encProd encUnary encCode)).injective
    (show encProd encUnary (encProd encUnary encCode) (s.inputs, s.outputs, s.circuit.code) =
      encProd encUnary (encProd encUnary encCode) (n, m, c) from hs)
  rcases s with ⟨ns, ms, C⟩
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl, hc⟩ := hinj
  rw [← hc, Circuit.ofCode_code] at hbad
  cases hbad

private theorem decode_sd_none_of_bad_left (n m : ℕ) (c₀ c₁ : List (Op × List ℕ) × List ℕ)
    (hbad : Circuit.ofCode (σ := signature) n m c₀ = none) :
    partialDecoderSDInstance.decode
      (encProd (encProd encUnary encUnary) (encProd encCode encCode)
        ((n, m), (c₀, c₁))) = none := by
  rw [partialDecoderSDInstance.decode_eq_none_iff]
  rintro ⟨⟨ns, ms, C₀, C₁⟩, hs⟩
  rw [encSDInstance_apply] at hs
  have hinj := (encProd (encProd encUnary encUnary) (encProd encCode encCode)).injective hs
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl⟩, hc₀, -⟩ := hinj
  rw [← hc₀, Circuit.ofCode_code] at hbad
  cases hbad

private theorem decode_none_of_short {α : Type} {enc : α ↪ List Bool} (d : PartialDecoder enc)
    {w : List Bool} {k : ℕ} (hk : ∀ x, k ≤ (enc x).length) (hw : w.length < k) :
    d.decode w = none :=
  (d.decode_eq_none_iff w).mpr fun ⟨x, hx⟩ => Nat.not_le_of_lt hw (hx ▸ hk x)

-- Empty and truncated words, wrong gate arity, out-of-bounds gate wire, wrong output count, and
-- out-of-bounds output wire are all rejected (including inside a `GeneralSDInstance` pair);
-- canonical `GeneralSDInstance` and `SDInstance` words round-trip.
example :
    let raw (n m : ℕ) (c : List (Op × List ℕ) × List ℕ) :=
      encProd encUnary (encProd encUnary encCode) (n, m, c)
    let valid : GeneralSDInstance := ⟨emptySampler 0, constSampler 0 false⟩
    let validSD : SDInstance :=
      ⟨0, 0, Circuit.wiring signature Fin.elim0, Circuit.wiring signature Fin.elim0⟩
    partialDecoderGeneralSDInstance.decode [] = none ∧
      partialDecoderGeneralSDInstance.decode [true] = none ∧
      partialDecoderSDInstance.decode [] = none ∧
      partialDecoderBooleanSampler.decode (raw 0 0 ([(.not, [])], [])) = none ∧
      partialDecoderBooleanSampler.decode (raw 0 0 ([(.not, [0])], [])) = none ∧
      partialDecoderBooleanSampler.decode (raw 0 1 ([], [])) = none ∧
      partialDecoderBooleanSampler.decode (raw 0 1 ([], [0])) = none ∧
      partialDecoderGeneralSDInstance.decode
        (encProd encBits encBooleanSampler (raw 0 1 ([], [0]), emptySampler 0)) = none ∧
      partialDecoderSDInstance.decode
        (encProd (encProd encUnary encUnary) (encProd encCode encCode)
          ((0, 1), (([], [0]), ([], [])))) = none ∧
      partialDecoderGeneralSDInstance.decode (encGeneralSDInstance valid) = some valid ∧
      partialDecoderSDInstance.decode (encSDInstance validSD) = some validSD := by
  have hlenG (x : GeneralSDInstance) : 2 ≤ (encGeneralSDInstance x).length := by
    rw [encGeneralSDInstance_apply, encGeneralSDInstanceFields, length_encProd,
      encBooleanSampler_apply, encBooleanSamplerFields, length_encProd]
    omega
  have hlenS (x : SDInstance) : 1 ≤ (encSDInstance x).length := by
    rw [encSDInstance_apply, length_encProd]
    omega
  have hbadG : partialDecoderGeneralSDInstance.decode
      (encProd encBits encBooleanSampler
        (encProd encUnary (encProd encUnary encCode) (0, 1, ([], [0])), emptySampler 0)) =
      none := by
    rw [partialDecoderGeneralSDInstance.decode_eq_none_iff]
    rintro ⟨x, hx⟩
    have hl := congrArg Prod.fst ((encProd encBits encBooleanSampler).injective
      (show encProd encBits encBooleanSampler (encBooleanSampler x.left, x.right) = _ from hx))
    exact ((partialDecoderBooleanSampler.decode_eq_none_iff _).mp
      (decode_sampler_none_of_bad_code 0 1 _ (by decide))) ⟨x.left, hl⟩
  exact ⟨decode_none_of_short _ hlenG (by decide),
    decode_none_of_short _ hlenG (by decide),
    decode_none_of_short _ hlenS (by decide),
    decode_sampler_none_of_bad_code 0 0 _ (by decide),
    decode_sampler_none_of_bad_code 0 0 _ (by decide),
    decode_sampler_none_of_bad_code 0 1 _ (by decide),
    decode_sampler_none_of_bad_code 0 1 _ (by decide),
    hbadG,
    decode_sd_none_of_bad_left 0 1 _ _ (by decide),
    partialDecoderGeneralSDInstance.decode_enc _,
    partialDecoderSDInstance.decode_enc _⟩

-- Raw-word polarization rejects malformed `[]` and separates mismatched-output and 0-output pairs
-- to error strictly below `1 / 2`.
example :
    ∃ f : List Bool → Option SDInstance,
      ComputableInPolyTime f encBits (encSilentOption encSDInstance) ∧
      f [] = none ∧
      (∃ y, f (encGeneralSDInstance ⟨emptySampler 0, constSampler 0 false⟩) = some y ∧
        3 / 4 ≤ y.distance) ∧
      (∃ y, f (encGeneralSDInstance ⟨emptySampler 0, emptySampler 0⟩) = some y ∧
        y.distance ≤ 1 / 4) := by
  obtain ⟨f, hf, hnone, hval⟩ :=
    GeneralSDInstance.exists_computableInPolyTime_polarizeWord (α := 2 / 3) (β := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlen (x : GeneralSDInstance) : 1 ≤ (encGeneralSDInstance x).length := by
    rw [encGeneralSDInstance_apply, encGeneralSDInstanceFields, length_encProd]
    omega
  have hpow (x : GeneralSDInstance) :
      (1 / 2 : ℝ) ^ ((encGeneralSDInstance x).length + 1) ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_le_succ (hlen x))).trans (by norm_num)
  obtain ⟨y₁, hy₁, hy₁yes, -⟩ := hval ⟨emptySampler 0, constSampler 0 false⟩
  obtain ⟨y₀, hy₀, -, hy₀no⟩ := hval ⟨emptySampler 0, emptySampler 0⟩
  have hd₁ : (GeneralSDInstance.mk (emptySampler 0) (constSampler 0 false)).distance = 1 :=
    GeneralSDInstance.distance_eq_one_of_outputs_ne (by decide)
  have hd₀ : (GeneralSDInstance.mk (emptySampler 0) (emptySampler 0)).distance = 0 := by
    rw [emptySampler, GeneralSDInstance.distance_mk_same_outputs, dist_self]
  refine ⟨f, hf, (hnone []).mpr fun x hx => Nat.not_succ_le_zero 0 (by simpa [hx] using hlen x),
    ⟨y₁, hy₁, ?_⟩, ⟨y₀, hy₀, ?_⟩⟩
  · linarith [hy₁yes (by linarith), hpow ⟨emptySampler 0, constSampler 0 false⟩]
  · linarith [hy₀no (by linarith), hpow ⟨emptySampler 0, emptySampler 0⟩]

/-! ### `HVSZK` view ordering, encoding, quantitative witness, and falsifiability -/

-- `encVerifierView` agrees with `Interaction.encHistory` on the history field and separates views.
example (v : VerifierView) :
    encVerifierView v =
      encProd encBits (encProd Interaction.encHistory encBool) (v.coins, v.history, v.accepted) ∧
    encVerifierView ⟨[], [([false], [true])], true⟩ ≠
      encVerifierView ⟨[], [([true], [false])], true⟩ :=
  ⟨encVerifierView_apply v, fun h => by
    have := encVerifierView.injective h
    cases this⟩

private theorem run_withTranscript_take1 (f : Unit × List Bool → List Bool) (m : List Bool)
    (tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)) :
    (OracleComp.interpret (OracleComp.withTranscript (Prover.stateless f).respond)
      (List.take 1 <$> OracleComp.query ((), m))).run ((Prover.stateless f).init, tr) =
      PMF.pure (α := List Bool × (Prover.stateless f).State ×
          OracleComp.Transcript (fun _ : Unit × List Bool => List Bool))
        ((f ((), m)).take 1, (Prover.stateless f).init, ⟨((), m), f ((), m)⟩ :: tr) := by
  simp only [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
  change PMF.map _ ((OracleComp.withTranscript (Prover.stateless f).respond
    ((), m)).run ((Prover.stateless f).init, tr)) = _
  simp [OracleComp.withTranscript, Prover.stateless, StateT.run]

-- Chronological ordering check: a two-round verifier asking `[false]` then `[true]` logs
-- `[([false], [true]), ([true], [false])]`, not the reverse.
example :
    ∃ V : ExplicitCoinVerifier encBits,
      V.view [] (Prover.stateless fun q => [!(q.2.headD false)]) =
        PMF.pure ⟨[], [([false], [true]), ([true], [false])], true⟩ := by
  let prog : List Bool × List Bool → WordQueryComp Unit Bool := fun _ => do
    let r₁ ← List.take 1 <$> OracleComp.query ((), [false])
    let r₂ ← List.take 1 <$> OracleComp.query ((), [true])
    pure (decide (r₁ = [true]) && decide (r₂ = [false]))
  have hprog : IsOraclePolyTimeOn (encProd encBits encBits) encBool prog := by
    apply IsOraclePPTOn.isOraclePolyTimeOn
    have hq₁ := IsOraclePPTOn.query_take (Operation := Unit) (input := encProd encBits encBits) ()
      (.const [false]) (.const 1)
    have hq₂ := IsOraclePPTOn.query_take (Operation := Unit)
      (input := encProd (encProd encBits encBits) encBits) () (.const [true]) (.const 1)
    have hr₁ := (ComputableInPolyTime.snd (encProd encBits encBits) encBits).comp
      (ComputableInPolyTime.fst (encProd (encProd encBits encBits) encBits) encBits)
    have hr₂ := ComputableInPolyTime.snd (encProd (encProd encBits encBits) encBits) encBits
    have hfin := (hr₁.decide_eq' (.const [true])).bool_and' (hr₂.decide_eq' (.const [false]))
    simpa only [prog, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure, bind_pure_comp] using
      hq₁.bind_with (hq₂.map_with hfin)
  refine ⟨⟨0, prog, hprog⟩, ?_⟩
  rw [ExplicitCoinVerifier.view]
  dsimp only [prog]
  simp only [Polynomial.eval_zero, BitString.uniformList_zero, PMF.pure_bind]
  rw [OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
    run_withTranscript_take1, PMF.pure_bind]
  dsimp only
  rw [OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
    run_withTranscript_take1, PMF.pure_bind]
  dsimp only
  rw [OracleComp.interpret_pure, StateT.run_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_map]
  rfl

-- External `module`-mode witnesses for `SD ∈ PromiseHVSZK` (including `(1, 0)` and general-arity)
-- and concrete quantitative error `< 1` on `far` and `near`.
example :
    StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseHVSZK encSDInstance ∧
      StatisticalDifference 1 0 ∈ PromiseHVSZK encSDInstance ∧
      GeneralStatisticalDifference (2 / 3) (1 / 3) ∈ PromiseHVSZK encGeneralSDInstance ∧
      {w : List Bool | w.take 1 = [true]} ∈ HVSZK encBits := by
  refine ⟨statisticalDifference_mem_PromiseHVSZK,
    statisticalDifference_mem_PromiseHVSZK_of_lt_sq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    generalStatisticalDifference_mem_PromiseHVSZK
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    BPP_subset_HVSZK encBits (P_subset_BPP ⟨fun w => decide (w.take 1 = [true]),
      by polytime, fun _ => by simp⟩)⟩

-- Quantitative protocol witness on a valid YES instance (`far`) and NO instance (`near`).
example :
    let far : SDInstance := ⟨0, 1, Circuit.oneGate (Op.const false) Fin.elim0,
      Circuit.oneGate (Op.const true) Fin.elim0⟩
    let near : SDInstance := ⟨0, 0, Circuit.wiring signature Fin.elim0,
      Circuit.wiring signature Fin.elim0⟩
    ∃ (V : ExplicitCoinVerifier encSDInstance) (P : SDInstance → Prover Unit)
      (S : SDInstance → ProbComp VerifierView),
      IsPPTOn encSDInstance encVerifierView S ∧
      (15 / 16 : ℝ≥0∞) ≤ acceptProb (V.toIP far) (P far) ∧
      acceptProb (V.toIP near) (Prover.const [true]) ≤ 1 / 3 ∧
      CloseTo (ProbComp.eval (S far)) (V.view far (P far)) (1 / 16) := by
  obtain ⟨V, P, S, hS, hc, hs, hsim⟩ :=
    exists_hvszkProtocol_of_mem_PromiseReducibleToSD
      (PromiseProblem.PolyTimeReducible.refl encSDInstance (StatisticalDifference (2 / 3) (1 / 3)))
  let far : SDInstance := ⟨0, 1, Circuit.oneGate (Op.const false) Fin.elim0,
    Circuit.oneGate (Op.const true) Fin.elim0⟩
  let near : SDInstance := ⟨0, 0, Circuit.wiring signature Fin.elim0,
    Circuit.wiring signature Fin.elim0⟩
  have hfar : far ∈ (StatisticalDifference (2 / 3) (1 / 3)).yes := by
    rw [mem_yes_statisticalDifference, SDInstance.distance, outputDist_const, outputDist_const,
      Probability.PMF.dist_pure_left,
      PMF.pure_apply_of_ne _ _ (fun h => Bool.false_ne_true (congrFun h 0))]
    norm_num
  have hnear : near ∈ (StatisticalDifference (2 / 3) (1 / 3)).no := by
    rw [mem_no_statisticalDifference (by norm_num), SDInstance.distance, dist_self]
    norm_num
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by
    ennreal_to_real
    norm_num
  have hpow : (1 / 2 : ℝ≥0∞) ^ ((encSDInstance far).length + 4) ≤ 1 / 16 := by
    refine (pow_le_pow_of_le_one zero_le hhalf (Nat.le_add_left 4 _)).trans ?_
    ennreal_to_real
    norm_num
  refine ⟨V, P, S, hS, le_trans ?_ (hc far hfar), hs near hnear _, (hsim far hfar).mono hpow⟩
  refine le_trans ?_ (tsub_le_tsub_left hpow 1)
  ennreal_to_real
  norm_num

/-- One-query verifier that sends `[]`, reads one reply bit, ignores it, and always accepts. -/
private noncomputable def ignoreReplyVerifier : ExplicitCoinVerifier encBits where
  coinLength := 0
  run _ := (fun _ => true) <$> (List.take 1 <$> OracleComp.query ((), []))
  isOraclePolyTimeOn_run := by
    apply IsOraclePPTOn.isOraclePolyTimeOn
    have hq := IsOraclePPTOn.query_take (Operation := Unit) (input := encProd encBits encBits) ()
      (.const []) (.const 1)
    simpa only [OracleComp.interpret_map, OracleComp.interpret_query] using
      hq.map (ComputableInPolyTime.const true)

-- Falsifiability of `HasHonestVerifierSimulation` for 1-bit-reply provers: even when `V` always
-- accepts and ignores the reply, a prover leaking membership in `L ∉ BPP encBits` into the
-- transcript history cannot be simulated in strict PPT.
example :
    ∃ (V : ExplicitCoinVerifier encBits) (P : List Bool → Prover Unit),
      (∀ w, acceptProb (V.toIP w) (P w) = 1) ∧
      ¬ HasHonestVerifierSimulation encBits Set.univ V P := by
  classical
  obtain ⟨L, hL⟩ := exists_not_mem_BPP
  let P : List Bool → Prover Unit := fun w => Prover.const [decide (w ∈ L)]
  refine ⟨ignoreReplyVerifier, P, fun w => by
      simp [acceptProb, ExplicitCoinVerifier.toIP, ignoreReplyVerifier, P, Prover.const,
        Prover.stateless, Prover.run_bind, Prover.run_map, StateT.run],
    fun ⟨S, error, hS, hneg, hsim⟩ => hL ?_⟩
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hneg.eventually_le_inv_polynomial (p := fun _ => 3) (by fun_prop) fun _ => by decide)
  have hfin : {w : List Bool | w.length < n₀ ∧ w ∈ L}.Finite :=
    (List.finite_length_lt Bool n₀).subset fun _ h => h.1
  let shortList : List (List Bool) := hfin.toFinset.toList
  let readBit : VerifierView → Bool := fun v => decide (v.history = [([], [true])])
  let M : List Bool → ProbComp Bool := fun w =>
    (fun v => if decide (w.length < n₀) then decide (w ∈ shortList) else readBit v) <$> S w
  have hM : IsPPTOn encBits encBool M := hS.map_with (by
    have hread : ComputableInPolyTime (fun p : List Bool × VerifierView => readBit p.2)
        (encProd encBits encVerifierView) encBool :=
      (encVerifierView_history_polyTime (.snd _ _)).decide_eq' (.const [([], [true])])
    polytime)
  have hbound (w : List Bool) (b : Bool) (hb : decide (w ∈ L) = b) :
      (2 / 3 : ℝ) ≤ (ProbComp.eval (M w) b).toReal := by
    by_cases hlt : w.length < n₀
    · have hmem : decide (w ∈ shortList) = b := by
        rw [← hb]
        simp [shortList, hlt]
      rw [show M w = Function.const _ b <$> S w by simp [M, hlt, hmem, Function.const_def],
        ProbComp.eval_map, PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]
      norm_num
    · have hview : (ignoreReplyVerifier.view w (P w)).map readBit = PMF.pure b := by
        dsimp only [P, Prover.const]
        rw [← hb, ExplicitCoinVerifier.view]
        dsimp only [ignoreReplyVerifier]
        simp only [Polynomial.eval_zero, BitString.uniformList_zero, PMF.pure_bind]
        rw [OracleComp.interpret_map, StateT.run_map, run_withTranscript_take1]
        change (PMF.map _ (PMF.map _ (PMF.pure _))).map readBit = _
        simp [readBit]
      have hcl := ((hsim w trivial).map readBit).symm {b}
      rw [hview, ← ProbComp.eval_map, ← show M w = readBit <$> S w by simp [M, hlt],
        PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
        PMF.pure_apply_self] at hcl
      have herr : (error w.length : ℝ) ≤ 1 / 3 := by simpa using hn₀ w.length (Nat.le_of_not_lt hlt)
      simp only [coe_encBits, id_eq] at hcl
      ennreal_to_real at hcl
      linarith
  refine mem_PromiseBPP_iff_exists_isPPTOn.mpr
    ⟨M, hM, fun w hw => hbound w true (decide_eq_true hw), fun w hw => ?_⟩
  simpa [ProbComp.eval_map, PMF.map_apply, tsum_bool] using hbound w false (decide_eq_false hw)

-- Unconditional falsifiability of `HVSZK`: some bit-string language lies outside `HVSZK encBits`.
example : ∃ L : Set (List Bool), L ∉ HVSZK encBits := by
  have hsub : HVSZK encBits ⊆ {A : Set (List Bool) | IsDecidable A encBits} := by
    intro A hA
    obtain ⟨f, ⟨t, s, -, hf⟩, hAf⟩ := IP_subset_PSPACE encBits (HVSZK_subset_IP encBits hA)
    exact isDecidable_iff.mpr ⟨f, hf.1.isComputable, hAf⟩
  by_contra h
  push Not at h
  have : Countable (Set.univ : Set (Set (List Bool))) :=
    ((countable_setOf_isDecidable encBits).mono fun A _ => hsub (h A)).to_subtype
  have : Countable (Set (List Bool)) := Countable.of_equiv _ (Equiv.Set.univ _)
  obtain ⟨e, he⟩ := exists_surjective_nat (Set (List Bool))
  obtain ⟨n, hn⟩ := he {w | w ∉ e w.length}
  have hmem : List.replicate n true ∈ ({w | w ∉ e w.length} : Set (List Bool)) ↔
      List.replicate n true ∉ e n := by simp
  rw [hn] at hmem
  exact iff_not_self hmem

end CslibFrontierTests.HVSZK
