/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime
import CslibFrontier.Crypto.Protocols.FAEST.Conversion
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontierTests.Crypto.AnonymousTokenTestSupport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for polynomial-time reduction witnesses in `AnonymousToken.ROBridgePolyTime`

Exercises `Cslib.Crypto.AnonymousToken` word-level VOLE-in-the-head ROM reductions, layout
encodings, total binary decoders, FS canonicalization, VOLE parameter negligibility boundaries,
the single-repetition `VOLEITHSoundnessError` bound (`accept_le_of_soundnessError`), and
conditional single-repetition transfer bounds via a `module` client with ordinary imports:
* layout checks (`rfl`) and decoder round-trips (`decode_enc`) for `encROMWordOp`,
  `wordLeafQueryDecoder`, `wordFSQueryDecoder`, `wordVOLEITHProofDecoder`,
  `wordROMTokenRequestDecoder`, `wordROMConservationQueryDecoder`,
  `wordROMConservationStmtDecoder`, `wordROMConservationWitnessDecoder`, and
  `wordROMConservationRequestDecoder`, plus downstream `fun_prop` resolution on `LeafQuery` fields;
* `finPow2Decoder` in-range round-trip and out-of-range clamping boundary, plus `normWordBits` and
  `canonicalizeFSQuery` idempotency / typed query preservation;
* positive and negative `Negligible` boundary checks on `Protocols.VOLE.voleithKSBound` (linear
  vs constant `comLen` and decaying vs constant `ε_rel`);
* direct check of `accept_le_of_soundnessError` bounding acceptance by `2 ^ d * ε` on every prover
  when a bit-string witness fails `Rel`;
* concrete `.leaf`, `.fs`, and `.sign` oracle-PPT adversaries with explicit channel query bounds
  exercising `isOraclePPT_extractedForgerWordOfROM`, `isOraclePPT_extractedAdversaryWordOfROM`,
  `romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError`, and
  `romUnextractedConservationWordGame_succProbability_le_negligible_add_of_soundnessError` with
  shared `AnonymousTokenTestSupport` (`wordMACCheckRel` at `ε_rel = 1 / 4`, yielding explicit
  `< 1` bounds `neg n + 1 / 2` and `neg n + 3 / 4`, plus honest completeness), the
  `ε_rel = 0` boundary (`rejectAllCheckRel`), and `ProbOracleComp.runWith_if_ext` /
  `runWith_map_state_of_budget`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenROBridgePolyTime

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Turing.MultiTapeTM CslibFrontierTests.Crypto.AnonymousTokenTestSupport
open scoped ENNReal NNReal

/-! ### 1. Word-level encodings, decoder round-trips, and clamping/normalization boundaries -/

private def sampleLeafQuery : LeafQuery 2 (List Bool) (List Bool) where
  seed := [true]
  iv := [true, false]
  index := ⟨3, by decide⟩

private def sampleFSQuery : WordFSQuery where
  stmt := [true, false, true]
  iv := [false, true]
  coms := [[true], [false, true]]
  dCorr := [true, true, false]
  preMsg := [false, false, true]

private def sampleProof : WordVOLEITHProof where
  iv := [true]
  coms := [[false], [true, false]]
  dCorr := [true, false]
  preMsg := [false, true]
  openKeys := [[true, true], [false]]

-- Exact operator and proof/tail layout encodings.
example : encROMWordOp .sign = encFinEnum (Fin 3) 0 := rfl
example : encROMWordOp .leaf = encFinEnum (Fin 3) 1 := rfl
example : encROMWordOp .fs = encFinEnum (Fin 3) 2 := rfl

example : encROMWordOp .sign ≠ encROMWordOp .leaf := by
  intro h
  have hinj := encROMWordOp.injective h
  cases hinj

example (p : List Bool × List Bool × List Bool) :
    encVOLECheckTail p = encProd encBits (encProd encBits encBits) p :=
  rfl

example :
    (wordLeafQueryDecoder 2).decode (encWordLeafQuery 2 sampleLeafQuery) = sampleLeafQuery :=
  (wordLeafQueryDecoder 2).decode_enc _

example :
    wordFSQueryDecoder.decode (encWordFSQuery sampleFSQuery) = sampleFSQuery :=
  wordFSQueryDecoder.decode_enc _

example :
    wordVOLEITHProofDecoder.decode (encWordVOLEITHProof sampleProof) = sampleProof :=
  wordVOLEITHProofDecoder.decode_enc _

-- Downstream `fun_prop` resolves `LeafQuery` projections against `encWordLeafQuery`.
example (d : ℕ) :
    ComputableInPolyTime (fun q : LeafQuery d (List Bool) (List Bool) => q.seed)
      (encWordLeafQuery d) encBits := by
  fun_prop

-- `finPow2Decoder d` round-trips in-range indices and clamps `w.length ≥ 2 ^ d` to `2 ^ d - 1`.
example :
    (finPow2Decoder 3).decode (encFinEnum (Fin (2 ^ 3)) ⟨5, by decide⟩) = ⟨5, by decide⟩ :=
  (finPow2Decoder 3).decode_enc _

example :
    (finPow2Decoder 3).decode (List.replicate 8 true) = ⟨7, by decide⟩ := by
  simp [finPow2Decoder]

example :
    (finPow2Decoder 3).decode (List.replicate 13 false) = ⟨7, by decide⟩ := by
  simp [finPow2Decoder]

-- `normWordBits` pads short lists with `false` and truncates long lists to exact width.
example : normWordBits 3 [true] = [true, false, false] := by decide
example : normWordBits 2 [true, false, true] = [true, false] := by decide
example : (normWordBits 4 [true, false]).length = 4 := length_normWordBits 4 [true, false]

-- `canonicalizeFSQuery` is idempotent under idempotent `normStmt` and preserves typed FS queries.
example :
    let normStmt : List Bool → List Bool := normWordBits 2
    let canon := canonicalizeFSQuery 1 2 2 normStmt sampleFSQuery
    canonicalizeFSQuery 1 2 2 normStmt canon = canon ∧
      canon.coms.length = 2 ^ 1 ∧ canon.dCorr.length = 2 := by
  decide

example (q : WordFSQuery) :
    wordFSQueryToTyped 2 3 4 wordPairDecoder.decode
        (canonicalizeFSQuery 2 3 4 (fun w => encWordPair (wordPairDecoder.decode w)) q) =
      wordFSQueryToTyped 2 3 4 wordPairDecoder.decode q :=
  wordFSQueryToTyped_canonicalize 2 3 4 wordPairDecoder q

-- Token and conservation ROM request/statement/witness decoder round-trips.
example :
    let req : WordROMTokenRequest :=
      { message := [true, false], target := [false, true], proof := sampleProof }
    wordROMTokenRequestDecoder.decode (encWordROMTokenRequest req) = req :=
  wordROMTokenRequestDecoder.decode_enc _

private def sampleConsIssueQ : ROMConservationQuery (List Bool) (List Bool) (List Bool) :=
  .issue ⟨[true], 7, [false, true]⟩

private def sampleConsSpendQ : ROMConservationQuery (List Bool) (List Bool) (List Bool) :=
  .spend ⟨[false], [true, true], 5, 2, [true, false]⟩

private def sampleConsSpendW : ROMConservationWitness (List Bool) (List Bool) (List Bool) :=
  .spend
    { oldCredit := 7, oldOpening := [true], oldRefund := 0, signature := [false, true],
      newNullifier := [true, false], newCredit := 2, newOpening := [false] }

example :
    wordROMConservationQueryDecoder.decode (encWordROMConservationQuery sampleConsIssueQ) =
      sampleConsIssueQ :=
  wordROMConservationQueryDecoder.decode_enc _

example :
    wordROMConservationQueryDecoder.decode (encWordROMConservationQuery sampleConsSpendQ) =
      sampleConsSpendQ :=
  wordROMConservationQueryDecoder.decode_enc _

example :
    let stmt : ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool) :=
      { publicKey := [true, false], query := sampleConsSpendQ }
    wordROMConservationStmtDecoder.decode (encWordROMConservationStmt stmt) = stmt :=
  wordROMConservationStmtDecoder.decode_enc _

example :
    let wit : ROMConservationWitness (List Bool) (List Bool) (List Bool) :=
      .issue { nullifier := [false, true], opening := [true, true] }
    wordROMConservationWitnessDecoder.decode (encWordROMConservationWitness wit) = wit :=
  wordROMConservationWitnessDecoder.decode_enc _

example :
    wordROMConservationWitnessDecoder.decode (encWordROMConservationWitness sampleConsSpendW) =
      sampleConsSpendW :=
  wordROMConservationWitnessDecoder.decode_enc _

example :
    let req : WordROMConservationRequest :=
      { query := sampleConsSpendQ, proof := sampleProof }
    wordROMConservationRequestDecoder.decode (encWordROMConservationRequest req) = req :=
  wordROMConservationRequestDecoder.decode_enc _

example :
    let req : WordROMConservationRequest :=
      { query := sampleConsIssueQ, proof := sampleProof }
    let wit : ROMConservationWitness (List Bool) (List Bool) (List Bool) :=
      .issue { nullifier := [true], opening := [false] }
    wordConsReqToExtracted req.query wit =
      Conservation.Request.issue
        { ctx := [true], amount := 7, commitment := [false, true],
          nullifier := [true], opening := [false] } :=
  rfl

/-! ### 2. VOLE parameter `Negligible` boundary cases -/

-- Positive case: linear commitment length `comLen n = n` with polynomially bounded queries and
-- exponentially small `ε_rel` yields a `Negligible` `voleithKSBound`.
example :
    Negligible fun n =>
      voleithKSBound 2 n ((n + 1) + (n + 1) * (2 ^ 2 - 1)) ((n + 1) + (n + 1))
        ((2 : ℝ≥0) ^ n)⁻¹ := by
  let q : ℕ → ℕ := fun n => n + 1
  let p : ℕ → ℕ := fun n => (q n + q n * (2 ^ 2 - 1)) *
    (q n + q n * (2 ^ 2 - 1) + 2 ^ 2 * (q n + q n))
  have hqPoly : PolynomiallyBounded q := by dsimp only [q]; fun_prop
  have hpPoly : PolynomiallyBounded p := by dsimp only [p]; fun_prop
  have h1 : Negligible fun n => (p n : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ :=
    negligible_inv_two_pow.polynomiallyBounded_mul hpPoly
  have h2 : Negligible fun n => ((q n + q n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ :=
    negligible_inv_two_pow.polynomiallyBounded_mul (hqPoly.add hqPoly)
  refine negligible_of_le (h1.add h2) fun n => ?_
  dsimp only [voleithKSBound, Pi.add_apply, p, q]
  rw [div_eq_mul_inv]
  refine le_of_eq ?_
  norm_num [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

-- Negative boundary 1: constant commitment length `comLen _ = 4` fails negligibility even with
-- `qBound = 1` and `ε_rel = 0`.
example :
    ¬ Negligible fun _ =>
      voleithKSBound 2 4 (1 + 1 * (2 ^ 2 - 1)) (1 + 1) 0 := by
  have hne : voleithKSBound 2 4 (1 + 1 * (2 ^ 2 - 1)) (1 + 1) 0 ≠ 0 := by
    unfold voleithKSBound
    norm_num
  exact not_negligible_const hne

-- Negative boundary 2: a constant non-zero VOLE soundness error `ε_rel = 1 / 8` (as arises for
-- any fixed challenge depth `d` with a non-empty accepting check relation on false statements)
-- prevents `voleithKSBound` from being `Negligible`.
example :
    ¬ Negligible fun n => voleithKSBound 2 n 1 1 ((1 : ℝ≥0) / 8) := by
  intro hneg
  have hle : ∀ n, ((1 : ℝ≥0) / 8) ≤ voleithKSBound 2 n 1 1 ((1 : ℝ≥0) / 8) := fun n => by
    unfold voleithKSBound
    have hnonneg : (0 : ℝ≥0) ≤ ((1 : ℝ≥0) * (1 + 2 ^ 2 * 1)) / 2 ^ n := by positivity
    simpa only [one_mul, Nat.cast_one, add_zero] using le_add_of_nonneg_left hnonneg
  have hconst : Negligible fun _ => (1 : ℝ≥0) / 8 := negligible_of_le hneg hle
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) / 8 ≠ 0) hconst

/-! ### 3. Concrete PPT adversaries and ROM bridge instantiations -/

private def idSigCap (_ : ℕ) (_ _ _ : List Bool) : ℕ := 16

private theorem computableInPolyTime_idSigCap :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => idSigCap p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTargetArgs encUnary :=
  ComputableInPolyTime.const 16

/-- Concrete `WordROMTokenAdversary` querying `.leaf`, `.fs`, and `.sign`. -/
private def toyROMTokenWordAdv : WordROMTokenAdversary := fun _ _ => do
  let leafArg := encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩
  let _ ← List.take 4 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (.leaf, leafArg)
  let fsArg := encWordFSQuery sampleFSQuery
  let _ ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (.fs, fsArg)
  let req : WordROMTokenRequest :=
    { message := [true], target := [false], proof := sampleProof }
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool)
      (.sign, encWordROMTokenRequest req)
  return ⟨⟨[false], [true]⟩, [false]⟩

private theorem isOraclePPT_toyROMTokenWordAdv :
    IsOraclePPT encWordToken toyROMTokenWordAdv := by
  let tokReq : WordROMTokenRequest :=
    { message := [true], target := [false], proof := sampleProof }
  have hret : ComputableInPolyTime
      (fun _ : List Bool =>
        (⟨⟨[false], [true]⟩, [false]⟩ : Token (List Bool) (List Bool) (List Bool)))
      encBits encWordToken :=
    ComputableInPolyTime.const _
  simpa only [toyROMTokenWordAdv, bind_pure_comp, bind_assoc] using
    ((isOraclePPTOn_constQuery ROMWordOp.leaf
        (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4).bind_with
      ((isOraclePPTOn_constQuery ROMWordOp.fs (encWordFSQuery sampleFSQuery) 2).bind_with
        ((isOraclePPTOn_constQuery ROMWordOp.sign
            (encWordROMTokenRequest tokReq) 16).map hret))).isOraclePPT

private theorem isCostBounded_toyROMTokenWordAdv (costOp : ROMWordOp) (n : ℕ) (inp : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost costOp))
      (toyROMTokenWordAdv n inp) 1 := by
  let leafArg := encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩
  let fsArg := encWordFSQuery sampleFSQuery
  let req : WordROMTokenRequest :=
    { message := [true], target := [false], proof := sampleProof }
  have hb :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost costOp))
        (toyROMTokenWordAdv n inp)
        (romWordOpCost costOp (.leaf, leafArg) +
          (romWordOpCost costOp (.fs, fsArg) +
            (romWordOpCost costOp (.sign, encWordROMTokenRequest req) + 0))) :=
    (isCostBounded_constQuery (romWordOpCost costOp) .leaf leafArg 4).bind fun _ =>
      (isCostBounded_constQuery (romWordOpCost costOp) .fs fsArg 2).bind fun _ =>
        (isCostBounded_constQuery (romWordOpCost costOp) .sign
          (encWordROMTokenRequest req) 16).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  refine hb.mono ?_
  cases costOp <;> decide

/-- Concrete `WordROMConservationAdversary` querying `.leaf`, `.fs`, `.issue`, and `.spend`. -/
private def toyROMConsWordAdv : WordROMConservationAdversary := fun _ _ => do
  let leafArg := encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩
  let _ ← List.take 4 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (.leaf, leafArg)
  let fsArg := encWordFSQuery sampleFSQuery
  let _ ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (.fs, fsArg)
  let issueReq : WordROMConservationRequest :=
    { query := sampleConsIssueQ, proof := sampleProof }
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool)
      (.sign, encWordROMConservationRequest issueReq)
  let spendReq : WordROMConservationRequest :=
    { query := sampleConsSpendQ, proof := sampleProof }
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool)
      (.sign, encWordROMConservationRequest spendReq)
  return [true]

private theorem isOraclePPT_toyROMConsWordAdv :
    IsOraclePPT encBits toyROMConsWordAdv := by
  let issueReq : WordROMConservationRequest :=
    { query := sampleConsIssueQ, proof := sampleProof }
  let spendReq : WordROMConservationRequest :=
    { query := sampleConsSpendQ, proof := sampleProof }
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const [true]
  simpa only [toyROMConsWordAdv, bind_pure_comp, bind_assoc] using
    ((isOraclePPTOn_constQuery ROMWordOp.leaf
        (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4).bind_with
      ((isOraclePPTOn_constQuery ROMWordOp.fs (encWordFSQuery sampleFSQuery) 2).bind_with
        ((isOraclePPTOn_constQuery ROMWordOp.sign
            (encWordROMConservationRequest issueReq) 16).bind_with
          ((isOraclePPTOn_constQuery ROMWordOp.sign
              (encWordROMConservationRequest spendReq) 16).map hret)))).isOraclePPT

private theorem isCostBounded_toyROMConsWordAdv (costOp : ROMWordOp) (n : ℕ) (inp : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost costOp))
      (toyROMConsWordAdv n inp) (if costOp = .sign then 2 else 1) := by
  let leafArg := encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩
  let fsArg := encWordFSQuery sampleFSQuery
  let issueReq : WordROMConservationRequest :=
    { query := sampleConsIssueQ, proof := sampleProof }
  let spendReq : WordROMConservationRequest :=
    { query := sampleConsSpendQ, proof := sampleProof }
  have hb :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost costOp))
        (toyROMConsWordAdv n inp)
        (romWordOpCost costOp (.leaf, leafArg) +
          (romWordOpCost costOp (.fs, fsArg) +
            (romWordOpCost costOp (.sign, encWordROMConservationRequest issueReq) +
              (romWordOpCost costOp (.sign, encWordROMConservationRequest spendReq) + 0)))) :=
    (isCostBounded_constQuery (romWordOpCost costOp) .leaf leafArg 4).bind fun _ =>
      (isCostBounded_constQuery (romWordOpCost costOp) .fs fsArg 2).bind fun _ =>
        (isCostBounded_constQuery (romWordOpCost costOp) .sign
          (encWordROMConservationRequest issueReq) 16).bind fun _ =>
            (isCostBounded_constQuery (romWordOpCost costOp) .sign
              (encWordROMConservationRequest spendReq) 16).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
  refine hb.mono ?_
  cases costOp <;> decide

-- Non-rejecting extraction certificates (`chalEmptyCheckRel` checks `chal = []`).
example :
    IsOraclePPT encWordToken
      (extractedForgerWordOfROM 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
        (fun _ w => w) (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w)
        chalEmptyCheckRel idSigCap toyROMTokenWordAdv) :=
  isOraclePPT_extractedForgerWordOfROM 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => (finPow2Decoder 2).decode w)
    ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
    chalEmptyCheckRel computableInPolyTime_chalEmptyCheckRelToken
    idSigCap computableInPolyTime_idSigCap isOraclePPT_toyROMTokenWordAdv

example :
    IsOraclePPT encBits
      (extractedAdversaryWordOfROM 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
        (fun _ w => w) (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w)
        chalEmptyCheckRel (fun _ _ => 16) toyROMConsWordAdv) :=
  isOraclePPT_extractedAdversaryWordOfROM 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
    (fun _ w => w) (fun _ w => w)
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
    (fun _ w => (finPow2Decoder 2).decode w)
    ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
    chalEmptyCheckRel computableInPolyTime_chalEmptyCheckRelCons
    (fun _ _ => 16) (ComputableInPolyTime.const 16)
    toyROMConsWordAdv isOraclePPT_toyROMConsWordAdv

-- Machine-checked single-repetition bound: `accept_le_of_soundnessError` bounds any check with
-- `VOLEITHSoundnessError` `ε` by `2 ^ d * ε` on every prover whenever any `y` fails `Rel`.
example (d rowLen : ℕ) {Stmt PreMsg Chal Wit : Type} [Fintype Chal] [Nonempty Chal]
    (decWit : BitString rowLen → Wit) (chalToIdx : Chal → Fin (2 ^ d))
    (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (ε : ℝ≥0) (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : PreMsg) (y : BitString rowLen) (hy : Rel stmt (decWit y) = false) :
    (PMF.uniformOfFintype Chal).toOuterMeasure
      {delta : Chal |
        checkRel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows (chalToIdx delta))).columns
          dCorr preMsg delta = true} ≤ (2 ^ d : ℝ≥0∞) * (ε : ℝ≥0∞) :=
  accept_le_of_soundnessError decWit chalToIdx Rel checkRel ε hSound stmt rows dCorr preMsg y hy

example (d rowLen : ℕ) {Stmt PreMsg Chal Wit : Type} [Fintype Chal] [Nonempty Chal]
    (decWit : BitString rowLen → Wit) (chalToIdx : Chal → Fin (2 ^ d))
    (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel 0)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : PreMsg) (y : BitString rowLen) (hy : Rel stmt (decWit y) = false) :
    (PMF.uniformOfFintype Chal).toOuterMeasure
      {delta : Chal |
        checkRel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows (chalToIdx delta))).columns
          dCorr preMsg delta = true} = 0 := by
  have hle := accept_le_of_soundnessError decWit chalToIdx Rel checkRel 0 hSound
    stmt rows dCorr preMsg y hy
  simpa using hle

/-! ### 4. Non-rejecting word MAC check compiler and unconditional-`ε_rel` instantiations -/

private def macTokenRel (n : ℕ) (ck stmtW w : List Bool) : Bool :=
  romTokenRel (wordPayloadTarget idHash n ck) ((Decoder.bits.pair Decoder.bits).decode stmtW) w

private theorem computableInPolyTime_macTokenRel :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool => macTokenRel p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encBits encBits)) encBool := by
  let E := encProd encParamInput (encProd encBits encBits)
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hstmt := (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hid.snd'.fst'
  have hw := hid.snd'.snd'
  have hpay : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        encWordPayload { message := ((Decoder.bits.pair Decoder.bits).decode p.2.1).1,
                         opening := p.2.2 }) E encBits := by
    have hp : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × List Bool =>
          ({ message := ((Decoder.bits.pair Decoder.bits).decode p.2.1).1,
             opening := p.2.2 } : Payload (List Bool) (List Bool)))
        E (encPayloadOf encBits) := by
      fun_prop
    exact ComputableInPolyTime.encoding_comp hp
  have htar : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        wordPayloadTarget idHash p.1.1 p.1.2
          ((Decoder.bits.pair Decoder.bits).decode p.2.1).1 p.2.2) E encBits := by
    simpa only [wordPayloadTarget, idHash] using hpay
  exact ComputableInPolyTime.decide_eq' htar hstmt.snd'

private def macConsRel (S : WordSignatureScheme) (n : ℕ) (ck stmtW w : List Bool) : Bool :=
  romConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
    (Conservation.pairScheme S Conservation.wordTag n)
    (wordROMConservationStmtDecoder.decode stmtW)
    (wordROMConservationWitnessDecoder.decode w)

private theorem computableInPolyTime_macConsRel (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool => macConsRel S p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encBits encBits)) encBool := by
  let E := encProd encParamInput (encProd encBits encBits)
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hstmt := wordROMConservationStmtDecoder.computableInPolyTime.comp hid.snd'.fst'
  have hwit := wordROMConservationWitnessDecoder.computableInPolyTime.comp hid.snd'.snd'
  have hqsum : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        romConservationQueryEquiv (wordROMConservationStmtDecoder.decode p.2.1).query)
      E (encSum encROMIssueStatement encROMSpendStatement) :=
    (ComputableInPolyTime.of_eq (f := romConservationQueryEquiv)
      (encOut := encSum encROMIssueStatement encROMSpendStatement) fun _ => rfl).comp
      (encWordROMConservationStmt_query_polyTime hstmt)
  have hwsum : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2))
      E (encSum encROMIssueWitness encROMSpendWitness) :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encOut := encSum encROMIssueWitness encROMSpendWitness) fun _ => rfl).comp hwit
  have hcom : ∀ {γ : Type} {eg : γ ↪ List Bool} {nf ctx op : γ → List Bool}
      (hnf : ComputableInPolyTime nf eg encBits) (hctx : ComputableInPolyTime ctx eg encBits)
      {crn : γ → ℕ} (hcrn : ComputableInPolyTime crn eg encNat)
      (hop : ComputableInPolyTime op eg encBits),
      ComputableInPolyTime
        (fun x => Conservation.encComInput ⟨nf x, ctx x, crn x, op x⟩) eg encBits := by
    intro γ eg nf ctx op hnf hctx crn hcrn hop
    exact ComputableInPolyTime.encoding_comp
      (Conservation.encComInput_mk_polyTime hnf hctx hcrn hop)
  let onIssue :
      ((ℕ × List Bool) × List Bool × List Bool) →
        ROMIssueStatement (List Bool) (List Bool) → Bool :=
    fun p q =>
      (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2)).elim
        (fun w => decide (Conservation.wordNoteCom idHash p.1.1 p.1.2 w.nullifier q.ctx
          q.amount w.opening = q.commitment))
        (fun _ => false)
  let onSpend :
      ((ℕ × List Bool) × List Bool × List Bool) →
        ROMSpendStatement (List Bool) (List Bool) (List Bool) → Bool :=
    fun p q =>
      (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2)).elim
        (fun _ => false)
        (fun w =>
          let pk := (wordROMConservationStmtDecoder.decode p.2.1).publicKey
          S.verify pk
              (Conservation.wordTag
                (Conservation.wordNoteCom idHash p.1.1 p.1.2 q.nullifier q.ctx
                  w.oldCredit w.oldOpening)
                w.oldRefund)
              w.signature &&
            decide (Conservation.wordNoteCom idHash p.1.1 p.1.2 w.newNullifier q.ctx
              w.newCredit w.newOpening = q.changeCommitment) &&
            decide (w.oldCredit + w.oldRefund = w.newCredit + q.debit))
  have hiss : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) ×
          ROMIssueStatement (List Bool) (List Bool) => onIssue p.1 p.2)
      (encProd E encROMIssueStatement) encBool := by
    have hp := ComputableInPolyTime.id' (encIn := encProd E encROMIssueStatement)
    have hwl := hwsum.comp hp.fst'
    refine ComputableInPolyTime.sumElimWithInput hwl ?_ (ComputableInPolyTime.const false)
    have h2 := ComputableInPolyTime.id'
      (encIn := encProd (encProd E encROMIssueStatement) encROMIssueWitness)
    have hnote : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List Bool × List Bool) ×
            ROMIssueStatement (List Bool) (List Bool)) ×
            ROMIssueWitness (List Bool) (List Bool) =>
          Conservation.wordNoteCom idHash x.1.1.1.1 x.1.1.1.2 x.2.nullifier x.1.2.ctx
            x.1.2.amount x.2.opening)
        (encProd (encProd E encROMIssueStatement) encROMIssueWitness) encBits := by
      have hsub := hcom
        (encROMIssueWitness_nullifier_polyTime h2.snd')
        (encROMIssueStatement_ctx_polyTime h2.fst'.snd')
        (encROMIssueStatement_amount_polyTime h2.fst'.snd')
        (encROMIssueWitness_opening_polyTime h2.snd')
      simpa only [Conservation.wordNoteCom, idHash] using hsub
    exact ComputableInPolyTime.decide_eq' hnote
      (encROMIssueStatement_commitment_polyTime h2.fst'.snd')
  have hspend : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) ×
          ROMSpendStatement (List Bool) (List Bool) (List Bool) => onSpend p.1 p.2)
      (encProd E encROMSpendStatement) encBool := by
    have hp := ComputableInPolyTime.id' (encIn := encProd E encROMSpendStatement)
    have hwr := hwsum.comp hp.fst'
    refine ComputableInPolyTime.sumElimWithInput hwr (ComputableInPolyTime.const false) ?_
    have h2 := ComputableInPolyTime.id'
      (encIn := encProd (encProd E encROMSpendStatement) encROMSpendWitness)
    have hpk := encWordROMConservationStmt_publicKey_polyTime (hstmt.comp h2.fst'.fst')
    have hcom1 : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List Bool × List Bool) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool)) ×
            ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
          Conservation.wordNoteCom idHash x.1.1.1.1 x.1.1.1.2 x.1.2.nullifier x.1.2.ctx
            x.2.oldCredit x.2.oldOpening)
        (encProd (encProd E encROMSpendStatement) encROMSpendWitness) encBits := by
      have hsub := hcom
        (encROMSpendStatement_nullifier_polyTime h2.fst'.snd')
        (encROMSpendStatement_ctx_polyTime h2.fst'.snd')
        (encROMSpendWitness_oldCredit_polyTime h2.snd')
        (encROMSpendWitness_oldOpening_polyTime h2.snd')
      simpa only [Conservation.wordNoteCom, idHash] using hsub
    have htag : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List Bool × List Bool) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool)) ×
            ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
          Conservation.wordTag
            (Conservation.wordNoteCom idHash x.1.1.1.1 x.1.1.1.2 x.1.2.nullifier x.1.2.ctx
              x.2.oldCredit x.2.oldOpening)
            x.2.oldRefund)
        (encProd (encProd E encROMSpendStatement) encROMSpendWitness) encBits :=
      ComputableInPolyTime.encoding_comp
        (hcom1.prod (encROMSpendWitness_oldRefund_polyTime h2.snd'))
    have hv := S.computableInPolyTime_verify_comp hpk htag
      (encROMSpendWitness_signature_polyTime h2.snd')
    have hcom2 : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List Bool × List Bool) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool)) ×
            ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
          Conservation.wordNoteCom idHash x.1.1.1.1 x.1.1.1.2 x.2.newNullifier x.1.2.ctx
            x.2.newCredit x.2.newOpening)
        (encProd (encProd E encROMSpendStatement) encROMSpendWitness) encBits := by
      have hsub := hcom
        (encROMSpendWitness_newNullifier_polyTime h2.snd')
        (encROMSpendStatement_ctx_polyTime h2.fst'.snd')
        (encROMSpendWitness_newCredit_polyTime h2.snd')
        (encROMSpendWitness_newOpening_polyTime h2.snd')
      simpa only [Conservation.wordNoteCom, idHash] using hsub
    have hc2 := ComputableInPolyTime.decide_eq' hcom2
      (encROMSpendStatement_changeCommitment_polyTime h2.fst'.snd')
    have hadd1 := ComputableInPolyTime.binary_add'
      (encROMSpendWitness_oldCredit_polyTime h2.snd')
      (encROMSpendWitness_oldRefund_polyTime h2.snd')
    have hadd2 := ComputableInPolyTime.binary_add'
      (encROMSpendWitness_newCredit_polyTime h2.snd')
      (encROMSpendStatement_debit_polyTime h2.fst'.snd')
    have hbal := ComputableInPolyTime.decide_eq' hadd1 hadd2
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hv.prod hc2)).prod hbal)
  refine (ComputableInPolyTime.sumElimWithInput (eg := E)
    (left := onIssue) (right := onSpend) hqsum hiss hspend).of_enc_eq fun p => ?_
  dsimp only [macConsRel, romConservationRel, Credit.target, Conservation.pairScheme,
    onIssue, onSpend]
  cases (wordROMConservationStmtDecoder.decode p.2.1).query <;>
    cases wordROMConservationWitnessDecoder.decode p.2.2 <;>
    simp [romConservationQueryEquiv, romConservationWitnessEquiv]

private def macConsWitnessWord : List Bool :=
  encWordROMConservationWitness (.issue ⟨[], []⟩)

private def macConsRowLen : ℕ :=
  macConsWitnessWord.length

-- Positive completeness sanity check: `wordMACCheckRel` accepts every challenge on honest Token
-- witnesses with `rowLen = 2` (unlike `rejectAllCheckRel`).
example (n : ℕ) (ck : List Bool) (rows : Fin (2 ^ 2) → BitString 2)
    (dCorr : BitString 2) :
    let u := (FAEST.convertExpandedRows 2 rows).u
    let v := (FAEST.convertExpandedRows 2 rows).columns
    let w := dCorr + u
    let op := encBitString 2 w
    let stmt : List Bool × List Bool := ([true], wordPayloadTarget idHash n ck [true] op)
    let preMsg := encProd (encProd encBits encBits) encBits
      ((encBitString 2 (v 0), encBitString 2 (v 1)), op)
    ∀ delta : BitString 2,
      wordVOLECheckRelBit 2 (fun _ => 2) (fun _ => 2) encWordPair
          (wordMACCheckRel (fun _ => 2) macTokenRel) n ck stmt
          (FAEST.convertExpandedRows 2
            (FAEST.verifierRows rows
              (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
          dCorr preMsg delta = true :=
  wordMACCheckRel_complete (fun _ => 2) (fun n u => encBitString 2 u)
    (fun n ck => romTokenRel (wordPayloadTarget idHash n ck)) macTokenRel
    (fun _ ck stmt u => by
      dsimp only [macTokenRel]
      rw [show (Decoder.bits.pair Decoder.bits).decode (encWordPair stmt) = stmt from
        (Decoder.bits.pair Decoder.bits).decode_enc stmt])
    n ck ([true], wordPayloadTarget idHash n ck [true]
      (encBitString 2 (dCorr + (FAEST.convertExpandedRows 2 rows).u)))
    rows dCorr (by simp [romTokenRel])

-- Positive completeness sanity check: `wordMACCheckRel` accepts every challenge on honest
-- Conservation issuance witnesses.
example (S : WordSignatureScheme) (n : ℕ) (ck : List Bool)
    (rows : Fin (2 ^ 2) → BitString macConsRowLen) :
    let u := (FAEST.convertExpandedRows 2 rows).u
    let v := (FAEST.convertExpandedRows 2 rows).columns
    let dCorr := BitString.ofList macConsRowLen macConsWitnessWord + u
    let stmt : ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨[], .issue ⟨[], 0, Conservation.wordNoteCom idHash n ck [] [] 0 []⟩⟩
    let preMsg := encProd (encProd encBits encBits) encBits
      ((encBitString macConsRowLen (v 0), encBitString macConsRowLen (v 1)), macConsWitnessWord)
    ∀ delta : BitString 2,
      wordVOLECheckRelBit 2 (fun _ => macConsRowLen) (fun _ => 2) encWordROMConservationStmt
          (wordMACCheckRel (fun _ => macConsRowLen) (macConsRel S)) n ck stmt
          (FAEST.convertExpandedRows 2
            (FAEST.verifierRows rows
              (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
          dCorr preMsg delta = true := by
  intro u v dCorr stmt preMsg delta
  have hd : dCorr + u = BitString.ofList macConsRowLen macConsWitnessWord := by
    ext k
    simp only [dCorr, Pi.add_apply, Bool.add_eq_xor]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have henc : encBitString macConsRowLen (dCorr + u) = macConsWitnessWord := by
    rw [hd, encBitString_apply, BitString.ofFn_ofList_eq_take]
    exact List.take_length (l := macConsWitnessWord)
  have hdec :
      wordConsDecWitBit (fun _ => macConsRowLen) (fun _ w => w) n
          (dCorr + (FAEST.convertExpandedRows 2 rows).u) = .issue ⟨[], []⟩ := by
    change wordROMConservationWitnessDecoder.decode (encBitString macConsRowLen (dCorr + u)) = _
    rw [henc, macConsWitnessWord, wordROMConservationWitnessDecoder.decode_enc]
  have hTrue :
      romConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) stmt
          (wordConsDecWitBit (fun _ => macConsRowLen) (fun _ w => w) n
            (dCorr + (FAEST.convertExpandedRows 2 rows).u)) = true := by
    rw [hdec]
    simp [stmt, romConservationRel]
  have hcomp := wordMACCheckRel_complete (fun _ => macConsRowLen)
    (wordConsDecWitBit (fun _ => macConsRowLen) (fun _ w => w))
    (fun n ck => romConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
      (Conservation.pairScheme S Conservation.wordTag n))
    (macConsRel S)
    (fun _ ck s w => by
      dsimp only [macConsRel, wordConsDecWitBit]
      rw [wordROMConservationStmtDecoder.decode_enc s, encBitString_apply])
    n ck stmt rows dCorr hTrue delta
  change wordVOLECheckRelBit 2 (fun _ => macConsRowLen) (fun _ => 2) encWordROMConservationStmt
      (wordMACCheckRel (fun _ => macConsRowLen) (macConsRel S)) n ck stmt _ dCorr
      (encProd (encProd encBits encBits) encBits
        ((encBitString macConsRowLen (v 0), encBitString macConsRowLen (v 1)),
          macConsWitnessWord))
      delta = true
  rw [← henc]
  exact hcomp

-- Non-vacuous query-bounded instantiation for `AnonymousToken.Basic` with `comLen n = n`,
-- `idHash` (`CollisionResistant`), concrete `.leaf`/`.fs`/`.sign` oracle-PPT adversary
-- (`Q_FS = 1`, `Q_leaf = 1`, `m = 1`), arbitrary `S.EUFCMA`, and non-rejecting `wordMACCheckRel`
-- at `ε_rel = 1 / 4` (`d = 2`), yielding the informative bound `neg n + 1 / 2` (eventually `< 1`).
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      (∀ n, Game.succProbability
        (romUnextractedTokenWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 2)
          (fun _ w => w) macChalToIdx (wordMACCheckRel (fun _ => 2) macTokenRel)
          S idHash toyROMTokenWordAdv n).eval ≤ neg n + (1 : ℝ≥0) / 2) ∧
      ∃ N : ℕ, ∀ n ≥ N, Game.succProbability
        (romUnextractedTokenWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 2)
          (fun _ w => w) macChalToIdx (wordMACCheckRel (fun _ => 2) macTokenRel)
          S idHash toyROMTokenWordAdv n).eval < 1 := by
  have hMain := romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError
    S hS idHash computableInPolyTime_idHash collisionResistant_idHash
    2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 2)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2)
    negligible_inv_two_pow
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    macChalToIdx computableInPolyTime_macChalToIdx
    (wordMACCheckRel (fun _ => 2) macTokenRel)
    (computableInPolyTime_wordMACCheckRelToken (fun _ => 2) (ComputableInPolyTime.const 2)
      macTokenRel computableInPolyTime_macTokenRel)
    (ε_rel := fun _ => (1 : ℝ≥0) / 4)
    (fun n ck => wordMACCheckRel_sound_error (fun _ => 2) (fun n u => encBitString 2 u)
      (fun n ck => romTokenRel (wordPayloadTarget idHash n ck)) macTokenRel
      (fun _ ck stmt u => by
        dsimp only [macTokenRel]
        rw [show (Decoder.bits.pair Decoder.bits).decode (encWordPair stmt) = stmt from
          (Decoder.bits.pair Decoder.bits).decode_enc stmt])
      n ck)
    toyROMTokenWordAdv isOraclePPT_toyROMTokenWordAdv
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (.const 1) (.const 1) (.const 1)
    (fun n pk ck => isCostBounded_toyROMTokenWordAdv .sign n (encWordPair (pk, ck)))
    (fun n pk ck => isCostBounded_toyROMTokenWordAdv .leaf n (encWordPair (pk, ck)))
    (fun n pk ck => isCostBounded_toyROMTokenWordAdv .fs n (encWordPair (pk, ck)))
  rcases hMain with ⟨neg, hneg, hbound⟩
  have hnorm : ((1 + 1 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 4) = (1 : ℝ≥0) / 2 := by norm_num
  have hle : ∀ n, Game.succProbability
      (romUnextractedTokenWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 2)
        (fun _ w => w) macChalToIdx (wordMACCheckRel (fun _ => 2) macTokenRel)
        S idHash toyROMTokenWordAdv n).eval ≤ neg n + (1 : ℝ≥0) / 2 := fun n => by
    simpa only [hnorm] using hbound n
  refine ⟨neg, hneg, hle, ?_⟩
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hneg.eventually_le_inv_polynomial (.const 4)
    (fun _ => by decide)))
  refine ⟨N, fun n hn => ?_⟩
  have hleReal : ((neg n : ℝ≥0) : ℝ) ≤ 1 / 4 := by simpa using hN n hn
  have hnn : neg n ≤ (1 : ℝ≥0) / 4 := by exact_mod_cast hleReal
  exact (hle n).trans_lt (lt_of_le_of_lt (add_le_add hnn le_rfl)
    (by norm_num : (1 : ℝ≥0) / 4 + (1 : ℝ≥0) / 2 < 1))

-- Non-vacuous query-bounded instantiation for `AnonymousToken.Conservation` with `comLen n = n`,
-- `idHash`, concrete `.leaf`/`.fs`/`.sign` adversary (`Q_FS = 1`, `Q_leaf = 1`, `m = 2`),
-- arbitrary `S.EUFCMA`, and non-rejecting `wordMACCheckRel` at `ε_rel = 1 / 4` (`d = 2`), yielding
-- the informative bound `neg n + 3 / 4` (eventually `< 1`).
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      (∀ n, Game.succProbability
        (romUnextractedConservationWordGame 2 (fun n => n) (fun n => n)
          (fun _ => macConsRowLen) (fun _ => 2)
          (fun _ w => w) macChalToIdx (wordMACCheckRel (fun _ => macConsRowLen) (macConsRel S))
          S toyROMConsWordAdv n).eval ≤ neg n + (3 : ℝ≥0) / 4) ∧
      ∃ N : ℕ, ∀ n ≥ N, Game.succProbability
        (romUnextractedConservationWordGame 2 (fun n => n) (fun n => n)
          (fun _ => macConsRowLen) (fun _ => 2)
          (fun _ w => w) macChalToIdx (wordMACCheckRel (fun _ => macConsRowLen) (macConsRel S))
          S toyROMConsWordAdv n).eval < 1 := by
  have hMain :=
    romUnextractedConservationWordGame_succProbability_le_negligible_add_of_soundnessError
      S hS idHash computableInPolyTime_idHash collisionResistant_idHash
      2 (fun n => n) (fun n => n) (fun _ => macConsRowLen) (fun _ => 2)
      ComputableInPolyTime.id' ComputableInPolyTime.id'
      (ComputableInPolyTime.const macConsRowLen) (ComputableInPolyTime.const 2)
      negligible_inv_two_pow
      (fun _ w => w) (fun _ w => w)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
      macChalToIdx computableInPolyTime_macChalToIdx
      (wordMACCheckRel (fun _ => macConsRowLen) (macConsRel S))
      (computableInPolyTime_wordMACCheckRelCons (fun _ => macConsRowLen)
        (ComputableInPolyTime.const macConsRowLen) (macConsRel S)
        (computableInPolyTime_macConsRel S))
      (ε_rel := fun _ => (1 : ℝ≥0) / 4)
      (fun n ck => wordMACCheckRel_sound_error (fun _ => macConsRowLen)
        (wordConsDecWitBit (fun _ => macConsRowLen) (fun _ w => w))
        (fun n ck => romConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n))
        (macConsRel S)
        (fun _ ck stmt u => by
          dsimp only [macConsRel, wordConsDecWitBit]
          rw [wordROMConservationStmtDecoder.decode_enc stmt, encBitString_apply])
        n ck)
      toyROMConsWordAdv isOraclePPT_toyROMConsWordAdv
      (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (.const 2) (.const 1) (.const 1)
      (fun n pk ck => by simpa using isCostBounded_toyROMConsWordAdv .sign n (encWordPair (pk, ck)))
      (fun n pk ck => by simpa using isCostBounded_toyROMConsWordAdv .leaf n (encWordPair (pk, ck)))
      (fun n pk ck => by simpa using isCostBounded_toyROMConsWordAdv .fs n (encWordPair (pk, ck)))
  rcases hMain with ⟨neg, hneg, hbound⟩
  have hnorm : ((1 + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 4) = (3 : ℝ≥0) / 4 := by norm_num
  have hle : ∀ n, Game.succProbability
      (romUnextractedConservationWordGame 2 (fun n => n) (fun n => n)
        (fun _ => macConsRowLen) (fun _ => 2)
        (fun _ w => w) macChalToIdx (wordMACCheckRel (fun _ => macConsRowLen) (macConsRel S))
        S toyROMConsWordAdv n).eval ≤ neg n + (3 : ℝ≥0) / 4 := fun n => by
    simpa only [hnorm] using hbound n
  refine ⟨neg, hneg, hle, ?_⟩
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hneg.eventually_le_inv_polynomial (.const 8)
    (fun _ => by decide)))
  refine ⟨N, fun n hn => ?_⟩
  have hleReal : ((neg n : ℝ≥0) : ℝ) ≤ 1 / 8 := by simpa using hN n hn
  have hnn : neg n ≤ (1 : ℝ≥0) / 8 := by exact_mod_cast hleReal
  exact (hle n).trans_lt (lt_of_le_of_lt (add_le_add hnn le_rfl)
    (by norm_num : (1 : ℝ≥0) / 8 + (3 : ℝ≥0) / 4 < 1))

-- `ε_rel = 0` boundary check using `rejectAllCheckRel` (`neg n + (Q_FS n + m n) * 0 = neg n`).
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedTokenWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
          (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w) rejectAllCheckRel
          S idHash toyROMTokenWordAdv n).eval ≤ neg n := by
  have hMain := romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError
    S hS idHash computableInPolyTime_idHash collisionResistant_idHash
    2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
    negligible_inv_two_pow
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => (finPow2Decoder 2).decode w)
    ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
    rejectAllCheckRel (ComputableInPolyTime.const false)
    (ε_rel := fun _ => 0)
    (fun n ck stmt rows dCorr preMsg _ => by simp [wordVOLECheckRelBit, rejectAllCheckRel])
    toyROMTokenWordAdv isOraclePPT_toyROMTokenWordAdv
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (.const 1) (.const 1) (.const 1)
    (fun n pk ck => isCostBounded_toyROMTokenWordAdv .sign n (encWordPair (pk, ck)))
    (fun n pk ck => isCostBounded_toyROMTokenWordAdv .leaf n (encWordPair (pk, ck)))
    (fun n pk ck => isCostBounded_toyROMTokenWordAdv .fs n (encWordPair (pk, ck)))
  simpa using hMain

example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedConservationWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
          (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w) rejectAllCheckRel
          S toyROMConsWordAdv n).eval ≤ neg n := by
  have hMain :=
    romUnextractedConservationWordGame_succProbability_le_negligible_add_of_soundnessError
      S hS idHash computableInPolyTime_idHash collisionResistant_idHash
      2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
      ComputableInPolyTime.id' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
      negligible_inv_two_pow
      (fun _ w => w) (fun _ w => w)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
      (fun _ w => (finPow2Decoder 2).decode w)
      ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
      rejectAllCheckRel (ComputableInPolyTime.const false)
      (ε_rel := fun _ => 0)
      (fun n ck stmt rows dCorr preMsg _ => by simp [wordVOLECheckRelBit, rejectAllCheckRel])
      toyROMConsWordAdv isOraclePPT_toyROMConsWordAdv
      (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (.const 2) (.const 1) (.const 1)
      (fun n pk ck => by simpa using isCostBounded_toyROMConsWordAdv .sign n (encWordPair (pk, ck)))
      (fun n pk ck => by simpa using isCostBounded_toyROMConsWordAdv .leaf n (encWordPair (pk, ck)))
      (fun n pk ck => by simpa using isCostBounded_toyROMConsWordAdv .fs n (encWordPair (pk, ck)))
  simpa using hMain

example (b : Bool) :
    ProbOracleComp.runWith (fun (_ : Unit) (s : ℕ) => PMF.pure ((), s + 1))
        (if b then (ProbOracleComp.query () : ProbOracleComp (fun _ : Unit => Unit) Unit)
          else pure ()) 0 =
      if b then PMF.pure ((), 1) else PMF.pure ((), 0) := by
  rw [ProbOracleComp.runWith_if_ext]
  cases b <;> simp

example :
    (ProbOracleComp.runWith
        (fun (_ : Unit) (s : ℕ) => PMF.pure ((), if s < 2 then s + 1 else s))
        ((ProbOracleComp.query () : ProbOracleComp (fun _ : Unit => Unit) Unit) >>=
          fun _ => ProbOracleComp.query ()) 0).map
        (fun (a, s') => (a, decide (s' % 2 = 0))) =
      PMF.pure ((), true) := by
  have hmap := ProbOracleComp.runWith_map_state_of_budget
    (fun (_ : Unit) (s : ℕ) => PMF.pure ((), if s < 2 then s + 1 else s))
    (fun (_ : Unit) (b : Bool) => PMF.pure ((), !b))
    (fun s => decide (s % 2 = 0))
    (fun rem s => s + rem ≤ 2) (fun _ => True)
    (fun _ rem s hinv _ a s' hs' => by
      simp only [PMF.mem_support_pure_iff] at hs'
      have hs : s' = if s < 2 then s + 1 else s := (Prod.mk.inj hs').2
      split_ifs at hs <;> omega)
    (fun _ rem s hinv _ => by
      rcases s with _ | _ | s
      · simp
      · simp
      · omega)
    ((ProbOracleComp.query () : ProbOracleComp (fun _ : Unit => Unit) Unit) >>=
      fun _ => ProbOracleComp.query ()) 2 0
    (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query ())
      fun _ => ProbOracleComp.IsQueryBounded.query ())
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)
    (by omega)
  rw [hmap]
  simp

end CslibFrontierTests.Crypto.AnonymousTokenROBridgePolyTime
