/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for polynomial-time reduction witnesses in `AnonymousToken.ROBridgePolyTime`

Exercises `Cslib.Crypto.AnonymousToken` word-level VOLE-in-the-head ROM reductions, layout
encodings, total binary decoders, FS canonicalization, VOLE parameter negligibility boundaries,
the single-repetition `VOLEITHSoundnessError` barrier (`accept_le_of_soundnessError`), and
conditional single-repetition transfer steps via a `module` client with ordinary imports:
* layout checks (`rfl`) and decoder round-trips (`decode_enc`) for `encROMWordOp`,
  `wordLeafQueryDecoder`, `wordFSQueryDecoder`, `wordVOLEITHProofDecoder`,
  `wordROMTokenRequestDecoder`, `wordROMConservationQueryDecoder`,
  `wordROMConservationStmtDecoder`, `wordROMConservationWitnessDecoder`, and
  `wordROMConservationRequestDecoder`;
* `finPow2Decoder` in-range round-trip and out-of-range clamping boundary, plus `normWordBits` and
  `canonicalizeFSQuery` idempotency / typed query preservation;
* positive and negative `Negligible` boundary checks on `Protocols.VOLE.voleithKSBound` (linear
  vs constant `comLen` and decaying vs constant `ε_rel`);
* direct check of `accept_le_of_soundnessError` showing zero acceptance probability for every
  prover when `ε = 0` and any bit-string witness fails `Rel`;
* concrete `.leaf`, `.fs`, and `.sign` oracle-PPT adversaries exercising
  `isOraclePPT_extractedForgerWordOfROM`, `isOraclePPT_extractedAdversaryWordOfROM`,
  `negligible_romUnextractedTokenWordGame_of_soundnessError`, and
  `negligible_romUnextractedConservationWordGame_of_soundnessError`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenROBridgePolyTime

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Turing.MultiTapeTM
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
    encVOLECheckTail p = encPair encBits (encPair encBits encBits) p :=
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

private def idHash (_ m : List Bool) : List Bool := m

private theorem computableInPolyTime_idHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => idHash p.1 p.2)
      (encPair encBits encBits) encBits :=
  ComputableInPolyTime.snd _ _

private theorem collisionResistant_idHash : CollisionResistant idHash := by
  refine CollisionResistantOn.of_negligible fun adv _ => ?_
  have hfalse : ∀ n k m₁ m₂, isCollision idHash (fun _ _ => true) n k m₁ m₂ = false := by
    intro n k m₁ m₂
    by_contra h
    rw [Bool.not_eq_false, isCollision_eq_true_iff] at h
    exact h.2.2.1 h.2.2.2
  have hzero : (fun n => Game.succProbability
      (ProbComp.eval (collisionGame idHash (fun _ _ => true) adv n))) = fun _ => 0 := by
    funext n
    simp only [Game.succProbability, collisionGame, hfalse, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun _ =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl]
    simp
  simpa only [hzero] using negligible_zero

private theorem isOraclePPTOn_constROMQuery {α : Type} {encIn : α ↪ List Bool}
    (op : ROMWordOp) (arg : List Bool) (k : ℕ) :
    IsOraclePPTOn (Operation := ROMWordOp) encIn encBits
      (fun _ : α =>
        List.take k <$>
          ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (op, arg)) :=
  IsOraclePPTOn.query_take op (ComputableInPolyTime.const arg) (ComputableInPolyTime.const k)

private def idSigCap (_ : ℕ) (_ _ _ : List Bool) : ℕ := 16

private theorem computableInPolyTime_idSigCap :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => idSigCap p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTargetArgs encUnary :=
  ComputableInPolyTime.const 16

private def chalEmptyCheckRel (_ : ℕ) (_ _ : List Bool) (_ : Fin 2 → List Bool)
    (_ _ chal : List Bool) : Bool :=
  decide (chal = [])

private theorem computableInPolyTime_chalEmptyCheckRelToken :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        match p with
        | (n, ck, stmt, cols, uVec, preMsg, chal) =>
          chalEmptyCheckRel n ck stmt cols uVec preMsg chal)
      (encPair encUnary (encPair encBits (encPair encBits
        (encPair (encPi encBits) encVOLECheckTail))))
      encBool := by
  have hchal :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × (Fin 2 → List Bool) ×
            List Bool × List Bool × List Bool =>
          match p with
          | (_, _, _, _, _, _, chal) => chal)
        (encPair encUnary (encPair encBits (encPair encBits
          (encPair (encPi encBits) encVOLECheckTail))))
        encBits :=
    ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _) |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _) |>.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.decide_eq' hchal (ComputableInPolyTime.const [])

private theorem computableInPolyTime_chalEmptyCheckRelCons :
    ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        chalEmptyCheckRel n ck stmt cols uVec preMsg chal)
      (encPair encParamInput (encPair encBits (encPair (encWordCols 2) encVOLECheckTail)))
      encBool := by
  have hchal :
      ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
            List Bool × List Bool × List Bool =>
          match p with
          | (_, _, _, _, _, chal) => chal)
        (encPair encParamInput (encPair encBits (encPair (encWordCols 2) encVOLECheckTail)))
        encBits :=
    ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _) |>.comp (ComputableInPolyTime.snd _ _)
      |>.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.decide_eq' hchal (ComputableInPolyTime.const [])

private def rejectAllCheckRel (_ : ℕ) (_ _ : List Bool) (_ : Fin 2 → List Bool)
    (_ _ _ : List Bool) : Bool :=
  false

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
    ((isOraclePPTOn_constROMQuery .leaf
        (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4).bind_with
      ((isOraclePPTOn_constROMQuery .fs (encWordFSQuery sampleFSQuery) 2).bind_with
        ((isOraclePPTOn_constROMQuery .sign
            (encWordROMTokenRequest tokReq) 16).map hret))).isOraclePPT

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
    ((isOraclePPTOn_constROMQuery .leaf
        (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4).bind_with
      ((isOraclePPTOn_constROMQuery .fs (encWordFSQuery sampleFSQuery) 2).bind_with
        ((isOraclePPTOn_constROMQuery .sign
            (encWordROMConservationRequest issueReq) 16).bind_with
          ((isOraclePPTOn_constROMQuery .sign
              (encWordROMConservationRequest spendReq) 16).map hret)))).isOraclePPT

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

-- Machine-checked single-repetition barrier: `accept_le_of_soundnessError` bounds any check with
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

-- Conditional single-repetition ROM transfer instantiations with `comLen n = n`
-- (`negligible_inv_two_pow`), `idHash` (`CollisionResistant`), concrete `.leaf`/`.fs`/`.sign`
-- adversaries, and arbitrary `S.EUFCMA`. Because constant depth `d = 2` with `Negligible ε_rel`
-- admits only witness-independent checks by `accept_le_of_soundnessError`, the `ε_rel = 0` test
-- instantiates `checkRel` with the witness-independent rejection predicate `rejectAllCheckRel`.
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Negligible fun n =>
      Game.succProbability
        (romUnextractedTokenWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
          (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w) rejectAllCheckRel
          S idHash toyROMTokenWordAdv n).eval := by
  refine negligible_romUnextractedTokenWordGame_of_soundnessError S hS idHash
    computableInPolyTime_idHash collisionResistant_idHash
    2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
    negligible_inv_two_pow
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => w) (ComputableInPolyTime.snd _ _)
    (fun _ w => (finPow2Decoder 2).decode w)
    ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
    rejectAllCheckRel (ComputableInPolyTime.const false)
    (ε_rel := fun _ => 0) negligible_zero ?_
    toyROMTokenWordAdv isOraclePPT_toyROMTokenWordAdv
  intro n ck stmt rows dCorr preMsg _
  simp [wordVOLECheckRelBit, rejectAllCheckRel]

example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Negligible fun n =>
      Game.succProbability
        (romUnextractedConservationWordGame 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
          (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w) rejectAllCheckRel
          S toyROMConsWordAdv n).eval := by
  refine negligible_romUnextractedConservationWordGame_of_soundnessError S hS idHash
    computableInPolyTime_idHash collisionResistant_idHash
    2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
    negligible_inv_two_pow
    (fun _ w => w) (fun _ w => w)
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
    (fun _ w => (finPow2Decoder 2).decode w)
    ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
    rejectAllCheckRel (ComputableInPolyTime.const false)
    (ε_rel := fun _ => 0) negligible_zero ?_
    toyROMConsWordAdv isOraclePPT_toyROMConsWordAdv
  intro n ck stmt rows dCorr preMsg _
  simp [wordVOLECheckRelBit, rejectAllCheckRel]

end CslibFrontierTests.Crypto.AnonymousTokenROBridgePolyTime
