/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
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
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete and asymptotic tests for `ROBridgePolyTime.DraftConservation`

Tests:
1. Canonical decoder round-trips, truncated-word boundaries, `wordDraftStmt`, and
   `romWordDraftVerifyCost` (`0` on `.leaf`/`.fs`/`.agreeIssue`/malformed, `1` on
   `.issue`/`.spend`).
2. Concrete PPT `WordIssuerPolicy`, concrete `.leaf`/`.fs`/`.agreeIssue`/`.issue`/`.spend`
   `WordROMDraftConservationAdversary` (`toyROMDraftConsWordAdv`), cost bounds, and straight-line
   `IsOraclePPT` extraction via `isOraclePPT_extractedDraftAdversaryWordOfROM`.
3. Non-rejecting `wordMACCheckRel` soundness (`ε_rel = 1 / 4`, `d = 2`) and completeness on
   `romDraftConservationRel`, plus query-bounded instantiations of
   `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError` at
   `ε_rel = 1 / 4` (`< 1` bound `neg n + 3 / 4`) and `ε_rel = 0` (`Negligible` boundary).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.IssuerBridge
open Cslib.Crypto.Protocols.VOLE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace CslibFrontierTests.Crypto.AnonymousTokenDraftROBridgePolyTime

/-! ### 1. Decoders, truncated boundaries, and verification query costs -/

private def sampleProof : WordVOLEITHProof where
  iv := [true, false]
  coms := [[true], [false]]
  dCorr := [false, true]
  preMsg := [true]
  openKeys := [[true, true], [false]]

private def sampleFSQuery : WordFSQuery where
  stmt := [true, false]
  iv := [false]
  coms := [[true], [false]]
  dCorr := [true, true]
  preMsg := [false, true]

private def sampleDraftIssueQ : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) :=
  .issue ⟨[true], 7, [false, true]⟩

private def sampleDraftSpendQ : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) :=
  .spend ⟨[false], [true, true], 5, [true, false]⟩

private def sampleDraftIssueReq : WordROMDraftIssueRequest :=
  { ticket := 0, commitment := [false, true], proof := sampleProof }

private def sampleDraftSpendReq : WordROMDraftSpendRequest :=
  { ctx := [false], nullifier := [true, true], debit := 5, changeCommitment := [true, false],
    proof := sampleProof }

example :
    wordROMDraftQueryStmtDecoder.decode (encWordROMDraftQueryStmt sampleDraftIssueQ) =
      sampleDraftIssueQ :=
  wordROMDraftQueryStmtDecoder.decode_enc _

example :
    wordROMDraftQueryStmtDecoder.decode (encWordROMDraftQueryStmt sampleDraftSpendQ) =
      sampleDraftSpendQ :=
  wordROMDraftQueryStmtDecoder.decode_enc _

example :
    let stmt : ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool) :=
      { publicKey := [true, false], query := sampleDraftSpendQ }
    wordROMDraftStmtDecoder.decode (encWordROMDraftStmt stmt) = stmt :=
  wordROMDraftStmtDecoder.decode_enc _

example (pk : List Bool) (q : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)) :
    wordDraftStmt pk q = encWordROMDraftStmt ⟨pk, q⟩ ∧
      wordROMDraftStmtDecoder.decode (wordDraftStmt pk q) = ⟨pk, q⟩ :=
  ⟨rfl, wordROMDraftStmtDecoder.decode_enc _⟩

example :
    wordROMDraftIssueRequestDecoder.decode (encWordROMDraftIssueRequest sampleDraftIssueReq) =
      sampleDraftIssueReq :=
  wordROMDraftIssueRequestDecoder.decode_enc _

example :
    wordROMDraftSpendRequestDecoder.decode (encWordROMDraftSpendRequest sampleDraftSpendReq) =
      sampleDraftSpendReq :=
  wordROMDraftSpendRequestDecoder.decode_enc _

example :
    wordROMDraftQueryDecoder.decode (encWordROMDraftQuery (.agreeIssue [true] [false])) =
      .agreeIssue [true] [false] :=
  wordROMDraftQueryDecoder.decode_enc _

example :
    wordROMDraftQueryDecoder.decode (encWordROMDraftQuery (.issue sampleDraftIssueReq)) =
      .issue sampleDraftIssueReq :=
  wordROMDraftQueryDecoder.decode_enc _

example :
    wordROMDraftQueryDecoder.decode (encWordROMDraftQuery (.spend sampleDraftSpendReq)) =
      .spend sampleDraftSpendReq :=
  wordROMDraftQueryDecoder.decode_enc _

example :
    issueAgreementDecoder.decode (encIssueAgreement ⟨0, 7⟩) = ⟨0, 7⟩ ∧
      spendReplyDecoder.decode (encSpendReply ⟨2, [false, true]⟩) = ⟨2, [false, true]⟩ :=
  ⟨issueAgreementDecoder.decode_enc _, spendReplyDecoder.decode_enc _⟩

-- Truncated non-codeword `[false]` is outside `encWordROMDraftQuery` and decodes to
-- `.agreeIssue [] []`, incurring `romWordDraftVerifyCost = 0`.
example :
    (∀ ctx hint, encWordROMDraftQuery (.agreeIssue ctx hint) ≠ [false]) ∧
      wordROMDraftQueryDecoder.decode [false] = .agreeIssue [] [] ∧
      romWordDraftVerifyCost (.sign, [false]) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ctx hint h
    have hlen : 2 ≤ (encWordROMDraftQuery (.agreeIssue ctx hint)).length := by
      change 2 ≤ (encSum (encProd encBits encBits)
        (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest) (.inl (ctx, hint))).length
      enc_len
    have : (encWordROMDraftQuery (.agreeIssue ctx hint)).length = 1 := congrArg List.length h
    omega
  · simp [wordROMDraftQueryDecoder, Decoder.map, Decoder.sum, Decoder.pair, Decoder.bits]
    rfl
  · simp [romWordDraftVerifyCost, wordROMDraftQueryDecoder, Decoder.map, Decoder.sum,
      Decoder.pair, Decoder.bits]
    rfl

-- `romWordDraftVerifyCost` charges `1` only on `.issue` and `.spend`, and `0` on
-- `.agreeIssue`, `.leaf`, and `.fs`.
example :
    romWordDraftVerifyCost (.sign, encWordROMDraftQuery (.agreeIssue [true] [false])) = 0 ∧
      romWordDraftVerifyCost (.sign, encWordROMDraftQuery (.issue sampleDraftIssueReq)) = 1 ∧
      romWordDraftVerifyCost (.sign, encWordROMDraftQuery (.spend sampleDraftSpendReq)) = 1 ∧
      romWordDraftVerifyCost (.leaf, [true]) = 0 ∧
      romWordDraftVerifyCost (.fs, [true]) = 0 := by
  simp only [romWordDraftVerifyCost, wordROMDraftQueryDecoder.decode_enc]
  decide

/-! ### 2. Concrete PPT policy, adversary, cost bounds, and extracted PPT -/

private def idHash (_ m : List Bool) : List Bool := m

private theorem computableInPolyTime_idHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => idHash p.1 p.2)
      (encProd encBits encBits) encBits :=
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

private def draftWordPolicy : WordIssuerPolicy Unit encUnit where
  policy _ _ :=
    { init := pure ()
      agreeIssue := fun _ hint => fun () =>
        if hint = [true] then pure (some 1, ()) else pure (none, ())
      chooseRefund := fun _ _ _ _ => fun () => pure (some 0, ()) }

private theorem isPPT_draftWordPolicy : draftWordPolicy.IsPPT (fun _ _ => 0) where
  init := (ComputableInPolyTime.const ()).isPPTOn
  agreeIssue := by
    have hcomp : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
          (if p.2.1.2 = [true] then some 1 else none, ()))
        (encProd encParamInput (encProd (encProd encBits encBits) encUnit))
        (encProd (encSilentOption encNat) encUnit) := by
      have hhint : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit => p.2.1.2)
          (encProd encParamInput (encProd (encProd encBits encBits) encUnit)) encBits :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      have hcond : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
            decide (p.2.1.2 = [true]))
          (encProd encParamInput (encProd (encProd encBits encBits) encUnit)) encBool :=
        ComputableInPolyTime.decide_eq' hhint (ComputableInPolyTime.const [true])
      have hs0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
            if decide (p.2.1.2 = [true]) = true then some 1 else (none : Option ℕ))
          (encProd encParamInput (encProd (encProd encBits encBits) encUnit))
          (encSilentOption encNat) :=
        ComputableInPolyTime.ite' hcond
          (ComputableInPolyTime.const (some 1)) (ComputableInPolyTime.const none)
      have hfn :
          (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
            if decide (p.2.1.2 = [true]) = true then some 1 else (none : Option ℕ)) =
          (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
            if p.2.1.2 = [true] then some 1 else (none : Option ℕ)) := by
        funext p; simp
      have hs := hfn ▸ hs0
      exact hs.prod (ComputableInPolyTime.const ())
    have hfn2 :
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
          (pure (if p.2.1.2 = [true] then some 1 else (none : Option ℕ), ()) :
            ProbComp (Option ℕ × Unit))) =
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
          if p.2.1.2 = [true] then pure (some 1, ()) else pure (none, ())) := by
      funext p; split_ifs <;> rfl
    have hppt :
        IsPPTOn (encProd encParamInput (encProd (encProd encBits encBits) encUnit))
          (encProd (encOption encNat) encUnit)
          (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Unit =>
            if p.2.1.2 = [true] then pure (some 1, ()) else pure (none, ())) := by
      rw [← hfn2]
      exact hcomp.isPPTOn
    simpa [draftWordPolicy, StateT.run] using hppt
  chooseRefund := (ComputableInPolyTime.const (some 0, ())).isPPTOn
  policyGrowth_polyBounded := PolyBounded.const 0
  agreeIssue_state_le := by intro _ _ _ _ _ _ _; simp
  chooseRefund_state_le := by intro _ _ _ _ _ _ _ _; simp

private theorem isOraclePPTOn_constROMQuery {α : Type} {encIn : α ↪ List Bool}
    (op : ROMWordOp) (arg : List Bool) (k : ℕ) :
    IsOraclePPTOn (Operation := ROMWordOp) encIn encBits
      (fun _ : α =>
        List.take k <$>
          ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (op, arg)) :=
  IsOraclePPTOn.query_take op (ComputableInPolyTime.const arg) (ComputableInPolyTime.const k)

private theorem isCostBounded_constROMQuery
    (cost : ROMWordOp × List Bool → ℕ) (op : ROMWordOp) (arg : List Bool) (k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (List.take k <$>
        ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (op, arg))
      (cost (op, arg)) := by
  rw [OracleComp.isCostBounded_map_iff]
  simpa [ProbOracleComp.query] using
    (ProbOracleComp.isCostBounded_query (cost := cost) (op, arg))

/-- Concrete `WordROMDraftConservationAdversary` querying `.leaf`, `.fs`, `.agreeIssue`, `.issue`,
and `.spend`. Total costs: `Q_leaf = 1`, `Q_FS = 1`, and `romWordDraftVerifyCost = 2`. -/
private def toyROMDraftConsWordAdv : WordROMDraftConservationAdversary := fun _ _ => do
  let leafArg := encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩
  let _ ← List.take 4 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (.leaf, leafArg)
  let fsArg := encWordFSQuery sampleFSQuery
  let _ ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool) (.fs, fsArg)
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool)
      (.sign, encWordROMDraftQuery (.agreeIssue [true] [true]))
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool)
      (.sign, encWordROMDraftQuery (.issue sampleDraftIssueReq))
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : ROMWordOp × List Bool => List Bool)
      (.sign, encWordROMDraftQuery (.spend sampleDraftSpendReq))
  return [true]

private theorem isOraclePPT_toyROMDraftConsWordAdv :
    IsOraclePPT encBits toyROMDraftConsWordAdv := by
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const [true]
  simpa only [toyROMDraftConsWordAdv, bind_pure_comp, bind_assoc] using
    ((isOraclePPTOn_constROMQuery .leaf
        (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4).bind_with
      ((isOraclePPTOn_constROMQuery .fs (encWordFSQuery sampleFSQuery) 2).bind_with
        ((isOraclePPTOn_constROMQuery .sign
            (encWordROMDraftQuery (.agreeIssue [true] [true])) 16).bind_with
          ((isOraclePPTOn_constROMQuery .sign
              (encWordROMDraftQuery (.issue sampleDraftIssueReq)) 16).bind_with
            ((isOraclePPTOn_constROMQuery .sign
                (encWordROMDraftQuery (.spend sampleDraftSpendReq)) 16).map hret))))).isOraclePPT

private theorem isCostBounded_toyROMDraftConsWordAdv_verify (n : ℕ) (inp : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) romWordDraftVerifyCost)
      (toyROMDraftConsWordAdv n inp) 2 := by
  have h0 := isCostBounded_constROMQuery romWordDraftVerifyCost .leaf
    (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4
  have h1 := isCostBounded_constROMQuery romWordDraftVerifyCost .fs
    (encWordFSQuery sampleFSQuery) 2
  have h2 := isCostBounded_constROMQuery romWordDraftVerifyCost .sign
    (encWordROMDraftQuery (.agreeIssue [true] [true])) 16
  have h3 := isCostBounded_constROMQuery romWordDraftVerifyCost .sign
    (encWordROMDraftQuery (.issue sampleDraftIssueReq)) 16
  have h4 := isCostBounded_constROMQuery romWordDraftVerifyCost .sign
    (encWordROMDraftQuery (.spend sampleDraftSpendReq)) 16
  have hb :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) romWordDraftVerifyCost)
        (toyROMDraftConsWordAdv n inp)
        (romWordDraftVerifyCost (.leaf, encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) +
          (romWordDraftVerifyCost (.fs, encWordFSQuery sampleFSQuery) +
            (romWordDraftVerifyCost (.sign, encWordROMDraftQuery (.agreeIssue [true] [true])) +
              (romWordDraftVerifyCost (.sign, encWordROMDraftQuery (.issue sampleDraftIssueReq)) +
                (romWordDraftVerifyCost (.sign, encWordROMDraftQuery (.spend sampleDraftSpendReq)) +
                  0))))) :=
    h0.bind fun _ => h1.bind fun _ => h2.bind fun _ => h3.bind fun _ =>
      h4.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine hb.mono ?_
  simp only [romWordDraftVerifyCost, wordROMDraftQueryDecoder.decode_enc]
  decide

private theorem isCostBounded_toyROMDraftConsWordAdv_op
    (costOp : ROMWordOp) (n : ℕ) (inp : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost costOp))
      (toyROMDraftConsWordAdv n inp) (if costOp = .sign then 3 else 1) := by
  have h0 := isCostBounded_constROMQuery (romWordOpCost costOp) .leaf
    (encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) 4
  have h1 := isCostBounded_constROMQuery (romWordOpCost costOp) .fs
    (encWordFSQuery sampleFSQuery) 2
  have h2 := isCostBounded_constROMQuery (romWordOpCost costOp) .sign
    (encWordROMDraftQuery (.agreeIssue [true] [true])) 16
  have h3 := isCostBounded_constROMQuery (romWordOpCost costOp) .sign
    (encWordROMDraftQuery (.issue sampleDraftIssueReq)) 16
  have h4 := isCostBounded_constROMQuery (romWordOpCost costOp) .sign
    (encWordROMDraftQuery (.spend sampleDraftSpendReq)) 16
  have hb :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost costOp))
        (toyROMDraftConsWordAdv n inp)
        (romWordOpCost costOp (.leaf, encWordLeafQuery 2 ⟨[false], [false], ⟨0, by decide⟩⟩) +
          (romWordOpCost costOp (.fs, encWordFSQuery sampleFSQuery) +
            (romWordOpCost costOp (.sign, encWordROMDraftQuery (.agreeIssue [true] [true])) +
              (romWordOpCost costOp (.sign, encWordROMDraftQuery (.issue sampleDraftIssueReq)) +
                (romWordOpCost costOp (.sign, encWordROMDraftQuery (.spend sampleDraftSpendReq)) +
                  0))))) :=
    h0.bind fun _ => h1.bind fun _ => h2.bind fun _ => h3.bind fun _ =>
      h4.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine hb.mono ?_
  cases costOp <;> simp [romWordOpCost]

private def chalEmptyCheckRel (_ : ℕ) (_ _ : List Bool) (_ : Fin 2 → List Bool)
    (_ _ chal : List Bool) : Bool :=
  decide (chal = [])

private theorem computableInPolyTime_chalEmptyCheckRel :
    ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        chalEmptyCheckRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail)))
      encBool := by
  have hchal :
      ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
            List Bool × List Bool × List Bool =>
          match p with
          | (_, _, _, _, _, chal) => chal)
        (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail)))
        encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))))
  exact ComputableInPolyTime.decide_eq' hchal (ComputableInPolyTime.const [])

-- Uniform strict-PPT preservation under `isOraclePPT_extractedDraftAdversaryWordOfROM`.
example :
    IsOraclePPT encBits
      (extractedDraftAdversaryWordOfROM 2 (fun n => n) (fun n => n) (fun _ => 2) (fun _ => 1)
        (fun _ w => w) (fun _ w => w) (fun _ w => (finPow2Decoder 2).decode w)
        chalEmptyCheckRel (fun _ => 16) (fun _ _ _ => 16) (fun _ _ => 16) (fun _ _ => 16)
        toyROMDraftConsWordAdv) :=
  isOraclePPT_extractedDraftAdversaryWordOfROM 2 (fun n => n) (fun n => n) (fun _ => 2)
    (fun _ => 1) ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
    (fun _ w => w) (fun _ w => w)
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
    (fun _ w => (finPow2Decoder 2).decode w)
    ((finPow2Decoder 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
    chalEmptyCheckRel computableInPolyTime_chalEmptyCheckRel
    (fun _ => 16) (ComputableInPolyTime.const 16)
    (fun _ _ _ => 16) (ComputableInPolyTime.const 16)
    (fun _ _ => 16) (ComputableInPolyTime.const 16)
    (fun _ _ => 16) (ComputableInPolyTime.const 16)
    toyROMDraftConsWordAdv isOraclePPT_toyROMDraftConsWordAdv

/-! ### 3. Word MAC check compiler and unconditional-`ε_rel` / boundary headlines -/

private def xorBits (width : ℕ) (a b : List Bool) : List Bool :=
  (normWordBits width a).zipWith Bool.xor (normWordBits width b)

private theorem xorBits_encBitString (width : ℕ) (x y : BitString width) :
    xorBits width (encBitString width x) (encBitString width y) = encBitString width (x + y) := by
  rw [xorBits, normWordBits_encBitString, normWordBits_encBitString]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [encBitString_apply, Pi.add_apply, Bool.add_eq_xor]

private theorem xorBits_left_encBitString (width : ℕ) (raw : List Bool) (y : BitString width) :
    xorBits width raw (encBitString width y) =
      encBitString width (BitString.ofList width raw + y) := by
  rw [xorBits, normWordBits_eq_encBitString, normWordBits_encBitString]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [encBitString_apply, Pi.add_apply, Bool.add_eq_xor]

private theorem computableInPolyTime_xorBits {α : Type} {encIn : α ↪ List Bool}
    {width : α → ℕ} {a b : α → List Bool}
    (hw : ComputableInPolyTime width encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits)
    (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => xorBits (width x) (a x) (b x)) encIn encBits :=
  ComputableInPolyTime.bitsZipWithInput Bool.xor
    (computableInPolyTime_normWordBits hw ha)
    (computableInPolyTime_normWordBits hw hb)

private def macChalToIdx (_ : ℕ) (w : List Bool) : Fin (2 ^ 2) :=
  ⟨(if w.getD 0 false then 1 else 0) + 2 * (if w.getD 1 false then 1 else 0), by
    cases w.getD 0 false <;> cases w.getD 1 false <;> decide⟩

private theorem equivFin_symm_macChalToIdx (n : ℕ) (delta : BitString 2) :
    (BitString.equivFin 2).symm (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta) =
      delta := by
  ext j
  rw [BitString.equivFin_symm_apply]
  have h0 : (encBitString 2 delta).getD 0 false = delta 0 := rfl
  have h1 : (encBitString 2 delta).getD 1 false = delta 1 := rfl
  dsimp only [wordChalToIdxBit, macChalToIdx]
  rw [h0, h1]
  rcases j with ⟨_ | _ | j, hj⟩
  · rw [show (⟨0, hj⟩ : Fin 2) = 0 from Fin.ext rfl]
    cases delta 0 <;> cases delta 1 <;> decide
  · rw [show (⟨0 + 1, hj⟩ : Fin 2) = 1 from Fin.ext rfl]
    cases delta 0 <;> cases delta 1 <;> decide
  · omega

private theorem computableInPolyTime_macChalToIdx :
    ComputableInPolyTime (fun p : ℕ × List Bool => macChalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ 2))) := by
  let g : Bool × Bool → Fin (2 ^ 2) := fun b =>
    ⟨(if b.1 then 1 else 0) + 2 * (if b.2 then 1 else 0), by
      cases b.1 <;> cases b.2 <;> decide⟩
  have hg : ComputableInPolyTime g (encProd encBool encBool) (encFinEnum (Fin (2 ^ 2))) :=
    ComputableInPolyTime.of_finite g
  have hbits :
      ComputableInPolyTime (fun p : ℕ × List Bool => (p.2.getD 0 false, p.2.getD 1 false))
        encParamInput (encProd encBool encBool) := by
    have hp2 : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encParamInput encBits :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.bitsGetDWithInput hp2 (ComputableInPolyTime.const 0) false).prod
      (ComputableInPolyTime.bitsGetDWithInput hp2 (ComputableInPolyTime.const 1) false)
  simpa only [Function.comp_def, g, macChalToIdx] using hg.comp hbits

private def macPreMsgDecoder : Decoder (encProd (encProd encBits encBits) encBits) :=
  Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits

private def wordMACCheckRel (rowLen : ℕ → ℕ)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck stmtW : List Bool) (cols : Fin 2 → List Bool)
    (dCorr preMsg chal : List Bool) : Bool :=
  let ((p0, p1), wit) := macPreMsgDecoder.decode preMsg
  let w := normWordBits (rowLen n) wit
  let x := xorBits (rowLen n) dCorr w
  rel n ck stmtW w &&
    decide (normWordBits (rowLen n) (cols 0) =
      if chal.getD 0 false then xorBits (rowLen n) p0 x else normWordBits (rowLen n) p0) &&
    decide (normWordBits (rowLen n) (cols 1) =
      if chal.getD 1 false then xorBits (rowLen n) p1 x else normWordBits (rowLen n) p1)

private theorem computableInPolyTime_wordMACCheckRel (rowLen : ℕ → ℕ)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool => rel p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encBits encBits)) encBool) :
    ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        wordMACCheckRel rowLen rel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail)))
      encBool := by
  let E := encProd encParamInput (encProd encBits (encProd (encWordCols 2) encVOLECheckTail))
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hwLen := hrowLen.comp hid.fst'.fst'
  have hdec := macPreMsgDecoder.computableInPolyTime.comp hid.snd'.snd'.snd'.snd'.fst'
  have hp0 := hdec.fst'.fst'
  have hp1 := hdec.fst'.snd'
  have hw := computableInPolyTime_normWordBits hwLen hdec.snd'
  have hx := computableInPolyTime_xorBits hwLen hid.snd'.snd'.snd'.fst' hw
  have hr := hrel.comp (hid.fst'.prod (hid.snd'.fst'.prod hw))
  have hc0 : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        normWordBits (rowLen a.1.1) (a.2.2.1 0)) E encBits :=
    computableInPolyTime_normWordBits hwLen
      ((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 0).comp hid.snd'.snd'.fst')
  have hc1 : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool × (Fin 2 → List Bool) ×
          List Bool × List Bool × List Bool =>
        normWordBits (rowLen a.1.1) (a.2.2.1 1)) E encBits :=
    computableInPolyTime_normWordBits hwLen
      ((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 1).comp hid.snd'.snd'.fst')
  have hb0 := ComputableInPolyTime.bitsGetDWithInput
    hid.snd'.snd'.snd'.snd'.snd' (ComputableInPolyTime.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput
    hid.snd'.snd'.snd'.snd'.snd' (ComputableInPolyTime.const 1) false
  have he0 := ComputableInPolyTime.ite' hb0
    (computableInPolyTime_xorBits hwLen hp0 hx) (computableInPolyTime_normWordBits hwLen hp0)
  have he1 := ComputableInPolyTime.ite' hb1
    (computableInPolyTime_xorBits hwLen hp1 hx) (computableInPolyTime_normWordBits hwLen hp1)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      (hr.prod (ComputableInPolyTime.decide_eq' hc0 he0))).prod
        (ComputableInPolyTime.decide_eq' hc1 he1))

private theorem bool_add_false_mul (a b : Bool) : a + false * b = a := by
  cases a <;> cases b <;> rfl

private theorem bool_add_true_mul (a b : Bool) : a + true * b = a + b := by
  cases a <;> cases b <;> rfl

private theorem wordMACCheckRel_sound_error {Stmt Wit : Type} {encStmt : Stmt ↪ List Bool}
    (rowLen : ℕ → ℕ) (decWitBit : ∀ n, BitString (rowLen n) → Wit)
    (Rel : ℕ → List Bool → Stmt → Wit → Bool)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ∀ n ck stmt (u : BitString (rowLen n)),
      rel n ck (encStmt stmt) (encBitString (rowLen n) u) = Rel n ck stmt (decWitBit n u))
    (n : ℕ) (ck : List Bool) :
    VOLEITHSoundnessError (decWitBit n) (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n)
      (Rel n ck)
      (wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck)
      ((1 : ℝ≥0) / 4) := by
  intro stmt rows dCorr preMsg hFalse
  let u := (FAEST.convertExpandedRows 2 rows).u
  let v := (FAEST.convertExpandedRows 2 rows).columns
  let p0 := BitString.ofList (rowLen n) (macPreMsgDecoder.decode preMsg).1.1
  let p1 := BitString.ofList (rowLen n) (macPreMsgDecoder.decode preMsg).1.2
  let w := BitString.ofList (rowLen n) (macPreMsgDecoder.decode preMsg).2
  have hp0 :
      normWordBits (rowLen n) (macPreMsgDecoder.decode preMsg).1.1 = encBitString (rowLen n) p0 :=
    normWordBits_eq_encBitString _ _
  have hp1 :
      normWordBits (rowLen n) (macPreMsgDecoder.decode preMsg).1.2 = encBitString (rowLen n) p1 :=
    normWordBits_eq_encBitString _ _
  have hw :
      normWordBits (rowLen n) (macPreMsgDecoder.decode preMsg).2 = encBitString (rowLen n) w :=
    normWordBits_eq_encBitString _ _
  have heval : ∀ (delta : BitString 2),
      wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
          (FAEST.convertExpandedRows 2
            (FAEST.verifierRows rows
              (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
          dCorr preMsg delta = true →
      Rel n ck stmt (decWitBit n w) = true ∧
        (if delta 0 then v 0 + u else v 0) = (if delta 0 then p0 + (dCorr + w) else p0) ∧
        (if delta 1 then v 1 + u else v 1) = (if delta 1 then p1 + (dCorr + w) else p1) := by
    intro delta hchk
    dsimp only [wordVOLECheckRelBit, wordMACCheckRel] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hr, h0⟩, h1⟩
    rw [hw, hrel] at hr
    have hq0 :
        (FAEST.convertExpandedRows 2
          (FAEST.verifierRows rows
            (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns 0 =
          if delta 0 then v 0 + u else v 0 := by
      rw [FAEST.convertExpandedRows_correlation, equivFin_symm_macChalToIdx]
      cases hdb : delta 0 <;> ext k <;> simp [v, u, bool_add_false_mul, bool_add_true_mul]
    have hq1 :
        (FAEST.convertExpandedRows 2
          (FAEST.verifierRows rows
            (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns 1 =
          if delta 1 then v 1 + u else v 1 := by
      rw [FAEST.convertExpandedRows_correlation, equivFin_symm_macChalToIdx]
      cases hdb : delta 1 <;> ext k <;> simp [v, u, bool_add_false_mul, bool_add_true_mul]
    have hd0 : (encBitString 2 delta).getD 0 false = delta 0 := rfl
    have hd1 : (encBitString 2 delta).getD 1 false = delta 1 := rfl
    rw [normWordBits_encBitString, hq0, hd0, hw] at h0
    rw [normWordBits_encBitString, hq1, hd1, hw] at h1
    have h0' :
        (if delta 0 then v 0 + u else v 0) = if delta 0 then p0 + (dCorr + w) else p0 := by
      apply (encBitString (rowLen n)).injective
      cases hdb : delta 0 <;> simp only [hdb, ↓reduceIte] at h0 ⊢
      · rwa [hp0] at h0
      · rwa [xorBits_encBitString, xorBits_left_encBitString] at h0
    have h1' :
        (if delta 1 then v 1 + u else v 1) = if delta 1 then p1 + (dCorr + w) else p1 := by
      apply (encBitString (rowLen n)).injective
      cases hdb : delta 1 <;> simp only [hdb, ↓reduceIte] at h1 ⊢
      · rwa [hp1] at h1
      · rwa [xorBits_encBitString, xorBits_left_encBitString] at h1
    exact ⟨hr, h0', h1'⟩
  have heq : ∃ delta₀ : BitString 2, ∀ delta : BitString 2,
      wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
          (FAEST.convertExpandedRows 2
            (FAEST.verifierRows rows
              (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
          dCorr preMsg delta = true →
      delta = delta₀ := by
    by_cases hAccept : ∃ delta₀ : BitString 2,
        wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
            (FAEST.convertExpandedRows 2
              (FAEST.verifierRows rows
                (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta₀))).columns
            dCorr preMsg delta₀ = true
    · obtain ⟨delta₀, hdelta₀⟩ := hAccept
      refine ⟨delta₀, fun delta hdelta => ?_⟩
      obtain ⟨hRw, h0a, h1a⟩ := heval delta₀ hdelta₀
      obtain ⟨_, h0b, h1b⟩ := heval delta hdelta
      have hne : u ≠ dCorr + w := by
        intro huEq
        have hw' : dCorr + u = w := by
          ext k
          simp [huEq, Pi.add_apply, Bool.add_eq_xor]
        rw [hw'] at hFalse
        exact Bool.false_ne_true (hFalse.symm.trans hRw)
      have hb0 : delta 0 = delta₀ 0 := by
        by_contra hc
        have hfalse := (Bool.eq_not_iff.mpr hc)
        cases hdb0 : delta₀ 0 <;> simp [hdb0] at hfalse
        · simp only [hdb0, Bool.false_eq_true, ↓reduceIte] at h0a
          simp only [hfalse, ↓reduceIte] at h0b
          rw [← h0a] at h0b
          exact hne (add_left_cancel h0b)
        · simp only [hdb0, ↓reduceIte] at h0a
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h0b
          rw [← h0b] at h0a
          exact hne (add_left_cancel h0a)
      have hb1 : delta 1 = delta₀ 1 := by
        by_contra hc
        have hfalse := (Bool.eq_not_iff.mpr hc)
        cases hdb1 : delta₀ 1 <;> simp [hdb1] at hfalse
        · simp only [hdb1, Bool.false_eq_true, ↓reduceIte] at h1a
          simp only [hfalse, ↓reduceIte] at h1b
          rw [← h1a] at h1b
          exact hne (add_left_cancel h1b)
        · simp only [hdb1, ↓reduceIte] at h1a
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h1b
          rw [← h1b] at h1a
          exact hne (add_left_cancel h1a)
      ext j
      rcases j with ⟨_ | _ | j, hj⟩
      · exact hb0
      · exact hb1
      · omega
    · exact ⟨fun _ => false, fun delta hdelta => absurd ⟨delta, hdelta⟩ hAccept⟩
  rcases heq with ⟨delta₀, hdelta₀⟩
  have hsub : {delta : BitString 2 |
      wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
          (FAEST.convertExpandedRows 2
            (FAEST.verifierRows rows
              (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
          dCorr preMsg delta = true} ⊆ {delta₀} :=
    fun delta hdelta => Set.mem_singleton_iff.mpr (hdelta₀ delta hdelta)
  refine (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub)).trans ?_
  rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin]
  norm_num

private theorem wordMACCheckRel_complete {Stmt Wit : Type} {encStmt : Stmt ↪ List Bool}
    (rowLen : ℕ → ℕ) (decWitBit : ∀ n, BitString (rowLen n) → Wit)
    (Rel : ℕ → List Bool → Stmt → Wit → Bool)
    (rel : ℕ → List Bool → List Bool → List Bool → Bool)
    (hrel : ∀ n ck stmt (u : BitString (rowLen n)),
      rel n ck (encStmt stmt) (encBitString (rowLen n) u) = Rel n ck stmt (decWitBit n u))
    (n : ℕ) (ck : List Bool) (stmt : Stmt)
    (rows : Fin 4 → BitString (rowLen n)) (dCorr : BitString (rowLen n))
    (hTrue : Rel n ck stmt (decWitBit n (dCorr + (FAEST.convertExpandedRows 2 rows).u)) = true)
    (delta : BitString 2) :
    wordVOLECheckRelBit 2 rowLen (fun _ => 2) encStmt (wordMACCheckRel rowLen rel) n ck stmt
      (FAEST.convertExpandedRows 2
        (FAEST.verifierRows rows
          (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
      dCorr
      (encProd (encProd encBits encBits) encBits
        ((encBitString (rowLen n) ((FAEST.convertExpandedRows 2 rows).columns 0),
          encBitString (rowLen n) ((FAEST.convertExpandedRows 2 rows).columns 1)),
          encBitString (rowLen n) (dCorr + (FAEST.convertExpandedRows 2 rows).u)))
      delta = true := by
  let u := (FAEST.convertExpandedRows 2 rows).u
  let v := (FAEST.convertExpandedRows 2 rows).columns
  simp only [wordVOLECheckRelBit, wordMACCheckRel, macPreMsgDecoder.decode_enc,
    normWordBits_encBitString, hrel, hTrue, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  have hq0 :
      (FAEST.convertExpandedRows 2
        (FAEST.verifierRows rows
          (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns 0 =
        if delta 0 then v 0 + u else v 0 := by
    rw [FAEST.convertExpandedRows_correlation, equivFin_symm_macChalToIdx]
    cases hdb : delta 0 <;> ext k <;> simp [v, u, bool_add_false_mul, bool_add_true_mul]
  have hq1 :
      (FAEST.convertExpandedRows 2
        (FAEST.verifierRows rows
          (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns 1 =
        if delta 1 then v 1 + u else v 1 := by
    rw [FAEST.convertExpandedRows_correlation, equivFin_symm_macChalToIdx]
    cases hdb : delta 1 <;> ext k <;> simp [v, u, bool_add_false_mul, bool_add_true_mul]
  have hd0 : (encBitString 2 delta).getD 0 false = delta 0 := rfl
  have hd1 : (encBitString 2 delta).getD 1 false = delta 1 := rfl
  rw [hq0, hq1, hd0, hd1]
  constructor
  · cases delta 0
    · simp only [Bool.false_eq_true, ↓reduceIte, v]
    · simp only [↓reduceIte, xorBits_encBitString]
      congr 1; ext k; simp [u, v, Pi.add_apply, Bool.add_eq_xor]
  · cases delta 1
    · simp only [Bool.false_eq_true, ↓reduceIte, v]
    · simp only [↓reduceIte, xorBits_encBitString]
      congr 1; ext k; simp [u, v, Pi.add_apply, Bool.add_eq_xor]

private def macDraftConsRel (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (n : ℕ) (ck stmtW witW : List Bool) : Bool :=
  romDraftConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
    (Conservation.pairScheme S Conservation.wordTag n) (bound n)
    (wordROMDraftStmtDecoder.decode stmtW) (wordROMConservationWitnessDecoder.decode witW)

private theorem computableInPolyTime_macDraftSpendBody
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool × List Bool) ×
            ROMDraftSpendStatement (List Bool) (List Bool) (List Bool)) ×
          ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
        decide (p.1.2.debit < bound p.1.1.1.1 ∧ p.2.oldCredit < bound p.1.1.1.1 ∧
          p.2.oldRefund < bound p.1.1.1.1 ∧ p.2.newCredit < bound p.1.1.1.1) &&
          S.verify (wordROMDraftStmtDecoder.decode p.1.1.2.1).publicKey
            (Conservation.wordTag
              (Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2 p.1.2.nullifier p.1.2.ctx
                p.2.oldCredit p.2.oldOpening)
              p.2.oldRefund)
            p.2.signature &&
          decide (Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2 p.2.newNullifier p.1.2.ctx
            p.2.newCredit p.2.newOpening = p.1.2.changeCommitment) &&
          decide (p.2.oldCredit + p.2.oldRefund = p.2.newCredit + p.1.2.debit))
      (encProd (encProd (encProd encParamInput (encProd encBits encBits))
        encROMDraftSpendStatement) encROMSpendWitness)
      encBool := by
  let ES := encProd (encProd (encProd encParamInput (encProd encBits encBits))
    encROMDraftSpendStatement) encROMSpendWitness
  let TS := (((ℕ × List Bool) × List Bool × List Bool) ×
      ROMDraftSpendStatement (List Bool) (List Bool) (List Bool)) ×
    ROMSpendWitness (List Bool) (List Bool) (List Bool)
  have hcom := Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash
  have hb : ComputableInPolyTime (fun p : TS => bound p.1.1.1.1) ES encNat :=
    hbound.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun p : TS => decide (p.1.2.debit < bound p.1.1.1.1))
      ES encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) hb
  have h2 : ComputableInPolyTime (fun p : TS => decide (p.2.oldCredit < bound p.1.1.1.1))
      ES encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) hb
  have h3 : ComputableInPolyTime (fun p : TS => decide (p.2.oldRefund < bound p.1.1.1.1))
      ES encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) hb
  have h4 : ComputableInPolyTime (fun p : TS => decide (p.2.newCredit < bound p.1.1.1.1))
      ES encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) hb
  have hpk : ComputableInPolyTime
      (fun p : TS => (wordROMDraftStmtDecoder.decode p.1.1.2.1).publicKey) ES encBits := by
    have hst : ComputableInPolyTime
        (fun p : TS => wordROMDraftStmtDecoder.decode p.1.1.2.1) ES encWordROMDraftStmt :=
      wordROMDraftStmtDecoder.computableInPolyTime.comp (by fun_prop)
    fun_prop
  have hOldCom : ComputableInPolyTime
      (fun p : TS => Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2
        p.1.2.nullifier p.1.2.ctx p.2.oldCredit p.2.oldOpening) ES encBits := by
    have hargs : ComputableInPolyTime
        (fun p : TS => ((p.1.1.1.1, p.1.1.1.2),
          Conservation.ComInput.mk p.1.2.nullifier p.1.2.ctx p.2.oldCredit p.2.oldOpening))
        ES Conservation.encComArgs := by
      fun_prop
    exact hcom.comp hargs
  have hRef : ComputableInPolyTime (fun p : TS => p.2.oldRefund) ES encNat := by fun_prop
  have hMsg := Conservation.computableInPolyTime_wordTag.comp (hOldCom.prod hRef)
  have hSig : ComputableInPolyTime (fun p : TS => p.2.signature) ES encBits := by fun_prop
  have h5 := S.verify_polyTime.comp (hpk.prod (hMsg.prod hSig))
  have hNewCom : ComputableInPolyTime
      (fun p : TS => Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2
        p.2.newNullifier p.1.2.ctx p.2.newCredit p.2.newOpening) ES encBits := by
    have hargs : ComputableInPolyTime
        (fun p : TS => ((p.1.1.1.1, p.1.1.1.2),
          Conservation.ComInput.mk p.2.newNullifier p.1.2.ctx p.2.newCredit p.2.newOpening))
        ES Conservation.encComArgs := by
      fun_prop
    exact hcom.comp hargs
  have hChg : ComputableInPolyTime (fun p : TS => p.1.2.changeCommitment) ES encBits := by
    fun_prop
  have h6 := ComputableInPolyTime.decide_eq' hNewCom hChg
  have hOldC : ComputableInPolyTime (fun p : TS => p.2.oldCredit) ES encNat := by fun_prop
  have hNewC : ComputableInPolyTime (fun p : TS => p.2.newCredit) ES encNat := by fun_prop
  have hDeb : ComputableInPolyTime (fun p : TS => p.1.2.debit) ES encNat := by fun_prop
  have h7 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_add' hOldC hRef)
    (ComputableInPolyTime.binary_add' hNewC hDeb)
  have hall := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod
          (ComputableInPolyTime.bool_and.comp (h3.prod h4)))).prod h5)).prod
      (ComputableInPolyTime.bool_and.comp (h6.prod h7)))
  have hfn :
      (fun p : TS =>
        ((decide (p.1.2.debit < bound p.1.1.1.1) &&
            decide (p.2.oldCredit < bound p.1.1.1.1)) &&
          (decide (p.2.oldRefund < bound p.1.1.1.1) &&
            decide (p.2.newCredit < bound p.1.1.1.1))) &&
          S.verify (wordROMDraftStmtDecoder.decode p.1.1.2.1).publicKey
            (Conservation.wordTag
              (Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2 p.1.2.nullifier p.1.2.ctx
                p.2.oldCredit p.2.oldOpening)
              p.2.oldRefund)
            p.2.signature &&
          (decide (Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2 p.2.newNullifier p.1.2.ctx
            p.2.newCredit p.2.newOpening = p.1.2.changeCommitment) &&
          decide (p.2.oldCredit + p.2.oldRefund = p.2.newCredit + p.1.2.debit))) =
      (fun p : TS =>
        decide (p.1.2.debit < bound p.1.1.1.1 ∧ p.2.oldCredit < bound p.1.1.1.1 ∧
          p.2.oldRefund < bound p.1.1.1.1 ∧ p.2.newCredit < bound p.1.1.1.1) &&
          S.verify (wordROMDraftStmtDecoder.decode p.1.1.2.1).publicKey
            (Conservation.wordTag
              (Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2 p.1.2.nullifier p.1.2.ctx
                p.2.oldCredit p.2.oldOpening)
              p.2.oldRefund)
            p.2.signature &&
          decide (Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2 p.2.newNullifier p.1.2.ctx
            p.2.newCredit p.2.newOpening = p.1.2.changeCommitment) &&
          decide (p.2.oldCredit + p.2.oldRefund = p.2.newCredit + p.1.2.debit)) := by
    funext p
    simp only [Bool.decide_and, Bool.and_assoc]
  exact hfn ▸ hall

private theorem computableInPolyTime_macDraftConsRel
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        macDraftConsRel S bound p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encBits encBits)) encBool := by
  let E := encProd encParamInput (encProd encBits encBits)
  let EqSum := encSum encROMIssueStatement encROMDraftSpendStatement
  let EwSum := encSum encROMIssueWitness encROMSpendWitness
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hstmt := wordROMDraftStmtDecoder.computableInPolyTime.comp hid.snd'.fst'
  have hwit := wordROMConservationWitnessDecoder.computableInPolyTime.comp hid.snd'.snd'
  have hcom := Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash
  have hq : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool × List Bool =>
        (wordROMDraftStmtDecoder.decode x.2.1).query) E encWordROMDraftQueryStmt := by
    fun_prop
  have hqSum : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool × List Bool =>
        romDraftQueryStmtEquiv (wordROMDraftStmtDecoder.decode x.2.1).query) E EqSum :=
    (ComputableInPolyTime.of_eq (f := romDraftQueryStmtEquiv) (encIn := encWordROMDraftQueryStmt)
      (encOut := EqSum) (fun _ => rfl)).comp hq
  have hwSum : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool × List Bool =>
        romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode x.2.2)) E EwSum :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encIn := encWordROMConservationWitness) (encOut := EwSum)
      (fun _ => rfl)).comp hwit
  have hIssueCase : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) ×
          ROMIssueStatement (List Bool) (List Bool) =>
        (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.1.2.2)).elim
          (fun w => decide (Conservation.wordNoteCom idHash p.1.1.1 p.1.1.2
            w.nullifier p.2.ctx p.2.amount w.opening = p.2.commitment))
          (fun _ => false))
      (encProd E encROMIssueStatement) encBool := by
    refine ComputableInPolyTime.sumElimWithInput (hwSum.comp (ComputableInPolyTime.fst _ _))
      ?_ (ComputableInPolyTime.const false)
    have hCom' : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × List Bool) ×
              ROMIssueStatement (List Bool) (List Bool)) ×
            ROMIssueWitness (List Bool) (List Bool) =>
          Conservation.wordNoteCom idHash p.1.1.1.1 p.1.1.1.2
            p.2.nullifier p.1.2.ctx p.1.2.amount p.2.opening)
        (encProd (encProd E encROMIssueStatement) encROMIssueWitness) encBits := by
      have hargs : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List Bool × List Bool) ×
                ROMIssueStatement (List Bool) (List Bool)) ×
              ROMIssueWitness (List Bool) (List Bool) =>
            ((p.1.1.1.1, p.1.1.1.2),
              Conservation.ComInput.mk p.2.nullifier p.1.2.ctx p.1.2.amount p.2.opening))
          (encProd (encProd E encROMIssueStatement) encROMIssueWitness)
          Conservation.encComArgs := by
        fun_prop
      exact hcom.comp hargs
    exact ComputableInPolyTime.decide_eq' hCom' (by fun_prop)
  have hSpendCase : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) ×
          ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) =>
        (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.1.2.2)).elim
          (fun _ => false)
          (fun w =>
            decide (p.2.debit < bound p.1.1.1 ∧ w.oldCredit < bound p.1.1.1 ∧
              w.oldRefund < bound p.1.1.1 ∧ w.newCredit < bound p.1.1.1) &&
              S.verify (wordROMDraftStmtDecoder.decode p.1.2.1).publicKey
                (Conservation.wordTag
                  (Conservation.wordNoteCom idHash p.1.1.1 p.1.1.2 p.2.nullifier p.2.ctx
                    w.oldCredit w.oldOpening)
                  w.oldRefund)
                w.signature &&
              decide (Conservation.wordNoteCom idHash p.1.1.1 p.1.1.2 w.newNullifier p.2.ctx
                w.newCredit w.newOpening = p.2.changeCommitment) &&
              decide (w.oldCredit + w.oldRefund = w.newCredit + p.2.debit)))
      (encProd E encROMDraftSpendStatement) encBool :=
    ComputableInPolyTime.sumElimWithInput (hwSum.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.const false) (computableInPolyTime_macDraftSpendBody S bound hbound)
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        (romDraftQueryStmtEquiv (wordROMDraftStmtDecoder.decode p.2.1).query).elim
          (fun q =>
            (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2)).elim
              (fun w => decide (Conservation.wordNoteCom idHash p.1.1 p.1.2
                w.nullifier q.ctx q.amount w.opening = q.commitment))
              (fun _ => false))
          (fun q =>
            (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2)).elim
              (fun _ => false)
              (fun w =>
                decide (q.debit < bound p.1.1 ∧ w.oldCredit < bound p.1.1 ∧
                  w.oldRefund < bound p.1.1 ∧ w.newCredit < bound p.1.1) &&
                  S.verify (wordROMDraftStmtDecoder.decode p.2.1).publicKey
                    (Conservation.wordTag
                      (Conservation.wordNoteCom idHash p.1.1 p.1.2 q.nullifier q.ctx
                        w.oldCredit w.oldOpening)
                      w.oldRefund)
                    w.signature &&
                  decide (Conservation.wordNoteCom idHash p.1.1 p.1.2 w.newNullifier q.ctx
                    w.newCredit w.newOpening = q.changeCommitment) &&
                  decide (w.oldCredit + w.oldRefund = w.newCredit + q.debit))))
      E encBool :=
    ComputableInPolyTime.sumElimWithInput hqSum hIssueCase hSpendCase
  have hfn :
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        (romDraftQueryStmtEquiv (wordROMDraftStmtDecoder.decode p.2.1).query).elim
          (fun q =>
            (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2)).elim
              (fun w => decide (Conservation.wordNoteCom idHash p.1.1 p.1.2
                w.nullifier q.ctx q.amount w.opening = q.commitment))
              (fun _ => false))
          (fun q =>
            (romConservationWitnessEquiv (wordROMConservationWitnessDecoder.decode p.2.2)).elim
              (fun _ => false)
              (fun w =>
                decide (q.debit < bound p.1.1 ∧ w.oldCredit < bound p.1.1 ∧
                  w.oldRefund < bound p.1.1 ∧ w.newCredit < bound p.1.1) &&
                  S.verify (wordROMDraftStmtDecoder.decode p.2.1).publicKey
                    (Conservation.wordTag
                      (Conservation.wordNoteCom idHash p.1.1 p.1.2 q.nullifier q.ctx
                        w.oldCredit w.oldOpening)
                      w.oldRefund)
                    w.signature &&
                  decide (Conservation.wordNoteCom idHash p.1.1 p.1.2 w.newNullifier q.ctx
                    w.newCredit w.newOpening = q.changeCommitment) &&
                  decide (w.oldCredit + w.oldRefund = w.newCredit + q.debit)))) =
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        macDraftConsRel S bound p.1.1 p.1.2 p.2.1 p.2.2) := by
    funext p
    dsimp only [macDraftConsRel, romDraftConservationRel, Conservation.pairScheme, Credit.target]
    cases hq0 : (wordROMDraftStmtDecoder.decode p.2.1).query <;>
      cases hw0 : wordROMConservationWitnessDecoder.decode p.2.2 <;>
      simp [romDraftQueryStmtEquiv, romConservationWitnessEquiv]
  exact hfn ▸ hsum

private def macDraftConsWitnessWord : List Bool :=
  encWordROMConservationWitness (.issue { nullifier := [], opening := [] })

private def macDraftConsRowLen : ℕ := macDraftConsWitnessWord.length

-- Honest VOLE witness completeness for `romDraftConservationRel` via `wordMACCheckRel`.
example (S : WordSignatureScheme) (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (rows : Fin 4 → BitString macDraftConsRowLen)
    (dCorr : BitString macDraftConsRowLen)
    (hCorr : dCorr + (FAEST.convertExpandedRows 2 rows).u =
      BitString.ofList macDraftConsRowLen macDraftConsWitnessWord)
    (delta : BitString 2) :
    let stmt : ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool) :=
      { publicKey := [true],
        query := .issue ⟨[false], 1, Conservation.wordNoteCom idHash n ck [] [false] 1 []⟩ }
    wordVOLECheckRelBit 2 (fun _ => macDraftConsRowLen) (fun _ => 2) encWordROMDraftStmt
      (wordMACCheckRel (fun _ => macDraftConsRowLen) (macDraftConsRel S bound)) n ck stmt
      (FAEST.convertExpandedRows 2
        (FAEST.verifierRows rows
          (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
      dCorr
      (encProd (encProd encBits encBits) encBits
        ((encBitString macDraftConsRowLen ((FAEST.convertExpandedRows 2 rows).columns 0),
          encBitString macDraftConsRowLen ((FAEST.convertExpandedRows 2 rows).columns 1)),
          macDraftConsWitnessWord))
      delta = true := by
  intro stmt
  let u := (FAEST.convertExpandedRows 2 rows).u
  let v := (FAEST.convertExpandedRows 2 rows).columns
  have henc : encBitString macDraftConsRowLen (dCorr + u) = macDraftConsWitnessWord := by
    rw [hCorr, ← normWordBits_eq_encBitString, normWordBits]
    exact List.take_append_of_le_length le_rfl
  have hdec :
      wordConsDecWitBit (fun _ => macDraftConsRowLen) (fun _ w => w) n
          (dCorr + (FAEST.convertExpandedRows 2 rows).u) = .issue ⟨[], []⟩ := by
    change wordROMConservationWitnessDecoder.decode
      (encBitString macDraftConsRowLen (dCorr + u)) = _
    rw [henc, macDraftConsWitnessWord, wordROMConservationWitnessDecoder.decode_enc]
  have hTrue :
      romDraftConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (bound n) stmt
          (wordConsDecWitBit (fun _ => macDraftConsRowLen) (fun _ w => w) n
            (dCorr + (FAEST.convertExpandedRows 2 rows).u)) = true := by
    rw [hdec]
    simp [stmt, romDraftConservationRel]
  have hcomp := wordMACCheckRel_complete (fun _ => macDraftConsRowLen)
    (wordConsDecWitBit (fun _ => macDraftConsRowLen) (fun _ w => w))
    (fun n ck => romDraftConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
      (Conservation.pairScheme S Conservation.wordTag n) (bound n))
    (macDraftConsRel S bound)
    (fun _ ck s w => by
      dsimp only [macDraftConsRel, wordConsDecWitBit]
      rw [wordROMDraftStmtDecoder.decode_enc s, encBitString_apply])
    n ck stmt rows dCorr hTrue delta
  change wordVOLECheckRelBit 2 (fun _ => macDraftConsRowLen) (fun _ => 2) encWordROMDraftStmt
      (wordMACCheckRel (fun _ => macDraftConsRowLen) (macDraftConsRel S bound)) n ck stmt _ dCorr
      (encProd (encProd encBits encBits) encBits
        ((encBitString macDraftConsRowLen (v 0), encBitString macDraftConsRowLen (v 1)),
          macDraftConsWitnessWord))
      delta = true
  rw [← henc]
  exact hcomp

-- Positive query-bounded instantiation at `ε_rel = 1 / 4` (`d = 2`, `Q_FS = 1`, `m_proof = 2`,
-- `comLen n = n`): yields `≤ neg n + 3 / 4` and eventually `< 1`.
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      (∀ n, Game.succProbability
        (romUnextractedDraftConservationWordGame 2 (fun n => n) (fun n => n)
          (fun _ => macDraftConsRowLen) (fun _ => 2) (fun _ w => w) macChalToIdx
          (wordMACCheckRel (fun _ => macDraftConsRowLen) (macDraftConsRel S (fun _ => 16)))
          S draftWordPolicy (fun _ => 16) toyROMDraftConsWordAdv n).eval ≤
          neg n + (3 : ℝ≥0) / 4) ∧
      ∃ N : ℕ, ∀ n ≥ N, Game.succProbability
        (romUnextractedDraftConservationWordGame 2 (fun n => n) (fun n => n)
          (fun _ => macDraftConsRowLen) (fun _ => 2) (fun _ w => w) macChalToIdx
          (wordMACCheckRel (fun _ => macDraftConsRowLen) (macDraftConsRel S (fun _ => 16)))
          S draftWordPolicy (fun _ => 16) toyROMDraftConsWordAdv n).eval < 1 := by
  have hMain :=
    romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError
      S hS idHash computableInPolyTime_idHash collisionResistant_idHash
      draftWordPolicy isPPT_draftWordPolicy (fun _ => 16) (ComputableInPolyTime.const 16)
      2 (fun n => n) (fun n => n) (fun _ => macDraftConsRowLen) (fun _ => 2)
      ComputableInPolyTime.id' ComputableInPolyTime.id'
      (ComputableInPolyTime.const macDraftConsRowLen) (ComputableInPolyTime.const 2)
      (by simpa [inv_pow] using negligible_inv_two_pow)
      (fun _ w => w) (fun _ w => w)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
      macChalToIdx computableInPolyTime_macChalToIdx
      (wordMACCheckRel (fun _ => macDraftConsRowLen) (macDraftConsRel S (fun _ => 16)))
      (computableInPolyTime_wordMACCheckRel (fun _ => macDraftConsRowLen)
        (ComputableInPolyTime.const macDraftConsRowLen) (macDraftConsRel S (fun _ => 16))
        (computableInPolyTime_macDraftConsRel S (fun _ => 16) (ComputableInPolyTime.const 16)))
      (ε_rel := fun _ => (1 : ℝ≥0) / 4)
      (fun n ck => wordMACCheckRel_sound_error (fun _ => macDraftConsRowLen)
        (wordConsDecWitBit (fun _ => macDraftConsRowLen) (fun _ w => w))
        (fun n ck => romDraftConservationRel (Conservation.wordNoteCom idHash n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) 16)
        (macDraftConsRel S (fun _ => 16))
        (fun _ ck s u => by
          dsimp only [macDraftConsRel, wordConsDecWitBit]
          rw [wordROMDraftStmtDecoder.decode_enc s, encBitString_apply])
        n ck)
      toyROMDraftConsWordAdv isOraclePPT_toyROMDraftConsWordAdv
      (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (.const 2) (.const 1) (.const 1)
      (fun n _ _ => isCostBounded_toyROMDraftConsWordAdv_verify n _)
      (fun n _ _ => isCostBounded_toyROMDraftConsWordAdv_op .leaf n _)
      (fun n _ _ => isCostBounded_toyROMDraftConsWordAdv_op .fs n _)
  rcases hMain with ⟨neg, hneg, hbound⟩
  have hnorm : ((1 + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 4) = (3 : ℝ≥0) / 4 := by norm_num
  have hle : ∀ n, Game.succProbability
      (romUnextractedDraftConservationWordGame 2 (fun n => n) (fun n => n)
        (fun _ => macDraftConsRowLen) (fun _ => 2) (fun _ w => w) macChalToIdx
        (wordMACCheckRel (fun _ => macDraftConsRowLen) (macDraftConsRel S (fun _ => 16)))
        S draftWordPolicy (fun _ => 16) toyROMDraftConsWordAdv n).eval ≤
        neg n + (3 : ℝ≥0) / 4 := fun n => by
    simpa only [hnorm] using hbound n
  refine ⟨neg, hneg, hle, ?_⟩
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hneg.eventually_le_inv_polynomial (.const 8)
    (fun _ => by decide)))
  refine ⟨N, fun n hn => ?_⟩
  have hleReal : ((neg n : ℝ≥0) : ℝ) ≤ 1 / 8 := by simpa using hN n hn
  have hnn : neg n ≤ (1 : ℝ≥0) / 8 := by exact_mod_cast hleReal
  exact (hle n).trans_lt (lt_of_le_of_lt (add_le_add hnn le_rfl)
    (by norm_num : (1 : ℝ≥0) / 8 + (3 : ℝ≥0) / 4 < 1))

private def rejectAllCheckRel (_ : ℕ) (_ _ : List Bool) (_ : Fin 2 → List Bool)
    (_ _ _ : List Bool) : Bool :=
  false

-- Boundary check at `ε_rel = 0`: when `VOLEITHSoundnessError` vanishes (`rejectAllCheckRel`),
-- `romUnextractedDraftConservationWordGame` advantage is `Negligible` rather than `< 1`.
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Negligible (fun n => Game.succProbability
      (romUnextractedDraftConservationWordGame 2 (fun n => n) (fun n => n)
        (fun _ => macDraftConsRowLen) (fun _ => 2) (fun _ w => w) macChalToIdx
        rejectAllCheckRel S draftWordPolicy (fun _ => 16) toyROMDraftConsWordAdv n).eval) := by
  have hMain :=
    romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError
      S hS idHash computableInPolyTime_idHash collisionResistant_idHash
      draftWordPolicy isPPT_draftWordPolicy (fun _ => 16) (ComputableInPolyTime.const 16)
      2 (fun n => n) (fun n => n) (fun _ => macDraftConsRowLen) (fun _ => 2)
      ComputableInPolyTime.id' ComputableInPolyTime.id'
      (ComputableInPolyTime.const macDraftConsRowLen) (ComputableInPolyTime.const 2)
      (by simpa [inv_pow] using negligible_inv_two_pow)
      (fun _ w => w) (fun _ w => w)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
      macChalToIdx computableInPolyTime_macChalToIdx
      rejectAllCheckRel (ComputableInPolyTime.const false)
      (ε_rel := fun _ => 0)
      (fun n ck stmt rows dCorr preMsg _ => by
        have hEmpty : {delta : BitString 2 |
            wordVOLECheckRelBit 2 (fun _ => macDraftConsRowLen) (fun _ => 2)
              encWordROMDraftStmt rejectAllCheckRel n ck stmt
              (FAEST.convertExpandedRows 2
                (FAEST.verifierRows rows
                  (wordChalToIdxBit 2 (fun _ => 2) macChalToIdx n delta))).columns
              dCorr preMsg delta = true} = ∅ := by
          ext delta
          simp [wordVOLECheckRelBit, rejectAllCheckRel]
        rw [hEmpty]
        simp)
      toyROMDraftConsWordAdv isOraclePPT_toyROMDraftConsWordAdv
      (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (.const 2) (.const 1) (.const 1)
      (fun n _ _ => isCostBounded_toyROMDraftConsWordAdv_verify n _)
      (fun n _ _ => isCostBounded_toyROMDraftConsWordAdv_op .leaf n _)
      (fun n _ _ => isCostBounded_toyROMDraftConsWordAdv_op .fs n _)
  rcases hMain with ⟨neg, hneg, hbound⟩
  refine negligible_of_le hneg fun n => ?_
  simpa using hbound n

end CslibFrontierTests.Crypto.AnonymousTokenDraftROBridgePolyTime
