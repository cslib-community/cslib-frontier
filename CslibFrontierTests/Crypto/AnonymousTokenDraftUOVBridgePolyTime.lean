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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridgePolyTime
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete and asymptotic tests for `DraftUOVBridgePolyTime`

Tests:
1. Canonical decoder round-trips and truncated-word boundaries (`wordPairDecoder`,
   `draftQueryDecoder`).
2. A concrete PPT `WordIssuerPolicy`, concrete `toyWordROMScheme`, honest and forging
   `WordDraftROMExtractedAdversary` instances, uniform strict-PPT preservation via
   `isOraclePPT_romDraftBridgeAdversaryWord`, and exact `PMF` law equality via
   `eval_romDraftBridgeAdversaryWord_eq` and `eval_romDraftExtractedConservationWordGame_eq`
   (`0` honest, `1` forger, and `0` at the `(V4)` `bound = 0` boundary).
3. Asymptotic instantiations of
   `negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable` and
   `negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.IssuerBridge
open Cslib.Crypto.AnonymousToken.DraftUOVBridge
open Cslib.Crypto.Protocols
open Cslib.Crypto.UOV.HashAndSign
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

namespace CslibFrontierTests.Crypto.AnonymousTokenDraftUOVBridgePolyTime

/-! ### 1. Decoder round-trips and malformed-word boundaries -/

private def sampleIssueDraftReq : DraftIssueRequest (List Bool) (List Bool) (List Bool) :=
  { ticket := 0, nullifier := [false], commitment := [true], opening := [false, true] }

private def sampleSpendDraftReq :
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true], nullifier := [false], debit := 1, changeCommitment := [true, false],
    oldCredit := 1, oldOpening := [false], oldRefund := 0, signature := [true],
    newNullifier := [true, true], newCredit := 0, newOpening := [true] }

example :
    wordPairDecoder.decode (encWordPair ([true, false], [false, true])) =
      ([true, false], [false, true]) :=
  wordPairDecoder.decode_enc _

example :
    draftQueryDecoder.decode (encDraftQuery (.agreeIssue [true] [false])) =
      .agreeIssue [true] [false] :=
  draftQueryDecoder.decode_enc _

example :
    draftQueryDecoder.decode (encDraftQuery (.issue sampleIssueDraftReq)) =
      .issue sampleIssueDraftReq :=
  draftQueryDecoder.decode_enc _

example :
    draftQueryDecoder.decode (encDraftQuery (.spend sampleSpendDraftReq)) =
      .spend sampleSpendDraftReq :=
  draftQueryDecoder.decode_enc _

example :
    (∀ ctx hint, encDraftQuery (.agreeIssue ctx hint) ≠ [false]) ∧
      draftQueryDecoder.decode [false] = .agreeIssue [] [] := by
  refine ⟨?_, ?_⟩
  · intro ctx hint h
    have hlen : 2 ≤ (encDraftQuery (.agreeIssue ctx hint)).length := by
      change 2 ≤ (encSum (encProd encBits encBits)
        (encSum encDraftIssueRequest encDraftSpendRequest) (.inl (ctx, hint))).length
      enc_len
    have : (encDraftQuery (.agreeIssue ctx hint)).length = 1 := congrArg List.length h
    omega
  · simp [draftQueryDecoder, Decoder.map, Decoder.sum, Decoder.pair, Decoder.bits]
    rfl

/-! ### 2. Concrete PPT policy, `toyWordROMScheme`, honest / forger / `bound = 0` games -/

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
        pure (if hint = [true] then some 1 else none, ())
      chooseRefund := fun _ _ _ _ => fun () => pure (some 0, ()) }

-- Positive and negative policy agreement boundary (`hint = [true]` vs `hint = [false]`).
example :
    ((draftWordPolicy.policy 0 []).agreeIssue [true] [true]).run () = pure (some 1, ()) ∧
      ((draftWordPolicy.policy 0 []).agreeIssue [true] [false]).run () = pure (none, ()) :=
  ⟨rfl, rfl⟩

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
      have hcond := ComputableInPolyTime.decide_eq' hhint (ComputableInPolyTime.const [true])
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
    simpa [draftWordPolicy, StateT.run] using hcomp.isPPTOn
  chooseRefund := (ComputableInPolyTime.const (some 0, ())).isPPTOn
  policyGrowth_polyBounded := PolyBounded.const 0
  agreeIssue_state_le := by intro _ _ _ _ _ _ _; simp
  chooseRefund_state_le := by intro _ _ _ _ _ _ _ _; simp

private noncomputable def toyWordROMScheme (_ : ℕ) :
    ROMSignature.Scheme (List Bool) Unit (List Bool) (List Bool) (List Bool) (BitString 1) where
  keyGen := PMF.pure ([], ())
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign _ m _ := do
    let d ← OracleComp.query m
    pure (encBitString 1 d)
  verify _ m sig := do
    let d ← OracleComp.query m
    pure (decide (encBitString 1 d = sig))

private def toyVerifyQuery (_ : ℕ) (_ m _ : List Bool) : List Bool := m

private def toyVerifyCheck (_ : ℕ) (_ _ sig d : List Bool) : Bool := decide (d = sig)

private theorem computableInPolyTime_toyVerifyQuery :
    ComputableInPolyTime (fun p => toyVerifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_toyVerifyCheck :
    ComputableInPolyTime (fun p => toyVerifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool :=
  ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))

private theorem toyVerify_eq (n : ℕ) (pk m sig : List Bool) :
    (toyWordROMScheme n).verify pk m sig = (do
      let d ← OracleComp.query (toyVerifyQuery n pk m sig)
      pure (toyVerifyCheck n pk m sig (encBitString 1 d))) := rfl

private theorem toySigBound_holds (n : ℕ) (keys : List Bool × Unit)
    (_ : keys ∈ (toyWordROMScheme n).keyGen.support) (msg : List Bool) (coins : Unit)
    (_ : coins ∈ ((toyWordROMScheme n).signCoins keys.2 msg).support)
    (cache : List (List Bool × BitString 1)) (sig : List Bool)
    (cache' : List (List Bool × BitString 1))
    (hsig : (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (BitString 1))
      ((toyWordROMScheme n).sign keys.2 msg coins)).run cache).support) :
    sig.length ≤ 1 := by
  simp only [toyWordROMScheme, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨⟨d, _⟩, _, hfin⟩ := hsig
  rcases Prod.mk.inj hfin with ⟨rfl, -⟩
  simp [encBitString_apply]

private def honestDraftUOVWordAdv : WordDraftROMExtractedAdversary := fun n _ => do
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (false, encDraftQuery (.agreeIssue [true] [true]))
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (false, encDraftQuery (.issue
        { ticket := 0, nullifier := [false],
          commitment := Conservation.wordNoteCom idHash n [] [false] [true] 1 [true],
          opening := [true] }))
  return [true]

private theorem isOraclePPT_honestDraftUOVWordAdv :
    IsOraclePPT encBits honestDraftUOVWordAdv := by
  have h1 : IsOraclePPTOn (Operation := Bool) (encProd encUnary encBits) encBits
      (fun _ => List.take 16 <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (false, encDraftQuery (.agreeIssue [true] [true]))) :=
    IsOraclePPTOn.query_take false
      (ComputableInPolyTime.const (encDraftQuery (.agreeIssue [true] [true])))
      (ComputableInPolyTime.const 16)
  have hc : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        encDraftQuery (.issue
          { ticket := 0, nullifier := [false],
            commitment := Conservation.wordNoteCom idHash p.1.1 [] [false] [true] 1 [true],
            opening := [true] }))
      (encProd (encProd encUnary encBits) encBits) encBits := by
    have hcom : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          Conservation.wordNoteCom idHash p.1.1 [] [false] [true] 1 [true])
        (encProd (encProd encUnary encBits) encBits) encBits :=
      (Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash).comp
        ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.const [])).prod
          (ComputableInPolyTime.const (Conservation.ComInput.mk [false] [true] 1 [true])))
    have hreq : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          ({ ticket := 0, nullifier := [false],
             commitment := Conservation.wordNoteCom idHash p.1.1 [] [false] [true] 1 [true],
             opening := [true] } : DraftIssueRequest (List Bool) (List Bool) (List Bool)))
        (encProd (encProd encUnary encBits) encBits) encDraftIssueRequest := by
      fun_prop
    have hs := (ComputableInPolyTime.sumInr (encProd encBits encBits)
      (encSum encDraftIssueRequest encDraftSpendRequest)).comp
      ((ComputableInPolyTime.sumInl encDraftIssueRequest encDraftSpendRequest).comp hreq)
    simpa only [encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Function.comp_apply] using
      ComputableInPolyTime.encoding_comp hs
  have h2 := IsOraclePPTOn.query_take false hc (ComputableInPolyTime.const 16)
  simpa only [honestDraftUOVWordAdv, bind_pure_comp, bind_assoc] using
    (h1.bind_with (h2.map (ComputableInPolyTime.const [true]))).isOraclePPT

private def forgerDraftUOVWordAdv : WordDraftROMExtractedAdversary := fun n inp => do
  let ck := (wordPairDecoder.decode inp).2
  let com := Conservation.wordNoteCom idHash n ck [false] [true] 1 [false]
  let d ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (true, Conservation.wordTag com 0)
  let _ ← List.take 16 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (false, encDraftQuery (.spend
        { ctx := [true], nullifier := [false], debit := 1,
          changeCommitment := Conservation.wordNoteCom idHash n ck [true] [true] 0 [false],
          oldCredit := 1, oldOpening := [false], oldRefund := 0, signature := d,
          newNullifier := [true], newCredit := 0, newOpening := [false] }))
  return [true]

private theorem isOraclePPT_forgerDraftUOVWordAdv :
    IsOraclePPT encBits forgerDraftUOVWordAdv := by
  have hck : ComputableInPolyTime (fun p : ℕ × List Bool => (wordPairDecoder.decode p.2).2)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp (wordPairDecoder.computableInPolyTime.comp (.snd _ _))
  have hcom : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        Conservation.wordNoteCom idHash p.1 (wordPairDecoder.decode p.2).2 [false] [true] 1 [false])
      (encProd encUnary encBits) encBits :=
    (Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash).comp
      (((ComputableInPolyTime.fst _ _).prod hck).prod
        (ComputableInPolyTime.const (Conservation.ComInput.mk [false] [true] 1 [false])))
  have htag : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        Conservation.wordTag
          (Conservation.wordNoteCom idHash p.1 (wordPairDecoder.decode p.2).2 [false] [true] 1
            [false]) 0)
      (encProd encUnary encBits) encBits :=
    Conservation.computableInPolyTime_wordTag.comp (hcom.prod (ComputableInPolyTime.const 0))
  have h1 := IsOraclePPTOn.query_take true htag (ComputableInPolyTime.const 1)
  have hck2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (wordPairDecoder.decode p.1.2).2)
      (encProd (encProd encUnary encBits) encBits) encBits :=
    hck.comp (ComputableInPolyTime.fst _ _)
  have hsreq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        encDraftQuery (.spend
          { ctx := [true], nullifier := [false], debit := 1,
            changeCommitment := Conservation.wordNoteCom idHash p.1.1
              (wordPairDecoder.decode p.1.2).2 [true] [true] 0 [false],
            oldCredit := 1, oldOpening := [false], oldRefund := 0, signature := p.2,
            newNullifier := [true], newCredit := 0, newOpening := [false] }))
      (encProd (encProd encUnary encBits) encBits) encBits := by
    have hcc : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          Conservation.wordNoteCom idHash p.1.1 (wordPairDecoder.decode p.1.2).2
            [true] [true] 0 [false])
        (encProd (encProd encUnary encBits) encBits) encBits :=
      (Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash).comp
        ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod hck2).prod
          (ComputableInPolyTime.const (Conservation.ComInput.mk [true] [true] 0 [false])))
    have hreq : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          ({ ctx := [true], nullifier := [false], debit := 1,
             changeCommitment := Conservation.wordNoteCom idHash p.1.1
               (wordPairDecoder.decode p.1.2).2 [true] [true] 0 [false],
             oldCredit := 1, oldOpening := [false], oldRefund := 0, signature := p.2,
             newNullifier := [true], newCredit := 0, newOpening := [false] } :
            DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
        (encProd (encProd encUnary encBits) encBits) encDraftSpendRequest := by
      fun_prop
    have hs := (ComputableInPolyTime.sumInr (encProd encBits encBits)
      (encSum encDraftIssueRequest encDraftSpendRequest)).comp
      ((ComputableInPolyTime.sumInr encDraftIssueRequest encDraftSpendRequest).comp hreq)
    simpa only [encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Function.comp_apply] using
      ComputableInPolyTime.encoding_comp hs
  have h2 := IsOraclePPTOn.query_take false hsreq (ComputableInPolyTime.const 16)
  simpa only [forgerDraftUOVWordAdv, bind_pure_comp, bind_assoc] using
    (h1.bind_with (h2.map (ComputableInPolyTime.const [true]))).isOraclePPT

-- `isOraclePPT_romDraftBridgeAdversaryWord` certificates for both concrete word adversaries.
example :
    IsOraclePPT encBits
      (romDraftBridgeAdversaryWord (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck
        (Conservation.wordNoteCom idHash) Conservation.wordTag draftWordPolicy (fun _ => 16)
        honestDraftUOVWordAdv) :=
  isOraclePPT_romDraftBridgeAdversaryWord
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
    computableInPolyTime_toyVerifyQuery computableInPolyTime_toyVerifyCheck
    (Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash)
    Conservation.computableInPolyTime_wordTag isPPT_draftWordPolicy
    (ComputableInPolyTime.const 16) isOraclePPT_honestDraftUOVWordAdv

example :
    IsOraclePPT encBits
      (romDraftBridgeAdversaryWord (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck
        (Conservation.wordNoteCom idHash) Conservation.wordTag draftWordPolicy (fun _ => 16)
        forgerDraftUOVWordAdv) :=
  isOraclePPT_romDraftBridgeAdversaryWord
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
    computableInPolyTime_toyVerifyQuery computableInPolyTime_toyVerifyCheck
    (Conservation.computableInPolyTime_wordNoteCom computableInPolyTime_idHash)
    Conservation.computableInPolyTime_wordTag isPPT_draftWordPolicy
    (ComputableInPolyTime.const 16) isOraclePPT_forgerDraftUOVWordAdv

-- Honest word adversary wins with probability `0` on both sides of
-- `eval_romDraftExtractedConservationWordGame_eq`.
example (n : ℕ) :
    Game.succProbability
        (romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          draftWordPolicy (fun _ => 16) honestDraftUOVWordAdv n) = 0 ∧
      Game.succProbability
        (romExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          (romDraftBridgeAdversaryWord (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck
            (Conservation.wordNoteCom idHash) Conservation.wordTag draftWordPolicy (fun _ => 16)
            honestDraftUOVWordAdv) n) = 0 := by
  have heq := eval_romDraftExtractedConservationWordGame_eq (fun _ => encBitString 1)
    (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck toyWordROMScheme
    (fun n keys hkeys msg coins hcoins cache sig cache' hsig =>
      toySigBound_holds n keys hkeys msg coins hcoins cache sig cache' hsig)
    (fun _ d => by simp [encBitString_apply]) toyVerify_eq idHash draftWordPolicy (fun _ => 16)
    honestDraftUOVWordAdv n
  have hfalse : ∀ ck,
      romDraftExtractedConservationExperiment (Conservation.wordNoteCom idHash n ck)
        (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
        (draftWordPolicy.policy n ck) 16
        (honestDraftUOVWordAdv.toTyped (encBitString 1) n ck) = PMF.pure false := by
    intro ck
    rw [← PMF.map_const
      (runROMDraftExtractedConservation (Conservation.wordNoteCom idHash n ck)
        (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
        (draftWordPolicy.policy n ck) 16
        (honestDraftUOVWordAdv.toTyped (encBitString 1) n ck)) false]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, cache, ist⟩ hsupp => ?_
    dsimp only [runROMDraftExtractedConservation] at hsupp
    simp only [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨keys, hkeys, pst₀, hpst0, hadv⟩ := hsupp
    dsimp only [honestDraftUOVWordAdv, WordDraftROMExtractedAdversary.toTyped,
      draftWordPolicy, toyWordROMScheme] at hadv
    have castReply :
        ∀ {q₁ q₂ : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
            (List Bool)},
          q₁ = q₂ →
          ∀ {st r c' st'},
            (r, c', st') ∈
              (romDraftExtractedHandler (Conservation.wordNoteCom idHash n ck)
                (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
                (draftWordPolicy.policy n ck) 16 keys (.inl q₁) st).support →
            ∃ r' : draftReply (List Bool) q₂,
              (r', c', st') ∈
                (romDraftExtractedHandler (Conservation.wordNoteCom idHash n ck)
                  (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
                  (draftWordPolicy.policy n ck) 16 keys (.inl q₂) st).support := by
      intro q₁ q₂ hq _ r _ _ hr; subst hq; exact ⟨r, hr⟩
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      Bool.false_eq_true, ↓reduceIte] at hadv
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Function.comp_apply, PMF.bind_map,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hadv
    obtain ⟨⟨_, c₁, st₁⟩, hq1, ⟨_, c₂, st₂⟩, hq2, hret⟩ := hadv
    dsimp only [Prod.map, id_eq] at hq2 hret
    rcases Prod.mk.inj hret with ⟨-, hst⟩
    rcases Prod.mk.inj hst with ⟨-, rfl⟩
    obtain ⟨_, hq1⟩ := castReply (draftQueryDecoder.decode_enc _) hq1
    obtain ⟨_, hq2⟩ := castReply (draftQueryDecoder.decode_enc _) hq2
    simp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind, StateT.run_lift] at hq1
    simp only [draftWordPolicy, StateT.run, ↓reduceIte, ProbComp.eval_pure] at hq1
    simp only [StateT.pure, Pure.pure, agreeIssueTransition, PMF.monad_bind_eq_bind,
      PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hq1
    rcases hq1 with ⟨-, rfl, rfl⟩
    simp only [romDraftExtractedHandler, romDraftStep, acceptDraftIssue, List.nil_append,
      List.getElem?_cons_zero, List.not_mem_nil, not_false_eq_true, le_rfl, Nat.reduceLT,
      true_and] at hq2
    by_cases hcom :
        Conservation.wordNoteCom idHash n ck [false] [true] 1 [true] =
          Conservation.wordNoteCom idHash n [] [false] [true] 1 [true]
    · simp only [hcom, ↓reduceIte, Conservation.Request.signedMessage, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind, PMF.mem_support_bind_iff] at hq2
      obtain ⟨⟨sig?, _⟩, -, hfin2⟩ := hq2
      cases sig?
      · simp only [StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hfin2
        rcases Prod.mk.inj hfin2 with ⟨-, hcs2⟩
        rcases Prod.mk.inj hcs2 with ⟨rfl, rfl⟩
        simp [Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
          Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]
      · simp only [commitDraftIssue, StateT.run, StateT.pure, Pure.pure,
          PMF.pure_map, PMF.mem_support_pure_iff] at hfin2
        rcases Prod.mk.inj hfin2 with ⟨-, hcs2⟩
        rcases Prod.mk.inj hcs2 with ⟨rfl, rfl⟩
        simp [Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
          Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]
    · simp only [hcom, ↓reduceIte, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.pure_map, PMF.mem_support_pure_iff] at hq2
      rcases Prod.mk.inj hq2 with ⟨-, hcs2⟩
      rcases Prod.mk.inj hcs2 with ⟨rfl, rfl⟩
      simp [Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
        Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]
  have hgame :
      romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
        draftWordPolicy (fun _ => 16) honestDraftUOVWordAdv n = PMF.pure false := by
    dsimp only [romDraftExtractedConservationWordGame]
    simp [hfalse]
  have hzero : Game.succProbability
      (romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
        draftWordPolicy (fun _ => 16) honestDraftUOVWordAdv n) = 0 := by
    simp [Game.succProbability, hgame]
  exact ⟨hzero, by rw [← heq]; exact hzero⟩

private theorem forgerDraftUOVWordAdv_experiment_eq_true (n : ℕ) (ck : List Bool) :
    romDraftExtractedConservationExperiment (Conservation.wordNoteCom idHash n ck)
      (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
      (draftWordPolicy.policy n ck) 16
      (forgerDraftUOVWordAdv.toTyped (encBitString 1) n ck) = PMF.pure true := by
  rw [← PMF.map_const
    (runROMDraftExtractedConservation (Conservation.wordNoteCom idHash n ck)
      (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
      (draftWordPolicy.policy n ck) 16
      (forgerDraftUOVWordAdv.toTyped (encBitString 1) n ck)) true]
  refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, cache, ist⟩ hsupp => ?_
  dsimp only [runROMDraftExtractedConservation] at hsupp
  simp only [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨keys, hkeys, pst₀, hpst0, hadv⟩ := hsupp
  dsimp only [forgerDraftUOVWordAdv, WordDraftROMExtractedAdversary.toTyped] at hadv
  simp only [wordPairDecoder.decode_enc, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, Bool.false_eq_true, ↓reduceIte] at hadv
  have castReply :
      ∀ {q₁ q₂ : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool)},
        q₁ = q₂ →
        ∀ {st r c' st'},
          (r, c', st') ∈
            (romDraftExtractedHandler (Conservation.wordNoteCom idHash n ck)
              (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
              (draftWordPolicy.policy n ck) 16 keys (.inl q₁) st).support →
          ∃ r' : draftReply (List Bool) q₂,
            (r', c', st') ∈
              (romDraftExtractedHandler (Conservation.wordNoteCom idHash n ck)
                (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
                (draftWordPolicy.policy n ck) 16 keys (.inl q₂) st).support := by
    intro q₁ q₂ hq _ r _ _ hr; subst hq; exact ⟨r, hr⟩
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Function.comp_apply,
    PMF.bind_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hadv
  obtain ⟨⟨d, c₁, st₁⟩, hq1, ⟨_, c₂, st₂⟩, hq2, hret⟩ := hadv
  dsimp only [Prod.map, id_eq] at hq2 hret
  rcases Prod.mk.inj hret with ⟨-, hst⟩
  rcases Prod.mk.inj hst with ⟨-, rfl⟩
  simp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind, StateT.run_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq1
  obtain ⟨⟨d', c₁'⟩, hd, rfl, rfl, rfl⟩ := hq1
  rw [ROMSignature.run_oracle_of_lookup_eq_none rfl, PMF.mem_support_bind_iff] at hd
  simp only [PMF.mem_support_pure_iff] at hd
  obtain ⟨d'', -, hde⟩ := hd
  rcases Prod.mk.inj hde with ⟨rfl, rfl⟩
  have hor :
      ((ROMSignature.oracle (BitString 1)
          (Conservation.wordTag (Conservation.wordNoteCom idHash n ck [false] [true] 1 [false])
            0)).run
          [(Conservation.wordTag (Conservation.wordNoteCom idHash n ck [false] [true] 1 [false]) 0,
            d)]) =
        PMF.pure
          (d,
            [(Conservation.wordTag
                (Conservation.wordNoteCom idHash n ck [false] [true] 1 [false]) 0, d)]) :=
    ROMSignature.run_oracle_of_lookup_eq_some (by simp only [List.lookup, beq_self_eq_true])
  obtain ⟨_, hq2⟩ := castReply (draftQueryDecoder.decode_enc _) hq2
  have htake : (List.take 1 (encBitString 1 d)) = encBitString 1 d := by
    simp [encBitString_apply]
  simp only [romDraftExtractedHandler, romDraftStep, htake, romDraftSpendPreCond,
    DraftSpendRequest.withinRange, Credit.target, Conservation.hasSpentNullifier,
    Nat.reduceLT, Nat.reduceAdd, List.any_nil, Bool.not_false, and_self, decide_true,
    Bool.true_and, ↓reduceIte] at hq2
  simp only [StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
    PMF.mem_support_bind_iff] at hq2
  obtain ⟨⟨ok, _⟩, hver, hchk⟩ := hq2
  simp only [pairROMScheme, toyWordROMScheme, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    hor, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hver
  rcases hver with ⟨hok, rfl⟩
  simp only [decide_true] at hok
  subst hok
  have hpol :
      ((draftWordPolicy.policy n ck).chooseRefund [true] [false] 1
          (Conservation.wordNoteCom idHash n ck [true] [true] 0 [false])).run pst₀ =
        (pure (some 0, ()) : ProbComp (Option ℕ × Unit)) := by
    simp [draftWordPolicy, StateT.run]
  simp only [↓reduceIte, StateT.run_bind, StateT.run_lift, hpol, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    acceptedSpendRefund, Nat.reduceLT] at hchk
  simp only [DraftSpendRequest.toSpendRequest, Conservation.Request.signedMessage, pairROMScheme,
    toyWordROMScheme, commitDraftSpend, StateT.run_pure, PMF.map_bind,
    PMF.mem_support_bind_iff] at hchk
  obtain ⟨⟨sig?, _⟩, hms, hfin⟩ := hchk
  cases sig? with
  | none =>
      simp only [StateT.run_bind, StateT.run_pure, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hms
      rcases hms with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, hno, -⟩
      cases hno
  | some _ =>
      simp only [StateT.run, StateT.pure, Pure.pure, PMF.pure_map,
        PMF.mem_support_pure_iff] at hfin
      rcases hfin with ⟨-, rfl, rfl⟩
      simp only [Prod.mk.injEq] at hret
      obtain ⟨rfl, -⟩ := hret
      simp [Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
        Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]

-- Forging word adversary wins with probability `1` at `bound = 16` on both sides of
-- `eval_romDraftExtractedConservationWordGame_eq`.
example (n : ℕ) :
    Game.succProbability
        (romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          draftWordPolicy (fun _ => 16) forgerDraftUOVWordAdv n) = 1 ∧
      Game.succProbability
        (romExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          (romDraftBridgeAdversaryWord (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck
            (Conservation.wordNoteCom idHash) Conservation.wordTag draftWordPolicy (fun _ => 16)
            forgerDraftUOVWordAdv) n) = 1 := by
  have heq := eval_romDraftExtractedConservationWordGame_eq (fun _ => encBitString 1)
    (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck toyWordROMScheme
    (fun n keys hkeys msg coins hcoins cache sig cache' hsig =>
      toySigBound_holds n keys hkeys msg coins hcoins cache sig cache' hsig)
    (fun _ d => by simp [encBitString_apply]) toyVerify_eq idHash draftWordPolicy (fun _ => 16)
    forgerDraftUOVWordAdv n
  have hgame :
      romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
        draftWordPolicy (fun _ => 16) forgerDraftUOVWordAdv n = PMF.pure true := by
    dsimp only [romDraftExtractedConservationWordGame]
    simp [forgerDraftUOVWordAdv_experiment_eq_true]
  have hone : Game.succProbability
      (romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
        draftWordPolicy (fun _ => 16) forgerDraftUOVWordAdv n) = 1 := by
    simp [Game.succProbability, hgame]
  exact ⟨hone, by rw [← heq]; exact hone⟩

private theorem bound_zero_draftAccepted_nil (n : ℕ) (ck : List Bool)
    (keys : List Bool × Unit) (pst₀ : Unit) (ctx : List Bool)
    (cache : List (List Bool × BitString 1))
    (ist : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Unit)
    (hrun : (ctx, cache, ist) ∈ (ProbOracleComp.runWith
      (romDraftExtractedHandler (Conservation.wordNoteCom idHash n ck)
        (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
        (draftWordPolicy.policy n ck) 0 keys)
      ((forgerDraftUOVWordAdv.toTyped (encBitString 1) n ck) (encWordPair (keys.1, ck)))
      ([], ⟨pst₀, [], [], []⟩)).support) :
    ist.accepted = [] := by
  refine ProbOracleComp.runWith_invariant
    (romDraftExtractedHandler (Conservation.wordNoteCom idHash n ck)
      (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
      (draftWordPolicy.policy n ck) 0 keys)
    (fun s => s.2.accepted = []) (fun q s hs a s' hstep => ?_)
    ((forgerDraftUOVWordAdv.toTyped (encBitString 1) n ck) (encWordPair (keys.1, ck)))
    ([], ⟨pst₀, [], [], []⟩) rfl ctx (cache, ist) hrun
  rcases q with q | msg
  · rcases q with ⟨_, _⟩ | ireq | sreq
    · simp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind,
        StateT.run_lift] at hstep
      simp only [StateT.run, StateT.pure, Pure.pure, PMF.monad_bind_eq_bind,
        PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      obtain ⟨⟨⟨amt?, _⟩, _⟩, _, -, -, rfl⟩ := hstep
      cases amt? <;> exact hs
    · simp only [romDraftExtractedHandler, romDraftStep, acceptDraftIssue] at hstep
      cases hpi : s.2.pending[ireq.ticket]? with
      | none =>
          simp only [hpi, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
            PMF.mem_support_pure_iff] at hstep
          rcases hstep with ⟨-, -, rfl⟩; exact hs
      | some agreed =>
          simp only [hpi, Nat.not_lt_zero, and_false, false_and, ↓reduceIte, StateT.run_pure,
            PMF.monad_pure_eq_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hstep
          rcases hstep with ⟨-, -, rfl⟩; exact hs
    · have hpre : romDraftSpendPreCond (Conservation.wordNoteCom idHash n ck) 0
          sreq s.2.accepted = false := by
        simp [romDraftSpendPreCond, DraftSpendRequest.withinRange]
      simp only [romDraftExtractedHandler, romDraftStep, hpre, Bool.false_eq_true, ↓reduceIte,
        StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hstep
      rcases hstep with ⟨-, -, rfl⟩; exact hs
  · simp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind, StateT.run_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    obtain ⟨⟨d, cache'⟩, -, -, -, rfl⟩ := hstep; exact hs

-- `(V4)` boundary check: changing only `bound` from `16` to `0` drops `forgerDraftUOVWordAdv`'s
-- win probability from `1` to `0` on both sides of `eval_romDraftExtractedConservationWordGame_eq`.
example (n : ℕ) :
    Game.succProbability
        (romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          draftWordPolicy (fun _ => 0) forgerDraftUOVWordAdv n) = 0 ∧
      Game.succProbability
        (romExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          (romDraftBridgeAdversaryWord (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck
            (Conservation.wordNoteCom idHash) Conservation.wordTag draftWordPolicy (fun _ => 0)
            forgerDraftUOVWordAdv) n) = 0 := by
  have heq := eval_romDraftExtractedConservationWordGame_eq (fun _ => encBitString 1)
    (fun _ _ => 1) (fun _ => 1) toyVerifyQuery toyVerifyCheck toyWordROMScheme
    (fun n keys hkeys msg coins hcoins cache sig cache' hsig =>
      toySigBound_holds n keys hkeys msg coins hcoins cache sig cache' hsig)
    (fun _ d => by simp [encBitString_apply]) toyVerify_eq idHash draftWordPolicy (fun _ => 0)
    forgerDraftUOVWordAdv n
  have hfalse : ∀ ck,
      romDraftExtractedConservationExperiment (Conservation.wordNoteCom idHash n ck)
        (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
        (draftWordPolicy.policy n ck) 0
        (forgerDraftUOVWordAdv.toTyped (encBitString 1) n ck) = PMF.pure false := by
    intro ck
    rw [← PMF.map_const
      (runROMDraftExtractedConservation (Conservation.wordNoteCom idHash n ck)
        (pairROMScheme (toyWordROMScheme n) Conservation.wordTag)
        (draftWordPolicy.policy n ck) 0
        (forgerDraftUOVWordAdv.toTyped (encBitString 1) n ck)) false]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, cache, ist⟩ hsupp => ?_
    dsimp only [runROMDraftExtractedConservation] at hsupp
    simp only [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨keys, _, pst₀, _, hrun⟩ := hsupp
    have hacc := bound_zero_draftAccepted_nil n ck keys pst₀ ctx cache ist hrun
    simp [hacc, Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
      Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]
  have hzero : Game.succProbability
      (romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
        draftWordPolicy (fun _ => 0) forgerDraftUOVWordAdv n) = 0 := by
    have hgame :
        romDraftExtractedConservationWordGame (fun _ => encBitString 1) toyWordROMScheme idHash
          draftWordPolicy (fun _ => 0) forgerDraftUOVWordAdv n = PMF.pure false := by
      dsimp only [romDraftExtractedConservationWordGame]
      simp [hfalse]
    simp [Game.succProbability, hgame]
  exact ⟨hzero, by rw [← heq]; exact hzero⟩

/-! ### 3. Asymptotic word-level `detScheme` and `saltedScheme` headlines -/

example (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordDetScheme sys) idHash draftWordPolicy (fun _ => 16) forgerDraftUOVWordAdv n)) :=
  negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    sys hPR hPS idHash computableInPolyTime_idHash collisionResistant_idHash
    draftWordPolicy isPPT_draftWordPolicy (fun _ => 16) (ComputableInPolyTime.const 16)
    forgerDraftUOVWordAdv isOraclePPT_forgerDraftUOVWordAdv

example (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordSaltedScheme sys id) idHash draftWordPolicy (fun _ => 16) forgerDraftUOVWordAdv n)) :=
  negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
    sys id ComputableInPolyTime.id' (by simpa [inv_pow] using negligible_inv_two_pow) hPR hPS
    idHash computableInPolyTime_idHash collisionResistant_idHash
    draftWordPolicy isPPT_draftWordPolicy (fun _ => 16) (ComputableInPolyTime.const 16)
    forgerDraftUOVWordAdv isOraclePPT_forgerDraftUOVWordAdv

end CslibFrontierTests.Crypto.AnonymousTokenDraftUOVBridgePolyTime
