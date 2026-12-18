/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.DraftCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.DraftROBridge`

Defines the word-level unextracted draft-issuer ROM game
(`romUnextractedDraftConservationWordGame`), proves exact `PMF` equivalence between
`extractedDraftAdversaryWordOfROM` and `DraftROBridge.extractedDraftAdversaryOfROM`
(`eval_runWith_romDraftToExtracted_eq`), and derives the conditional single-repetition transfer
bound `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`
(not the cited end-to-end VOLE-ACT security theorem: as `accept_le_of_soundnessError` shows, at
constant `d`, any statement with a non-witness in the image of `decWit` is accepted with
probability at most `2 ^ d * ε_rel n` for every prover; multi-repetition soundness remains open
under #7068).

## Main definitions

* `romUnextractedDraftConservationHandlerWord`, `runROMUnextractedDraftConservationWord`,
  `romUnextractedDraftConservationWordGame`: word-level unextracted ROM draft-issuer game.

## Main results

* `eval_runWith_romDraftToExtracted_eq`: exact `PMF` law equality equating
  `(extractedDraftAdversaryWordOfROM ... A).toTyped` with `extractedDraftAdversaryOfROM` on any
  external draft-issuer oracle whose supported replies fit within `replyBound n`.
* `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`:
  conditional single-repetition transfer bound from
  `IssuerBridge.negligible_extractedDraftConservationWordGame` into
  `neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n`.
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE IssuerBridge
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

public section

/-! ### 1. Word-level unextracted ROM draft-issuer game -/

/-- Word-level random-oracle and draft-issuer handler for the unextracted anonymous-token
draft-issuer conservation experiment. -/
@[expose] noncomputable def romUnextractedDraftConservationHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ((op : ROMWordOp × List Bool) →
      WordVOLETraceState d ×
        ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState →
      ProbComp (List Bool ×
        (WordVOLETraceState d ×
          ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)))
  | ⟨.sign, arg⟩, ⟨roSt, srv⟩ =>
      let qTyped := wordROMDraftQueryToTyped d (comLen n) (rowLen n)
        (wordROMDraftQueryDecoder.decode arg)
      match romDraftGate (bound n) keys.1 qTyped srv with
      | none => do
          let out ← romDraftBypass (Sig := List Bool) (policy.policy n ck) qTyped srv
          pure (encROMDraftReplyFor qTyped out.1, (roSt, out.2))
      | some (stmt, _) => do
          let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
            normDraftStmt checkRel n ck (encWordROMDraftStmt stmt)
            (match wordROMDraftQueryDecoder.decode arg with
              | .agreeIssue _ _ => ⟨[], [], [], [], []⟩
              | .issue r => r.proof
              | .spend r => r.proof)
            roSt
          if vRes.1 = true then do
            let out ← romDraftAcceptReal Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
              keys qTyped srv
            pure (encROMDraftReplyFor qTyped out.1, (vRes.2, out.2))
          else
            pure (encROMDraftReplyFor qTyped (romDraftReject qTyped), (vRes.2, srv))
  | ⟨.leaf, arg⟩, ⟨roSt, srv⟩ => do
      let outSt ← memoizeLeafWord d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1
      pure (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), srv))
  | ⟨.fs, arg⟩, ⟨roSt, srv⟩ => do
      let outSt ← memoizeFSWord d comLen rowLen chalLen normDraftStmt n
        (wordFSQueryDecoder.decode arg) roSt.2
      pure (outSt.1, ((roSt.1, outSt.2), srv))

/-- Execute a word-level draft-issuer ROM adversary `A` against
`romUnextractedDraftConservationHandlerWord` at commitment key `ck` and security parameter `n`. -/
@[expose] noncomputable def runROMUnextractedDraftConservationWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let pst₀ ← (policy.policy n ck).init
  let ⟨targetCtx, _, finalSrv⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys)).run (([], []), ⟨pst₀, [], [], []⟩)
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Word-level unextracted anonymous-token draft-issuer conservation game in the random oracle
model: samples commitment key `ck ← BitString.sampleList n`, runs
`runROMUnextractedDraftConservationWord`, and checks `romConservationAccept`. -/
@[expose] noncomputable def romUnextractedDraftConservationWordGame
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S policy bound A n ck
  pure (romConservationAccept run)

/-! ### 2. Exact PMF correspondences and conditional single-repetition transfer bound -/

private theorem eval_voleithVerifyWord_draftStmt_eq
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck : List Bool)
    (stmt : ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt) :
    PMF.map
        (fun x : Bool × WordVOLETraceState d =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2))
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normDraftStmt checkRel n ck (encWordROMDraftStmt stmt) prf roSt).eval =
      (((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          stmt (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
          Protocols.VOLE.voleithMemoizeProg).run
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt)).eval := by
  have hv := eval_voleithVerifyWord_eq wordROMDraftStmtDecoder d sdLen comLen rowLen
    chalLen expand chalToIdx checkRel n ck (encWordROMDraftStmt stmt) prf roSt hs
  have hstmt : wordROMDraftStmtDecoder.decode (encWordROMDraftStmt stmt) = stmt :=
    wordROMDraftStmtDecoder.decode_enc stmt
  have hfun : (fun s => encWordROMDraftStmt s) = ⇑encWordROMDraftStmt := rfl
  rw [hstmt, hfun] at hv
  exact hv

private noncomputable def romUnextractedDraftTypedStep
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ROMWordOp × List Bool →
      StateT
        (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
          (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
          (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)
        PMF (List Bool) :=
  fun q s =>
    ProbOracleComp.runWith
      (fun qT stT => ProbComp.eval
        ((romDraftOracleProg (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          (bound n) keys qT).run stT))
      (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q) s

private theorem eval_runROMUnextractedDraftConservation_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      S policy bound A n ck).eval =
    (runROMUnextractedDraftConservation (wordExpandBit sdLen rowLen expand n)
      (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
      (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  unfold runROMUnextractedDraftConservationWord runROMUnextractedDraftConservation
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hmem
  refine PMF.bind_congr_on_support ((policy.policy n ck).init).eval _ _ fun pst₀ _ => ?_
  simp only [romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte, romDraftAdversaryToTyped,
    WordROMDraftConservationAdversary.atKey]
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  have hBisim := runWith_romVOLEWord_bisim wordROMDraftStmtDecoder
    d sdLen comLen rowLen chalLen n
    (fun q s => (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel S policy bound n ck keys q s).eval)
    (romUnextractedDraftTypedStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel S policy
      bound n ck keys)
    (fun arg roSt srv hs a roSt' srv' ha => by
      dsimp only [romUnextractedDraftConservationHandlerWord] at ha
      cases hgate : romDraftGate (bound n) keys.1
          (wordROMDraftQueryToTyped d (comLen n) (rowLen n) (wordROMDraftQueryDecoder.decode arg))
          srv with
      | none =>
        rw [hgate] at ha
        supp_cases ha
        exact hs
      | some sp =>
        rw [hgate] at ha
        supp_cases ha [apply_ite ProbComp.eval]
        all_goals
          exact (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
            normDraftStmt normDraftStmt_idem checkRel n ck _ _ roSt hs ‹_›).1)
    (fun arg roSt srv hs => by
      dsimp only [romUnextractedDraftTypedStep]
      simp only [romUnextractedDraftConservationHandlerWord, romDraftWordToTypedHandler,
        romDraftOracleProg, Protocols.VOLE.verifyGatedHandlerProg, StateT.run,
        repWordVOLETraceState, runWith_norm, pmf_norm]
      cases hq : wordROMDraftQueryDecoder.decode arg with
      | agreeIssue ctx hint =>
        simp only [wordROMDraftQueryToTyped, romDraftGate, repWordVOLETraceState, pmf_norm,
          PMF.map, Function.comp_def, Prod.map, id_eq]
      | issue r =>
        dsimp only [wordROMDraftQueryToTyped]
        cases hgate : romDraftGate (bound n) keys.1
            (.issue ⟨r.ticket, r.commitment, wordProofToTyped d (comLen n) (rowLen n) r.proof⟩)
            srv with
        | none =>
          simp only [repWordVOLETraceState, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
        | some sp =>
          have hprfEq : sp.2 = wordProofToTyped d (comLen n) (rowLen n) r.proof := by
            dsimp only [romDraftGate] at hgate
            cases hpen : srv.pending[r.ticket]? with
            | none => simp [hpen] at hgate
            | some ag =>
              rw [hpen] at hgate
              dsimp only at hgate
              split_ifs at hgate
              exact congrArg Prod.snd (Option.some.inj hgate).symm
          dsimp only
          rw [hprfEq]
          have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
            chalToIdx checkRel n ck sp.1 r.proof roSt hs
          dsimp only [repWordVOLETraceState, StateT.run] at hv
          rw [ProbComp.eval_bind, ProbComp.eval_bind, ← hv]
          simp only [pmf_norm, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun vRes => ?_)
          split_ifs <;> simp only [pmf_norm, Prod.map, id_eq, repWordVOLETraceState]
      | spend r =>
        dsimp only [wordROMDraftQueryToTyped]
        cases hgate : romDraftGate (bound n) keys.1
            (.spend ⟨r.ctx, r.nullifier, r.debit, r.changeCommitment,
              wordProofToTyped d (comLen n) (rowLen n) r.proof⟩) srv with
        | none =>
          simp only [repWordVOLETraceState, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
        | some sp =>
          have hprfEq : sp.2 = wordProofToTyped d (comLen n) (rowLen n) r.proof := by
            dsimp only [romDraftGate] at hgate
            split_ifs at hgate
            exact congrArg Prod.snd (Option.some.inj hgate).symm
          dsimp only
          rw [hprfEq]
          have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
            chalToIdx checkRel n ck sp.1 r.proof roSt hs
          dsimp only [repWordVOLETraceState, StateT.run] at hv
          rw [ProbComp.eval_bind, ProbComp.eval_bind, ← hv]
          simp only [pmf_norm, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun vRes => ?_)
          split_ifs <;> simp only [pmf_norm, Prod.map, id_eq, repWordVOLETraceState])
    (fun _ _ _ => by simp only [romUnextractedDraftConservationHandlerWord, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def])
    (fun _ _ _ => by
      simp only [romUnextractedDraftConservationHandlerWord, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map, Function.comp_def]
      rfl)
    (fun _ _ _ => by
      dsimp only [romUnextractedDraftTypedStep]
      simp only [romDraftWordToTypedHandler, romDraftOracleProg,
        Protocols.VOLE.verifyGatedHandlerProg, StateT.run, runWith_norm, pmf_norm,
        Function.comp_def, PMF.map])
    (fun _ _ _ => by
      dsimp only [romUnextractedDraftTypedStep]
      simp only [romDraftWordToTypedHandler, romDraftOracleProg,
        Protocols.VOLE.verifyGatedHandlerProg, StateT.run, runWith_norm, pmf_norm,
        Function.comp_def, PMF.map])
    (A n (encWordPair (keys.1, ck))) ⟨pst₀, [], [], []⟩
  have hmap := congrArg
    (PMF.map fun x : List Bool × _ × _ =>
      ({ publicKey := keys.1, targetCtx := x.1, acceptedQueries := x.2.2.accepted } :
        ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool))) hBisim
  unfold romUnextractedDraftTypedStep at hmap
  rw [PMF.map_comp] at hmap
  simpa only [StateT.run, ProbComp.eval_pure, PMF.map, Function.comp_def, Prod.map, id_eq] using
    hmap

/-- Budget- and query-length-indexed state bisimulation for `FunctionOracleComp`: when every
query `q` with `q.2.length ≤ Q` from an invariant state at step `k < Q` maps via `rep` to `h₂`
and preserves `inv (k + 1)`, `runWith h₁` maps via `rep` to `runWith h₂` along any `Q`-bounded
program. -/
private theorem runWith_map_state_of_budget_invariant
    {Op α σ₁ σ₂ : Type}
    (h₁ : Op × List Bool → StateT σ₁ PMF (List Bool))
    (h₂ : Op × List Bool → StateT σ₂ PMF (List Bool))
    (rep : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop) (Q : ℕ)
    (hstep : ∀ k q s, k < Q → q.2.length ≤ Q → inv k s →
      PMF.map (Prod.map id rep) (h₁ q s) = h₂ q (rep s) ∧
      ∀ a s', (a, s') ∈ (h₁ q s).support → inv (k + 1) s')
    {prog : FunctionOracleComp Op α} {rem : ℕ}
    (hqb : prog.IsQueryBounded rem)
    (hql : prog.QueriesSatisfy (fun q => q.2.length ≤ Q))
    {k : ℕ} (hk : k + rem ≤ Q) {s : σ₁} (hs : inv k s) :
    PMF.map (Prod.map id rep) (ProbOracleComp.runWith h₁ prog s) =
      ProbOracleComp.runWith h₂ prog (rep s) := by
  induction hqb generalizing k s with
  | pure a rem =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
  | liftBind q cont rem _ ih =>
    obtain ⟨hqSat, hqlCont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hql
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero] at hk ⊢
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map,
        Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun x => by
        simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.map, Function.comp_def] using
          ih x (hqlCont x) hk hs)
    | inr q =>
      simp only [Sum.elim_inr] at hk hqSat ⊢
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map,
        Function.comp_def, StateT.run]
      dsimp only [Bind.bind, StateT.bind]
      obtain ⟨hEq, hInvNext⟩ := hstep k q s (by omega) hqSat hs
      have hEq' : ((h₁ q s).bind fun x => PMF.pure (x.1, rep x.2)) = h₂ q (rep s) := by
        simpa only [PMF.map, Prod.map, id_eq, Function.comp_def] using hEq
      rw [← hEq']
      simp only [pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hmem => ?_
      simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.map, Function.comp_def,
        StateT.run] using ih ans (hqlCont ans) (by omega) (hInvNext ans s' hmem)

private noncomputable def romDraftToExtractedLhsStep {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ) (n : ℕ) (ck pk : List Bool)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State)) :
    ROMWordOp × List Bool →
      StateT
        ((WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State)
        PMF (List Bool) :=
  fun q ⟨⟨roSt, sh⟩, extSt⟩ =>
    PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
      (ProbOracleComp.runWith
        (fun r ext => ProbOracleComp.runWith oracle
          (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
            ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
        (romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound (n, encWordPair (pk, ck)) q (roSt, sh)) extSt)

private noncomputable def romDraftToExtractedRhsStep {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck pk : List Bool)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State)) :
    ROMWordOp × List Bool →
      StateT
        ((Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
            (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State)
        PMF (List Bool) :=
  fun q ⟨⟨roSt, sh⟩, extSt⟩ =>
    ProbOracleComp.runWith
      (fun qTyped s =>
        PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consDraftToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
              (bound n) pk qTyped).run s.1) s.2))
      (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q) ((roSt, sh), extSt)

/-- Straight-line witness decoding matches `extractWitnessFromTrace` under `wordConsDecWitBit`. -/
private theorem wordROMConservationWitness_extract_eq (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (n : ℕ)
    (roSt : WordVOLETraceState d) (prf : WordVOLEITHProof) :
    wordROMConservationWitnessDecoder.decode
        (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1 prf) =
      Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n)
        (repWordVOLETraceState d sdLen comLen rowLen chalLen
          wordROMDraftStmtDecoder.decode n roSt).1
        (wordProofToTyped d (comLen n) (rowLen n) prf) := by
  simpa only [repWordVOLETraceState, Protocols.VOLE.extractWitnessFromTrace,
    wordDecWitBit, wordConsDecWitBit, encBitString_apply] using
    congrArg wordROMConservationWitnessDecoder.decode
      (extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand decWit n roSt.1 prf)

/-- Shared verify-then-branch bisimulation and invariant-preservation step used by both the
`.issue` and `.spend` branches of `eval_runWith_romDraftToExtracted_eq`. -/
private theorem draftVerifyBranch_bisim {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck : List Bool)
    (stmt : ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d)
    (extInvNext : State → Prop)
    (hroInv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt)
    (lhs : Bool × WordVOLETraceState d →
      PMF ((List Bool × WordVOLETraceState d ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State))
    (rhs : Bool × Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) →
      PMF (List Bool ×
        (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
            (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State))
    (hEq : ∀ vRes,
      PMF.map (fun x => (x.1.1,
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.1.2.1, x.1.2.2), x.2)) (lhs vRes) =
      rhs (vRes.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
        wordROMDraftStmtDecoder.decode n vRes.2))
    (hInv : ∀ vRes a ro' sh' ext',
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n vRes.2 →
      ((a, ro', sh'), ext') ∈ (lhs vRes).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n ro' ∧ extInvNext ext') :
    ((voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftStmt
        checkRel n ck (encWordROMDraftStmt stmt) prf roSt).eval.bind fun vRes =>
          PMF.map (fun x => (x.1.1,
              (repWordVOLETraceState d sdLen comLen rowLen chalLen
                wordROMDraftStmtDecoder.decode n x.1.2.1, x.1.2.2), x.2)) (lhs vRes)) =
      ((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          stmt (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
        Protocols.VOLE.voleithMemoizeProg
        (repWordVOLETraceState d sdLen comLen rowLen chalLen
          wordROMDraftStmtDecoder.decode n roSt)).eval.bind rhs ∧
      ∀ a st', (a, st') ∈
        ((voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftStmt
          checkRel n ck (encWordROMDraftStmt stmt) prf roSt).eval.bind fun vRes =>
            PMF.map (fun x => (x.1.1, x.1.2, x.2)) (lhs vRes)).support →
        WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n st'.1.1 ∧
          extInvNext st'.2 := by
  have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
    chalToIdx checkRel n ck stmt prf roSt hroInv
  dsimp only [StateT.run] at hv
  constructor
  · rw [← hv]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun vRes _ => ?_
    simpa only [PMF.map, Function.comp_def] using hEq vRes
  · intro a ⟨⟨ro', sh'⟩, ext'⟩ hm
    simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨vRes, hvMem, ⟨⟨⟨a₁, ro₁, sh₁⟩, ext₁⟩, hcont, hEq'⟩⟩
    simp only [Prod.mk.injEq] at hEq'
    rcases hEq' with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    have hro1 := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
      normDraftStmt normDraftStmt_idem checkRel n ck _ prf roSt hroInv hvMem).1
    exact hInv vRes a₁ ro₁ sh₁ ext₁ hro1 hcont

/-- Exact simulation equality at bit-string word instances: for any query-bounded
`WordROMDraftConservationAdversary` `A` and any external `DraftQuery` oracle whose supported
replies along invariant states fit within `replyBound n`, running
`(extractedDraftAdversaryWordOfROM ... A).toTyped n ck pk` against `oracle` has the exact same
joint `PMF` law as running `DraftROBridge.extractedDraftAdversaryOfROM ...` against `oracle`. -/
theorem eval_runWith_romDraftToExtracted_eq {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool)
    (hpkLen : pk.length ≤ pkBound n)
    {Q argDecBound : ℕ}
    (hAqb : (A n (encWordPair (pk, ck))).IsQueryBounded Q)
    (hAql : (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q))
    (hArgDec : ∀ w : List Bool, w.length ≤ Q →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode w)).length ≤ argDecBound)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop) (extSt : State)
    (hExtInit : extInv 0 extSt)
    (hExtMono : ∀ k s, extInv k s → extInv (k + 1) s)
    (hExtAgree : ∀ k ctx hint s ans s', k < Q → extInv k s →
      (encProd encBits encBits (ctx, hint)).length ≤ argDecBound →
      (ans, s') ∈ (oracle (.agreeIssue ctx hint) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encIssueAgreement ans).length ≤ replyBound n)
    (hExtIssue : ∀ k ireq s ans s', k < Q → extInv k s →
      ireq.commitment.length ≤ argDecBound →
      (ans, s') ∈ (oracle (.issue ireq) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encBits ans).length ≤ replyBound n)
    (hExtSpend : ∀ k sreq s ans s', k < Q → extInv k s →
      (encProd encBits (encProd encBits (encProd encNat encBits))
        (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argDecBound →
      (ans, s') ∈ (oracle (.spend sreq) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encSpendReply ans).length ≤ replyBound n) :
    ProbOracleComp.runWith oracle
      ((extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A).toTyped n ck pk) extSt =
    ProbOracleComp.runWith oracle
      (extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      extSt := by
  dsimp only [WordDraftAdversary.toTyped, extractedDraftAdversaryWordOfROM,
    extractedDraftAdversaryOfROM]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret]
  simp only [romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte, romDraftAdversaryToTyped,
    WordROMDraftConservationAdversary.atKey]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate]
  have hdecPair : wordPairDecoder.decode (encWordPair (pk, ck)) = (pk, ck) :=
    wordPairDecoder.decode_enc (pk, ck)
  let rep :
      (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State →
      (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
          (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
          (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
        ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State :=
    fun ⟨⟨roSt, sh⟩, s⟩ =>
      ((repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n roSt,
        sh), s)
  let inv : ℕ →
      (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State →
      Prop :=
    fun k ⟨⟨roSt, _⟩, s⟩ =>
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt ∧ extInv k s
  have hBisim := runWith_map_state_of_budget_invariant
    (romDraftToExtractedLhsStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      bound replyBound n ck pk oracle)
    (romDraftToExtractedRhsStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      bound n ck pk oracle)
    rep inv Q ?_ hAqb hAql (k := 0) (by omega)
    (s := ((([], []), ⟨[], [], []⟩), extSt))
    ⟨by simp [WordTraceLenInv], hExtInit⟩
  · have hmap := congrArg (PMF.map fun x : List Bool × _ => (x.1, x.2.2)) hBisim
    have hRep0 : rep ((([], []), ⟨[], [], []⟩), extSt) = ((([], []), ⟨[], [], []⟩), extSt) := by
      simp [rep]
    rw [hRep0] at hmap
    unfold romDraftToExtractedLhsStep romDraftToExtractedRhsStep at hmap
    rw [PMF.map_comp] at hmap
    simpa only [rep, StateT.run, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hmap
  · intro k ⟨op, arg⟩ ⟨⟨roSt, sh⟩, s⟩ hk hargLen ⟨hroInv, hsInv⟩
    cases op with
    | sign =>
      have hqdec := hArgDec arg hargLen
      dsimp only [romDraftToExtractedLhsStep, romDraftToExtractedRhsStep, romDraftVOLEHandlerWord,
        draftSignBranchWord, romDraftWordToTypedHandler, rep]
      rw [hdecPair]
      cases hq : wordROMDraftQueryDecoder.decode arg with
      | agreeIssue ctx hint =>
        simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          encSum_inl, List.length_cons] at hqdec
        have hctxHint : (encProd encBits encBits (ctx, hint)).length ≤ argDecBound := by omega
        dsimp only [draftAgreeBranchWord, wordROMDraftQueryToTyped]
        simp only [consDraftToExtractedInner, encDraftReplyFor, StateT.run,
          runWith_norm, pmf_norm, PMF.map, Function.comp_def]
        rw [draftQueryDecoder.decode_enc]
        simp only [pmf_norm]
        constructor
        · refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hm => ?_
          obtain ⟨_, hlen⟩ := hExtAgree k ctx hint s ans s' hk hsInv hctxHint hm
          dsimp only [draftReply] at ans hlen ⊢
          rw [List.take_of_length_le hlen, (Decoder.option issueAgreementDecoder).decode_enc]
          cases ans <;> rfl
        · intro a ⟨⟨ro', sh'⟩, ext'⟩ hm
          supp_cases hm with ⟨⟨ans, ext''⟩, hmO, hfin⟩
          obtain ⟨hsInv', _⟩ := hExtAgree k ctx hint s ans ext'' hk hsInv hctxHint hmO
          rcases hfin with ⟨_, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨hroInv, hsInv'⟩
      | issue ireq =>
        simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          encSum_inr, encSum_inl, List.length_cons] at hqdec
        have hcomLen : ireq.commitment.length ≤ argDecBound := by
          enc_len [encWordROMDraftIssueRequest_apply] at hqdec ⊢
        dsimp only [draftIssueBranchWord, draftIssueExtractWord, wordROMDraftQueryToTyped]
        simp only [consDraftToExtractedInner, encROMDraftReplyFor, StateT.run,
          runWith_norm, pmf_norm]
        cases hpen : sh.pending[ireq.ticket]? with
        | none =>
          simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
          refine ⟨trivial, fun a ⟨⟨ro', sh'⟩, ext'⟩ hm => ?_⟩
          supp_cases hm
          exact ⟨hroInv, hExtMono k _ hsInv⟩
        | some agreed =>
          dsimp only
          split_ifs with hcond
          · dsimp only [draftVerifyStep, wordDraftStmt, StateT.run]
            simp only [runWith_norm, pmf_norm, PMF.map_bind]
            refine draftVerifyBranch_bisim d sdLen comLen rowLen chalLen expand chalToIdx checkRel
              n ck ⟨pk, .issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩⟩ ireq.proof roSt
              (extInv (k + 1)) hroInv _ _
              (fun vRes => ?_) (fun vRes a ro' sh' ext' hro1 hcont => ?_)
            · by_cases hok : vRes.1 = true
              · simp only [hok, ↓reduceIte]
                rw [← wordROMConservationWitness_extract_eq d sdLen comLen rowLen chalLen expand
                  decWit n roSt ireq.proof]
                cases wordROMConservationWitnessDecoder.decode
                    (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n
                      roSt.1 ireq.proof) with
                | spend _ => simp only [runWith_norm, pmf_norm]
                | issue w =>
                  simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def]
                  rw [draftQueryDecoder.decode_enc]
                  simp only [encDraftReplyFor, pmf_norm]
                  refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, ext'⟩ hmO => ?_
                  obtain ⟨_, hlen⟩ := hExtIssue k ⟨ireq.ticket, ireq.commitment, w.nullifier,
                    w.opening⟩ s ans ext' hk hsInv hcomLen hmO
                  dsimp only [draftReply] at ans hlen ⊢
                  rw [List.take_of_length_le hlen, (Decoder.option Decoder.bits).decode_enc]
                  cases ans <;> simp only [runWith_norm, pmf_norm]
              · simp only [eq_false hok, ite_false, runWith_norm, pmf_norm]
            · by_cases hok : vRes.1 = true
              · simp only [hok, ↓reduceIte] at hcont
                cases hw : wordROMConservationWitnessDecoder.decode
                    (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n
                      roSt.1 ireq.proof) with
                | spend _ =>
                  rw [hw] at hcont
                  supp_cases hcont [runWith_norm]
                  exact ⟨hro1, hExtMono k _ hsInv⟩
                | issue w =>
                  rw [hw] at hcont
                  simp only [runWith_norm, pmf_norm] at hcont
                  rw [draftQueryDecoder.decode_enc] at hcont
                  supp_cases hcont [runWith_norm] with ⟨⟨ans, ext''⟩, hmO, hfin⟩
                  obtain ⟨hsInv', _⟩ := hExtIssue k ⟨ireq.ticket, ireq.commitment, w.nullifier,
                    w.opening⟩ s ans ext'' hk hsInv hcomLen hmO
                  cases hdec : (Decoder.option Decoder.bits).decode
                      ((encDraftReplyFor (.issue _) ans).take (replyBound n)) <;>
                    rw [hdec] at hfin <;> supp_cases hfin [runWith_norm] <;> exact ⟨hro1, hsInv'⟩
              · simp only [eq_false hok, ite_false] at hcont
                supp_cases hcont [runWith_norm]
                exact ⟨hro1, hExtMono k _ hsInv⟩
          · simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
            refine ⟨trivial, fun a ⟨⟨ro', sh'⟩, ext'⟩ hm => ?_⟩
            supp_cases hm
            exact ⟨hroInv, hExtMono k _ hsInv⟩
      | spend sreq =>
        simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          encSum_inr, List.length_cons] at hqdec
        have hspendLen : (encProd encBits (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤
            argDecBound := by
          enc_len [encWordROMDraftSpendRequest_apply] at hqdec ⊢
        dsimp only [draftSpendBranchWord, draftSpendExtractWord, wordROMDraftQueryToTyped]
        simp only [consDraftToExtractedInner, encROMDraftReplyFor, StateT.run,
          runWith_norm, pmf_norm]
        split_ifs with hcond
        · dsimp only [draftVerifyStep, wordDraftStmt, StateT.run]
          simp only [runWith_norm, pmf_norm, PMF.map_bind]
          refine draftVerifyBranch_bisim d sdLen comLen rowLen chalLen expand chalToIdx checkRel
            n ck ⟨pk, .spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩⟩
            sreq.proof roSt (extInv (k + 1)) hroInv _ _
            (fun vRes => ?_) (fun vRes a ro' sh' ext' hro1 hcont => ?_)
          · by_cases hok : vRes.1 = true
            · simp only [hok, ↓reduceIte]
              rw [← wordROMConservationWitness_extract_eq d sdLen comLen rowLen chalLen expand
                decWit n roSt sreq.proof]
              cases wordROMConservationWitnessDecoder.decode
                  (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n
                    roSt.1 sreq.proof) with
              | issue _ => simp only [runWith_norm, pmf_norm]
              | spend w =>
                simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def]
                rw [draftQueryDecoder.decode_enc]
                simp only [encDraftReplyFor, pmf_norm]
                refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, ext'⟩ hmO => ?_
                obtain ⟨_, hlen⟩ := hExtSpend k
                  ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment,
                    w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                    w.newNullifier, w.newCredit, w.newOpening⟩
                  s ans ext' hk hsInv hspendLen hmO
                dsimp only [draftReply] at ans hlen ⊢
                rw [List.take_of_length_le hlen, (Decoder.option spendReplyDecoder).decode_enc]
                cases ans <;> simp only [runWith_norm, pmf_norm]
            · simp only [eq_false hok, ite_false, runWith_norm, pmf_norm]
          · by_cases hok : vRes.1 = true
            · simp only [hok, ↓reduceIte] at hcont
              cases hw : wordROMConservationWitnessDecoder.decode
                  (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n
                    roSt.1 sreq.proof) with
              | issue _ =>
                rw [hw] at hcont
                supp_cases hcont [runWith_norm]
                exact ⟨hro1, hExtMono k _ hsInv⟩
              | spend w =>
                rw [hw] at hcont
                simp only [runWith_norm, pmf_norm] at hcont
                rw [draftQueryDecoder.decode_enc] at hcont
                supp_cases hcont [runWith_norm] with ⟨⟨ans, ext''⟩, hmO, hfin⟩
                obtain ⟨hsInv', _⟩ := hExtSpend k
                  ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment,
                    w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                    w.newNullifier, w.newCredit, w.newOpening⟩
                  s ans ext'' hk hsInv hspendLen hmO
                cases hdec : (Decoder.option spendReplyDecoder).decode
                    ((encDraftReplyFor (.spend _) ans).take (replyBound n)) <;>
                  rw [hdec] at hfin <;> supp_cases hfin [runWith_norm] <;> exact ⟨hro1, hsInv'⟩
            · simp only [eq_false hok, ite_false] at hcont
              supp_cases hcont [runWith_norm]
              exact ⟨hro1, hExtMono k _ hsInv⟩
        · simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
          refine ⟨trivial, fun a ⟨⟨ro', sh'⟩, ext'⟩ hm => ?_⟩
          supp_cases hm
          exact ⟨hroInv, hExtMono k _ hsInv⟩
    | leaf =>
      dsimp only [romDraftToExtractedLhsStep, romDraftToExtractedRhsStep, romDraftVOLEHandlerWord,
        romDraftWordToTypedHandler, rep]
      simp only [consDraftToExtractedInner, Protocols.VOLE.voleithMemoizeProg, StateT.run,
        OracleComp.sumHandler, RandomOracle.zoomStateT, repWordVOLETraceState,
        runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      constructor
      · rw [← eval_memoizeLeafWord_eq d sdLen comLen n ((wordLeafQueryDecoder d).decode arg)
          roSt.1]
        simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hroInv.1 houtSt
        rw [encBitString_apply, BitString.ofFn_ofList hlen.2.1,
          encBitString_apply, BitString.ofFn_ofList hlen.2.2.1]
      · intro a ⟨⟨ro', sh'⟩, ext'⟩ hm
        supp_cases hm with ⟨outSt, houtSt, h1⟩
        rcases h1 with ⟨_, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨⟨(memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hroInv.1 houtSt).1, hroInv.2⟩,
          hExtMono k _ hsInv⟩
    | fs =>
      dsimp only [romDraftToExtractedLhsStep, romDraftToExtractedRhsStep, romDraftVOLEHandlerWord,
        romDraftWordToTypedHandler, rep]
      simp only [consDraftToExtractedInner, Protocols.VOLE.voleithMemoizeProg, StateT.run,
        OracleComp.sumHandler, RandomOracle.zoomStateT, repWordVOLETraceState,
        runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      constructor
      · unfold normDraftStmt
        rw [← eval_memoizeFSWord_eq wordROMDraftStmtDecoder d comLen rowLen chalLen n
          (wordFSQueryDecoder.decode arg) roSt.2 fun q0 d0 hm => (hroInv.2 q0 d0 hm).1]
        simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeFSWord_support d comLen rowLen chalLen normDraftStmt
          normDraftStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hroInv.2 houtSt
        rw [encBitString_apply, BitString.ofFn_ofList hlen.2.1]
      · intro a ⟨⟨ro', sh'⟩, ext'⟩ hm
        supp_cases hm with ⟨outSt, houtSt, h1⟩
        rcases h1 with ⟨_, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨⟨hroInv.1, (memoizeFSWord_support d comLen rowLen chalLen normDraftStmt
          normDraftStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hroInv.2 houtSt).1⟩,
          hExtMono k _ hsInv⟩

/-- Derives a uniform unary polynomial-time reply-length cap `replyBound` (together with uniform
query-count/decoded-argument/policy-step bounds) covering all supported `draftIssuerOracle` replies
for any `IsOraclePPT` adversary `A` when `ck.length ≤ n` and `keys ∈ S.keyGen n`. -/
private theorem exists_draftReply_polyBound
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A) :
    ∃ (pkBound Q argDecBound pStep replyBound : ℕ → ℕ),
      ComputableInPolyTime replyBound encUnary encUnary ∧
      (∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) ∧
      (∀ n pk ck, pk.length ≤ pkBound n → ck.length ≤ n →
        (A n (encWordPair (pk, ck))).IsQueryBounded (Q n) ∧
        (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q n)) ∧
      (∀ n w, w.length ≤ Q n →
        (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode w)).length ≤ argDecBound n) ∧
      (∀ n pk sk ck pst₀, (pk, sk) ∈ (S.keyGen n).eval.support → ck.length ≤ n →
        pst₀ ∈ (policy.policy n ck).init.eval.support →
        ∀ k (ist : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
            PolicyState),
          k < Q n →
          (encP ist.policyState).length ≤ (encP pst₀).length + k * pStep n →
          ist.pending.length ≤ k →
          (∀ (com : List Bool → List Bool → ℕ → List Bool → List Bool) (b : ℕ) ctx hint ans ist',
            (encProd encBits encBits (ctx, hint)).length ≤ argDecBound n →
            (ans, ist') ∈ (((draftIssuerOracle com Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b
              (pk, sk) (.agreeIssue ctx hint)).run ist).eval).support →
            ((encP ist'.policyState).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
              ist'.pending.length ≤ k + 1) ∧
            (encSilentOption encIssueAgreement ans).length ≤ replyBound n) ∧
          (∀ (com : List Bool → List Bool → ℕ → List Bool → List Bool) (b : ℕ) ireq ans ist',
            ireq.commitment.length ≤ argDecBound n →
            (ans, ist') ∈ (((draftIssuerOracle com Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b
              (pk, sk) (.issue ireq)).run ist).eval).support →
            ((encP ist'.policyState).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
              ist'.pending.length ≤ k + 1) ∧
            (encSilentOption encBits ans).length ≤ replyBound n) ∧
          (∀ (com : List Bool → List Bool → ℕ → List Bool → List Bool) (b : ℕ) sreq ans ist',
            (encProd encBits (encProd encBits (encProd encNat encBits))
              (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤
              argDecBound n →
            (ans, ist') ∈ (((draftIssuerOracle com Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b
              (pk, sk) (.spend sreq)).run ist).eval).support →
            ((encP ist'.policyState).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
              ist'.pending.length ≤ k + 1) ∧
            (encSilentOption encSpendReply ans).length ≤ replyBound n)) := by
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  obtain ⟨sigBound, hsigPoly, hsigRaw⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨sC, sD, hsigBoundPoly⟩ := hsigPoly.polyBounded_length.exists_le
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨dc, dd, hdecBound⟩ :=
    wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨iC, iD, hinitLen⟩ := hpolicy.init.length_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  obtain ⟨tC, tD, htagLen⟩ := Conservation.computableInPolyTime_wordTag.polyBounded_length.exists_le
  let pkBound : ℕ → ℕ := fun n => cpk * (n + 1) ^ dpk
  let inLenMax : ℕ → ℕ := fun n => n + (2 * pkBound n + 2 * n + 2) + 2
  let Q : ℕ → ℕ := fun n => qC * (inLenMax n) ^ qD
  let argDecBound : ℕ → ℕ := fun n => dc * (Q n + 1) ^ dd
  let pStep : ℕ → ℕ := fun n => gC * (2 * n + 2 * argDecBound n + 3) ^ gD
  let initMax : ℕ → ℕ := fun n => iC * (2 * n + 2 * n + 3) ^ iD
  let pstMax : ℕ → ℕ := fun n => initMax n + Q n * pStep n
  let polInMax : ℕ → ℕ := fun n =>
    2 * (2 * n + 2 * n + 2) + 2 * (2 * argDecBound n + 2 * pstMax n + 2) + 3
  let agOutMax : ℕ → ℕ := fun n => aC * polInMax n ^ aD
  let rfOutMax : ℕ → ℕ := fun n => rC * polInMax n ^ rD
  let tagInMax : ℕ → ℕ := fun n => 2 * argDecBound n + 2 * rfOutMax n + 4
  let tagOutMax : ℕ → ℕ := fun n => tC * (tagInMax n + 1) ^ tD
  let sigOutMax : ℕ → ℕ := fun n => sC * (2 * n + 2 * (tagOutMax n + 1) + 3) ^ sD
  let rawReply : ℕ → ℕ := fun n =>
    2 * (Q n + 2) + 2 * agOutMax n + 2 * rfOutMax n + 2 * sigOutMax n + 16
  have hrawPoly : PolyBounded (fun n : ℕ => (encUnary n).length) rawReply := by
    have hnat : PolyBounded (fun n : ℕ => n) rawReply := by
      dsimp only [rawReply, sigOutMax, tagOutMax, tagInMax, rfOutMax, agOutMax, polInMax, pstMax,
        initMax, pStep, argDecBound, Q, inLenMax, pkBound]
      growth_poly
    simpa only [encUnary_apply, List.length_replicate] using hnat
  obtain ⟨RB_C, RB_D, hRB⟩ := hrawPoly.exists_le
  let replyBound : ℕ → ℕ := fun n => RB_C * (n + 1) ^ RB_D
  have hreplyPoly : ComputableInPolyTime replyBound encUnary encUnary := by
    dsimp only [replyBound]
    fun_prop
  have hrawLe : ∀ n, rawReply n ≤ replyBound n :=
    fun n => by simpa [encUnary_apply, replyBound] using hRB n
  have hpk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n := by
    intro n pk sk hm
    have hle := hpkRaw n (pk, sk) hm
    dsimp only [pkBound]
    enc_len at hle ⊢
  have hsig : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support →
        sig.length ≤ sigBound n msg.length := fun n pk sk hm msg sig hsigm => by
    simpa [WordSignatureScheme.toSignatureScheme_keyGen, WordSignatureScheme.toSignatureScheme_sign]
      using hsigRaw n (pk, sk) hm msg sig hsigm
  have encNat_len_le : ∀ m : ℕ, (encNat m).length ≤ m := fun m => by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr Nat.lt_two_pow_self
  have hsigLe : ∀ n m, m ≤ tagOutMax n → sigBound n m ≤ sigOutMax n := by
    intro n m hm
    have hb : sigBound n m ≤ sC * ((encNatPair (n, m)).length + 1) ^ sD := by
      simpa only [encUnary_apply, List.length_replicate] using hsigBoundPoly (n, m)
    refine hb.trans ?_
    dsimp only [encNatPair, sigOutMax]
    gcongr sC * ?_ ^ sD
    have hbin : (encNat m).length ≤ m + 1 := (encNat_len_le m).trans (Nat.le_succ m)
    enc_len [encUnary_apply]
  refine ⟨pkBound, Q, argDecBound, pStep, replyBound, hreplyPoly, hpk, ?_, ?_, ?_⟩
  · intro n pk ck hpkL hckL
    have hQle : qC * (n + (encWordPair (pk, ck)).length + 2) ^ qD ≤ Q n := by
      dsimp only [Q, encWordPair, inLenMax]
      gcongr
      enc_len
    obtain ⟨hq1, hq2⟩ := hqb n (encWordPair (pk, ck))
    exact ⟨hq1.mono hQle, hq2.mono fun _ h => h.trans hQle⟩
  · intro n w hw
    refine (hdecBound w).trans ?_
    dsimp only [argDecBound]
    gcongr dc * ?_ ^ dd
    enc_len [encBits_apply]
  · intro n pk sk ck pst₀ hkeys hckL hpst₀ k ist hk hpstK hpenK
    have hpst0Len : (encP pst₀).length ≤ initMax n := by
      refine (hinitLen (n, ck) pst₀ hpst₀).trans ?_
      dsimp only [encParamInput, initMax]
      gcongr iC * ?_ ^ iD
      enc_len [encUnary_apply]
    have hpstBound : (encP ist.policyState).length ≤ pstMax n :=
      hpstK.trans (Nat.add_le_add hpst0Len (Nat.mul_le_mul_right _ hk.le))
    have hstepBound : ∀ w : List Bool, w.length ≤ argDecBound n →
        policyGrowth n w ≤ pStep n := fun w hw => by
      refine (hpgBound (n, w)).trans ?_
      dsimp only [pStep]
      gcongr gC * ?_ ^ gD
      enc_len [encUnary_apply]
    have hnoneLe : ∀ {α : Type} (enc : α ↪ List Bool),
        (encSilentOption enc none).length ≤ replyBound n := fun enc =>
      Nat.le_trans (by simp [encSilentOption, rawReply]) (hrawLe n)
    have hnextPst : ∀ {m : ℕ}, m ≤ (encP ist.policyState).length + pStep n →
        m ≤ (encP pst₀).length + (k + 1) * pStep n := fun hm => by
      rw [Nat.succ_mul]
      omega
    have htagOut : ∀ (c : List Bool) (r : ℕ), c.length ≤ argDecBound n →
        (encNat r).length ≤ rfOutMax n + 1 →
        (Conservation.wordTag c r).length ≤ tagOutMax n := fun c r hc hr => by
      refine (htagLen (c, r)).trans ?_
      dsimp only [tagOutMax, tagInMax, Conservation.encTagPair]
      gcongr tC * ?_ ^ tD
      enc_len
    refine ⟨?_, ?_, ?_⟩
    · intro com b ctx hint ans ist' hch hmem
      rw [run_draftIssuerOracle_agreeIssue] at hmem
      supp_cases hmem with ⟨⟨amt?, pst'⟩, hpol, hfin⟩
      have hpg := hpolicy.agreeIssue_state_le n ck ctx hint ist.policyState (amt?, pst') hpol
      have hg := hstepBound _ hch
      have houtLe : (encProd (encSilentOption encNat) encP (amt?, pst')).length ≤ agOutMax n := by
        refine (hagreeLen ((n, ck), (ctx, hint), ist.policyState) (amt?, pst') hpol).trans ?_
        dsimp only [agOutMax, polInMax, encParamInput]
        gcongr aC * ?_ ^ aD
        enc_len [encUnary_apply] at hch ⊢
      dsimp only at hpg
      cases amt? with
      | none =>
        cases hfin
        dsimp only
        exact ⟨⟨hnextPst (by omega), by omega⟩, hnoneLe encIssueAgreement⟩
      | some amt =>
        cases hfin
        dsimp only
        refine ⟨⟨hnextPst (by omega), ?_⟩, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        refine le_trans ?_ (hrawLe n)
        have hlenTick : (encNat ist.pending.length).length ≤ Q n + 1 :=
          (encNat_len_le _).trans (by omega)
        dsimp only [rawReply, agreeIssueTransition]
        enc_len [encIssueAgreement_apply] at houtLe ⊢
    · intro com b ireq ans ist' hcomL hmem
      rw [run_draftIssuerOracle_issue] at hmem
      cases hacc : acceptDraftIssue com b ireq ist with
      | none =>
        rw [hacc] at hmem
        supp_cases hmem
        exact ⟨⟨hnextPst (by omega), by omega⟩, hnoneLe encBits⟩
      | some creq =>
        rw [hacc] at hmem
        have hmsg : creq.signedMessage Prod.mk = (ireq.commitment, 0) := by
          unfold acceptDraftIssue at hacc
          cases hpen : ist.pending[ireq.ticket]? with
          | none => simp [hpen] at hacc
          | some agreed =>
            simp only [hpen] at hacc
            split_ifs at hacc
            cases Option.some.inj hacc
            rfl
        supp_cases hmem [Conservation.pairScheme, hmsg, commitDraftIssue] with ⟨sig, hsigM, hfin⟩
        cases hfin
        dsimp only
        have hsigOut := (hsig n pk sk hkeys _ sig hsigM).trans
          (hsigLe n _ (htagOut ireq.commitment 0 hcomL ((encNat_len_le 0).trans (Nat.zero_le _))))
        refine ⟨⟨hnextPst (by omega), by omega⟩, le_trans ?_ (hrawLe n)⟩
        dsimp only [rawReply]
        enc_len [encBits_apply]
    · intro com b sreq ans ist' hspL hmem
      have hmem := (congrArg
        (fun p : ProbComp (Option (SpendReply (List Bool)) × _) => (ans, ist') ∈ p.eval.support)
        (run_draftIssuerOracle_spend com Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b (pk, sk)
          sreq ist)).mp hmem
      split_ifs at hmem with hpre
      · supp_cases hmem with ⟨⟨ref?, pst'⟩, hpol, hfin⟩
        have hpg := hpolicy.chooseRefund_state_le n ck sreq.ctx sreq.nullifier sreq.debit
          sreq.changeCommitment ist.policyState (ref?, pst') hpol
        have hg := hstepBound _ hspL
        have houtLe : (encProd (encSilentOption encNat) encP (ref?, pst')).length ≤
            rfOutMax n := by
          refine (hrefundLen ((n, ck), (sreq.ctx, sreq.nullifier, sreq.debit,
            sreq.changeCommitment), ist.policyState) (ref?, pst') hpol).trans ?_
          dsimp only [rfOutMax, polInMax, encParamInput]
          gcongr rC * ?_ ^ rD
          enc_len [encUnary_apply] at hspL ⊢
        dsimp only at hpg
        cases ref? with
        | none =>
          supp_cases hfin
          dsimp only
          exact ⟨⟨hnextPst (by omega), by omega⟩, hnoneLe encSpendReply⟩
        | some ref =>
          dsimp only at hfin
          split_ifs at hfin with hlt
          · supp_cases hfin [Conservation.pairScheme, Conservation.Request.signedMessage,
              DraftSpendRequest.toSpendRequest, commitDraftSpend] with ⟨sig, hsigM, hEq⟩
            cases hEq
            dsimp only
            have hsigOut := (hsig n pk sk hkeys _ sig hsigM).trans
              (hsigLe n _ (htagOut sreq.changeCommitment ref
                (by enc_len at hspL ⊢) (by enc_len at houtLe ⊢)))
            refine ⟨⟨hnextPst (by omega), by omega⟩, le_trans ?_ (hrawLe n)⟩
            dsimp only [rawReply]
            enc_len [encSpendReply_apply, encBits_apply] at houtLe ⊢
          · supp_cases hfin
            dsimp only
            exact ⟨⟨hnextPst (by omega), by omega⟩, hnoneLe encSpendReply⟩
      · supp_cases hmem
        exact ⟨⟨hnextPst (by omega), by omega⟩, hnoneLe encSpendReply⟩

/-- Conditional single-repetition transfer bound (not the cited end-to-end VOLE-ACT security
theorem): if `S` is EUF-CMA, `H` is collision resistant and poly-time, `policy` and `bound` are
efficient, the VOLE parameters are poly-time with negligible `2 ^ (-comLen n)`, the
single-repetition check has `VOLEITHSoundnessError` `ε_rel`, and the `IsOraclePPT` word-level
draft-issuer ROM adversary `A` makes at most `m_proof n` proof-carrying queries (`.issue`/`.spend`,
charging `0` to `.agreeIssue`), `Q_leaf n` leaf queries, and `Q_FS n` Fiat–Shamir queries (each
polynomially bounded), then `romUnextractedDraftConservationWordGame` advantage is bounded by
`neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n` for a negligible function `neg`. The bound is
informative when `((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n < 1`; as `accept_le_of_soundnessError`
shows, at constant depth `d`, any statement with a non-witness in the image of `decWit` is
accepted with probability at most `2 ^ d * ε_rel n` for every prover. Multi-repetition soundness
remains open under #7068. -/
theorem romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible fun n => (2 ^ comLen n)⁻¹)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck,
      Protocols.VOLE.VOLEITHSoundnessError (wordConsDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (romDraftConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (bound n))
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
        (ε_rel n))
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A)
    (m_proof Q_leaf Q_FS : ℕ → ℕ)
    (hmPoly : PolynomiallyBounded m_proof) (hQleafPoly : PolynomiallyBounded Q_leaf)
    (hQFSPoly : PolynomiallyBounded Q_FS)
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romDraftWordVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedDraftConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S policy bound A n).eval ≤
        neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨pkBound, Q, argDecBound, pStep, replyBound, hreplyPoly, hpkBound, hAQ, hArgDec,
    hStepAll⟩ := exists_draftReply_polyBound S policy hpolicy A hA
  let Aext :=
    extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
      checkRel bound replyBound A
  have hAext : IsOraclePPT encBits Aext :=
    isOraclePPT_extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen
      hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
      hbound replyBound hreplyPoly A hA
  have hcb := isCostBounded_romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound
    hm hleaf hfs
  let numPoly : ℕ → ℕ := fun n =>
    (Q_leaf n + m_proof n * (2 ^ d - 1)) *
      (Q_leaf n + m_proof n * (2 ^ d - 1) + 2 ^ d * (Q_FS n + m_proof n))
  let comSlack : ℕ → ℝ≥0 := fun n => (numPoly n : ℝ≥0) / (2 : ℝ≥0) ^ comLen n
  have hExtNeg :
      Negligible (fun n => Game.succProbability
        (ProbComp.eval (extractedDraftConservationWordGame S H policy bound Aext n))) :=
    negligible_extractedDraftConservationWordGame S hS H hH hHCR policy hpolicy bound hbound
      Aext hAext
  refine ⟨fun n =>
      Game.succProbability (extractedDraftConservationWordGame S H policy bound Aext n).eval +
        comSlack n,
    by negligible [comSlack, numPoly], fun n => ?_⟩
  refine succProbability_le_add_of_ennreal (PMF.apply_ne_top _ _) ?_
  rw [← voleithKSBound_eq_slack_add d (comLen n) (Q_leaf n) (Q_FS n) (m_proof n) (ε_rel n)]
  dsimp only [romUnextractedDraftConservationWordGame, extractedDraftConservationWordGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_apply_le_add_const_on_support _ true fun ck hckMem => ?_
  have hckLen : ck.length ≤ n :=
    (BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList _ ▸ hckMem)).le
  have hMain := unextractedDraftConservationExperiment_succProbability_le_extracted
    (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
    (wordChalToIdxBit d chalLen chalToIdx n) (Conservation.wordNoteCom H n ck) Prod.mk
    (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
    (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
    (bound := bound n) (hSound n ck)
    (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
    (m_proof := m_proof n) (Q_leaf := Q_leaf n) (Q_FS := Q_FS n)
    (fun pk => (hcb n ck pk).1) (fun pk => (hcb n ck pk).2.1) (fun pk => (hcb n ck pk).2.2)
  have hLhsEq :
      ((ProbComp.eval (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen
        expand chalToIdx checkRel S policy bound A n ck)).map romConservationAccept) true =
      (romUnextractedDraftConservationExperiment (wordExpandBit sdLen rowLen expand n)
        (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen
          pkBound A n ck)).eval true := by
    dsimp only [romUnextractedDraftConservationExperiment]
    rw [eval_runROMUnextractedDraftConservation_eq d sdLen comLen rowLen chalLen pkBound
      expand chalToIdx checkRel S policy bound A n ck (hpkBound n),
      ProbComp.eval_map]
  have hExtEq :
      ProbComp.eval (extractedDraftConservationExperiment (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
        (Aext.toTyped n ck)) =
      ProbComp.eval (extractedDraftConservationExperiment (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
        (extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
          (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
          (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck))) := by
    unfold extractedDraftConservationExperiment runExtractedDraftConservation
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState]
    refine congrArg (PMF.map extractedDraftConservationAccept) ?_
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine PMF.bind_congr_on_support _ _ _ fun pst₀ hpst₀ => ?_
    have hpkL : keys.1.length ≤ pkBound n := hpkBound n keys.1 keys.2 hkeys
    obtain ⟨hAqb, hAql⟩ := hAQ n keys.1 ck hpkL hckLen
    congr 1
    exact eval_runWith_romDraftToExtracted_eq d sdLen comLen rowLen chalLen pkBound
      expand decWit chalToIdx checkRel bound replyBound A n ck keys.1 hpkL hAqb hAql
      (hArgDec n)
      (fun q st => ProbComp.eval ((draftIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
        keys q).run st))
      (fun k ist => (encP ist.policyState).length ≤ (encP pst₀).length + k * pStep n ∧
        ist.pending.length ≤ k)
      ⟨pst₀, [], [], []⟩ ⟨by simp, by simp⟩
      (fun k ist ⟨h1, h2⟩ => ⟨by rw [Nat.succ_mul]; omega, by omega⟩)
      (fun k ctx hint ist ans ist' hk ⟨h1, h2⟩ hch hm =>
        (hStepAll n keys.1 keys.2 ck pst₀ hkeys hckLen hpst₀ k ist hk h1 h2).1
          (Conservation.wordNoteCom H n ck) (bound n) ctx hint ans ist' hch hm)
      (fun k ireq ist ans ist' hk ⟨h1, h2⟩ hcomL hm =>
        (hStepAll n keys.1 keys.2 ck pst₀ hkeys hckLen hpst₀ k ist hk h1 h2).2.1
          (Conservation.wordNoteCom H n ck) (bound n) ireq ans ist' hcomL hm)
      (fun k sreq ist ans ist' hk ⟨h1, h2⟩ hspL hm =>
        (hStepAll n keys.1 keys.2 ck pst₀ hkeys hckLen hpst₀ k ist hk h1 h2).2.2
          (Conservation.wordNoteCom H n ck) (bound n) sreq ans ist' hspL hm)
  have hBoundEnn := ENNReal.coe_le_coe.mpr hMain
  simp only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hBoundEnn
  rwa [← hLhsEq, ← hExtEq] at hBoundEnn

end

end Cslib.Crypto.AnonymousToken
