/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Word-Level ZK Reduction for `IHAT-ChalBind`

Certifies Reduction 1 (`ihatChalBindZKDist` → `ihatChalBindZKDistWord`) of
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`:
a uniform strict oracle-PPT distinguisher against `ihatSecretOpeningZKWordGame` with an exact
`PMF` law equality for both real (`useSim = false`) and simulated (`useSim = true`) worlds.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatSecretOpeningZKWordOracle`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatSecretOpeningZKWordGame`: word-level
  secret-opening zero-knowledge oracle and experiment averaged over `ck ← cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatChalBindZKState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindZKHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindZKDistWord`: certified word-level ZK
  distinguisher realizing `ihatChalBindZKDist`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatChalBindZKDistWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatZK_replyBound`,
  `eval_ihatSecretOpeningZKWordGame_ihatChalBindZKDistWord_eq`:
  strict oracle-PPT certificate, reply-length bound extraction, and exact `PMF` law equality for
  `ihatChalBindZKDistWord`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Word-level `SecretOpeningZK` game and Reduction 1 (`ihatChalBindZKDistWord`) -/

/-- Stateful simulation record for `ihatChalBindZKDistWord`, pairing `IhatChalBindSimState` with a
unary commit-query counter bounding binary handle lengths in strict polynomial time. -/
structure WordIhatChalBindZKState where
  /-- Base challenge-binding simulation state. -/
  sim : IhatChalBindSimState wordIhatCarriers
  /-- Number of `.commit` queries made to the `SecretOpeningZK` oracle so far. -/
  commitCount : ℕ

/-- Internal framed encoding of `WordIhatChalBindZKState` (with unary `commitCount`). -/
private enc_structure encWordIhatChalBindZKState : WordIhatChalBindZKState where
  sim : encIhatChalBindSimState, commitCount : encUnary

attribute [local fun_prop] encWordIhatChalBindZKState_sim_polyTime
  encWordIhatChalBindZKState_commitCount_polyTime encWordIhatChalBindZKState_mk_polyTime

/-- Open stateful `IHAT-ChalBind` handler for `ihatChalBindZKDistWord`, forwarding commitment and
issuance/redemption proving calls to the external `WordIhatZKQuery` oracle and truncating replies
to `replyBound`. -/
@[expose] def ihatChalBindZKHandlerWord (cfg : WordIhatConfig) (replyBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List (List Bool × List Bool))
    (req : Unit × List Bool) (st : WordIhatChalBindZKState) :
    FunctionOracleComp Unit (List Bool × WordIhatChalBindZKState) :=
  match wordIhatChalBindQueryDecoder.decode req.2 with
  | .issue anchor ireq ctxIss =>
    if anchor < keys.length then
      if !cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof then
        pure (encSilentOption encBits none, st)
      else do
        let σ ← ProbOracleComp.sample
          (cfg.sig.sign (keys.getD anchor ([], [])).2 (cfg.tag n ck ireq.c ctxIss))
        return (encSilentOption encBits (some σ), st)
    else pure (encSilentOption encBits none, st)
  | .clientIssue anchor ctxIss =>
    if anchor < keys.length then do
      let nfKey ← ProbOracleComp.sample (cfg.nfKeyGen n)
      let msg : IhatComMsg (List Bool) (List Bool) := ⟨nfKey, ctxIss⟩
      let rawCom ← List.take (replyBound n (ck.length + (encIhatComMsg msg).length +
          st.commitCount)) <$> ProbOracleComp.query ((), encIhatZKQuery (.commit msg))
      let (cid, c) := (Decoder.pair Decoder.nat Decoder.bits).decode rawCom
      let st1 : WordIhatChalBindZKState := ⟨st.sim, st.commitCount + 1⟩
      let stmt : IhatIssueStmt (List Bool) (List Bool) := ⟨ctxIss, c⟩
      let rawPf ← List.take (replyBound n (ck.length + (encIhatIssueStmt stmt).length)) <$>
        ProbOracleComp.query ((), encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ())))
      match (Decoder.option ihatZKProofDecoder).decode rawPf with
      | none => pure (encSilentOption encIhatClientIssueReply none, st1)
      | some zpf =>
        match zpf with
        | .inr _ => pure (encSilentOption encIhatClientIssueReply none, st1)
        | .inl pf =>
          if !cfg.issueSys.verify n ck (encIhatIssueStmt stmt) pf then
            pure (encSilentOption encIhatClientIssueReply none, st1)
          else do
            let kp := keys.getD anchor ([], [])
            let σ ← ProbOracleComp.sample (cfg.sig.sign kp.2 (cfg.tag n ck c ctxIss))
            if !cfg.sig.verify kp.1 (cfg.tag n ck c ctxIss) σ then
              pure (encSilentOption encIhatClientIssueReply none, st1)
            else
              let tid := st.sim.tokens.length
              let tok : IhatSimToken wordIhatCarriers := ⟨cid, kp.1, ctxIss, nfKey, c, σ⟩
              pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
                ⟨{ st.sim with tokens := st.sim.tokens ++ [tok] }, st.commitCount + 1⟩)
    else pure (encSilentOption encIhatClientIssueReply none, st)
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    match st.sim.tokens[tid]? with
    | none => pure (encSilentOption encIhatRedeemRequest none, st)
    | some ht =>
      let params : IHAT.RedeemParams wordIhatTypes :=
        ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
      if !(IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
          withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows)) then
        pure (encSilentOption encIhatRedeemRequest none, st)
      else
        let tgt := cfg.tag n ck ht.c ht.ctxIss
        match List.findLastMatchIdx? (fun pk => cfg.sig.verify pk tgt ht.sig) anchors with
        | none => pure (encSilentOption encIhatRedeemRequest none, st)
        | some idx => do
          let nf := cfg.deriveNf n ht.nfKey ctxRed showIndex
          let stmt := IhatRedeemStmt.ofParams params nf
          let aux : IhatRedeemAux wordIhatCarriers := ⟨idx, showIndex, ht.sig⟩
          let rawPf ← List.take (replyBound n (ck.length + (encIhatRedeemStmt stmt).length +
              (encIhatRedeemAux aux).length)) <$>
            ProbOracleComp.query ((), encIhatZKQuery (.prove [ht.cid] (.inr stmt) (.inr aux)))
          match (Decoder.option ihatZKProofDecoder).decode rawPf with
          | none => pure (encSilentOption encIhatRedeemRequest none, st)
          | some zpf =>
            match zpf with
            | .inl _ => pure (encSilentOption encIhatRedeemRequest none, st)
            | .inr pf =>
              pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                ⟨{ st.sim with
                  honestNullifiers := nf :: st.sim.honestNullifiers
                  logged := ⟨nf, params⟩ :: st.sim.logged }, st.commitCount⟩)

/-- Certified word-level strict oracle-PPT `SecretOpeningZK` distinguisher realizing
`ihatChalBindZKDist`. -/
@[expose] def ihatChalBindZKDistWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (replyBound : ℕ → ℕ → ℕ) (A : WordIhatChalBindAdversary) :
    ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun n ck => do
    let keys ← ProbOracleComp.sample (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))
    let pks := keys.map Prod.fst
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatChalBindZKHandlerWord cfg replyBound n ck keys))
      (A n (encProd encBits (encList encBits) (ck, pks)))).run ⟨⟨[], [], []⟩, 0⟩
    return ihatChalBindSimAcceptWord cfg n ck pks res.2.sim res.1

private def tokenAtZK (l : List (IhatSimToken wordIhatCarriers)) (i : ℕ) :
    Option (IhatSimToken wordIhatCarriers) := l[i]?

private def ltBinZK (a b : ℕ) : Bool := decide (a < b)

/-- Polynomial-time certificate for `ihatChalBindZKHandlerWord`. -/
private theorem isOraclePPTOn_ihatChalBindZKHandlerWord (cfg : WordIhatConfig)
    {replyBound : ℕ → ℕ → ℕ}
    (hreply : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
      encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
    IsOraclePPTOn (encHandlerCall callerEnc encUnit encWordIhatChalBindZKState)
      (encProd encBits encWordIhatChalBindZKState)
      (fun ⟨a, req, st⟩ => ihatChalBindZKHandlerWord cfg replyBound a.1.1 a.1.2 a.2 req st) := by
  intro callerEnc
  let encH := encHandlerCall callerEnc encUnit encWordIhatChalBindZKState
  have heqSum : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × List Bool)) ×
          (Unit × List Bool) × WordIhatChalBindZKState =>
        wordIhatChalBindQueryEquiv (wordIhatChalBindQueryDecoder.decode x.2.1.2))
      encH
      (encSum (encProd encUnary (encProd encIhatIssueRequest encBits))
        (encSum (encProd encUnary encBits)
          (encProd encNat (encProd (encList encBits)
            (encProd encBits (encProd encBits (encProd encNat encNat))))))) :=
    (ComputableInPolyTime.of_eq (f := wordIhatChalBindQueryEquiv)
      (encIn := encWordIhatChalBindQuery) (fun q => by cases q <;> rfl)).comp (by realize_ppt)
  have hsum : IsOraclePPTOn encH (encProd encBits encWordIhatChalBindZKState)
      (fun x =>
        (wordIhatChalBindQueryEquiv (wordIhatChalBindQueryDecoder.decode x.2.1.2)).elim
          (fun v =>
            let anchor := v.1; let ireq := v.2.1; let ctxIss := v.2.2
            if anchor < x.1.2.length then
              if !cfg.issueSys.verify x.1.1.1 x.1.1.2 (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof
              then pure (encSilentOption encBits none, x.2.2)
              else do
                let σ ← ProbOracleComp.sample
                  (cfg.sig.sign (x.1.2.getD anchor ([], [])).2
                    (cfg.tag x.1.1.1 x.1.1.2 ireq.c ctxIss))
                return (encSilentOption encBits (some σ), x.2.2)
            else pure (encSilentOption encBits none, x.2.2))
          (Sum.elim
            (fun v =>
              let anchor := v.1; let ctxIss := v.2
              let n := x.1.1.1; let ck := x.1.1.2; let keys := x.1.2; let st := x.2.2
              if anchor < keys.length then do
                let nfKey ← ProbOracleComp.sample (cfg.nfKeyGen n)
                let msg : IhatComMsg (List Bool) (List Bool) := ⟨nfKey, ctxIss⟩
                let rawCom ← List.take (replyBound n (ck.length + (encIhatComMsg msg).length +
                    st.commitCount)) <$> ProbOracleComp.query ((), encIhatZKQuery (.commit msg))
                let (cid, c) := (Decoder.pair Decoder.nat Decoder.bits).decode rawCom
                let st1 : WordIhatChalBindZKState := ⟨st.sim, st.commitCount + 1⟩
                let stmt : IhatIssueStmt (List Bool) (List Bool) := ⟨ctxIss, c⟩
                let rawPf ←
                  List.take (replyBound n (ck.length + (encIhatIssueStmt stmt).length)) <$>
                  ProbOracleComp.query ((), encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ())))
                match (Decoder.option ihatZKProofDecoder).decode rawPf with
                | none => pure (encSilentOption encIhatClientIssueReply none, st1)
                | some zpf =>
                  match zpf with
                  | .inr _ => pure (encSilentOption encIhatClientIssueReply none, st1)
                  | .inl pf =>
                    if !cfg.issueSys.verify n ck (encIhatIssueStmt stmt) pf then
                      pure (encSilentOption encIhatClientIssueReply none, st1)
                    else do
                      let kp := keys.getD anchor ([], [])
                      let σ ← ProbOracleComp.sample (cfg.sig.sign kp.2 (cfg.tag n ck c ctxIss))
                      if !cfg.sig.verify kp.1 (cfg.tag n ck c ctxIss) σ then
                        pure (encSilentOption encIhatClientIssueReply none, st1)
                      else
                        let tid := st.sim.tokens.length
                        let tok : IhatSimToken wordIhatCarriers :=
                          ⟨cid, kp.1, ctxIss, nfKey, c, σ⟩
                        pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
                          ⟨{ st.sim with tokens := st.sim.tokens ++ [tok] }, st.commitCount + 1⟩)
              else pure (encSilentOption encIhatClientIssueReply none, st))
            (fun v =>
              let tid := v.1; let anchors := v.2.1; let ctxRed := v.2.2.1
              let chal := v.2.2.2.1; let showIndex := v.2.2.2.2.1; let maxShows := v.2.2.2.2.2
              let n := x.1.1.1; let ck := x.1.1.2; let st := x.2.2
              match tokenAtZK st.sim.tokens tid with
              | none => pure (encSilentOption encIhatRedeemRequest none, st)
              | some ht =>
                let params : IHAT.RedeemParams wordIhatTypes :=
                  ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                if !(IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
                    withinCap (cfg.maxAnchorsCap n) anchors.length &&
                    ltBinZK showIndex maxShows)
                then pure (encSilentOption encIhatRedeemRequest none, st)
                else
                  let tgt := cfg.tag n ck ht.c ht.ctxIss
                  match findLastSigIdx cfg tgt ht.sig anchors with
                  | none => pure (encSilentOption encIhatRedeemRequest none, st)
                  | some idx => do
                    let nf := cfg.deriveNf n ht.nfKey ctxRed showIndex
                    let stmt := IhatRedeemStmt.ofParams params nf
                    let aux : IhatRedeemAux wordIhatCarriers := ⟨idx, showIndex, ht.sig⟩
                    let rawPf ← List.take (replyBound n
                        (ck.length + (encIhatRedeemStmt stmt).length +
                          (encIhatRedeemAux aux).length)) <$>
                      ProbOracleComp.query
                        ((), encIhatZKQuery (.prove [ht.cid] (.inr stmt) (.inr aux)))
                    match (Decoder.option ihatZKProofDecoder).decode rawPf with
                    | none => pure (encSilentOption encIhatRedeemRequest none, st)
                    | some zpf =>
                      match zpf with
                      | .inl _ => pure (encSilentOption encIhatRedeemRequest none, st)
                      | .inr pf =>
                        pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                          ⟨{ st.sim with
                            honestNullifiers := nf :: st.sim.honestNullifiers
                            logged := ⟨nf, params⟩ :: st.sim.logged }, st.commitCount⟩)))) := by
    have _ := cfg.nfKeyGen_ppt
    have _ := cfg.sig.sign_ppt
    have _ := computableInPolyTime_findLastSigIdx cfg
    have htokBin : ComputableInPolyTime
        (fun p : List (IhatSimToken wordIhatCarriers) × ℕ => tokenAtZK p.1 p.2)
        (encProd (encList encIhatSimToken) encNat) (encSilentOption encIhatSimToken) :=
      ComputableInPolyTime.listGetElem?_binary encIhatSimToken
    have hltBin : ComputableInPolyTime (fun p : ℕ × ℕ => ltBinZK p.1 p.2)
        (encProd encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    realize_ppt
  refine hsum.congr fun ⟨a, req, st⟩ _ _ _ => congrArg (ProbOracleComp.runWith _ · _) ?_
  dsimp only [ihatChalBindZKHandlerWord, tokenAtZK, ltBinZK, findLastSigIdx]
  cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl

/-- `ihatChalBindZKDistWord` is a uniform strict oracle-PPT distinguisher whenever `numKeys` and
`replyBound` (monotone in its second argument) are unary polynomial-time computable and `A` is
uniformly strict oracle PPT. -/
theorem isOraclePPT_ihatChalBindZKDistWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {replyBound : ℕ → ℕ → ℕ} {A : WordIhatChalBindAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hreply : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hreplyMono : ∀ n L₁ L₂, L₁ ≤ L₂ → replyBound n L₁ ≤ replyBound n L₂)
    (hA : IsOraclePPT encIhatChalBindOutput A) :
    IsOraclePPT encBool (ihatChalBindZKDistWord cfg numKeys replyBound A) := by
  let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
  obtain ⟨cA, dA, hA_qb⟩ := hA.on.query_bounds
  obtain ⟨cK, dK, hK_len⟩ := cfg.nfKeyGen_ppt.length_le
  obtain ⟨cRep, dRep, hRep_len⟩ := hreply.polyBounded_length.exists_le
  obtain ⟨cTag, dTag, hTag_len⟩ := cfg.tag_polyTime.polyBounded_length.exists_le
  obtain ⟨cSig, dSig, hSig_len⟩ := cfg.sig.sign_ppt.length_le
  obtain ⟨cDer, dDer, hDer_len⟩ := cfg.deriveNf_polyTime.polyBounded_length.exists_le
  obtain ⟨cQ, dQ, hQ_len⟩ :=
    wordIhatChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cPair, dPair, hPair_len⟩ :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  let prep (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ × List Bool :=
    (a.1.1, encProd encBits (encList encBits) (a.1.2, a.2.map Prod.fst))
  let budget (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cA * ((encProd encUnary encBits (prep a)).length + 1) ^ dA
  have hprep : ComputableInPolyTime prep callerEnc (encProd encUnary encBits) := by
    dsimp only [prep, callerEnc]; realize_ppt
  have hbudget : ComputableInPolyTime budget callerEnc encUnary := by
    have hlen : ComputableInPolyTime (fun a => (encProd encUnary encBits (prep a)).length)
        callerEnc encUnary := by
      have h := ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.of_eq (f := encProd encUnary encBits) (encOut := encBits)
          (fun _ => rfl) |>.comp hprep)
      exact h
    dsimp only [budget]; realize_ppt
  let L0 (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := (callerEnc a).length
  let nfCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cK * (L0 a + 1) ^ dK
  let qCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cQ * (budget a + 1) ^ dQ
  let msgCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    2 * nfCap a + 1 + qCap a
  let repCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cRep * (2 * L0 a + 1 + (L0 a + msgCap a + budget a) + 1) ^ dRep
  let pairCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cPair * (repCap a + 1) ^ dPair
  let tagCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cTag * (2 * L0 a + 1 + (2 * L0 a + 1 + (2 * pairCap a + 1 + qCap a)) + 1) ^ dTag
  let sigCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cSig * (2 * L0 a + 1 + tagCap a + 1) ^ dSig
  let tokCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    2 * pairCap a + 2 * L0 a + 2 * qCap a + 2 * nfCap a + 2 * pairCap a + sigCap a + 16
  let nfOutCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cDer * (2 * L0 a + 1 + (2 * tokCap a + 1 + (2 * qCap a + 1 + qCap a)) + 1) ^ dDer
  let growth (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    16 * tokCap a + 16 * nfOutCap a + 32 * qCap a + 128
  have hbudget_poly : PolyBounded L0 budget := by
    obtain ⟨cp, dp, hcp⟩ := hprep.polyBounded_length.exists_le
    refine PolyBounded.of_forall_le (cA * (cp + 1) ^ dA) (dA * dp) fun a => ?_
    have h1 := hcp a
    have h2 : (encProd encUnary encBits (prep a)).length + 1 ≤ (cp + 1) * (L0 a + 1) ^ dp := by
      calc (encProd encUnary encBits (prep a)).length + 1
          ≤ cp * (L0 a + 1) ^ dp + 1 := Nat.add_le_add_right h1 1
        _ ≤ cp * (L0 a + 1) ^ dp + 1 * (L0 a + 1) ^ dp :=
            Nat.add_le_add_left (by simp [Nat.one_le_pow]) _
        _ = (cp + 1) * (L0 a + 1) ^ dp := (Nat.add_mul cp 1 _).symm
    calc budget a = cA * ((encProd encUnary encBits (prep a)).length + 1) ^ dA := rfl
      _ ≤ cA * ((cp + 1) * (L0 a + 1) ^ dp) ^ dA :=
          Nat.mul_le_mul_left cA (Nat.pow_le_pow_left h2 dA)
      _ = cA * (cp + 1) ^ dA * (L0 a + 1) ^ (dA * dp) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm dp dA, mul_assoc]
  have hgrowth_poly : PolyBounded L0 growth := by
    dsimp only [growth, nfOutCap, tokCap, sigCap, tagCap, pairCap, repCap, msgCap, qCap, nfCap]
    growth_poly
  let inv (a : (ℕ × List Bool) × List (List Bool × List Bool)) (k : ℕ)
      (st : WordIhatChalBindZKState) : Prop :=
    st.commitCount ≤ k ∧
    ∀ ht ∈ st.sim.tokens, (encIhatSimToken ht).length ≤ tokCap a
  have hrun := hA.on.run_interpret_preprocess_open_of_budget
    (input := callerEnc) (operationEncoding := encUnit)
    (stateEncoding := encWordIhatChalBindZKState)
    (handler := fun a req st => ihatChalBindZKHandlerWord cfg replyBound a.1.1 a.1.2 a.2 req st)
    (prepare := prep) (initial := fun _ => ⟨⟨[], [], []⟩, 0⟩)
    (budget := budget) (growth := growth)
    hprep (isOraclePPTOn_ihatChalBindZKHandlerWord cfg hreply)
    (by dsimp only [callerEnc]; realize_ppt) hbudget
    (fun a => (hA_qb (prep a)).1) (fun a => (hA_qb (prep a)).2)
    inv (fun _ => ⟨Nat.zero_le _, fun _ h => nomatch h⟩) hgrowth_poly
    (fun ⟨⟨n, ck⟩, keys⟩ k req st hk hreqLen ⟨hcnt, htoks⟩ res hres => by
      have hnL : n ≤ L0 ((n, ck), keys) := by
        dsimp only [L0, callerEnc]; enc_len
      have hckL : ck.length ≤ L0 ((n, ck), keys) := by
        dsimp only [L0, callerEnc]; enc_len
      have hkeysL : (encList (encProd encBits encBits) keys).length ≤ L0 ((n, ck), keys) := by
        dsimp only [L0, callerEnc]; enc_len
      have hdecQ : (encWordIhatChalBindQuery (wordIhatChalBindQueryDecoder.decode req.2)).length ≤
          qCap ((n, ck), keys) := by
        have h := hQ_len req.2
        simp only [encBits_apply] at h
        exact h.trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ))
      dsimp only [ihatChalBindZKHandlerWord] at hres
      cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
      | issue anchor ireq ctxIss =>
        simp only [hq] at hres
        split_ifs at hres
        · supp_cases hres
          dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
        · supp_cases hres
          dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
        · supp_cases hres
          dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
      | clientIssue anchor ctxIss =>
        simp only [hq] at hres hdecQ
        have hctxLen : ctxIss.length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        split_ifs at hres with hlt
        · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
          obtain ⟨nfKey, hnfKey, rawCom, hrawCom, rawPf, _, hpost⟩ := hres
          have hnfSupp : nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support := by
            simpa only [ProbOracleComp.support_sample] using hnfKey
          have hnfLen : nfKey.length ≤ nfCap ((n, ck), keys) := by
            have h := hK_len n nfKey hnfSupp
            simp only [encUnary_apply, List.length_replicate, encBits_apply] at h
            exact h.trans (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (by omega) dK))
          have hmsgLen : (encIhatComMsg ⟨nfKey, ctxIss⟩).length ≤ msgCap ((n, ck), keys) := by
            dsimp only [msgCap]; enc_len [encIhatComMsg_apply]
          have hrawComLen : rawCom.length ≤ repCap ((n, ck), keys) := by
            obtain ⟨rawAns, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrawCom
            have h1 := List.length_take_le
              (replyBound n (ck.length + (encIhatComMsg ⟨nfKey, ctxIss⟩).length + st.commitCount))
              rawAns
            have h2 := hreplyMono n
              (ck.length + (encIhatComMsg ⟨nfKey, ctxIss⟩).length + st.commitCount)
              (L0 ((n, ck), keys) + msgCap ((n, ck), keys) + budget ((n, ck), keys)) (by omega)
            have h3 := hRep_len (n, L0 ((n, ck), keys) + msgCap ((n, ck), keys) +
              budget ((n, ck), keys))
            simp only [length_encProd, encUnary_apply, List.length_replicate] at h3
            have h4 : replyBound n (L0 ((n, ck), keys) + msgCap ((n, ck), keys) +
                budget ((n, ck), keys)) ≤ repCap ((n, ck), keys) :=
              h3.trans (Nat.mul_le_mul_left cRep (Nat.pow_le_pow_left (by omega) dRep))
            exact (h1.trans h2).trans h4
          set cid := ((Decoder.pair Decoder.nat Decoder.bits).decode rawCom).1
          set c := ((Decoder.pair Decoder.nat Decoder.bits).decode rawCom).2
          have hpairLen : (encProd encNat encBits (cid, c)).length ≤ pairCap ((n, ck), keys) := by
            have h := hPair_len rawCom
            simp only [encBits_apply] at h
            exact h.trans (Nat.mul_le_mul_left cPair (Nat.pow_le_pow_left (by omega) dPair))
          have hcidLen : (encNat cid).length ≤ pairCap ((n, ck), keys) := by
            enc_len at hpairLen
          have hcLen : c.length ≤ pairCap ((n, ck), keys) := by
            enc_len at hpairLen
          have hst1Len : (encWordIhatChalBindZKState ⟨st.sim, st.commitCount + 1⟩).length ≤
              (encWordIhatChalBindZKState st).length + growth ((n, ck), keys) := by
            simp only [encWordIhatChalBindZKState_apply, length_encProd, encUnary_apply,
              List.length_replicate]
            dsimp only [growth]; omega
          cases hdec : (Decoder.option ihatZKProofDecoder).decode rawPf with
          | none =>
            simp only [hdec] at hpost; supp_cases hpost
            dsimp only; exact ⟨⟨Nat.add_le_add_right hcnt 1, htoks⟩, hst1Len⟩
          | some zpf =>
            cases zpf with
            | inr _ =>
              simp only [hdec] at hpost; supp_cases hpost
              dsimp only; exact ⟨⟨Nat.add_le_add_right hcnt 1, htoks⟩, hst1Len⟩
            | inl pf =>
              simp only [hdec] at hpost
              split_ifs at hpost
              · supp_cases hpost
                dsimp only; exact ⟨⟨Nat.add_le_add_right hcnt 1, htoks⟩, hst1Len⟩
              · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hpost
                obtain ⟨σ, hσ, hpost2⟩ := hpost
                split_ifs at hpost2
                · supp_cases hpost2
                  dsimp only; exact ⟨⟨Nat.add_le_add_right hcnt 1, htoks⟩, hst1Len⟩
                · supp_cases hpost2
                  have hσSupp : σ ∈ (ProbComp.eval (cfg.sig.sign (keys.getD anchor ([], [])).2
                      (cfg.tag n ck c ctxIss))).support := by
                    simpa only [ProbOracleComp.support_sample] using hσ
                  have hkp := length_encList_getD_pair_le (keys := keys) anchor
                  have htagLen : (cfg.tag n ck c ctxIss).length ≤ tagCap ((n, ck), keys) := by
                    have h := hTag_len (n, ck, c, ctxIss)
                    simp only [Unlinkability.encSecWordTriple, length_encProd, encUnary_apply,
                      List.length_replicate, encBits_apply] at h
                    exact h.trans (Nat.mul_le_mul_left cTag (Nat.pow_le_pow_left (by omega) dTag))
                  have hsigLen : σ.length ≤ sigCap ((n, ck), keys) := by
                    have h := hSig_len ((keys.getD anchor ([], [])).2, cfg.tag n ck c ctxIss) σ
                      hσSupp
                    simp only [length_encProd, encBits_apply] at h
                    exact h.trans (Nat.mul_le_mul_left cSig (Nat.pow_le_pow_left (by omega) dSig))
                  let tok : IhatSimToken wordIhatCarriers :=
                    ⟨cid, (keys.getD anchor ([], [])).1, ctxIss, nfKey, c, σ⟩
                  have htokLen : (encIhatSimToken tok).length ≤ tokCap ((n, ck), keys) := by
                    dsimp only [tok, tokCap]
                    enc_len [encIhatSimToken_apply]
                  dsimp only
                  refine ⟨⟨Nat.add_le_add_right hcnt 1, fun ht hht => ?_⟩, ?_⟩
                  · rcases List.mem_append.mp hht with h1 | h2
                    · exact htoks ht h1
                    · obtain rfl := List.mem_singleton.mp h2
                      exact htokLen
                  · change (encWordIhatChalBindZKState
                        ⟨{ st.sim with tokens := st.sim.tokens ++ [tok] },
                          st.commitCount + 1⟩).length ≤ _
                    simp only [encWordIhatChalBindZKState_apply, length_encProd, encUnary_apply,
                      List.length_replicate, length_encIhatChalBindSimState_append_token]
                    dsimp only [growth]; omega
        · supp_cases hres
          dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
      | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
        simp only [hq] at hres hdecQ
        have hparamsLen : (encIhatRedeemParams
            ⟨anchors, [], ctxRed, chal, maxShows⟩).length ≤ 2 * qCap ((n, ck), keys) + 16 := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum,
            encIhatRedeemParams_apply] at hdecQ ⊢
        have hancLen : (encList encBits anchors).length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        have hctxRedLen : ctxRed.length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        have hchalLen : chal.length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        have hshowLen : (encNat showIndex).length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        have hmaxLen : (encNat maxShows).length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        cases htok : st.sim.tokens[tid]? with
        | none =>
          simp only [htok] at hres; supp_cases hres
          dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
        | some ht =>
          simp only [htok] at hres
          have hhtLen := htoks ht (List.mem_of_getElem? htok)
          have hhtCtx : ht.ctxIss.length ≤ tokCap ((n, ck), keys) := by
            enc_len [encIhatSimToken_apply] at hhtLen
          have hhtNfKey : ht.nfKey.length ≤ tokCap ((n, ck), keys) := by
            enc_len [encIhatSimToken_apply] at hhtLen
          split_ifs at hres
          · supp_cases hres
            dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
          · cases hidx : List.findLastMatchIdx?
              (fun pk => cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
            | none =>
              simp only [hidx] at hres; supp_cases hres
              dsimp only; exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
            | some idx =>
              simp only [hidx, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
              obtain ⟨rawPf, _, hpost⟩ := hres
              cases hdec : (Decoder.option ihatZKProofDecoder).decode rawPf with
              | none =>
                simp only [hdec] at hpost; supp_cases hpost; dsimp only
                exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
              | some zpf =>
                cases zpf with
                | inl _ =>
                  simp only [hdec] at hpost; supp_cases hpost; dsimp only
                  exact ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, Nat.le_add_right _ _⟩
                | inr pf =>
                  simp only [hdec] at hpost; supp_cases hpost
                  have hnfLen : (cfg.deriveNf n ht.nfKey ctxRed showIndex).length ≤
                      nfOutCap ((n, ck), keys) := by
                    have h := hDer_len (n, ht.nfKey, ctxRed, showIndex)
                    simp only [length_encProd, encUnary_apply, List.length_replicate,
                      encBits_apply] at h
                    exact h.trans (Nat.mul_le_mul_left cDer (Nat.pow_le_pow_left (by omega) dDer))
                  dsimp only
                  refine ⟨⟨Nat.le_succ_of_le hcnt, htoks⟩, ?_⟩
                  change (encWordIhatChalBindZKState
                    ⟨{ st.sim with
                      honestNullifiers :=
                        cfg.deriveNf n ht.nfKey ctxRed showIndex :: st.sim.honestNullifiers
                      logged := ⟨cfg.deriveNf n ht.nfKey ctxRed showIndex,
                        ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ :: st.sim.logged },
                      st.commitCount⟩).length ≤ _
                  simp only [encWordIhatChalBindZKState_apply, length_encProd, encUnary_apply,
                    List.length_replicate]
                  rw [length_encIhatChalBindSimState_cons_redeem st.sim]
                  have hentry : (encIhatChalBindEntry ⟨cfg.deriveNf n ht.nfKey ctxRed showIndex,
                      ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩).length ≤
                      2 * nfOutCap ((n, ck), keys) + 2 * tokCap ((n, ck), keys) +
                        8 * qCap ((n, ck), keys) + 20 := by
                    enc_len [encIhatChalBindEntry_apply, encIhatRedeemParams_apply]
                  dsimp only [growth]
                  omega)
  have _ := cfg.sig.keyGen_ppt
  rw [IsOraclePPT]
  realize_ppt [ihatChalBindZKDistWord]

/-- Automatically extract a monotone unary polynomial-time reply-length bound `replyBound` for
`ihatSecretOpeningZKWordOracle` covering all `.commit` and honest `.prove` replies on supported
keys and openings. -/
theorem exists_ihatZK_replyBound (cfg : WordIhatConfig) :
    ∃ replyBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      (∀ n L₁ L₂, L₁ ≤ L₂ → replyBound n L₁ ≤ replyBound n L₂) ∧
      (∀ n ck (msg : IhatComMsg (List Bool) (List Bool)) (zkLen : ℕ),
        ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
          (encProd encNat encBits (zkLen, cfg.com.eval n ck (encIhatComMsg msg) r)).length ≤
            replyBound n (ck.length + (encIhatComMsg msg).length + zkLen)) ∧
      (∀ n ck (stmt : IhatIssueStmt (List Bool) (List Bool))
        (nfKey r : List Bool),
        nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        ∀ pf, (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
            (encIhatIssueWit ⟨nfKey, r⟩))).support ∨
          pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support) →
          (encSilentOption encIhatZKProof (some (.inl pf))).length ≤
            replyBound n (ck.length + (encIhatIssueStmt stmt).length)) ∧
      (∀ n ck (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (aux : IhatRedeemAux wordIhatCarriers) (nfKey r : List Bool),
        nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        ∀ pf, (pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
            (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support ∨
          pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support) →
          (encSilentOption encIhatZKProof (some (.inr pf))).length ≤
            replyBound n (ck.length + (encIhatRedeemStmt stmt).length +
              (encIhatRedeemAux aux).length)) := by
  obtain ⟨cO, dO, hO⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cK, dK, hK⟩ := cfg.nfKeyGen_ppt.length_le
  obtain ⟨cE, dE, hE⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨issB, hissPoly, hissMono, hissP, hissS⟩ := cfg.issueSys.exists_proof_length_bound
  obtain ⟨redB, hredPoly, hredMono, hredP, hredS⟩ := cfg.redeemSys.exists_proof_length_bound
  let oCap (n : ℕ) : ℕ := cO * (n + 1) ^ dO
  let kCap (n : ℕ) : ℕ := cK * (n + 1) ^ dK
  let comB (n L : ℕ) : ℕ :=
    2 * (L + 1) + 1 + cE * (2 * n + 2 * L + oCap n + 5) ^ dE
  let witCap (n : ℕ) : ℕ := 2 * kCap n + oCap n + 4
  let B (n L : ℕ) : ℕ :=
    max (comB n L) (max (issB n (L + witCap n) + 3) (redB n (L + 4 * witCap n) + 3))
  have hBpoly : ComputableInPolyTime (fun p : ℕ × ℕ => B p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    dsimp only [B, comB, witCap, kCap, oCap]
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => issB p.1 (p.2 + (2 * (cK * (p.1 + 1) ^ dK) +
        cO * (p.1 + 1) ^ dO + 4)) + 3) (encProd encUnary encUnary) encUnary :=
      (hissPoly.comp ((ComputableInPolyTime.fst _ _).prod (by realize_ppt))).unary_add'
        (ComputableInPolyTime.const 3)
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ =>
        redB p.1 (p.2 + 4 * (2 * (cK * (p.1 + 1) ^ dK) +
        cO * (p.1 + 1) ^ dO + 4)) + 3) (encProd encUnary encUnary) encUnary :=
      (hredPoly.comp ((ComputableInPolyTime.fst _ _).prod (by realize_ppt))).unary_add'
        (ComputableInPolyTime.const 3)
    realize_ppt
  refine ⟨B, hBpoly, fun n L₁ L₂ hL => ?_, fun n ck msg zkLen r hr => ?_,
    fun n ck stmt nfKey r hnf hr pf hpf => ?_, fun n ck stmt aux nfKey r hnf hr pf hpf => ?_⟩
  · exact max_le_max
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE)))
      (max_le_max (Nat.add_le_add_right (hissMono n _ _ (by omega)) 3)
        (Nat.add_le_add_right (hredMono n _ _ (by omega)) 3))
  · have hr' : r.length ≤ oCap n := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hO n r hr
    have hev := hE (n, ck, encIhatComMsg msg, r)
    simp only [Unlinkability.encSecWordTriple, length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply] at hev
    have hcid := length_encNat_le_self_add_one zkLen
    have h1 : (encProd encNat encBits (zkLen, cfg.com.eval n ck (encIhatComMsg msg) r)).length ≤
        comB n (ck.length + (encIhatComMsg msg).length + zkLen) := by
      rw [length_encProd, encBits_apply]
      have hpow : cE * (2 * n + 1 + (2 * ck.length + 1 +
          (2 * (encIhatComMsg msg).length + 1 + r.length)) + 1) ^ dE ≤
          cE * (2 * n + 2 * (ck.length + (encIhatComMsg msg).length + zkLen) + oCap n + 5) ^ dE :=
        Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE)
      dsimp only [comB]; omega
    exact h1.trans (le_max_left _ _)
  · have hnf' : nfKey.length ≤ kCap n := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hK n nfKey hnf
    have hr' : r.length ≤ oCap n := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hO n r hr
    have hwLen : (encIhatIssueWit ⟨nfKey, r⟩).length ≤ witCap n := by
      dsimp only [witCap]; enc_len [encIhatIssueWit_apply]
    have hpfLen : pf.length ≤ issB n (ck.length + (encIhatIssueStmt stmt).length + witCap n) := by
      rcases hpf with hp | hs
      · exact (hissP n ck _ _ pf hp).trans (hissMono n _ _ (by omega))
      · exact (hissS n ck _ pf hs).trans (hissMono n _ _ (by omega))
    have henc : (encSilentOption encIhatZKProof (some (.inl pf))).length ≤ pf.length + 3 := by
      simp [encSilentOption, encOption, encIhatZKProof, encSum]
    exact (henc.trans (Nat.add_le_add_right hpfLen 3)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hnf' : nfKey.length ≤ kCap n := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hK n nfKey hnf
    have hr' : r.length ≤ oCap n := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hO n r hr
    have hwLen : (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩).length ≤
        (encIhatRedeemAux aux).length + 4 * witCap n := by
      dsimp only [witCap]
      enc_len [encIhatRedeemWit_apply, encIhatRedeemAux_apply]
    have hpfLen : pf.length ≤ redB n (ck.length + (encIhatRedeemStmt stmt).length +
        (encIhatRedeemAux aux).length + 4 * witCap n) := by
      rcases hpf with hp | hs
      · exact (hredP n ck _ _ pf hp).trans (hredMono n _ _ (by omega))
      · exact (hredS n ck _ pf hs).trans (hredMono n _ _ (by omega))
    have henc : (encSilentOption encIhatZKProof (some (.inr pf))).length ≤ pf.length + 3 := by
      simp [encSilentOption, encOption, encIhatZKProof, encSum]
    exact (henc.trans (Nat.add_le_add_right hpfLen 3)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private lemma ihatSecretOpeningZKWordOracle_commit (cfg : WordIhatConfig) (useSim : Bool)
    (n : ℕ) (ck : List Bool) (msg : IhatComMsg (List Bool) (List Bool))
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool)) :
    (ihatSecretOpeningZKWordOracle cfg useSim n ck
        ((), encIhatZKQuery (SecretOpeningZKQuery.commit msg)) zkSt).eval =
      (ProbComp.eval (cfg.com.openSample n)).map fun r =>
        (encProd encNat encBits (zkSt.length, cfg.com.eval n ck (encIhatComMsg msg) r),
          zkSt ++ [(msg, r)]) := by
  unfold ihatSecretOpeningZKWordOracle
  dsimp only
  rw [ihatZKQueryDecoder.decode_enc]
  change (StateT.map (encIhatZKReplyFor (SecretOpeningZKQuery.commit msg))
    (secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
      ihatMkWit useSim (SecretOpeningZKQuery.commit msg)) zkSt).eval = _
  simp only [StateT.map, secretOpeningZKOracle, WordIhatConfig.toTyped, ihatBlindComOfWord,
    blindComOfWord, encIhatZKReplyFor, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    pmf_norm]
  rfl

private lemma ihatSecretOpeningZKWordOracle_prove_issue (cfg : WordIhatConfig) (useSim : Bool)
    (n : ℕ) (ck : List Bool) (cid : ℕ) (stmt : IhatIssueStmt (List Bool) (List Bool))
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool)) :
    (ihatSecretOpeningZKWordOracle cfg useSim n ck
        ((), encIhatZKQuery (SecretOpeningZKQuery.prove [cid] (Sum.inl stmt) (Sum.inl ())))
        zkSt).eval =
      (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (ihatCombinedSys (cfg.toTyped n ck)) ihatMkWit useSim
        (SecretOpeningZKQuery.prove [cid] (Sum.inl stmt) (Sum.inl ())) zkSt)).map
          fun (r, s') => (encSilentOption encIhatZKProof r, s') := by
  unfold ihatSecretOpeningZKWordOracle
  dsimp only
  rw [ihatZKQueryDecoder.decode_enc]
  change (StateT.map
    (encIhatZKReplyFor (SecretOpeningZKQuery.prove [cid] (Sum.inl stmt) (Sum.inl ())))
    (secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
      ihatMkWit useSim (SecretOpeningZKQuery.prove [cid] (Sum.inl stmt) (Sum.inl ()))) zkSt).eval =
    _
  simp only [StateT.map, encIhatZKReplyFor, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  rfl

private lemma ihatSecretOpeningZKWordOracle_prove_redeem (cfg : WordIhatConfig) (useSim : Bool)
    (n : ℕ) (ck : List Bool) (cid : ℕ)
    (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (aux : IhatRedeemAux wordIhatCarriers)
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool)) :
    (ihatSecretOpeningZKWordOracle cfg useSim n ck
        ((), encIhatZKQuery (SecretOpeningZKQuery.prove [cid] (Sum.inr stmt) (Sum.inr aux)))
        zkSt).eval =
      (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (ihatCombinedSys (cfg.toTyped n ck)) ihatMkWit useSim
        (SecretOpeningZKQuery.prove [cid] (Sum.inr stmt) (Sum.inr aux)) zkSt)).map
          fun (r, s') => (encSilentOption encIhatZKProof r, s') := by
  unfold ihatSecretOpeningZKWordOracle
  dsimp only
  rw [ihatZKQueryDecoder.decode_enc]
  change (StateT.map
    (encIhatZKReplyFor (SecretOpeningZKQuery.prove [cid] (Sum.inr stmt) (Sum.inr aux)))
    (secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
      ihatMkWit useSim (SecretOpeningZKQuery.prove [cid] (Sum.inr stmt) (Sum.inr aux))) zkSt).eval =
    _
  simp only [StateT.map, encIhatZKReplyFor, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  rfl

private lemma ihatChalBindZK_clientIssue_step (cfg : WordIhatConfig) (replyBound : ℕ → ℕ → ℕ)
    (useSim : Bool) (n : ℕ) (ck : List Bool) {N : ℕ} (keys : Fin N → List Bool × List Bool)
    (anchor : ℕ) (hlt : anchor < N) (ctxIss : List Bool)
    (st : WordIhatChalBindZKState)
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool))
    (hcnt : st.commitCount = zkSt.length)
    (hcomB : ∀ (ck : List Bool) (msg : IhatComMsg (List Bool) (List Bool)) (zkLen : ℕ),
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
        (encProd encNat encBits (zkLen, cfg.com.eval n ck (encIhatComMsg msg) r)).length ≤
          replyBound n (ck.length + (encIhatComMsg msg).length + zkLen))
    (hissB : ∀ (ck : List Bool) (stmt : IhatIssueStmt (List Bool) (List Bool))
      (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
          (encIhatIssueWit ⟨nfKey, r⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inl pf))).length ≤
          replyBound n (ck.length + (encIhatIssueStmt stmt).length)) :
    (ProbOracleComp.runWith (fun r s => (ihatSecretOpeningZKWordOracle cfg useSim n ck r s).eval)
      (ihatChalBindZKHandlerWord cfg replyBound n ck (List.ofFn keys)
        ((), encWordIhatChalBindQuery (.clientIssue anchor ctxIss)) st) zkSt).map
        (fun ((rep, st'), z') => (rep, st', z')) =
      (ProbComp.eval (cfg.nfKeyGen n)).bind fun nfKey =>
      (ProbComp.eval (cfg.com.openSample n)).bind fun r =>
        let c := cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r
        let zkSt' := zkSt ++ [(⟨nfKey, ctxIss⟩, r)]
        let st1 : WordIhatChalBindZKState := ⟨st.sim, st.commitCount + 1⟩
        (ProbComp.eval
          (if useSim then cfg.issueSys.simulate n ck (encIhatIssueStmt ⟨ctxIss, c⟩)
          else cfg.issueSys.prove n ck (encIhatIssueStmt ⟨ctxIss, c⟩)
            (encIhatIssueWit ⟨nfKey, r⟩))).bind fun pf =>
          if !cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, c⟩) pf then
            PMF.pure (encSilentOption encIhatClientIssueReply none, st1, zkSt')
          else (ProbComp.eval (cfg.sig.sign (keys ⟨anchor, hlt⟩).2
              (cfg.tag n ck c ctxIss))).bind fun σ =>
            if !cfg.sig.verify (keys ⟨anchor, hlt⟩).1 (cfg.tag n ck c ctxIss) σ then
              PMF.pure (encSilentOption encIhatClientIssueReply none, st1, zkSt')
            else
              let tok : IhatSimToken wordIhatCarriers :=
                ⟨zkSt.length, (keys ⟨anchor, hlt⟩).1, ctxIss, nfKey, c, σ⟩
              PMF.pure (encSilentOption encIhatClientIssueReply
                  (some ⟨st.sim.tokens.length, ⟨c, pf⟩, σ⟩),
                ⟨{ st.sim with tokens := st.sim.tokens ++ [tok] }, st.commitCount + 1⟩,
                zkSt') := by
  have hlen : (List.ofFn keys).length = N := List.length_ofFn
  have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
    simp [List.getD, hlt]
  simp only [ihatChalBindZKHandlerWord, wordIhatChalBindQueryDecoder.decode_enc, hlen, hlt,
    ↓reduceIte, hgetD, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ihatSecretOpeningZKWordOracle_commit, pmf_norm, Prod.map_apply, id_eq]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun nfKey hnfKey =>
    Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have htake1 : (encProd encNat encBits (zkSt.length,
      cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r)).take
      (replyBound n (ck.length + (encIhatComMsg ⟨nfKey, ctxIss⟩).length +
        st.commitCount)) =
      encProd encNat encBits (zkSt.length,
        cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r) :=
    List.take_of_length_le (hcnt ▸ hcomB ck ⟨nfKey, ctxIss⟩ zkSt.length r hr)
  rw [htake1]
  simp only [(Decoder.pair Decoder.nat Decoder.bits).decode_enc]
  rw [ihatSecretOpeningZKWordOracle_prove_issue]
  simp only [secretOpeningZKOracle,
    List.mapM_cons, List.mapM_nil, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind, ihatMkWit]
  have hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
      (Sum.inl ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩)
      (Sum.inl ⟨nfKey, r⟩) := by
    simp only [ihatCombinedSys, PresentationSystem.sum, (cfg.toTyped n ck).issueRel_iff]
    cases cfg.proofFreeIssue <;>
      simp [IhatIssueRel, WordIhatConfig.toTyped, ihatBlindComOfWord, blindComOfWord]
  rw [ite_eq_left hrel]
  simp only [ihatCombinedSys, PresentationSystem.sum, WordIhatConfig.toTyped,
    WordPresentationSystem.toPresentationSystem, pmf_norm, Prod.map_apply, id_eq]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm] <;>
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
  · have htake2 := List.take_of_length_le (hissB ck _ nfKey r hnfKey hr pf (Or.inl hpf))
    rw [htake2, (Decoder.option ihatZKProofDecoder).decode_enc]
    by_cases hv : cfg.issueSys.verify n ck
        (encIhatIssueStmt ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩) pf = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
      refine congrArg _ (funext fun σ => ?_)
      by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1
          (cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r) ctxIss) σ = true
      · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm]
      · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm]
    · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
        ProbOracleComp.runWith_pure, pmf_norm]
  · have htake2 := List.take_of_length_le (hissB ck _ nfKey r hnfKey hr pf (Or.inr hpf))
    rw [htake2, (Decoder.option ihatZKProofDecoder).decode_enc]
    by_cases hv : cfg.issueSys.verify n ck
        (encIhatIssueStmt ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩) pf = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
      refine congrArg _ (funext fun σ => ?_)
      by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1
          (cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r) ctxIss) σ = true
      · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm]
      · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm]
    · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
        ProbOracleComp.runWith_pure, pmf_norm]

private lemma ihatChalBindZK_clientRedeem_step (cfg : WordIhatConfig) (replyBound : ℕ → ℕ → ℕ)
    (useSim : Bool) (n : ℕ) (ck : List Bool) {N : ℕ} (keys : Fin N → List Bool × List Bool)
    (tid : ℕ) (anchors : List (List Bool)) (ctxRed chal : List Bool) (showIndex maxShows : ℕ)
    (st : WordIhatChalBindZKState)
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool))
    (ht : IhatSimToken wordIhatCarriers) (htok : st.sim.tokens[tid]? = some ht)
    (hguard : (IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
        withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows)) = true)
    (idx : ℕ)
    (hidx : List.findLastMatchIdx? (fun pk => cfg.sig.verify pk
        (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors = some idx)
    (hzk : ∀ entry ∈ zkSt,
      entry.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
      entry.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support)
    (hredB : ∀ (ck : List Bool)
      (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
      (aux : IhatRedeemAux wordIhatCarriers) (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
          (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inr pf))).length ≤
          replyBound n (ck.length + (encIhatRedeemStmt stmt).length +
            (encIhatRedeemAux aux).length)) :
    (ProbOracleComp.runWith (fun r s => (ihatSecretOpeningZKWordOracle cfg useSim n ck r s).eval)
      (ihatChalBindZKHandlerWord cfg replyBound n ck (List.ofFn keys)
        ((), encWordIhatChalBindQuery
          (.clientRedeem tid anchors ctxRed chal showIndex maxShows)) st) zkSt).map
        (fun ((rep, st'), z') => (rep, st', z')) =
      match zkSt[ht.cid]? with
      | none => PMF.pure (encSilentOption encIhatRedeemRequest none, st, zkSt)
      | some entry =>
        let params : IHAT.RedeemParams wordIhatTypes :=
          ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
        let nf := cfg.deriveNf n ht.nfKey ctxRed showIndex
        let stmt := IhatRedeemStmt.ofParams params nf
        let wit : IhatRedeemWit (List Bool) (List Bool) (List Bool) :=
          ⟨idx, entry.1.nfKey, entry.2, showIndex, ht.sig⟩
        open Classical in
        if (ihatCombinedSys (cfg.toTyped n ck)).rel (Sum.inr stmt) (Sum.inr wit) then
          (ProbComp.eval (if useSim then
              cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt)
            else cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
              (encIhatRedeemWit wit))).map fun pf =>
            (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
              ⟨{ st.sim with
                honestNullifiers := nf :: st.sim.honestNullifiers
                logged := ⟨nf, params⟩ :: st.sim.logged }, st.commitCount⟩, zkSt)
        else PMF.pure (encSilentOption encIhatRedeemRequest none, st, zkSt) := by
  have hdec_none : ∀ (L : ℕ),
      (Decoder.option ihatZKProofDecoder).decode
        ((encSilentOption encIhatZKProof none).take L) = none := by
    intro L
    cases L with
    | zero => rfl
    | succ L => simp [encSilentOption, encOption, Decoder.option]
  simp only [ihatChalBindZKHandlerWord, wordIhatChalBindQueryDecoder.decode_enc, htok, hguard,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm]
  rw [ihatSecretOpeningZKWordOracle_prove_redeem]
  simp only [secretOpeningZKOracle, pmf_norm]
  cases hget : zkSt[ht.cid]? with
  | none =>
    have hmapM : (List.mapM (fun cid => zkSt[cid]?) [ht.cid]).bind
        (fun entries => ihatMkWit entries (Sum.inr ⟨idx, showIndex, ht.sig⟩)) = none := by
      simp [hget]
    rw [hmapM]
    simp only [ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq, hdec_none,
      ProbOracleComp.runWith_pure]
  | some entry =>
    have ⟨hnfE, hrE⟩ := hzk entry (List.mem_of_getElem? hget)
    have hmapM : (List.mapM (fun cid => zkSt[cid]?) [ht.cid]).bind
        (fun entries => ihatMkWit entries (Sum.inr ⟨idx, showIndex, ht.sig⟩)) =
        some (Sum.inr ⟨idx, entry.1.nfKey, entry.2, showIndex, ht.sig⟩) := by
      simp [hget, ihatMkWit]
    rw [hmapM]
    dsimp only
    by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
        (Sum.inr (IhatRedeemStmt.ofParams ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
          (cfg.deriveNf n ht.nfKey ctxRed showIndex)))
        (Sum.inr ⟨idx, entry.1.nfKey, entry.2, showIndex, ht.sig⟩)
    · rw [ite_eq_left hrel, ite_eq_left hrel]
      cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, ihatCombinedSys,
          PresentationSystem.sum, WordIhatConfig.toTyped,
          WordPresentationSystem.toPresentationSystem, pmf_norm, Prod.map_apply, id_eq] <;>
        refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
      · have ht2 := List.take_of_length_le
          (hredB ck _ ⟨idx, showIndex, ht.sig⟩ entry.1.nfKey entry.2 hnfE hrE pf (Or.inl hpf))
        rw [ht2, (Decoder.option ihatZKProofDecoder).decode_enc]
        simp only [ProbOracleComp.runWith_pure, pmf_norm]
      · have ht2 := List.take_of_length_le
          (hredB ck _ ⟨idx, showIndex, ht.sig⟩ entry.1.nfKey entry.2 hnfE hrE pf (Or.inr hpf))
        rw [ht2, (Decoder.option ihatZKProofDecoder).decode_enc]
        simp only [ProbOracleComp.runWith_pure, pmf_norm]
    · rw [ite_eq_right hrel, ite_eq_right hrel]
      simp only [ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq, hdec_none,
        ProbOracleComp.runWith_pure]

private lemma ihatChalBindZK_inv_step (cfg : WordIhatConfig) (replyBound : ℕ → ℕ → ℕ)
    (useSim : Bool) (n : ℕ) (ck : List Bool) {N : ℕ} (keys : Fin N → List Bool × List Bool)
    (hcomB : ∀ (ck : List Bool) (msg : IhatComMsg (List Bool) (List Bool)) (zkLen : ℕ),
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
        (encProd encNat encBits (zkLen, cfg.com.eval n ck (encIhatComMsg msg) r)).length ≤
          replyBound n (ck.length + (encIhatComMsg msg).length + zkLen))
    (hissB : ∀ (ck : List Bool) (stmt : IhatIssueStmt (List Bool) (List Bool))
      (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
          (encIhatIssueWit ⟨nfKey, r⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inl pf))).length ≤
          replyBound n (ck.length + (encIhatIssueStmt stmt).length))
    (hredB : ∀ (ck : List Bool)
      (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
      (aux : IhatRedeemAux wordIhatCarriers) (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
          (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inr pf))).length ≤
          replyBound n (ck.length + (encIhatRedeemStmt stmt).length +
            (encIhatRedeemAux aux).length))
    (req : Unit × List Bool)
    (p : WordIhatChalBindZKState × List (IhatComMsg (List Bool) (List Bool) × List Bool))
    (hp : p.1.commitCount = p.2.length ∧
      ∀ entry ∈ p.2,
        entry.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
        entry.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support) :
    let oW (req : Unit × List Bool)
        (p : WordIhatChalBindZKState × List (IhatComMsg (List Bool) (List Bool) × List Bool)) :=
      (ProbOracleComp.runWith (fun r s => (ihatSecretOpeningZKWordOracle cfg useSim n ck r s).eval)
        (ihatChalBindZKHandlerWord cfg replyBound n ck (List.ofFn keys) req p.1) p.2).map
          fun ((rep, st'), z') => (rep, st', z')
    let oT (req : Unit × List Bool)
        (p : IhatChalBindSimState wordIhatCarriers ×
          List (IhatComMsg (List Bool) (List Bool) × List Bool)) :=
      ProbOracleComp.runWith
        (fun q (s : IhatChalBindSimState wordIhatCarriers ×
            List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
          (ProbOracleComp.runWith
            (fun zq zs => (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
              (ihatCombinedSys (cfg.toTyped n ck)) ihatMkWit useSim zq zs).eval)
            (ihatChalBindSimStep (m := ProbOracleComp (IhatZKSpec wordIhatCarriers))
              (cfg.toTyped n ck) keys ProbOracleComp.sample
              (ProbOracleComp.sample (cfg.toTyped n ck).nfKeyGen)
              (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
              (fun cid s => do
                match ← ProbOracleComp.query
                    (SecretOpeningZKQuery.prove [cid] (Sum.inl s) (Sum.inl ())) with
                | some (Sum.inl pf) => return some pf
                | _ => return none)
              (fun _ k arg => pure ((cfg.toTyped n ck).deriveEval k arg))
              (fun cid s aux => do
                match ← ProbOracleComp.query
                    (SecretOpeningZKQuery.prove [cid] (Sum.inr s) (Sum.inr aux)) with
                | some (Sum.inr pf) => return some pf
                | _ => return none)
              q s.1) s.2).map fun ((rep, st'), z') => (rep, st', z'))
        (match wordIhatChalBindQueryDecoder.decode req.2 with
        | .issue anchor ireq ctxIss =>
          if h : anchor < N then
            encSilentOption encBits <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
          else pure (encSilentOption encBits none)
        | .clientIssue anchor ctxIss =>
          if h : anchor < N then
            encSilentOption encIhatClientIssueReply <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
          else pure (encSilentOption encIhatClientIssueReply none)
        | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
          encSilentOption encIhatRedeemRequest <$>
            ProbOracleComp.query
              (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) p
    (∀ a p', (a, p') ∈ (oW req p).support →
      p'.1.commitCount = p'.2.length ∧
      ∀ entry ∈ p'.2,
        entry.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
        entry.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support) ∧
    (oW req p).map (fun (a, s') => (a, s'.1.sim, s'.2)) = oT req (p.1.sim, p.2) := by
  intro oW oT
  rcases p with ⟨st, zkSt⟩
  rcases hp with ⟨hcnt, hzk⟩
  dsimp only at hcnt hzk
  cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
  | issue anchor ireq ctxIss =>
    have hlen : (List.ofFn keys).length = N := List.length_ofFn
    by_cases hlt : anchor < N
    · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
        simp [List.getD, hlt]
      refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindZKHandlerWord, hq, hlen, hlt, ↓reduceIte] at hm
        split_ifs at hm
        · simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, _, _, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
      · simp only [oW, oT, ihatChalBindZKHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          hgetD, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ihatChalBindSimStep,
          WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
          WordSignatureScheme.toScheme]
        by_cases hv :
            cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
    · refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindZKHandlerWord, hq, hlen, hlt, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
      · simp only [oW, oT, ihatChalBindZKHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          ProbOracleComp.runWith_pure, pmf_norm]
  | clientIssue anchor ctxIss =>
    have hlen : (List.ofFn keys).length = N := List.length_ofFn
    by_cases hlt : anchor < N
    · have hstepEq := ihatChalBindZK_clientIssue_step cfg replyBound useSim n ck keys anchor hlt
        ctxIss st zkSt hcnt hcomB hissB
      have hEqO : oW req (st, zkSt) =
          (ProbOracleComp.runWith
            (fun r s => (ihatSecretOpeningZKWordOracle cfg useSim n ck r s).eval)
            (ihatChalBindZKHandlerWord cfg replyBound n ck (List.ofFn keys)
              ((), encWordIhatChalBindQuery (.clientIssue anchor ctxIss)) st) zkSt).map
            (fun ((rep, st'), z') => (rep, st', z')) := by
        simp only [oW, ihatChalBindZKHandlerWord, hq, wordIhatChalBindQueryDecoder.decode_enc]
      rw [hEqO, hstepEq]
      refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
      · simp only [PMF.mem_support_bind_iff] at hm
        obtain ⟨nfKey, hnfKey, r, hr, pf, _, h1⟩ := hm
        have hzk' : ∀ entry ∈ zkSt ++ [(⟨nfKey, ctxIss⟩, r)],
            entry.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
            entry.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact hzk e h1
          · obtain rfl := List.mem_singleton.mp h2; exact ⟨hnfKey, hr⟩
        split_ifs at h1
        · simp only [pmf_norm, supp_norm] at h1
          obtain ⟨_, rfl, rfl⟩ := h1
          exact ⟨by simp [hcnt], hzk'⟩
        · simp only [PMF.mem_support_bind_iff] at h1
          obtain ⟨σ, _, h2⟩ := h1
          split_ifs at h2 <;>
            (simp only [pmf_norm, supp_norm] at h2; obtain ⟨_, rfl, rfl⟩ := h2;
              exact ⟨by simp [hcnt], hzk'⟩)
      · simp only [oT, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, secretOpeningZKOracle, pmf_norm, Prod.map_apply, id_eq]
        change (ProbComp.eval (cfg.nfKeyGen n)).bind _ = (ProbComp.eval (cfg.nfKeyGen n)).bind _
        refine congrArg _ (funext fun nfKey => ?_)
        change (ProbComp.eval (cfg.com.openSample n)).bind _ =
          (ProbComp.eval (cfg.com.openSample n)).bind _
        refine congrArg _ (funext fun r => ?_)
        have hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
            (Sum.inl ⟨ctxIss, (cfg.toTyped n ck).mint.com.eval ⟨nfKey, ctxIss⟩ r⟩)
            (Sum.inl ⟨nfKey, r⟩) := by
          simp only [ihatCombinedSys, PresentationSystem.sum, (cfg.toTyped n ck).issueRel_iff]
          cases cfg.proofFreeIssue <;> simp [IhatIssueRel]
        simp only [List.mapM_cons, List.mapM_nil, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, Option.pure_def,
          Option.bind_eq_bind, ihatMkWit]
        rw [ite_eq_left hrel]
        simp only [ihatCombinedSys, PresentationSystem.sum, WordIhatConfig.toTyped,
          ihatBlindComOfWord, blindComOfWord, WordSignatureScheme.toScheme,
          WordPresentationSystem.toPresentationSystem, pmf_norm]
        cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm,
            ProbOracleComp.runWith_pure] <;>
          refine congrArg _ (funext fun pf => ?_) <;>
          (by_cases hv : cfg.issueSys.verify n ck
              (encIhatIssueStmt ⟨ctxIss,
                cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩) pf = true
           · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
               pmf_norm]
             refine congrArg _ (funext fun σ => ?_)
             by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1
                 (cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r) ctxIss)
                 σ = true
             · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 ProbOracleComp.runWith_pure, pmf_norm]
             · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte,
                 ProbOracleComp.runWith_pure, pmf_norm]
           · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
               ProbOracleComp.runWith_pure, pmf_norm])
    · refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindZKHandlerWord, hq, hlen, hlt, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
      · simp only [oW, oT, ihatChalBindZKHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          ProbOracleComp.runWith_pure, pmf_norm]
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    cases htok : st.sim.tokens[tid]? with
    | none =>
      refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindZKHandlerWord, hq, htok, ProbOracleComp.runWith_pure,
          pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
      · simp only [oW, oT, ihatChalBindZKHandlerWord, hq, htok, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, ProbOracleComp.runWith_pure,
          pmf_norm, Prod.map_apply, id_eq]
    | some ht =>
      cases hguard : (IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
          withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows)) with
      | false =>
        have hg' : (IHAT.validAnchorSet anchors &&
            (withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length) &&
            decide (showIndex < maxShows)) = false := by
          simpa only [Bool.and_assoc] using hguard
        refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
        · simp only [oW, ihatChalBindZKHandlerWord, hq, htok, hguard, Bool.not_false,
            ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
        · simp only [oW, oT, ihatChalBindZKHandlerWord, hq, htok, hguard, hg', Bool.not_false,
            ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ihatChalBindSimStep, WordIhatConfig.toTyped, IhatConfig.withinCaps,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
      | true =>
        have hg' : (IHAT.validAnchorSet anchors &&
            (withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length) &&
            decide (showIndex < maxShows)) = true := by
          simpa only [Bool.and_assoc] using hguard
        cases hidx : List.findLastMatchIdx? (fun pk => cfg.sig.verify pk
            (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
          · simp only [oW, ihatChalBindZKHandlerWord, hq, htok, hguard, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_pure, pmf_norm,
              supp_norm] at hm
            obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
          · simp only [oW, oT, ihatChalBindZKHandlerWord, hq, htok, hguard, hg', Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ihatChalBindSimStep, WordIhatConfig.toTyped,
              IhatConfig.withinCaps, WordSignatureScheme.toScheme,
              ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
        | some idx =>
          have hstepW := ihatChalBindZK_clientRedeem_step cfg replyBound useSim n ck keys tid
            anchors ctxRed chal showIndex maxShows st zkSt ht htok hguard idx hidx hzk hredB
          have hEqO : oW req (st, zkSt) =
              (ProbOracleComp.runWith
                (fun r s => (ihatSecretOpeningZKWordOracle cfg useSim n ck r s).eval)
                (ihatChalBindZKHandlerWord cfg replyBound n ck (List.ofFn keys)
                  ((), encWordIhatChalBindQuery
                    (.clientRedeem tid anchors ctxRed chal showIndex maxShows)) st) zkSt).map
                (fun ((rep, st'), z') => (rep, st', z')) := by
            simp only [oW, ihatChalBindZKHandlerWord, hq, wordIhatChalBindQueryDecoder.decode_enc]
          rw [hEqO, hstepW]
          refine ⟨fun a ⟨st', zkSt'⟩ hm => ?_, ?_⟩
          · cases hget : zkSt[ht.cid]? with
            | none =>
              simp only [hget, pmf_norm, supp_norm] at hm
              obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
            | some entry =>
              simp only [hget] at hm
              by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
                  (Sum.inr (IhatRedeemStmt.ofParams ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                    (cfg.deriveNf n ht.nfKey ctxRed showIndex)))
                  (Sum.inr ⟨idx, entry.1.nfKey, entry.2, showIndex, ht.sig⟩)
              · rw [ite_eq_left hrel] at hm
                simp only [pmf_norm, supp_norm] at hm
                obtain ⟨_, _, hEq⟩ := hm
                rcases hEq with ⟨_, rfl, rfl⟩; exact ⟨hcnt, hzk⟩
              · rw [ite_eq_right hrel] at hm
                simp only [pmf_norm, supp_norm] at hm
                obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hcnt, hzk⟩
          · have hsigEq : (cfg.toTyped n ck).mint.sig.verify = cfg.sig.verify := rfl
            have htagEq : (cfg.toTyped n ck).mint.tag = cfg.tag n ck := rfl
            have hcapS : (cfg.toTyped n ck).maxShowsCap = cfg.maxShowsCap n := rfl
            have hcapA : (cfg.toTyped n ck).maxAnchorsCap = cfg.maxAnchorsCap n := rfl
            have hderEq : (cfg.toTyped n ck).deriveNf = cfg.deriveNf n := rfl
            simp only [oT, hq, htok, IhatConfig.withinCaps, IhatConfig.deriveEval, hcapS, hcapA,
              hderEq, hsigEq, htagEq, hg', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ihatChalBindSimStep,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, secretOpeningZKOracle,
              pmf_norm, Prod.map_apply, id_eq]
            cases hget : zkSt[ht.cid]? with
            | none =>
              have hmapM : (List.mapM (fun cid => zkSt[cid]?) [ht.cid]).bind
                  (fun entries => ihatMkWit entries (Sum.inr ⟨idx, showIndex, ht.sig⟩)) =
                  none := by simp [hget]
              rw [hmapM]
              simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, pmf_norm]
            | some entry =>
              have hmapM : (List.mapM (fun cid => zkSt[cid]?) [ht.cid]).bind
                  (fun entries => ihatMkWit entries (Sum.inr ⟨idx, showIndex, ht.sig⟩)) =
                  some (Sum.inr ⟨idx, entry.1.nfKey, entry.2, showIndex, ht.sig⟩) := by
                simp [hget, ihatMkWit]
              rw [hmapM]
              dsimp only
              by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
                  (Sum.inr (IhatRedeemStmt.ofParams ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                    (cfg.deriveNf n ht.nfKey ctxRed showIndex)))
                  (Sum.inr ⟨idx, entry.1.nfKey, entry.2, showIndex, ht.sig⟩)
              · rw [ite_eq_left hrel, ite_eq_left hrel]
                cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, ihatCombinedSys,
                  PresentationSystem.sum, WordIhatConfig.toTyped,
                  WordPresentationSystem.toPresentationSystem, ProbOracleComp.runWith_pure,
                  pmf_norm] <;> rfl
              · rw [ite_eq_right hrel, ite_eq_right hrel]
                simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, pmf_norm]

/-- Exact `PMF` law equality equating `ihatSecretOpeningZKWordGame` on `ihatChalBindZKDistWord`
with `ck`-averaged `secretOpeningZKExperiment` on `ihatChalBindZKDist` for both real
(`useSim = false`) and simulated (`useSim = true`) worlds. -/
theorem eval_ihatSecretOpeningZKWordGame_ihatChalBindZKDistWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (replyBound : ℕ → ℕ → ℕ) (A : WordIhatChalBindAdversary)
    (useSim : Bool) (n : ℕ)
    (hcomB : ∀ (ck : List Bool) (msg : IhatComMsg (List Bool) (List Bool)) (zkLen : ℕ),
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
        (encProd encNat encBits (zkLen, cfg.com.eval n ck (encIhatComMsg msg) r)).length ≤
          replyBound n (ck.length + (encIhatComMsg msg).length + zkLen))
    (hissB : ∀ (ck : List Bool) (stmt : IhatIssueStmt (List Bool) (List Bool))
      (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
          (encIhatIssueWit ⟨nfKey, r⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inl pf))).length ≤
          replyBound n (ck.length + (encIhatIssueStmt stmt).length))
    (hredB : ∀ (ck : List Bool)
      (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
      (aux : IhatRedeemAux wordIhatCarriers) (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
          (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inr pf))).length ≤
          replyBound n (ck.length + (encIhatRedeemStmt stmt).length +
            (encIhatRedeemAux aux).length)) :
    ProbComp.eval (ihatSecretOpeningZKWordGame cfg
        (ihatChalBindZKDistWord cfg numKeys replyBound A) useSim n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (secretOpeningZKExperiment (cfg.toTyped n ck).mint.com
          (ihatCombinedSys (cfg.toTyped n ck)) ihatMkWit
          (ihatChalBindZKDist (cfg.toTyped n ck) (numKeys n) (A.toTyped n ck (numKeys n)))
          useSim) := by
  simp only [ihatSecretOpeningZKWordGame, ihatChalBindZKDistWord, secretOpeningZKExperiment,
    ihatChalBindZKDist, WordIhatChalBindAdversary.toTyped,
    ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_run_interpret, runWith_simulateState, ProbOracleComp.runWith_simulate,
    pmf_norm]
  refine congrArg _ (funext fun ck => ?_)
  rw [← OracleComp.map_ofFn_replicateFin]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun keys => ?_)
  have hkeysMap : (List.ofFn keys).map Prod.fst = List.ofFn (fun k => (keys k).1) := by
    rw [List.map_ofFn]; rfl
  rw [hkeysMap]
  let inv (p : WordIhatChalBindZKState × List (IhatComMsg (List Bool) (List Bool) × List Bool)) :
      Prop :=
    p.1.commitCount = p.2.length ∧
    ∀ entry ∈ p.2,
      entry.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
      entry.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support
  have hsim := ProbOracleComp.runWith_map_state_of_invariant _ _
    (fun p => (p.1.sim, p.2)) inv
    (fun req p hp => (ihatChalBindZK_inv_step cfg replyBound useSim n ck keys hcomB hissB hredB
      req p hp).1)
    (fun req p hp => (ihatChalBindZK_inv_step cfg replyBound useSim n ck keys hcomB hissB hredB
      req p hp).2)
    (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
    ((⟨⟨[], [], []⟩, 0⟩ : WordIhatChalBindZKState), []) ⟨rfl, fun _ h => nomatch h⟩
  have hacc := congrArg (·.map fun (out, st, _) =>
      ihatChalBindSimAccept (cfg.toTyped n ck) (fun k => (keys k).1) st out) hsim
  change (ProbOracleComp.runWith _
      (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
      ((⟨⟨[], [], []⟩, 0⟩ : WordIhatChalBindZKState), [])).map
      (fun (x : IHAT.ChalBindOutput wordIhatTypes × WordIhatChalBindZKState ×
        List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
        ihatChalBindSimAcceptWord cfg n ck (List.ofFn fun k => (keys k).1) x.2.1.sim x.1) =
    (ProbOracleComp.runWith _
      (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
      ((⟨[], [], []⟩ : IhatChalBindSimState wordIhatCarriers), [])).map
      (fun (x : IHAT.ChalBindOutput wordIhatTypes × IhatChalBindSimState wordIhatCarriers ×
        List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
        ihatChalBindSimAccept (cfg.toTyped n ck) (fun k => (keys k).1) x.2.1 x.1)
  dsimp only [StateT.run]
  simp only [PMF.map_comp, Function.comp_def] at hacc
  rw [show (fun (x : IHAT.ChalBindOutput wordIhatTypes × WordIhatChalBindZKState ×
      List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
      ihatChalBindSimAcceptWord cfg n ck (List.ofFn fun k => (keys k).1) x.2.1.sim x.1) =
    (fun x => ihatChalBindSimAccept (cfg.toTyped n ck) (fun k => (keys k).1) x.2.1.sim x.1) from
    funext fun x =>
      ihatChalBindSimAcceptWord_eq_toTyped cfg n ck (fun k => (keys k).1) x.2.1.sim x.1]
  refine hacc.trans (congrArg (PMF.map _) (congrArg (ProbOracleComp.runWith · _ _) ?_))
  funext req state
  refine congrArg₂ (fun f p => ProbOracleComp.runWith f p state) ?_ ?_
  · funext q s
    congr 3
    · funext cid st; congr 1; funext x; rcases x with _ | (_ | _) <;> rfl
    · funext cid st aux; congr 1; funext x; rcases x with _ | (_ | _) <;> rfl
  · cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl

end Cslib.Crypto.AnonymousToken.MintPresent
