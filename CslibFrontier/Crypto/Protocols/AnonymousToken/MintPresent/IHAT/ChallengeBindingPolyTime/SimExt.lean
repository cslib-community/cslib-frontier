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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Word-Level Sim-Ext Reduction for `IHAT-ChalBind`

Certifies Reduction 4 (`ihatChalBindSimExtAdv` → `ihatChalBindSimExtAdvWord`) of
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`:
a **syntactically extractor-independent** uniform strict oracle-PPT fresh-statement
simulation-extractability adversary against `cfg.redeemSys`, with an exact `PMF` law equality
equating `ihatRedeemSimExtWordGame` on `ihatChalBindSimExtAdvWord` with `ck`-averaged
`simExtractFailExperiment` on `ihatChalBindSimExtAdv` at `cfg.toFixedNfTyped nfLen n ck`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatG3State`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encWordIhatG3State`: word-level `G₃` state with lazy
  nullifier cache and its `enc_structure` word encoding.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatRedeemSimExtWordGame`: word-level fresh-statement
  simulation-extractability game for `cfg.redeemSys`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimExtHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimExtAdvWord`: certified word-level
  extractor-independent Sim-Ext adversary realizing `ihatChalBindSimExtAdv`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatRedeemSimProof_bound`: extracts a polynomial-
  time simulated redemption-proof length bound from `cfg.redeemSys.simulate_ppt`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatChalBindSimExtAdvWord`: uniform strict
  oracle-PPT certificate for `ihatChalBindSimExtAdvWord`.
* `eval_ihatRedeemSimExtWordGame_ihatChalBindSimExtAdvWord_eq`:
  exact `PMF` law equality against `ck`-averaged `simExtractFailExperiment` on
  `ihatChalBindSimExtAdv`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF (MultiKeyPrfQuery)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Word-level `G₃` state, encoding, and games -/

/-- Word-level `G₃` state pairing `IhatChalBindSimState wordIhatCarriers` with a lazy uniform
nullifier cache keyed by `(tid, ctxRed, showIndex)`. -/
structure WordIhatG3State where
  /-- Base challenge-binding simulation state. -/
  base : IhatChalBindSimState wordIhatCarriers
  /-- Lazy uniform nullifier cache mapping `(tid, ⟨ctxRed, showIndex⟩)` to bit-string nullifiers.
  -/
  rfCache : List ((ℕ × IhatDeriveArg (List Bool)) × List Bool)

/-- Word encoding for `WordIhatG3State` with `@[fun_prop]` field projections and constructor. -/
enc_structure encWordIhatG3State : WordIhatG3State where
  base : encIhatChalBindSimState,
  rfCache : (encList (encProd (encProd encNat encIhatDeriveArg) encBits))

attribute [fun_prop] encWordIhatG3State_base_polyTime encWordIhatG3State_rfCache_polyTime
  encWordIhatG3State_mk_polyTime

/-- Word-level fresh-statement simulation-extractability game for `cfg.redeemSys`, averaged over
`ck ← cfg.com.keyGen n` with an extractor-independent adaptive oracle adversary `B n ck`. -/
@[expose] noncomputable def ihatRedeemSimExtWordGame (cfg : WordIhatConfig)
    (redExtract : ℕ → List Bool →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) → List Bool →
      Option (IhatRedeemWit (List Bool) (List Bool) (List Bool)))
    (B : ℕ → List Bool → FunctionOracleComp Unit
      (Option (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)))
    (n : ℕ) : Experiment := do
  let ck ← cfg.com.keyGen n
  simExtractFailExperiment (cfg.toTyped n ck).redeemSys (redExtract n ck)
    (ProbOracleComp.simulate
      (fun req : Unit × List Bool => ProbOracleComp.query (ihatRedeemStmtDecoder.decode req.2))
      (B n ck))


/-- Polynomial-time length bound on simulated redemption proofs of `cfg.redeemSys`. -/
theorem exists_ihatRedeemSimProof_bound (cfg : WordIhatConfig) :
    ∃ (proofBound : ℕ → ℕ → ℕ),
      ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      (∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂) ∧
      ∀ n ck stmt pf,
        pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck stmt)).support →
        pf.length ≤ proofBound n (ck.length + stmt.length) := by
  obtain ⟨c, d, hlen⟩ := cfg.redeemSys.simulate_ppt.length_le
  refine ⟨fun n L => c * (2 * n + 2 * L + 9) ^ d, ?_, ?_, ?_⟩
  · have : ComputableInPolyTime (fun p : ℕ × ℕ => c * (2 * p.1 + 2 * p.2 + 9) ^ d)
        (encProd encUnary encUnary) encUnary := by fun_prop
    exact this
  · intro n L₁ L₂ hL
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  · intro n ck stmt pf hpf
    have h := hlen (n, ck, stmt) pf hpf
    refine h.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
    enc_len


/-! ### 2. Word-level Sim-Ext and target-preimage reductions -/

/-- Open stateful `IHAT-ChalBind` handler for `ihatChalBindSimExtAdvWord`: simulates issuance with
dummy commitments and simulated proofs, serves `clientRedeem` nullifiers from a lazy uniform
`nfLen n`-bit cache, and queries the external `simProve` oracle for redemption proofs (truncated
by `proofBound`). -/
@[expose] noncomputable def ihatChalBindSimExtHandlerWord (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (proofBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List (List Bool × List Bool))
    (req : Unit × List Bool) (st : WordIhatG3State) :
    FunctionOracleComp Unit (List Bool × WordIhatG3State) :=
  match wordIhatChalBindQueryDecoder.decode req.2 with
  | .issue anchor ireq ctxIss =>
    if anchor < keys.length then
      if !cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof then
        pure (encSilentOption encBits none, st)
      else do
        let σ ← ProbOracleComp.sample
          (cfg.sig.sign (keys.getD anchor ([], [])).2 (cfg.tag n ck ireq.c ctxIss))
        pure (encSilentOption encBits (some σ), st)
    else pure (encSilentOption encBits none, st)
  | .clientIssue anchor ctxIss =>
    if anchor < keys.length then do
      let r ← ProbOracleComp.sample (cfg.com.openSample n)
      let c := cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r
      let stmt : IhatIssueStmt (List Bool) (List Bool) := ⟨ctxIss, c⟩
      let pf ← ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))
      if !cfg.issueSys.verify n ck (encIhatIssueStmt stmt) pf then
        pure (encSilentOption encIhatClientIssueReply none, st)
      else do
        let kp := keys.getD anchor ([], [])
        let σ ← ProbOracleComp.sample (cfg.sig.sign kp.2 (cfg.tag n ck c ctxIss))
        if !cfg.sig.verify kp.1 (cfg.tag n ck c ctxIss) σ then
          pure (encSilentOption encIhatClientIssueReply none, st)
        else
          let tid := st.base.tokens.length
          let tok : IhatSimToken wordIhatCarriers :=
            ⟨0, kp.1, ctxIss, (dummyMsg n).nfKey, c, σ⟩
          pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
            ⟨{ st.base with tokens := st.base.tokens ++ [tok] }, st.rfCache⟩)
    else pure (encSilentOption encIhatClientIssueReply none, st)
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    match st.base.tokens[tid]? with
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
        | some _ => do
          let key : ℕ × IhatDeriveArg (List Bool) := (tid, ⟨ctxRed, showIndex⟩)
          let (nf, cache') ←
            match st.rfCache.lookup key with
            | some nf0 => pure (nf0, st.rfCache)
            | none => do
              let nf0 ← ProbOracleComp.sample (BitString.sampleList (nfLen n))
              pure (nf0, (key, nf0) :: st.rfCache)
          let stmt := IhatRedeemStmt.ofParams params nf
          let stmtW := encIhatRedeemStmt stmt
          let pf ← List.take (proofBound n (ck.length + stmtW.length)) <$>
            ProbOracleComp.query ((), stmtW)
          pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
            ⟨{ st.base with
              honestNullifiers := nf :: st.base.honestNullifiers
              logged := ⟨nf, params⟩ :: st.base.logged }, cache'⟩)

/-- Certified extractor-independent word-level strict oracle-PPT Sim-Ext adversary realizing
`ihatChalBindSimExtAdv`. -/
@[expose] noncomputable def ihatChalBindSimExtAdvWord (cfg : WordIhatConfig) (nfLen numKeys : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (proofBound : ℕ → ℕ → ℕ)
    (A : WordIhatChalBindAdversary) :
    ℕ → List Bool → FunctionOracleComp Unit
      (Option (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) :=
  fun n ck => do
    let keys ← ProbOracleComp.sample (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))
    let pks := keys.map Prod.fst
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound n ck keys))
      (A n (encProd encBits (encList encBits) (ck, pks)))).run ⟨⟨[], [], []⟩, []⟩
    let out := res.1
    if decide (out.req.nf.length = nfLen n) &&
        ihatChalBindSimAcceptWord cfg n ck pks res.2.base out then
      return some (IhatRedeemStmt.ofParams out.params out.req.nf, out.req.proof)
    else return none

/-! ### 3. Encoded state-growth helpers and uniform strict-PPT certificates -/

/-- Appending one token increases `encWordIhatG3State` by `8 * |tok| + 4`. -/
theorem length_encWordIhatG3State_append_token (st : WordIhatG3State)
    (tok : IhatSimToken wordIhatCarriers) :
    (encWordIhatG3State ⟨{ st.base with tokens := st.base.tokens ++ [tok] }, st.rfCache⟩).length =
      (encWordIhatG3State st).length + 8 * (encIhatSimToken tok).length + 4 := by
  simp only [encWordIhatG3State_apply, length_encProd, length_encIhatChalBindSimState_append_token]
  omega

/-- Prepending a redemption entry without a cache miss increases `encWordIhatG3State` linearly. -/
theorem length_encWordIhatG3State_cons_redeem_hit (st : WordIhatG3State) (nf : List Bool)
    (params : IHAT.RedeemParams wordIhatTypes) :
    (encWordIhatG3State ⟨{ st.base with
        honestNullifiers := nf :: st.base.honestNullifiers
        logged := ⟨nf, params⟩ :: st.base.logged }, st.rfCache⟩).length =
      (encWordIhatG3State st).length +
        2 * (4 * nf.length + 2 + (2 * (encIhatChalBindEntry ⟨nf, params⟩).length + 1)) := by
  simp only [encWordIhatG3State_apply, length_encProd]
  rw [length_encIhatChalBindSimState_cons_redeem]
  omega

/-- Prepending a redemption entry and a new cache entry increases `encWordIhatG3State` linearly. -/
theorem length_encWordIhatG3State_cons_redeem_miss (st : WordIhatG3State) (nf : List Bool)
    (params : IHAT.RedeemParams wordIhatTypes) (k : ℕ × IhatDeriveArg (List Bool)) :
    (encWordIhatG3State ⟨{ st.base with
        honestNullifiers := nf :: st.base.honestNullifiers
        logged := ⟨nf, params⟩ :: st.base.logged }, (k, nf) :: st.rfCache⟩).length =
      (encWordIhatG3State st).length +
        2 * (4 * nf.length + 2 + (2 * (encIhatChalBindEntry ⟨nf, params⟩).length + 1)) +
        (2 * (encProd (encProd encNat encIhatDeriveArg) encBits (k, nf)).length + 1) := by
  have hcons : (encList (encProd (encProd encNat encIhatDeriveArg) encBits)
      ((k, nf) :: st.rfCache)).length =
      2 * (encProd (encProd encNat encIhatDeriveArg) encBits (k, nf)).length + 1 +
        (encList (encProd (encProd encNat encIhatDeriveArg) encBits) st.rfCache).length := by
    simp only [length_encList, List.map_cons, List.sum_cons]
  simp only [encWordIhatG3State_apply, length_encProd, hcons]
  rw [length_encIhatChalBindSimState_cons_redeem]
  omega

private lemma mem_of_lookup_eq_some'' {α β : Type*} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: tl, h => by
    simp only [List.lookup_cons] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk] at h
      obtain rfl := beq_iff_eq.mp hk
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some'' h)

private def tokenAtG3 (l : List (IhatSimToken wordIhatCarriers)) (i : ℕ) :
    Option (IhatSimToken wordIhatCarriers) := l[i]?

private def ltBinG3 (a b : ℕ) : Bool := decide (a < b)

private theorem isOraclePPTOn_ihatChalBindSimExtHandlerWord (cfg : WordIhatConfig)
    {nfLen : ℕ → ℕ} {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    {proofBound : ℕ → ℕ → ℕ}
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hproof : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
      encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
    IsOraclePPTOn (encHandlerCall callerEnc encUnit encWordIhatG3State)
      (encProd encBits encWordIhatG3State)
      (fun ⟨a, req, st⟩ =>
        ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound a.1.1 a.1.2 a.2 req st) := by
  intro callerEnc
  let encH := encHandlerCall callerEnc encUnit encWordIhatG3State
  have heqSum : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × List Bool)) ×
          (Unit × List Bool) × WordIhatG3State =>
        wordIhatChalBindQueryEquiv (wordIhatChalBindQueryDecoder.decode x.2.1.2))
      encH
      (encSum (encProd encUnary (encProd encIhatIssueRequest encBits))
        (encSum (encProd encUnary encBits)
          (encProd encNat (encProd (encList encBits)
            (encProd encBits (encProd encBits (encProd encNat encNat))))))) :=
    (ComputableInPolyTime.of_eq (f := wordIhatChalBindQueryEquiv)
      (encIn := encWordIhatChalBindQuery) (fun q => by cases q <;> rfl)).comp (by realize_ppt)
  have hsum : IsOraclePPTOn encH (encProd encBits encWordIhatG3State) fun x =>
      Sum.elim
        (fun v : ℕ × IhatIssueRequest (List Bool) (List Bool) × List Bool =>
          let anchor := v.1
          let ireq := v.2.1
          let ctxIss := v.2.2
          if anchor < x.1.2.length then
            if !cfg.issueSys.verify x.1.1.1 x.1.1.2
                (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof then
              pure (encSilentOption encBits none, x.2.2)
            else do
              let σ ← ProbOracleComp.sample
                (cfg.sig.sign (x.1.2.getD anchor ([], [])).2
                  (cfg.tag x.1.1.1 x.1.1.2 ireq.c ctxIss))
              pure (encSilentOption encBits (some σ), x.2.2)
          else pure (encSilentOption encBits none, x.2.2))
        (Sum.elim
          (fun v : ℕ × List Bool =>
            let anchor := v.1
            let ctxIss := v.2
            let n := x.1.1.1
            let ck := x.1.1.2
            let keys := x.1.2
            let st := x.2.2
            if anchor < keys.length then do
              let r ← ProbOracleComp.sample (cfg.com.openSample n)
              let c : List Bool := cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r
              let stmt : IhatIssueStmt (List Bool) (List Bool) := ⟨ctxIss, c⟩
              let pf ← ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))
              if !cfg.issueSys.verify n ck (encIhatIssueStmt stmt) pf then
                pure (encSilentOption encIhatClientIssueReply none, st)
              else
                let kp := keys.getD anchor ([], [])
                do
                  let σ ← ProbOracleComp.sample (cfg.sig.sign kp.2 (cfg.tag n ck c ctxIss))
                  if !cfg.sig.verify kp.1 (cfg.tag n ck c ctxIss) σ then
                    pure (encSilentOption encIhatClientIssueReply none, st)
                  else
                    let tid := st.base.tokens.length
                    let tok : IhatSimToken wordIhatCarriers :=
                      ⟨0, kp.1, ctxIss, (dummyMsg n).nfKey, c, σ⟩
                    pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
                      ⟨{ st.base with tokens := st.base.tokens ++ [tok] }, st.rfCache⟩)
            else pure (encSilentOption encIhatClientIssueReply none, st))
          (fun v : ℕ × List (List Bool) × List Bool × List Bool × ℕ × ℕ =>
            let tid := v.1
            let anchors := v.2.1
            let ctxRed := v.2.2.1
            let chal := v.2.2.2.1
            let showIndex := v.2.2.2.2.1
            let maxShows := v.2.2.2.2.2
            let n := x.1.1.1
            let ck := x.1.1.2
            let st := x.2.2
            match tokenAtG3 st.base.tokens tid with
            | none => pure (encSilentOption encIhatRedeemRequest none, st)
            | some ht =>
              let params : IHAT.RedeemParams wordIhatTypes :=
                ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
              if !(IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
                  withinCap (cfg.maxAnchorsCap n) anchors.length &&
                  ltBinG3 showIndex maxShows) then
                pure (encSilentOption encIhatRedeemRequest none, st)
              else
                let tgt := cfg.tag n ck ht.c ht.ctxIss
                match findLastSigIdx cfg tgt ht.sig anchors with
                | none => pure (encSilentOption encIhatRedeemRequest none, st)
                | some _ => do
                  let key : ℕ × IhatDeriveArg (List Bool) := (tid, ⟨ctxRed, showIndex⟩)
                  let (nf, cache') ←
                    match st.rfCache.lookup key with
                    | some nf0 => pure (nf0, st.rfCache)
                    | none => do
                      let nf0 ← ProbOracleComp.sample (BitString.sampleList (nfLen n))
                      pure (nf0, (key, nf0) :: st.rfCache)
                  let stmt := IhatRedeemStmt.ofParams params nf
                  let stmtW := encIhatRedeemStmt stmt
                  let pf ← List.take (proofBound n (ck.length + stmtW.length)) <$>
                    ProbOracleComp.query ((), stmtW)
                  pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                    ⟨{ st.base with
                      honestNullifiers := nf :: st.base.honestNullifiers
                      logged := ⟨nf, params⟩ :: st.base.logged }, cache'⟩)))
        (wordIhatChalBindQueryEquiv (wordIhatChalBindQueryDecoder.decode x.2.1.2)) := by
    have _ := cfg.com.openSample_ppt
    have _ := cfg.com.eval_polyTime
    have _ := cfg.sig.sign_ppt
    have _ := cfg.issueSys.simulate_ppt
    have _ := computableInPolyTime_findLastSigIdx cfg
    have _ := isPPTOn_sampleList
    have _ : ComputableInPolyTime (fun p : List (IhatSimToken wordIhatCarriers) × ℕ =>
        tokenAtG3 p.1 p.2)
        (encProd (encList encIhatSimToken) encNat) (encSilentOption encIhatSimToken) :=
      ComputableInPolyTime.listGetElem?_binary encIhatSimToken
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => ltBinG3 p.1 p.2)
        (encProd encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    realize_ppt
  refine hsum.congr fun ⟨a, req, st⟩ _ _ _ => congrArg (ProbOracleComp.runWith _ · _) ?_
  dsimp only [ihatChalBindSimExtHandlerWord, tokenAtG3, ltBinG3, findLastSigIdx]
  cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl

/-- `ihatChalBindSimExtAdvWord` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_ihatChalBindSimExtAdvWord (cfg : WordIhatConfig)
    {nfLen numKeys : ℕ → ℕ} {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    {proofBound : ℕ → ℕ → ℕ} {A : WordIhatChalBindAdversary}
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hproof : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hA : IsOraclePPT encIhatChalBindOutput A) :
    IsOraclePPT
      (encSilentOption (encProd encIhatRedeemStmt encBits))
      (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A) := by
  let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
  obtain ⟨cA, dA, hA_qb⟩ := hA.on.query_bounds
  obtain ⟨cO, dO, hO_len⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cE, dE, hE_len⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cDum, dDum, hDum_len⟩ := hdummy.polyBounded_length.exists_le
  obtain ⟨cNf, dNf, hNf_len⟩ := hnfLen.polyBounded_length.exists_le
  obtain ⟨cTag, dTag, hTag_len⟩ := cfg.tag_polyTime.polyBounded_length.exists_le
  obtain ⟨cSig, dSig, hSig_len⟩ := cfg.sig.sign_ppt.length_le
  obtain ⟨cQ, dQ, hQ_len⟩ :=
    wordIhatChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  let prep (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ × List Bool :=
    (a.1.1, encProd encBits (encList encBits) (a.1.2, a.2.map Prod.fst))
  let budget (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cA * ((encProd encUnary encBits (prep a)).length + 1) ^ dA
  have hprep : ComputableInPolyTime prep callerEnc (encProd encUnary encBits) := by
    dsimp only [prep, callerEnc]; realize_ppt
  have hbudget : ComputableInPolyTime budget callerEnc encUnary := by
    have hlen : ComputableInPolyTime (fun a => (encProd encUnary encBits (prep a)).length)
        callerEnc encUnary :=
      ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.of_eq (f := encProd encUnary encBits) (encOut := encBits)
          (fun _ => rfl)).comp hprep)
    dsimp only [budget]; realize_ppt
  let L0 (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := (callerEnc a).length
  let oCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cO * (L0 a + 1) ^ dO
  let dumCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cDum * (L0 a + 1) ^ dDum
  let nfCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cNf * (L0 a + 1) ^ dNf
  let qCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cQ * (budget a + 1) ^ dQ
  let cCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cE * (2 * L0 a + 1 + (2 * L0 a + 1 + (2 * dumCap a + 1 + oCap a)) + 1) ^ dE
  let tagCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cTag * (2 * L0 a + 1 + (2 * L0 a + 1 + (2 * cCap a + 1 + qCap a)) + 1) ^ dTag
  let sigCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cSig * (2 * L0 a + 1 + tagCap a + 1) ^ dSig
  let tokCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    2 * L0 a + 2 * qCap a + 2 * dumCap a + 2 * cCap a + sigCap a + 32
  let growth (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    16 * tokCap a + 24 * nfCap a + 64 * qCap a + 160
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
  have hgrowthPoly : PolyBounded L0 growth := by
    dsimp only [growth, tokCap, sigCap, tagCap, cCap, qCap, nfCap, dumCap, oCap]
    growth_poly
  let inv (a : (ℕ × List Bool) × List (List Bool × List Bool)) (_ : ℕ) (st : WordIhatG3State) :
      Prop :=
    (∀ ht ∈ st.base.tokens, (encIhatSimToken ht).length ≤ tokCap a) ∧
    (∀ p ∈ st.rfCache, p.2.length ≤ nfCap a)
  have hloop : IsOraclePPTOn callerEnc (encProd encIhatChalBindOutput encWordIhatG3State)
      (fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound a.1.1 a.1.2 a.2))
          (A a.1.1 (encProd encBits (encList encBits) (a.1.2, a.2.map Prod.fst)))).run
          ⟨⟨[], [], []⟩, []⟩) :=
    hA.on.run_interpret_preprocess_open_of_budget
      (input := callerEnc)
      (operationEncoding := encUnit)
      (stateEncoding := encWordIhatG3State)
      (prepare := prep)
      (initial := fun _ => ⟨⟨[], [], []⟩, []⟩)
      (budget := budget) (growth := growth)
      hprep
      (isOraclePPTOn_ihatChalBindSimExtHandlerWord cfg hnfLen hdummy hproof)
      (by dsimp only [callerEnc]; realize_ppt)
      hbudget
      (fun a => (hA_qb (prep a)).1)
      (fun a => (hA_qb (prep a)).2)
      inv
      (fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
      hgrowthPoly
      (fun ⟨⟨n, ck⟩, keys⟩ k req st _ hreq ⟨htoks, hcache⟩ res hres => by
        have hdecQ : (encWordIhatChalBindQuery (wordIhatChalBindQueryDecoder.decode req.2)).length ≤
            qCap ((n, ck), keys) := by
          have h := hQ_len req.2
          simp only [encBits_apply] at h
          exact h.trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ))
        have hnLe : n ≤ L0 ((n, ck), keys) := by dsimp only [L0, callerEnc]; enc_len
        have hckLe : ck.length ≤ L0 ((n, ck), keys) := by dsimp only [L0, callerEnc]; enc_len
        have hkeysLe : (encList (encProd encBits encBits) keys).length ≤ L0 ((n, ck), keys) := by
          dsimp only [L0, callerEnc]; enc_len
        dsimp only [ihatChalBindSimExtHandlerWord] at hres
        cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
        | issue anchor ireq ctxIss =>
          simp only [hq] at hres
          split_ifs at hres
          · supp_cases hres; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
          · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
            obtain ⟨_, _, hpost⟩ := hres
            supp_cases hpost; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
          · supp_cases hres; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
        | clientIssue anchor ctxIss =>
          simp only [hq] at hres hdecQ
          have hctxLe : ctxIss.length ≤ qCap ((n, ck), keys) := by
            enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
          split_ifs at hres with hlt
          · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
            obtain ⟨r, hr, pf, _, hpost⟩ := hres
            have hrS := (ProbOracleComp.support_sample _).subset hr
            split_ifs at hpost
            · supp_cases hpost; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
            · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hpost
              obtain ⟨σ, hσ, hpost2⟩ := hpost
              have hσS := (ProbOracleComp.support_sample _).subset hσ
              split_ifs at hpost2
              · supp_cases hpost2; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
              · supp_cases hpost2
                have hrLen : r.length ≤ oCap ((n, ck), keys) := by
                  have h := hO_len n r hrS
                  simp only [encBits_apply, encUnary_apply, List.length_replicate] at h
                  exact h.trans (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))
                have hdumLen : (encIhatComMsg (dummyMsg n)).length ≤ dumCap ((n, ck), keys) := by
                  have h := hDum_len n
                  simp only [encUnary_apply, List.length_replicate] at h
                  exact h.trans (Nat.mul_le_mul_left cDum (Nat.pow_le_pow_left (by omega) dDum))
                have hnfDumLen : (dummyMsg n).nfKey.length ≤ dumCap ((n, ck), keys) := by
                  enc_len [encIhatComMsg_apply] at hdumLen
                have hcLen : (cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r).length ≤
                    cCap ((n, ck), keys) := by
                  have h := hE_len (n, ck, encIhatComMsg (dummyMsg n), r)
                  simp only [Unlinkability.encSecWordTriple, length_encProd, encUnary_apply,
                    List.length_replicate, encBits_apply] at h
                  exact h.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE))
                have htagLen :
                    (cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r)
                      ctxIss).length ≤ tagCap ((n, ck), keys) := by
                  have h := hTag_len (n, ck, cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r,
                    ctxIss)
                  simp only [Unlinkability.encSecWordTriple, length_encProd, encUnary_apply,
                    List.length_replicate, encBits_apply] at h
                  exact h.trans (Nat.mul_le_mul_left cTag (Nat.pow_le_pow_left (by omega) dTag))
                have hkpLen := length_encList_getD_pair_le (keys := keys) anchor
                have hσLen : σ.length ≤ sigCap ((n, ck), keys) := by
                  have h := hSig_len ((keys.getD anchor ([], [])).2,
                    cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r) ctxIss) σ hσS
                  simp only [length_encProd, encBits_apply] at h
                  exact h.trans (Nat.mul_le_mul_left cSig (Nat.pow_le_pow_left (by omega) dSig))
                let tok : IhatSimToken wordIhatCarriers :=
                  ⟨0, (keys.getD anchor ([], [])).1, ctxIss, (dummyMsg n).nfKey,
                    cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r, σ⟩
                have htokLen : (encIhatSimToken tok).length ≤ tokCap ((n, ck), keys) := by
                  dsimp only [tok, tokCap]
                  have h0 : (encNat 0).length = 0 := rfl
                  enc_len [encIhatSimToken_apply]
                dsimp only
                refine ⟨⟨fun ht hht => ?_, hcache⟩, ?_⟩
                · rcases List.mem_append.mp hht with h1 | h2
                  · exact htoks ht h1
                  · obtain rfl := List.mem_singleton.mp h2; exact htokLen
                · change (encWordIhatG3State ⟨{ st.base with
                    tokens := st.base.tokens ++ [tok] }, st.rfCache⟩).length ≤ _
                  rw [length_encWordIhatG3State_append_token]
                  dsimp only [growth]; omega
          · supp_cases hres; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
        | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
          simp only [hq] at hres hdecQ
          have htidLen : (encNat tid).length ≤ qCap ((n, ck), keys) := by
            enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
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
          cases htok : st.base.tokens[tid]? with
          | none =>
            simp only [htok] at hres; supp_cases hres; dsimp only
            exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
          | some ht =>
            simp only [htok] at hres
            have hhtLen := htoks ht (List.mem_of_getElem? htok)
            have hhtCtx : ht.ctxIss.length ≤ tokCap ((n, ck), keys) := by
              enc_len [encIhatSimToken_apply] at hhtLen
            cases hguard : (IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
                withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows))
                with
            | false =>
              simp only [hguard, Bool.not_false, ↓reduceIte] at hres
              supp_cases hres; dsimp only; exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
            | true =>
              simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
              cases hidx : List.findLastMatchIdx?
                  (fun pk => cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
              | none =>
                simp only [hidx] at hres; supp_cases hres; dsimp only
                exact ⟨⟨htoks, hcache⟩, Nat.le_add_right _ _⟩
              | some _ =>
                simp only [hidx] at hres
                cases hlu : st.rfCache.lookup (tid, ⟨ctxRed, showIndex⟩) with
                | some nf0 =>
                  have hnf0Len : nf0.length ≤ nfCap ((n, ck), keys) :=
                    hcache _ (mem_of_lookup_eq_some'' hlu)
                  simp only [hlu, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
                  obtain ⟨⟨nf, cache'⟩, hpair, pf, _, hpost⟩ := hres
                  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff,
                    Prod.mk.injEq] at hpair
                  rcases hpair with ⟨rfl, rfl⟩
                  supp_cases hpost
                  dsimp only
                  refine ⟨⟨htoks, hcache⟩, ?_⟩
                  change (encWordIhatG3State ⟨{ st.base with
                    honestNullifiers := nf :: st.base.honestNullifiers
                    logged := ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ ::
                      st.base.logged }, st.rfCache⟩).length ≤ _
                  rw [length_encWordIhatG3State_cons_redeem_hit]
                  have hentry : (encIhatChalBindEntry
                      ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩).length ≤
                      2 * nfCap ((n, ck), keys) + 2 * tokCap ((n, ck), keys) +
                        8 * qCap ((n, ck), keys) + 20 := by
                    enc_len [encIhatChalBindEntry_apply, encIhatRedeemParams_apply]
                  dsimp only [growth]; omega
                | none =>
                  simp only [hlu, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
                  obtain ⟨nf0, hnf0, ⟨nf, cache'⟩, hpair, pf, _, hpost⟩ := hres
                  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff,
                    Prod.mk.injEq] at hpair
                  rcases hpair with ⟨rfl, rfl⟩
                  supp_cases hpost
                  have hnf0S := (ProbOracleComp.support_sample _).subset hnf0
                  rw [BitString.eval_sampleList] at hnf0S
                  have hnf0Len : nf.length ≤ nfCap ((n, ck), keys) := by
                    rw [BitString.length_of_mem_support_uniformList hnf0S]
                    have h := hNf_len n
                    simp only [encUnary_apply, List.length_replicate] at h
                    exact h.trans (Nat.mul_le_mul_left cNf (Nat.pow_le_pow_left (by omega) dNf))
                  dsimp only
                  refine ⟨⟨htoks, fun p hp => ?_⟩, ?_⟩
                  · rcases List.mem_cons.mp hp with rfl | hmem
                    · exact hnf0Len
                    · exact hcache p hmem
                  · change (encWordIhatG3State ⟨{ st.base with
                      honestNullifiers := nf :: st.base.honestNullifiers
                      logged := ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ ::
                        st.base.logged },
                      ((tid, ⟨ctxRed, showIndex⟩), nf) :: st.rfCache⟩).length ≤ _
                    rw [length_encWordIhatG3State_cons_redeem_miss]
                    have hentry : (encIhatChalBindEntry
                        ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩).length ≤
                        2 * nfCap ((n, ck), keys) + 2 * tokCap ((n, ck), keys) +
                          8 * qCap ((n, ck), keys) + 20 := by
                      enc_len [encIhatChalBindEntry_apply, encIhatRedeemParams_apply]
                    have hkeyLen : (encProd (encProd encNat encIhatDeriveArg) encBits
                        ((tid, ⟨ctxRed, showIndex⟩), nf)).length ≤
                        10 * qCap ((n, ck), keys) + nfCap ((n, ck), keys) + 12 := by
                      enc_len [encIhatDeriveArg_apply]
                    dsimp only [growth]; omega)
  have _ := cfg.sig.keyGen_ppt
  rw [IsOraclePPT]
  realize_ppt [ihatChalBindSimExtAdvWord]


/-! ### 4. Exact `PMF` law equality for `ihatChalBindSimExtAdvWord` (Reduction 4) -/

/-- Project `IhatChalBindSimState wordIhatCarriers` to fixed-width `BitString w` nullifiers. -/
@[expose] def unliftSimState (w : ℕ) (st : IhatChalBindSimState wordIhatCarriers) :
    IhatChalBindSimState (wordIhatCarriersOf (BitString w)) where
  tokens := st.tokens.map fun t => ⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩
  honestNullifiers := st.honestNullifiers.map (BitString.ofList w)
  logged := st.logged.map fun e => ⟨BitString.ofList w e.nf, unliftRedeemParams e.params⟩

/-- Project `WordIhatG3State` to `IhatChalBindG3State (wordIhatCarriersOf (BitString w))`. -/
@[expose] def unliftG3State (w : ℕ) (st : WordIhatG3State) :
    IhatChalBindG3State (wordIhatCarriersOf (BitString w)) where
  base := unliftSimState w st.base
  rfCache := st.rfCache.map fun ((tid, arg), nf) => (⟨tid, arg⟩, BitString.ofList w nf)

private def unliftRedeemStmt (w : ℕ)
    (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool)) :
    IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString w) :=
  ⟨stmt.anchors, stmt.ctxIss, stmt.ctxRed, stmt.chal, stmt.maxShows, BitString.ofList w stmt.nf⟩

private lemma liftFixedRedeemStmt_unlift {w : ℕ}
    {stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool)}
    (hlen : stmt.nf.length = w) :
    liftFixedRedeemStmt (unliftRedeemStmt w stmt) = stmt := by
  cases stmt
  simp only [liftFixedRedeemStmt, unliftRedeemStmt, BitString.ofFn_ofList hlen]

private lemma liftSimState_unliftSimState {w : ℕ}
    {st : IhatChalBindSimState wordIhatCarriers}
    (hh : ∀ nf ∈ st.honestNullifiers, nf.length = w)
    (hl : ∀ e ∈ st.logged, e.nf.length = w) :
    liftSimState (unliftSimState w st) = st := by
  cases st with
  | mk toks hnfs logs =>
    dsimp only [liftSimState, unliftSimState, liftSimToken]
    congr 1
    · simp only [List.map_map, Function.comp_def]
      exact (List.map_congr_left fun t _ => by cases t; rfl).trans (List.map_id _)
    · simp only [List.map_map, Function.comp_def]
      exact (List.map_congr_left fun x hx =>
        BitString.ofFn_ofList (hh x hx)).trans (List.map_id _)
    · simp only [List.map_map, Function.comp_def]
      refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
      cases e with
      | mk nf pr =>
        have hnf := hl ⟨nf, pr⟩ he
        cases pr
        simp only [liftRedeemParams, unliftRedeemParams, BitString.ofFn_ofList hnf]; rfl

/-- `List.lookup` commutes with projecting word-level `G₃` RF cache entries to `BitString w`. -/
theorem lookup_unliftCache {w : ℕ}
    (cache : List ((ℕ × IhatDeriveArg (List Bool)) × List Bool))
    (tid : ℕ) (arg : IhatDeriveArg (List Bool)) :
    (cache.map fun ((t, a), nf) =>
      ((⟨t, a⟩ : MultiKeyPrfQuery (IhatDeriveArg (List Bool))),
        BitString.ofList w nf)).lookup ⟨tid, arg⟩ =
      (cache.lookup (tid, arg)).map (BitString.ofList w) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨t, a⟩, nf⟩
    simp only [List.map_cons, List.lookup]
    have hbeq : ((⟨tid, arg⟩ : MultiKeyPrfQuery (IhatDeriveArg (List Bool))) == ⟨t, a⟩) =
        ((tid, arg) == (t, a)) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      simp [MultiKeyPrfQuery.mk.injEq]
    rw [hbeq]
    cases (tid, arg) == (t, a)
    · exact ih
    · rfl

private lemma ihatChalBindSimExt_inv_step (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (proofBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) {N : ℕ} (keys : Fin N → List Bool × List Bool)
    (hpfB : ∀ stmt pf,
      pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck stmt)).support →
      pf.length ≤ proofBound n (ck.length + stmt.length))
    (req : Unit × List Bool)
    (p : WordIhatG3State ×
      List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool))
    (hp : (∀ nf ∈ p.1.base.honestNullifiers, nf.length = nfLen n) ∧
      (∀ e ∈ p.1.base.logged, e.nf.length = nfLen n) ∧
      (∀ c ∈ p.1.rfCache, c.2.length = nfLen n) ∧
      (∀ l ∈ p.2, l.1.nf.length = nfLen n)) :
    let cfgF := cfg.toFixedNfTyped nfLen n ck
    let logOW (q : Unit × List Bool)
        (log : List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) :=
      let stmt := ihatRedeemStmtDecoder.decode q.2
      (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).map fun pf =>
        (pf, log ++ [(stmt, pf)])
    let logOT (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)))
        (log : List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) ×
          List Bool)) :=
      (ProbComp.eval (cfgF.redeemSys.simProve stmt)).map fun pf => (pf, log ++ [(stmt, pf)])
    let oW (req : Unit × List Bool)
        (p : WordIhatG3State ×
          List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) :=
      (ProbOracleComp.runWith logOW
        (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound n ck (List.ofFn keys) req p.1)
        p.2).map fun ((rep, st'), log') => (rep, st', log')
    let oT (req : Unit × List Bool)
        (p : IhatChalBindG3State (wordIhatCarriersOf (BitString (nfLen n))) ×
          List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) ×
            List Bool)) :=
      ProbOracleComp.runWith
        (fun q (s : IhatChalBindG3State (wordIhatCarriersOf (BitString (nfLen n))) ×
            List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) ×
              List Bool)) =>
          (ProbOracleComp.runWith logOT
            (do
              let ((rep, base'), cache') ←
                (ihatChalBindSimStep
                  (m := StateT
                    (List (MultiKeyPrfQuery (IhatDeriveArg (List Bool)) × BitString (nfLen n)))
                    (ProbOracleComp
                      (fun _ : IhatRedeemStmt (List Bool) (List Bool) (List Bool)
                        (BitString (nfLen n)) => List Bool)))
                  cfgF keys
                  (fun p => StateT.lift (ProbOracleComp.sample p))
                  (pure (dummyMsg n).nfKey)
                  (fun _ => StateT.lift ((fun r => (0, cfgF.mint.com.eval (dummyMsg n) r)) <$>
                    ProbOracleComp.sample cfgF.mint.com.openSample))
                  (fun _ s => StateT.lift
                    (some <$> ProbOracleComp.sample (cfgF.mint.issueProof.simProve s)))
                  (fun tid _ arg => fun cache =>
                    match cache.lookup ⟨tid, arg⟩ with
                    | some nf => pure (nf, cache)
                    | none => do
                      let nf ← ProbOracleComp.sample (ProbComp.uniform (BitString (nfLen n)))
                      return (nf, (⟨tid, arg⟩, nf) :: cache))
                  (fun _ s _ => StateT.lift (some <$> ProbOracleComp.query s))
                  q s.1.base).run s.1.rfCache
              return (rep, ⟨base', cache'⟩)) s.2).map fun ((rep, st'), log') => (rep, st', log'))
        (match wordIhatChalBindQueryDecoder.decode req.2 with
        | .issue anchor ireq ctxIss =>
          if h : anchor < N then
            encSilentOption encBits <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
          else pure (encSilentOption encBits none)
        | .clientIssue anchor ctxIss =>
          if h : anchor < N then
            (fun r? => encSilentOption encIhatClientIssueReply (r?.map liftClientIssueReply)) <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
          else pure (encSilentOption encIhatClientIssueReply none)
        | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
          (fun r? => encSilentOption encIhatRedeemRequest
              (r?.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩)) <$>
            ProbOracleComp.query
              (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) p
    (∀ a p', (a, p') ∈ (oW req p).support →
      (∀ nf ∈ p'.1.base.honestNullifiers, nf.length = nfLen n) ∧
      (∀ e ∈ p'.1.base.logged, e.nf.length = nfLen n) ∧
      (∀ c ∈ p'.1.rfCache, c.2.length = nfLen n) ∧
      (∀ l ∈ p'.2, l.1.nf.length = nfLen n)) ∧
    (oW req p).map (fun (a, st', log') =>
        (a, unliftG3State (nfLen n) st',
          log'.map fun (s, pf) => (unliftRedeemStmt (nfLen n) s, pf))) =
      oT req (unliftG3State (nfLen n) p.1,
        p.2.map fun (s, pf) => (unliftRedeemStmt (nfLen n) s, pf)) := by
  intro cfgF logOW logOT oW oT
  rcases p with ⟨st, log⟩
  rcases hp with ⟨hh, hl, hc, hlog⟩
  dsimp only at hh hl hc hlog
  have hlen : (List.ofFn keys).length = N := List.length_ofFn
  cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
  | issue anchor ireq ctxIss =>
    by_cases hlt : anchor < N
    · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
        simp [List.getD, hlt]
      refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte] at hm
        split_ifs at hm
        · simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, _, _, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
      · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          hgetD, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ihatChalBindSimStep,
          cfgF, WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem,
          WordSignatureScheme.toScheme]
        by_cases hv :
            cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_pure, StateT.run_lift, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
            Prod.map_apply, id_eq]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte, StateT.run_pure,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm,
            Prod.map_apply, id_eq]
    · refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
      · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          ProbOracleComp.runWith_pure, pmf_norm]
  | clientIssue anchor ctxIss =>
    by_cases hlt : anchor < N
    · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
        simp [List.getD, hlt]
      refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
          PMF.mem_support_bind_iff] at hm
        obtain ⟨r, _, pf, _, h1⟩ := hm
        split_ifs at h1
        · simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at h1
          obtain ⟨_, rfl, rfl⟩ := h1; exact ⟨hh, hl, hc, hlog⟩
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
            PMF.mem_support_bind_iff] at h1
          obtain ⟨σ, _, h2⟩ := h1
          split_ifs at h2 <;>
            (simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at h2;
              obtain ⟨_, rfl, rfl⟩ := h2; exact ⟨hh, hl, hc, hlog⟩)
      · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          hgetD, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ihatChalBindSimStep,
          cfgF, WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord, blindComOfWord,
          WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme,
          StateT.run_bind, StateT.run_pure, StateT.run_lift, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map_apply, id_eq]
        refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
        by_cases hv : cfg.issueSys.verify n ck
            (encIhatIssueStmt ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r⟩) pf = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_lift, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
          refine congrArg _ (funext fun σ => ?_)
          by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1
              (cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r) ctxIss) σ = true
          · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              ProbOracleComp.runWith_pure, pmf_norm, Option.map_some, liftClientIssueReply,
              unliftG3State, unliftSimState, List.length_map, List.map_append, List.map_singleton]
          · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte, StateT.run_pure,
              ProbOracleComp.runWith_pure, pmf_norm, Option.map_none]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte, StateT.run_pure,
            ProbOracleComp.runWith_pure, pmf_norm, Option.map_none]
    · refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte,
          ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
      · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          ProbOracleComp.runWith_pure, pmf_norm]
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    cases htok : st.base.tokens[tid]? with
    | none =>
      refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
      · simp only [oW, ihatChalBindSimExtHandlerWord, hq, htok, ProbOracleComp.runWith_pure,
          pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
      · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, htok, unliftG3State, unliftSimState,
          List.getElem?_map, Option.map_none, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, StateT.run_pure,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map_apply, id_eq]
    | some ht =>
      cases hguard : (IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
          withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows)) with
      | false =>
        have hg' : (IHAT.validAnchorSet anchors &&
            (withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length) &&
            decide (showIndex < maxShows)) = false := by
          simpa only [Bool.and_assoc] using hguard
        refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
        · simp only [oW, ihatChalBindSimExtHandlerWord, hq, htok, hguard, Bool.not_false,
            ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
        · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, htok, hguard, hg', Bool.not_false,
            ↓reduceIte, unliftG3State, unliftSimState, List.getElem?_map, Option.map_some,
            Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps,
            StateT.run_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm,
            Prod.map_apply, id_eq]
      | true =>
        have hg' : (IHAT.validAnchorSet anchors &&
            (withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length) &&
            decide (showIndex < maxShows)) = true := by
          simpa only [Bool.and_assoc] using hguard
        cases hidx : List.findLastMatchIdx? (fun pk => cfg.sig.verify pk
            (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
          · simp only [oW, ihatChalBindSimExtHandlerWord, hq, htok, hguard, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_pure, pmf_norm,
              supp_norm] at hm
            obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hc, hlog⟩
          · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, htok, hguard, hg', Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, unliftG3State, unliftSimState,
              List.getElem?_map, Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ihatChalBindSimStep, cfgF,
              WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps, WordSignatureScheme.toScheme,
              StateT.run_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm,
              Prod.map_apply, id_eq]
        | some _ =>
          have hluEq : ((unliftG3State (nfLen n) st).rfCache.lookup
              ⟨tid, ⟨ctxRed, showIndex⟩⟩) =
              (st.rfCache.lookup (tid, ⟨ctxRed, showIndex⟩)).map (BitString.ofList (nfLen n)) :=
            lookup_unliftCache st.rfCache tid ⟨ctxRed, showIndex⟩
          cases hlu : st.rfCache.lookup (tid, ⟨ctxRed, showIndex⟩) with
          | some nf0 =>
            have hnf0Len : nf0.length = nfLen n :=
              hc ((tid, ⟨ctxRed, showIndex⟩), nf0) (mem_of_lookup_eq_some'' hlu)
            refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
            · simp only [oW, ihatChalBindSimExtHandlerWord, hq, htok, hguard, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hidx, hlu, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                ProbOracleComp.runWith_pure, logOW, ihatRedeemStmtDecoder.decode_enc, pmf_norm,
                supp_norm] at hm
              obtain ⟨pf, _, hEq⟩ := hm
              rcases hEq with ⟨_, rfl, rfl⟩
              refine ⟨fun nf hnf => ?_, fun e he => ?_, hc, fun l hl' => ?_⟩
              · rcases List.mem_cons.mp hnf with rfl | hmem
                · exact hnf0Len
                · exact hh nf hmem
              · rcases List.mem_cons.mp he with rfl | hmem
                · exact hnf0Len
                · exact hl e hmem
              · rcases List.mem_append.mp hl' with h1 | h2
                · exact hlog l h1
                · obtain rfl := List.mem_singleton.mp h2; exact hnf0Len
            · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, htok, hguard, hg',
                Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hidx, hlu, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                ProbOracleComp.runWith_pure, logOW, logOT, ihatRedeemStmtDecoder.decode_enc,
                ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps,
                WordSignatureScheme.toScheme, WordPresentationSystem.toPresentationSystem,
                unliftG3State, unliftSimState, List.getElem?_map, Option.map_some,
                StateT.run_bind, StateT.run_pure, StateT.run_lift, pmf_norm, Prod.map_apply, id_eq]
              dsimp only [unliftG3State] at hluEq
              dsimp only [StateT.run]
              rw [hluEq, hlu]
              simp only [Option.map_some, ProbOracleComp.runWith_pure,
                IhatRedeemStmt.ofParams, BitString.ofFn_ofList hnf0Len, pmf_norm]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
              have htake := List.take_of_length_le (hpfB _ pf hpf)
              simp only [htake, List.map_append,
                unliftRedeemStmt, unliftRedeemParams, List.map_cons, List.map_nil]
          | none =>
            have hbitEq : (BitString.sampleList (nfLen n)).eval =
                (ProbComp.uniform (BitString (nfLen n))).eval.map List.ofFn := by
              rw [BitString.eval_sampleList, ProbComp.eval_uniform]
              rfl
            refine ⟨fun a ⟨st', log'⟩ hm => ?_, ?_⟩
            · simp only [oW, ihatChalBindSimExtHandlerWord, hq, htok, hguard, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hidx, hlu, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, logOW,
                ihatRedeemStmtDecoder.decode_enc, BitString.eval_sampleList, pmf_norm,
                supp_norm] at hm
              obtain ⟨nf0, hnf0, pf, _, hEq⟩ := hm
              rcases hEq with ⟨_, rfl, rfl⟩
              have hnf0Len := BitString.length_of_mem_support_uniformList hnf0
              refine ⟨fun nf hnf => ?_, fun e he => ?_, fun c hc' => ?_, fun l hl' => ?_⟩
              · rcases List.mem_cons.mp hnf with rfl | hmem
                · exact hnf0Len
                · exact hh nf hmem
              · rcases List.mem_cons.mp he with rfl | hmem
                · exact hnf0Len
                · exact hl e hmem
              · rcases List.mem_cons.mp hc' with rfl | hmem
                · exact hnf0Len
                · exact hc c hmem
              · rcases List.mem_append.mp hl' with h1 | h2
                · exact hlog l h1
                · obtain rfl := List.mem_singleton.mp h2; exact hnf0Len
            · simp only [oW, oT, ihatChalBindSimExtHandlerWord, hq, htok, hguard, hg',
                Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hidx, hlu, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, logOW, logOT,
                ihatRedeemStmtDecoder.decode_enc, ihatChalBindSimStep, cfgF,
                WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps, WordSignatureScheme.toScheme,
                WordPresentationSystem.toPresentationSystem, unliftG3State, unliftSimState,
                List.getElem?_map, Option.map_some, StateT.run_bind, StateT.run_pure,
                StateT.run_lift, pmf_norm, Prod.map_apply, id_eq]
              dsimp only [unliftG3State] at hluEq
              dsimp only [StateT.run]
              rw [hluEq, hlu]
              simp only [Option.map_none, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, hbitEq, pmf_norm]
              refine congrArg _ (funext fun nfF => ?_)
              simp only [IhatRedeemStmt.ofParams]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
              have htake := List.take_of_length_le (hpfB _ pf hpf)
              simp only [htake, List.map_append,
                unliftRedeemStmt, unliftRedeemParams, List.map_cons, List.map_nil,
                BitString.ofList_ofFn]

/-- Exact `PMF` law equality equating `ihatRedeemSimExtWordGame` on `ihatChalBindSimExtAdvWord`
with `ck`-averaged `simExtractFailExperiment` on `ihatChalBindSimExtAdv` at
`cfg.toFixedNfTyped nfLen n ck`. -/
theorem eval_ihatRedeemSimExtWordGame_ihatChalBindSimExtAdvWord_eq (cfg : WordIhatConfig)
    (nfLen numKeys : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (proofBound : ℕ → ℕ → ℕ) (ext : WordIhatExtractors) (A : WordIhatChalBindAdversary) (n : ℕ)
    (hpfB : ∀ ck stmt pf,
      pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck stmt)).support →
      pf.length ≤ proofBound n (ck.length + stmt.length))
    (hderiveLen : ∀ k ctxRed showIndex, belowCap (cfg.maxShowsCap n) showIndex →
      (cfg.deriveNf n k ctxRed showIndex).length = nfLen n) :
    ProbComp.eval (ihatRedeemSimExtWordGame cfg ext.redExtract
        (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (simExtractFailExperiment (cfg.toFixedNfTyped nfLen n ck).redeemSys
          (ext.toFixedNfRedExtract nfLen n ck)
          (ihatChalBindSimExtAdv (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck (numKeys n)))) := by
  simp only [ihatRedeemSimExtWordGame, ihatChalBindSimExtAdvWord, simExtractFailExperiment,
    ihatChalBindSimExtAdv, ProbOracleComp.runLog, WordIhatChalBindAdversary.toFixedNfTyped,
    ProbComp.eval_bind, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_run_interpret, runWith_simulateState, pmf_norm]
  refine congrArg _ (funext fun ck => ?_)
  rw [← OracleComp.map_ofFn_replicateFin]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun keys => ?_)
  have hkeysMap : (List.ofFn keys).map Prod.fst = List.ofFn (fun k => (keys k).1) := by
    rw [List.map_ofFn]; rfl
  rw [hkeysMap]
  let pks : Fin (numKeys n) → List Bool := fun k => (keys k).1
  let cfgF := cfg.toFixedNfTyped nfLen n ck
  let proj
      (p : WordIhatG3State ×
        List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) :
      IhatChalBindG3State (wordIhatCarriersOf (BitString (nfLen n))) ×
        List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) ×
          List Bool) :=
    (unliftG3State (nfLen n) p.1,
      p.2.map fun (s, pf) => (unliftRedeemStmt (nfLen n) s, pf))
  let inv
      (p : WordIhatG3State ×
        List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) :
      Prop :=
    (∀ nf ∈ p.1.base.honestNullifiers, nf.length = nfLen n) ∧
    (∀ e ∈ p.1.base.logged, e.nf.length = nfLen n) ∧
    (∀ c ∈ p.1.rfCache, c.2.length = nfLen n) ∧
    (∀ l ∈ p.2, l.1.nf.length = nfLen n)
  have hinit : inv (⟨⟨[], [], []⟩, []⟩, []) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hsim := ProbOracleComp.runWith_map_state_of_invariant _ _ proj inv
    (fun req p hp => (ihatChalBindSimExt_inv_step cfg nfLen dummyMsg proofBound n ck keys
      (hpfB ck) req p hp).1)
    (fun req p hp => (ihatChalBindSimExt_inv_step cfg nfLen dummyMsg proofBound n ck keys
      (hpfB ck) req p hp).2)
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
    (⟨⟨[], [], []⟩, []⟩, []) hinit
  have hsupp : ∀ out st' log', (out, st', log') ∈ (ProbOracleComp.runWith _
      (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
      (⟨⟨[], [], []⟩, []⟩, [])).support → inv (st', log') := fun out st' log' hm =>
    ProbOracleComp.runWith_invariant _ inv
      (fun req p hp => (ihatChalBindSimExt_inv_step cfg nfLen dummyMsg proofBound n ck keys
        (hpfB ck) req p hp).1)
      (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
      (⟨⟨[], [], []⟩, []⟩, []) hinit out (st', log') hm
  dsimp only [StateT.run]
  dsimp only [pks] at hsim hsupp
  have hlogRW :
      (fun (q : Unit × List Bool) =>
        ProbOracleComp.runWith
          (fun q state =>
            PMF.map (fun r => (r, state ++ [(q, r)]))
              ((cfg.toTyped n ck).redeemSys.simProve q).eval)
          (ProbOracleComp.query (ihatRedeemStmtDecoder.decode q.2))) =
      (fun q log =>
        (ProbComp.eval (cfg.redeemSys.simulate n ck
          (encIhatRedeemStmt (ihatRedeemStmtDecoder.decode q.2)))).map fun pf =>
          (pf, log ++ [(ihatRedeemStmtDecoder.decode q.2, pf)])) :=
    funext fun q => funext fun log => by
      simp only [ProbOracleComp.runWith_query, WordIhatConfig.toTyped,
        WordPresentationSystem.toPresentationSystem]
  rw [hlogRW]
  have hL :
      ProbOracleComp.runWith
          (fun (q : Unit × List Bool)
              (state : WordIhatG3State ×
                List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
                  List Bool)) =>
            PMF.map (fun x => (x.1.1, x.1.2, x.2))
              (ProbOracleComp.runWith
                (fun q log =>
                  (ProbComp.eval (cfg.redeemSys.simulate n ck
                    (encIhatRedeemStmt (ihatRedeemStmtDecoder.decode q.2)))).map fun pf =>
                    (pf, log ++ [(ihatRedeemStmtDecoder.decode q.2, pf)]))
                (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound n ck (List.ofFn keys)
                  q state.1) state.2))
          (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
          (⟨⟨[], [], []⟩, []⟩, []) =
      ProbOracleComp.runWith
          (fun (req : Unit × List Bool)
              (p : WordIhatG3State ×
                List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
                  List Bool)) =>
            (ProbOracleComp.runWith
              (fun q log =>
                let stmt := ihatRedeemStmtDecoder.decode q.2
                (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).map fun pf =>
                  (pf, log ++ [(stmt, pf)]))
              (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound n ck (List.ofFn keys)
                req p.1) p.2).map fun ((rep, st'), log') => (rep, st', log'))
          (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
          (⟨⟨[], [], []⟩, []⟩, []) :=
    congrArg (ProbOracleComp.runWith · _ _)
      (funext fun req => funext fun state =>
        congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl))
  rw [hL]
  let fT : IHAT.ChalBindOutput wordIhatTypes ×
      IhatChalBindG3State (wordIhatCarriersOf (BitString (nfLen n))) ×
      List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) × List Bool) →
      PMF Bool := fun x =>
    let out :=
      if x.1.req.nf.length = nfLen n then
        (⟨unliftRedeemParams x.1.params,
          ⟨BitString.ofList (nfLen n) x.1.req.nf, x.1.req.proof⟩⟩ :
          IHAT.ChalBindOutput (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
      else ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩
    if ihatChalBindSimAccept cfgF pks x.2.1.base out = true then
      let stmt := IhatRedeemStmt.ofParams out.params out.req.nf
      open Classical in
      PMF.pure (decide (stmt ∉ x.2.2.map Prod.fst) &&
        cfgF.redeemSys.verify stmt out.req.proof &&
        match ext.toFixedNfRedExtract nfLen n ck stmt out.req.proof with
        | none => true
        | some w => !decide (cfgF.redeemSys.rel stmt w))
    else PMF.pure false
  have hmid :
      (ProbOracleComp.runWith
          (fun (req : Unit × List Bool)
              (p : WordIhatG3State ×
                List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
                  List Bool)) =>
            (ProbOracleComp.runWith
              (fun q log =>
                let stmt := ihatRedeemStmtDecoder.decode q.2
                (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).map fun pf =>
                  (pf, log ++ [(stmt, pf)]))
              (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound n ck (List.ofFn keys)
                req p.1) p.2).map fun ((rep, st'), log') => (rep, st', log'))
          (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
          (⟨⟨[], [], []⟩, []⟩, [])).bind
        (fun x =>
          if (decide (x.1.req.nf.length = nfLen n) &&
              ihatChalBindSimAcceptWord cfg n ck (List.ofFn fun k => (keys k).1) x.2.1.base x.1) =
              true then
            let stmt := IhatRedeemStmt.ofParams x.1.params x.1.req.nf
            open Classical in
            PMF.pure (decide (stmt ∉ x.2.2.map Prod.fst) &&
              (cfg.toTyped n ck).redeemSys.verify stmt x.1.req.proof &&
              match ext.redExtract n ck stmt x.1.req.proof with
              | none => true
              | some w => !decide ((cfg.toTyped n ck).redeemSys.rel stmt w))
          else PMF.pure false) =
      ((ProbOracleComp.runWith
          (fun (req : Unit × List Bool)
              (p : WordIhatG3State ×
                List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
                  List Bool)) =>
            (ProbOracleComp.runWith
              (fun q log =>
                let stmt := ihatRedeemStmtDecoder.decode q.2
                (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).map fun pf =>
                  (pf, log ++ [(stmt, pf)]))
              (ihatChalBindSimExtHandlerWord cfg nfLen dummyMsg proofBound n ck (List.ofFn keys)
                req p.1) p.2).map fun ((rep, st'), log') => (rep, st', log'))
          (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
          (⟨⟨[], [], []⟩, []⟩, [])).map fun (a, p) => (a, proj p)).bind fT := by
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, st, log⟩ hm => ?_
    have ⟨hh, hl, _, hlog⟩ := hsupp out st log hm
    dsimp only [Function.comp_apply, proj, fT, pks]
    by_cases hlenOut : out.req.nf.length = nfLen n
    · have haccEq : ihatChalBindSimAcceptWord cfg n ck (List.ofFn pks) st.base out =
          ihatChalBindSimAccept cfgF pks (unliftSimState (nfLen n) st.base)
            ⟨unliftRedeemParams out.params,
              ⟨BitString.ofList (nfLen n) out.req.nf, out.req.proof⟩⟩ := by
        have h := ihatChalBindSimAcceptWord_eq_fixed cfg nfLen n ck pks
          (unliftSimState (nfLen n) st.base) out
        rw [liftSimState_unliftSimState hh hl] at h
        simpa only [hlenOut, ↓reduceIte] using h
      dsimp only [pks] at haccEq
      rw [ite_eq_left hlenOut]
      simp only [hlenOut, decide_true, Bool.true_and, haccEq, unliftG3State]
      by_cases hacc : ihatChalBindSimAccept cfgF (fun k => (keys k).1)
          (unliftSimState (nfLen n) st.base)
          ⟨unliftRedeemParams out.params,
            ⟨BitString.ofList (nfLen n) out.req.nf, out.req.proof⟩⟩ = true
      · simp only [hacc, ↓reduceIte]
        let stmtF : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) :=
          IhatRedeemStmt.ofParams (unliftRedeemParams out.params)
            (BitString.ofList (nfLen n) out.req.nf)
        have hstmtEq : liftFixedRedeemStmt stmtF = IhatRedeemStmt.ofParams out.params out.req.nf :=
          by simp only [stmtF, liftFixedRedeemStmt, IhatRedeemStmt.ofParams, unliftRedeemParams,
            BitString.ofFn_ofList hlenOut]
        have hnotmem :
            (IhatRedeemStmt.ofParams out.params out.req.nf ∉ log.map Prod.fst) ↔
            (stmtF ∉ (log.map fun (s, pf) => (unliftRedeemStmt (nfLen n) s, pf)).map Prod.fst) :=
          by
          rw [← hstmtEq]
          constructor
          · intro h hmem
            obtain ⟨⟨s, pf⟩, hsp, hsEq⟩ := List.mem_map.mp hmem
            obtain ⟨⟨s0, pf0⟩, hsp0, hpairEq⟩ := List.mem_map.mp hsp
            simp only [Prod.mk.injEq] at hpairEq
            rcases hpairEq with ⟨rfl, rfl⟩
            dsimp only at hsEq
            have hlift := congrArg liftFixedRedeemStmt hsEq
            rw [liftFixedRedeemStmt_unlift (hlog (s0, pf0) hsp0)] at hlift
            exact h (List.mem_map.mpr ⟨(s0, pf0), hsp0, hlift⟩)
          · intro h hmem
            obtain ⟨⟨s0, pf0⟩, hsp0, hsEq⟩ := List.mem_map.mp hmem
            dsimp only at hsEq
            have hlift : liftFixedRedeemStmt (unliftRedeemStmt (nfLen n) s0) =
                liftFixedRedeemStmt stmtF := by
              rw [liftFixedRedeemStmt_unlift (hlog (s0, pf0) hsp0), hsEq]
            have hstEq := liftFixedRedeemStmt_injective hlift
            exact h (List.mem_map.mpr ⟨(unliftRedeemStmt (nfLen n) s0, pf0),
              List.mem_map.mpr ⟨(s0, pf0), hsp0, rfl⟩, hstEq⟩)
        have hver : (cfg.toTyped n ck).redeemSys.verify
              (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof =
            cfgF.redeemSys.verify stmtF out.req.proof := by
          rw [← hstmtEq]; rfl
        have hext : ext.redExtract n ck
              (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof =
            ext.toFixedNfRedExtract nfLen n ck stmtF out.req.proof := by
          rw [← hstmtEq]; rfl
        have hrel : ∀ w, (cfg.toTyped n ck).redeemSys.rel
              (IhatRedeemStmt.ofParams out.params out.req.nf) w ↔
            cfgF.redeemSys.rel stmtF w := fun w => by
          rw [← hstmtEq]
          exact (ihatRedeemRel_toFixedNfTyped_iff cfg nfLen n ck hderiveLen stmtF w).symm
        congr 1
        open Classical in
        rw [hver, hext, decide_eq_decide.mpr hnotmem]
        cases ext.toFixedNfRedExtract nfLen n ck stmtF out.req.proof with
        | none => rfl
        | some w => dsimp only; rw [decide_eq_decide.mpr (hrel w)]
      · simp only [Bool.not_eq_true] at hacc
        simp only [hacc, Bool.false_eq_true, ↓reduceIte]
    · have haccFalse : ihatChalBindSimAccept cfgF pks (unliftSimState (nfLen n) st.base)
          ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩ = false := by
        simp [ihatChalBindSimAccept, IHAT.validAnchorSet]
      dsimp only [pks] at haccFalse
      rw [ite_eq_right hlenOut]
      simp only [hlenOut, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        unliftG3State, haccFalse]
  rw [hsim] at hmid
  refine (congrArg₂ PMF.bind rfl (funext fun x => ?_)).trans (hmid.trans ?_)
  · rcases x with ⟨out, st, log⟩
    cases h : (decide (out.req.nf.length = nfLen n) &&
        ihatChalBindSimAcceptWord cfg n ck (List.ofFn fun k => (keys k).1) st.base out) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
    | true =>
      simp only [↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
      convert rfl
      cases ext.redExtract n ck (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof <;>
        rfl
  · refine congrArg₂ PMF.bind (congrArg (ProbOracleComp.runWith · _ _) ?_)
      (funext fun x => ?_)
    · funext req state
      refine congrArg₂ (fun f p => ProbOracleComp.runWith f p state) ?_ ?_
      · funext q s
        refine congrArg₂ PMF.map (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
          (congrArg (fun p => ProbOracleComp.runWith _ p s.2) ?_)
        dsimp only [StateT.run]
        convert rfl
        split <;> rename_i h <;> simp only [h]
      · cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl
    · rcases x with ⟨out, st, log⟩
      dsimp only [fT, pks]
      by_cases hlenOut : out.req.nf.length = nfLen n
      · rw [ite_eq_left hlenOut]
        simp only [hlenOut, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
        cases ihatChalBindSimAccept cfgF (fun k => (keys k).1) st.base
            ⟨unliftRedeemParams out.params,
              ⟨BitString.ofList (nfLen n) out.req.nf, out.req.proof⟩⟩ with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
        | true =>
          simp only [↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
          cases ext.toFixedNfRedExtract nfLen n ck _ _ <;> rfl
      · rw [ite_eq_right hlenOut]
        simp only [hlenOut, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
        cases ihatChalBindSimAccept cfgF (fun k => (keys k).1) st.base
            ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩ with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
        | true =>
          simp only [↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
          cases ext.toFixedNfRedExtract nfLen n ck _ _ <;> rfl


end Cslib.Crypto.AnonymousToken.MintPresent
