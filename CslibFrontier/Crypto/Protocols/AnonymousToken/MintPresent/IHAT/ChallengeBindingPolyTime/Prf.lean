/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazyPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Word-Level Multi-Key PRF Reduction for `IHAT-ChalBind`

Certifies Reduction 3 (`ihatChalBindPrfDist` → `ihatChalBindPrfDistWord`) of
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`:
a uniform strict oracle-PPT single-key PRF distinguisher built directly via
`PRF.multiKeyPrfReductionWord` (`MultiKeyLazyPolyTime.lean`) over `ihatChalBindPrfProgWord`, with
exact `PMF` law and dyadic-scaled PRF-advantage equalities against `ck`-averaged
`ihatChalBindPrfDist` at `cfg.toFixedNfTyped nfLen n ck`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.validIhatDeriveWord`: polynomial-time domain predicate
  for canonical `encIhatDeriveArg` words respecting `maxShowsCap`.
* `Cslib.Crypto.AnonymousToken.MintPresent.padBits`: fixed-width bit-padding matching
  `List.ofFn (BitString.ofList m w)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfDistWord`: certified word-level
  multi-key PRF program and single-key PRF reduction realizing `ihatChalBindPrfDist`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_validIhatDeriveWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatChalBindPrfProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatChalBindPrfDistWord`: uniform strict
  oracle-PPT certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_multiKeyPrfWordGame_ihatChalBindPrfProgWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.advantage_prfGameOn_ihatChalBindPrfDistWord_eq`: exact
  `PMF` law and dyadic-scaled PRF-advantage equalities linking `ihatChalBindPrfDistWord` to
  `ck`-averaged `ihatChalBindPrfDist`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Valid PRF input domain and fixed-width bit padding -/

/-- Canonical word-level domain predicate for `IhatDeriveArg (List Bool)` inputs under
`maxShowsCap`: `w` must round-trip through `encIhatDeriveArg` and have `showIndex` below
`maxShowsCap n`. -/
@[expose] def validIhatDeriveWord (maxShowsCap : ℕ → Option ℕ) (n : ℕ) (w : List Bool) : Bool :=
  let arg := ihatDeriveArgDecoder.decode w
  decide (encIhatDeriveArg arg = w) &&
    match maxShowsCap n with
    | none => true
    | some cap => decide (arg.showIndex < cap)

/-- `validIhatDeriveWord` accepts `encIhatDeriveArg arg` iff
`belowCap (maxShowsCap n) arg.showIndex`. -/
theorem validIhatDeriveWord_enc_iff (maxShowsCap : ℕ → Option ℕ) (n : ℕ)
    (arg : IhatDeriveArg (List Bool)) :
    validIhatDeriveWord maxShowsCap n (encIhatDeriveArg arg) = true ↔
      belowCap (maxShowsCap n) arg.showIndex := by
  simp only [validIhatDeriveWord, ihatDeriveArgDecoder.decode_enc, decide_true, Bool.true_and]
  cases maxShowsCap n with
  | none => simp [belowCap]
  | some cap => simp [belowCap]

private def ltBinPrf (a b : ℕ) : Bool := decide (a < b)

/-- `validIhatDeriveWord cfg.maxShowsCap` is computable in plain polynomial time. -/
theorem computableInPolyTime_validIhatDeriveWord (cfg : WordIhatConfig) :
    ComputableInPolyTime (fun p : ℕ × List Bool => validIhatDeriveWord cfg.maxShowsCap p.1 p.2)
      (encProd encUnary encBits) encBool := by
  have hltBin : ComputableInPolyTime (fun p : ℕ × ℕ => ltBinPrf p.1 p.2)
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have haux : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let arg := ihatDeriveArgDecoder.decode p.2
        decide (encIhatDeriveArg arg = p.2) &&
          match cfg.maxShowsCap p.1 with
          | none => true
          | some cap => ltBinPrf arg.showIndex cap)
      (encProd encUnary encBits) encBool := by
    have _ := cfg.maxShowsCap_polyTime
    have _ : ComputableInPolyTime (fun a : IhatDeriveArg (List Bool) => encIhatDeriveArg a)
        encIhatDeriveArg encBits := ComputableInPolyTime.of_eq fun _ => rfl
    realize_ppt
  exact haux.of_enc_eq fun _ => rfl

/-- Pad or truncate a bit list `w` to exact length `m` with trailing `false` bits, matching
`List.ofFn (BitString.ofList m w)`. -/
@[expose] def padBits (m : ℕ) (w : List Bool) : List Bool :=
  w.take m ++ List.replicate (m - w.length) false

/-- `padBits m w` has exact length `m`. -/
@[simp] theorem length_padBits (m : ℕ) (w : List Bool) : (padBits m w).length = m := by
  simp only [padBits, List.length_append, List.length_take, List.length_replicate]
  omega

/-- `List.ofFn (BitString.ofList m w)` equals `padBits m w` for every `m` and `w`. -/
theorem ofFn_ofList_eq_padBits (m : ℕ) (w : List Bool) :
    List.ofFn (BitString.ofList m w) = padBits m w := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_padBits]
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, BitString.ofList, padBits, List.getD]
    by_cases hw : i < w.length
    · have ht : i < (w.take m).length := by simp only [List.length_take]; omega
      rw [List.getElem_append_left ht, List.getElem_take, List.getElem?_eq_getElem hw,
        Option.getD_some]
    · have hle : (w.take m).length ≤ i := by simp only [List.length_take]; omega
      rw [List.getElem_append_right hle, List.getElem_replicate,
        List.getElem?_eq_none (Nat.le_of_not_lt hw), Option.getD_none]

/-- `padBits` is computable in plain polynomial time from unary `m` and raw `w`. -/
theorem computableInPolyTime_padBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encProd encUnary encBits) encBits := by
  dsimp only [padBits]
  realize_ppt

/-! ### 2. Word-level multi-key PRF handler, program, and single-key PRF reduction -/

/-- Open stateful `IHAT-ChalBind` handler for `ihatChalBindPrfProgWord`, using dummy commitments
and simulated proofs locally, and querying the external `PRF.WordMultiKeyPrfQuery` oracle on
redemptions with `tid < Q n` (falling back to `padBits (nfLen n) (cfg.deriveNf ...)` when
`tid ≥ Q n`). -/
@[expose] def ihatChalBindPrfHandlerWord (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (n : ℕ) (ck : List Bool) (keys : List (List Bool × List Bool))
    (req : Unit × List Bool) (st : IhatChalBindSimState wordIhatCarriers) :
    FunctionOracleComp Unit (List Bool × IhatChalBindSimState wordIhatCarriers) :=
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
          let tid := st.tokens.length
          let tok : IhatSimToken wordIhatCarriers :=
            ⟨0, kp.1, ctxIss, (dummyMsg n).nfKey, c, σ⟩
          pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
            { st with tokens := st.tokens ++ [tok] })
    else pure (encSilentOption encIhatClientIssueReply none, st)
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    match st.tokens[tid]? with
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
          let nf ←
            if tid < Q n then
              List.take (nfLen n) <$>
                ProbOracleComp.query ((), PRF.encWordMultiKeyPrfQuery
                  ⟨tid, encIhatDeriveArg ⟨ctxRed, showIndex⟩⟩)
            else
              pure (padBits (nfLen n) (cfg.deriveNf n (dummyMsg n).nfKey ctxRed showIndex))
          let stmt := IhatRedeemStmt.ofParams params nf
          let pf ← ProbOracleComp.sample (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))
          pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
            { st with
              honestNullifiers := nf :: st.honestNullifiers
              logged := ⟨nf, params⟩ :: st.logged })

/-- Word-level adaptive multi-key PRF distinguisher realizing `ck`-averaged `ihatChalBindPrfProg`.
Samples `ck ← cfg.com.keyGen n` and `keys ← OracleComp.replicate (numKeys n) (cfg.sig.keyGen n)`
internally and runs `A` through `ihatChalBindPrfHandlerWord`. -/
@[expose] def ihatChalBindPrfProgWord (cfg : WordIhatConfig) (nfLen numKeys Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatChalBindAdversary) :
    PRF.WordMultiKeyPrfDistinguisher :=
  fun n _ => do
    let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
    let keys ← ProbOracleComp.sample (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))
    let pks := keys.map Prod.fst
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatChalBindPrfHandlerWord cfg nfLen Q dummyMsg n ck keys))
      (A n (encProd encBits (encList encBits) (ck, pks)))).run ⟨[], [], []⟩
    return ihatChalBindSimAcceptWord cfg n ck pks res.2 res.1

/-- Certified word-level strict oracle-PPT single-key PRF distinguisher realizing
`ihatChalBindPrfDist` directly via `PRF.multiKeyPrfReductionWord` from `MultiKeyLazyPolyTime.lean`.
-/
@[expose] noncomputable def ihatChalBindPrfDistWord (cfg : WordIhatConfig)
    (nfLen numKeys Q : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (family : List Bool → List Bool → List Bool) (A : WordIhatChalBindAdversary) :
    OracleDistinguisher :=
  PRF.multiKeyPrfReductionWord (validIhatDeriveWord cfg.maxShowsCap) nfLen Q family
    (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A)

/-! ### 3. Uniform strict oracle-PPT certificates -/

private def tokenAtPrf (l : List (IhatSimToken wordIhatCarriers)) (i : ℕ) :
    Option (IhatSimToken wordIhatCarriers) := l[i]?

private def ltBinUnaryPrf (a b : ℕ) : Bool := decide (a < b)

private def minBinUnaryPrf (a b : ℕ) : ℕ := min a b

private theorem isOraclePPTOn_ihatChalBindPrfHandlerWord (cfg : WordIhatConfig)
    {nfLen Q : ℕ → ℕ} {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg) :
    let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
      encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
    IsOraclePPTOn (encHandlerCall callerEnc encUnit encIhatChalBindSimState)
      (encProd encBits encIhatChalBindSimState)
      (fun ⟨a, req, st⟩ =>
        ihatChalBindPrfHandlerWord cfg nfLen Q dummyMsg a.1.1 a.1.2 a.2 req st) := by
  intro callerEnc
  let encH := encHandlerCall callerEnc encUnit encIhatChalBindSimState
  have heqSum : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × List Bool)) ×
          (Unit × List Bool) × IhatChalBindSimState wordIhatCarriers =>
        wordIhatChalBindQueryEquiv (wordIhatChalBindQueryDecoder.decode x.2.1.2))
      encH
      (encSum (encProd encUnary (encProd encIhatIssueRequest encBits))
        (encSum (encProd encUnary encBits)
          (encProd encNat (encProd (encList encBits)
            (encProd encBits (encProd encBits (encProd encNat encNat))))))) :=
    (ComputableInPolyTime.of_eq (f := wordIhatChalBindQueryEquiv)
      (encIn := encWordIhatChalBindQuery) (fun q => by cases q <;> rfl)).comp (by realize_ppt)
  have hsum : IsOraclePPTOn encH (encProd encBits encIhatChalBindSimState)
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
                    let tid := st.tokens.length
                    let tok : IhatSimToken wordIhatCarriers :=
                      ⟨0, kp.1, ctxIss, (dummyMsg n).nfKey, c, σ⟩
                    pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
                      { st with tokens := st.tokens ++ [tok] })
              else pure (encSilentOption encIhatClientIssueReply none, st))
            (fun v =>
              let tid := v.1; let anchors := v.2.1; let ctxRed := v.2.2.1
              let chal := v.2.2.2.1; let showIndex := v.2.2.2.2.1; let maxShows := v.2.2.2.2.2
              let n := x.1.1.1; let ck := x.1.1.2; let st := x.2.2
              match tokenAtPrf st.tokens tid with
              | none => pure (encSilentOption encIhatRedeemRequest none, st)
              | some ht =>
                let params : IHAT.RedeemParams wordIhatTypes :=
                  ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                if !(IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
                    withinCap (cfg.maxAnchorsCap n) anchors.length &&
                    ltBinPrf showIndex maxShows)
                then pure (encSilentOption encIhatRedeemRequest none, st)
                else
                  let tgt := cfg.tag n ck ht.c ht.ctxIss
                  match findLastSigIdx cfg tgt ht.sig anchors with
                  | none => pure (encSilentOption encIhatRedeemRequest none, st)
                  | some _ => do
                    let nf ←
                      if ltBinUnaryPrf tid (Q n) then
                        List.take (nfLen n) <$>
                          ProbOracleComp.query ((), PRF.encWordMultiKeyPrfQuery
                            ⟨minBinUnaryPrf (Q n) tid, encIhatDeriveArg ⟨ctxRed, showIndex⟩⟩)
                      else
                        pure (padBits (nfLen n)
                          (cfg.deriveNf n (dummyMsg n).nfKey ctxRed showIndex))
                    let stmt := IhatRedeemStmt.ofParams params nf
                    let pf ← ProbOracleComp.sample
                      (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))
                    pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                      { st with
                        honestNullifiers := nf :: st.honestNullifiers
                        logged := ⟨nf, params⟩ :: st.logged })))) := by
    have _ := cfg.com.openSample_ppt
    have _ := cfg.com.eval_polyTime
    have _ := cfg.sig.sign_ppt
    have _ := cfg.issueSys.simulate_ppt
    have _ := cfg.redeemSys.simulate_ppt
    have _ := computableInPolyTime_padBits
    have _ := computableInPolyTime_findLastSigIdx cfg
    have htokBin : ComputableInPolyTime
        (fun p : List (IhatSimToken wordIhatCarriers) × ℕ => tokenAtPrf p.1 p.2)
        (encProd (encList encIhatSimToken) encNat) (encSilentOption encIhatSimToken) :=
      ComputableInPolyTime.listGetElem?_binary encIhatSimToken
    have hltBin : ComputableInPolyTime (fun p : ℕ × ℕ => ltBinPrf p.1 p.2)
        (encProd encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have hltBU : ComputableInPolyTime (fun p : ℕ × ℕ => ltBinUnaryPrf p.1 p.2)
        (encProd encNat encUnary) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    have hminBU : ComputableInPolyTime (fun p : ℕ × ℕ => minBinUnaryPrf p.1 p.2)
        (encProd encUnary encNat) encUnary :=
      ComputableInPolyTime.binary_min_unary
    realize_ppt
  refine hsum.congr fun ⟨a, req, st⟩ _ _ _ => congrArg (ProbOracleComp.runWith _ · _) ?_
  dsimp only
  dsimp only [ihatChalBindPrfHandlerWord, tokenAtPrf, ltBinPrf, ltBinUnaryPrf, minBinUnaryPrf,
    findLastSigIdx]
  cases wordIhatChalBindQueryDecoder.decode req.2 with
  | issue _ _ _ => rfl
  | clientIssue _ _ => rfl
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    rw [show wordIhatChalBindQueryEquiv
        (.clientRedeem tid anchors ctxRed chal showIndex maxShows) =
        Sum.inr (Sum.inr (tid, anchors, ctxRed, chal, showIndex, maxShows)) from rfl]
    simp only [Sum.elim_inr]
    cases st.tokens[tid]? with
    | none => rfl
    | some ht =>
      dsimp only
      by_cases hguard : (!(IHAT.validAnchorSet anchors &&
          withinCap (cfg.maxShowsCap a.1.1) maxShows &&
          withinCap (cfg.maxAnchorsCap a.1.1) anchors.length &&
          decide (showIndex < maxShows))) = true
      · simp only [hguard, ↓reduceIte]
      · simp only [hguard]
        cases List.findLastMatchIdx? (fun pk =>
            cfg.sig.verify pk (cfg.tag a.1.1 a.1.2 ht.c ht.ctxIss) ht.sig) anchors with
        | none => rfl
        | some _ =>
          by_cases hlt : tid < Q a.1.1
          · simp only [hlt, decide_true, ↓reduceIte, Nat.min_eq_right hlt.le]
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `ihatChalBindPrfProgWord` is a uniform strict oracle-PPT `PRF.WordMultiKeyPrfDistinguisher`.
-/
theorem isOraclePPT_ihatChalBindPrfProgWord (cfg : WordIhatConfig)
    {nfLen numKeys Q : ℕ → ℕ} {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    {A : WordIhatChalBindAdversary}
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hA : IsOraclePPT encIhatChalBindOutput A) :
    IsOraclePPT encBool (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A) := by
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
    2 * L0 a + 2 * qCap a + 2 * dumCap a + 2 * cCap a + sigCap a + 16
  let growth (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    16 * tokCap a + 16 * nfCap a + 32 * qCap a + 128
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
    dsimp only [growth, tokCap, sigCap, tagCap, cCap, qCap, nfCap, dumCap, oCap]
    growth_poly
  let inv (a : (ℕ × List Bool) × List (List Bool × List Bool)) (_ : ℕ)
      (st : IhatChalBindSimState wordIhatCarriers) : Prop :=
    ∀ ht ∈ st.tokens, (encIhatSimToken ht).length ≤ tokCap a
  have hrun := hA.on.run_interpret_preprocess_open_of_budget
    (input := callerEnc) (operationEncoding := encUnit)
    (stateEncoding := encIhatChalBindSimState)
    (handler := fun a req st =>
      ihatChalBindPrfHandlerWord cfg nfLen Q dummyMsg a.1.1 a.1.2 a.2 req st)
    (prepare := prep) (initial := fun _ => ⟨[], [], []⟩)
    (budget := budget) (growth := growth)
    hprep (isOraclePPTOn_ihatChalBindPrfHandlerWord cfg hnfLen hQ hdummy)
    (by dsimp only [callerEnc]; realize_ppt) hbudget
    (fun a => (hA_qb (prep a)).1) (fun a => (hA_qb (prep a)).2)
    inv (fun _ _ h => nomatch h) hgrowth_poly
    (fun ⟨⟨n, ck⟩, keys⟩ k req st hk hreqLen htoks res hres => by
      have hnL : n ≤ L0 ((n, ck), keys) := by dsimp only [L0, callerEnc]; enc_len
      have hckL : ck.length ≤ L0 ((n, ck), keys) := by dsimp only [L0, callerEnc]; enc_len
      have hkeysL : (encList (encProd encBits encBits) keys).length ≤ L0 ((n, ck), keys) := by
        dsimp only [L0, callerEnc]; enc_len
      have hdecQ : (encWordIhatChalBindQuery (wordIhatChalBindQueryDecoder.decode req.2)).length ≤
          qCap ((n, ck), keys) := by
        have h := hQ_len req.2
        simp only [encBits_apply] at h
        exact h.trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ))
      dsimp only [ihatChalBindPrfHandlerWord] at hres
      cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
      | issue anchor ireq ctxIss =>
        simp only [hq] at hres
        split_ifs at hres <;> (supp_cases hres; dsimp only; exact ⟨htoks, Nat.le_add_right _ _⟩)
      | clientIssue anchor ctxIss =>
        simp only [hq] at hres hdecQ
        have hctxLen : ctxIss.length ≤ qCap ((n, ck), keys) := by
          enc_len [encWordIhatChalBindQuery_apply, encWordIhatChalBindQuery_toSum] at hdecQ
        split_ifs at hres with hlt
        · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
          obtain ⟨r, hr, pf, _, hpost⟩ := hres
          have hrSupp : r ∈ (ProbComp.eval (cfg.com.openSample n)).support := by
            simpa only [ProbOracleComp.support_sample] using hr
          have hrLen : r.length ≤ oCap ((n, ck), keys) := by
            have h := hO_len n r hrSupp
            simp only [encUnary_apply, List.length_replicate, encBits_apply] at h
            exact h.trans (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))
          have hdumLen : (encIhatComMsg (dummyMsg n)).length ≤ dumCap ((n, ck), keys) := by
            have h := hDum_len n
            simp only [encUnary_apply, List.length_replicate] at h
            exact h.trans (Nat.mul_le_mul_left cDum (Nat.pow_le_pow_left (by omega) dDum))
          have hdumNfLen : (dummyMsg n).nfKey.length ≤ dumCap ((n, ck), keys) := by
            enc_len [encIhatComMsg_apply] at hdumLen
          set c := cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r
          have hcLen : c.length ≤ cCap ((n, ck), keys) := by
            have h := hE_len (n, ck, encIhatComMsg (dummyMsg n), r)
            simp only [Unlinkability.encSecWordTriple, length_encProd, encUnary_apply,
              List.length_replicate, encBits_apply] at h
            exact h.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE))
          split_ifs at hpost
          · supp_cases hpost; dsimp only; exact ⟨htoks, Nat.le_add_right _ _⟩
          · simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hpost
            obtain ⟨σ, hσ, hpost2⟩ := hpost
            split_ifs at hpost2
            · supp_cases hpost2; dsimp only; exact ⟨htoks, Nat.le_add_right _ _⟩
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
                have h := hSig_len ((keys.getD anchor ([], [])).2, cfg.tag n ck c ctxIss) σ hσSupp
                simp only [length_encProd, encBits_apply] at h
                exact h.trans (Nat.mul_le_mul_left cSig (Nat.pow_le_pow_left (by omega) dSig))
              let tok : IhatSimToken wordIhatCarriers :=
                ⟨0, (keys.getD anchor ([], [])).1, ctxIss, (dummyMsg n).nfKey, c, σ⟩
              have htokLen : (encIhatSimToken tok).length ≤ tokCap ((n, ck), keys) := by
                dsimp only [tok, tokCap]
                have h0 : (encNat 0).length = 0 := rfl
                enc_len [encIhatSimToken_apply]
              dsimp only
              refine ⟨fun ht hht => ?_, ?_⟩
              · rcases List.mem_append.mp hht with h1 | h2
                · exact htoks ht h1
                · obtain rfl := List.mem_singleton.mp h2; exact htokLen
              · change (encIhatChalBindSimState { st with tokens := st.tokens ++ [tok] }).length ≤ _
                rw [length_encIhatChalBindSimState_append_token]
                dsimp only [growth]; omega
        · supp_cases hres; dsimp only; exact ⟨htoks, Nat.le_add_right _ _⟩
      | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
        simp only [hq] at hres hdecQ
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
        cases htok : st.tokens[tid]? with
        | none =>
          simp only [htok] at hres; supp_cases hres; dsimp only
          exact ⟨htoks, Nat.le_add_right _ _⟩
        | some ht =>
          simp only [htok] at hres
          have hhtLen := htoks ht (List.mem_of_getElem? htok)
          have hhtCtx : ht.ctxIss.length ≤ tokCap ((n, ck), keys) := by
            enc_len [encIhatSimToken_apply] at hhtLen
          cases hguard : (IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows)) with
          | false =>
            simp only [hguard, Bool.not_false, ↓reduceIte] at hres
            supp_cases hres; dsimp only; exact ⟨htoks, Nat.le_add_right _ _⟩
          | true =>
            simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
            cases hidx : List.findLastMatchIdx?
                (fun pk => cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
            | none =>
              simp only [hidx] at hres; supp_cases hres; dsimp only
              exact ⟨htoks, Nat.le_add_right _ _⟩
            | some _ =>
              simp only [hidx] at hres
              have hnfN : nfLen n ≤ nfCap ((n, ck), keys) := by
                have h := hNf_len n
                simp only [encUnary_apply, List.length_replicate] at h
                exact h.trans (Nat.mul_le_mul_left cNf (Nat.pow_le_pow_left (by omega) dNf))
              have hfinish : ∀ nf : List Bool, nf.length ≤ nfCap ((n, ck), keys) →
                  (∃ pf ∈ OracleComp.support (show FunctionOracleComp Unit (List Bool) from
                      ProbOracleComp.sample (cfg.redeemSys.simulate n ck
                        (encIhatRedeemStmt (IhatRedeemStmt.ofParams (C := wordIhatCarriers)
                          ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ nf)))),
                    res ∈ OracleComp.support (show FunctionOracleComp Unit
                        (List Bool × IhatChalBindSimState wordIhatCarriers) from
                      pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                        { st with
                          honestNullifiers := nf :: st.honestNullifiers
                          logged := ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ ::
                            st.logged }))) →
                  inv ((n, ck), keys) (k + 1) res.2 ∧
                  (encIhatChalBindSimState res.2).length ≤
                    (encIhatChalBindSimState st).length + growth ((n, ck), keys) := by
                intro nf hnfLe ⟨pf, _, hpost⟩
                supp_cases hpost
                dsimp only
                refine ⟨htoks, ?_⟩
                change (encIhatChalBindSimState { st with
                  honestNullifiers := nf :: st.honestNullifiers
                  logged := ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ ::
                    st.logged }).length ≤ _
                rw [length_encIhatChalBindSimState_cons_redeem]
                have hentry : (encIhatChalBindEntry
                    ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩).length ≤
                    2 * nfCap ((n, ck), keys) + 2 * tokCap ((n, ck), keys) +
                      8 * qCap ((n, ck), keys) + 20 := by
                  enc_len [encIhatChalBindEntry_apply, encIhatRedeemParams_apply]
                dsimp only [growth]; omega
              by_cases htid : tid < Q n
              · simp only [htid, ↓reduceIte, OracleComp.supportWith_bind, Set.mem_iUnion,
                  exists_prop] at hres
                obtain ⟨nf, hnf, hpost⟩ := hres
                obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnf
                exact hfinish _ ((List.length_take_le (nfLen n) raw).trans hnfN) hpost
              · simp only [htid, ↓reduceIte, OracleComp.supportWith_bind, Set.mem_iUnion,
                  exists_prop] at hres
                obtain ⟨nf, hnf, hpost⟩ := hres
                supp_cases hnf
                exact hfinish _ (by simpa only [length_padBits] using hnfN) hpost)
  have _ := cfg.com.keyGen_ppt
  have _ := cfg.sig.keyGen_ppt
  rw [IsOraclePPT]
  realize_ppt [ihatChalBindPrfProgWord]

/-- `ihatChalBindPrfDistWord` is a uniform strict oracle-PPT single-key PRF distinguisher. -/
theorem isOraclePPT_ihatChalBindPrfDistWord (cfg : WordIhatConfig)
    {nfLen numKeys Q : ℕ → ℕ} {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    {family : List Bool → List Bool → List Bool} {A : WordIhatChalBindAdversary}
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encIhatChalBindOutput A) :
    IsOraclePPT encBool
      (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) :=
  PRF.isOraclePPT_multiKeyPrfReductionWord (computableInPolyTime_validIhatDeriveWord cfg)
    hnfLen hQ hfamily
    (isOraclePPT_ihatChalBindPrfProgWord cfg hnfLen hnumKeys hQ hdummy hA)

/-! ### 4. Exact `PMF` law and dyadic PRF-advantage equalities -/

private lemma belowCap_of_guard_true {cap : Option ℕ} {showIndex maxShows : ℕ}
    (hw : withinCap cap maxShows = true) (hlt : showIndex < maxShows) :
    belowCap cap showIndex := by
  cases cap with
  | none => trivial
  | some m => exact Nat.lt_of_lt_of_le hlt (of_decide_eq_true hw)

/-- Core stateful bridge: running `(ihatChalBindPrfProgWord ...).toTyped` against a word-indexed
stateful multi-key PRF oracle `OW` (with invariant `invO` and state projection `proj` to a typed
oracle `OT` on `encIhatDeriveArg` inputs with `slot < Q n` and `belowCap`) produces the exact same
`PMF` as `ck`-averaged `ihatChalBindPrfProg` at `cfg.toFixedNfTyped nfLen n ck`. -/
private theorem eval_ihatChalBindPrfProgWord_toTyped_runWith_eq {σW σT : Type}
    (cfg : WordIhatConfig) (nfLen numKeys Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatChalBindAdversary)
    (n : ℕ)
    (OW : PRF.MultiKeyPrfQuery (List Bool) → StateT σW PMF (BitString (nfLen n)))
    (OT : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)) → StateT σT PMF (BitString (nfLen n)))
    (proj : σW → σT) (invO : σW → Prop) (s₀ : σW) (hs₀ : invO s₀)
    (hinvO : ∀ tid arg s, tid < Q n → belowCap (cfg.maxShowsCap n) arg.showIndex → invO s →
      ∀ y s', (y, s') ∈ (OW ⟨tid, encIhatDeriveArg arg⟩ s).support → invO s')
    (hstepO : ∀ tid arg s, tid < Q n → belowCap (cfg.maxShowsCap n) arg.showIndex → invO s →
      (OW ⟨tid, encIhatDeriveArg arg⟩ s).map (Prod.map id proj) =
        OT ⟨tid, arg⟩ (proj s)) :
    (ProbOracleComp.runWith OW
        ((ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A).toTyped
          (validIhatDeriveWord cfg.maxShowsCap) nfLen Q n) s₀).map (Prod.map id proj) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbOracleComp.runWith OT
          (ihatChalBindPrfProg (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck (numKeys n))) (proj s₀) := by
  simp only [PRF.WordMultiKeyPrfDistinguisher.toTyped, ihatChalBindPrfProgWord,
    ihatChalBindPrfProg, WordIhatChalBindAdversary.toFixedNfTyped,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_run_interpret, runWith_simulateState,
    pmf_norm]
  refine congrArg _ (funext fun ck => ?_)
  rw [← OracleComp.map_ofFn_replicateFin]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun keys => ?_)
  have hkeysMap : (List.ofFn keys).map Prod.fst = List.ofFn (fun k => (keys k).1) := by
    rw [List.map_ofFn]; rfl
  rw [hkeysMap]
  let pks : Fin (numKeys n) → List Bool := fun k => (keys k).1
  let cfgF := cfg.toFixedNfTyped nfLen n ck
  let innerOW (req : Unit × List Bool) (s : σW) : PMF (List Bool × σW) :=
    let q := PRF.wordMultiKeyPrfQueryDecoder.decode req.2
    if q.slot < Q n && validIhatDeriveWord cfg.maxShowsCap n q.input then
      (OW ⟨q.slot, q.input⟩ s).map (Prod.map List.ofFn id)
    else PMF.pure ([], s)
  let stepW (req : Unit × List Bool) (p : IhatChalBindSimState wordIhatCarriers × σW) :=
    (ProbOracleComp.runWith innerOW
      (ihatChalBindPrfHandlerWord cfg nfLen Q dummyMsg n ck (List.ofFn keys) req p.1) p.2).map
        fun ((rep, st'), s') => (rep, st', s')
  let stepT (req : Unit × List Bool)
      (p : IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))) × σT) :=
    ProbOracleComp.runWith
      (fun q (s : IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))) × σT) =>
        (ProbOracleComp.runWith OT
          (ihatChalBindSimStep
            (m := ProbOracleComp
              (fun _ : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)) => BitString (nfLen n)))
            cfgF keys ProbOracleComp.sample (pure (dummyMsg n).nfKey)
            (fun _ => (fun r => (0, cfgF.mint.com.eval (dummyMsg n) r)) <$>
              ProbOracleComp.sample cfgF.mint.com.openSample)
            (fun _ st' => some <$> ProbOracleComp.sample (cfgF.mint.issueProof.simProve st'))
            (fun tid _ arg =>
              if tid < Q n then ProbOracleComp.query ⟨tid, arg⟩
              else pure (cfgF.deriveEval (dummyMsg n).nfKey arg))
            (fun _ st' _ => some <$> ProbOracleComp.sample (cfgF.redeemSys.simProve st'))
            q s.1) s.2).map fun ((rep, st'), s') => (rep, st', s'))
      (match wordIhatChalBindQueryDecoder.decode req.2 with
      | .issue anchor ireq ctxIss =>
        if h : anchor < numKeys n then
          encSilentOption encBits <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
        else pure (encSilentOption encBits none)
      | .clientIssue anchor ctxIss =>
        if h : anchor < numKeys n then
          (fun r? => encSilentOption encIhatClientIssueReply (r?.map liftClientIssueReply)) <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
        else pure (encSilentOption encIhatClientIssueReply none)
      | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
        (fun r? => encSilentOption encIhatRedeemRequest
            (r?.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩)) <$>
          ProbOracleComp.query
            (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) p
  let unliftSim (st : IhatChalBindSimState wordIhatCarriers) :
      IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))) :=
    { tokens := st.tokens.map fun t => ⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩
      honestNullifiers := st.honestNullifiers.map (BitString.ofList (nfLen n))
      logged := st.logged.map fun e =>
        ⟨BitString.ofList (nfLen n) e.nf, unliftRedeemParams e.params⟩ }
  let inv (p : IhatChalBindSimState wordIhatCarriers × σW) : Prop :=
    (∀ nf ∈ p.1.honestNullifiers, nf.length = nfLen n) ∧
    (∀ e ∈ p.1.logged, e.nf.length = nfLen n) ∧ invO p.2
  have hliftUnlift : ∀ st s, inv (st, s) → liftSimState (unliftSim st) = st := by
    intro st s ⟨hh, hl, _⟩
    cases st with
    | mk toks hnfs logs =>
      dsimp only [liftSimState, unliftSim, liftSimToken]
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
  have hinv_step : ∀ req p, inv p →
      (∀ a p', (a, p') ∈ (stepW req p).support → inv p') ∧
      (stepW req p).map (fun (a, s') => (a, unliftSim s'.1, proj s'.2)) =
        stepT req (unliftSim p.1, proj p.2) := by
    intro req ⟨st, s⟩ ⟨hh, hl, hs⟩
    have hlen : (List.ofFn keys).length = numKeys n := List.length_ofFn
    cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
    | issue anchor ireq ctxIss =>
      by_cases hlt : anchor < numKeys n
      · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
          simp [List.getD, hlt]
        refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
        · simp only [stepW, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte] at hm
          split_ifs at hm
          · simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
            obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
            obtain ⟨_, _, _, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
        · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ↓reduceDIte, hgetD, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped,
            WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme]
          by_cases hv :
              cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof = true
          · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
          · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
              ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
      · refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
        · simp only [stepW, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
        · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ↓reduceDIte, ProbOracleComp.runWith_pure, pmf_norm]
    | clientIssue anchor ctxIss =>
      by_cases hlt : anchor < numKeys n
      · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
          simp [List.getD, hlt]
        refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
        · simp only [stepW, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
            PMF.mem_support_bind_iff] at hm
          obtain ⟨r, _, pf, _, h1⟩ := hm
          split_ifs at h1
          · simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at h1
            obtain ⟨_, rfl, rfl⟩ := h1; exact ⟨hh, hl, hs⟩
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
              PMF.mem_support_bind_iff] at h1
            obtain ⟨σ, _, h2⟩ := h1
            split_ifs at h2 <;>
              (simp only [ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at h2;
                obtain ⟨_, rfl, rfl⟩ := h2; exact ⟨hh, hl, hs⟩)
        · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ↓reduceDIte, hgetD, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord,
            blindComOfWord, WordPresentationSystem.toPresentationSystem,
            WordSignatureScheme.toScheme, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
            Prod.map_apply, id_eq]
          refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
          by_cases hv : cfg.issueSys.verify n ck
              (encIhatIssueStmt ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r⟩)
              pf = true
          · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
            refine congrArg _ (funext fun σ => ?_)
            by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1
                (cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r) ctxIss) σ = true
            · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                ProbOracleComp.runWith_pure, pmf_norm, Option.map_some, liftClientIssueReply,
                unliftSim, List.length_map, List.map_append, List.map_singleton]
            · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte,
                ProbOracleComp.runWith_pure, pmf_norm, Option.map_none]
          · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
              ProbOracleComp.runWith_pure, pmf_norm, Option.map_none]
      · refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
        · simp only [stepW, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
        · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, hlen, hlt, ↓reduceIte,
            ↓reduceDIte, ProbOracleComp.runWith_pure, pmf_norm]
    | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
      cases htok : st.tokens[tid]? with
      | none =>
        refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
        · simp only [stepW, ihatChalBindPrfHandlerWord, hq, htok, ProbOracleComp.runWith_pure,
            pmf_norm, supp_norm] at hm
          obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
        · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, htok, unliftSim,
            List.getElem?_map, Option.map_none, ProbOracleComp.runWith_map,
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
          refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
          · simp only [stepW, ihatChalBindPrfHandlerWord, hq, htok, hguard, Bool.not_false,
              ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
            obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
          · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, htok, hguard, hg',
              Bool.not_false, ↓reduceIte, unliftSim, List.getElem?_map, Option.map_some,
              Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps,
              ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
        | true =>
          have hg' : (IHAT.validAnchorSet anchors &&
              (withinCap (cfg.maxShowsCap n) maxShows &&
                withinCap (cfg.maxAnchorsCap n) anchors.length) &&
              decide (showIndex < maxShows)) = true := by
            simpa only [Bool.and_assoc] using hguard
          have hbelow : belowCap (cfg.maxShowsCap n) showIndex := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact belowCap_of_guard_true hguard.1.1.2 hguard.2
          have hval : validIhatDeriveWord cfg.maxShowsCap n
              (encIhatDeriveArg ⟨ctxRed, showIndex⟩) = true :=
            (validIhatDeriveWord_enc_iff cfg.maxShowsCap n ⟨ctxRed, showIndex⟩).mpr hbelow
          cases hidx : List.findLastMatchIdx? (fun pk => cfg.sig.verify pk
              (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
          | none =>
            refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
            · simp only [stepW, ihatChalBindPrfHandlerWord, hq, htok, hguard, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_pure, pmf_norm,
                supp_norm] at hm
              obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hh, hl, hs⟩
            · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, htok, hguard, hg',
                Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, unliftSim, List.getElem?_map,
                Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ihatChalBindSimStep, cfgF,
                WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps, WordSignatureScheme.toScheme,
                ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
          | some _ =>
            by_cases htid : tid < Q n
            · refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
              · simp only [stepW, ihatChalBindPrfHandlerWord, hq, htok, hguard, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, hidx, htid, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, innerOW,
                  PRF.wordMultiKeyPrfQueryDecoder.decode_enc, hval, Bool.and_true, decide_true,
                  ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
                  supp_norm] at hm
                obtain ⟨⟨y, s1⟩, hys1, pf, _, hEq⟩ := hm
                rcases hEq with ⟨_, rfl, rfl⟩
                have hlenY : ((List.ofFn y).take (nfLen n)).length = nfLen n := by
                  simp only [List.length_take, List.length_ofFn, min_self]
                refine ⟨fun nf hnf => ?_, fun e he => ?_, hinvO tid ⟨ctxRed, showIndex⟩ s htid
                  hbelow hs y s' hys1⟩
                · rcases List.mem_cons.mp hnf with rfl | hmem
                  · exact hlenY
                  · exact hh nf hmem
                · rcases List.mem_cons.mp he with rfl | hmem
                  · exact hlenY
                  · exact hl e hmem
              · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, htok, hguard, hg',
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, htid, unliftSim,
                  List.getElem?_map, Option.map_some, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, innerOW,
                  PRF.wordMultiKeyPrfQueryDecoder.decode_enc, hval, Bool.and_true, decide_true,
                  ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps,
                  WordSignatureScheme.toScheme, WordPresentationSystem.toPresentationSystem,
                  ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
                  Prod.map_apply, id_eq]
                have hstep' := hstepO tid ⟨ctxRed, showIndex⟩ s htid hbelow hs
                rw [← hstep', PMF.bind_map]
                refine congrArg _ (funext fun ⟨y, s'⟩ => ?_)
                simp only [Function.comp_def, Prod.map_apply, id_eq,
                  List.take_of_length_le List.length_ofFn.le, BitString.ofList_ofFn,
                  IhatRedeemStmt.ofParams, unliftRedeemParams, List.map_cons]
            · refine ⟨fun a ⟨st', s'⟩ hm => ?_, ?_⟩
              · simp only [stepW, ihatChalBindPrfHandlerWord, hq, htok, hguard, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, hidx, htid, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
                  supp_norm] at hm
                obtain ⟨pf, _, hEq⟩ := hm
                rcases hEq with ⟨_, rfl, rfl⟩
                refine ⟨fun nf hnf => ?_, fun e he => ?_, hs⟩
                · rcases List.mem_cons.mp hnf with rfl | hmem
                  · exact length_padBits _ _
                  · exact hh nf hmem
                · rcases List.mem_cons.mp he with rfl | hmem
                  · exact length_padBits _ _
                  · exact hl e hmem
              · simp only [stepW, stepT, ihatChalBindPrfHandlerWord, hq, htok, hguard, hg',
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, htid, unliftSim,
                  List.getElem?_map, Option.map_some, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ihatChalBindSimStep,
                  cfgF, WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps, IhatConfig.deriveEval,
                  WordSignatureScheme.toScheme, WordPresentationSystem.toPresentationSystem,
                  ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
                  Prod.map_apply, id_eq, ← ofFn_ofList_eq_padBits, BitString.ofList_ofFn,
                  IhatRedeemStmt.ofParams, unliftRedeemParams, Option.map_some, List.map_cons]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant stepW stepT
    (fun p => (unliftSim p.1, proj p.2)) inv (fun req p hp => (hinv_step req p hp).1)
    (fun req p hp => (hinv_step req p hp).2)
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
    (⟨[], [], []⟩, s₀) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), hs₀⟩
  have hsupp : ∀ res st' s', (res, st', s') ∈ (ProbOracleComp.runWith stepW
      (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
      (⟨[], [], []⟩, s₀)).support → inv (st', s') := fun res st' s' hm =>
    ProbOracleComp.runWith_invariant stepW inv (fun req p hp => (hinv_step req p hp).1)
      (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
      (⟨[], [], []⟩, s₀) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), hs₀⟩ res (st', s') hm
  have hinner :
      (fun (q : Unit × List Bool) =>
        ProbOracleComp.runWith OW
          (if (decide ((PRF.wordMultiKeyPrfQueryDecoder.decode q.2).slot < Q n) &&
              validIhatDeriveWord cfg.maxShowsCap n
                (PRF.wordMultiKeyPrfQueryDecoder.decode q.2).input) = true then
            List.ofFn <$> ProbOracleComp.query
              { slot := (PRF.wordMultiKeyPrfQueryDecoder.decode q.2).slot,
                input := (PRF.wordMultiKeyPrfQueryDecoder.decode q.2).input }
          else pure [])) = innerOW :=
    funext fun q => funext fun s => by
      dsimp only [innerOW]
      split_ifs
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      · simp only [ProbOracleComp.runWith_pure]
  dsimp only [StateT.run]
  rw [hinner]
  simp only [Prod.map_apply, id_eq]
  have hstepWeq :
      (fun (q : Unit × List Bool) (state : IhatChalBindSimState wordIhatCarriers × σW) =>
        PMF.map (fun x => (x.1.1, x.1.2, x.2))
          (ProbOracleComp.runWith innerOW
            (ihatChalBindPrfHandlerWord cfg nfLen Q dummyMsg n ck (List.ofFn keys) q state.1)
            state.2)) = stepW :=
    funext fun q => funext fun state => congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  rw [hstepWeq]
  have hacc : ((ProbOracleComp.runWith stepW
        (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
        (⟨[], [], []⟩, s₀)).bind fun (out, st, s') =>
      PMF.pure (ihatChalBindSimAcceptWord cfg n ck (List.ofFn pks) st out, proj s')) =
      ((ProbOracleComp.runWith stepW
        (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
        (⟨[], [], []⟩, s₀)).bind
      fun (x : IHAT.ChalBindOutput wordIhatTypes × IhatChalBindSimState wordIhatCarriers × σW) =>
        PMF.pure (ihatChalBindSimAccept cfgF pks (unliftSim x.2.1)
          (if x.1.req.nf.length = nfLen n then
            ⟨unliftRedeemParams x.1.params, ⟨BitString.ofList (nfLen n) x.1.req.nf, x.1.req.proof⟩⟩
          else ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩), proj x.2.2)) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, st, s'⟩ hm => ?_
    dsimp only
    have hinv_st := hsupp out st s' hm
    have heq := ihatChalBindSimAcceptWord_eq_fixed cfg nfLen n ck pks (unliftSim st) out
    rw [hliftUnlift st s' hinv_st] at heq
    rw [heq]
  have h1 := congrArg (PMF.bind · fun (x : IHAT.ChalBindOutput wordIhatTypes ×
      IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))) × σT) =>
      PMF.pure (ihatChalBindSimAccept cfgF pks x.2.1
        (if x.1.req.nf.length = nfLen n then
          ⟨unliftRedeemParams x.1.params, ⟨BitString.ofList (nfLen n) x.1.req.nf, x.1.req.proof⟩⟩
        else ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩), x.2.2)) hsim
  rw [PMF.bind_map] at h1
  refine hacc.trans (h1.trans (congrArg₂ PMF.bind (congrArg (ProbOracleComp.runWith · _ _) ?_)
    (funext fun ⟨out, st, s'⟩ => by
      by_cases hlen : out.req.nf.length = nfLen n <;>
        simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm] <;> rfl)))
  funext q state
  refine congrArg₂ (fun f p => ProbOracleComp.runWith f p state) ?_ ?_
  · exact funext fun q' => funext fun s => congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  · cases wordIhatChalBindQueryDecoder.decode q.2 <;> rfl

private def projMultiKeyState {Out : Type}
    (s : PRF.MultiKeyPrfState (List Bool) (List Bool) Out) :
    PRF.MultiKeyPrfState (List Bool) (IhatDeriveArg (List Bool)) Out :=
  { keys := s.keys
    caches := s.caches.map fun (slot, tbl) =>
      (slot, tbl.map fun (w, y) => (ihatDeriveArgDecoder.decode w, y)) }

private def invMultiKeyState {Out : Type} (maxShowsCap : ℕ → Option ℕ) (n : ℕ)
    (s : PRF.MultiKeyPrfState (List Bool) (List Bool) Out) : Prop :=
  (∀ p ∈ s.keys, p.2.length = n) ∧
  (∀ p ∈ s.caches, ∀ e ∈ p.2, validIhatDeriveWord maxShowsCap n e.1 = true)

private lemma mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α] {k : α} {v : β} :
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
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

private lemma lookup_map_decode {Out : Type} (maxShowsCap : ℕ → Option ℕ) (n : ℕ)
    (tbl : List (List Bool × Out)) (arg : IhatDeriveArg (List Bool))
    (hvalid : ∀ p ∈ tbl, validIhatDeriveWord maxShowsCap n p.1 = true) :
    (tbl.map fun (w, y) => (ihatDeriveArgDecoder.decode w, y)).lookup arg =
      tbl.lookup (encIhatDeriveArg arg) := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hvalid hd List.mem_cons_self
    have hhdEnc : encIhatDeriveArg (ihatDeriveArgDecoder.decode hd.1) = hd.1 := by
      simp only [validIhatDeriveWord, Bool.and_eq_true, decide_eq_true_eq] at hhd
      exact hhd.1
    simp only [List.map_cons, List.lookup]
    have hbeq : (arg == ihatDeriveArgDecoder.decode hd.1) = (encIhatDeriveArg arg == hd.1) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h; rw [h, hhdEnc]
      · intro h; rw [← h, ihatDeriveArgDecoder.decode_enc]
    rw [hbeq]
    cases encIhatDeriveArg arg == hd.1
    · exact ih fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
    · rfl

private lemma lookup_map_caches {Out : Type}
    (cs : List (ℕ × List (List Bool × Out))) (slot : ℕ) :
    (cs.map fun (sl, tbl) =>
      (sl, tbl.map fun (w, y) => (ihatDeriveArgDecoder.decode w, y))).lookup slot =
      (cs.lookup slot).map fun tbl =>
        tbl.map fun (w, y) => (ihatDeriveArgDecoder.decode w, y) := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup]
    cases slot == hd.1
    · exact ih
    · rfl

private lemma lookup_decEq_eq_listBEq {α β : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) : ∀ (l : List (α × β)), @List.lookup _ _ instBEqOfDecidableEq a l = l.lookup a
  | [] => rfl
  | (k, v) :: tl => by
    dsimp only [List.lookup]
    have hbeq : (@BEq.beq α instBEqOfDecidableEq a k) = (a == k) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    rw [hbeq]
    cases a == k
    · exact lookup_decEq_eq_listBEq a tl
    · rfl

private lemma evalIdealSlot_inv_and_map {Out : Type} [Fintype Out] [Nonempty Out]
    (maxShowsCap : ℕ → Option ℕ) (n slot : ℕ) (arg : IhatDeriveArg (List Bool))
    (s : PRF.MultiKeyPrfState (List Bool) (List Bool) Out)
    (hbelow : belowCap (maxShowsCap n) arg.showIndex)
    (hs : invMultiKeyState maxShowsCap n s) :
    (∀ y s', (y, s') ∈ (PRF.evalIdealSlot slot (encIhatDeriveArg arg) s).eval.support →
      invMultiKeyState maxShowsCap n s') ∧
    (PRF.evalIdealSlot slot (encIhatDeriveArg arg) s).eval.map (Prod.map id projMultiKeyState) =
      (PRF.evalIdealSlot slot arg (projMultiKeyState s)).eval := by
  have hval : validIhatDeriveWord maxShowsCap n (encIhatDeriveArg arg) = true :=
    (validIhatDeriveWord_enc_iff maxShowsCap n arg).mpr hbelow
  have htblValid : ∀ e ∈ (s.caches.lookup slot).getD [],
      validIhatDeriveWord maxShowsCap n e.1 = true := by
    cases hlu : s.caches.lookup slot with
    | none => simp
    | some tbl =>
      simp only [Option.getD_some]
      exact hs.2 (slot, tbl) (mem_of_lookup_eq_some hlu)
  have hgetD : ((projMultiKeyState s).caches.lookup slot).getD [] =
      ((s.caches.lookup slot).getD []).map fun (w, y) => (ihatDeriveArgDecoder.decode w, y) := by
    simp only [projMultiKeyState, lookup_map_caches]
    cases s.caches.lookup slot <;> rfl
  have hluEq : (((projMultiKeyState s).caches.lookup slot).getD []).lookup arg =
      ((s.caches.lookup slot).getD []).lookup (encIhatDeriveArg arg) := by
    rw [hgetD, lookup_map_decode maxShowsCap n _ arg htblValid]
  refine ⟨fun y s' hm => ?_, ?_⟩
  · unfold PRF.evalIdealSlot at hm
    dsimp only at hm
    split at hm
    · simp only [ProbComp.eval_pure, supp_norm] at hm
      obtain ⟨_, rfl⟩ := hm; exact hs
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, supp_norm] at hm
      obtain ⟨y0, _, _, rfl⟩ := hm
      refine ⟨hs.1, fun p hp e he => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · rcases List.mem_cons.mp he with rfl | he'
        · exact hval
        · exact htblValid e he'
      · exact hs.2 p (List.mem_of_mem_filter hmem) e he
  · unfold PRF.evalIdealSlot
    dsimp only
    rw [lookup_decEq_eq_listBEq, lookup_decEq_eq_listBEq, hluEq]
    cases ((s.caches.lookup slot).getD []).lookup (encIhatDeriveArg arg) with
    | some y0 => simp only [ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq]
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq]
      refine congrArg _ (funext fun y0 => congrArg (fun x => PMF.pure (y0, x)) ?_)
      simp only [projMultiKeyState, List.map_cons, ihatDeriveArgDecoder.decode_enc]
      congr 1
      rw [← hgetD]
      simp only [projMultiKeyState, List.filter_map]
      rfl

private lemma evalRealSlot_inv_and_map (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n slot : ℕ) (arg : IhatDeriveArg (List Bool))
    (s : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)))
    (hnfKeyGen : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hderive : ∀ k ctxRed idx, k.length = n → belowCap (cfg.maxShowsCap n) idx →
      cfg.deriveNf n k ctxRed idx = family k (encIhatDeriveArg ⟨ctxRed, idx⟩))
    (hbelow : belowCap (cfg.maxShowsCap n) arg.showIndex)
    (hs : invMultiKeyState cfg.maxShowsCap n s) :
    (∀ y s', (y, s') ∈ (PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        slot (encIhatDeriveArg arg) s).eval.support →
      invMultiKeyState cfg.maxShowsCap n s') ∧
    (PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        slot (encIhatDeriveArg arg) s).eval.map (Prod.map id projMultiKeyState) =
      (PRF.evalRealSlot (cfg.nfKeyGen n)
        (fun k a => BitString.ofList (nfLen n) (cfg.deriveNf n k a.ctxRed a.showIndex))
        slot arg (projMultiKeyState s)).eval := by
  have hkeyGenEq : ProbComp.eval (BitString.sampleList n) = ProbComp.eval (cfg.nfKeyGen n) := by
    rw [BitString.eval_sampleList, hnfKeyGen]
  refine ⟨fun y s' hm => ?_, ?_⟩
  · unfold PRF.evalRealSlot at hm
    cases hlu : s.keys.lookup slot with
    | some k =>
      simp only [hlu, ProbComp.eval_pure, supp_norm] at hm
      obtain ⟨_, rfl⟩ := hm; exact hs
    | none =>
      simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
        supp_norm] at hm
      obtain ⟨k, hk, _, rfl⟩ := hm
      have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
      refine ⟨fun p hp => ?_, hs.2⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hkLen
      · exact hs.1 p hmem
  · unfold PRF.evalRealSlot
    dsimp only [projMultiKeyState]
    cases hlu : s.keys.lookup slot with
    | some k =>
      have hkLen : k.length = n := hs.1 (slot, k) (mem_of_lookup_eq_some hlu)
      cases arg
      simp only [ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq, PRF.wordPrfEval,
        hderive k _ _ hkLen hbelow]
      rfl
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq,
        ← hkeyGenEq]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      rw [BitString.eval_sampleList] at hk
      have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
      cases arg
      simp only [PRF.wordPrfEval, hderive k _ _ hkLen hbelow]
      rfl

/-- Exact `PMF` law equality equating `PRF.multiKeyPrfWordGame` on `ihatChalBindPrfProgWord` with
`ck`-averaged `PRF.multiKeyPrfExperiment` on `ihatChalBindPrfProg` at
`cfg.toFixedNfTyped nfLen n ck` for both real (`ideal = false`) and ideal (`ideal = true`) worlds.
-/
theorem eval_multiKeyPrfWordGame_ihatChalBindPrfProgWord_eq (cfg : WordIhatConfig)
    (nfLen numKeys Q : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (family : List Bool → List Bool → List Bool) (A : WordIhatChalBindAdversary)
    (ideal : Bool) (n : ℕ)
    (hnfKeyGen : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hderive : ∀ k ctxRed idx, k.length = n → belowCap (cfg.maxShowsCap n) idx →
      cfg.deriveNf n k ctxRed idx = family k (encIhatDeriveArg ⟨ctxRed, idx⟩))
    (hlen : ∀ key query, key.length = n →
      validIhatDeriveWord cfg.maxShowsCap n query = true →
      (family key query).length = nfLen n) :
    ProbComp.eval (PRF.multiKeyPrfWordGame (validIhatDeriveWord cfg.maxShowsCap) nfLen Q family
        (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A) ideal n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (PRF.multiKeyPrfExperiment
          (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatChalBindPrfProg (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck (numKeys n))) ideal) := by
  rw [PRF.eval_multiKeyPrfWordGame_eq_typed (validIhatDeriveWord cfg.maxShowsCap) nfLen Q family
    (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A) ideal n hlen]
  simp only [PRF.multiKeyPrfExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]
  have hbridge := eval_ihatChalBindPrfProgWord_toTyped_runWith_eq cfg nfLen numKeys Q dummyMsg A n
    (OW := fun q s => (if ideal then PRF.evalIdealSlot q.slot q.input s
      else PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        q.slot q.input s).eval)
    (OT := fun q s => (if ideal then PRF.evalIdealSlot q.slot q.input s
      else PRF.evalRealSlot (cfg.nfKeyGen n)
        (fun k a => BitString.ofList (nfLen n) (cfg.deriveNf n k a.ctxRed a.showIndex))
        q.slot q.input s).eval)
    projMultiKeyState (invMultiKeyState cfg.maxShowsCap n) ⟨[], []⟩
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun tid arg s _ hbelow hs y s' hm => by
      cases ideal with
      | true => exact (evalIdealSlot_inv_and_map cfg.maxShowsCap n tid arg s hbelow hs).1 y s' hm
      | false =>
        exact (evalRealSlot_inv_and_map cfg nfLen family n tid arg s hnfKeyGen hderive hbelow hs).1
          y s' hm)
    (fun tid arg s _ hbelow hs => by
      cases ideal with
      | true => exact (evalIdealSlot_inv_and_map cfg.maxShowsCap n tid arg s hbelow hs).2
      | false =>
        exact (evalRealSlot_inv_and_map cfg nfLen family n tid arg s hnfKeyGen hderive hbelow hs).2)
  have hfst := congrArg (PMF.map Prod.fst) hbridge
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.map_fst, id_eq,
    projMultiKeyState, List.map_nil, show (fun x : Bool × _ => x.1) = Prod.fst from rfl] at hfst
  exact hfst

/-- Exact dyadic-scaled PRF-advantage equality linking `ck`-averaged `ihatChalBindPrfDist` at
`cfg.toFixedNfTyped nfLen n ck` directly to `ihatChalBindPrfDistWord`
(`PRF.multiKeyPrfReductionWord`), covering both real and ideal worlds and every `Q n` (including
`Q n = 0`). -/
theorem advantage_prfGameOn_ihatChalBindPrfDistWord_eq (cfg : WordIhatConfig)
    (nfLen numKeys Q : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (family : List Bool → List Bool → List Bool) (A : WordIhatChalBindAdversary) (n : ℕ)
    (hnfKeyGen : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hderive : ∀ k ctxRed idx, k.length = n → belowCap (cfg.maxShowsCap n) idx →
      cfg.deriveNf n k ctxRed idx = family k (encIhatDeriveArg ⟨ctxRed, idx⟩))
    (hlen : ∀ key query, key.length = n →
      validIhatDeriveWord cfg.maxShowsCap n query = true →
      (family key query).length = nfLen n) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (PRF.prfExperiment
              (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
              (cfg.toFixedNfTyped nfLen n ck).deriveEval
              (ihatChalBindPrfDist (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck (numKeys n))) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (PRF.prfExperiment
              (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
              (cfg.toFixedNfTyped nfLen n ck).deriveEval
              (ihatChalBindPrfDist (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck (numKeys n))) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn (validIhatDeriveWord cfg.maxShowsCap) family
            (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n))
          (ProbComp.eval (prfIdealGameOn (validIhatDeriveWord cfg.maxShowsCap) nfLen
            (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n)) : ℝ) := by
  let P := ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A
  have hbase := PRF.advantage_prfGameOn_multiKeyPrfReductionWord_eq
    (validIhatDeriveWord cfg.maxShowsCap) nfLen Q family P n hlen
  have hkeyGenEq : ProbComp.eval (BitString.sampleList n) = ProbComp.eval (cfg.nfKeyGen n) := by
    rw [BitString.eval_sampleList, hnfKeyGen]
  have hreal :
      ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (PRF.prfExperiment
          (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatChalBindPrfDist (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck (numKeys n))) false)) =
      ProbComp.eval (PRF.prfExperiment (BitString.sampleList n)
        (PRF.wordPrfEval family (nfLen n))
        (PRF.multiKeyPrfReduction (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
          (Q n) (P.toTyped (validIhatDeriveWord cfg.maxShowsCap) nfLen Q n)) false) := by
    cases hQ : Q n with
    | zero =>
      simp only [ihatChalBindPrfDist, PRF.multiKeyPrfReduction, PRF.prfExperiment,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_const]
    | succ q =>
      simp only [ihatChalBindPrfDist, PRF.multiKeyPrfReduction, PRF.prfExperiment,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_pure, ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState,
        ProbComp.eval_bind, ProbComp.eval_pure]
      have hkf (ck : List Bool) : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
      simp only [hkf]
      rw [hkeyGenEq, PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kStar hkStar => ?_
      rw [hnfKeyGen] at hkStar
      have hkStarLen : kStar.length = n := BitString.length_of_mem_support_uniformList hkStar
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun slotStar => ?_)
      have hbridge := eval_ihatChalBindPrfProgWord_toTyped_runWith_eq cfg nfLen numKeys Q dummyMsg A
        n
        (OW := fun qry s =>
          if qry.slot < slotStar.val then (PRF.evalIdealSlot qry.slot qry.input s).eval
          else if qry.slot = slotStar.val then
            PMF.pure (PRF.wordPrfEval family (nfLen n) kStar qry.input, s)
          else (PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
            qry.slot qry.input s).eval)
        (OT := fun qry s =>
          if qry.slot < slotStar.val then (PRF.evalIdealSlot qry.slot qry.input s).eval
          else if qry.slot = slotStar.val then
            PMF.pure (BitString.ofList (nfLen n) (cfg.deriveNf n kStar qry.input.ctxRed
              qry.input.showIndex), s)
          else (PRF.evalRealSlot (cfg.nfKeyGen n)
            (fun k a => BitString.ofList (nfLen n) (cfg.deriveNf n k a.ctxRed a.showIndex))
            qry.slot qry.input s).eval)
        projMultiKeyState (invMultiKeyState cfg.maxShowsCap n) ⟨[], []⟩
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        (fun tid arg s _ hbelow hs y s' hm => by
          split_ifs at hm
          · exact (evalIdealSlot_inv_and_map cfg.maxShowsCap n tid arg s hbelow hs).1 y s' hm
          · simp only [supp_norm] at hm; obtain ⟨_, rfl⟩ := hm; exact hs
          · exact (evalRealSlot_inv_and_map cfg nfLen family n tid arg s hnfKeyGen hderive hbelow
              hs).1 y s' hm)
        (fun tid arg s _ hbelow hs => by
          split_ifs
          · exact (evalIdealSlot_inv_and_map cfg.maxShowsCap n tid arg s hbelow hs).2
          · cases arg
            simp only [pmf_norm, Prod.map_apply, id_eq, PRF.wordPrfEval,
              hderive kStar _ _ hkStarLen hbelow]
          · exact (evalRealSlot_inv_and_map cfg nfLen family n tid arg s hnfKeyGen hderive hbelow
              hs).2)
      have hfst := (congrArg (PMF.map Prod.fst) hbridge).symm
      rw [hQ] at hfst
      simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.map_fst, id_eq,
        projMultiKeyState, List.map_nil] at hfst
      have hL : ∀ ck : List Bool,
          (fun (qry : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)))
              (s : PRF.MultiKeyPrfState (List Bool) (IhatDeriveArg (List Bool))
                (BitString (nfLen n))) =>
            (ProbOracleComp.run
              (StateT.run (fun st =>
                if qry.slot < slotStar.val then
                  ProbOracleComp.sample (PRF.evalIdealSlot qry.slot qry.input st)
                else if qry.slot = slotStar.val then do
                  let y ← ProbOracleComp.query qry.input
                  pure (y, st)
                else ProbOracleComp.sample
                  (PRF.evalRealSlot (cfg.nfKeyGen n)
                    (cfg.toFixedNfTyped nfLen n ck).deriveEval qry.slot qry.input st)) s)
              (fun x => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval kStar x))).eval) =
          (fun qry s =>
            if qry.slot < slotStar.val then (PRF.evalIdealSlot qry.slot qry.input s).eval
            else if qry.slot = slotStar.val then
              PMF.pure (BitString.ofList (nfLen n) (cfg.deriveNf n kStar qry.input.ctxRed
                qry.input.showIndex), s)
            else (PRF.evalRealSlot (cfg.nfKeyGen n)
              (fun k a => BitString.ofList (nfLen n) (cfg.deriveNf n k a.ctxRed a.showIndex))
              qry.slot qry.input s).eval) := fun ck => funext fun qry => funext fun s => by
        dsimp only [StateT.run]
        split_ifs
        · simp only [ProbOracleComp.run_sample]
        · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]; rfl
        · simp only [ProbOracleComp.run_sample]; rfl
      have hR :
          (fun (qry : PRF.MultiKeyPrfQuery (List Bool))
              (s : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n))) =>
            (ProbOracleComp.run
              (StateT.run (fun st =>
                if qry.slot < slotStar.val then
                  ProbOracleComp.sample (PRF.evalIdealSlot qry.slot qry.input st)
                else if qry.slot = slotStar.val then do
                  let y ← ProbOracleComp.query qry.input
                  pure (y, st)
                else ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
                  (PRF.wordPrfEval family (nfLen n)) qry.slot qry.input st)) s)
              (fun x => pure (PRF.wordPrfEval family (nfLen n) kStar x))).eval) =
          (fun qry s =>
            if qry.slot < slotStar.val then (PRF.evalIdealSlot qry.slot qry.input s).eval
            else if qry.slot = slotStar.val then
              PMF.pure (PRF.wordPrfEval family (nfLen n) kStar qry.input, s)
            else (PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
              qry.slot qry.input s).eval) := funext fun qry => funext fun s => by
        dsimp only [StateT.run]
        split_ifs
        · simp only [ProbOracleComp.run_sample]
        · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        · simp only [ProbOracleComp.run_sample]
      simp only [hL, hR]
      exact hfst
  have hideal :
      ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (PRF.prfExperiment
          (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatChalBindPrfDist (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck (numKeys n))) true)) =
      ProbComp.eval (PRF.prfExperiment (BitString.sampleList n)
        (PRF.wordPrfEval family (nfLen n))
        (PRF.multiKeyPrfReduction (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
          (Q n) (P.toTyped (validIhatDeriveWord cfg.maxShowsCap) nfLen Q n)) true) := by
    cases hQ : Q n with
    | zero =>
      simp only [ihatChalBindPrfDist, PRF.multiKeyPrfReduction, PRF.prfExperiment, ↓reduceIte,
        ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure, pmf_norm,
        PMF.bind_const]
    | succ q =>
      simp only [ihatChalBindPrfDist, PRF.multiKeyPrfReduction, PRF.prfExperiment, ↓reduceIte,
        ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, runWith_simulateState,
        pmf_norm]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun slotStar => ?_)
      let projPair
          (p : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)) ×
            List (List Bool × BitString (nfLen n))) :
          PRF.MultiKeyPrfState (List Bool) (IhatDeriveArg (List Bool)) (BitString (nfLen n)) ×
            List (IhatDeriveArg (List Bool) × BitString (nfLen n)) :=
        (projMultiKeyState p.1, p.2.map fun (w, y) => (ihatDeriveArgDecoder.decode w, y))
      let invPair
          (p : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)) ×
            List (List Bool × BitString (nfLen n))) : Prop :=
        invMultiKeyState cfg.maxShowsCap n p.1 ∧
        ∀ e ∈ p.2, validIhatDeriveWord cfg.maxShowsCap n e.1 = true
      have hbridge := eval_ihatChalBindPrfProgWord_toTyped_runWith_eq cfg nfLen numKeys Q dummyMsg A
        n
        (OW := fun qry (p : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)) ×
            List (List Bool × BitString (nfLen n))) =>
          if qry.slot < slotStar.val then
            (PRF.evalIdealSlot qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2)
          else if qry.slot = slotStar.val then
            (memoize (fun _ => ProbComp.uniform (BitString (nfLen n))) qry.input p.2).eval.map
              fun (y, c') => (y, p.1, c')
          else
            (PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
              qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2))
        (OT := fun qry (p : PRF.MultiKeyPrfState (List Bool) (IhatDeriveArg (List Bool))
            (BitString (nfLen n)) × List (IhatDeriveArg (List Bool) × BitString (nfLen n))) =>
          if qry.slot < slotStar.val then
            (PRF.evalIdealSlot qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2)
          else if qry.slot = slotStar.val then
            (memoize (fun _ => ProbComp.uniform (BitString (nfLen n))) qry.input p.2).eval.map
              fun (y, c') => (y, p.1, c')
          else
            (PRF.evalRealSlot (cfg.nfKeyGen n)
              (fun k a => BitString.ofList (nfLen n) (cfg.deriveNf n k a.ctxRed a.showIndex))
              qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2))
        projPair invPair (⟨[], []⟩, [])
        ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, (fun _ h => nomatch h)⟩
        (fun tid arg ⟨s, c⟩ _ hbelow ⟨hs, hc⟩ y ⟨s', c'⟩ hm => by
          split_ifs at hm
          · simp only [supp_norm] at hm
            obtain ⟨⟨y1, s1⟩, h1, hEq⟩ := hm
            rcases hEq with ⟨rfl, rfl, rfl⟩
            exact ⟨(evalIdealSlot_inv_and_map cfg.maxShowsCap n tid arg s hbelow hs).1 y1 s1 h1, hc⟩
          · simp only [memoize] at hm
            cases hlu : c.lookup (encIhatDeriveArg arg) with
            | some y0 =>
              rw [hlu] at hm
              simp only [ProbComp.eval_pure, pmf_norm, supp_norm] at hm
              obtain ⟨_, rfl, rfl⟩ := hm; exact ⟨hs, hc⟩
            | none =>
              rw [hlu] at hm
              simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, supp_norm] at hm
              obtain ⟨y0, _, hEq⟩ := hm
              rcases hEq with ⟨rfl, rfl, rfl⟩
              refine ⟨hs, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | hmem
              · exact (validIhatDeriveWord_enc_iff cfg.maxShowsCap n arg).mpr hbelow
              · exact hc e hmem
          · simp only [supp_norm] at hm
            obtain ⟨⟨y1, s1⟩, h1, hEq⟩ := hm
            rcases hEq with ⟨rfl, rfl, rfl⟩
            exact ⟨(evalRealSlot_inv_and_map cfg nfLen family n tid arg s hnfKeyGen hderive
              hbelow hs).1 y1 s1 h1, hc⟩)
        (fun tid arg ⟨s, c⟩ _ hbelow ⟨hs, hc⟩ => by
          split_ifs
          · have h2 := (evalIdealSlot_inv_and_map cfg.maxShowsCap n tid arg s hbelow hs).2
            rw [← h2, PMF.map_comp, PMF.map_comp]; rfl
          · simp only [projPair, memoize, lookup_map_decode cfg.maxShowsCap n c arg hc]
            cases c.lookup (encIhatDeriveArg arg) with
            | some y0 => simp only [ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq]
            | none =>
              simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Prod.map_apply, id_eq,
                List.map_cons, ihatDeriveArgDecoder.decode_enc]
          · have h2 := (evalRealSlot_inv_and_map cfg nfLen family n tid arg s hnfKeyGen hderive
              hbelow hs).2
            rw [← h2, PMF.map_comp, PMF.map_comp]; rfl)
      have hfst := (congrArg (PMF.map Prod.fst) hbridge).symm
      rw [hQ] at hfst
      simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.map_fst, id_eq,
        projPair, projMultiKeyState, List.map_nil] at hfst
      have hL : ∀ ck : List Bool,
          (fun (qry : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)))
              (state : PRF.MultiKeyPrfState (List Bool) (IhatDeriveArg (List Bool))
                  (BitString (nfLen n)) ×
                List (IhatDeriveArg (List Bool) × BitString (nfLen n))) =>
            PMF.map (fun x => (x.1.1, x.1.2, x.2))
              (ProbOracleComp.runWith
                (fun q s => (memoize (fun _ => ProbComp.uniform (BitString (nfLen n))) q s).eval)
                (StateT.run (fun st =>
                  if qry.slot < slotStar.val then
                    ProbOracleComp.sample (PRF.evalIdealSlot qry.slot qry.input st)
                  else if qry.slot = slotStar.val then do
                    let y ← ProbOracleComp.query qry.input
                    pure (y, st)
                  else ProbOracleComp.sample
                    (PRF.evalRealSlot (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
                      (cfg.toFixedNfTyped nfLen n ck).deriveEval qry.slot qry.input st)) state.1)
                state.2)) =
          (fun qry (p : PRF.MultiKeyPrfState (List Bool) (IhatDeriveArg (List Bool))
              (BitString (nfLen n)) × List (IhatDeriveArg (List Bool) × BitString (nfLen n))) =>
            if qry.slot < slotStar.val then
              (PRF.evalIdealSlot qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2)
            else if qry.slot = slotStar.val then
              (memoize (fun _ => ProbComp.uniform (BitString (nfLen n))) qry.input p.2).eval.map
                fun (y, c') => (y, p.1, c')
            else
              (PRF.evalRealSlot (cfg.nfKeyGen n)
                (fun k a => BitString.ofList (nfLen n) (cfg.deriveNf n k a.ctxRed a.showIndex))
                qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2)) :=
        fun ck => funext fun qry => funext fun ⟨s, c⟩ => by
          dsimp only [StateT.run]
          split_ifs
          · simp only [ProbOracleComp.runWith_sample, pmf_norm]
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, pmf_norm]; rfl
          · simp only [ProbOracleComp.runWith_sample, pmf_norm]; rfl
      have hR :
          (fun (qry : PRF.MultiKeyPrfQuery (List Bool))
              (state : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)) ×
                List (List Bool × BitString (nfLen n))) =>
            PMF.map (fun x => (x.1.1, x.1.2, x.2))
              (ProbOracleComp.runWith
                (fun q s => (@memoize (List Bool) (BitString (nfLen n)) ProbComp _
                  instBEqOfDecidableEq
                  (fun _ => ProbComp.uniform (BitString (nfLen n))) q s).eval)
                (StateT.run (fun st =>
                  if qry.slot < slotStar.val then
                    ProbOracleComp.sample (PRF.evalIdealSlot qry.slot qry.input st)
                  else if qry.slot = slotStar.val then do
                    let y ← ProbOracleComp.query qry.input
                    pure (y, st)
                  else ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
                    (PRF.wordPrfEval family (nfLen n)) qry.slot qry.input st)) state.1)
                state.2)) =
          (fun qry (p : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)) ×
              List (List Bool × BitString (nfLen n))) =>
            if qry.slot < slotStar.val then
              (PRF.evalIdealSlot qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2)
            else if qry.slot = slotStar.val then
              (memoize (fun _ => ProbComp.uniform (BitString (nfLen n))) qry.input p.2).eval.map
                fun (y, c') => (y, p.1, c')
            else
              (PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
                qry.slot qry.input p.1).eval.map fun (y, s1) => (y, s1, p.2)) :=
        funext fun qry => funext fun ⟨s, c⟩ => by
          dsimp only [StateT.run]
          split_ifs
          · simp only [ProbOracleComp.runWith_sample, pmf_norm]
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, pmf_norm, memoize, lookup_decEq_eq_listBEq]; rfl
          · simp only [ProbOracleComp.runWith_sample, pmf_norm]
      simp only [hL]
      exact hfst.trans
        (congrArg (PMF.map Prod.fst) (congrArg (ProbOracleComp.runWith · _ _) hR)).symm
  simpa only [ihatChalBindPrfDistWord, PRF.prfAdvantage, Experiment.advantage, hreal, hideal]
    using hbase

end Cslib.Crypto.AnonymousToken.MintPresent
