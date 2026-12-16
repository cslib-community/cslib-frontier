/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHidingPolyTime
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
# Certified Word-Level Commitment-Hiding Reduction for `IHAT-ChalBind`

Certifies Reduction 2 (`ihatChalBindHideDist` → `ihatChalBindHideDistWord`) of
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`:
a uniform strict-PPT two-stage commitment-hiding adversary constructed directly via
`Commitment.slotHidingReductionWord` from `MultiHidingPolyTime.lean` over `wordCommitOf cfg.com`
and `ihatChalBindHideProgWord`, with an exact dyadic-scaled advantage equality against
`ck`-averaged `ihatChalBindHideDist`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.wordCommitOf`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindHideHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindHideProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindHideDistWord`: certified word-level
  adaptive commitment-hiding program and single-slot reduction realizing `ihatChalBindHideDist`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_wordCommitOf`,
  `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatCom_length_bound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatChalBindHideProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isQueryBounded_ihatChalBindHideProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_ihatChalBindHideDistWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_multiCommitWordGame_ihatChalBindHideProgWord_eq`,
  `eval_multiCommitWordGame_ihatChalBindHideProgWord_true_eq_fixed`,
  `Cslib.Crypto.AnonymousToken.MintPresent.advantage_hidingGame_ihatChalBindHideDistWord_eq`:
  PPT certificates, exact `PMF` law equalities, and exact dyadic-scaled hiding-advantage equality
  for `ihatChalBindHideDistWord`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability (WordOpeningCommitment)
open scoped BigOperators ENNReal NNReal Encryption

/-! ### 2. Word-level commitment adapter and Reduction 2 (`ihatChalBindHideDistWord`) -/

/-- Uniform strict-PPT commitment sampler matching `Com.toCommitmentScheme` on encoded keys
`ckWord = encProd encUnary encBits (k.1, k.2)` by recovering `k.1 = (undelimit ckWord).length` and
`k.2 = dropDelimited ckWord`. -/
@[expose] def wordCommitOf (Com : WordOpeningCommitment) (_n : ℕ) (ckWord m : List Bool) :
    ProbComp (List Bool × List Bool) :=
  let n' := (undelimit ckWord).length
  let ck := dropDelimited ckWord
  (fun r => (Com.eval n' ck m r, r)) <$> Com.openSample n'

/-- `wordCommitOf Com` is uniform strict PPT on `Commitment.encWordCommitInput`. -/
@[program_certificate]
theorem isPPTOn_wordCommitOf (Com : WordOpeningCommitment) :
    IsPPTOn Commitment.encWordCommitInput (encProd encBits encBits)
      (fun p => wordCommitOf Com p.1 p.2.1 p.2.2) := by
  have hn' : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (undelimit p.2.1).length)
      Commitment.encWordCommitInput encUnary := by
    dsimp only [Commitment.encWordCommitInput]
    realize_ppt
  have hopen : IsPPTOn Commitment.encWordCommitInput encBits
      (fun p => Com.openSample (undelimit p.2.1).length) :=
    Com.openSample_ppt.preprocess hn'
  dsimp only [wordCommitOf]
  realize_ppt

/-- `wordCommitOf Com` matches `Com.toCommitmentScheme.commitDist` identically on every key
`k : ℕ × List Bool` and message `m : List Bool`. -/
theorem eval_wordCommitOf_eq (Com : WordOpeningCommitment) (n : ℕ) (k : ℕ × List Bool)
    (m : List Bool) :
    ProbComp.eval (wordCommitOf Com n (Com.toCommitmentScheme.encodeKey k) m) =
      Com.toCommitmentScheme.commitDist n k m := by
  simp only [wordCommitOf, WordOpeningCommitment.toCommitmentScheme, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, encUnary_apply, List.length_replicate,
    encBits_apply, ProbComp.eval_map]

/-- Extract a monotone unary polynomial-time commitment-output length bound `comBound` for
`Com.eval n ck m r` across all supported openings `r ← Com.openSample n`. -/
theorem exists_ihatCom_length_bound (Com : WordOpeningCommitment) :
    ∃ comBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      (∀ n L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂) ∧
      (∀ n ck m, ∀ r ∈ (ProbComp.eval (Com.openSample n)).support,
        (Com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) := by
  obtain ⟨cO, dO, hO⟩ := Com.openSample_ppt.length_le
  obtain ⟨cE, dE, hE⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  let comBound (n L : ℕ) : ℕ := cE * (2 * n + 2 * L + cO * (n + 1) ^ dO + 5) ^ dE
  have hpoly : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    dsimp only [comBound]; realize_ppt
  refine ⟨comBound, hpoly, fun n L₁ L₂ hL =>
      Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE),
    fun n ck m r hr => ?_⟩
  have hr' : r.length ≤ cO * (n + 1) ^ dO := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hO n r hr
  have hev := hE (n, ck, m, r)
  simp only [Unlinkability.encSecWordTriple, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply] at hev
  exact hev.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE))

/-- Open stateful `IHAT-ChalBind` handler for `ihatChalBindHideProgWord`, querying the external
left-or-right commitment oracle with `(encIhatComMsg ⟨nfKey, ctxIss⟩, encIhatComMsg dummyMsg)` on
every `.clientIssue` call and using `issueSys.simulate` / `redeemSys.simulate` locally. -/
@[expose] def ihatChalBindHideHandlerWord (cfg : WordIhatConfig)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (comBound : ℕ → ℕ → ℕ)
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
      let nfKey ← ProbOracleComp.sample (cfg.nfKeyGen n)
      let m0 := encIhatComMsg ⟨nfKey, ctxIss⟩
      let m1 := encIhatComMsg (dummyMsg n)
      let c ← List.take (comBound n (ck.length + m0.length + m1.length)) <$>
        ProbOracleComp.query ((), encProd encBits encBits (m0, m1))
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
          let tok : IhatSimToken wordIhatCarriers := ⟨0, kp.1, ctxIss, nfKey, c, σ⟩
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
          let nf := cfg.deriveNf n ht.nfKey ctxRed showIndex
          let stmt := IhatRedeemStmt.ofParams params nf
          let pf ← ProbOracleComp.sample (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))
          pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
            { st with
              honestNullifiers := nf :: st.honestNullifiers
              logged := ⟨nf, params⟩ :: st.logged })

/-- Word-level adaptive multi-commitment hiding program realizing `ihatChalBindHideProg`. Receives
`ckWord = encProd encUnary encBits (n, ck)` and extracts `ck := dropDelimited ckWord`. -/
@[expose] def ihatChalBindHideProgWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (comBound : ℕ → ℕ → ℕ)
    (A : WordIhatChalBindAdversary) : Commitment.WordMultiCommitAdversary :=
  fun n ckWord => do
    let ck := dropDelimited ckWord
    let keys ← ProbOracleComp.sample (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))
    let pks := keys.map Prod.fst
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatChalBindHideHandlerWord cfg dummyMsg comBound n ck keys))
      (A n (encProd encBits (encList encBits) (ck, pks)))).run ⟨[], [], []⟩
    return ihatChalBindSimAcceptWord cfg n ck pks res.2 res.1

/-- Certified word-level strict-PPT single-slot commitment-hiding adversary realizing
`ihatChalBindHideDist` directly via `Commitment.slotHidingReductionWord` from
`MultiHidingPolyTime.lean`. -/
@[expose] noncomputable def ihatChalBindHideDistWord (cfg : WordIhatConfig) (Q : ℕ → ℕ)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    Encryption.WordAdversary :=
  Commitment.slotHidingReductionWord (wordCommitOf cfg.com) Q k Control machine c d

/-- `ihatChalBindHideDistWord` is a uniform strict-PPT `Encryption.WordAdversary`. -/
theorem isPPT_ihatChalBindHideDistWord (cfg : WordIhatConfig) {Q : ℕ → ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (k : ℕ) (Control : Type) [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    (ihatChalBindHideDistWord cfg Q k Control machine c d).IsPPT :=
  Commitment.isPPT_slotHidingReductionWord (isPPTOn_wordCommitOf cfg.com) hQ k Control machine c d

/-- `ihatChalBindHideProgWord` preserves any query budget of `A` on supported Anchor key tuples. -/
theorem isQueryBounded_ihatChalBindHideProgWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (comBound : ℕ → ℕ → ℕ)
    (A : WordIhatChalBindAdversary) (n Q : ℕ) (ck : List Bool)
    (hQ : ∀ keys ∈ (ProbComp.eval (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))).support,
      (A n (encProd encBits (encList encBits) (ck, keys.map Prod.fst))).IsQueryBounded Q) :
    (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A n
      (cfg.com.toCommitmentScheme.encodeKey (n, ck))).IsQueryBounded Q := by
  dsimp only [ihatChalBindHideProgWord, WordOpeningCommitment.toCommitmentScheme]
  rw [encProd_apply, dropDelimited_delimit_append, encBits_apply]
  refine isCostBounded_sample_bind_support fun keys hkeys => ?_
  have hstep : ∀ req st,
      (ihatChalBindHideHandlerWord cfg dummyMsg comBound n ck keys req st).IsQueryBounded 1 := by
    intro req st
    dsimp only [ihatChalBindHideHandlerWord]
    cases wordIhatChalBindQueryDecoder.decode req.2 with
    | issue anchor ireq ctxIss =>
      dsimp only
      split_ifs
      · exact .pure _ 1
      · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
      · exact .pure _ 1
    | clientIssue anchor ctxIss =>
      dsimp only
      split_ifs
      · refine (ProbOracleComp.isCostBounded_sample_bind fun nfKey => ?_)
        have hq1 : (List.take (comBound n (ck.length + (encIhatComMsg ⟨nfKey, ctxIss⟩).length +
              (encIhatComMsg (dummyMsg n)).length)) <$>
            (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), encProd encBits encBits
                (encIhatComMsg ⟨nfKey, ctxIss⟩, encIhatComMsg (dummyMsg n))))).IsQueryBounded 1 :=
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
        have hrest : ∀ c : List Bool,
            ((do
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
                  let tok : IhatSimToken wordIhatCarriers := ⟨0, kp.1, ctxIss, nfKey, c, σ⟩
                  pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
                    { st with tokens := st.tokens ++ [tok] }) :
              ProbOracleComp (fun _ : Unit × List Bool => List Bool)
                (List Bool × IhatChalBindSimState wordIhatCarriers))).IsQueryBounded 0 := fun c =>
          ProbOracleComp.isCostBounded_sample_bind fun pf => by
            split_ifs
            · exact .pure _ 0
            · exact ProbOracleComp.isCostBounded_sample_bind fun σ => by
                split_ifs <;> exact .pure _ 0
        simpa only [Nat.add_zero] using hq1.bind hrest
      · exact .pure _ 1
    | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
      dsimp only
      cases st.tokens[tid]? with
      | none => exact .pure _ 1
      | some ht =>
        dsimp only
        split_ifs
        · exact .pure _ 1
        · cases List.findLastMatchIdx? (fun pk =>
              cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
          | none => exact .pure _ 1
          | some _ =>
            exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (handler := ihatChalBindHideHandlerWord cfg dummyMsg comBound n ck keys)
    (cost := fun _ => 1) (cost' := fun _ => 1)
    (fun req st => hstep req st) (hQ keys hkeys) ⟨[], [], []⟩
  simpa only [Nat.add_zero] using hrun.bind fun _ => .pure _ 0

private def tokenAtHide (l : List (IhatSimToken wordIhatCarriers)) (i : ℕ) :
    Option (IhatSimToken wordIhatCarriers) := l[i]?

private def ltBinHide (a b : ℕ) : Bool := decide (a < b)

private theorem isOraclePPTOn_ihatChalBindHideHandlerWord (cfg : WordIhatConfig)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)} {comBound : ℕ → ℕ → ℕ}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hcomB : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
      encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
    IsOraclePPTOn (encHandlerCall callerEnc encUnit encIhatChalBindSimState)
      (encProd encBits encIhatChalBindSimState)
      (fun ⟨a, req, st⟩ =>
        ihatChalBindHideHandlerWord cfg dummyMsg comBound a.1.1 a.1.2 a.2 req st) := by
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
                let nfKey ← ProbOracleComp.sample (cfg.nfKeyGen n)
                let m0 := encIhatComMsg ⟨nfKey, ctxIss⟩
                let m1 := encIhatComMsg (dummyMsg n)
                let c ← List.take (comBound n (ck.length + m0.length + m1.length)) <$>
                  ProbOracleComp.query ((), encProd encBits encBits (m0, m1))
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
                    let tok : IhatSimToken wordIhatCarriers := ⟨0, kp.1, ctxIss, nfKey, c, σ⟩
                    pure (encSilentOption encIhatClientIssueReply (some ⟨tid, ⟨c, pf⟩, σ⟩),
                      { st with tokens := st.tokens ++ [tok] })
              else pure (encSilentOption encIhatClientIssueReply none, st))
            (fun v =>
              let tid := v.1; let anchors := v.2.1; let ctxRed := v.2.2.1
              let chal := v.2.2.2.1; let showIndex := v.2.2.2.2.1; let maxShows := v.2.2.2.2.2
              let n := x.1.1.1; let ck := x.1.1.2; let st := x.2.2
              match tokenAtHide st.tokens tid with
              | none => pure (encSilentOption encIhatRedeemRequest none, st)
              | some ht =>
                let params : IHAT.RedeemParams wordIhatTypes :=
                  ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                if !(IHAT.validAnchorSet anchors && withinCap (cfg.maxShowsCap n) maxShows &&
                    withinCap (cfg.maxAnchorsCap n) anchors.length &&
                    ltBinHide showIndex maxShows)
                then pure (encSilentOption encIhatRedeemRequest none, st)
                else
                  let tgt := cfg.tag n ck ht.c ht.ctxIss
                  match findLastSigIdx cfg tgt ht.sig anchors with
                  | none => pure (encSilentOption encIhatRedeemRequest none, st)
                  | some _ => do
                    let nf := cfg.deriveNf n ht.nfKey ctxRed showIndex
                    let stmt := IhatRedeemStmt.ofParams params nf
                    let pf ← ProbOracleComp.sample
                      (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))
                    pure (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                      { st with
                        honestNullifiers := nf :: st.honestNullifiers
                        logged := ⟨nf, params⟩ :: st.logged })))) := by
    have _ := cfg.nfKeyGen_ppt
    have _ := cfg.sig.sign_ppt
    have _ := cfg.issueSys.simulate_ppt
    have _ := cfg.redeemSys.simulate_ppt
    have _ := computableInPolyTime_findLastSigIdx cfg
    have htokBin : ComputableInPolyTime
        (fun p : List (IhatSimToken wordIhatCarriers) × ℕ => tokenAtHide p.1 p.2)
        (encProd (encList encIhatSimToken) encNat) (encSilentOption encIhatSimToken) :=
      ComputableInPolyTime.listGetElem?_binary encIhatSimToken
    have hltBin : ComputableInPolyTime (fun p : ℕ × ℕ => ltBinHide p.1 p.2)
        (encProd encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    realize_ppt
  refine hsum.congr fun ⟨a, req, st⟩ _ _ _ => congrArg (ProbOracleComp.runWith _ · _) ?_
  dsimp only [ihatChalBindHideHandlerWord, tokenAtHide, ltBinHide, findLastSigIdx]
  cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl

/-- `ihatChalBindHideProgWord` is a uniform strict oracle-PPT `WordMultiCommitAdversary`. -/
theorem isOraclePPT_ihatChalBindHideProgWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)} {comBound : ℕ → ℕ → ℕ}
    {A : WordIhatChalBindAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hcomB : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hcomBMono : ∀ n L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hA : IsOraclePPT encIhatChalBindOutput A) :
    IsOraclePPT encBool (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) := by
  let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
  obtain ⟨cA, dA, hA_qb⟩ := hA.on.query_bounds
  obtain ⟨cK, dK, hK_len⟩ := cfg.nfKeyGen_ppt.length_le
  obtain ⟨cDum, dDum, hDum_len⟩ := hdummy.polyBounded_length.exists_le
  obtain ⟨cCB, dCB, hCB_len⟩ := hcomB.polyBounded_length.exists_le
  obtain ⟨cTag, dTag, hTag_len⟩ := cfg.tag_polyTime.polyBounded_length.exists_le
  obtain ⟨cSig, dSig, hSig_len⟩ := cfg.sig.sign_ppt.length_le
  obtain ⟨cDer, dDer, hDer_len⟩ := cfg.deriveNf_polyTime.polyBounded_length.exists_le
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
  let nfCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cK * (L0 a + 1) ^ dK
  let dumCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cDum * (L0 a + 1) ^ dDum
  let qCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := cQ * (budget a + 1) ^ dQ
  let m0Cap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ := 2 * nfCap a + 1 + qCap a
  let cCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cCB * (2 * L0 a + 1 + (L0 a + m0Cap a + dumCap a) + 1) ^ dCB
  let tagCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cTag * (2 * L0 a + 1 + (2 * L0 a + 1 + (2 * cCap a + 1 + qCap a)) + 1) ^ dTag
  let sigCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    cSig * (2 * L0 a + 1 + tagCap a + 1) ^ dSig
  let tokCap (a : (ℕ × List Bool) × List (List Bool × List Bool)) : ℕ :=
    2 * L0 a + 2 * qCap a + 2 * nfCap a + 2 * cCap a + sigCap a + 16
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
    dsimp only [growth, nfOutCap, tokCap, sigCap, tagCap, cCap, m0Cap, qCap, dumCap, nfCap]
    growth_poly
  let inv (a : (ℕ × List Bool) × List (List Bool × List Bool)) (_ : ℕ)
      (st : IhatChalBindSimState wordIhatCarriers) : Prop :=
    ∀ ht ∈ st.tokens, (encIhatSimToken ht).length ≤ tokCap a
  have hrun := hA.on.run_interpret_preprocess_open_of_budget
    (input := callerEnc) (operationEncoding := encUnit)
    (stateEncoding := encIhatChalBindSimState)
    (handler := fun a req st =>
      ihatChalBindHideHandlerWord cfg dummyMsg comBound a.1.1 a.1.2 a.2 req st)
    (prepare := prep) (initial := fun _ => ⟨[], [], []⟩)
    (budget := budget) (growth := growth)
    hprep (isOraclePPTOn_ihatChalBindHideHandlerWord cfg hdummy hcomB)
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
      dsimp only [ihatChalBindHideHandlerWord] at hres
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
          obtain ⟨nfKey, hnfKey, c, hc, pf, _, hpost⟩ := hres
          have hnfSupp : nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support := by
            simpa only [ProbOracleComp.support_sample] using hnfKey
          have hnfLen : nfKey.length ≤ nfCap ((n, ck), keys) := by
            have h := hK_len n nfKey hnfSupp
            simp only [encUnary_apply, List.length_replicate, encBits_apply] at h
            exact h.trans (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (by omega) dK))
          have hm0Len : (encIhatComMsg ⟨nfKey, ctxIss⟩).length ≤ m0Cap ((n, ck), keys) := by
            dsimp only [m0Cap]; enc_len [encIhatComMsg_apply]
          have hm1Len : (encIhatComMsg (dummyMsg n)).length ≤ dumCap ((n, ck), keys) := by
            have h := hDum_len n
            simp only [encUnary_apply, List.length_replicate] at h
            exact h.trans (Nat.mul_le_mul_left cDum (Nat.pow_le_pow_left (by omega) dDum))
          have hcLen : c.length ≤ cCap ((n, ck), keys) := by
            obtain ⟨rawC, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hc
            have h1 := List.length_take_le
              (comBound n (ck.length + (encIhatComMsg ⟨nfKey, ctxIss⟩).length +
                (encIhatComMsg (dummyMsg n)).length)) rawC
            have h2 := hcomBMono n
              (ck.length + (encIhatComMsg ⟨nfKey, ctxIss⟩).length +
                (encIhatComMsg (dummyMsg n)).length)
              (L0 ((n, ck), keys) + m0Cap ((n, ck), keys) + dumCap ((n, ck), keys)) (by omega)
            have h3 := hCB_len (n, L0 ((n, ck), keys) + m0Cap ((n, ck), keys) +
              dumCap ((n, ck), keys))
            simp only [length_encProd, encUnary_apply, List.length_replicate] at h3
            exact (h1.trans h2).trans
              (h3.trans (Nat.mul_le_mul_left cCB (Nat.pow_le_pow_left (by omega) dCB)))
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
                ⟨0, (keys.getD anchor ([], [])).1, ctxIss, nfKey, c, σ⟩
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
          have hhtNfKey : ht.nfKey.length ≤ tokCap ((n, ck), keys) := by
            enc_len [encIhatSimToken_apply] at hhtLen
          split_ifs at hres
          · supp_cases hres; dsimp only; exact ⟨htoks, Nat.le_add_right _ _⟩
          · cases hidx : List.findLastMatchIdx?
              (fun pk => cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
            | none =>
              simp only [hidx] at hres; supp_cases hres; dsimp only
              exact ⟨htoks, Nat.le_add_right _ _⟩
            | some _ =>
              simp only [hidx] at hres; supp_cases hres
              have hnfLen : (cfg.deriveNf n ht.nfKey ctxRed showIndex).length ≤
                  nfOutCap ((n, ck), keys) := by
                have h := hDer_len (n, ht.nfKey, ctxRed, showIndex)
                simp only [length_encProd, encUnary_apply, List.length_replicate,
                  encBits_apply] at h
                exact h.trans (Nat.mul_le_mul_left cDer (Nat.pow_le_pow_left (by omega) dDer))
              dsimp only
              refine ⟨htoks, ?_⟩
              change (encIhatChalBindSimState { st with
                honestNullifiers := cfg.deriveNf n ht.nfKey ctxRed showIndex :: st.honestNullifiers
                logged := ⟨cfg.deriveNf n ht.nfKey ctxRed showIndex,
                  ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ :: st.logged }).length ≤ _
              rw [length_encIhatChalBindSimState_cons_redeem]
              have hentry : (encIhatChalBindEntry ⟨cfg.deriveNf n ht.nfKey ctxRed showIndex,
                  ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩).length ≤
                  2 * nfOutCap ((n, ck), keys) + 2 * tokCap ((n, ck), keys) +
                    8 * qCap ((n, ck), keys) + 20 := by
                enc_len [encIhatChalBindEntry_apply, encIhatRedeemParams_apply]
              dsimp only [growth]; omega)
  have hrun' : IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encList (encProd encBits encBits)))
      (encProd encIhatChalBindOutput encIhatChalBindSimState)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (ihatChalBindHideHandlerWord cfg dummyMsg comBound a.1.1 (dropDelimited a.1.2) a.2))
        (A a.1.1 (encProd encBits (encList encBits)
          (dropDelimited a.1.2, a.2.map Prod.fst)))).run ⟨[], [], []⟩) :=
    hrun.preprocess (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _) |>.prod
      (ComputableInPolyTime.dropDelimited.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      (ComputableInPolyTime.snd _ _))
  have _ := cfg.sig.keyGen_ppt
  rw [IsOraclePPT]
  realize_ppt [ihatChalBindHideProgWord]

/-! ### 3. Exact `PMF` law and dyadic hiding-advantage equalities for Reduction 2 -/

private lemma eval_ihatChalBindHideProgWord_runWith_eq {σ : Type} (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (comBound : ℕ → ℕ → ℕ) (A : WordIhatChalBindAdversary) (n : ℕ) (ck : List Bool)
    (O : List Bool × List Bool → StateT σ PMF (List Bool)) (s₀ : σ)
    (hOlen : ∀ m0 m1 s c s', (c, s') ∈ (O (m0, m1) s).support →
      c.length ≤ comBound n (ck.length + m0.length + m1.length)) :
    ProbOracleComp.runWith (fun req : Unit × List Bool => O (undelimit req.2, dropDelimited req.2))
        (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) s₀ =
      ProbOracleComp.runWith
        (fun p : MessagePair (IhatComMsg (List Bool) (List Bool)) =>
          O (encIhatComMsg p.msg₀, encIhatComMsg p.msg₁))
        (ihatChalBindHideProg (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
          (A.toTyped n ck (numKeys n))) s₀ := by
  simp only [ihatChalBindHideProgWord, ihatChalBindHideProg, WordIhatChalBindAdversary.toTyped,
    WordOpeningCommitment.toCommitmentScheme, encProd_apply, dropDelimited_delimit_append,
    encBits_apply, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_run_interpret, runWith_simulateState, pmf_norm]
  rw [← OracleComp.map_ofFn_replicateFin]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun keys => ?_)
  have hkeysMap : (List.ofFn keys).map Prod.fst = List.ofFn (fun k => (keys k).1) := by
    rw [List.map_ofFn]; rfl
  rw [hkeysMap]
  have hstep : ∀ req (p : IhatChalBindSimState wordIhatCarriers × σ),
      (ProbOracleComp.runWith (fun r s => O (undelimit r.2, dropDelimited r.2) s)
        (ihatChalBindHideHandlerWord cfg dummyMsg comBound n ck (List.ofFn keys) req p.1) p.2).map
        (fun ((rep, st'), s') => (rep, st', s')) =
      ProbOracleComp.runWith
        (fun q (s : IhatChalBindSimState wordIhatCarriers × σ) =>
          (ProbOracleComp.runWith
            (fun mp t => O (encIhatComMsg mp.msg₀, encIhatComMsg mp.msg₁) t)
            (ihatChalBindSimStep
              (m := ProbOracleComp
                (fun _ : MessagePair (IhatComMsg (List Bool) (List Bool)) => List Bool))
              (cfg.toTyped n ck) keys ProbOracleComp.sample
              (ProbOracleComp.sample (cfg.toTyped n ck).nfKeyGen)
              (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
              (fun _ s =>
                some <$> ProbOracleComp.sample ((cfg.toTyped n ck).mint.issueProof.simProve s))
              (fun _ k arg => pure ((cfg.toTyped n ck).deriveEval k arg))
              (fun _ s _ =>
                some <$> ProbOracleComp.sample ((cfg.toTyped n ck).redeemSys.simProve s))
              q s.1) s.2).map fun ((rep, st'), s') => (rep, st', s'))
        (match wordIhatChalBindQueryDecoder.decode req.2 with
        | .issue anchor ireq ctxIss =>
          if h : anchor < numKeys n then
            encSilentOption encBits <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
          else pure (encSilentOption encBits none)
        | .clientIssue anchor ctxIss =>
          if h : anchor < numKeys n then
            encSilentOption encIhatClientIssueReply <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
          else pure (encSilentOption encIhatClientIssueReply none)
        | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
          encSilentOption encIhatRedeemRequest <$>
            ProbOracleComp.query
              (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) p := by
    intro req ⟨st, s⟩
    cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
    | issue anchor ireq ctxIss =>
      have hlen : (List.ofFn keys).length = numKeys n := List.length_ofFn
      by_cases hlt : anchor < numKeys n
      · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
          simp [List.getD, hlt]
        simp only [ihatChalBindHideHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte, hgetD,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ihatChalBindSimStep,
          WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
          WordSignatureScheme.toScheme]
        by_cases hv : cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
      · simp only [ihatChalBindHideHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          ProbOracleComp.runWith_pure, pmf_norm]
    | clientIssue anchor ctxIss =>
      have hlen : (List.ofFn keys).length = numKeys n := List.length_ofFn
      by_cases hlt : anchor < numKeys n
      · have hgetD : (List.ofFn keys).getD anchor ([], []) = keys ⟨anchor, hlt⟩ := by
          simp [List.getD, hlt]
        simp only [ihatChalBindHideHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte, hgetD,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, WordIhatConfig.toTyped,
          WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme,
          encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append, encBits_apply,
          pmf_norm, Prod.map_apply, id_eq]
        refine congrArg _ (funext fun nfKey => ?_)
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c, s'⟩ hc => ?_
        have htake := List.take_of_length_le (hOlen _ _ s c s' hc)
        simp only [Prod.map_apply, id_eq, htake]
        refine congrArg _ (funext fun pf => ?_)
        by_cases hv : cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, c⟩) pf = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
          refine congrArg _ (funext fun σ => ?_)
          by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1 (cfg.tag n ck c ctxIss) σ = true
          · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_pure, pmf_norm]
          · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte,
              ProbOracleComp.runWith_pure, pmf_norm]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte,
            ProbOracleComp.runWith_pure, pmf_norm]
      · simp only [ihatChalBindHideHandlerWord, hq, hlen, hlt, ↓reduceIte, ↓reduceDIte,
          ProbOracleComp.runWith_pure, pmf_norm]
    | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
      cases htok : st.tokens[tid]? with
      | none =>
        simp only [ihatChalBindHideHandlerWord, hq, htok, ProbOracleComp.runWith_map,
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
          simp only [ihatChalBindHideHandlerWord, hq, htok, hguard, hg', Bool.not_false,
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
            simp only [ihatChalBindHideHandlerWord, hq, htok, hguard, hg', Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ihatChalBindSimStep, WordIhatConfig.toTyped,
              IhatConfig.withinCaps, WordSignatureScheme.toScheme,
              ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq]
          | some _ =>
            simp only [ihatChalBindHideHandlerWord, hq, htok, hguard, hg', Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ihatChalBindSimStep, WordIhatConfig.toTyped,
              IhatConfig.withinCaps, WordSignatureScheme.toScheme, IhatConfig.deriveEval,
              WordPresentationSystem.toPresentationSystem, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm,
              Prod.map_apply, id_eq]
  have hsim :
      ProbOracleComp.runWith
        (fun req (p : IhatChalBindSimState wordIhatCarriers × σ) =>
          (ProbOracleComp.runWith (fun r s => O (undelimit r.2, dropDelimited r.2) s)
            (ihatChalBindHideHandlerWord cfg dummyMsg comBound n ck (List.ofFn keys) req p.1)
            p.2).map fun ((rep, st'), s') => (rep, st', s'))
        (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
        ((⟨[], [], []⟩ : IhatChalBindSimState wordIhatCarriers), s₀) =
      ProbOracleComp.runWith
        (fun req (p : IhatChalBindSimState wordIhatCarriers × σ) =>
          ProbOracleComp.runWith
            (fun q (s : IhatChalBindSimState wordIhatCarriers × σ) =>
              (ProbOracleComp.runWith
                (fun mp t => O (encIhatComMsg mp.msg₀, encIhatComMsg mp.msg₁) t)
                (ihatChalBindSimStep (m := ProbOracleComp
                    (fun _ : MessagePair (IhatComMsg (List Bool) (List Bool)) => List Bool))
                  (cfg.toTyped n ck) keys ProbOracleComp.sample
                  (ProbOracleComp.sample (cfg.toTyped n ck).nfKeyGen)
                  (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
                  (fun _ s => some <$>
                    ProbOracleComp.sample ((cfg.toTyped n ck).mint.issueProof.simProve s))
                  (fun _ k arg => pure ((cfg.toTyped n ck).deriveEval k arg))
                  (fun _ s _ => some <$>
                    ProbOracleComp.sample ((cfg.toTyped n ck).redeemSys.simProve s))
                  q s.1) s.2).map fun ((rep, st'), s') => (rep, st', s'))
            (match wordIhatChalBindQueryDecoder.decode req.2 with
            | .issue anchor ireq ctxIss =>
              if h : anchor < numKeys n then
                encSilentOption encBits <$>
                  ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
              else pure (encSilentOption encBits none)
            | .clientIssue anchor ctxIss =>
              if h : anchor < numKeys n then
                encSilentOption encIhatClientIssueReply <$>
                  ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
              else pure (encSilentOption encIhatClientIssueReply none)
            | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
              encSilentOption encIhatRedeemRequest <$>
                ProbOracleComp.query
                  (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) p)
        (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
        ((⟨[], [], []⟩ : IhatChalBindSimState wordIhatCarriers), s₀) := by
    have hmap := ProbOracleComp.runWith_map_state
      (fun req (p : IhatChalBindSimState wordIhatCarriers × σ) =>
        (ProbOracleComp.runWith (fun r s => O (undelimit r.2, dropDelimited r.2) s)
          (ihatChalBindHideHandlerWord cfg dummyMsg comBound n ck (List.ofFn keys) req p.1)
          p.2).map fun ((rep, st'), s') => (rep, st', s'))
      _ id
      (fun req p => by
        rw [show (fun x : List Bool × IhatChalBindSimState wordIhatCarriers × σ =>
            (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl, PMF.map_id]
        exact hstep req p)
      (A n (encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1)))
      ((⟨[], [], []⟩ : IhatChalBindSimState wordIhatCarriers), s₀)
    simpa only [id_eq, show (fun x : IHAT.ChalBindOutput wordIhatTypes ×
        IhatChalBindSimState wordIhatCarriers × σ => (x.1, x.2)) = id from
      funext fun ⟨_, _⟩ => rfl, PMF.map_id] using hmap
  dsimp only [StateT.run]
  rw [show delimit ck ++ (encList encBits) (List.ofFn fun k => (keys k).1) =
      encProd encBits (encList encBits) (ck, List.ofFn fun k => (keys k).1) from rfl]
  have h1 := congrArg (PMF.bind · fun x =>
      PMF.pure (ihatChalBindSimAcceptWord cfg n ck (List.ofFn fun k => (keys k).1) x.2.1 x.1,
        x.2.2)) hsim
  have hacc : (fun x : IHAT.ChalBindOutput wordIhatTypes × IhatChalBindSimState wordIhatCarriers ×
        σ =>
      PMF.pure (ihatChalBindSimAcceptWord cfg n ck (List.ofFn fun k => (keys k).1) x.2.1 x.1,
        x.2.2)) =
      (fun x =>
        PMF.pure (ihatChalBindSimAccept (cfg.toTyped n ck) (fun k => (keys k).1) x.2.1 x.1,
          x.2.2)) :=
    funext fun ⟨out, st, s'⟩ => by simp only [ihatChalBindSimAcceptWord_eq_toTyped]
  refine (congrArg (PMF.bind · _) (congrArg (ProbOracleComp.runWith · _ _)
      (funext fun req => funext fun p =>
        congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)))).trans
    (h1.trans ((congrArg (PMF.bind _ ·) hacc).trans
      (congrArg (PMF.bind · _) (congrArg (ProbOracleComp.runWith · _ _) ?_))))
  funext req state
  refine congrArg₂ (fun f p => ProbOracleComp.runWith f p state) ?_ ?_
  · exact funext fun q => funext fun s => congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  · cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl

/-- Exact `PMF` law equality equating `Commitment.multiCommitWordGame` on
`ihatChalBindHideProgWord` with `ck`-averaged `Commitment.multiCommitExperiment` on
`ihatChalBindHideProg` at `cfg.toTyped n ck` for both worlds `b : Bool`. -/
theorem eval_multiCommitWordGame_ihatChalBindHideProgWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (comBound : ℕ → ℕ → ℕ) (A : WordIhatChalBindAdversary) (b : Bool) (n : ℕ)
    (hcomBMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m, ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (fun m => (m, ·) <$> cfg.com.keyGen m) (wordCommitOf cfg.com)
        (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) b n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (Commitment.multiCommitExperiment
          (cfg.toTyped n ck).mint.com.toCommitmentScheme
          (fun _ => ihatChalBindHideProg (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
            (A.toTyped n ck (numKeys n))) b) := by
  simp only [Commitment.multiCommitWordGame, Commitment.multiCommitExperiment,
    BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def, ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg _ (funext fun ck => ?_)
  rw [eval_run_eq_runWith_unit, eval_run_eq_runWith_unit]
  refine congrArg (PMF.map Prod.fst) ?_
  have h := eval_ihatChalBindHideProgWord_runWith_eq cfg numKeys dummyMsg comBound A n ck
    (σ := Unit)
    (fun (m0, m1) () =>
      (ProbComp.eval (cfg.com.openSample n)).map fun r =>
        (cfg.com.eval n ck (if b then m1 else m0) r, ()))
    ()
    (fun m0 m1 () c () hc => by
      supp_cases hc with ⟨r, hr, rfl⟩
      cases b with
      | false => exact (hcomB ck m0 r hr).trans (hcomBMono _ _ (by omega))
      | true => exact (hcomB ck m1 r hr).trans (hcomBMono _ _ (by omega)))
  convert h using 2
  · funext ⟨_, w⟩ ()
    simp only [wordCommitOf, WordOpeningCommitment.toCommitmentScheme, encProd_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, encUnary_apply,
      List.length_replicate, encBits_apply, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  · funext p ()
    simp only [WordIhatConfig.toTyped, ihatBlindComOfWord, blindComOfWord, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, MessagePair.select]
    cases b <;> rfl

private lemma ihatChalBindHide_fixed_step (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) {N : ℕ}
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (n : ℕ) (ck : List Bool)
    (keys : Fin N → List Bool × List Bool)
    (hderiveLen : ∀ k ∈ (ProbComp.eval (cfg.nfKeyGen n)).support, ∀ ctxRed showIndex,
      belowCap (cfg.maxShowsCap n) showIndex →
        (cfg.deriveNf n k ctxRed showIndex).length = nfLen n)
    (req : Unit × List Bool)
    (st : IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))))
    (hst : ∀ ht ∈ st.tokens, ht.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support) :
    let cfgW := cfg.toTyped n ck
    let cfgF := cfg.toFixedNfTyped nfLen n ck
    let oF (req : Unit × List Bool)
        (st : IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n)))) :=
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((ihatChalBindSimStep
          (m := ProbOracleComp
            (fun _ : MessagePair (IhatComMsg (List Bool) (List Bool)) => List Bool))
          cfgF keys ProbOracleComp.sample
          (ProbOracleComp.sample cfgF.nfKeyGen)
          (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
          (fun _ s => some <$> ProbOracleComp.sample (cfgF.mint.issueProof.simProve s))
          (fun _ k arg => pure (cfgF.deriveEval k arg))
          (fun _ s _ => some <$> ProbOracleComp.sample (cfgF.redeemSys.simProve s)) q s).run
            fun p => (fun r => cfgF.mint.com.eval p.msg₁ r) <$> cfgF.mint.com.openSample))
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
              (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) st
    let oW (req : Unit × List Bool) (st : IhatChalBindSimState wordIhatCarriers) :=
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((ihatChalBindSimStep
          (m := ProbOracleComp
            (fun _ : MessagePair (IhatComMsg (List Bool) (List Bool)) => List Bool))
          cfgW keys ProbOracleComp.sample
          (ProbOracleComp.sample cfgW.nfKeyGen)
          (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
          (fun _ s => some <$> ProbOracleComp.sample (cfgW.mint.issueProof.simProve s))
          (fun _ k arg => pure (cfgW.deriveEval k arg))
          (fun _ s _ => some <$> ProbOracleComp.sample (cfgW.redeemSys.simProve s)) q s).run
            fun p => (fun r => cfgW.mint.com.eval p.msg₁ r) <$> cfgW.mint.com.openSample))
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
              (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) st
    (∀ a st', (a, st') ∈ (oF req st).support →
      ∀ ht ∈ st'.tokens, ht.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support) ∧
    (oF req st).map (fun (a, s') => (a, liftSimState s')) = oW req (liftSimState st) := by
  intro cfgW cfgF oF oW
  cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
  | issue anchor ireq ctxIss =>
    by_cases hlt : anchor < N
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · simp only [oF, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep] at hm
        split_ifs at hm
        · simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq, supp_norm] at hm
          obtain ⟨_, rfl⟩ := hm; exact hst
        · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
            pmf_norm, Prod.map_apply, id_eq, supp_norm] at hm
          obtain ⟨_, _, _, rfl⟩ := hm; exact hst
      · simp only [oF, oW, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, cfgF, cfgW,
          WordIhatConfig.toFixedNfTyped, WordIhatConfig.toTyped,
          WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme]
        by_cases hv :
            cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, ireq.c⟩) ireq.proof = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
            ProbOracleComp.run_sample, ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure,
            pmf_norm, Prod.map_apply, id_eq]
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · simp only [oF, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl⟩ := hm; exact hst
      · simp only [oF, oW, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_pure, pmf_norm]
  | clientIssue anchor ctxIss =>
    by_cases hlt : anchor < N
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · simp only [oF, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, cfgF, WordIhatConfig.toFixedNfTyped,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
          ProbOracleComp.run_query, pmf_norm, PMF.mem_support_bind_iff] at hm
        obtain ⟨nfKey, hnfKey, r, _, pf, _, h1⟩ := hm
        split_ifs at h1
        · simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq, supp_norm] at h1
          obtain ⟨_, rfl⟩ := h1; exact hst
        · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm,
            PMF.mem_support_bind_iff] at h1
          obtain ⟨σ, _, h2⟩ := h1
          split_ifs at h2
          · simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq, supp_norm] at h2
            obtain ⟨_, rfl⟩ := h2; exact hst
          · simp only [ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq, supp_norm] at h2
            obtain ⟨_, rfl⟩ := h2
            intro ht hht
            rcases List.mem_append.mp hht with h1 | h2
            · exact hst ht h1
            · obtain rfl := List.mem_singleton.mp h2; exact hnfKey
      · simp only [oF, oW, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatChalBindSimStep, cfgF, cfgW,
          WordIhatConfig.toFixedNfTyped, WordIhatConfig.toTyped,
          WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
          ProbOracleComp.run_query, pmf_norm]
        refine congrArg _ (funext fun nfKey => congrArg _ (funext fun r =>
          congrArg _ (funext fun pf => ?_)))
        by_cases hv : cfg.issueSys.verify n ck
            (encIhatIssueStmt ⟨ctxIss, (ihatBlindComOfWord cfg.com n ck).eval (dummyMsg n) r⟩)
            pf = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
            ProbOracleComp.run_sample, pmf_norm]
          refine congrArg _ (funext fun σ => ?_)
          by_cases hsv : cfg.sig.verify (keys ⟨anchor, hlt⟩).1
              (cfg.tag n ck ((ihatBlindComOfWord cfg.com n ck).eval (dummyMsg n) r) ctxIss)
              σ = true
          · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
              pmf_norm, Prod.map_apply, id_eq, Option.map_some, liftSimState, liftClientIssueReply,
              liftSimToken, List.length_map, List.map_append, List.map_singleton]
          · simp only [Bool.eq_false_iff.mpr hsv, Bool.not_false, ↓reduceIte,
              ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq, Option.map_none]
        · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure,
            pmf_norm, Prod.map_apply, id_eq, Option.map_none]
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · simp only [oF, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_pure, pmf_norm, supp_norm] at hm
        obtain ⟨_, rfl⟩ := hm; exact hst
      · simp only [oF, oW, hq, hlt, ↓reduceDIte, ProbOracleComp.runWith_pure, pmf_norm]
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    cases htok : st.tokens[tid]? with
    | none =>
      refine ⟨fun a st' hm => ?_, ?_⟩
      · simp only [oF, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ihatChalBindSimStep, htok, ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq,
          supp_norm] at hm
        obtain ⟨_, rfl⟩ := hm; exact hst
      · simp only [oF, oW, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ihatChalBindSimStep, liftSimState, List.getElem?_map, htok, Option.map_none,
          ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | some ht =>
      have hnfKey := hst ht (List.mem_of_getElem? htok)
      cases hguard : (IHAT.validAnchorSet anchors &&
          (withinCap (cfg.maxShowsCap n) maxShows &&
            withinCap (cfg.maxAnchorsCap n) anchors.length) &&
          decide (showIndex < maxShows)) with
      | false =>
        refine ⟨fun a st' hm => ?_, ?_⟩
        · simp only [oF, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ihatChalBindSimStep, htok, cfgF, WordIhatConfig.toFixedNfTyped, IhatConfig.withinCaps,
            hguard, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, Prod.map_apply,
            id_eq, supp_norm] at hm
          obtain ⟨_, rfl⟩ := hm; exact hst
        · simp only [oF, oW, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ihatChalBindSimStep, liftSimState, List.getElem?_map, htok, Option.map_some,
            Option.map_none, liftSimToken, cfgF, cfgW, WordIhatConfig.toFixedNfTyped,
            WordIhatConfig.toTyped, IhatConfig.withinCaps, hguard, Bool.not_false, ↓reduceIte,
            ProbOracleComp.run_pure, pmf_norm, Prod.map_apply, id_eq]
      | true =>
        have hbelow : belowCap (cfg.maxShowsCap n) showIndex := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
          cases hcap : cfg.maxShowsCap n with
          | none => trivial
          | some m =>
            exact Nat.lt_of_lt_of_le hguard.2
              (of_decide_eq_true (by simpa only [hcap, withinCap] using hguard.1.2.1))
        have hof : List.ofFn (BitString.ofList (nfLen n)
            (cfg.deriveNf n ht.nfKey ctxRed showIndex)) =
            cfg.deriveNf n ht.nfKey ctxRed showIndex :=
          BitString.ofFn_ofList (hderiveLen ht.nfKey hnfKey ctxRed showIndex hbelow)
        cases hidx : List.findLastMatchIdx? (fun pk => cfg.sig.verify pk
            (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          refine ⟨fun a st' hm => ?_, ?_⟩
          · simp only [oF, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              ihatChalBindSimStep, htok, cfgF, WordIhatConfig.toFixedNfTyped,
              IhatConfig.withinCaps, WordSignatureScheme.toScheme, hguard, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.run_pure, pmf_norm,
              Prod.map_apply, id_eq, supp_norm] at hm
            obtain ⟨_, rfl⟩ := hm; exact hst
          · simp only [oF, oW, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              ihatChalBindSimStep, liftSimState, List.getElem?_map, htok, Option.map_some,
              Option.map_none, liftSimToken, cfgF, cfgW, WordIhatConfig.toFixedNfTyped,
              WordIhatConfig.toTyped, IhatConfig.withinCaps, WordSignatureScheme.toScheme, hguard,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.run_pure,
              pmf_norm, Prod.map_apply, id_eq]
        | some _ =>
          refine ⟨fun a st' hm => ?_, ?_⟩
          · simp only [oF, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              ihatChalBindSimStep, htok, cfgF, WordIhatConfig.toFixedNfTyped,
              IhatConfig.withinCaps, WordSignatureScheme.toScheme, hguard, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.run_bind,
              ProbOracleComp.run_pure, ProbOracleComp.run_map, ProbOracleComp.run_sample, pmf_norm,
              Prod.map_apply, id_eq, supp_norm] at hm
            obtain ⟨_, _, _, rfl⟩ := hm; exact hst
          · simp only [oF, oW, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              ihatChalBindSimStep, liftSimState, List.getElem?_map, htok, Option.map_some,
              liftSimToken, cfgF, cfgW, WordIhatConfig.toFixedNfTyped, WordIhatConfig.toTyped,
              IhatConfig.withinCaps, WordSignatureScheme.toScheme, IhatConfig.deriveEval,
              WordPresentationSystem.toPresentationSystem, IhatRedeemStmt.ofParams, hof,
              hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx,
              ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbOracleComp.run_map,
              ProbOracleComp.run_sample, pmf_norm, Prod.map_apply, id_eq, Option.map_some,
              liftRedeemParams, List.map_cons]

/-- Exact `PMF` law equality at `b = true` equating `Commitment.multiCommitWordGame` on
`ihatChalBindHideProgWord` with `ck`-averaged `Commitment.multiCommitExperiment` on
`ihatChalBindHideProg` at `cfg.toFixedNfTyped nfLen n ck`, whenever every honest `cfg.deriveNf`
evaluation on supported keys and capped show indices has length `nfLen n`. -/
theorem eval_multiCommitWordGame_ihatChalBindHideProgWord_true_eq_fixed (cfg : WordIhatConfig)
    (nfLen numKeys : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (comBound : ℕ → ℕ → ℕ) (A : WordIhatChalBindAdversary) (n : ℕ)
    (hcomBMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m, ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length))
    (hderiveLen : ∀ k ∈ (ProbComp.eval (cfg.nfKeyGen n)).support, ∀ ctxRed showIndex,
      belowCap (cfg.maxShowsCap n) showIndex →
        (cfg.deriveNf n k ctxRed showIndex).length = nfLen n) :
    ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (fun m => (m, ·) <$> cfg.com.keyGen m) (wordCommitOf cfg.com)
        (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) true n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (Commitment.multiCommitExperiment
          (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme
          (fun _ => ihatChalBindHideProg (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck (numKeys n))) true) := by
  rw [eval_multiCommitWordGame_ihatChalBindHideProgWord_eq cfg numKeys dummyMsg comBound A true n
    hcomBMono hcomB]
  refine congrArg _ (funext fun ck => ?_)
  simp only [Commitment.multiCommitExperiment, BlindCom.toCommitmentScheme,
    Commitment.Scheme.commitment, ihatChalBindHideProg, WordIhatChalBindAdversary.toTyped,
    WordIhatChalBindAdversary.toFixedNfTyped, MessagePair.select_true, Functor.map_map,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_simulate, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  dsimp only [StateT.run]
  let pks : Fin (numKeys n) → List Bool := fun k => (keys k).1
  let cfgW := cfg.toTyped n ck
  let cfgF := cfg.toFixedNfTyped nfLen n ck
  let inv (st : IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n)))) : Prop :=
    ∀ ht ∈ st.tokens, ht.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support
  have hsim := ProbOracleComp.runWith_map_state_of_invariant _ _ liftSimState inv
    (fun req st hst => (ihatChalBindHide_fixed_step cfg nfLen dummyMsg n ck keys hderiveLen req st
      hst).1)
    (fun req st hst => (ihatChalBindHide_fixed_step cfg nfLen dummyMsg n ck keys hderiveLen req st
      hst).2)
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
    ⟨[], [], []⟩ (fun _ h => nomatch h)
  dsimp only [pks] at hsim
  have h1 := congrArg (PMF.bind · fun x =>
      PMF.pure (ihatChalBindSimAccept (cfg.toTyped n ck) (fun k => (keys k).1) x.2 x.1)) hsim
  rw [PMF.bind_map] at h1
  change (ProbOracleComp.runWith _ _ _).bind _ = (ProbOracleComp.runWith _ _ _).bind _
  have h2' : (fun x : IHAT.ChalBindOutput wordIhatTypes ×
        IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))) =>
      PMF.pure (ihatChalBindSimAccept (cfg.toTyped n ck) (fun k => (keys k).1)
        (liftSimState x.2) x.1)) =
      (fun x =>
        PMF.pure (ihatChalBindSimAccept cfgF pks x.2
          (if x.1.req.nf.length = nfLen n then
            ⟨unliftRedeemParams x.1.params,
              ⟨BitString.ofList (nfLen n) x.1.req.nf, x.1.req.proof⟩⟩
          else ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩))) :=
    funext fun ⟨out, st⟩ => by
      rw [← ihatChalBindSimAcceptWord_eq_toTyped cfg n ck pks (liftSimState st) out,
        ihatChalBindSimAcceptWord_eq_fixed cfg nfLen n ck pks st out]
  refine (congrArg₂ PMF.bind (congrArg (ProbOracleComp.runWith · _ _)
      (funext fun req => funext fun s => congrArg (fun p => ProbOracleComp.runWith _ p s)
        (by cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl))) rfl).trans
    (h1.symm.trans ((congrArg₂ PMF.bind rfl h2').trans
      (congrArg₂ PMF.bind (congrArg (ProbOracleComp.runWith · _ _)
        (funext fun req => funext fun s => congrArg (fun p => ProbOracleComp.runWith _ p s)
          (by cases wordIhatChalBindQueryDecoder.decode req.2 <;> rfl)))
        (funext fun ⟨out, st⟩ => by
          by_cases hlen : out.req.nf.length = nfLen n <;>
            simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm] <;> rfl))))

private def resumeMultiCommitCont {Com : Type} :
    Commitment.MultiCommitCont Com → Com → ProbComp Bool
  | .done r, _ => pure r
  | .paused resume, c => resume c

private lemma eval_pauseAtSlot_eq_runWith {K Msg Com Opening : Type}
    (S : Commitment.Scheme K Msg Com Opening) (k : K) (d : Msg)
    (P : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (slot : ℕ) (b : Bool) :
    (Commitment.pauseAtSlot S k d P slot >>= fun x =>
      S.commitment k (x.1.select b) >>= fun c => resumeMultiCommitCont x.2 c).eval =
    (ProbOracleComp.runWith
      (fun (p : MessagePair Msg) (idx : ℕ) =>
        (S.commitment k (if idx < slot then p.msg₁ else if idx = slot then p.select b
          else p.msg₀)).eval.map (·, idx + 1)) P 0).map Prod.fst := by
  suffices h : ∀ (P : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (slot idx : ℕ),
      (Commitment.pauseAtSlot S k d P slot >>= fun x =>
        S.commitment k (x.1.select b) >>= fun c => resumeMultiCommitCont x.2 c).eval =
      (ProbOracleComp.runWith
        (fun (p : MessagePair Msg) (j : ℕ) =>
          (S.commitment k (if j < idx + slot then p.msg₁
            else if j = idx + slot then p.select b else p.msg₀)).eval.map (·, j + 1))
        P idx).map Prod.fst by
    simpa only [Nat.zero_add] using h P slot 0
  intro P
  induction P with
  | pure res =>
    intro slot idx
    simp only [Commitment.pauseAtSlot, resumeMultiCommitCont, pmf_norm, PMF.bind_const]
    exact (PMF.pure_map Prod.fst (res, idx)).symm
  | liftBind q cont ih =>
    intro slot idx
    cases q with
    | inl m =>
      let cont' : Fin (m + 1) → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool := cont
      change ((ProbComp.unifFin m >>= fun x =>
          Commitment.pauseAtSlot S k d (cont' x) slot) >>= _).eval =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont') idx).map _
      simp only [bind_assoc, ProbComp.eval_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, pmf_norm]
      refine congrArg _ (funext fun x => ?_)
      simpa only [ProbComp.eval_bind, pmf_norm] using ih x slot idx
    | inr p =>
      let cont' : Com → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool := cont
      cases slot with
      | zero =>
        change (S.commitment k (p.select b) >>= fun c =>
            (cont' c).run fun q => S.commitment k q.msg₀).eval =
          (ProbOracleComp.runWith _
            ((ProbOracleComp.query (spec := fun _ : MessagePair Msg => Com) p) >>= cont') idx).map
            Prod.fst
        simp only [Nat.add_zero, lt_irrefl, ↓reduceIte, ProbComp.eval_bind,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, pmf_norm]
        refine congrArg _ (funext fun c => ?_)
        rw [eval_run_eq_runWith_unit]
        have hgt : ∀ (Q : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (j : ℕ),
            idx < j →
            (ProbOracleComp.runWith (fun q () => (S.commitment k q.msg₀).eval.map (·, ()))
                Q ()).map Prod.fst =
            (ProbOracleComp.runWith
              (fun q (t : ℕ) => (S.commitment k (if t < idx then q.msg₁
                else if t = idx then q.select b else q.msg₀)).eval.map (·, t + 1)) Q j).map
              Prod.fst := by
          intro Q
          induction Q with
          | pure res =>
            intro j _
            change (ProbOracleComp.runWith _ (pure res) ()).map Prod.fst =
              (ProbOracleComp.runWith _ (pure res) j).map Prod.fst
            simp only [ProbOracleComp.runWith_pure, pmf_norm]
          | liftBind q' cont' ih' =>
            intro j hj
            cases q' with
            | inl m =>
              let k' : Fin (m + 1) → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool := cont'
              change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>=
                k') ()).map _ =
                (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>=
                  k') j).map _
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
              exact congrArg _ (funext fun x => ih' x j hj)
            | inr q' =>
              let k' : Com → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool := cont'
              change (ProbOracleComp.runWith _
                ((ProbOracleComp.query (spec := fun _ : MessagePair Msg => Com) q') >>= k') ()).map
                _ =
                (ProbOracleComp.runWith _
                  ((ProbOracleComp.query (spec := fun _ : MessagePair Msg => Com) q') >>= k') j).map
                  _
              have h1 : ¬ j < idx := by omega
              have h2 : j ≠ idx := by omega
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h1, h2,
                ↓reduceIte, pmf_norm]
              exact congrArg _ (funext fun c' => ih' c' (j + 1) (by omega))
        exact hgt (cont' c) (idx + 1) (Nat.lt_succ_self idx)
      | succ s' =>
        change ((S.commitment k p.msg₁ >>= fun c => Commitment.pauseAtSlot S k d (cont' c) s') >>=
            _).eval =
          (ProbOracleComp.runWith _
            ((ProbOracleComp.query (spec := fun _ : MessagePair Msg => Com) p) >>= cont') idx).map
            Prod.fst
        have hlt : idx < idx + (s' + 1) := by omega
        have heqIdx : idx + (s' + 1) = (idx + 1) + s' := by omega
        simp only [bind_assoc, ProbComp.eval_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, hlt, ↓reduceIte, pmf_norm]
        refine congrArg _ (funext fun c => ?_)
        simpa only [heqIdx, ProbComp.eval_bind, pmf_norm] using ih c s' (idx + 1)

/-- Exact dyadic-scaled commitment-hiding advantage equality linking `ck`-averaged
`ihatChalBindHideDist` directly to `ihatChalBindHideDistWord` (`slotHidingReductionWord`), for
every `Q n` (including `Q n = 0`). -/
theorem advantage_hidingGame_ihatChalBindHideDistWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (comBound : ℕ → ℕ → ℕ) (Q : ℕ → ℕ) (A : WordIhatChalBindAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ)
    (hcomBMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m, ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
              (ihatChalBindHideDist (cfg.toTyped n ck) (numKeys n) (dummyMsg n) (Q n)
                (A.toTyped n ck (numKeys n))) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
              (ihatChalBindHideDist (cfg.toTyped n ck) (numKeys n) (dummyMsg n) (Q n)
                (A.toTyped n ck (numKeys n))) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatChalBindHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
  let S := cfg.com.toCommitmentScheme
  let keyGen : ℕ → ProbComp (ℕ × List Bool) := fun m => (m, ·) <$> cfg.com.keyGen m
  let P := ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A
  have hkeyDist : (fun m => ProbComp.eval (keyGen m)) = cfg.com.keyDist := by
    funext m; simp [keyGen, WordOpeningCommitment.keyDist, ProbComp.eval_map]
  have hbase := Commitment.advantage_hidingGame_slotHidingReductionWord_eq S keyGen
    (wordCommitOf cfg.com) (eval_wordCommitOf_eq cfg.com) (fun _ _ => trivial) [] Q P
    k Control machine c d hreal n
  rw [hkeyDist] at hbase
  have heval (b : Bool) :
      ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist (cfg.toTyped n ck) (numKeys n) (dummyMsg n) (Q n)
            (A.toTyped n ck (numKeys n))) b)) =
      ProbComp.eval ((Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com)
          n).hidingExperiment
        (Commitment.slotHidingReduction
          (Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com) n) [] (Q n)
          (P.toTyped S n)) b) := by
    cases hQ : Q n with
    | zero =>
      simp only [ihatChalBindHideDist, Commitment.Scheme.hidingExperiment, lrExperiment,
        Commitment.slotHidingReduction_choose_zero, Commitment.slotHidingReduction_guess_done,
        BlindCom.toCommitmentScheme, Commitment.typedCommitmentScheme, keyGen, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, PMF.bind_const]
    | succ q =>
      simp only [ihatChalBindHideDist, Commitment.Scheme.hidingExperiment, lrExperiment,
        Commitment.slotHidingReduction_choose_succ, ↓reduceIte]
      have hk1 (ck : List Bool) :
          (cfg.toTyped n ck).mint.com.toCommitmentScheme.keyGen = pure () := rfl
      have hk2 : (Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com) n).keyGen =
          (fun x => (n, x)) <$> cfg.com.keyGen n := rfl
      simp only [hk1, hk2, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun ck => ?_)
      simp only [ProbComp.eval_unifFin, PMF.bind_bind]
      refine congrArg _ (funext fun slot => ?_)
      have hl := eval_pauseAtSlot_eq_runWith (cfg.toTyped n ck).mint.com.toCommitmentScheme ()
        (dummyMsg n)
        (ihatChalBindHideProg (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
          (A.toTyped n ck (numKeys n))) slot.val b
      have hr := eval_pauseAtSlot_eq_runWith
        (Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com) n) (n, ck) []
        (P.toTyped S n (n, ck)) slot.val b
      simp only [ProbComp.eval_bind] at hl hr
      have hgl :
          ((ProbComp.eval (Commitment.pauseAtSlot (cfg.toTyped n ck).mint.com.toCommitmentScheme ()
              (dummyMsg n) (ihatChalBindHideProg (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
                (A.toTyped n ck (numKeys n))) slot.val)).bind fun x =>
            (ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.commitment ()
              (x.1.select b))).bind fun c =>
              ProbComp.eval ((Commitment.slotHidingReduction
                (cfg.toTyped n ck).mint.com.toCommitmentScheme (dummyMsg n) (q + 1)
                fun _ => ihatChalBindHideProg (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
                  (A.toTyped n ck (numKeys n))).guess x.2 c)) =
          ((ProbComp.eval (Commitment.pauseAtSlot (cfg.toTyped n ck).mint.com.toCommitmentScheme ()
              (dummyMsg n) (ihatChalBindHideProg (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
                (A.toTyped n ck (numKeys n))) slot.val)).bind fun x =>
            (ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.commitment ()
              (x.1.select b))).bind fun c =>
              ProbComp.eval (resumeMultiCommitCont x.2 c)) := by
        refine congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => ?_))
        cases cont <;> simp [resumeMultiCommitCont, Commitment.slotHidingReduction_guess_done,
          Commitment.slotHidingReduction_guess_paused]
      have hgr :
          ((ProbComp.eval (Commitment.pauseAtSlot
              (Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com) n) (n, ck) []
              (P.toTyped S n (n, ck)) slot.val)).bind fun x =>
            (ProbComp.eval ((Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com)
              n).commitment (n, ck) (x.1.select b))).bind fun c =>
              ProbComp.eval ((Commitment.slotHidingReduction
                (Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com) n) [] (q + 1)
                (P.toTyped S n)).guess x.2 c)) =
          ((ProbComp.eval (Commitment.pauseAtSlot
              (Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com) n) (n, ck) []
              (P.toTyped S n (n, ck)) slot.val)).bind fun x =>
            (ProbComp.eval ((Commitment.typedCommitmentScheme S keyGen (wordCommitOf cfg.com)
              n).commitment (n, ck) (x.1.select b))).bind fun c =>
              ProbComp.eval (resumeMultiCommitCont x.2 c)) := by
        refine congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => ?_))
        cases cont <;> simp [resumeMultiCommitCont, Commitment.slotHidingReduction_guess_done,
          Commitment.slotHidingReduction_guess_paused]
      rw [hgl, hgr]
      refine hl.trans (Eq.trans ?_ hr.symm)
      refine congrArg (PMF.map Prod.fst) ?_
      simp only [Commitment.WordMultiCommitAdversary.toTyped, ProbOracleComp.runWith_simulate,
        Commitment.Scheme.commitment,
        Commitment.typedCommitmentScheme,
        BlindCom.toCommitmentScheme, wordCommitOf, S, WordOpeningCommitment.toCommitmentScheme,
        encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append, encUnary_apply,
        List.length_replicate, encBits_apply, WordIhatConfig.toTyped, ihatBlindComOfWord,
        blindComOfWord, ProbComp.eval_map, PMF.map_comp, Function.comp_def, MessagePair.select]
      have hqR :
          (fun (q_1 : Unit × List Bool) =>
            ProbOracleComp.runWith
              (fun (p : MessagePair (List Bool)) (idx : ℕ) =>
                PMF.map
                  (fun x =>
                    (cfg.com.eval n ck
                        (if idx < ↑slot then p.msg₁
                         else if idx = ↑slot then bif b then p.msg₁ else p.msg₀
                         else p.msg₀) x, idx + 1))
                  (cfg.com.openSample n).eval)
              (ProbOracleComp.query { msg₀ := undelimit q_1.2, msg₁ := dropDelimited q_1.2 })) =
          (fun (q_1 : Unit × List Bool) (idx : ℕ) =>
            PMF.map
              (fun x =>
                (cfg.com.eval n ck
                    (if idx < ↑slot then dropDelimited q_1.2
                     else if idx = ↑slot then bif b then dropDelimited q_1.2 else undelimit q_1.2
                     else undelimit q_1.2) x, idx + 1))
              (cfg.com.openSample n).eval) :=
        funext fun q_1 => funext fun idx => by simp only [ProbOracleComp.runWith_query]
      rw [hqR]
      refine Eq.trans ?_ (eval_ihatChalBindHideProgWord_runWith_eq cfg numKeys dummyMsg comBound A n
        ck (σ := ℕ)
        (fun (m0, m1) idx =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck
              (if idx < slot.val then m1 else if idx = slot.val then (bif b then m1 else m0)
                else m0) r, idx + 1))
        0
        (fun m0 m1 idx c idx' hc => by
          simp only [supp_norm] at hc
          obtain ⟨r, hr0, hEq⟩ := hc
          rcases hEq with ⟨rfl, rfl⟩
          split_ifs
          · exact (hcomB ck m1 r hr0).trans
              (hcomBMono (ck.length + m1.length) (ck.length + m0.length + m1.length) (by omega))
          · cases b with
            | false =>
              exact (hcomB ck m0 r hr0).trans
                (hcomBMono (ck.length + m0.length) (ck.length + m0.length + m1.length) (by omega))
            | true =>
              exact (hcomB ck m1 r hr0).trans
                (hcomBMono (ck.length + m1.length) (ck.length + m0.length + m1.length) (by omega))
          · exact (hcomB ck m0 r hr0).trans
              (hcomBMono (ck.length + m0.length) (ck.length + m0.length + m1.length)
                (by omega)))).symm
      refine congrArg (ProbOracleComp.runWith · _ _) ?_
      funext p idx
      congr 1; funext x; congr 1
      split_ifs <;> cases b <;> rfl
  simpa only [ihatChalBindHideDistWord, Experiment.advantage, heval false, heval true]
    using hbase

end Cslib.Crypto.AnonymousToken.MintPresent
