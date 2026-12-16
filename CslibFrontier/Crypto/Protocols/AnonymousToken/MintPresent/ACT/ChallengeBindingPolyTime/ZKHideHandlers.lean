/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.State
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level ZK and Commitment-Hiding Handlers for `ACT-ChalBind`

Defines the stateful word-level `ACT-ChalBind` oracle handlers and uniform strict oracle-PPT
runner certificates for the ZK (`actChalBindZKHandlerWord`) and multi-commitment hiding
(`actChalBindHideHandlerWord`) reductions.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindZKHandlerWord`: stateful word-level handler
  routing honest commitment/proof queries to the secret-opening ZK oracle.
* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideHandlerWord`: stateful word-level handler
  routing honest commitments to the left-or-right commitment hiding oracle.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actChalBindZKHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_runActChalBindZKWord`: strict oracle-PPT
  certificates for the ZK handler and its budget-bounded runner.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actChalBindHideHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_runActChalBindHideWord`: strict oracle-PPT
  certificates for the commitment-hiding handler and its budget-bounded runner.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Word-level ZK handler and runner (`actChalBindZKHandlerWord`) -/

section ZKHandler

/-- Word-level stateful `ACT-ChalBind` handler for `actChalBindZKDistWord`, routing every honest
commitment and proof query through the external `Unit` port encoded with `encActZKQuery` and
truncating oracle replies to `zkBound n (ck.length + qWord.length)` bits. -/
def actChalBindZKHandlerWord (cfg : WordActConfig) (zkBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk sk : List Bool) (req : Unit × List Bool)
    (st : ActChalBindSimState wordActCarriers) :
    FunctionOracleComp Unit (List Bool × ActChalBindSimState wordActCarriers) :=
  match actChalBindQueryDecoder.decode req.2 with
  | .issue ireq c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀ &&
        cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof) then
      pure (encSilentOption encActIssueResponse none, st)
    else do
      let σ ← ProbOracleComp.sample
        (cfg.sig.sign sk (cfg.tag n ck ireq.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)))
      return (encSilentOption encActIssueResponse (some ⟨c₀, σ⟩), st)
  | .spend sreq ctxIss chal =>
    if decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck
          (encActSpendStmt ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩) sreq.proof then
      let rid := st.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { st with pendingRef := st.pendingRef ++ [some ⟨sreq.cNext, ctxIss⟩] })
    else
      pure (encSilentOption encActSpendReply none, st)
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | none => pure (encSilentOption encActSpendResponse none, st)
    | some slot =>
      match slot with
      | none => pure (encSilentOption encActSpendResponse none, st)
      | some refSt =>
        let st' := { st with pendingRef := st.pendingRef.set rid none }
        if !decide (amount ≤ cfg.maxCredit n) then
          pure (encSilentOption encActSpendResponse none, st')
        else do
          let σ ← ProbOracleComp.sample
            (cfg.sig.sign sk (cfg.tag n ck refSt.cNext ⟨false, amount, refSt.ctxIss⟩))
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩), st')
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀) then
      pure (encSilentOption encActClientIssueReply none, st)
    else do
      let nfSec ← ProbOracleComp.sample (cfg.nfSecretGen n)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let qCom := encActZKQuery (SecretOpeningZKQuery.commit
        (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers)
        ⟨nfSec, ctxIss, tInit⟩)
      let rawCom ← List.take (zkBound n (ck.length + qCom.length)) <$>
        ProbOracleComp.query ((), qCom)
      let cc := (Decoder.pair Decoder.nat Decoder.bits).decode rawCom
      let cid := cc.1
      let c := cc.2
      let stmt : ActIssueStmt (List Bool) (List Bool) := ⟨ctxIss, c₀, c⟩
      let qPf := encActZKQuery (SecretOpeningZKQuery.prove
        (Msg := ActComMsg (List Bool) (List Bool)) [cid] (Sum.inl stmt) (Sum.inl ()))
      let rawPf ← List.take (zkBound n (ck.length + qPf.length)) <$>
        ProbOracleComp.query ((), qPf)
      match (Decoder.option actZKProofDecoder).decode rawPf with
      | none => pure (encSilentOption encActClientIssueReply none, st)
      | some pfSum =>
        match pfSum with
        | .inr _ => pure (encSilentOption encActClientIssueReply none, st)
        | .inl pf =>
          if !cfg.issueSys.verify n ck (encActIssueStmt stmt) pf then
            pure (encSilentOption encActClientIssueReply none, st)
          else do
            let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
            let σ ← ProbOracleComp.sample (cfg.sig.sign sk (cfg.tag n ck c attr))
            if !cfg.sig.verify pk (cfg.tag n ck c attr) σ then
              pure (encSilentOption encActClientIssueReply none, st)
            else
              let xInit := if cfg.proofFreeIssue then c₀ else 0
              let tid := st.tokens.length
              let tok : ActSimToken wordActCarriers :=
                ⟨cid, ctxIss, nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
              return (encSilentOption encActClientIssueReply (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩),
                { st with tokens := st.tokens ++ [some tok] })
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | none => pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
    | some slot =>
      match slot with
      | none => pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
      | some ht =>
        if !decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit n) then
          pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
        else do
          let nfSecNext ← ProbOracleComp.sample (cfg.nfSecretGen n)
          let tNext := ht.t + ht.x - debit
          let qCom := encActZKQuery (SecretOpeningZKQuery.commit
            (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers)
            ⟨nfSecNext, ht.ctxIss, tNext⟩)
          let rawCom ← List.take (zkBound n (ck.length + qCom.length)) <$>
            ProbOracleComp.query ((), qCom)
          let cc := (Decoder.pair Decoder.nat Decoder.bits).decode rawCom
          let cidNext := cc.1
          let cNext := cc.2
          let nf := cfg.deriveNf n ht.nfSec
          let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let qPf := encActZKQuery (SecretOpeningZKQuery.prove
            (Msg := ActComMsg (List Bool) (List Bool)) [ht.cid, cidNext]
            (Sum.inr stmt) (Sum.inr ⟨ht.x, ht.isInit, ht.c, ht.s⟩))
          let rawPf ← List.take (zkBound n (ck.length + qPf.length)) <$>
            ProbOracleComp.query ((), qPf)
          match (Decoder.option actZKProofDecoder).decode rawPf with
          | none => pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
          | some pfSum =>
            match pfSum with
            | .inl _ => pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
            | .inr pf =>
              let psid := st.pendingSpends.length
              let st' : ActChalBindSimState wordActCarriers :=
                { st with
                  tokens := st.tokens.set tid none
                  pendingSpends :=
                    st.pendingSpends ++ [some ⟨cidNext, ht.ctxIss, nfSecNext, tNext, cNext⟩]
                  honestNullifiers := nf :: st.honestNullifiers
                  logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged }
              return (encSilentOption (encProd encNat encActSpendRequest)
                (some (psid, ⟨nf, debit, cNext, pf⟩)), st')
  | .clientFinalize psid resp =>
    match st.pendingSpends[psid]? with
    | none => pure (encSilentOption encNat none, st)
    | some slot =>
      match slot with
      | none => pure (encSilentOption encNat none, st)
      | some hps =>
        if decide (resp.refund ≤ cfg.maxCredit n) &&
            cfg.sig.verify pk
              (cfg.tag n ck hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
          let tid := st.tokens.length
          let tok' : ActSimToken wordActCarriers :=
            ⟨hps.cidNext, hps.ctxIss, hps.nfSecNext, hps.tNext, resp.refund, false, hps.cNext,
              resp.sig⟩
          pure (encSilentOption encNat (some tid),
            { st with
              pendingSpends := st.pendingSpends.set psid none
              tokens := st.tokens ++ [some tok'] })
        else
          pure (encSilentOption encNat none, st)

/-- Framed caller-context encoding `((n, ck), (pk, sk))` for `ACT-ChalBind` handlers. -/
abbrev encActChalBindCaller : ((ℕ × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd (encProd encUnary encBits) (encProd encBits encBits)

/-- `actChalBindZKHandlerWord` is uniform strict oracle PPT whenever `zkBound` is unary
polynomial-time. -/
theorem isOraclePPTOn_actChalBindZKHandlerWord (cfg : WordActConfig)
    {zkBound : ℕ → ℕ → ℕ}
    (hzkBound : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall encActChalBindCaller
        encUnit encActChalBindSimState)
      (encProd encBits encActChalBindSimState)
      (fun ⟨caller, req, st⟩ =>
        actChalBindZKHandlerWord cfg zkBound caller.1.1 caller.1.2 caller.2.1 caller.2.2 req st) :=
  by
  dsimp only [actChalBindZKHandlerWord, encHandlerCall]
  refine isOraclePPTOn_actChalBindQueryCases
    (q := fun p : ((ℕ × List Bool) × List Bool × List Bool) × (Unit × List Bool) ×
        ActChalBindSimState wordActCarriers => actChalBindQueryDecoder.decode p.2.1.2)
    (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt

/-- Uniform strict oracle-PPT runner for `actChalBindZKHandlerWord` via budget-bounded state
growth. -/
theorem isOraclePPTOn_runActChalBindZKWord (cfg : WordActConfig)
    {zkBound : ℕ → ℕ → ℕ}
    (hzkBound : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPTOn encActChalBindCaller
      (encProd encActChalBindOutput encActChalBindSimState)
      (fun c =>
        let vk? : Option (List Bool) := match mode with | .pub => some c.2.1 | .priv => none
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (actChalBindZKHandlerWord cfg zkBound c.1.1 c.1.2 c.2.1 c.2.2))
          (A c.1.1 (encActKeyInput (c.1.2, c.2.1, vk?)))).run ⟨[], [], [], [], []⟩) := by
  let encCaller : ((ℕ × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encProd encBits encBits)
  let prepare (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ × List Bool :=
    let vk? : Option (List Bool) := match mode with | .pub => some c.2.1 | .priv => none
    (c.1.1, encActKeyInput (c.1.2, c.2.1, vk?))
  have hprep : ComputableInPolyTime prepare encCaller (encProd encUnary encBits) := by
    cases mode <;> (dsimp only [prepare, encCaller]; realize_ppt)
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  let budget (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    qC * ((encProd encUnary encBits (prepare c)).length + 1) ^ qD
  have hword : ComputableInPolyTime (fun c => encProd encUnary encBits (prepare c))
      encCaller encBits := hprep.of_enc_eq fun _ => rfl
  have hbud : ComputableInPolyTime budget encCaller encUnary := by dsimp only [budget]; fun_prop
  obtain ⟨dc, dd, hdec⟩ := actChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  obtain ⟨cc, cd, hcc⟩ :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hcc
  obtain ⟨zc, zd, hzc⟩ := hzkBound.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, length_encProd] at hzc
  obtain ⟨nc, nd, hnc⟩ := cfg.nfSecretGen_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hnc
  obtain ⟨mc, md, hmc⟩ := cfg.maxCredit_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hmc
  obtain ⟨dfc, dfd, hdf⟩ := cfg.deriveNf_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at hdf
  obtain ⟨tc, td, htc⟩ := cfg.tag_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at htc
  obtain ⟨sc, sd, hsc⟩ := cfg.sig.sign_ppt.length_le
  simp only [encBits_apply, length_encProd] at hsc
  let D (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := dc * (budget c + 1) ^ dd
  let nfCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := nc * (c.1.1 + 1) ^ nd
  let maxC (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := mc * (c.1.1 + 1) ^ md
  let nfOutCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    dfc * (2 * c.1.1 + nfCap c + 2) ^ dfd
  let qComCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    2 * nfCap c + 2 * D c + maxC c + 6
  let rawComCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    zc * (2 * c.1.1 + c.1.2.length + qComCap c + 2) ^ zd
  let ccCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    cc * (rawComCap c + 1) ^ cd
  let tagCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    tc * (2 * c.1.1 + 2 * c.1.2.length + 2 * ccCap c + 2 * maxC c + D c + 12) ^ td
  let sigCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    D c + sc * (2 * c.2.2.length + tagCap c + 2) ^ sd
  let growth (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    32 * (D c + nfCap c + nfOutCap c + ccCap c + ccCap c + sigCap c + maxC c) + 128
  have hpoly_bud : PolyBounded (fun c => (encCaller c).length) budget := by
    have hpb := hbud.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using hpb
  refine hA.on.run_interpret_preprocess_open_of_budget (input := encCaller)
    (operationEncoding := encUnit) (stateEncoding := encActChalBindSimState)
    (handler := fun c req st => actChalBindZKHandlerWord cfg zkBound c.1.1 c.1.2 c.2.1 c.2.2 req st)
    (prepare := prepare) (initial := fun _ => ⟨[], [], [], [], []⟩)
    (budget := budget) (growth := growth) hprep
    (isOraclePPTOn_actChalBindZKHandlerWord cfg hzkBound)
    (ComputableInPolyTime.const _) hbud
    (fun c => (hqb (prepare c)).1) (fun c => (hqb (prepare c)).2)
    (fun c _ st => ActChalBindStateBounded (D c) (nfCap c) (ccCap c) (ccCap c) (sigCap c)
      (maxC c) st)
    (fun c => actChalBindStateBounded_empty _ _ _ _ _ _)
    (by
      dsimp only [growth, sigCap, tagCap, ccCap, rawComCap, qComCap, nfOutCap, maxC, nfCap, D]
      growth_poly [hpoly_bud])
    (fun c _ req st _ hreq hinv res hres => ?_)
  have hD : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D c :=
    (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
  have hmaxC : (encNat (cfg.maxCredit c.1.1)).length ≤ maxC c := hmc c.1.1
  have hboundCom : ∀ (nfS ctx : List Bool) (t : ℕ),
      nfS.length ≤ nfCap c → ctx.length ≤ D c → (encNat t).length ≤ maxC c →
      ∀ rawCom : List Bool,
        rawCom.length ≤ zkBound c.1.1 (c.1.2.length + (encActZKQuery
          (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
            (AuxWit := ActZKAux wordActCarriers) ⟨nfS, ctx, t⟩)).length) →
        (encNat ((Decoder.pair Decoder.nat Decoder.bits).decode rawCom).1).length ≤ ccCap c ∧
        ((Decoder.pair Decoder.nat Decoder.bits).decode rawCom).2.length ≤ ccCap c := by
    intro nfS ctx t hnfS hctx ht rawCom hraw
    have hqLen : (encActZKQuery (SecretOpeningZKQuery.commit
        (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers)
        ⟨nfS, ctx, t⟩)).length ≤ qComCap c := by
      change (encSum encActComMsg
        (encProd (encList encNat) (encProd encActZKStmt encActZKAux))
        (.inl ⟨nfS, ctx, t⟩)).length ≤ qComCap c
      dsimp only [qComCap]
      enc_len [encActComMsg_apply]
    have hrawLe : rawCom.length ≤ rawComCap c :=
      hraw.trans ((hzc (c.1.1, c.1.2.length + (encActZKQuery (SecretOpeningZKQuery.commit
        (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers)
        ⟨nfS, ctx, t⟩)).length)).trans
        (Nat.mul_le_mul_left zc (Nat.pow_le_pow_left (by omega) zd)))
    have hpair : (encProd encNat encBits
        ((Decoder.pair Decoder.nat Decoder.bits).decode rawCom)).length ≤ ccCap c :=
      (hcc rawCom).trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left (by omega) cd))
    simp only [length_encProd, encBits_apply] at hpair
    exact ⟨by omega, by omega⟩
  dsimp only [actChalBindZKHandlerWord] at hres
  cases hq : actChalBindQueryDecoder.decode req.2 with
  | issue ireq c₀ ctxIss =>
    simp only [hq] at hres
    split_ifs at hres
    · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
    · supp_cases hres [OracleComp.support] with ⟨_, _, rfl⟩
      exact ⟨hinv, Nat.le_add_right _ _⟩
  | spend sreq ctxIss chal =>
    simp only [hq] at hres
    have hcomp := length_spend_of_encActChalBindQuery_le (hq ▸ hD)
    split_ifs at hres
    · supp_cases hres [OracleComp.support]
      refine ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, ?_⟩
      have hlen := length_encActChalBindSimState_spend st sreq.cNext ctxIss (D c) hcomp.1 hcomp.2
      dsimp only [growth]; omega
    · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
  | refund rid amount =>
    simp only [hq] at hres
    cases hget : st.pendingRef[rid]? with
    | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
                exact ⟨hinv, Nat.le_add_right _ _⟩
      | some refSt =>
        simp only [hget] at hres
        have hlen := length_encActChalBindSimState_clearRef st rid refSt hget
        split_ifs at hres
        · supp_cases hres [OracleComp.support]
          exact ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, hlen.trans (Nat.le_add_right _ _)⟩
        · supp_cases hres [OracleComp.support] with ⟨_, _, rfl⟩
          exact ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, hlen.trans (Nat.le_add_right _ _)⟩
  | clientIssue c₀ ctxIss =>
    simp only [hq] at hres
    have hcomp := length_clientIssue_of_encActChalBindQuery_le (hq ▸ hD)
    by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit c.1.1) &&
        actValidInitCredit (cfg.toTyped c.1.1 c.1.2) c₀)) = true
    · rw [ite_eq_left hguard] at hres
      supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hguard] at hres
      have hc₀ : c₀ ≤ cfg.maxCredit c.1.1 := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
          not_not, Bool.not_eq_false] at hguard
        exact hguard.1.2
      have hc₀Len : (encNat c₀).length ≤ maxC c := (length_encNat_mono hc₀).trans hmaxC
      have htInitLen : (encNat (if cfg.proofFreeIssue then 0 else c₀)).length ≤ maxC c := by
        cases cfg.proofFreeIssue
        · exact hc₀Len
        · exact (length_encNat_mono (Nat.zero_le _)).trans hmaxC
      have hxInitLen : (encNat (if cfg.proofFreeIssue then c₀ else 0)).length ≤ maxC c := by
        cases cfg.proofFreeIssue
        · exact (length_encNat_mono (Nat.zero_le _)).trans hmaxC
        · exact hc₀Len
      supp_cases hres [OracleComp.support] with ⟨nfSec, hnfSec, rawCom, hrawCom, rawPf, _, hres⟩
      have hnfLen : nfSec.length ≤ nfCap c :=
        hnc c.1.1 nfSec ((ProbOracleComp.support_sample _).subset hnfSec)
      obtain ⟨wCom, _, rfl⟩ := hrawCom
      set rawCom := wCom.take (zkBound c.1.1 (c.1.2.length + (encActZKQuery
        (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
          (AuxWit := ActZKAux wordActCarriers)
          ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩)).length))
      obtain ⟨hcidLen, hcLen⟩ := hboundCom nfSec ctxIss _ hnfLen hcomp htInitLen
        rawCom (List.length_take_le _ _)
      cases hdecPf : (Decoder.option actZKProofDecoder).decode rawPf with
      | none =>
        simp only [hdecPf] at hres; supp_cases hres [OracleComp.support]
        exact ⟨hinv, Nat.le_add_right _ _⟩
      | some pfSum =>
        cases pfSum with
        | inr _ =>
          simp only [hdecPf] at hres; supp_cases hres [OracleComp.support]
          exact ⟨hinv, Nat.le_add_right _ _⟩
        | inl pf =>
          simp only [hdecPf] at hres
          set cc := (Decoder.pair Decoder.nat Decoder.bits).decode rawCom
          by_cases hv : (!cfg.issueSys.verify c.1.1 c.1.2
              (encActIssueStmt ⟨ctxIss, c₀, cc.2⟩) pf) = true
          · rw [ite_eq_left hv] at hres
            supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
          · rw [ite_eq_right hv] at hres
            supp_cases hres [OracleComp.support] with ⟨σ, hσ, hres⟩
            rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact ⟨hinv, Nat.le_add_right _ _⟩
            · have htagLen : (cfg.tag c.1.1 c.1.2 cc.2
                  (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤ tagCap c := by
                have h1 := htc (c.1.1, c.1.2, cc.2, actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
                refine h1.trans (Nat.mul_le_mul_left tc (Nat.pow_le_pow_left ?_ td))
                have hbool : (encBool (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).isInit).length ≤
                    2 := by cases (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).isInit <;> decide
                have hdel : (encNat (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).delta).length ≤
                    maxC c := by
                  cases cfg.proofFreeIssue <;> simp only [actIssueAttr, ↓reduceIte,
                    Bool.false_eq_true]
                  · exact (length_encNat_mono (Nat.zero_le _)).trans hmaxC
                  · exact hc₀Len
                have hctxA : (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).ctxIss = ctxIss := by
                  cases cfg.proofFreeIssue <;> rfl
                dsimp only
                enc_len [encActTagAttr_apply, hctxA]
              have hsigLen : σ.length ≤ sigCap c := by
                have h1 := hsc (c.2.2, cfg.tag c.1.1 c.1.2 cc.2
                  (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
                  ((ProbOracleComp.support_sample _).subset hσ)
                dsimp only [sigCap]
                refine Nat.le_add_left_of_le (h1.trans
                  (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd)))
                dsimp only; omega
              refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
                  fun hm => ?_, hinv.pending_ok⟩, ?_⟩
              · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
                exact ⟨hcidLen, hcomp, hnfLen, htInitLen, hxInitLen, hcLen, hsigLen⟩
              · have hlen := length_encActChalBindSimState_addToken st
                  ⟨cc.1, ctxIss, nfSec, if cfg.proofFreeIssue then 0 else c₀,
                    if cfg.proofFreeIssue then c₀ else 0, cfg.proofFreeIssue, cc.2, σ⟩
                  (D c) (nfCap c) (ccCap c) (ccCap c) (sigCap c) (maxC c)
                  hcidLen hcomp hnfLen htInitLen hxInitLen hcLen hsigLen
                dsimp only [growth]; omega
  | clientSpend tid chal debit =>
    simp only [hq] at hres
    have hcomp := length_clientSpend_of_encActChalBindQuery_le (hq ▸ hD)
    cases hget : st.tokens[tid]? with
    | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
                exact ⟨hinv, Nat.le_add_right _ _⟩
      | some ht =>
        simp only [hget] at hres
        split_ifs at hres with hguard
        · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
        · obtain ⟨_, hhtCtx, hhtNf, _, _, _, _⟩ := hinv.tokens_ok ht (List.mem_of_getElem? hget)
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hguard
          have hdebLen : (encNat debit).length ≤ maxC c :=
            (length_encNat_mono hguard.1).trans hmaxC
          have htNextLen : (encNat (ht.t + ht.x - debit)).length ≤ maxC c :=
            (length_encNat_mono hguard.2.2).trans hmaxC
          supp_cases hres [OracleComp.support] with
            ⟨nfSecNext, hnfNext, rawCom, hrawCom, rawPf, _, hres⟩
          have hnfNLen : nfSecNext.length ≤ nfCap c :=
            hnc c.1.1 nfSecNext ((ProbOracleComp.support_sample _).subset hnfNext)
          obtain ⟨wCom, _, rfl⟩ := hrawCom
          obtain ⟨hcidNLen, hcNLen⟩ := hboundCom nfSecNext ht.ctxIss _ hnfNLen hhtCtx htNextLen
            (wCom.take _) (List.length_take_le _ _)
          cases hdecPf : (Decoder.option actZKProofDecoder).decode rawPf with
          | none =>
            simp only [hdecPf] at hres; supp_cases hres [OracleComp.support]
            exact ⟨hinv, Nat.le_add_right _ _⟩
          | some pfSum =>
            cases pfSum with
            | inl _ =>
              simp only [hdecPf] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
            | inr pf =>
              simp only [hdecPf] at hres; supp_cases hres [OracleComp.support]
              have hnfOut : (cfg.deriveNf c.1.1 ht.nfSec).length ≤ nfOutCap c :=
                (hdf (c.1.1, ht.nfSec)).trans
                  (Nat.mul_le_mul_left dfc (Nat.pow_le_pow_left (by dsimp only; omega) dfd))
              refine ⟨⟨fun tok hmem => hinv.tokens_ok tok (mem_of_mem_set_none hmem),
                fun hps hmem => (List.mem_append.mp hmem).elim (hinv.pending_ok hps)
                  fun hm => ?_⟩, ?_⟩
              · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
                exact ⟨hcidNLen, hhtCtx, hnfNLen, htNextLen, hcNLen⟩
              · have hlen := length_encActChalBindSimState_clientSpend st tid ht hget
                  ⟨((Decoder.pair Decoder.nat Decoder.bits).decode (wCom.take _)).1,
                    ht.ctxIss, nfSecNext, ht.t + ht.x - debit,
                    ((Decoder.pair Decoder.nat Decoder.bits).decode (wCom.take _)).2⟩
                  (cfg.deriveNf c.1.1 ht.nfSec) chal debit (D c) (nfCap c) (nfOutCap c)
                  (ccCap c) (ccCap c) (maxC c) hcidNLen hhtCtx hnfNLen htNextLen hcNLen hnfOut
                  hhtCtx hcomp hdebLen
                dsimp only [growth]; omega
  | clientFinalize psid resp =>
    simp only [hq] at hres
    have hcomp := length_clientFinalize_of_encActChalBindQuery_le (hq ▸ hD)
    cases hget : st.pendingSpends[psid]? with
    | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
                exact ⟨hinv, Nat.le_add_right _ _⟩
      | some hps =>
        simp only [hget] at hres
        split_ifs at hres with hguard
        · supp_cases hres [OracleComp.support]
          obtain ⟨hcid, hctx, hnf, htN, hcN⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
          have hrefLen : (encNat resp.refund).length ≤ maxC c := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact (length_encNat_mono hguard.1).trans hmaxC
          have hsigLen : resp.sig.length ≤ sigCap c := Nat.le_add_right_of_le hcomp
          refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
              fun hm => ?_,
            fun p hp => hinv.pending_ok p (mem_of_mem_set_none hp)⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hcid, hctx, hnf, htN, hrefLen, hcN, hsigLen⟩
          · have hlen := length_encActChalBindSimState_clientFinalize st psid hps hget
              ⟨hps.cidNext, hps.ctxIss, hps.nfSecNext, hps.tNext, resp.refund, false, hps.cNext,
                resp.sig⟩
              (D c) (nfCap c) (ccCap c) (ccCap c) (sigCap c) (maxC c)
              hcid hctx hnf htN hrefLen hcN hsigLen
            dsimp only [growth]; omega
        · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩

end ZKHandler

/-! ### 2. Word-level commitment-hiding handler and runner (`actChalBindHideHandlerWord`) -/

section HideHandler

/-- Word-level stateful `ACT-ChalBind` handler for `actChalBindHideProgWord`, querying the external
left-or-right commitment oracle with `encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)`
and truncating each returned commitment to `comBound n (ck.length + qWord.length)` bits. -/
def actChalBindHideHandlerWord (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyNfSec dummyCtx : ℕ → List Bool)
    (n : ℕ) (ck pk sk : List Bool) (req : Unit × List Bool)
    (st : ActChalBindSimState wordActCarriers) :
    FunctionOracleComp Unit (List Bool × ActChalBindSimState wordActCarriers) :=
  match actChalBindQueryDecoder.decode req.2 with
  | .issue ireq c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀ &&
        cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof) then
      pure (encSilentOption encActIssueResponse none, st)
    else do
      let σ ← ProbOracleComp.sample
        (cfg.sig.sign sk (cfg.tag n ck ireq.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)))
      return (encSilentOption encActIssueResponse (some ⟨c₀, σ⟩), st)
  | .spend sreq ctxIss chal =>
    if decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck
          (encActSpendStmt ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩) sreq.proof then
      let rid := st.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { st with pendingRef := st.pendingRef ++ [some ⟨sreq.cNext, ctxIss⟩] })
    else
      pure (encSilentOption encActSpendReply none, st)
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | none => pure (encSilentOption encActSpendResponse none, st)
    | some slot =>
      match slot with
      | none => pure (encSilentOption encActSpendResponse none, st)
      | some refSt =>
        let st' := { st with pendingRef := st.pendingRef.set rid none }
        if !decide (amount ≤ cfg.maxCredit n) then
          pure (encSilentOption encActSpendResponse none, st')
        else do
          let σ ← ProbOracleComp.sample
            (cfg.sig.sign sk (cfg.tag n ck refSt.cNext ⟨false, amount, refSt.ctxIss⟩))
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩), st')
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀) then
      pure (encSilentOption encActClientIssueReply none, st)
    else do
      let nfSec ← ProbOracleComp.sample (cfg.nfSecretGen n)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let qWord := encProd encBits encBits
        (encActComMsg ⟨nfSec, ctxIss, tInit⟩, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)
      let c ← List.take (comBound n (ck.length + qWord.length)) <$>
        ProbOracleComp.query ((), qWord)
      let pf ← ProbOracleComp.sample (cfg.issueSys.simulate n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩))
      if !cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf then
        pure (encSilentOption encActClientIssueReply none, st)
      else do
        let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
        let σ ← ProbOracleComp.sample (cfg.sig.sign sk (cfg.tag n ck c attr))
        if !cfg.sig.verify pk (cfg.tag n ck c attr) σ then
          pure (encSilentOption encActClientIssueReply none, st)
        else
          let xInit := if cfg.proofFreeIssue then c₀ else 0
          let tid := st.tokens.length
          let tok : ActSimToken wordActCarriers :=
            ⟨0, ctxIss, nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
          return (encSilentOption encActClientIssueReply (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩),
            { st with tokens := st.tokens ++ [some tok] })
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | none => pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
    | some slot =>
      match slot with
      | none => pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
      | some ht =>
        if !decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit n) then
          pure (encSilentOption (encProd encNat encActSpendRequest) none, st)
        else do
          let nfSecNext ← ProbOracleComp.sample (cfg.nfSecretGen n)
          let tNext := ht.t + ht.x - debit
          let qWord := encProd encBits encBits
            (encActComMsg ⟨nfSecNext, ht.ctxIss, tNext⟩,
             encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)
          let cNext ← List.take (comBound n (ck.length + qWord.length)) <$>
            ProbOracleComp.query ((), qWord)
          let nf := cfg.deriveNf n ht.nfSec
          let pf ← ProbOracleComp.sample
            (cfg.spendSys.simulate n ck
              (encActSpendStmt ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩))
          let psid := st.pendingSpends.length
          let st' : ActChalBindSimState wordActCarriers :=
            { st with
              tokens := st.tokens.set tid none
              pendingSpends :=
                st.pendingSpends ++ [some ⟨0, ht.ctxIss, nfSecNext, tNext, cNext⟩]
              honestNullifiers := nf :: st.honestNullifiers
              logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged }
          return (encSilentOption (encProd encNat encActSpendRequest)
            (some (psid, ⟨nf, debit, cNext, pf⟩)), st')
  | .clientFinalize psid resp =>
    match st.pendingSpends[psid]? with
    | none => pure (encSilentOption encNat none, st)
    | some slot =>
      match slot with
      | none => pure (encSilentOption encNat none, st)
      | some hps =>
        if decide (resp.refund ≤ cfg.maxCredit n) &&
            cfg.sig.verify pk
              (cfg.tag n ck hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
          let tid := st.tokens.length
          let tok' : ActSimToken wordActCarriers :=
            ⟨0, hps.ctxIss, hps.nfSecNext, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
          pure (encSilentOption encNat (some tid),
            { st with
              pendingSpends := st.pendingSpends.set psid none
              tokens := st.tokens ++ [some tok'] })
        else
          pure (encSilentOption encNat none, st)

/-- `actChalBindHideHandlerWord` is uniform strict oracle PPT whenever `comBound`, `dummyNfSec`,
and `dummyCtx` are polynomial-time. -/
theorem isOraclePPTOn_actChalBindHideHandlerWord (cfg : WordActConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcomBound : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits) :
    IsOraclePPTOn
      (encHandlerCall encActChalBindCaller
        encUnit encActChalBindSimState)
      (encProd encBits encActChalBindSimState)
      (fun ⟨caller, req, st⟩ =>
        actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx
          caller.1.1 caller.1.2 caller.2.1 caller.2.2 req st) := by
  dsimp only [actChalBindHideHandlerWord, encHandlerCall]
  refine isOraclePPTOn_actChalBindQueryCases
    (q := fun p : ((ℕ × List Bool) × List Bool × List Bool) × (Unit × List Bool) ×
        ActChalBindSimState wordActCarriers => actChalBindQueryDecoder.decode p.2.1.2)
    (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt

/-- Uniform strict oracle-PPT runner for `actChalBindHideHandlerWord` via budget-bounded state
growth. -/
theorem isOraclePPTOn_runActChalBindHideWord (cfg : WordActConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcomBound : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPTOn encActChalBindCaller
      (encProd encActChalBindOutput encActChalBindSimState)
      (fun c =>
        let vk? : Option (List Bool) := match mode with | .pub => some c.2.1 | .priv => none
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx
              c.1.1 c.1.2 c.2.1 c.2.2))
          (A c.1.1 (encActKeyInput (c.1.2, c.2.1, vk?)))).run ⟨[], [], [], [], []⟩) := by
  let encCaller : ((ℕ × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encProd encBits encBits)
  let prepare (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ × List Bool :=
    let vk? : Option (List Bool) := match mode with | .pub => some c.2.1 | .priv => none
    (c.1.1, encActKeyInput (c.1.2, c.2.1, vk?))
  have hprep : ComputableInPolyTime prepare encCaller (encProd encUnary encBits) := by
    cases mode <;> (dsimp only [prepare, encCaller]; realize_ppt)
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  let budget (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    qC * ((encProd encUnary encBits (prepare c)).length + 1) ^ qD
  have hword : ComputableInPolyTime (fun c => encProd encUnary encBits (prepare c))
      encCaller encBits := hprep.of_enc_eq fun _ => rfl
  have hbud : ComputableInPolyTime budget encCaller encUnary := by dsimp only [budget]; fun_prop
  obtain ⟨dc, dd, hdec⟩ := actChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  obtain ⟨bc, bd, hbc⟩ := hcomBound.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, length_encProd] at hbc
  obtain ⟨dnc, dnd, hdnc⟩ := hdNf.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hdnc
  obtain ⟨dcc, dcd, hdcc⟩ := hdCtx.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hdcc
  obtain ⟨nc, nd, hnc⟩ := cfg.nfSecretGen_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hnc
  obtain ⟨mc, md, hmc⟩ := cfg.maxCredit_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hmc
  obtain ⟨dfc, dfd, hdf⟩ := cfg.deriveNf_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at hdf
  obtain ⟨tc, td, htc⟩ := cfg.tag_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at htc
  obtain ⟨sc, sd, hsc⟩ := cfg.sig.sign_ppt.length_le
  simp only [encBits_apply, length_encProd] at hsc
  let D (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := dc * (budget c + 1) ^ dd
  let nfCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := nc * (c.1.1 + 1) ^ nd
  let maxC (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := mc * (c.1.1 + 1) ^ md
  let nfOutCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    dfc * (2 * c.1.1 + nfCap c + 2) ^ dfd
  let dMsgCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    2 * (dnc * (c.1.1 + 1) ^ dnd) + 2 * (dcc * (c.1.1 + 1) ^ dcd) + 4
  let qHideCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    4 * nfCap c + 4 * D c + 2 * maxC c + dMsgCap c + 10
  let comCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    bc * (2 * c.1.1 + c.1.2.length + qHideCap c + 2) ^ bd
  let tagCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    tc * (2 * c.1.1 + 2 * c.1.2.length + 2 * comCap c + 2 * maxC c + D c + 12) ^ td
  let sigCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    D c + sc * (2 * c.2.2.length + tagCap c + 2) ^ sd
  let growth (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    32 * (D c + nfCap c + nfOutCap c + 1 + comCap c + sigCap c + maxC c) + 128
  have hpoly_bud : PolyBounded (fun c => (encCaller c).length) budget := by
    have hpb := hbud.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using hpb
  refine hA.on.run_interpret_preprocess_open_of_budget (input := encCaller)
    (operationEncoding := encUnit) (stateEncoding := encActChalBindSimState)
    (handler := fun c req st =>
      actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx
        c.1.1 c.1.2 c.2.1 c.2.2 req st)
    (prepare := prepare) (initial := fun _ => ⟨[], [], [], [], []⟩)
    (budget := budget) (growth := growth) hprep
    (isOraclePPTOn_actChalBindHideHandlerWord cfg hcomBound hdNf hdCtx)
    (ComputableInPolyTime.const _) hbud
    (fun c => (hqb (prepare c)).1) (fun c => (hqb (prepare c)).2)
    (fun c _ st => ActChalBindStateBounded (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c) st)
    (fun c => actChalBindStateBounded_empty _ _ _ _ _ _)
    (by
      dsimp only [growth, sigCap, tagCap, comCap, qHideCap, dMsgCap, nfOutCap, maxC, nfCap, D]
      growth_poly [hpoly_bud])
    (fun c _ req st _ hreq hinv res hres => ?_)
  have hD : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D c :=
    (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
  have hmaxC : (encNat (cfg.maxCredit c.1.1)).length ≤ maxC c := hmc c.1.1
  have hzeroCid : (encNat 0).length ≤ 1 := by decide
  have hboundCom : ∀ (nfS ctx : List Bool) (t : ℕ),
      nfS.length ≤ nfCap c → ctx.length ≤ D c → (encNat t).length ≤ maxC c →
      ∀ cWord : List Bool,
        cWord.length ≤ comBound c.1.1 (c.1.2.length + (encProd encBits encBits
          (encActComMsg ⟨nfS, ctx, t⟩,
           encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩)).length) →
        cWord.length ≤ comCap c := by
    intro nfS ctx t hnfS hctx ht cWord hcW
    have hdNfL : (dummyNfSec c.1.1).length ≤ dnc * (c.1.1 + 1) ^ dnd := hdnc c.1.1
    have hdCtxL : (dummyCtx c.1.1).length ≤ dcc * (c.1.1 + 1) ^ dcd := hdcc c.1.1
    have h0L : (encNat 0).length = 0 := rfl
    have hqLen : (encProd encBits encBits
        (encActComMsg ⟨nfS, ctx, t⟩,
         encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩)).length ≤ qHideCap c := by
      dsimp only [qHideCap, dMsgCap]
      enc_len [encActComMsg_apply]
    exact hcW.trans ((hbc (c.1.1, c.1.2.length + (encProd encBits encBits
      (encActComMsg ⟨nfS, ctx, t⟩,
       encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩)).length)).trans
      (Nat.mul_le_mul_left bc (Nat.pow_le_pow_left (by omega) bd)))
  dsimp only [actChalBindHideHandlerWord] at hres
  cases hq : actChalBindQueryDecoder.decode req.2 with
  | issue ireq c₀ ctxIss =>
    simp only [hq] at hres
    split_ifs at hres
    · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
    · supp_cases hres [OracleComp.support] with ⟨_, _, rfl⟩
      exact ⟨hinv, Nat.le_add_right _ _⟩
  | spend sreq ctxIss chal =>
    simp only [hq] at hres
    have hcomp := length_spend_of_encActChalBindQuery_le (hq ▸ hD)
    split_ifs at hres
    · supp_cases hres [OracleComp.support]
      refine ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, ?_⟩
      have hlen := length_encActChalBindSimState_spend st sreq.cNext ctxIss (D c) hcomp.1 hcomp.2
      dsimp only [growth]; omega
    · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
  | refund rid amount =>
    simp only [hq] at hres
    cases hget : st.pendingRef[rid]? with
    | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
                exact ⟨hinv, Nat.le_add_right _ _⟩
      | some refSt =>
        simp only [hget] at hres
        have hlen := length_encActChalBindSimState_clearRef st rid refSt hget
        split_ifs at hres
        · supp_cases hres [OracleComp.support]
          exact ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, hlen.trans (Nat.le_add_right _ _)⟩
        · supp_cases hres [OracleComp.support] with ⟨_, _, rfl⟩
          exact ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, hlen.trans (Nat.le_add_right _ _)⟩
  | clientIssue c₀ ctxIss =>
    simp only [hq] at hres
    have hcomp := length_clientIssue_of_encActChalBindQuery_le (hq ▸ hD)
    by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit c.1.1) &&
        actValidInitCredit (cfg.toTyped c.1.1 c.1.2) c₀)) = true
    · rw [ite_eq_left hguard] at hres
      supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hguard] at hres
      have hc₀ : c₀ ≤ cfg.maxCredit c.1.1 := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
          not_not, Bool.not_eq_false] at hguard
        exact hguard.1.2
      have hc₀Len : (encNat c₀).length ≤ maxC c := (length_encNat_mono hc₀).trans hmaxC
      have htInitLen : (encNat (if cfg.proofFreeIssue then 0 else c₀)).length ≤ maxC c := by
        cases cfg.proofFreeIssue
        · exact hc₀Len
        · exact (length_encNat_mono (Nat.zero_le _)).trans hmaxC
      have hxInitLen : (encNat (if cfg.proofFreeIssue then c₀ else 0)).length ≤ maxC c := by
        cases cfg.proofFreeIssue
        · exact (length_encNat_mono (Nat.zero_le _)).trans hmaxC
        · exact hc₀Len
      supp_cases hres [OracleComp.support] with ⟨nfSec, hnfSec, cWord, hcWord, pf, _, hres⟩
      have hnfLen : nfSec.length ≤ nfCap c :=
        hnc c.1.1 nfSec ((ProbOracleComp.support_sample _).subset hnfSec)
      obtain ⟨wCom, _, rfl⟩ := hcWord
      set cW := wCom.take (comBound c.1.1 (c.1.2.length + (encProd encBits encBits
        (encActComMsg ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩,
         encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩)).length))
      have hcLen : cW.length ≤ comCap c :=
        hboundCom nfSec ctxIss _ hnfLen hcomp htInitLen cW (List.length_take_le _ _)
      rcases hres with ⟨_, rfl⟩ | ⟨_, σ, hσ, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact ⟨hinv, Nat.le_add_right _ _⟩
      · exact ⟨hinv, Nat.le_add_right _ _⟩
      · have htagLen : (cfg.tag c.1.1 c.1.2 cW
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤ tagCap c := by
          have h1 := htc (c.1.1, c.1.2, cW, actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
          refine h1.trans (Nat.mul_le_mul_left tc (Nat.pow_le_pow_left ?_ td))
          have hbool : (encBool (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).isInit).length ≤
              2 := by cases (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).isInit <;> decide
          have hdel : (encNat (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).delta).length ≤
              maxC c := by
            cases cfg.proofFreeIssue <;> simp only [actIssueAttr, ↓reduceIte, Bool.false_eq_true]
            · exact (length_encNat_mono (Nat.zero_le _)).trans hmaxC
            · exact hc₀Len
          have hctxA : (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).ctxIss = ctxIss := by
            cases cfg.proofFreeIssue <;> rfl
          dsimp only
          enc_len [encActTagAttr_apply, hctxA]
        have hsigLen : σ.length ≤ sigCap c := by
          have h1 := hsc (c.2.2, cfg.tag c.1.1 c.1.2 cW
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
            ((ProbOracleComp.support_sample _).subset hσ)
          dsimp only [sigCap]
          refine Nat.le_add_left_of_le (h1.trans
            (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd)))
          dsimp only; omega
        refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
            fun hm => ?_, hinv.pending_ok⟩, ?_⟩
        · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
          exact ⟨hzeroCid, hcomp, hnfLen, htInitLen, hxInitLen, hcLen, hsigLen⟩
        · have hlen := length_encActChalBindSimState_addToken st
            ⟨0, ctxIss, nfSec, if cfg.proofFreeIssue then 0 else c₀,
              if cfg.proofFreeIssue then c₀ else 0, cfg.proofFreeIssue, cW, σ⟩
            (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c)
            hzeroCid hcomp hnfLen htInitLen hxInitLen hcLen hsigLen
          dsimp only [growth]; omega
  | clientSpend tid chal debit =>
    simp only [hq] at hres
    have hcomp := length_clientSpend_of_encActChalBindQuery_le (hq ▸ hD)
    cases hget : st.tokens[tid]? with
    | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
                exact ⟨hinv, Nat.le_add_right _ _⟩
      | some ht =>
        simp only [hget] at hres
        split_ifs at hres with hguard
        · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩
        · obtain ⟨_, hhtCtx, hhtNf, _, _, _, _⟩ := hinv.tokens_ok ht (List.mem_of_getElem? hget)
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hguard
          have hdebLen : (encNat debit).length ≤ maxC c :=
            (length_encNat_mono hguard.1).trans hmaxC
          have htNextLen : (encNat (ht.t + ht.x - debit)).length ≤ maxC c :=
            (length_encNat_mono hguard.2.2).trans hmaxC
          supp_cases hres [OracleComp.support] with ⟨nfSecNext, hnfNext, cNextW, hcNextW, _, _, rfl⟩
          have hnfNLen : nfSecNext.length ≤ nfCap c :=
            hnc c.1.1 nfSecNext ((ProbOracleComp.support_sample _).subset hnfNext)
          obtain ⟨wCom, _, rfl⟩ := hcNextW
          have hcNLen : (wCom.take _).length ≤ comCap c :=
            hboundCom nfSecNext ht.ctxIss _ hnfNLen hhtCtx htNextLen _ (List.length_take_le _ _)
          have hnfOut : (cfg.deriveNf c.1.1 ht.nfSec).length ≤ nfOutCap c :=
            (hdf (c.1.1, ht.nfSec)).trans
              (Nat.mul_le_mul_left dfc (Nat.pow_le_pow_left (by dsimp only; omega) dfd))
          refine ⟨⟨fun tok hmem => hinv.tokens_ok tok (mem_of_mem_set_none hmem),
            fun hps hmem => (List.mem_append.mp hmem).elim (hinv.pending_ok hps)
              fun hm => ?_⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hzeroCid, hhtCtx, hnfNLen, htNextLen, hcNLen⟩
          · have hlen := length_encActChalBindSimState_clientSpend st tid ht hget
              ⟨0, ht.ctxIss, nfSecNext, ht.t + ht.x - debit, wCom.take _⟩
              (cfg.deriveNf c.1.1 ht.nfSec) chal debit (D c) (nfCap c) (nfOutCap c)
              1 (comCap c) (maxC c) hzeroCid hhtCtx hnfNLen htNextLen hcNLen hnfOut
              hhtCtx hcomp hdebLen
            dsimp only [growth]; omega
  | clientFinalize psid resp =>
    simp only [hq] at hres
    have hcomp := length_clientFinalize_of_encActChalBindQuery_le (hq ▸ hD)
    cases hget : st.pendingSpends[psid]? with
    | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
              exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres [OracleComp.support]
                exact ⟨hinv, Nat.le_add_right _ _⟩
      | some hps =>
        simp only [hget] at hres
        split_ifs at hres with hguard
        · supp_cases hres [OracleComp.support]
          obtain ⟨hcid, hctx, hnf, htN, hcN⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
          have hrefLen : (encNat resp.refund).length ≤ maxC c := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact (length_encNat_mono hguard.1).trans hmaxC
          have hsigLen : resp.sig.length ≤ sigCap c := Nat.le_add_right_of_le hcomp
          refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
              fun hm => ?_,
            fun p hp => hinv.pending_ok p (mem_of_mem_set_none hp)⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hzeroCid, hctx, hnf, htN, hrefLen, hcN, hsigLen⟩
          · have hlen := length_encActChalBindSimState_clientFinalize st psid hps hget
              ⟨0, hps.ctxIss, hps.nfSecNext, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
              (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c)
              hzeroCid hctx hnf htN hrefLen hcN hsigLen
            dsimp only [growth]; omega
        · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩

end HideHandler

end Cslib.Crypto.AnonymousToken.MintPresent
