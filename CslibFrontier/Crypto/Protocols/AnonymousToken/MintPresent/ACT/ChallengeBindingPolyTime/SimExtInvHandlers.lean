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
# Word-Level Sim-Ext and `deriveNf`-Inverter Handlers for `ACT-ChalBind`

Defines the stateful word-level `ACT-ChalBind` oracle handlers and uniform strict PPT / oracle-PPT
runner certificates for the simulation-extractability (`actChalBindSimExtHandlerWord`) and
one-way `deriveNf` inverter (`actChalBindInvHandlerWord`) reductions.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindSimExtHandlerWord`: open stateful handler
  forwarding honest spend simulations to the external simulation-extractability oracle.
* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindInvHandlerWord`: closed `ProbComp` stateful
  handler planting the target nullifier `nfStar` at honest spend index `jStar`.
* `Cslib.Crypto.AnonymousToken.MintPresent.encActChalBindInvCaller`: caller encoding for
  `actChalBindInvHandlerWord`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actChalBindSimExtHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_runActChalBindSimExtWord`: strict
  oracle-PPT certificates for the Sim-Ext handler and its budget-bounded runner.
* `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actChalBindInvHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_runActChalBindInvWord`: strict-PPT certificates
  for the inverter handler and its budget-bounded closed runner.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Word-level Sim-Ext handler and runner (`actChalBindSimExtHandlerWord`) -/

section SimExtHandler

/-- Word-level stateful `ACT-ChalBind` handler for `actChalBindSimExtAdvWord`, committing locally
to `dummyMsg = ⟨dummyNfSec n, dummyCtx n, 0⟩` and forwarding `clientSpend` simulations to the
external `Unit` port encoded with `encActSpendStmt`, truncated to
`proofBound n (ck.length + stmtWord.length)` bits. -/
def actChalBindSimExtHandlerWord (cfg : WordActConfig) (proofBound : ℕ → ℕ → ℕ)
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
      let r ← ProbOracleComp.sample (cfg.com.openSample n)
      let c := cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r
      let pf ← ProbOracleComp.sample (cfg.issueSys.simulate n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩))
      if !cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf then
        pure (encSilentOption encActClientIssueReply none, st)
      else do
        let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
        let σ ← ProbOracleComp.sample (cfg.sig.sign sk (cfg.tag n ck c attr))
        if !cfg.sig.verify pk (cfg.tag n ck c attr) σ then
          pure (encSilentOption encActClientIssueReply none, st)
        else
          let tInit := if cfg.proofFreeIssue then 0 else c₀
          let xInit := if cfg.proofFreeIssue then c₀ else 0
          let tid := st.tokens.length
          let tok : ActSimToken wordActCarriers :=
            ⟨0, ctxIss, dummyNfSec n, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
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
          let nfSec ← ProbOracleComp.sample (cfg.nfSecretGen n)
          let rNext ← ProbOracleComp.sample (cfg.com.openSample n)
          let tNext := ht.t + ht.x - debit
          let cNext := cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) rNext
          let nf := cfg.deriveNf n nfSec
          let stmtWord := encActSpendStmt ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let pf ← List.take (proofBound n (ck.length + stmtWord.length)) <$>
            ProbOracleComp.query ((), stmtWord)
          let psid := st.pendingSpends.length
          let st' : ActChalBindSimState wordActCarriers :=
            { st with
              tokens := st.tokens.set tid none
              pendingSpends :=
                st.pendingSpends ++ [some ⟨0, ht.ctxIss, dummyNfSec n, tNext, cNext⟩]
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
            ⟨0, hps.ctxIss, dummyNfSec n, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
          pure (encSilentOption encNat (some tid),
            { st with
              pendingSpends := st.pendingSpends.set psid none
              tokens := st.tokens ++ [some tok'] })
        else
          pure (encSilentOption encNat none, st)

/-- `actChalBindSimExtHandlerWord` is uniform strict oracle PPT whenever `proofBound`, `dummyNfSec`,
and `dummyCtx` are polynomial-time. -/
theorem isOraclePPTOn_actChalBindSimExtHandlerWord (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) (encProd encBits encBits))
        encUnit encActChalBindSimState)
      (encProd encBits encActChalBindSimState)
      (fun ⟨caller, req, st⟩ =>
        actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx
          caller.1.1 caller.1.2 caller.2.1 caller.2.2 req st) := by
  have _ := cfg.com.openSample_ppt
  dsimp only [actChalBindSimExtHandlerWord, encHandlerCall]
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

/-- Uniform strict oracle-PPT runner for `actChalBindSimExtHandlerWord` via budget-bounded state
growth. -/
theorem isOraclePPTOn_runActChalBindSimExtWord (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPTOn (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encActChalBindOutput encActChalBindSimState)
      (fun c =>
        let vk? : Option (List Bool) := match mode with | .pub => some c.2.1 | .priv => none
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx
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
  obtain ⟨dnc, dnd, hdnc⟩ := hdNf.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hdnc
  obtain ⟨dcc, dcd, hdcc⟩ := hdCtx.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hdcc
  obtain ⟨rc, rd, hrc⟩ := cfg.com.openSample_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hrc
  obtain ⟨ec, ed, hec⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  simp only [Unlinkability.encSecWordTriple, encUnary_apply, List.length_replicate, encBits_apply,
    length_encProd] at hec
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
  let nfCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    dnc * (c.1.1 + 1) ^ dnd + nc * (c.1.1 + 1) ^ nd
  let maxC (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := mc * (c.1.1 + 1) ^ md
  let nfOutCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    dfc * (2 * c.1.1 + nfCap c + 2) ^ dfd
  let dMsgCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    2 * (dnc * (c.1.1 + 1) ^ dnd) + 2 * (dcc * (c.1.1 + 1) ^ dcd) + 4
  let rCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ := rc * (c.1.1 + 1) ^ rd
  let comCap (c : (ℕ × List Bool) × (List Bool × List Bool)) : ℕ :=
    ec * (4 * c.1.1 + 4 * c.1.2.length + 4 * dMsgCap c + 4 * rCap c + 12) ^ ed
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
      actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx
        c.1.1 c.1.2 c.2.1 c.2.2 req st)
    (prepare := prepare) (initial := fun _ => ⟨[], [], [], [], []⟩)
    (budget := budget) (growth := growth) hprep
    (isOraclePPTOn_actChalBindSimExtHandlerWord cfg hproofBound hdNf hdCtx)
    (ComputableInPolyTime.const _) hbud
    (fun c => (hqb (prepare c)).1) (fun c => (hqb (prepare c)).2)
    (fun c _ st => ActChalBindStateBounded (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c) st)
    (fun c => actChalBindStateBounded_empty _ _ _ _ _ _)
    (by
      dsimp only [growth, sigCap, tagCap, comCap, rCap, dMsgCap, nfOutCap, maxC, nfCap, D]
      growth_poly [hpoly_bud])
    (fun c _ req st _ hreq hinv res hres => ?_)
  have hD : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D c :=
    (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
  have hmaxC : (encNat (cfg.maxCredit c.1.1)).length ≤ maxC c := hmc c.1.1
  have hzeroCid : (encNat 0).length ≤ 1 := by decide
  have hdNfLen : (dummyNfSec c.1.1).length ≤ nfCap c := Nat.le_add_right_of_le (hdnc c.1.1)
  have hdummyComLen : ∀ r ∈ (ProbComp.eval (cfg.com.openSample c.1.1)).support,
      (cfg.com.eval c.1.1 c.1.2
        (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩) r).length ≤ comCap c := by
    intro r hr
    have hrL : r.length ≤ rCap c := hrc c.1.1 r hr
    have hdNfL : (dummyNfSec c.1.1).length ≤ dnc * (c.1.1 + 1) ^ dnd := hdnc c.1.1
    have hdCtxL : (dummyCtx c.1.1).length ≤ dcc * (c.1.1 + 1) ^ dcd := hdcc c.1.1
    have h0L : (encNat 0).length = 0 := rfl
    have hmsgL : (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩).length ≤ dMsgCap c := by
      dsimp only [dMsgCap]; enc_len [encActComMsg_apply]
    exact (hec (c.1.1, c.1.2, _, r)).trans
      (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left (by dsimp only [comCap]; omega) ed))
  dsimp only [actChalBindSimExtHandlerWord] at hres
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
      supp_cases hres [OracleComp.support] with ⟨r, hr, pf, _, hres⟩
      have hcLen := hdummyComLen r ((ProbOracleComp.support_sample _).subset hr)
      rcases hres with ⟨_, rfl⟩ | ⟨_, σ, hσ, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact ⟨hinv, Nat.le_add_right _ _⟩
      · exact ⟨hinv, Nat.le_add_right _ _⟩
      · have htagLen : (cfg.tag c.1.1 c.1.2
            (cfg.com.eval c.1.1 c.1.2 (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩) r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤ tagCap c := by
          have h1 := htc (c.1.1, c.1.2,
            cfg.com.eval c.1.1 c.1.2 (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩) r,
            actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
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
          have h1 := hsc (c.2.2, cfg.tag c.1.1 c.1.2
            (cfg.com.eval c.1.1 c.1.2 (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩) r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
            ((ProbOracleComp.support_sample _).subset hσ)
          dsimp only [sigCap]
          refine Nat.le_add_left_of_le (h1.trans
            (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd)))
          dsimp only; omega
        refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
            fun hm => ?_, hinv.pending_ok⟩, ?_⟩
        · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
          exact ⟨hzeroCid, hcomp, hdNfLen, htInitLen, hxInitLen, hcLen, hsigLen⟩
        · have hlen := length_encActChalBindSimState_addToken st
            ⟨0, ctxIss, dummyNfSec c.1.1, if cfg.proofFreeIssue then 0 else c₀,
              if cfg.proofFreeIssue then c₀ else 0, cfg.proofFreeIssue,
              cfg.com.eval c.1.1 c.1.2 (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩) r, σ⟩
            (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c)
            hzeroCid hcomp hdNfLen htInitLen hxInitLen hcLen hsigLen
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
        · obtain ⟨_, hhtCtx, _, _, _, _, _⟩ := hinv.tokens_ok ht (List.mem_of_getElem? hget)
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hguard
          have hdebLen : (encNat debit).length ≤ maxC c :=
            (length_encNat_mono hguard.1).trans hmaxC
          have htNextLen : (encNat (ht.t + ht.x - debit)).length ≤ maxC c :=
            (length_encNat_mono hguard.2.2).trans hmaxC
          supp_cases hres [OracleComp.support] with ⟨nfSec, hnfSec, rNext, hrNext, _, _, rfl⟩
          have hnfLen : nfSec.length ≤ nfCap c :=
            Nat.le_add_left_of_le
              (hnc c.1.1 nfSec ((ProbOracleComp.support_sample _).subset hnfSec))
          have hcNLen := hdummyComLen rNext ((ProbOracleComp.support_sample _).subset hrNext)
          have hnfOut : (cfg.deriveNf c.1.1 nfSec).length ≤ nfOutCap c :=
            (hdf (c.1.1, nfSec)).trans
              (Nat.mul_le_mul_left dfc (Nat.pow_le_pow_left (by dsimp only; omega) dfd))
          refine ⟨⟨fun tok hmem => hinv.tokens_ok tok (mem_of_mem_set_none hmem),
            fun hps hmem => (List.mem_append.mp hmem).elim (hinv.pending_ok hps)
              fun hm => ?_⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hzeroCid, hhtCtx, hdNfLen, htNextLen, hcNLen⟩
          · have hlen := length_encActChalBindSimState_clientSpend st tid ht hget
              ⟨0, ht.ctxIss, dummyNfSec c.1.1, ht.t + ht.x - debit,
                cfg.com.eval c.1.1 c.1.2
                  (encActComMsg ⟨dummyNfSec c.1.1, dummyCtx c.1.1, 0⟩) rNext⟩
              (cfg.deriveNf c.1.1 nfSec) chal debit (D c) (nfCap c) (nfOutCap c)
              1 (comCap c) (maxC c) hzeroCid hhtCtx hdNfLen htNextLen hcNLen hnfOut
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
          obtain ⟨hcid, hctx, _, htN, hcN⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
          have hrefLen : (encNat resp.refund).length ≤ maxC c := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact (length_encNat_mono hguard.1).trans hmaxC
          have hsigLen : resp.sig.length ≤ sigCap c := Nat.le_add_right_of_le hcomp
          refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
              fun hm => ?_,
            fun p hp => hinv.pending_ok p (mem_of_mem_set_none hp)⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hzeroCid, hctx, hdNfLen, htN, hrefLen, hcN, hsigLen⟩
          · have hlen := length_encActChalBindSimState_clientFinalize st psid hps hget
              ⟨0, hps.ctxIss, dummyNfSec c.1.1, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
              (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c)
              hzeroCid hctx hdNfLen htN hrefLen hcN hsigLen
            dsimp only [growth]; omega
        · supp_cases hres [OracleComp.support]; exact ⟨hinv, Nat.le_add_right _ _⟩

end SimExtHandler

/-! ### 2. Closed word-level inverter handler and runner (`actChalBindInvHandlerWord`) -/

section InvHandler

/-- Closed `ProbComp` word-level stateful `ACT-ChalBind` handler for `actChalBindInverterWord`,
planting `nfStar` at honest spend index `jStar` and simulating all spend proofs locally via
`cfg.spendSys.simulate`. -/
def actChalBindInvHandlerWord (cfg : WordActConfig)
    (dummyNfSec dummyCtx : ℕ → List Bool)
    (n : ℕ) (ck pk sk : List Bool) (jStar : ℕ) (nfStar : List Bool)
    (req : Unit × List Bool) (st : ActChalBindSimState wordActCarriers) :
    ProbComp (List Bool × ActChalBindSimState wordActCarriers) :=
  match actChalBindQueryDecoder.decode req.2 with
  | .issue ireq c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀ &&
        cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof) then
      pure (encSilentOption encActIssueResponse none, st)
    else do
      let σ ← cfg.sig.sign sk (cfg.tag n ck ireq.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss))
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
          let σ ← cfg.sig.sign sk (cfg.tag n ck refSt.cNext ⟨false, amount, refSt.ctxIss⟩)
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩), st')
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀) then
      pure (encSilentOption encActClientIssueReply none, st)
    else do
      let r ← cfg.com.openSample n
      let c := cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r
      let pf ← cfg.issueSys.simulate n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩)
      if !cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf then
        pure (encSilentOption encActClientIssueReply none, st)
      else do
        let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
        let σ ← cfg.sig.sign sk (cfg.tag n ck c attr)
        if !cfg.sig.verify pk (cfg.tag n ck c attr) σ then
          pure (encSilentOption encActClientIssueReply none, st)
        else
          let tInit := if cfg.proofFreeIssue then 0 else c₀
          let xInit := if cfg.proofFreeIssue then c₀ else 0
          let tid := st.tokens.length
          let tok : ActSimToken wordActCarriers :=
            ⟨0, ctxIss, dummyNfSec n, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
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
          let nf ← if st.honestNullifiers.length = jStar then pure nfStar
                   else cfg.deriveNf n <$> cfg.nfSecretGen n
          let rNext ← cfg.com.openSample n
          let tNext := ht.t + ht.x - debit
          let cNext := cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) rNext
          let pf ← cfg.spendSys.simulate n ck
            (encActSpendStmt ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩)
          let psid := st.pendingSpends.length
          let st' : ActChalBindSimState wordActCarriers :=
            { st with
              tokens := st.tokens.set tid none
              pendingSpends :=
                st.pendingSpends ++ [some ⟨0, ht.ctxIss, dummyNfSec n, tNext, cNext⟩]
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
            ⟨0, hps.ctxIss, dummyNfSec n, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
          pure (encSilentOption encNat (some tid),
            { st with
              pendingSpends := st.pendingSpends.set psid none
              tokens := st.tokens ++ [some tok'] })
        else
          pure (encSilentOption encNat none, st)

/-- Caller encoding for `actChalBindInvHandlerWord`: `(((n, nfStar), jStar), (ck, (pk, sk)))`. -/
abbrev encActChalBindInvCaller :
    (((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) ↪ List Bool :=
  encProd (encProd (encProd encUnary encBits) encUnary)
    (encProd encBits (encProd encBits encBits))

/-- `actChalBindInvHandlerWord` is uniform strict PPT whenever `dummyNfSec` and `dummyCtx` are
polynomial-time. -/
theorem isPPTOn_actChalBindInvHandlerWord (cfg : WordActConfig)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits) :
    IsPPTOn
      (encHandlerCall encActChalBindInvCaller encUnit encActChalBindSimState)
      (encProd encBits encActChalBindSimState)
      (fun ⟨c, req, st⟩ =>
        actChalBindInvHandlerWord cfg dummyNfSec dummyCtx
          c.1.1.1 c.2.1 c.2.2.1 c.2.2.2 c.1.2 c.1.1.2 req st) := by
  have _ := cfg.com.openSample_ppt
  dsimp only [actChalBindInvHandlerWord, encHandlerCall, encActChalBindInvCaller]
  refine isPPTOn_actChalBindQueryCases
    (q := fun p : (((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) ×
        (Unit × List Bool) × ActChalBindSimState wordActCarriers =>
        actChalBindQueryDecoder.decode p.2.1.2)
    (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt
  · realize_ppt

/-- Uniform strict-PPT closed runner for `actChalBindInvHandlerWord` via budget-bounded state
growth. -/
theorem isPPTOn_runActChalBindInvWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsPPTOn encActChalBindInvCaller (encProd encActChalBindOutput encActChalBindSimState)
      (fun c =>
        let vk? : Option (List Bool) := match mode with | .pub => some c.2.2.1 | .priv => none
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx
              c.1.1.1 c.2.1 c.2.2.1 c.2.2.2 c.1.2 c.1.1.2))
          (A c.1.1.1 (encActKeyInput (c.2.1, c.2.2.1, vk?)))).run ⟨[], [], [], [], []⟩) := by
  let prepare (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) :
      ℕ × List Bool :=
    let vk? : Option (List Bool) := match mode with | .pub => some c.2.2.1 | .priv => none
    (c.1.1.1, encActKeyInput (c.2.1, c.2.2.1, vk?))
  have hprep : ComputableInPolyTime prepare encActChalBindInvCaller (encProd encUnary encBits) := by
    cases mode <;> (dsimp only [prepare, encActChalBindInvCaller]; realize_ppt)
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  let budget (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    qC * ((encProd encUnary encBits (prepare c)).length + 1) ^ qD
  have hword : ComputableInPolyTime (fun c => encProd encUnary encBits (prepare c))
      encActChalBindInvCaller encBits := hprep.of_enc_eq fun _ => rfl
  have hbud : ComputableInPolyTime budget encActChalBindInvCaller encUnary := by
    dsimp only [budget]; fun_prop
  obtain ⟨dc, dd, hdec⟩ := actChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  obtain ⟨dnc, dnd, hdnc⟩ := hdNf.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hdnc
  obtain ⟨dcc, dcd, hdcc⟩ := hdCtx.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hdcc
  obtain ⟨rc, rd, hrc⟩ := cfg.com.openSample_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hrc
  obtain ⟨ec, ed, hec⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  simp only [Unlinkability.encSecWordTriple, encUnary_apply, List.length_replicate, encBits_apply,
    length_encProd] at hec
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
  let D (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    dc * (budget c + 1) ^ dd
  let nfCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    dnc * (c.1.1.1 + 1) ^ dnd + nc * (c.1.1.1 + 1) ^ nd
  let maxC (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    mc * (c.1.1.1 + 1) ^ md
  let nfOutCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    c.1.1.2.length + dfc * (2 * c.1.1.1 + nfCap c + 2) ^ dfd
  let dMsgCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    2 * (dnc * (c.1.1.1 + 1) ^ dnd) + 2 * (dcc * (c.1.1.1 + 1) ^ dcd) + 4
  let rCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    rc * (c.1.1.1 + 1) ^ rd
  let comCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    ec * (4 * c.1.1.1 + 4 * c.2.1.length + 4 * dMsgCap c + 4 * rCap c + 12) ^ ed
  let tagCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    tc * (2 * c.1.1.1 + 2 * c.2.1.length + 2 * comCap c + 2 * maxC c + D c + 12) ^ td
  let sigCap (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    D c + sc * (2 * c.2.2.2.length + tagCap c + 2) ^ sd
  let growth (c : ((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) : ℕ :=
    32 * (D c + nfCap c + nfOutCap c + 1 + comCap c + sigCap c + maxC c) + 128
  have hpoly_bud : PolyBounded (fun c => (encActChalBindInvCaller c).length) budget := by
    have hpb := hbud.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using hpb
  refine isPPTOn_run_interpret_preprocess_of_budget (input := encActChalBindInvCaller)
    (operationEncoding := encUnit) (stateEncoding := encActChalBindSimState)
    (handler := fun c req st =>
      actChalBindInvHandlerWord cfg dummyNfSec dummyCtx
        c.1.1.1 c.2.1 c.2.2.1 c.2.2.2 c.1.2 c.1.1.2 req st)
    (prepare := prepare) (initial := fun _ => ⟨[], [], [], [], []⟩)
    (budget := budget) (growth := growth) hA.on hprep
    (isPPTOn_actChalBindInvHandlerWord cfg hdNf hdCtx)
    (ComputableInPolyTime.const _) hbud
    (fun c => (hqb (prepare c)).1) (fun c => (hqb (prepare c)).2)
    (fun c _ st => ActChalBindStateBounded (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c) st)
    (fun c => actChalBindStateBounded_empty _ _ _ _ _ _)
    (by
      dsimp only [growth, sigCap, tagCap, comCap, rCap, dMsgCap, nfOutCap, maxC, nfCap, D]
      growth_poly [hpoly_bud])
    (fun c _ req st _ hreq hinv res hres => ?_)
  have hD : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D c :=
    (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
  have hmaxC : (encNat (cfg.maxCredit c.1.1.1)).length ≤ maxC c := hmc c.1.1.1
  have hzeroCid : (encNat 0).length ≤ 1 := by decide
  have hdNfLen : (dummyNfSec c.1.1.1).length ≤ nfCap c := Nat.le_add_right_of_le (hdnc c.1.1.1)
  have hdummyComLen : ∀ r ∈ (ProbComp.eval (cfg.com.openSample c.1.1.1)).support,
      (cfg.com.eval c.1.1.1 c.2.1
        (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r).length ≤ comCap c := by
    intro r hr
    have hrL : r.length ≤ rCap c := hrc c.1.1.1 r hr
    have hdNfL : (dummyNfSec c.1.1.1).length ≤ dnc * (c.1.1.1 + 1) ^ dnd := hdnc c.1.1.1
    have hdCtxL : (dummyCtx c.1.1.1).length ≤ dcc * (c.1.1.1 + 1) ^ dcd := hdcc c.1.1.1
    have h0L : (encNat 0).length = 0 := rfl
    have hmsgL : (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩).length ≤ dMsgCap c := by
      dsimp only [dMsgCap]; enc_len [encActComMsg_apply]
    exact (hec (c.1.1.1, c.2.1, _, r)).trans
      (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left (by dsimp only [comCap]; omega) ed))
  dsimp only [actChalBindInvHandlerWord] at hres
  cases hq : actChalBindQueryDecoder.decode req.2 with
  | issue ireq c₀ ctxIss =>
    simp only [hq] at hres
    split_ifs at hres
    · supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
    · supp_cases hres with ⟨_, _, rfl⟩; exact ⟨hinv, Nat.le_add_right _ _⟩
  | spend sreq ctxIss chal =>
    simp only [hq] at hres
    have hcomp := length_spend_of_encActChalBindQuery_le (hq ▸ hD)
    split_ifs at hres
    · supp_cases hres
      refine ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, ?_⟩
      have hlen := length_encActChalBindSimState_spend st sreq.cNext ctxIss (D c) hcomp.1 hcomp.2
      dsimp only [growth]; omega
    · supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
  | refund rid amount =>
    simp only [hq] at hres
    cases hget : st.pendingRef[rid]? with
    | none => simp only [hget] at hres; supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
      | some refSt =>
        simp only [hget] at hres
        have hlen := length_encActChalBindSimState_clearRef st rid refSt hget
        split_ifs at hres
        · supp_cases hres
          exact ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, hlen.trans (Nat.le_add_right _ _)⟩
        · supp_cases hres with ⟨_, _, rfl⟩
          exact ⟨⟨hinv.tokens_ok, hinv.pending_ok⟩, hlen.trans (Nat.le_add_right _ _)⟩
  | clientIssue c₀ ctxIss =>
    simp only [hq] at hres
    have hcomp := length_clientIssue_of_encActChalBindQuery_le (hq ▸ hD)
    by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit c.1.1.1) &&
        actValidInitCredit (cfg.toTyped c.1.1.1 c.2.1) c₀)) = true
    · rw [ite_eq_left hguard] at hres
      supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
    · rw [ite_eq_right hguard] at hres
      have hc₀ : c₀ ≤ cfg.maxCredit c.1.1.1 := by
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
      supp_cases hres with ⟨r, hr, pf, _, hres⟩
      have hcLen := hdummyComLen r hr
      by_cases hv : (!cfg.issueSys.verify c.1.1.1 c.2.1 (encActIssueStmt ⟨ctxIss, c₀,
          cfg.com.eval c.1.1.1 c.2.1 (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r⟩)
          pf) = true
      · rw [ite_eq_left hv] at hres
        supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
      · rw [ite_eq_right hv] at hres
        supp_cases hres with ⟨σ, hσ, hres⟩
        by_cases hsv : (!cfg.sig.verify c.2.2.1 (cfg.tag c.1.1.1 c.2.1
            (cfg.com.eval c.1.1.1 c.2.1 (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ) = true
        · rw [ite_eq_left hsv] at hres
          supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hsv] at hres
          supp_cases hres
          have htagLen : (cfg.tag c.1.1.1 c.2.1
              (cfg.com.eval c.1.1.1 c.2.1
                (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r)
              (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤ tagCap c := by
            have h1 := htc (c.1.1.1, c.2.1,
              cfg.com.eval c.1.1.1 c.2.1
                (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r,
              actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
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
            have h1 := hsc (c.2.2.2, cfg.tag c.1.1.1 c.2.1
              (cfg.com.eval c.1.1.1 c.2.1
                (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r)
              (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ hσ
            dsimp only [sigCap]
            refine Nat.le_add_left_of_le (h1.trans
              (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd)))
            dsimp only; omega
          refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
              fun hm => ?_, hinv.pending_ok⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hzeroCid, hcomp, hdNfLen, htInitLen, hxInitLen, hcLen, hsigLen⟩
          · have hlen := length_encActChalBindSimState_addToken st
              ⟨0, ctxIss, dummyNfSec c.1.1.1, if cfg.proofFreeIssue then 0 else c₀,
                if cfg.proofFreeIssue then c₀ else 0, cfg.proofFreeIssue,
                cfg.com.eval c.1.1.1 c.2.1
                  (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) r, σ⟩
              (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c)
              hzeroCid hcomp hdNfLen htInitLen hxInitLen hcLen hsigLen
            dsimp only [growth]; omega
  | clientSpend tid chal debit =>
    simp only [hq] at hres
    have hcomp := length_clientSpend_of_encActChalBindQuery_le (hq ▸ hD)
    cases hget : st.tokens[tid]? with
    | none => simp only [hget] at hres; supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
      | some ht =>
        simp only [hget] at hres
        by_cases hguard : (!decide (debit ≤ cfg.maxCredit c.1.1.1 ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit c.1.1.1)) = true
        · rw [ite_eq_left hguard] at hres
          supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hguard] at hres
          obtain ⟨_, hhtCtx, _, _, _, _, _⟩ := hinv.tokens_ok ht (List.mem_of_getElem? hget)
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hguard
          have hdebLen : (encNat debit).length ≤ maxC c :=
            (length_encNat_mono hguard.1).trans hmaxC
          have htNextLen : (encNat (ht.t + ht.x - debit)).length ≤ maxC c :=
            (length_encNat_mono hguard.2.2).trans hmaxC
          split_ifs at hres
          · supp_cases hres with ⟨rNext, hrNext, _, _, rfl⟩
            have hnfOut : c.1.1.2.length ≤ nfOutCap c := by dsimp only [nfOutCap]; omega
            have hcNLen := hdummyComLen rNext hrNext
            refine ⟨⟨fun tok hmem => hinv.tokens_ok tok (mem_of_mem_set_none hmem),
              fun hps hmem => (List.mem_append.mp hmem).elim (hinv.pending_ok hps)
                fun hm => ?_⟩, ?_⟩
            · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
              exact ⟨hzeroCid, hhtCtx, hdNfLen, htNextLen, hcNLen⟩
            · have hlen := length_encActChalBindSimState_clientSpend st tid ht hget
                ⟨0, ht.ctxIss, dummyNfSec c.1.1.1, ht.t + ht.x - debit,
                  cfg.com.eval c.1.1.1 c.2.1
                    (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) rNext⟩
                c.1.1.2 chal debit (D c) (nfCap c) (nfOutCap c)
                1 (comCap c) (maxC c) hzeroCid hhtCtx hdNfLen htNextLen hcNLen hnfOut
                hhtCtx hcomp hdebLen
              dsimp only [growth]; omega
          · supp_cases hres with ⟨nf, ⟨nfSec, hnfSec, rfl⟩, rNext, hrNext, _, _, rfl⟩
            have hnfLen : nfSec.length ≤ nfCap c :=
              Nat.le_add_left_of_le (hnc c.1.1.1 nfSec hnfSec)
            have hnfOut : (cfg.deriveNf c.1.1.1 nfSec).length ≤ nfOutCap c := by
              dsimp only [nfOutCap]
              exact Nat.le_add_left_of_le ((hdf (c.1.1.1, nfSec)).trans
                (Nat.mul_le_mul_left dfc (Nat.pow_le_pow_left (by dsimp only; omega) dfd)))
            have hcNLen := hdummyComLen rNext hrNext
            refine ⟨⟨fun tok hmem => hinv.tokens_ok tok (mem_of_mem_set_none hmem),
              fun hps hmem => (List.mem_append.mp hmem).elim (hinv.pending_ok hps)
                fun hm => ?_⟩, ?_⟩
            · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
              exact ⟨hzeroCid, hhtCtx, hdNfLen, htNextLen, hcNLen⟩
            · have hlen := length_encActChalBindSimState_clientSpend st tid ht hget
                ⟨0, ht.ctxIss, dummyNfSec c.1.1.1, ht.t + ht.x - debit,
                  cfg.com.eval c.1.1.1 c.2.1
                    (encActComMsg ⟨dummyNfSec c.1.1.1, dummyCtx c.1.1.1, 0⟩) rNext⟩
                (cfg.deriveNf c.1.1.1 nfSec) chal debit (D c) (nfCap c) (nfOutCap c)
                1 (comCap c) (maxC c) hzeroCid hhtCtx hdNfLen htNextLen hcNLen hnfOut
                hhtCtx hcomp hdebLen
              dsimp only [growth]; omega
  | clientFinalize psid resp =>
    simp only [hq] at hres
    have hcomp := length_clientFinalize_of_encActChalBindQuery_le (hq ▸ hD)
    cases hget : st.pendingSpends[psid]? with
    | none => simp only [hget] at hres; supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
    | some slot =>
      cases slot with
      | none => simp only [hget] at hres; supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩
      | some hps =>
        simp only [hget] at hres
        split_ifs at hres with hguard
        · supp_cases hres
          obtain ⟨hcid, hctx, _, htN, hcN⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
          have hrefLen : (encNat resp.refund).length ≤ maxC c := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact (length_encNat_mono hguard.1).trans hmaxC
          have hsigLen : resp.sig.length ≤ sigCap c := Nat.le_add_right_of_le hcomp
          refine ⟨⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok)
              fun hm => ?_,
            fun p hp => hinv.pending_ok p (mem_of_mem_set_none hp)⟩, ?_⟩
          · rw [List.mem_singleton, Option.some.injEq] at hm; subst hm
            exact ⟨hzeroCid, hctx, hdNfLen, htN, hrefLen, hcN, hsigLen⟩
          · have hlen := length_encActChalBindSimState_clientFinalize st psid hps hget
              ⟨0, hps.ctxIss, dummyNfSec c.1.1.1, hps.tNext, resp.refund, false, hps.cNext,
                resp.sig⟩
              (D c) (nfCap c) 1 (comCap c) (sigCap c) (maxC c)
              hzeroCid hctx hdNfLen htN hrefLen hcN hsigLen
            dsimp only [growth]; omega
        · supp_cases hres; exact ⟨hinv, Nat.le_add_right _ _⟩

end InvHandler

end Cslib.Crypto.AnonymousToken.MintPresent
