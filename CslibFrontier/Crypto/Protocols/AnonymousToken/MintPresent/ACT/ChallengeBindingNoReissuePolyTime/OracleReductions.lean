/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissuePolyTime.State
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Oracle-Calling Reduction Witnesses for `ACT-ChalBind-NoReissue`

Provides uniform strict oracle-PPT word-level realizations and exact `PMF` law equalities for the
two oracle-calling reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/ChallengeBindingNoReissue/Hops.lean`:

1. `actNoReissueSimExtAdvWord` (`actNoReissueSimExtAdv`): simulation-extractability adversary
   against `simExtractFailWordGame`.
2. `actNoReissueSigForgerWord` (`actNoReissueSigForger`): EUF-CMA signature forger against
   `cfg.sig.eufCmaGame`.

Re-exported publicly by
`CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissuePolyTime`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSimExtAdvWord`: word-level simulation-
  extractability adversary.
* `Cslib.Crypto.AnonymousToken.MintPresent.findActNoReissueSigForgery`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSigForgerWord`: word-level EUF-CMA forger.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actNoReissueSimExtAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actNoReissueSigForgerWord`: uniform strict
  oracle-PPT efficiency certificates.
* `eval_simExtractFailWordGame_actNoReissueSimExtAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_eufCmaGame_actNoReissueSigForgerWord_eq`: exact
  `PMF` law equalities against the typed reductions averaged over `ck ← cfg.com.keyGen n`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Signature Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Reduction 1: Simulation-extractability adversary (`actNoReissueSimExtAdvWord`) -/

section SimExtAdv

/-- Word-level simulation-extractability adversary realizing `actNoReissueSimExtAdv` against
`simExtractFailWordGame`: samples `(pk, sk) ← cfg.sig.keyGen n`, runs `A` via
`actNoReissueSimExtHandlerWord`, and returns `st.pickFresh (cfg.toTyped n ck) pk out`. -/
@[expose] def actNoReissueSimExtAdvWord (cfg : WordActConfig) (proofBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool) :
    FunctionOracleComp Unit
      (Option (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
        List Bool)) := do
  let (pk, sk) ← ProbOracleComp.sample (cfg.sig.keyGen n)
  let vk? : Option (List Bool) := match mode with | .pub => some pk | .priv => none
  let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
  let (out, st) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (actNoReissueSimExtHandlerWord cfg proofBound n ck dm pk sk))
    (A n (encActKeyInput (ck, pk, vk?)))).run actNoReissueInitState
  return st.pickFresh (cfg.toTyped n ck) pk out

/-- `actNoReissueSimExtAdvWord` is uniform strict oracle PPT whenever `proofBound`, `dummyNfSec`,
and `dummyCtx` are polynomial-time and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actNoReissueSimExtAdvWord (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPT (encSilentOption (encProd encActSpendStmt encBits))
      (actNoReissueSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) := by
  obtain ⟨dc, dd, hdec⟩ := actChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  obtain ⟨cR, dR, cCom, dCom, cNf, dNf, cDer, dDer, cTag, dTag, cSign, dSign, cMax, dMax,
    hR, hCom, hNf, hDer, hTag, hSign, hMax⟩ := wordActConfig_primitive_length_bounds cfg
  let encCaller :=
    encProd (encProd encUnary encBits) (encProd encActComMsg (encProd encBits encBits))
  let prepare (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ × List Bool :=
    let vk? : Option (List Bool) := match mode with | .pub => some a.2.2.1 | .priv => none
    (a.1.1, encActKeyInput (a.1.2, a.2.2.1, vk?))
  have hprep : ComputableInPolyTime prepare encCaller (encProd encUnary encBits) := by
    cases mode <;> (dsimp only [prepare, encCaller]; realize_ppt)
  let Q (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    qC * ((encProd encUnary encBits (prepare a)).length + 1) ^ qD
  have hQ_poly : ComputableInPolyTime Q encCaller encUnary := by
    have hw : ComputableInPolyTime (fun a => encProd encUnary encBits (prepare a))
        encCaller encBits := hprep.of_enc_eq fun _ => rfl
    dsimp only [Q]
    fun_prop
  let B (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ := (encCaller a).length
  let D (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ := dc * (Q a + 1) ^ dd
  let B_r (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ := cR * (B a + 1) ^ dR
  let B_com (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    D a + cCom * (2 * B a + 2 * B a + 2 * B a + B_r a + 7) ^ dCom
  let B_der (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    cDer * (2 * B a + cNf * (B a + 1) ^ dNf + 3) ^ dDer
  let B_maxL (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ := cMax * (B a + 1) ^ dMax
  let B_tag (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    cTag * (2 * B a + 2 * B a + 2 * B_com a + (2 * B_maxL a + D a + 5) + 7) ^ dTag
  let B_sig (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    D a + cSign * (2 * B a + B_tag a + 3) ^ dSign
  let growth (a : (ℕ × List Bool) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    64 * (D a + B_com a + B a + B_maxL a + B_sig a + B_r a + B_der a + B a + D a + 8)
  have hQ_pb : PolyBounded (fun a => (encCaller a).length) Q := by
    have hw : ComputableInPolyTime (fun a => encProd encUnary encBits (prepare a))
        encCaller encBits := hprep.of_enc_eq fun _ => rfl
    have hwl := hw.polyBounded_length
    dsimp only [Q]
    growth_poly
  have hgrowth_pb : PolyBounded (fun a => (encCaller a).length) growth := by
    dsimp only [growth, B_sig, B_tag, B_maxL, B_der, B_com, B_r, D, B]
    growth_poly
  have hrun := hA.on.run_interpret_preprocess_open_of_budget (External := Unit)
    (input := encCaller) (operationEncoding := encUnit) (stateEncoding := encActNoReissueState)
    (handler := fun a req st =>
      actNoReissueSimExtHandlerWord cfg proofBound a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2 req st)
    (prepare := prepare) (initial := fun _ => actNoReissueInitState)
    (budget := Q) (growth := growth)
    hprep (isOraclePPTOn_actNoReissueSimExtHandlerWord cfg hproofBound)
    (ComputableInPolyTime.const _) hQ_poly
    (fun a => (hqb (prepare a)).1) (fun a => (hqb (prepare a)).2)
    (fun a _ st => ActNoReissueEntryBound (D a) (B_com a) (B a) (cfg.maxCredit a.1.1) st)
    (fun a => actNoReissueEntryBound_init _ _ _ _) hgrowth_pb
    (fun a _ req st _ hw hinv res hres => by
      have hB_n : a.1.1 ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_ck : a.1.2.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_dm : (encActComMsg a.2.1).length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_dmNf : a.2.1.nfSec.length ≤ B a := by
        dsimp only [B, encCaller]; enc_len [encActComMsg_apply]
      have hB_pk : a.2.2.1.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_sk : a.2.2.2.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hD_q : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D a :=
        (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
      have hmax_le : (encNat (cfg.maxCredit a.1.1)).length ≤ B_maxL a :=
        (hMax a.1.1).trans (Nat.mul_le_mul_left cMax (Nat.pow_le_pow_left (by omega) dMax))
      have halloc : ∀ r, r ∈ (ProbComp.eval (cfg.com.openSample a.1.1)).support →
          r.length ≤ B_r a ∧
          (cfg.com.eval a.1.1 a.1.2 (encActComMsg a.2.1) r).length ≤ B_com a := by
        intro r hr
        have hrL : r.length ≤ B_r a :=
          (hR a.1.1 r hr).trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
        have hce : (cfg.com.eval a.1.1 a.1.2 (encActComMsg a.2.1) r).length ≤ B_com a :=
          ((hCom a.1.1 a.1.2 (encActComMsg a.2.1) r).trans
            (Nat.mul_le_mul_left cCom (Nat.pow_le_pow_left (by omega) dCom))).trans
            (Nat.le_add_left _ _)
        exact ⟨hrL, hce⟩
      have hstep := actNoReissueState_growth_of_step
        (B_ctx := D a) (B_com := B_com a) (B_nf := B a) (B_max := cfg.maxCredit a.1.1)
        (B_sig := B_sig a) (B_r := B_r a) (B_der := B_der a) (B_pk := B a) (D := D a)
        le_rfl (by dsimp only [B_com]; omega) (by dsimp only [B_sig]; omega)
        (actChalBindQueryDecoder.decode req.2) hD_q a.2.2.1 hB_pk a.2.1.nfSec hB_dmNf
        cfg.proofFreeIssue st res.2 hinv ?_
      · refine ⟨hstep.1, hstep.2.trans ?_⟩
        dsimp only [growth]; omega
      · dsimp only [actNoReissueSimExtHandlerWord] at hres
        cases hff : st.firstFresh.isSome
        swap
        · simp only [hff, ↓reduceIte] at hres
          supp_cases hres [OracleComp.support]; exact Or.inl rfl
        · simp only [hff, Bool.false_eq_true, ↓reduceIte] at hres
          cases hq : actChalBindQueryDecoder.decode req.2 with
          | issue _ _ _ =>
            simp only [hq] at hres; supp_cases hres [OracleComp.support]; exact Or.inl rfl
          | spend sreq ctxIss chal =>
            simp only [hq] at hres
            split_ifs at hres with h1 h2
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]
              exact Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, Or.inl rfl⟩)
            · supp_cases hres [OracleComp.support]
              have hdeb : sreq.debit ≤ cfg.maxCredit a.1.1 := by
                by_contra h
                exact h1 (by simp only [h, decide_false, Bool.false_and, Bool.not_false])
              exact Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, Or.inr ⟨hdeb, rfl⟩⟩)
          | refund rid amount =>
            simp only [hq] at hres
            rcases hget : st.base.pendingRef[rid]? with _ | _ | refSt <;>
              simp only [hget] at hres
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · split_ifs at hres with ha
              · supp_cases hres [OracleComp.support]
                exact Or.inr (Or.inr (Or.inl ⟨rid, amount, refSt, rfl, hget, Or.inl rfl⟩))
              · supp_cases hres [OracleComp.support] with ⟨σ, _, rfl⟩
                have hamt : amount ≤ cfg.maxCredit a.1.1 := by
                  by_contra h
                  exact ha (by simp only [h, decide_false, Bool.not_false])
                exact Or.inr (Or.inr (Or.inl ⟨rid, amount, refSt, rfl, hget,
                  Or.inr ⟨hamt, rfl⟩⟩))
          | clientIssue c₀ ctxIss =>
            simp only [hq] at hres
            by_cases hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit a.1.1) &&
                actValidInitCredit (cfg.toTyped a.1.1 a.1.2) c₀) = true
            · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
              have hc₀ : c₀ ≤ cfg.maxCredit a.1.1 := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                exact hg.1.2
              have hctxL : ctxIss.length ≤ D a := by
                rw [hq] at hD_q
                change (encActChalBindQuerySum (.inr (.inr (.inr (.inl (c₀, ctxIss)))))).length ≤
                  D a at hD_q
                enc_len [encActChalBindQuerySum] at hD_q
              supp_cases hres [OracleComp.support] with ⟨r, hr, pf, _, hres⟩
              have hr' := (ProbOracleComp.support_sample _).subset hr
              obtain ⟨hrL, hcL⟩ := halloc r hr'
              set c := cfg.com.eval a.1.1 a.1.2 (encActComMsg a.2.1) r
              by_cases hv1 :
                  cfg.issueSys.verify a.1.1 a.1.2 (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf = true
              · simp only [hv1, Bool.not_true, Bool.false_eq_true, false_and, not_false_eq_true,
                  true_and, false_or] at hres
                rcases hres with ⟨σ, hσ, hres⟩
                have hσ' := (ProbOracleComp.support_sample _).subset hσ
                by_cases hv2 : cfg.sig.verify a.2.2.1
                    (cfg.tag a.1.1 a.1.2 c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
                · simp only [hv2, Bool.not_true, Bool.false_eq_true, false_and, not_false_eq_true,
                    true_and, false_or] at hres
                  subst hres
                  have hdL : (encNat (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).delta).length ≤
                      B_maxL a := by
                    refine (length_encNat_mono ?_).trans hmax_le
                    cases cfg.proofFreeIssue
                    · exact Nat.zero_le _
                    · exact hc₀
                  have hattr : (encActTagAttr (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤
                      2 * B_maxL a + D a + 5 := by
                    have hctx' : (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).ctxIss = ctxIss := by
                      cases cfg.proofFreeIssue <;> rfl
                    enc_len [encActTagAttr_apply, hctx']
                  have htgt : (cfg.tag a.1.1 a.1.2 c
                      (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤ B_tag a := by
                    dsimp only [B_tag]
                    exact (hTag a.1.1 a.1.2 c _).trans
                      (Nat.mul_le_mul_left cTag (Nat.pow_le_pow_left (by omega) dTag))
                  have hσL : σ.length ≤ B_sig a := by
                    dsimp only [B_sig]
                    exact ((hSign a.2.2.2 _ σ hσ').trans
                      (Nat.mul_le_mul_left cSign (Nat.pow_le_pow_left (by omega) dSign))).trans
                      (Nat.le_add_left _ _)
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                    Or.inr (Or.inr ⟨σ, hσL, rfl⟩)⟩)))
                · simp only [hv2, Bool.not_false, true_and, not_true_eq_false, false_and,
                    or_false] at hres
                  subst hres
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                    Or.inr (Or.inl rfl)⟩)))
              · simp only [hv1, Bool.not_false, true_and, not_true_eq_false, false_and,
                  or_false] at hres
                subst hres
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                  Or.inl rfl⟩)))
            · simp only [hg, Bool.not_false, ↓reduceIte] at hres
              supp_cases hres [OracleComp.support]; exact Or.inl rfl
          | clientSpend tid chal debit =>
            simp only [hq] at hres
            rcases hget : st.base.tokens[tid]? with _ | _ | ht <;> simp only [hget] at hres
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · split_ifs at hres with hg
              · supp_cases hres [OracleComp.support]; exact Or.inl rfl
              · have hgd : debit ≤ cfg.maxCredit a.1.1 ∧
                    ht.t + ht.x - debit ≤ cfg.maxCredit a.1.1 := by
                  have hall : debit ≤ cfg.maxCredit a.1.1 ∧ debit ≤ ht.t + ht.x ∧
                      ht.t + ht.x - debit ≤ cfg.maxCredit a.1.1 := by
                    by_contra h
                    exact hg (by simp only [h, decide_false, Bool.not_false])
                  exact ⟨hall.1, hall.2.2⟩
                supp_cases hres [OracleComp.support] with ⟨nfSec, hnfSec, rNext, hrNext, pf, _, rfl⟩
                have hnfSec' := (ProbOracleComp.support_sample _).subset hnfSec
                have hrNext' := (ProbOracleComp.support_sample _).subset hrNext
                obtain ⟨hrL, hcL⟩ := halloc rNext hrNext'
                have hnfSecL : nfSec.length ≤ cNf * (B a + 1) ^ dNf :=
                  (hNf a.1.1 nfSec hnfSec').trans
                    (Nat.mul_le_mul_left cNf (Nat.pow_le_pow_left (by omega) dNf))
                have hderL : (cfg.deriveNf a.1.1 nfSec).length ≤ B_der a :=
                  (hDer a.1.1 nfSec).trans
                    (Nat.mul_le_mul_left cDer (Nat.pow_le_pow_left (by omega) dDer))
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tid, chal, debit, ht,
                  cfg.deriveNf a.1.1 nfSec, _, rNext, rfl, hget, hgd.1, hgd.2,
                  hderL, hcL, hrL, rfl⟩))))
          | clientFinalize psid resp =>
            simp only [hq] at hres
            rcases hget : st.base.pendingSpends[psid]? with _ | _ | hps <;>
              simp only [hget] at hres
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · split_ifs at hres with hg
              · supp_cases hres [OracleComp.support]
                have hrefund : resp.refund ≤ cfg.maxCredit a.1.1 := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                  exact hg.1
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨psid, resp, hps, rfl, hget,
                  hrefund, rfl⟩))))
              · supp_cases hres [OracleComp.support]; exact Or.inl rfl)
  have _ := cfg.sig.keyGen_ppt
  have _ := computableInPolyTime_actNoReissuePickFresh cfg
  cases mode <;>
    (dsimp only [prepare, encCaller] at hrun ⊢
     realize_ppt [actNoReissueSimExtAdvWord])

private theorem runWith_actNoReissueSimExtHandlerWord_eq (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ} {n : ℕ} (ck : List Bool)
    (dm : ActComMsg (List Bool) (List Bool)) (pk sk : List Bool)
    (hproof : ∀ stmtWord pf,
      pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck stmtWord)).support →
        pf.length ≤ proofBound n (ck.length + stmtWord.length))
    (prog : FunctionOracleComp Unit (ACT.ChalBindOutput wordActTypes)) :
    ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActNoReissueState wordActCarriers ×
             List (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
               List Bool)) =>
        (ProbOracleComp.runWith
          (fun s l => (ProbComp.eval ((cfg.toTyped n ck).spendSys.simProve s)).map
            fun pf => (pf, l ++ [(s, pf)]))
          (actNoReissueStep (cfg.toTyped n ck) dm pk ProbOracleComp.sample
            (fun t => ProbOracleComp.sample ((cfg.toTyped n ck).mint.sig.sign sk t))
            ProbOracleComp.query
            (fun _ => ProbOracleComp.sample
              ((fun r => ((cfg.toTyped n ck).mint.com.eval dm r, r)) <$>
                (cfg.toTyped n ck).mint.com.openSample))
            (actChalBindQueryDecoder.decode req.2) st.1) st.2).map
          fun ⟨⟨r, st'⟩, l'⟩ =>
            (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) r, st', l'))
      prog (actNoReissueInitState, []) =
    ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActNoReissueState wordActCarriers ×
             List (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
               List Bool)) =>
        (ProbOracleComp.runWith
          (fun r l =>
            (ProbComp.eval ((cfg.toTyped n ck).spendSys.simProve
              (actSpendStmtDecoder.decode r.2))).map
              fun pf => (pf, l ++ [(actSpendStmtDecoder.decode r.2, pf)]))
          (actNoReissueSimExtHandlerWord cfg proofBound n ck dm pk sk req st.1) st.2).map
          fun ⟨⟨r, st'⟩, l'⟩ => (r, st', l'))
      prog (actNoReissueInitState, []) := by
  congr 1
  funext req ⟨st, log⟩
  dsimp only [actNoReissueSimExtHandlerWord, actNoReissueStep]
  cases hff : st.firstFresh.isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hq : actChalBindQueryDecoder.decode req.2 with
    | issue _ _ _ =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
        encSilentOption_none]
    | spend sreq ctxIss chal =>
      dsimp only
      split_ifs <;> first
        | (simp only [WordActConfig.toTyped] at *; contradiction)
        | simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
            encSilentOption_none]
    | refund rid amount =>
      dsimp only
      rcases st.base.pendingRef[rid]? with _ | _ | refSt
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
              encSilentOption_none]; done)
          | simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_sign,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, encodeActChalBindReply, pmf_norm, PMF.map_bind,
              PMF.pure_map]
    | clientIssue c₀ ctxIss =>
      dsimp only
      cases hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
          actValidInitCredit (cfg.toTyped n ck) c₀)
      · have hg' : (decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
            actValidInitCredit (cfg.toTyped n ck) c₀) = false := hg
        simp only [hg', Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          encodeActChalBindReply, encSilentOption_none]
      · have hg' : (decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
            actValidInitCredit (cfg.toTyped n ck) c₀) = true := hg
        simp only [hg', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
          WordSignatureScheme.toScheme_sign, WordSignatureScheme.toScheme_verify,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.map_bind, PMF.bind_map, Function.comp_def, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun pf _ => ?_
        by_cases hv1 : cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀,
            cfg.com.eval n ck (encActComMsg dm) r⟩) pf = true
        · simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, pmf_norm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
          by_cases hv2 : cfg.sig.verify pk (cfg.tag n ck (cfg.com.eval n ck (encActComMsg dm) r)
              (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
          · simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply, pmf_norm]
            rfl
          · simp only [hv2, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
              encodeActChalBindReply, encSilentOption_none, pmf_norm]
        · simp only [hv1, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
            encodeActChalBindReply, encSilentOption_none, pmf_norm]
    | clientSpend tid chal debit =>
      dsimp only
      rcases st.base.tokens[tid]? with _ | _ | ht
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
              encSilentOption_none]; done)
          | (simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
               ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
               ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
               ProbOracleComp.runWith_pure, actSpendStmtDecoder.decode_enc,
               encodeActChalBindReply, Prod.map_apply, id_eq, PMF.map_bind, PMF.bind_map,
               Function.comp_def, pmf_norm, PMF.pure_map]
             refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSec _ =>
               Probability.PMF.bind_congr_on_support _ _ _ fun rNext _ =>
                 Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
             rw [List.take_of_length_le (hproof _ pf hpf)])
    | clientFinalize psid resp =>
      dsimp only
      rcases st.base.pendingSpends[psid]? with _ | _ | hps
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_verify] at *;
              contradiction)
          | simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
              encSilentOption_none]
  · simp only [↓reduceIte]
    cases actChalBindQueryDecoder.decode req.2 <;>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
        encSilentOption_none]

/-- Exact `PMF` law equality between `simExtractFailWordGame` on `actNoReissueSimExtAdvWord` and
the `cfg.com.keyGen n`-averaged typed `simExtractFailExperiment` of `actNoReissueSimExtAdv`,
whenever `proofBound` bounds supported simulated spend-proof lengths. -/
theorem eval_simExtractFailWordGame_actNoReissueSimExtAdvWord_eq (cfg : WordActConfig)
    (proofBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) (n : ℕ)
    (hproofBound : ∀ ck stmtWord pf,
      pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck stmtWord)).support →
        pf.length ≤ proofBound n (ck.length + stmtWord.length)) :
    simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
        (actNoReissueSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck)
          (actNoReissueSimExtAdv (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (A.toTyped n ck))) := by
  simp only [simExtractFailWordGame, simExtractFailExperiment, ProbOracleComp.runLog,
    actNoReissueSimExtAdvWord, actNoReissueSimExtAdv, WordActChalBindAdversary.toTyped,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    ProbOracleComp.runState_simulateState, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_run_interpret, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  have hkg : (cfg.toTyped n ck).mint.sig.keyGen = cfg.sig.keyGen n := rfl
  rw [hkg]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  dsimp only [StateT.run]
  have hsim := runWith_actNoReissueSimExtHandlerWord_eq cfg ck ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
    (hproofBound ck)
    (A n (encActKeyInput (ck, pk, match mode with | .pub => some pk | .priv => none)))
  have hL :
      (fun (q : Unit × List Bool) =>
        ProbOracleComp.runWith
          (fun q state =>
            PMF.map (fun r => (r, state ++ [(q, r)])) ((cfg.toTyped n ck).spendSys.simProve q).eval)
          (ProbOracleComp.query (actSpendStmtDecoder.decode q.2))) =
      (fun (r : Unit × List Bool) l =>
        PMF.map (fun pf => (pf, l ++ [(actSpendStmtDecoder.decode r.2, pf)]))
          ((cfg.toTyped n ck).spendSys.simProve (actSpendStmtDecoder.decode r.2)).eval) := by
    funext r l
    simp only [ProbOracleComp.runWith_query]
  have hR :
      (fun (req : Unit × List Bool) =>
        ProbOracleComp.runWith
          (fun q st' =>
            (ProbOracleComp.runWith
              (fun s l => (ProbComp.eval ((cfg.toTyped n ck).spendSys.simProve s)).map
                fun pf => (pf, l ++ [(s, pf)]))
              (actNoReissueStep (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk
                ProbOracleComp.sample
                (fun t => ProbOracleComp.sample ((cfg.toTyped n ck).mint.sig.sign sk t))
                ProbOracleComp.query
                (fun _ => ProbOracleComp.sample
                  ((fun r => ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r, r))
                    <$> (cfg.toTyped n ck).mint.com.openSample))
                q st'.1) st'.2).map fun x => (x.1.1, x.1.2, x.2))
          (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actChalBindQueryDecoder.decode req.2))) =
      (fun (req : Unit × List Bool)
           (st : ActNoReissueState wordActCarriers ×
             List (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
               List Bool)) =>
        (ProbOracleComp.runWith
          (fun s l => (ProbComp.eval ((cfg.toTyped n ck).spendSys.simProve s)).map
            fun pf => (pf, l ++ [(s, pf)]))
          (actNoReissueStep (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk
            ProbOracleComp.sample
            (fun t => ProbOracleComp.sample ((cfg.toTyped n ck).mint.sig.sign sk t))
            ProbOracleComp.query
            (fun _ => ProbOracleComp.sample
              ((fun r => ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r, r)) <$>
                (cfg.toTyped n ck).mint.com.openSample))
            (actChalBindQueryDecoder.decode req.2) st.1) st.2).map
          fun ⟨⟨r, st'⟩, l'⟩ =>
            (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) r, st', l')) := by
    funext req st
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, Function.comp_def,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
  rw [hL, hR, ← hsim]
  rfl

end SimExtAdv

/-! ### 2. Reduction 2: EUF-CMA signature forger (`actNoReissueSigForgerWord`) -/

section SigForger

/-- Post-processing extracting the `(tag, sig)` forgery from a completed latched no-reissue run,
matching `actNoReissueSigForger`. -/
@[expose] def findActNoReissueSigForgery (cfg : WordActConfig) (n : ℕ) (ck pk : List Bool)
    (spendExtract : WordActSpendExtractor) (st : ActNoReissueState wordActCarriers)
    (out : ACT.ChalBindOutput wordActTypes) : List Bool × List Bool :=
  match st.pickFresh (cfg.toTyped n ck) pk out with
  | none => ([], [])
  | some sp =>
    match spendExtract.extract n ck sp.1 sp.2 with
    | none => ([], [])
    | some w => (cfg.tag n ck w.c ⟨w.isInit, w.x, sp.1.ctxIss⟩, w.s)

private theorem computableInPolyTime_findActNoReissueSigForgery (cfg : WordActConfig)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes =>
        findActNoReissueSigForgery cfg p.1 p.2.1 p.2.2.1 spendExtract p.2.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits
        (encProd encActNoReissueState encActChalBindOutput))))
      (encProd encBits encBits) := by
  have _ := computableInPolyTime_actNoReissuePickFresh cfg
  realize_ppt [findActNoReissueSigForgery]

/-- Word-level EUF-CMA forger realizing `actNoReissueSigForger` against `cfg.sig.eufCmaGame`:
samples `ck ← cfg.com.keyGen n`, runs `A` via `actNoReissueSigHandlerWord`, and returns
`findActNoReissueSigForgery`. -/
@[expose] def actNoReissueSigForgerWord (cfg : WordActConfig) (sigBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) : Forger :=
  fun n pk => do
    let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
    let vk? : Option (List Bool) := match mode with | .pub => some pk | .priv => none
    let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
    let (out, st) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (actNoReissueSigHandlerWord cfg sigBound n ck dm pk))
      (A n (encActKeyInput (ck, pk, vk?)))).run actNoReissueInitState
    return findActNoReissueSigForgery cfg n ck pk spendExtract st out

/-- `actNoReissueSigForgerWord` is uniform strict oracle PPT whenever `sigBound`, `dummyNfSec`,
and `dummyCtx` are polynomial-time and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actNoReissueSigForgerWord (cfg : WordActConfig)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    (spendExtract : WordActSpendExtractor)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPT (encProd encBits encBits)
      (actNoReissueSigForgerWord cfg sigBound mode dummyNfSec dummyCtx spendExtract A) := by
  obtain ⟨dc, dd, hdec⟩ := actChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  obtain ⟨cSB, dSB, hsb⟩ := hsigBound.polyBounded_length.exists_le
  obtain ⟨cR, dR, cCom, dCom, cNf, dNf, cDer, dDer, cTag, dTag, _, _, cMax, dMax,
    hR, hCom, hNf, hDer, hTag, _, hMax⟩ := wordActConfig_primitive_length_bounds cfg
  let encCaller :=
    encProd (encProd encUnary encBits) (encProd encBits encActComMsg)
  let prepare (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) :
      ℕ × List Bool :=
    let vk? : Option (List Bool) := match mode with | .pub => some a.1.2 | .priv => none
    (a.1.1, encActKeyInput (a.2.1, a.1.2, vk?))
  have hprep : ComputableInPolyTime prepare encCaller (encProd encUnary encBits) := by
    cases mode <;> (dsimp only [prepare, encCaller]; realize_ppt)
  let Q (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    qC * ((encProd encUnary encBits (prepare a)).length + 1) ^ qD
  have hQ_poly : ComputableInPolyTime Q encCaller encUnary := by
    have hw : ComputableInPolyTime (fun a => encProd encUnary encBits (prepare a))
        encCaller encBits := hprep.of_enc_eq fun _ => rfl
    dsimp only [Q]
    fun_prop
  let B (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    (encCaller a).length
  let D (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    dc * (Q a + 1) ^ dd
  let B_r (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    cR * (B a + 1) ^ dR
  let B_com (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    D a + cCom * (2 * B a + 2 * B a + 2 * B a + B_r a + 7) ^ dCom
  let B_der (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    cDer * (2 * B a + cNf * (B a + 1) ^ dNf + 3) ^ dDer
  let B_maxL (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    cMax * (B a + 1) ^ dMax
  let B_tag (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    cTag * (2 * B a + 2 * B a + 2 * B_com a + (2 * B_maxL a + D a + 5) + 7) ^ dTag
  let B_sig (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    D a + cSB * (2 * B a + B_tag a + 3) ^ dSB
  let growth (a : (ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) : ℕ :=
    64 * (D a + B_com a + B a + B_maxL a + B_sig a + B_r a + B_der a + B a + D a + 8)
  have hQ_pb : PolyBounded (fun a => (encCaller a).length) Q := by
    have hw : ComputableInPolyTime (fun a => encProd encUnary encBits (prepare a))
        encCaller encBits := hprep.of_enc_eq fun _ => rfl
    have hwl := hw.polyBounded_length
    dsimp only [Q]
    growth_poly
  have hgrowth_pb : PolyBounded (fun a => (encCaller a).length) growth := by
    dsimp only [growth, B_sig, B_tag, B_maxL, B_der, B_com, B_r, D, B]
    growth_poly
  have hrun := hA.on.run_interpret_preprocess_open_of_budget (External := Unit)
    (input := encCaller) (operationEncoding := encUnit) (stateEncoding := encActNoReissueState)
    (handler := fun a req st =>
      actNoReissueSigHandlerWord cfg sigBound a.1.1 a.2.1 a.2.2 a.1.2 req st)
    (prepare := prepare) (initial := fun _ => actNoReissueInitState)
    (budget := Q) (growth := growth)
    hprep (isOraclePPTOn_actNoReissueSigHandlerWord cfg hsigBound)
    (ComputableInPolyTime.const _) hQ_poly
    (fun a => (hqb (prepare a)).1) (fun a => (hqb (prepare a)).2)
    (fun a _ st => ActNoReissueEntryBound (D a) (B_com a) (B a) (cfg.maxCredit a.1.1) st)
    (fun a => actNoReissueEntryBound_init _ _ _ _) hgrowth_pb
    (fun a _ req st _ hw hinv res hres => by
      have hB_n : a.1.1 ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_pk : a.1.2.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_ck : a.2.1.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_dm : (encActComMsg a.2.2).length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_dmNf : a.2.2.nfSec.length ≤ B a := by
        dsimp only [B, encCaller]; enc_len [encActComMsg_apply]
      have hD_q : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D a :=
        (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
      have hmax_le : (encNat (cfg.maxCredit a.1.1)).length ≤ B_maxL a :=
        (hMax a.1.1).trans (Nat.mul_le_mul_left cMax (Nat.pow_le_pow_left (by omega) dMax))
      have halloc : ∀ r, r ∈ (ProbComp.eval (cfg.com.openSample a.1.1)).support →
          r.length ≤ B_r a ∧
          (cfg.com.eval a.1.1 a.2.1 (encActComMsg a.2.2) r).length ≤ B_com a := by
        intro r hr
        have hrL : r.length ≤ B_r a :=
          (hR a.1.1 r hr).trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
        have hce : (cfg.com.eval a.1.1 a.2.1 (encActComMsg a.2.2) r).length ≤ B_com a :=
          ((hCom a.1.1 a.2.1 (encActComMsg a.2.2) r).trans
            (Nat.mul_le_mul_left cCom (Nat.pow_le_pow_left (by omega) dCom))).trans
            (Nat.le_add_left _ _)
        exact ⟨hrL, hce⟩
      have hstep := actNoReissueState_growth_of_step
        (B_ctx := D a) (B_com := B_com a) (B_nf := B a) (B_max := cfg.maxCredit a.1.1)
        (B_sig := B_sig a) (B_r := B_r a) (B_der := B_der a) (B_pk := B a) (D := D a)
        le_rfl (by dsimp only [B_com]; omega) (by dsimp only [B_sig]; omega)
        (actChalBindQueryDecoder.decode req.2) hD_q a.1.2 hB_pk a.2.2.nfSec hB_dmNf
        cfg.proofFreeIssue st res.2 hinv ?_
      · refine ⟨hstep.1, hstep.2.trans ?_⟩
        dsimp only [growth]; omega
      · dsimp only [actNoReissueSigHandlerWord] at hres
        cases hff : st.firstFresh.isSome
        swap
        · simp only [hff, ↓reduceIte] at hres
          supp_cases hres [OracleComp.support]; exact Or.inl rfl
        · simp only [hff, Bool.false_eq_true, ↓reduceIte] at hres
          cases hq : actChalBindQueryDecoder.decode req.2 with
          | issue _ _ _ =>
            simp only [hq] at hres; supp_cases hres [OracleComp.support]; exact Or.inl rfl
          | spend sreq ctxIss chal =>
            simp only [hq] at hres
            split_ifs at hres with h1 h2
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]
              exact Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, Or.inl rfl⟩)
            · supp_cases hres [OracleComp.support]
              have hdeb : sreq.debit ≤ cfg.maxCredit a.1.1 := by
                by_contra h
                exact h1 (by simp only [h, decide_false, Bool.false_and, Bool.not_false])
              exact Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, Or.inr ⟨hdeb, rfl⟩⟩)
          | refund rid amount =>
            simp only [hq] at hres
            rcases hget : st.base.pendingRef[rid]? with _ | _ | refSt <;>
              simp only [hget] at hres
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · split_ifs at hres with ha
              · supp_cases hres [OracleComp.support]
                exact Or.inr (Or.inr (Or.inl ⟨rid, amount, refSt, rfl, hget, Or.inl rfl⟩))
              · supp_cases hres [OracleComp.support] with ⟨σ, _, rfl⟩
                have hamt : amount ≤ cfg.maxCredit a.1.1 := by
                  by_contra h
                  exact ha (by simp only [h, decide_false, Bool.not_false])
                exact Or.inr (Or.inr (Or.inl ⟨rid, amount, refSt, rfl, hget,
                  Or.inr ⟨hamt, rfl⟩⟩))
          | clientIssue c₀ ctxIss =>
            simp only [hq] at hres
            by_cases hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit a.1.1) &&
                actValidInitCredit (cfg.toTyped a.1.1 a.2.1) c₀) = true
            · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
              have hc₀ : c₀ ≤ cfg.maxCredit a.1.1 := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                exact hg.1.2
              have hctxL : ctxIss.length ≤ D a := by
                rw [hq] at hD_q
                change (encActChalBindQuerySum (.inr (.inr (.inr (.inl (c₀, ctxIss)))))).length ≤
                  D a at hD_q
                enc_len [encActChalBindQuerySum] at hD_q
              supp_cases hres [OracleComp.support] with ⟨r, hr, pf, _, hres⟩
              have hr' := (ProbOracleComp.support_sample _).subset hr
              obtain ⟨hrL, hcL⟩ := halloc r hr'
              set c := cfg.com.eval a.1.1 a.2.1 (encActComMsg a.2.2) r
              by_cases hv1 :
                  cfg.issueSys.verify a.1.1 a.2.1 (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf = true
              · simp only [hv1, Bool.not_true, Bool.false_eq_true, false_and, not_false_eq_true,
                  true_and, false_or] at hres
                rcases hres with ⟨σ, hσ, hres⟩
                by_cases hv2 : cfg.sig.verify a.1.2
                    (cfg.tag a.1.1 a.2.1 c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
                · simp only [hv2, Bool.not_true, Bool.false_eq_true, false_and, not_false_eq_true,
                    true_and, false_or] at hres
                  subst hres
                  have hdL : (encNat (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).delta).length ≤
                      B_maxL a := by
                    refine (length_encNat_mono ?_).trans hmax_le
                    cases cfg.proofFreeIssue
                    · exact Nat.zero_le _
                    · exact hc₀
                  have hattr : (encActTagAttr (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤
                      2 * B_maxL a + D a + 5 := by
                    have hctx' : (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).ctxIss = ctxIss := by
                      cases cfg.proofFreeIssue <;> rfl
                    enc_len [encActTagAttr_apply, hctx']
                  set tgt := cfg.tag a.1.1 a.2.1 c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
                  have htgt : tgt.length ≤ B_tag a := by
                    dsimp only [B_tag, tgt]
                    exact (hTag a.1.1 a.2.1 c _).trans
                      (Nat.mul_le_mul_left cTag (Nat.pow_le_pow_left (by omega) dTag))
                  have hσ_take : σ.length ≤ sigBound a.1.1 tgt.length := by
                    rcases hσ with ⟨_, _, rfl⟩
                    exact List.length_take_le _ _
                  have hsb_le : sigBound a.1.1 tgt.length ≤
                      cSB * (2 * B a + B_tag a + 3) ^ dSB := by
                    have h1 := hsb (a.1.1, tgt.length)
                    simp only [encUnary_apply, List.length_replicate, length_encProd] at h1
                    exact h1.trans (Nat.mul_le_mul_left cSB (Nat.pow_le_pow_left (by omega) dSB))
                  have hσL : σ.length ≤ B_sig a := by
                    dsimp only [B_sig]
                    exact (hσ_take.trans hsb_le).trans (Nat.le_add_left _ _)
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                    Or.inr (Or.inr ⟨σ, hσL, rfl⟩)⟩)))
                · simp only [hv2, Bool.not_false, true_and, not_true_eq_false, false_and,
                    or_false] at hres
                  subst hres
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                    Or.inr (Or.inl rfl)⟩)))
              · simp only [hv1, Bool.not_false, true_and, not_true_eq_false, false_and,
                  or_false] at hres
                subst hres
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                  Or.inl rfl⟩)))
            · simp only [hg, Bool.not_false, ↓reduceIte] at hres
              supp_cases hres [OracleComp.support]; exact Or.inl rfl
          | clientSpend tid chal debit =>
            simp only [hq] at hres
            rcases hget : st.base.tokens[tid]? with _ | _ | ht <;> simp only [hget] at hres
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · split_ifs at hres with hg
              · supp_cases hres [OracleComp.support]; exact Or.inl rfl
              · have hgd : debit ≤ cfg.maxCredit a.1.1 ∧
                    ht.t + ht.x - debit ≤ cfg.maxCredit a.1.1 := by
                  have hall : debit ≤ cfg.maxCredit a.1.1 ∧ debit ≤ ht.t + ht.x ∧
                      ht.t + ht.x - debit ≤ cfg.maxCredit a.1.1 := by
                    by_contra h
                    exact hg (by simp only [h, decide_false, Bool.not_false])
                  exact ⟨hall.1, hall.2.2⟩
                supp_cases hres [OracleComp.support] with ⟨nfSec, hnfSec, rNext, hrNext, pf, _, rfl⟩
                have hnfSec' := (ProbOracleComp.support_sample _).subset hnfSec
                have hrNext' := (ProbOracleComp.support_sample _).subset hrNext
                obtain ⟨hrL, hcL⟩ := halloc rNext hrNext'
                have hnfSecL : nfSec.length ≤ cNf * (B a + 1) ^ dNf :=
                  (hNf a.1.1 nfSec hnfSec').trans
                    (Nat.mul_le_mul_left cNf (Nat.pow_le_pow_left (by omega) dNf))
                have hderL : (cfg.deriveNf a.1.1 nfSec).length ≤ B_der a :=
                  (hDer a.1.1 nfSec).trans
                    (Nat.mul_le_mul_left cDer (Nat.pow_le_pow_left (by omega) dDer))
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tid, chal, debit, ht,
                  cfg.deriveNf a.1.1 nfSec, _, rNext, rfl, hget, hgd.1, hgd.2,
                  hderL, hcL, hrL, rfl⟩))))
          | clientFinalize psid resp =>
            simp only [hq] at hres
            rcases hget : st.base.pendingSpends[psid]? with _ | _ | hps <;>
              simp only [hget] at hres
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · supp_cases hres [OracleComp.support]; exact Or.inl rfl
            · split_ifs at hres with hg
              · supp_cases hres [OracleComp.support]
                have hrefund : resp.refund ≤ cfg.maxCredit a.1.1 := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                  exact hg.1
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨psid, resp, hps, rfl, hget,
                  hrefund, rfl⟩))))
              · supp_cases hres [OracleComp.support]; exact Or.inl rfl)
  have _ := cfg.com.keyGen_ppt
  have _ := computableInPolyTime_findActNoReissueSigForgery cfg spendExtract
  cases mode <;>
    (dsimp only [prepare, encCaller] at hrun ⊢
     realize_ppt [actNoReissueSigForgerWord])

private theorem runWith_actNoReissueSigHandlerWord_eq (cfg : WordActConfig)
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} (ck : List Bool)
    (dm : ActComMsg (List Bool) (List Bool)) (pk sk : List Bool)
    (hsig : ∀ msg sig, sig ∈ (ProbComp.eval (cfg.sig.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (prog : FunctionOracleComp Unit (ACT.ChalBindOutput wordActTypes)) :
    (ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActNoReissueState wordActCarriers × List (List Bool × List Bool)) =>
        (ProbOracleComp.runWith
          (fun tgt (log : List (List Bool × List Bool)) =>
            (ProbComp.eval (cfg.sig.sign sk tgt)).bind fun σ =>
              PMF.pure (σ, log ++ [(tgt, σ)]))
          (actNoReissueStep (cfg.toTyped n ck) dm pk ProbOracleComp.sample
            ProbOracleComp.query
            (fun s => ProbOracleComp.sample ((cfg.toTyped n ck).spendSys.simProve s))
            (fun _ => ProbOracleComp.sample
              ((fun r => ((cfg.toTyped n ck).mint.com.eval dm r, r)) <$>
                (cfg.toTyped n ck).mint.com.openSample))
            (actChalBindQueryDecoder.decode req.2) st.1) st.2).map
          fun ⟨⟨r, st'⟩, log'⟩ =>
            (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) r, st', log'))
      prog (actNoReissueInitState, [])).map
        (fun ⟨out, st, log⟩ => (out, st, (log.map Prod.fst).reverse)) =
    ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActNoReissueState wordActCarriers × List (List Bool)) =>
        (ProbOracleComp.runWith
          (fun r qd => ProbComp.eval (cfg.sig.signingOracle sk r qd))
          (actNoReissueSigHandlerWord cfg sigBound n ck dm pk req st.1) st.2).map
          fun ⟨⟨r, st'⟩, qd'⟩ => (r, st', qd'))
      prog (actNoReissueInitState, []) := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : ActNoReissueState wordActCarriers × List (List Bool × List Bool) =>
      (st.1, (st.2.map Prod.fst).reverse))
    (fun req ⟨st, log⟩ => ?_) prog (actNoReissueInitState, [])
  dsimp only [actNoReissueSigHandlerWord, actNoReissueStep]
  cases hff : st.firstFresh.isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hq : actChalBindQueryDecoder.decode req.2 with
    | issue _ _ _ =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
        encSilentOption_none]
    | spend sreq ctxIss chal =>
      dsimp only
      split_ifs <;> first
        | (simp only [WordActConfig.toTyped] at *; contradiction)
        | simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
            encSilentOption_none]
    | refund rid amount =>
      dsimp only
      rcases st.base.pendingRef[rid]? with _ | _ | refSt
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
              encSilentOption_none]; done)
          | (simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
               ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
               WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
               SignatureScheme.signingOracleOn, ↓reduceIte, pmf_norm, PMF.map_bind, PMF.pure_map,
               Prod.map_apply, id_eq, encodeActChalBindReply, WordActConfig.toTyped,
               List.map_append, List.map_cons, List.map_nil, List.reverse_append,
               List.reverse_singleton, List.singleton_append]
             refine Probability.PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
             simp only [List.take_of_length_le (hsig _ σ hσ)])
    | clientIssue c₀ ctxIss =>
      dsimp only
      cases hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
          actValidInitCredit (cfg.toTyped n ck) c₀)
      · have hg' : (decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
            actValidInitCredit (cfg.toTyped n ck) c₀) = false := hg
        simp only [hg', Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          encodeActChalBindReply, encSilentOption_none]
      · have hg' : (decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
            actValidInitCredit (cfg.toTyped n ck) c₀) = true := hg
        simp only [hg', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
          WordSignatureScheme.toScheme_verify, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, Function.comp_def, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun pf _ => ?_
        by_cases hv1 : cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀,
            cfg.com.eval n ck (encActComMsg dm) r⟩) pf = true
        · simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, pmf_norm, PMF.map_bind,
            Prod.map_apply, id_eq]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
          simp only [List.take_of_length_le (hsig _ σ hσ)]
          by_cases hv2 : cfg.sig.verify pk (cfg.tag n ck (cfg.com.eval n ck (encActComMsg dm) r)
              (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
          · simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply, pmf_norm,
              List.map_append, List.map_cons, List.map_nil, List.reverse_append,
              List.reverse_singleton, List.singleton_append]
            rfl
          · simp only [hv2, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
              encodeActChalBindReply, encSilentOption_none, pmf_norm,
              List.map_append, List.map_cons, List.map_nil, List.reverse_append,
              List.reverse_singleton, List.singleton_append]
        · simp only [hv1, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
            encodeActChalBindReply, encSilentOption_none, pmf_norm]
    | clientSpend tid chal debit =>
      dsimp only
      rcases st.base.tokens[tid]? with _ | _ | ht
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
              encSilentOption_none]; done)
          | simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, encodeActChalBindReply,
              PMF.map_bind, PMF.bind_map, Function.comp_def, pmf_norm, PMF.pure_map]
    | clientFinalize psid resp =>
      dsimp only
      rcases st.base.pendingSpends[psid]? with _ | _ | hps
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
          encSilentOption_none]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_verify] at *;
              contradiction)
          | simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
              encSilentOption_none]
  · simp only [↓reduceIte]
    cases actChalBindQueryDecoder.decode req.2 <;>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActChalBindReply,
        encSilentOption_none]

private theorem actNoReissueSigForger_eq_find (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) (n : ℕ) (ck pk : List Bool) :
    actNoReissueSigForger (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
        (spendExtract.extract n ck) (A.toTyped n ck) pk =
      (do
        let vk? : Option (List Bool) := match mode with | .pub => some pk | .priv => none
        let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
        let (out, st) ← (ProbOracleComp.simulateState
          (actNoReissueStep (cfg.toTyped n ck) dm pk ProbOracleComp.sample ProbOracleComp.query
            (fun s => ProbOracleComp.sample ((cfg.toTyped n ck).spendSys.simProve s))
            (fun _ => ProbOracleComp.sample
              ((fun r => ((cfg.toTyped n ck).mint.com.eval dm r, r)) <$>
                (cfg.toTyped n ck).mint.com.openSample)))
          (A.toTyped n ck pk vk?)).run actNoReissueInitState
        return findActNoReissueSigForgery cfg n ck pk spendExtract st out) := by
  dsimp only [actNoReissueSigForger]
  congr 1; funext ⟨out, st⟩
  dsimp only [findActNoReissueSigForgery]
  cases hpf : st.pickFresh (cfg.toTyped n ck) pk out with
  | none => rfl
  | some sp =>
    simp only [Option.bind_some]
    cases spendExtract.extract n ck sp.1 sp.2 <;> rfl

/-- Exact `PMF` law equality between `cfg.sig.eufCmaGame` on `actNoReissueSigForgerWord` and the
`cfg.com.keyGen n`-averaged typed `eufCmaExperiment` of `actNoReissueSigForger`, whenever `sigBound`
bounds supported signature lengths of `cfg.sig`. -/
theorem eval_eufCmaGame_actNoReissueSigForgerWord_eq (cfg : WordActConfig)
    (sigBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    ProbComp.eval (cfg.sig.eufCmaGame
        (actNoReissueSigForgerWord cfg sigBound mode dummyNfSec dummyCtx spendExtract A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actNoReissueSigForger (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
  simp only [WordSignatureScheme.eufCmaGame, actNoReissueSigForgerWord,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  have hsig : (cfg.toTyped n ck).mint.sig = cfg.sig.toScheme n := rfl
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, hsig,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    WordSignatureScheme.toScheme_verify,
    show ∀ sk : List Bool, Signer.ofSign cfg.sig.sign sk = fun _ msg => some (cfg.sig.sign sk msg)
      from fun _ => rfl,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, actNoReissueSigForger_eq_find,
    WordActChalBindAdversary.toTyped, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    ProbOracleComp.runState_simulateState, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [StateT.run]
  have hsim := runWith_actNoReissueSigHandlerWord_eq cfg ck ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
    (hsigBound (pk, sk) hkeys)
    (A n (encActKeyInput (ck, pk, match mode with | .pub => some pk | .priv => none)))
  rw [← hsim]
  have hstep :
      (fun (req : Unit × List Bool) =>
        ProbOracleComp.runWith
          (fun q st' =>
            (ProbOracleComp.runWith
              (fun tgt l => (ProbComp.eval (cfg.sig.sign sk tgt)).map fun r =>
                (r, l ++ [(tgt, r)]))
              (actNoReissueStep (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk
                ProbOracleComp.sample ProbOracleComp.query
                (fun s => ProbOracleComp.sample ((cfg.toTyped n ck).spendSys.simProve s))
                (fun _ => ProbOracleComp.sample
                  ((fun r => ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r, r))
                    <$> (cfg.toTyped n ck).mint.com.openSample))
                q st'.1) st'.2).map fun x => (x.1.1, x.1.2, x.2))
          (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actChalBindQueryDecoder.decode req.2))) =
      (fun (req : Unit × List Bool)
           (st : ActNoReissueState wordActCarriers × List (List Bool × List Bool)) =>
        (ProbOracleComp.runWith
          (fun tgt l => (ProbComp.eval (cfg.sig.sign sk tgt)).bind fun r =>
            PMF.pure (r, l ++ [(tgt, r)]))
          (actNoReissueStep (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk
            ProbOracleComp.sample ProbOracleComp.query
            (fun s => ProbOracleComp.sample ((cfg.toTyped n ck).spendSys.simProve s))
            (fun _ => ProbOracleComp.sample
              ((fun r => ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r, r)) <$>
                (cfg.toTyped n ck).mint.com.openSample))
            (actChalBindQueryDecoder.decode req.2) st.1) st.2).map
          fun ⟨⟨r, st'⟩, log'⟩ =>
            (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) r, st', log')) := by
    funext req st
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, Function.comp_def,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
  rw [hstep, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, st, log⟩ _ => ?_
  dsimp only [Function.comp_apply]
  set res := findActNoReissueSigForgery cfg n ck pk spendExtract st out
  simp only [freshMessage, List.contains_eq_mem, List.mem_reverse]
  cases cfg.sig.verify pk res.1 res.2 <;> by_cases hm : res.1 ∈ log.map Prod.fst <;> simp [hm]

end SigForger

end Cslib.Crypto.AnonymousToken.MintPresent
