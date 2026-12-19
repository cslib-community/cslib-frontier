/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazyPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT PRF Reduction for Commit-and-Prove IHAT Unlinkability

Certifies `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkPrfDist`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`) by
reusing `MultiKeyLazyPolyTime.lean`:

* `ihatUnlinkPrfHandlerWord`, `ihatUnlinkPrfProgWord`, `isOraclePPT_ihatUnlinkPrfProgWord`:
  word-level multi-key PRF distinguisher matching `ihatUnlinkPrfProg`.
* `ihatUnlinkPrfDistWord`, `isOraclePPT_ihatUnlinkPrfDistWord`: single-key PRF reduction reusing
  `PRF.multiKeyPrfReductionWord` and `PRF.isOraclePPT_multiKeyPrfReductionWord`.
* `eval_multiKeyPrfWordGame_ihatUnlinkPrfProgWord_eq`,
  `eval_prfExperiment_ihatUnlinkPrfDist_eq_typed`, and
  `advantage_prfGameOn_ihatUnlinkPrfDistWord_eq`: exact law and dyadic-scaled advantage equalities
  against `ihatUnlinkPrfProg` and `ihatUnlinkPrfDist`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section PRFReduction

/-- Per-query word-level handler for `ihatUnlinkPrfProgWord`, sampling dummy commitments locally,
simulating issuance and redemption proofs locally, and querying the multi-key PRF oracle with
`PRF.encWordMultiKeyPrfQuery ⟨min (Q n) tid, encIhatDeriveArg arg⟩` whenever `tid < Q n`. -/
noncomputable def ihatUnlinkPrfHandlerWord (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (n : ℕ) (ck : List Bool) (b : Bool) :
    Unit × List Bool → IhatUnlinkSimState wordIhatCarriers →
      FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  ihatUnlinkSimStepWord cfg n ck b
    (pure (dummyMsg n).nfKey)
    (fun _ => (fun r => (0, cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r)) <$>
      ProbOracleComp.sample (cfg.com.openSample n))
    (fun _ s => ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
    (fun tid _ arg =>
      if tid < Q n then
        List.take (nfLen n) <$>
          ProbOracleComp.query
            ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q n) tid, encIhatDeriveArg arg⟩)
      else
        pure (cfg.deriveNf n (dummyMsg n).nfKey arg.ctxRed arg.showIndex))
    (fun _ s _ => some <$>
      ProbOracleComp.sample (cfg.redeemSys.simulate n ck (encIhatRedeemStmt s)))

/-- Word-level adaptive multi-key PRF distinguisher certifying `ihatUnlinkPrfProg`, averaging
internally over `ck ← cfg.com.keyGen n` and `b ← ProbComp.uniform Bool`. -/
noncomputable def ihatUnlinkPrfProgWord (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary) :
    PRF.WordMultiKeyPrfDistinguisher := fun n _ => do
  let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

/-- Word-level single-key PRF reduction certifying `ihatUnlinkPrfDist`, reusing
`PRF.multiKeyPrfReductionWord` on `ihatUnlinkPrfProgWord`. -/
noncomputable def ihatUnlinkPrfDistWord (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (cfg : WordIhatConfig)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary) :
    OracleDistinguisher :=
  PRF.multiKeyPrfReductionWord valid nfLen Q family
    (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A)

private theorem isOraclePPTOn_ihatUnlinkPrfHandlerWord (cfg : WordIhatConfig)
    {nfLen Q : ℕ → ℕ} (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBool) encUnit encIhatUnlinkSimState)
      (encProd encBits encIhatUnlinkSimState)
      (fun ⟨⟨⟨n, ck⟩, b⟩, req, st⟩ =>
        ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg n ck b req st) := by
  let encC := encProd (encProd encUnary encBits) encBool
  have hsk : IsOraclePPTOn (Operation := Unit) encC encBits
      (fun c => pure (dummyMsg c.1.1).nfKey) := by
    have hnf : ComputableInPolyTime (fun c : (ℕ × List Bool) × Bool => (dummyMsg c.1.1).nfKey)
        encC encBits := by
      have hd : ComputableInPolyTime (fun c : (ℕ × List Bool) × Bool => dummyMsg c.1.1)
          encC encIhatComMsg := hdummy.comp (by realize_ppt)
      realize_ppt
    exact hnf.isOraclePPTOn
  have hdc : IsOraclePPTOn (Operation := Unit) (encProd encC encIhatComMsg)
      (encProd encNat encBits)
      (fun p =>
        (fun r => (0, cfg.com.eval p.1.1.1 p.1.1.2 (encIhatComMsg (dummyMsg p.1.1.1)) r)) <$>
          ProbOracleComp.sample (cfg.com.openSample p.1.1.1)) := by
    have hopen : IsPPTOn (encProd encC encIhatComMsg) encBits
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          cfg.com.openSample p.1.1.1) := by realize_ppt
    have hdm : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool)) × List Bool =>
          encIhatComMsg (dummyMsg x.1.1.1.1))
        (encProd (encProd encC encIhatComMsg) encBits) encBits :=
      (hdummy.comp (by realize_ppt : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool)) × List Bool =>
          x.1.1.1.1) (encProd (encProd encC encIhatComMsg) encBits) encUnary)).encoding_comp
    have hpost : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool)) × List Bool =>
          (0, cfg.com.eval x.1.1.1.1 x.1.1.1.2 (encIhatComMsg (dummyMsg x.1.1.1.1)) x.2))
        (encProd (encProd encC encIhatComMsg) encBits) (encProd encNat encBits) := by realize_ppt
    exact (hopen.map_with (right := encProd encNat encBits)
      (f := fun p r => (0, cfg.com.eval p.1.1.1 p.1.1.2 (encIhatComMsg (dummyMsg p.1.1.1)) r))
      hpost).isOraclePPTOn.of_eq fun p => by
      simp only [ProbOracleComp.sample_map]
  have hdi : IsOraclePPTOn (Operation := Unit) (encProd encC (encProd encNat encIhatIssueStmt))
      encBits
      (fun p => ProbOracleComp.sample
        (cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))) :=
    (by realize_ppt : IsPPTOn (encProd encC (encProd encNat encIhatIssueStmt)) encBits
      (fun p => cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))).isOraclePPTOn
  have hdd : IsOraclePPTOn (Operation := Unit)
      (encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))) encBits
      (fun p =>
        if p.2.1 < Q p.1.1.1 then
          List.take (nfLen p.1.1.1) <$>
            ProbOracleComp.query
              ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q p.1.1.1) p.2.1, encIhatDeriveArg p.2.2.2⟩)
        else
          pure (cfg.deriveNf p.1.1.1 (dummyMsg p.1.1.1).nfKey
            p.2.2.2.ctxRed p.2.2.2.showIndex)) := by
    let encIn := encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) => p.1.1.1)
        encIn encUnary := by realize_ppt
    have htid : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) => p.2.1)
        encIn encNat := by realize_ppt
    have hQn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          Q p.1.1.1) encIn encUnary := hQ.comp hn
    have hcond : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          decide (p.2.1 < Q p.1.1.1)) encIn encBool :=
      ComputableInPolyTime.binary_lt' htid (ComputableInPolyTime.unary_to_binary.comp hQn)
    have hslot : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          min (Q p.1.1.1) p.2.1) encIn encUnary :=
      ComputableInPolyTime.binary_min_unary' hQn htid
    have harg : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          encIhatDeriveArg p.2.2.2) encIn encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          p.2.2.2) encIn encIhatDeriveArg).encoding_comp
    have hq : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          PRF.encWordMultiKeyPrfQuery ⟨min (Q p.1.1.1) p.2.1, encIhatDeriveArg p.2.2.2⟩)
        encIn encBits :=
      (PRF.encWordMultiKeyPrfQuery_mk_polyTime hslot harg).encoding_comp
    have hcap : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          nfLen p.1.1.1) encIn encUnary := hnfLen.comp hn
    have hthen : IsOraclePPTOn (Operation := Unit) encIn encBits
        (fun p => List.take (nfLen p.1.1.1) <$>
          ProbOracleComp.query
            ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q p.1.1.1) p.2.1, encIhatDeriveArg p.2.2.2⟩)) :=
      IsOraclePPTOn.query_take () hq hcap
    have helse : IsOraclePPTOn (Operation := Unit) encIn encBits
        (fun p => pure (cfg.deriveNf p.1.1.1 (dummyMsg p.1.1.1).nfKey
          p.2.2.2.ctxRed p.2.2.2.showIndex)) := by
      have hd : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
            (dummyMsg p.1.1.1).nfKey) encIn encBits := by
        have hdm := hdummy.comp hn
        realize_ppt
      exact (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          cfg.deriveNf p.1.1.1 (dummyMsg p.1.1.1).nfKey p.2.2.2.ctxRed p.2.2.2.showIndex)
        encIn encBits).isOraclePPTOn
    exact (IsOraclePPTOn.cond hcond hthen helse).of_eq fun p => by
      by_cases hlt : p.2.1 < Q p.1.1.1 <;> simp only [hlt, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true]
  have hdr : IsOraclePPTOn (Operation := Unit)
      (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits)
      (fun p => some <$> ProbOracleComp.sample
        (cfg.redeemSys.simulate p.1.1.1 p.1.1.2 (encIhatRedeemStmt p.2.2.1))) :=
    ((by realize_ppt : IsPPTOn
        (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))) encBits
        (fun p => cfg.redeemSys.simulate p.1.1.1 p.1.1.2
          (encIhatRedeemStmt p.2.2.1))).isOraclePPTOn).map
      (ComputableInPolyTime.optionSome encBits)
  exact isOraclePPTOn_ihatUnlinkSimStepWord cfg
    (n := fun c : (ℕ × List Bool) × Bool => c.1.1)
    (ck := fun c : (ℕ × List Bool) × Bool => c.1.2)
    (b := fun c : (ℕ × List Bool) × Bool => c.2)
    (sampleKey := fun c => pure (dummyMsg c.1.1).nfKey)
    (doCommit := fun c _ =>
      (fun r => (0, cfg.com.eval c.1.1 c.1.2 (encIhatComMsg (dummyMsg c.1.1)) r)) <$>
        ProbOracleComp.sample (cfg.com.openSample c.1.1))
    (doIssueProve := fun c _ s =>
      ProbOracleComp.sample (cfg.issueSys.simulate c.1.1 c.1.2 (encIhatIssueStmt s)))
    (doDerive := fun c tid _ arg =>
      if tid < Q c.1.1 then
        List.take (nfLen c.1.1) <$>
          ProbOracleComp.query
            ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q c.1.1) tid, encIhatDeriveArg arg⟩)
      else
        pure (cfg.deriveNf c.1.1 (dummyMsg c.1.1).nfKey arg.ctxRed arg.showIndex))
    (doRedeemProve := fun c _ s _ =>
      some <$> ProbOracleComp.sample (cfg.redeemSys.simulate c.1.1 c.1.2 (encIhatRedeemStmt s)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    hsk hdc hdi hdd hdr

/-- Inner per-`(n, ck, b)` loop of `ihatUnlinkPrfProgWord`. -/
private noncomputable def ihatUnlinkPrfInnerWord (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (b : Bool) : FunctionOracleComp Unit Bool := do
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

/-- Uniform strict oracle-PPT certificate for the inner loop `ihatUnlinkPrfInnerWord`. -/
private theorem isOraclePPTOn_ihatUnlinkPrfInnerWord (cfg : WordIhatConfig)
    {nfLen Q : ℕ → ℕ} (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPTOn (Operation := Unit) (encProd (encProd encUnary encBits) encBool) encBool
      (fun c => ihatUnlinkPrfInnerWord cfg nfLen Q dummyMsg A c.1.1 c.1.2 c.2) := by
  let encP := encProd encUnary encBits
  let encC := encProd encP encBool
  obtain ⟨cq, dq, hqDec⟩ := exists_ihatUnlinkQuery_decode_bound
  obtain ⟨comBound, hcomPoly, _, hcomB⟩ := exists_ihatComLengthBound cfg.com
  let qCap (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let nfCap (n : ℕ) : ℕ := (dummyMsg n).nfKey.length
  let comCap (c : (ℕ × List Bool) × Bool) : ℕ :=
    comBound c.1.1 (c.1.2.length + (encIhatComMsg (dummyMsg c.1.1)).length)
  let growth (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    8 * qCap w + 8 * nfCap c.1.1 + 8 * 0 + 4 * comCap c + 48
  have hgrowthPoly : PolyBounded
      (fun pair : ((ℕ × List Bool) × Bool) × List Bool => (encProd encC encBits pair).length)
      (fun ⟨a, w⟩ => growth a w) := by
    have hcomp : ComputableInPolyTime
        (fun pair : ((ℕ × List Bool) × Bool) × List Bool => growth pair.1 pair.2)
        (encProd encC encBits) encUnary := by
      have hn : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => pair.1.1.1)
          (encProd encC encBits) encUnary := by realize_ppt
      have hckL : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => pair.1.1.2.length)
          (encProd encC encBits) encUnary := by realize_ppt
      have hwL : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => pair.2.length)
          (encProd encC encBits) encUnary := by realize_ppt
      have hqP : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => qCap pair.2)
          (encProd encC encBits) encUnary := by dsimp only [qCap]; fun_prop
      have hdm : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => dummyMsg pair.1.1.1)
          (encProd encC encBits) encIhatComMsg := hdummy.comp hn
      have hnfP : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => nfCap pair.1.1.1)
          (encProd encC encBits) encUnary := by
        dsimp only [nfCap]
        have hk : ComputableInPolyTime
            (fun pair : ((ℕ × List Bool) × Bool) × List Bool => (dummyMsg pair.1.1.1).nfKey)
            (encProd encC encBits) encBits := by realize_ppt
        exact ComputableInPolyTime.length_bits_comp hk
      have hdmL : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool =>
            (encIhatComMsg (dummyMsg pair.1.1.1)).length)
          (encProd encC encBits) encUnary :=
        ComputableInPolyTime.length_bits_comp hdm.encoding_comp
      have hcc : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => comCap pair.1)
          (encProd encC encBits) encUnary :=
        hcomPoly.comp (hn.prod (hckL.unary_add' hdmL))
      dsimp only [growth]; fun_prop
    exact hcomp.polyBounded
  have hsim : IsOraclePPTOn encC (encProd encBool encIhatUnlinkSimState)
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg c.1.1 c.1.2 c.2))
        (A c.1.1 c.1.2)).run ⟨[], [], [], []⟩) := by
    refine hA.on.run_interpret_preprocess_open_of_bounded_growth
      (input := encC) (prepare := Prod.fst) (growth := growth) (by realize_ppt)
      (isOraclePPTOn_ihatUnlinkPrfHandlerWord cfg hnfLen hQ hdummy)
      (ComputableInPolyTime.const (⟨[], [], [], []⟩ : IhatUnlinkSimState wordIhatCarriers))
      (fun _ _ => True) (fun _ => trivial) hgrowthPoly ?_
    intro ⟨⟨n, ck⟩, b⟩ req st _ res hres
    refine ⟨trivial, le_trans
      (ihatUnlinkSimStepWord_state_growth_of_bounded_commit cfg n ck b req st
      (nfCap := nfCap n) (cidCap := 0) (comCap := comCap ((n, ck), b)) (qCap := qCap req.2)
      (hqDec req.2)
      (fun nfKey hnf => by
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnf
        exact le_refl _)
      (fun _ _ cidc hcidc => ?_) hres) (by dsimp only [growth]; omega)⟩
    simp only [OracleComp.mem_supportWith_map_iff, ProbOracleComp.support_sample] at hcidc
    obtain ⟨r, hr, rfl⟩ := hcidc
    exact ⟨by simp [encNat], hcomB n ck (encIhatComMsg (dummyMsg n)) r hr⟩
  have hpure : IsOraclePPTOn (Operation := Unit)
      (encProd encC (encProd encBool encIhatUnlinkSimState)) encBool
      (fun p => pure (decide (p.2.1 = p.1.2))) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × Bool × IhatUnlinkSimState wordIhatCarriers =>
        decide (p.2.1 = p.1.2))
      (encProd encC (encProd encBool encIhatUnlinkSimState)) encBool).isOraclePPTOn
  refine (IsOraclePPTOn.bind_with (middle := encProd encBool encIhatUnlinkSimState)
    (second := fun c res => pure (decide (res.1 = c.2)))
    hsim hpure).of_eq fun c => ?_
  unfold ihatUnlinkPrfInnerWord
  dsimp only

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkPrfProgWord`. -/
theorem isOraclePPT_ihatUnlinkPrfProgWord (cfg : WordIhatConfig)
    {nfLen Q : ℕ → ℕ} (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) := by
  let encP := encProd encUnary encBits
  let encC := encProd encP encBool
  have hcontB := isOraclePPTOn_ihatUnlinkPrfInnerWord cfg hnfLen hQ hdummy hA
  have hbit2 : IsOraclePPTOn (Operation := Unit) (encProd encP encBits) encBool
      (fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
    (isPPTOn_uniform_bool (encProd encP encBits)).isOraclePPTOn
  have hprep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × Bool => ((p.1.1.1, p.1.2), p.2))
      (encProd (encProd encP encBits) encBool) encC :=
    (((ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst encP encBits).comp
          (ComputableInPolyTime.fst (encProd encP encBits) encBool))).prod
      ((ComputableInPolyTime.snd encP encBits).comp
        (ComputableInPolyTime.fst (encProd encP encBits) encBool))).prod
      (ComputableInPolyTime.snd (encProd encP encBits) encBool)
  have hcontB2_raw := hcontB.preprocess hprep
  have hcontB2 : IsOraclePPTOn (Operation := Unit) (encProd (encProd encP encBits) encBool)
      encBool
      (fun p => ihatUnlinkPrfInnerWord cfg nfLen Q dummyMsg A p.1.1.1 p.1.2 p.2) :=
    hcontB2_raw.of_eq fun p => by dsimp only
  have hkg : IsOraclePPTOn (Operation := Unit) encP encBits
      (fun p => ProbOracleComp.sample (cfg.com.keyGen p.1)) :=
    (cfg.com.keyGen_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  have hstepCK_raw := IsOraclePPTOn.bind_with (middle := encBool)
    (second := fun (p : (ℕ × List Bool) × List Bool) (b : Bool) =>
      ihatUnlinkPrfInnerWord cfg nfLen Q dummyMsg A p.1.1 p.2 b)
    hbit2 hcontB2
  have hprog_raw := IsOraclePPTOn.bind_with (middle := encBits)
    (second := fun (p : ℕ × List Bool) (ck : List Bool) => do
      let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
      ihatUnlinkPrfInnerWord cfg nfLen Q dummyMsg A p.1 ck b)
    hkg hstepCK_raw
  refine hprog_raw.of_eq fun p => ?_
  unfold ihatUnlinkPrfProgWord ihatUnlinkPrfInnerWord
  dsimp only

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkPrfDistWord`. -/
theorem isOraclePPT_ihatUnlinkPrfDistWord
    {valid : ℕ → List Bool → Bool} {nfLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} (cfg : WordIhatConfig)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)} {A : WordIhatUnlinkAdversary}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) :=
  PRF.isOraclePPT_multiKeyPrfReductionWord hvalid hnfLen hQ hfamily
    (isOraclePPT_ihatUnlinkPrfProgWord cfg hnfLen hQ hdummy hA)

/-! ### Generic injective-input transport for lazy multi-key PRF experiments and reductions -/

private lemma list_lookup_map_inj {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (l : List (α × γ)) (x : α) :
    (l.map fun p => (f p.1, p.2)).lookup (f x) = l.lookup x := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : x = a
    · subst h; simp only [beq_self_eq_true]
    · have hf : f x ≠ f a := fun heq => h (f.injective heq)
      simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hf, ih]

private lemma mapCaches_lookup {α β γ : Type}
    (f : α ↪ β) (caches : List (ℕ × List (α × γ))) (slot : ℕ) :
    ((caches.map fun p => (p.1, p.2.map fun e => (f e.1, e.2))).lookup slot).getD [] =
      ((caches.lookup slot).getD []).map fun e => (f e.1, e.2) := by
  induction caches with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, entries⟩
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : slot = s
    · subst h; simp only [beq_self_eq_true, Option.getD_some]
    · simp only [beq_eq_false_iff_ne.mpr h, ih]

private lemma mapCaches_filter {α β γ : Type}
    (f : α ↪ β) (caches : List (ℕ × List (α × γ))) (slot : ℕ) :
    (caches.map fun p => (p.1, p.2.map fun e => (f e.1, e.2))).filter (fun p => p.1 != slot) =
      (caches.filter (fun p => p.1 != slot)).map
        fun p => (p.1, p.2.map fun e => (f e.1, e.2)) := by
  induction caches with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : (hd.1 != slot) = true
    · simp only [h, ↓reduceIte, List.map_cons, ih]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, ih]

private lemma mem_of_lookup_eq_some {α β : Type} [DecidableEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    simp only [List.lookup_cons] at h
    by_cases hxa : a = x
    · subst hxa
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr hxa] at h
      exact List.mem_cons_of_mem _ (ih h)

private def mapPrfState {Key In₁ In₂ Out : Type} (f : In₁ ↪ In₂)
    (st : PRF.MultiKeyPrfState Key In₁ Out) : PRF.MultiKeyPrfState Key In₂ Out :=
  ⟨st.keys, st.caches.map fun p => (p.1, p.2.map fun e => (f e.1, e.2))⟩

private lemma evalIdealSlot_mapPrfState {Key In₁ In₂ Out : Type} [DecidableEq In₁] [DecidableEq In₂]
    [Fintype Out] [Nonempty Out] (f : In₁ ↪ In₂) (slot : ℕ) (x : In₁)
    (st : PRF.MultiKeyPrfState Key In₁ Out) :
    (ProbComp.eval (PRF.evalIdealSlot slot x st)).map (Prod.map id (mapPrfState f)) =
      ProbComp.eval (PRF.evalIdealSlot slot (f x) (mapPrfState f st)) := by
  simp only [PRF.evalIdealSlot, mapPrfState, mapCaches_lookup, list_lookup_map_inj]
  cases ((st.caches.lookup slot).getD []).lookup x with
  | some y => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, mapPrfState]
  | none =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply,
      id_eq, mapPrfState, List.map_cons, mapCaches_filter]

private lemma evalRealSlot_mapPrfState {Key In₁ In₂ Out : Type}
    (keyGen₁ keyGen₂ : ProbComp Key) (eval₁ : Key → In₁ → Out) (eval₂ : Key → In₂ → Out)
    (f : In₁ ↪ In₂) (slot : ℕ) (x : In₁) (st : PRF.MultiKeyPrfState Key In₁ Out)
    (hkey : ProbComp.eval keyGen₁ = ProbComp.eval keyGen₂)
    (hkeys : ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
    (heval : ∀ k ∈ (ProbComp.eval keyGen₁).support, eval₁ k x = eval₂ k (f x)) :
    (ProbComp.eval (PRF.evalRealSlot keyGen₁ eval₁ slot x st)).map (Prod.map id (mapPrfState f)) =
      ProbComp.eval (PRF.evalRealSlot keyGen₂ eval₂ slot (f x) (mapPrfState f st)) := by
  simp only [PRF.evalRealSlot, mapPrfState]
  cases hlu : st.keys.lookup slot with
  | some k =>
    have hk : k ∈ (ProbComp.eval keyGen₁).support := hkeys (slot, k) (mem_of_lookup_eq_some hlu)
    simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, mapPrfState, heval k hk]
  | none =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply,
      id_eq, mapPrfState, ← hkey]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by rw [heval k hk]

private theorem runWith_liftBind_inl {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inl m) cont) s =
      (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
        ProbOracleComp.runWith O (cont x) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, PFunctor.FreeM.liftM,
    OracleComp.sumHandler, StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, ProbComp.eval_unifFin,
    ProbComp.unifOracle]

private theorem runWith_liftBind_inr {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (q : Query)
    (cont : spec q → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inr q) cont) s =
      (O q s).bind fun r => ProbOracleComp.runWith O (cont r.1) r.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  rfl

private lemma runWith_map_fst_of_queriesSatisfy {Q S₁ S₂ α : Type} {spec : Q → Type}
    (O₁ : (q : Q) → StateT S₁ PMF (spec q)) (O₂ : (q : Q) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂) (inv : S₁ → Prop) (p : Q → Prop)
    (hinv : ∀ q, p q → ∀ s, inv s → ∀ a s', (a, s') ∈ (O₁ q s).support → inv s')
    (hstep : ∀ q, p q → ∀ s, inv s → (O₁ q s).map (Prod.map id rep) = O₂ q (rep s))
    {prog : ProbOracleComp spec α} (hp : prog.QueriesSatisfy p) :
    ∀ s, inv s →
      (ProbOracleComp.runWith O₁ prog s).map Prod.fst =
        (ProbOracleComp.runWith O₂ prog (rep s)).map Prod.fst := by
  induction prog with
  | pure a =>
    intro s _
    change (ProbOracleComp.runWith O₁ (pure a) s).map Prod.fst =
      (ProbOracleComp.runWith O₂ (pure a) (rep s)).map Prod.fst
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont ih =>
    intro s hs
    have hlb := (OracleComp.QueriesSatisfy.liftBind_iff
      (p := Sum.elim (fun _ => True) p) (q := q) (cont := cont)).mp hp
    cases q with
    | inl m =>
      simp only [runWith_liftBind_inl, PMF.map_bind]
      exact congrArg _ (funext fun x => ih x (hlb.2 x) s hs)
    | inr q =>
      simp only [runWith_liftBind_inr, PMF.map_bind]
      rw [← hstep q hlb.1 s hs, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hm => ?_
      simp only [Prod.map_apply, id_eq, Function.comp_def]
      exact ih r (hlb.2 r) s' (hinv q hlb.1 s hs r s' hm)

/-- Generic injective-input law equality for `PRF.multiKeyPrfExperiment`. -/
private theorem eval_multiKeyPrfExperiment_map_inj {Key In₁ In₂ Out : Type}
    [DecidableEq In₁] [DecidableEq In₂] [Fintype Out] [Nonempty Out]
    (keyGen₁ keyGen₂ : ProbComp Key) (eval₁ : Key → In₁ → Out) (eval₂ : Key → In₂ → Out)
    (f : In₁ ↪ In₂) (p : In₁ → Prop)
    (hkey : ProbComp.eval keyGen₁ = ProbComp.eval keyGen₂)
    (heval : ∀ k ∈ (ProbComp.eval keyGen₁).support, ∀ x, p x → eval₁ k x = eval₂ k (f x))
    (P : ProbOracleComp (fun _ : PRF.MultiKeyPrfQuery In₁ => Out) Bool)
    (hp : P.QueriesSatisfy fun q => p q.input) (ideal : Bool) :
    ProbComp.eval (PRF.multiKeyPrfExperiment keyGen₁ eval₁ P ideal) =
      (ProbOracleComp.runWith
        (fun (mq : PRF.MultiKeyPrfQuery In₁) st =>
          ProbComp.eval (if ideal then PRF.evalIdealSlot mq.slot (f mq.input) st
            else PRF.evalRealSlot keyGen₂ eval₂ mq.slot (f mq.input) st))
        P ⟨[], []⟩).map Prod.fst := by
  simp only [PRF.multiKeyPrfExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]
  cases ideal with
  | true =>
    simp only [↓reduceIte]
    refine runWith_map_fst_of_queriesSatisfy _ _
      (mapPrfState f)
      (fun st => ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
      (fun mq => p mq.input)
      (fun mq _ st hst a st' hm => by
        simp only [PRF.evalIdealSlot] at hm
        cases hlu : ((st.caches.lookup mq.slot).getD []).lookup mq.input with
        | some y =>
          simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hst
        | none =>
          simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          obtain ⟨_, _, _, rfl⟩ := hm; exact hst)
      (fun mq _ st _ => by exact evalIdealSlot_mapPrfState f mq.slot mq.input st)
      hp ⟨[], []⟩ (fun _ h => nomatch h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine runWith_map_fst_of_queriesSatisfy _ _
      (mapPrfState f)
      (fun st => ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
      (fun mq => p mq.input)
      (fun mq _ st hst a st' hm => by
        simp only [PRF.evalRealSlot] at hm
        cases hlu : st.keys.lookup mq.slot with
        | some k =>
          simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hst
        | none =>
          simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          obtain ⟨k, hk, _, rfl⟩ := hm
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hk
          · exact hst e he)
      (fun mq hmq st hst => by
        exact evalRealSlot_mapPrfState keyGen₁ keyGen₂ eval₁ eval₂ f mq.slot mq.input st
          hkey hst (fun k hk => heval k hk mq.input hmq))
      hp ⟨[], []⟩ (fun _ h => nomatch h)

/-- Generic injective-input law equality for `PRF.prfExperiment ... (PRF.multiKeyPrfReduction ...)`.
-/
private theorem eval_prfExperiment_multiKeyPrfReduction_map_inj {Key In₁ In₂ Out : Type}
    [DecidableEq In₁] [DecidableEq In₂] [Fintype Out] [Nonempty Out]
    (keyGen₁ keyGen₂ : ProbComp Key) (eval₁ : Key → In₁ → Out) (eval₂ : Key → In₂ → Out)
    (f : In₁ ↪ In₂) (p : In₁ → Prop) (Q : ℕ)
    (hkey : ProbComp.eval keyGen₁ = ProbComp.eval keyGen₂)
    (heval : ∀ k ∈ (ProbComp.eval keyGen₁).support, ∀ x, p x → eval₁ k x = eval₂ k (f x))
    (P : ProbOracleComp (fun _ : PRF.MultiKeyPrfQuery In₁ => Out) Bool)
    (hp : P.QueriesSatisfy fun q => p q.input) (ideal : Bool) :
    ProbComp.eval (PRF.prfExperiment keyGen₁ eval₁
        (PRF.multiKeyPrfReduction keyGen₁ eval₁ Q P) ideal) =
      ProbComp.eval (PRF.prfExperiment keyGen₂ eval₂
        (PRF.multiKeyPrfReduction keyGen₂ eval₂ Q
          (P.simulate fun mq => ProbOracleComp.query ⟨mq.slot, f mq.input⟩)) ideal) := by
  cases Q with
  | zero =>
    cases ideal <;>
      simp only [PRF.multiKeyPrfReduction, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_const, PMF.pure_map]
  | succ q =>
    cases ideal with
    | false =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        ProbOracleComp.run_simulateState, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_runState, ← hkey]
      simp only [StateT.run]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun chalKey hchal => ?_
      refine congrArg _ (funext fun slotStar => ?_)
      have hL :
          ((ProbOracleComp.runWith
              (fun mq st =>
                ProbComp.eval ((if mq.slot < slotStar.val then
                    ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
                  else if mq.slot = slotStar.val then do
                    let y ← ProbOracleComp.query mq.input
                    return (y, st)
                  else
                    ProbOracleComp.sample (PRF.evalRealSlot keyGen₁ eval₁ mq.slot mq.input st)).run
                  fun x => pure (eval₁ chalKey x)))
              P ⟨[], []⟩).bind fun x => PMF.pure x.1) =
          (ProbOracleComp.runWith
              (fun mq st =>
                if mq.slot < slotStar.val then ProbComp.eval (PRF.evalIdealSlot mq.slot mq.input st)
                else if mq.slot = slotStar.val then PMF.pure (eval₁ chalKey mq.input, st)
                else ProbComp.eval (PRF.evalRealSlot keyGen₁ eval₁ mq.slot mq.input st))
              P ⟨[], []⟩).map Prod.fst := by
        rw [PMF.map]
        refine congrArg (fun d => d.bind fun x => PMF.pure x.1)
          (congrArg (fun o => ProbOracleComp.runWith o P
            (⟨[], []⟩ : PRF.MultiKeyPrfState Key In₁ Out))
          (funext fun mq => funext fun st => ?_))
        split_ifs <;>
          simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, ProbOracleComp.run_query,
            ProbOracleComp.run_pure, pure_bind, ProbComp.eval_pure]
      have hR :
          ((ProbOracleComp.runWith
              (fun (mq : PRF.MultiKeyPrfQuery In₂) (st : PRF.MultiKeyPrfState Key In₂ Out) =>
                ProbComp.eval ((if mq.slot < slotStar.val then
                    ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
                  else if mq.slot = slotStar.val then do
                    let y ← ProbOracleComp.query mq.input
                    return (y, st)
                  else
                    ProbOracleComp.sample (PRF.evalRealSlot keyGen₂ eval₂ mq.slot mq.input st)).run
                  fun x => pure (eval₂ chalKey x)))
              (P.simulate fun mq => ProbOracleComp.query ⟨mq.slot, f mq.input⟩)
              (⟨[], []⟩ : PRF.MultiKeyPrfState Key In₂ Out)).bind
              fun x => PMF.pure x.1) =
          (ProbOracleComp.runWith
              (fun mq st =>
                if mq.slot < slotStar.val then
                  ProbComp.eval (PRF.evalIdealSlot mq.slot (f mq.input) st)
                else if mq.slot = slotStar.val then PMF.pure (eval₂ chalKey (f mq.input), st)
                else ProbComp.eval (PRF.evalRealSlot keyGen₂ eval₂ mq.slot (f mq.input) st))
              P (⟨[], []⟩ : PRF.MultiKeyPrfState Key In₂ Out)).map Prod.fst := by
        rw [ProbOracleComp.runWith_simulate, PMF.map]
        refine congrArg (fun d => d.bind fun x => PMF.pure x.1)
          (congrArg (fun o => ProbOracleComp.runWith o P
            (⟨[], []⟩ : PRF.MultiKeyPrfState Key In₂ Out))
          (funext fun mq => funext fun st => ?_))
        simp only [ProbOracleComp.runWith_query]
        split_ifs <;>
          simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, ProbOracleComp.run_query,
            ProbOracleComp.run_pure, pure_bind, ProbComp.eval_pure]
      rw [hL, hR]
      refine runWith_map_fst_of_queriesSatisfy _ _ (mapPrfState f)
        (fun st => ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
        (fun mq => p mq.input)
        (fun mq _ st hst a st' hm => by
          split_ifs at hm
          · simp only [PRF.evalIdealSlot] at hm
            cases hlu : ((st.caches.lookup mq.slot).getD []).lookup mq.input with
            | some _ =>
              simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hst
            | none =>
              simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              obtain ⟨_, _, _, rfl⟩ := hm; exact hst
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hst
          · simp only [PRF.evalRealSlot] at hm
            cases hlu : st.keys.lookup mq.slot with
            | some _ =>
              simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hst
            | none =>
              simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              obtain ⟨k, hk, _, rfl⟩ := hm
              intro e he
              rcases List.mem_cons.mp he with rfl | he
              · exact hk
              · exact hst e he)
        (fun mq hmq st hst => by
          split_ifs
          · exact evalIdealSlot_mapPrfState f mq.slot mq.input st
          · simp only [PMF.pure_map, Prod.map_apply, id_eq, heval chalKey hchal mq.input hmq]
          · exact evalRealSlot_mapPrfState keyGen₁ keyGen₂ eval₁ eval₂ f mq.slot mq.input st
              hkey hst (fun k hk => heval k hk mq.input hmq))
        hp ⟨[], []⟩ (fun _ h => nomatch h)
    | true =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, ↓reduceIte,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      refine congrArg _ (funext fun slotStar => ?_)
      have hL :
          (ProbComp.eval ((((ProbOracleComp.simulateState
              (fun mq st =>
                if mq.slot < slotStar.val then
                  ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
                else if mq.slot = slotStar.val then do
                  let y ← ProbOracleComp.query mq.input
                  return (y, st)
                else
                  ProbOracleComp.sample (PRF.evalRealSlot keyGen₁ eval₁ mq.slot mq.input st))
              P).run ⟨[], []⟩).runState (memoize fun _ => ProbComp.uniform Out)).run [])).map
            (fun x => x.1.1) =
          (ProbOracleComp.runWith
            (fun (mq : PRF.MultiKeyPrfQuery In₁)
                (st : PRF.MultiKeyPrfState Key In₁ Out × List (In₁ × Out)) =>
              if mq.slot < slotStar.val then
                (ProbComp.eval (PRF.evalIdealSlot mq.slot mq.input st.1)).map
                  fun x => (x.1, (x.2, st.2))
              else if mq.slot = slotStar.val then
                (ProbComp.eval (memoize (fun _ => ProbComp.uniform Out) mq.input st.2)).map
                  fun x => (x.1, (st.1, x.2))
              else
                (ProbComp.eval (PRF.evalRealSlot keyGen₁ eval₁ mq.slot mq.input st.1)).map
                  fun x => (x.1, (x.2, st.2)))
            P (⟨[], []⟩, [])).map Prod.fst := by
        rw [ProbOracleComp.eval_runState, ProbOracleComp.simulateState,
          ProbOracleComp.runWith_run_interpret, PMF.map_comp]
        refine congrArg (PMF.map Prod.fst) (congrArg (fun o =>
          ProbOracleComp.runWith o P
            ((⟨[], []⟩ : PRF.MultiKeyPrfState Key In₁ Out), ([] : List (In₁ × Out))))
          (funext fun mq => funext fun ⟨s, ext⟩ => ?_))
        dsimp only [StateT.run]
        split_ifs <;>
          simp only [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind,
            PMF.pure_bind, Function.comp_def]
      have hR :
          (ProbComp.eval ((((ProbOracleComp.simulateState
              (fun (mq : PRF.MultiKeyPrfQuery In₂) (st : PRF.MultiKeyPrfState Key In₂ Out) =>
                if mq.slot < slotStar.val then
                  ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
                else if mq.slot = slotStar.val then do
                  let y ← ProbOracleComp.query mq.input
                  return (y, st)
                else
                  ProbOracleComp.sample (PRF.evalRealSlot keyGen₂ eval₂ mq.slot mq.input st))
              (P.simulate fun mq => ProbOracleComp.query ⟨mq.slot, f mq.input⟩)).run
                (⟨[], []⟩ : PRF.MultiKeyPrfState Key In₂ Out)).runState
                (memoize fun _ => ProbComp.uniform Out)).run [])).map
            (fun x => x.1.1) =
          (ProbOracleComp.runWith
            (fun (mq : PRF.MultiKeyPrfQuery In₁)
                (st : PRF.MultiKeyPrfState Key In₂ Out × List (In₂ × Out)) =>
              if mq.slot < slotStar.val then
                (ProbComp.eval (PRF.evalIdealSlot mq.slot (f mq.input) st.1)).map
                  fun x => (x.1, (x.2, st.2))
              else if mq.slot = slotStar.val then
                (ProbComp.eval (memoize (fun _ => ProbComp.uniform Out) (f mq.input) st.2)).map
                  fun x => (x.1, (st.1, x.2))
              else
                (ProbComp.eval (PRF.evalRealSlot keyGen₂ eval₂ mq.slot (f mq.input) st.1)).map
                  fun x => (x.1, (x.2, st.2)))
            P (⟨[], []⟩, [])).map Prod.fst := by
        rw [ProbOracleComp.eval_runState, ProbOracleComp.simulateState,
          ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate, PMF.map_comp]
        refine congrArg (PMF.map Prod.fst) (congrArg (fun o =>
          ProbOracleComp.runWith o P
            ((⟨[], []⟩ : PRF.MultiKeyPrfState Key In₂ Out), ([] : List (In₂ × Out))))
          (funext fun mq => funext fun ⟨s, ext⟩ => ?_))
        simp only [ProbOracleComp.runWith_query, StateT.run]
        split_ifs <;>
          simp only [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind,
            PMF.pure_bind, Function.comp_def]
      simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        (hL.trans ((runWith_map_fst_of_queriesSatisfy _ _
          (fun p : PRF.MultiKeyPrfState Key In₁ Out × List (In₁ × Out) =>
            (mapPrfState f p.1, p.2.map fun e => (f e.1, e.2)))
          (fun p => ∀ e ∈ p.1.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
          (fun mq => p mq.input)
          (fun mq _ ⟨s, ext⟩ hst a ⟨s', ext'⟩ hm => by
            dsimp only at hst hm ⊢
            split_ifs at hm
            · simp only [PMF.mem_support_map_iff] at hm
              obtain ⟨⟨y, s₁⟩, hm₁, heq⟩ := hm
              rcases Prod.mk.inj heq with ⟨_, hstEq⟩
              rcases Prod.mk.inj hstEq with ⟨rfl, _⟩
              simp only [PRF.evalIdealSlot] at hm₁
              cases hlu : ((s.caches.lookup mq.slot).getD []).lookup mq.input with
              | some _ =>
                simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm₁
                rcases hm₁ with ⟨_, rfl⟩; exact hst
              | none =>
                simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hm₁
                obtain ⟨_, _, _, rfl⟩ := hm₁; exact hst
            · simp only [PMF.mem_support_map_iff] at hm
              obtain ⟨⟨y, ext₁⟩, _, heq⟩ := hm
              rcases Prod.mk.inj heq with ⟨_, hstEq⟩
              rcases Prod.mk.inj hstEq with ⟨rfl, _⟩; exact hst
            · simp only [PMF.mem_support_map_iff] at hm
              obtain ⟨⟨y, s₁⟩, hm₁, heq⟩ := hm
              rcases Prod.mk.inj heq with ⟨_, hstEq⟩
              rcases Prod.mk.inj hstEq with ⟨rfl, _⟩
              simp only [PRF.evalRealSlot] at hm₁
              cases hlu : s.keys.lookup mq.slot with
              | some _ =>
                simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm₁
                rcases hm₁ with ⟨_, rfl⟩; exact hst
              | none =>
                simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hm₁
                obtain ⟨k, hk, _, rfl⟩ := hm₁
                intro e he
                rcases List.mem_cons.mp he with rfl | he
                · exact hk
                · exact hst e he)
          (fun mq hmq ⟨s, ext⟩ hst => by
            dsimp only at hst ⊢
            split_ifs
            · rw [← evalIdealSlot_mapPrfState f mq.slot mq.input s]
              simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq]
            · simp only [memoize, list_lookup_map_inj]
              cases ext.lookup mq.input with
              | some y =>
                simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
              | none =>
                simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
                  Prod.map_apply, id_eq, List.map_cons]
            · rw [← evalRealSlot_mapPrfState keyGen₁ keyGen₂ eval₁ eval₂ f mq.slot mq.input s
                hkey hst (fun k hk => heval k hk mq.input hmq)]
              simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq])
          hp (⟨[], []⟩, []) (fun _ h => nomatch h)).trans hR.symm))

/-! ### Exact `ihatUnlinkPrfProgWord.toTyped` simulation and advantage equalities -/

/-- Exact oracle-parametric simulation relating `(ihatUnlinkPrfProgWord ...).toTyped` to the
`ck`-averaged `ihatUnlinkPrfProg` transported along `encIhatDeriveArg`, for ANY stateful oracle
`O : PRF.MultiKeyPrfQuery (List Bool) → StateT S PMF (BitString (nfLen n))`. -/
private theorem eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq {S : Type}
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (O : PRF.MultiKeyPrfQuery (List Bool) → StateT S PMF (BitString (nfLen n))) (s₀ : S) :
    (ProbOracleComp.runWith O
        ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n) s₀).map Prod.fst =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbOracleComp.runWith (fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st)
          (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) s₀).map Prod.fst := by
  let oWord : Unit × List Bool → StateT S PMF (List Bool) := fun req st =>
    let q := PRF.wordMultiKeyPrfQueryDecoder.decode req.2
    if q.slot < Q n && valid n q.input then
      (O ⟨q.slot, q.input⟩ st).map (Prod.map List.ofFn id)
    else PMF.pure ([], st)
  have hL :
      (ProbOracleComp.runWith O
          ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n) s₀).map
        Prod.fst =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbOracleComp.runWith
            (fun req st =>
              (ProbOracleComp.runWith oWord
                (ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg n ck b req st.1) st.2).map
                fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e')))
            (A n ck) (⟨[], [], [], []⟩, s₀)).map fun x => decide (x.1 = b) := by
    rw [PRF.WordMultiKeyPrfDistinguisher.toTyped, ProbOracleComp.runWith_simulate]
    have hOW :
        (fun req : Unit × List Bool =>
          ProbOracleComp.runWith O
            (let q := PRF.wordMultiKeyPrfQueryDecoder.decode req.2
            if q.slot < Q n && valid n q.input then
              List.ofFn <$> ProbOracleComp.query ⟨q.slot, q.input⟩
            else pure [])) = oWord := by
      funext req st
      dsimp only [oWord]
      split_ifs
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      · simp only [ProbOracleComp.runWith_pure]
    rw [hOW]
    simp only [ihatUnlinkPrfProgWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, ProbComp.eval_uniform, ProbOracleComp.runWith_run_interpret]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, StateT.run, Function.comp_def]
  rw [hL]
  refine congrArg _ (funext fun ck => ?_)
  let oExt : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)) →
      StateT S PMF (BitString (nfLen n)) :=
    fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st
  let oStep (b : Bool) := fun (req : Unit × List Bool)
      (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S) =>
    let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
    (ProbOracleComp.runWith oExt
      (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
        (pure (dummyMsg n).nfKey)
        (fun _ => (fun r => (0, (cfg.toFixedNfTyped nfLen n ck).mint.com.eval (dummyMsg n) r)) <$>
          ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).mint.com.openSample)
        (fun _ s => ProbOracleComp.sample
          ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
        (fun tid _ arg =>
          if tid < Q n then ProbOracleComp.query ⟨tid, arg⟩
          else pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval (dummyMsg n).nfKey arg))
        (fun _ s _ => some <$> ProbOracleComp.sample
          ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s))
        q st.1) st.2).map
      fun ⟨⟨r, s'⟩, e'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', e'))
  have hR :
      (ProbOracleComp.runWith oExt
        (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
          (A.toFixedNfTyped nfLen n ck)) s₀).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, s₀)).map
          fun x => decide (x.1 = b) := by
    have hInner (b : Bool) :
        (ProbOracleComp.runWith oExt
          ((ProbOracleComp.simulateState
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
              (pure (dummyMsg n).nfKey)
              (fun _ =>
                (fun r => (0, (cfg.toFixedNfTyped nfLen n ck).mint.com.eval (dummyMsg n) r)) <$>
                ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).mint.com.openSample)
              (fun _ s => ProbOracleComp.sample
                ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
              (fun tid _ arg =>
                if tid < Q n then ProbOracleComp.query ⟨tid, arg⟩
                else pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval (dummyMsg n).nfKey arg))
              (fun _ s _ => some <$> ProbOracleComp.sample
                ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s)))
            (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩) s₀).map (fun x => x.1.1) =
        (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, s₀)).map Prod.fst := by
      rw [ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret,
        WordIhatUnlinkAdversary.toFixedNfTyped, ProbOracleComp.runWith_simulate]
      have hO :
          (fun req : Unit × List Bool =>
            ProbOracleComp.runWith
              (fun q state =>
                (ProbOracleComp.runWith oExt
                  (StateT.run (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
                    (pure (dummyMsg n).nfKey)
                    (fun _ =>
                      (fun r =>
                        (0, (cfg.toFixedNfTyped nfLen n ck).mint.com.eval (dummyMsg n) r)) <$>
                        ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).mint.com.openSample)
                    (fun _ s => ProbOracleComp.sample
                      ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
                    (fun tid _ arg =>
                      if tid < Q n then
                        ProbOracleComp.query
                          (spec := fun _ : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)) =>
                            BitString (nfLen n)) ⟨tid, arg⟩
                      else pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval (dummyMsg n).nfKey arg))
                    (fun _ s _ => some <$> ProbOracleComp.sample
                      ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s))
                    q) state.1) state.2).map
                  fun x => (x.1.1, x.1.2, x.2))
              (encIhatUnlinkFixedNfReplyFor (nfLen n)
                (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)) <$>
                ProbOracleComp.query
                  (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)))) =
          oStep b := by
        funext req st
        simp only [oStep, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, StateT.run,
          PMF.map_comp, Prod.map_apply, id_eq, Function.comp_def]
      rw [hO, PMF.map_comp]
      rfl
    have hdec (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
    have hcf := IhatUnlink.eval_coinFlip_eq_bitGame fun b =>
      (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, s₀)).map Prod.fst
    refine Eq.trans ?_ (hcf.trans (by
      simp only [IhatUnlink.bitGame, hdec, PMF.map_comp, Function.comp_def]))
    simp only [ihatUnlinkPrfProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun coin => ?_)
    have hI := congrArg (PMF.map fun guess => decide (guess = decide (coin.val = 1)))
      (hInner (decide (coin.val = 1)))
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hI
  rw [hR]
  refine congrArg _ (funext fun b => ?_)
  let rep : IhatUnlinkSimState wordIhatCarriers × S →
      IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S :=
    fun st => (ihatSimStateToFixedNf (nfLen n) st.1, st.2)
  have hderive_step : ∀ (tid : ℕ) (arg : IhatDeriveArg (List Bool))
      (hbc : belowCap (cfg.maxShowsCap n) arg.showIndex) (e : S),
      (ProbOracleComp.runWith oWord
        (if tid < Q n then
          List.take (nfLen n) <$>
            ProbOracleComp.query
              ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q n) tid, encIhatDeriveArg arg⟩)
         else pure (cfg.deriveNf n (dummyMsg n).nfKey arg.ctxRed arg.showIndex)) e) =
      (ProbOracleComp.runWith oExt
        (if tid < Q n then ProbOracleComp.query ⟨tid, arg⟩
         else pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval (dummyMsg n).nfKey arg)) e).map
        (Prod.map List.ofFn id) := by
    intro tid arg hbc e
    by_cases hlt : tid < Q n
    · have hmin : min (Q n) tid = tid := Nat.min_eq_right (Nat.le_of_lt hlt)
      have hv : valid n (encIhatDeriveArg arg) = true := hvalid_arg arg hbc
      simp only [hlt, ↓reduceIte, hmin, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        oWord, oExt, PRF.wordMultiKeyPrfQueryDecoder.decode_enc, decide_true, hv, Bool.and_self,
        PMF.map_comp, Function.comp_def]
      refine congrArg (fun g => PMF.map g _) (funext fun ⟨y, s'⟩ => ?_)
      simp only [Prod.map_apply, id_eq]
      rw [List.take_of_length_le (by rw [List.length_ofFn])]
    · have hnfL := hlen (dummyMsg n).nfKey arg.ctxRed arg.showIndex
      simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
        id_eq, IhatConfig.deriveEval, WordIhatConfig.toFixedNfTyped, BitString.ofFn_ofList hnfL]
  have hmap := congrArg (PMF.map fun guess => decide (guess = b))
    (ProbOracleComp.runWith_map_fst_of_invariant
      (fun req st =>
        (ProbOracleComp.runWith oWord
          (ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg n ck b req st.1) st.2).map
          fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e')))
      (oStep b) rep (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun req ⟨s, e⟩ _ => by
        dsimp only [oStep, ihatUnlinkPrfHandlerWord, ihatUnlinkSimStepWord]
        cases hq : ihatUnlinkQueryDecoder.decode req.2 with
        | issueStart pk ctxIss =>
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor, pure_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord,
            blindComOfWord, WordPresentationSystem.toPresentationSystem, PMF.map_bind,
            PMF.bind_map, PMF.pure_map, PMF.map_comp, Prod.map_apply, id_eq,
            Function.comp_def, rep, ihatSimStateToFixedNf, List.map_append, List.map_singleton,
            List.length_map, Option.map_some]
        | issueFinish pid resp =>
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor, rep, ihatSimStateToFixedNf, List.getElem?_map,
            WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped, WordSignatureScheme.toScheme]
          cases s.pending[pid]? with
          | none =>
            simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm]
          | some o => cases o with
            | none =>
              simp only [Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
            | some pend =>
              simp only [Option.map_some]
              by_cases hv : cfg.sig.verify pend.pk (cfg.tag n ck pend.c pend.ctxIss) resp = true
              · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                  Prod.map_apply, id_eq, pmf_norm, List.length_map, List.map_set, List.map_append,
                  List.map_singleton, Option.map_none]
              · simp only [Bool.not_eq_true] at hv
                simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm, List.map_set,
                  Option.map_none]
        | redeem tid anchors ctxRed chal showIndex maxShows =>
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor, rep, ihatSimStateToFixedNf, List.getElem?_map]
          cases s.tokens[tid]? with
          | none =>
            simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm]
          | some ht =>
            simp only [Option.map_some, ihatSimStateToFixedNf_collides]
            by_cases hcol : IHAT.collidesWithChallenge s.chalQueries tid ctxRed showIndex = true
            · simp only [hcol, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                Prod.map_apply, id_eq, Option.map_none, pmf_norm]
            · simp only [Bool.not_eq_true] at hcol
              simp only [hcol, Bool.false_eq_true, ↓reduceIte]
              have hokEq :
                  (IHAT.validAnchorSet anchors &&
                    (cfg.toFixedNfTyped nfLen n ck).withinCaps
                      ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
                    decide (showIndex < maxShows)) =
                  (IHAT.validAnchorSet anchors &&
                    (cfg.toTyped n ck).withinCaps
                      ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
                    decide (showIndex < maxShows)) := rfl
              rw [hokEq]
              cases hok : (IHAT.validAnchorSet anchors &&
                  (cfg.toTyped n ck).withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
                  decide (showIndex < maxShows)) with
              | false =>
                simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, Option.map_none, pmf_norm]
              | true =>
                have hbc : belowCap (cfg.maxShowsCap n) showIndex := by
                  simp only [Bool.and_eq_true, IhatConfig.withinCaps, WordIhatConfig.toTyped,
                    decide_eq_true_eq] at hok
                  cases hcap : cfg.maxShowsCap n with
                  | none => trivial
                  | some m =>
                    simp only [hcap, withinCap, decide_eq_true_eq] at hok
                    exact Nat.lt_of_lt_of_le hok.2 hok.1.2.1
                have hsigF : (cfg.toFixedNfTyped nfLen n ck).mint.sig = cfg.sig.toScheme n := rfl
                have htagF : (cfg.toFixedNfTyped nfLen n ck).mint.tag = cfg.tag n ck := rfl
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, WordIhatConfig.toTyped,
                  hsigF, htagF, WordSignatureScheme.toScheme]
                cases List.findLastMatchIdx? (fun pk =>
                    cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
                | none =>
                  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                    Prod.map_apply, id_eq, Option.map_none, pmf_norm]
                | some idx' =>
                  conv_lhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind]
                  conv_rhs => rw [ProbOracleComp.runWith_bind]
                  rw [hderive_step tid ⟨ctxRed, showIndex⟩ hbc e]
                  have hredSim : (cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve =
                      fun stmt => cfg.redeemSys.simulate n ck
                        (encIhatRedeemStmt ⟨stmt.anchors, stmt.ctxIss, stmt.ctxRed, stmt.chal,
                          stmt.maxShows, List.ofFn stmt.nf⟩) := rfl
                  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, hredSim,
                    IhatRedeemStmt.ofParams, PMF.map_bind, PMF.bind_map,
                    PMF.pure_map, PMF.map_comp, Prod.map, id_eq, Option.map_some,
                    List.map_cons, Function.comp_def]
        | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
          dsimp only [rep]
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor]
          have htok0 : (ihatSimStateToFixedNf (nfLen n) s).tokens[tid0]? =
              s.tokens[tid0]?.map fun t =>
                (⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩ :
                  IhatSimToken (wordIhatCarriersOf (BitString (nfLen n)))) :=
            List.getElem?_map
          have htok1 : (ihatSimStateToFixedNf (nfLen n) s).tokens[tid1]? =
              s.tokens[tid1]?.map fun t =>
                (⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩ :
                  IhatSimToken (wordIhatCarriersOf (BitString (nfLen n)))) :=
            List.getElem?_map
          rw [htok0]
          cases s.tokens[tid0]? with
          | none =>
            simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm]
          | some ht0 =>
            rw [htok1]
            cases s.tokens[tid1]? with
            | none =>
              simp only [Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
            | some ht1 =>
              have hn0 {d : Decidable _} :
                  @decide ((⟨tid0, ctxRed, showIndex0⟩ :
                      IHAT.UnlinkNormRecord
                        (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) ∉
                    (ihatSimStateToFixedNf (nfLen n) s).normQueries) d =
                  decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries) :=
                decide_eq_decide.mpr (not_congr
                  (ihatSimStateToFixedNf_mem_norm (nfLen n) s.normQueries tid0 ctxRed showIndex0))
              have hn1 {d : Decidable _} :
                  @decide ((⟨tid1, ctxRed, showIndex1⟩ :
                      IHAT.UnlinkNormRecord
                        (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) ∉
                    (ihatSimStateToFixedNf (nfLen n) s).normQueries) d =
                  decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries) :=
                decide_eq_decide.mpr (not_congr
                  (ihatSimStateToFixedNf_mem_norm (nfLen n) s.normQueries tid1 ctxRed showIndex1))
              have hpat : IHAT.preservesChallengePattern
                  (ihatSimStateToFixedNf (nfLen n) s).chalQueries
                  tid0 tid1 ctxRed showIndex0 showIndex1 =
                  IHAT.preservesChallengePattern s.chalQueries
                  tid0 tid1 ctxRed showIndex0 showIndex1 :=
                ihatSimStateToFixedNf_pattern (nfLen n) s.chalQueries
                  tid0 tid1 ctxRed showIndex0 showIndex1
              simp only [Option.map_some, hn0, hn1, hpat]
              by_cases hadm :
                  ht0.ctxIss = ht1.ctxIss ∧ IHAT.validAnchorSet anchors = true ∧
                  (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) ∧
                  showIndex0 < maxShows ∧ showIndex1 < maxShows ∧
                  (⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries ∧
                  (⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries ∧
                  IHAT.preservesChallengePattern s.chalQueries tid0 tid1 ctxRed
                    showIndex0 showIndex1 = true
              · have hadmT {d₁ d₂ d₃ d₄ d₅ d₆} :
                    (@decide (ht0.ctxIss = ht1.ctxIss) d₁ && IHAT.validAnchorSet anchors &&
                      @decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) d₂ &&
                      @decide (showIndex0 < maxShows) d₃ &&
                      @decide (showIndex1 < maxShows) d₄ &&
                      @decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                        s.normQueries) d₅ &&
                      @decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                        s.normQueries) d₆ &&
                      IHAT.preservesChallengePattern s.chalQueries tid0 tid1 ctxRed
                        showIndex0 showIndex1) = true := by
                  rcases hadm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
                simp only [hadmT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hcapsEq :
                    (cfg.toFixedNfTyped nfLen n ck).withinCaps
                      ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ =
                    (cfg.toTyped n ck).withinCaps
                      ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ := rfl
                rw [hcapsEq]
                cases hcaps : (cfg.toTyped n ck).withinCaps
                    ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
                    ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, Option.map_none, pmf_norm,
                    ihatSimStateToFixedNf, List.map_cons]
                | true =>
                  rcases hadm with ⟨_, _, _, hs0, hs1, _, _, _⟩
                  have hbc :
                      belowCap (cfg.maxShowsCap n) (if b then showIndex1 else showIndex0) := by
                    simp only [IhatConfig.withinCaps, WordIhatConfig.toTyped,
                      Bool.and_eq_true] at hcaps
                    cases hcap : cfg.maxShowsCap n with
                    | none => trivial
                    | some m =>
                      simp only [hcap, withinCap, decide_eq_true_eq] at hcaps
                      cases b
                      · exact Nat.lt_of_lt_of_le hs0 hcaps.1
                      · exact Nat.lt_of_lt_of_le hs1 hcaps.1
                  have hsigF : (cfg.toFixedNfTyped nfLen n ck).mint.sig = cfg.sig.toScheme n := rfl
                  have htagF : (cfg.toFixedNfTyped nfLen n ck).mint.tag = cfg.tag n ck := rfl
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    WordIhatConfig.toTyped, hsigF, htagF, WordSignatureScheme.toScheme]
                  have htokIf :
                      (if b then
                          (IhatSimToken.mk ht1.cid ht1.pk ht1.ctxIss ht1.nfKey ht1.c ht1.sig :
                            IhatSimToken (wordIhatCarriersOf (BitString (nfLen n))))
                        else IhatSimToken.mk ht0.cid ht0.pk ht0.ctxIss ht0.nfKey ht0.c ht0.sig) =
                      IhatSimToken.mk (C := wordIhatCarriersOf (BitString (nfLen n)))
                        (if b then ht1 else ht0).cid (if b then ht1 else ht0).pk
                        (if b then ht1 else ht0).ctxIss (if b then ht1 else ht0).nfKey
                        (if b then ht1 else ht0).c (if b then ht1 else ht0).sig := by
                    cases b <;> rfl
                  rw [htokIf]
                  cases List.findLastMatchIdx? (fun pk =>
                      cfg.sig.verify pk (cfg.tag n ck (if b then ht1 else ht0).c
                        (if b then ht1 else ht0).ctxIss) (if b then ht1 else ht0).sig) anchors with
                  | none =>
                    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                      Prod.map_apply, id_eq, Option.map_none, pmf_norm, ihatSimStateToFixedNf,
                      List.map_cons]
                  | some idx' =>
                    conv_lhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind]
                    conv_rhs => rw [ProbOracleComp.runWith_bind]
                    rw [hderive_step (if b then tid1 else tid0)
                      ⟨ctxRed, if b then showIndex1 else showIndex0⟩ hbc e]
                    have hredSim : (cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve =
                        fun stmt => cfg.redeemSys.simulate n ck
                          (encIhatRedeemStmt ⟨stmt.anchors, stmt.ctxIss, stmt.ctxRed, stmt.chal,
                            stmt.maxShows, List.ofFn stmt.nf⟩) := rfl
                    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, hredSim,
                      IhatRedeemStmt.ofParams, PMF.map_bind, PMF.bind_map,
                      PMF.pure_map, PMF.map_comp, Prod.map, id_eq, Option.map_some,
                      ihatSimStateToFixedNf, List.map_cons, Function.comp_def]
              · have hadmF {d₁ d₂ d₃ d₄ d₅ d₆} :
                    (@decide (ht0.ctxIss = ht1.ctxIss) d₁ && IHAT.validAnchorSet anchors &&
                      @decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) d₂ &&
                      @decide (showIndex0 < maxShows) d₃ &&
                      @decide (showIndex1 < maxShows) d₄ &&
                      @decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                        s.normQueries) d₅ &&
                      @decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                        s.normQueries) d₆ &&
                      IHAT.preservesChallengePattern s.chalQueries tid0 tid1 ctxRed
                        showIndex0 showIndex1) = false := by
                  rw [Bool.eq_false_iff]
                  intro h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
                  exact hadm ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                simp only [hadmF, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, Option.map_none, pmf_norm]
      ) (A n ck) (⟨[], [], [], []⟩, s₀) trivial)
  simpa only [PMF.map_comp, Function.comp_def, rep, ihatSimStateToFixedNf, List.map_nil] using hmap

/-- Exact `PMF Bool` law equality between `PRF.multiKeyPrfWordGame` on `ihatUnlinkPrfProgWord`
and the `ck`-averaged `PRF.multiKeyPrfExperiment` on `ihatUnlinkPrfProg` at `cfg.toFixedNfTyped`
and `A.toFixedNfTyped`, for both `ideal = false` and `ideal = true`. -/
theorem eval_multiKeyPrfWordGame_ihatUnlinkPrfProgWord_eq
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (ideal : Bool) (n : ℕ)
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hfamLen : ∀ k q, k.length = n → valid n q = true → (family k q).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg))) :
    ProbComp.eval (PRF.multiKeyPrfWordGame valid nfLen Q family
        (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) ideal n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (PRF.multiKeyPrfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) ideal) := by
  rw [PRF.eval_multiKeyPrfWordGame_eq_typed valid nfLen Q family
    (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) ideal n hfamLen]
  conv_lhs => simp only [PRF.multiKeyPrfExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]
  rw [eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq cfg valid nfLen Q dummyMsg A n hlen hvalid_arg
    (fun mq st => ProbComp.eval (if ideal then PRF.evalIdealSlot mq.slot mq.input st
      else PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        mq.slot mq.input st)) ⟨[], []⟩]
  refine congrArg _ (funext fun ck => ?_)
  have hnf : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
  have hkeyEq : ProbComp.eval (cfg.toFixedNfTyped nfLen n ck).nfKeyGen =
      ProbComp.eval (BitString.sampleList n) := by
    simpa only [hnf, BitString.eval_sampleList] using hkey
  have hqSat : (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
      (A.toFixedNfTyped nfLen n ck)).QueriesSatisfy
      fun mq => belowCap (cfg.maxShowsCap n) mq.input.showIndex :=
    (IhatUnlink.ihatUnlinkPrfProg_queriesSatisfy_gen (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
      (Q n) (A.toFixedNfTyped nfLen n ck)).mono fun _ h => h.2
  exact (eval_multiKeyPrfExperiment_map_inj
    (cfg.toFixedNfTyped nfLen n ck).nfKeyGen (BitString.sampleList n)
    (cfg.toFixedNfTyped nfLen n ck).deriveEval (PRF.wordPrfEval family (nfLen n))
    encIhatDeriveArg (fun arg => belowCap (cfg.maxShowsCap n) arg.showIndex)
    hkeyEq
    (fun k hk arg hbc => by
      have hkL : k.length = n := by
        rw [hnf, hkey] at hk
        exact BitString.length_of_mem_support_uniformList hk
      exact hderive k arg hkL hbc)
    (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
      (A.toFixedNfTyped nfLen n ck)) hqSat ideal).symm

/-- Exact `PMF Bool` equality equating the `ck`-averaged single-key PRF experiment of
`ihatUnlinkPrfDist` with `PRF.multiKeyPrfReduction` applied to
`(ihatUnlinkPrfProgWord ...).toTyped`. -/
theorem eval_prfExperiment_ihatUnlinkPrfDist_eq_typed
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (ideal : Bool) (n : ℕ)
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg))) :
    (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) ideal)) =
      ProbComp.eval (PRF.prfExperiment (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        (PRF.multiKeyPrfReduction (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n)) (Q n)
          ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n)) ideal) := by
  have hkeyEq : ∀ ck, ProbComp.eval (cfg.toFixedNfTyped nfLen n ck).nfKeyGen =
      ProbComp.eval (BitString.sampleList n) := fun ck => by
    have hnf : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
    simpa only [hnf, BitString.eval_sampleList] using hkey
  have hStep1 :
      (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) ideal)) =
      (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval (PRF.prfExperiment (BitString.sampleList n)
          (PRF.wordPrfEval family (nfLen n))
          (PRF.multiKeyPrfReduction (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
            (Q n) ((ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
              (A.toFixedNfTyped nfLen n ck)).simulate
              fun mq => ProbOracleComp.query ⟨mq.slot, encIhatDeriveArg mq.input⟩)) ideal)) := by
    refine congrArg _ (funext fun ck => ?_)
    have hqSat : (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
        (A.toFixedNfTyped nfLen n ck)).QueriesSatisfy
        fun mq => belowCap (cfg.maxShowsCap n) mq.input.showIndex :=
      (IhatUnlink.ihatUnlinkPrfProg_queriesSatisfy_gen (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
        (Q n) (A.toFixedNfTyped nfLen n ck)).mono fun _ h => h.2
    exact eval_prfExperiment_multiKeyPrfReduction_map_inj
      (cfg.toFixedNfTyped nfLen n ck).nfKeyGen (BitString.sampleList n)
      (cfg.toFixedNfTyped nfLen n ck).deriveEval (PRF.wordPrfEval family (nfLen n))
      encIhatDeriveArg (fun arg => belowCap (cfg.maxShowsCap n) arg.showIndex) (Q n)
      (hkeyEq ck)
      (fun k hk arg hbc => by
        have hnf : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
        have hkL : k.length = n := by
          rw [hnf, hkey] at hk
          exact BitString.length_of_mem_support_uniformList hk
        exact hderive k arg hkL hbc)
      (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
        (A.toFixedNfTyped nfLen n ck)) hqSat ideal
  rw [hStep1]
  cases hQ : Q n with
  | zero =>
    cases ideal <;>
      simp only [PRF.multiKeyPrfReduction, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_const, PMF.pure_map]
  | succ q =>
    cases ideal with
    | false =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        ProbOracleComp.run_simulateState, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_runState]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun chalKey => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun slotStar => ?_)
      let O : PRF.MultiKeyPrfQuery (List Bool) →
          StateT (PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n))) PMF
            (BitString (nfLen n)) :=
        fun mq st =>
          ProbComp.eval ((if mq.slot < slotStar.val then
              ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
            else if mq.slot = slotStar.val then do
              let y ← ProbOracleComp.query mq.input
              return (y, st)
            else
              ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
                (PRF.wordPrfEval family (nfLen n)) mq.slot mq.input st)).run
            fun x => pure (PRF.wordPrfEval family (nfLen n) chalKey x))
      have hsim := (eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq cfg valid nfLen Q dummyMsg A n
        hlen hvalid_arg O ⟨[], []⟩).symm
      rw [hQ] at hsim
      have hOsim :
          (fun q₁ : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)) =>
            ProbOracleComp.runWith O (ProbOracleComp.query ⟨q₁.slot, encIhatDeriveArg q₁.input⟩)) =
          fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st := by
        funext mq st; exact ProbOracleComp.runWith_query O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st
      simp only [ProbOracleComp.runWith_simulate]
      simp only [StateT.run, hOsim, O]
      simpa only [O, PMF.map, Function.comp_def] using hsim
    | true =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, ↓reduceIte,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun slotStar => ?_)
      let mem := @memoize (List Bool) (BitString (nfLen n)) ProbComp _ instBEqOfDecidableEq
        (fun _ => ProbComp.uniform (BitString (nfLen n)))
      let O : PRF.MultiKeyPrfQuery (List Bool) →
          StateT (PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n)) ×
            List (List Bool × BitString (nfLen n))) PMF (BitString (nfLen n)) :=
        fun mq st =>
          (ProbOracleComp.runWith (fun x ext => ProbComp.eval (mem x ext))
            (if mq.slot < slotStar.val then
              ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st.1)
            else if mq.slot = slotStar.val then do
              let y ← ProbOracleComp.query mq.input
              return (y, st.1)
            else
              ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
                (PRF.wordPrfEval family (nfLen n)) mq.slot mq.input st.1)) st.2).map
            fun x => (x.1.1, (x.1.2, x.2))
      have hsim := (eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq cfg valid nfLen Q dummyMsg A n
        hlen hvalid_arg O (⟨[], []⟩, [])).symm
      rw [hQ] at hsim
      have hLHS :
          (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
            (ProbComp.eval ((((ProbOracleComp.simulateState
              (fun (mq : PRF.MultiKeyPrfQuery (List Bool))
                  (st : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n))) =>
                if mq.slot < slotStar.val then
                  ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
                else if mq.slot = slotStar.val then do
                  let y ← ProbOracleComp.query mq.input
                  return (y, st)
                else
                  ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
                    (PRF.wordPrfEval family (nfLen n)) mq.slot mq.input st))
              ((ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (q + 1)
                (A.toFixedNfTyped nfLen n ck)).simulate
                fun mq => ProbOracleComp.query ⟨mq.slot, encIhatDeriveArg mq.input⟩)).run
                (⟨[], []⟩ : PRF.MultiKeyPrfState (List Bool) (List Bool)
                  (BitString (nfLen n)))).runState mem).run [])).map
              (fun x => x.1.1)) =
          (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
            (ProbOracleComp.runWith (fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st)
              (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (q + 1)
                (A.toFixedNfTyped nfLen n ck)) (⟨[], []⟩, [])).map Prod.fst) := by
        refine congrArg (PMF.bind _) (funext fun ck => ?_)
        rw [ProbOracleComp.eval_runState, ProbOracleComp.simulateState,
          ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate, PMF.map_comp]
        refine congrArg (PMF.map Prod.fst) (congrArg (fun o =>
          ProbOracleComp.runWith o _
            ((⟨[], []⟩ : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n))),
              ([] : List (List Bool × BitString (nfLen n)))))
          (funext fun mq => funext fun st => ?_))
        exact ProbOracleComp.runWith_query O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st
      have hRHS :
          (ProbComp.eval ((((ProbOracleComp.simulateState
              (fun (mq : PRF.MultiKeyPrfQuery (List Bool))
                  (st : PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n))) =>
                if mq.slot < slotStar.val then
                  ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
                else if mq.slot = slotStar.val then do
                  let y ← ProbOracleComp.query mq.input
                  return (y, st)
                else
                  ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
                    (PRF.wordPrfEval family (nfLen n)) mq.slot mq.input st))
              ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n)).run
                (⟨[], []⟩ : PRF.MultiKeyPrfState (List Bool) (List Bool)
                  (BitString (nfLen n)))).runState mem).run [])).map
              (fun x => x.1.1) =
          (ProbOracleComp.runWith O
            ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n)
            (⟨[], []⟩, [])).map Prod.fst := by
        rw [ProbOracleComp.eval_runState, ProbOracleComp.simulateState,
          ProbOracleComp.runWith_run_interpret, PMF.map_comp]
        rfl
      simpa only [mem, PMF.map, Function.comp_def] using (hLHS.trans (hsim.trans hRHS.symm))

/-- Exact dyadic-scaled PRF-advantage equality between the `ck`-averaged `ihatUnlinkPrfDist`
experiment and `prfRealGameOn valid family` vs. `prfIdealGameOn valid nfLen` on
`ihatUnlinkPrfDistWord`. -/
theorem advantage_prfGameOn_ihatUnlinkPrfDistWord_eq
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary) (n : ℕ)
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hfamLen : ∀ k q, k.length = n → valid n q = true → (family k q).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg))) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
              (cfg.toFixedNfTyped nfLen n ck).deriveEval
              (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
              (cfg.toFixedNfTyped nfLen n ck).deriveEval
              (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n))
          (ProbComp.eval (prfIdealGameOn valid nfLen
            (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n)) : ℝ) := by
  rw [eval_prfExperiment_ihatUnlinkPrfDist_eq_typed cfg valid nfLen Q family dummyMsg A false n
      hkey hlen hvalid_arg hderive,
    eval_prfExperiment_ihatUnlinkPrfDist_eq_typed cfg valid nfLen Q family dummyMsg A true n
      hkey hlen hvalid_arg hderive]
  simpa only [ihatUnlinkPrfDistWord, PRF.prfAdvantage, Experiment.advantage] using
    PRF.advantage_prfGameOn_multiKeyPrfReductionWord_eq valid nfLen Q family
      (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) n hfamLen

end PRFReduction

end Cslib.Crypto.AnonymousToken.MintPresent
