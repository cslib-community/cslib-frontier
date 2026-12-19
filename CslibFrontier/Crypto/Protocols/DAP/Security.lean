/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Protocols.DAP.Games
public import CslibFrontier.Crypto.Protocols.DAP.Spec
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Crypto.Protocols.VDAF.Prio3
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# DAP Report Confidentiality and End-to-End Single-Corrupt-Aggregator Privacy

This module composes the merged `HPKE` (`CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity`) and
`VDAF` (`CslibFrontier.Crypto.Protocols.VDAF.{Basic,Prio3}`) libraries read-only to prove the two
protocol-level security reductions for the Distributed Aggregation Protocol
(`draft-ietf-ppm-dap`, locator not verified):

1. **DAP report confidentiality from Base-mode HPKE `IND-CCA2` + AAD binding:**
   `dapToHpkeBaseAdv` translates every `DAPReportConfAdv` query into an `HPKEBaseCCAAdv` query
   bound to `(dapWordInfo labelBits targetRole, dapWordAAD taskId metaBits publicShare)`. Because
   `dapWordAAD_injective` makes the AAD framing injective, challenge rejection matches identically
   (`eval_dapReportConfExperiment_eq_hpkeBase`), yielding the concrete bound `dap_reportConf_adv_le`
   via `HPKE.hpkeBase_indCca2_adv_le` together with strict oracle-PPT certificates for
   `dapToHpkeBaseAdv`, `dapKemRed`, `dapKdfRed`, and `dapAeadRed`.
2. **Multi-report HPKE share-encryption hybrid with a certified 0-query reduction:**
   `dapMultiReportHpkeRed` replaces every honest-aggregator encrypted input share across `N`
   reports with an HPKE encryption of a fixed dummy share (`dap_multiReport_hpke_hybrid_le`),
   with strict oracle-PPT certificates (`isOraclePPTOn_dapMultiReportHpkeRed_choose`,
   `isOraclePPTOn_dapMultiReportHpkeRed_guess`) and zero Phase-1 oracle queries (`q₁ = 0`).
3. **End-to-end DAP single-corrupt-aggregator privacy & anti-replay batch isolation:**
   For any 2-aggregator VDAF `v` satisfying `v.IsTPrivate 1 valid aggFn`, any static corrupt
   coalition `I : Finset (Fin 2)` of size at most `1` (so an honest aggregator `j₀ ∉ I` exists),
   and any batch collection satisfying `BatchCollectionValid` (which prevents cross-batch overlap
   and within-batch Sybil replay, `dap_batchCollectionValid_no_cross_batch_overlap`),
   `dap_endToEnd_privacy_le` composes the multi-report HPKE hybrid with per-batch VDAF simulation
   via `game_trans` so the malicious collector + corrupt aggregator view is indistinguishable from
   an ideal simulator receiving only per-batch ideal aggregates, nonces, and public metadata.
   `dap_prio3_endToEnd_privacy_le` instantiates this theorem concretely for `VDAF.prio3VDAF` +
   `HPKE.BaseSecurity`.

## Main definitions and theorems

* `dapQueryToHpkeHandler`, `dapToHpkeBaseAdv`, `eval_dapReportConfExperiment_eq_hpkeBase`,
  `dap_reportConf_adv_le`: DAP report confidentiality from HPKE `IND-CCA2` + AAD binding.
* `isOraclePPTOn_dapToHpkeBaseAdv_choose`, `isOraclePPTOn_dapToHpkeBaseAdv_guess`,
  `isOraclePPTOn_dapKemRed`, `isOraclePPTOn_dapKdfRed`, `isPPTOn_dapAeadRed_choose`,
  `isOraclePPTOn_dapAeadRed_guess`: strict oracle-PPT / PPT reduction certificates.
* `DAPEncryptedPayload`, `dapEncryptPayloads`, `dapMultiReportView`, `dapMultiReportDummyView`,
  `dapMultiReportHpkeRed`, `isOraclePPTOn_dapMultiReportHpkeRed_choose`,
  `isOraclePPTOn_dapMultiReportHpkeRed_guess`, `dap_multiReport_hpke_hybrid_le`: certified
  multi-report HPKE share-encryption hybrid.
* `DAPBatchReport`, `dap_batchCollectionValid_no_cross_batch_overlap`,
  `dapRealMultiBatchTranscript`, `dapIdealMultiBatchTranscript`, `dap_endToEnd_privacy_le`,
  `dap_prio3_endToEnd_privacy_le`: end-to-end DAP single-corrupt-aggregator privacy and
  anti-replay batch isolation.
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib.Crypto Probability
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.VDAF
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. DAP Report Confidentiality from Base-Mode HPKE `IND-CCA2` + AAD Binding -/

/-- Stateless oracle translator mapping each DAP decryption-oracle query into a Base-mode HPKE
query with fixed role-bound `info = dapWordInfo labelBits targetRole` and injective metadata-bound
`aad = dapWordAAD q.taskId q.metaBits q.publicShare`. -/
@[expose] def dapQueryToHpkeHandler (labelBits : List Bool) (targetRole : Role) (pad : ℕ)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decDAPReportQuery.decode req.2
  List.take (q.ct.length + pad + 1) <$> ProbOracleComp.query ((), encHPKEBaseQuery
    ⟨q.enc, dapWordInfo labelBits targetRole,
      dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩)

/-- Explicit reduction adversary lifting any two-stage DAP report-confidentiality adversary `A` to
an `HPKEBaseCCAAdv` against `hpkeBaseIndCca2Experiment`, capping each HPKE decryption-oracle reply
at `q.ct.length + pad + 1` bits (sufficient for any AEAD satisfying `hPtLen`). -/
@[expose] def dapToHpkeBaseAdv (labelBits : List Bool) (targetRole : Role) (pad : ℕ)
    (A : DAPReportConfAdv) : HPKEBaseCCAAdv where
  choose pk := do
    let c ← OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (dapQueryToHpkeHandler labelBits targetRole pad))
      (A.choose pk)
    pure ⟨c.share₀, c.share₁, dapWordInfo labelBits targetRole,
      dapWordAAD c.taskId c.metaBits c.publicShare, c.state⟩
  guess st encStar ctStar :=
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (dapQueryToHpkeHandler labelBits targetRole pad))
      (A.guess st encStar ctStar)

/-- Composed KEM-CCA reduction for DAP report confidentiality. -/
noncomputable abbrev dapKemRed (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : DAPReportConfAdv) :
    KEM.Challenge (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit Bool :=
  hpkeBaseKemRed ks aead valid ssLen (dapToHpkeBaseAdv labelBits targetRole pad A)

/-- Composed KDF-PRF reduction for DAP report confidentiality. -/
noncomputable abbrev dapKdfRed (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (knCap pad : ℕ) (A : DAPReportConfAdv) :
    FunctionOracleComp Unit Bool :=
  hpkeBaseKdfRed E ks aead valid knCap (dapToHpkeBaseAdv labelBits targetRole pad A)

/-- Composed AEAD-CCA reduction for DAP report confidentiality. -/
noncomputable abbrev dapAeadRed (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) (A : DAPReportConfAdv) :
    AEADCCAAdv :=
  hpkeBaseAeadRed E ks sampleKN aead pad (dapToHpkeBaseAdv labelBits targetRole pad A)

private theorem dapQuery_beq_eq_hpkeBaseQuery_beq (labelBits : List Bool) (targetRole : Role)
    (q : DAPReportQuery) (encStar taskId metaBits publicShare ctStar : List Bool) :
    ((⟨q.enc, dapWordInfo labelBits targetRole,
        dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩ : HPKEBaseQuery) ==
      ⟨encStar, dapWordInfo labelBits targetRole,
        dapWordAAD taskId metaBits publicShare, ctStar⟩) =
      (q == ⟨encStar, taskId, metaBits, publicShare, ctStar⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have henc : q.enc = encStar := congrArg HPKEBaseQuery.enc h
    have haad : dapWordAAD q.taskId q.metaBits q.publicShare =
        dapWordAAD taskId metaBits publicShare := congrArg HPKEBaseQuery.aad h
    have hct : q.ct = ctStar := congrArg HPKEBaseQuery.ct h
    obtain ⟨ht, hm, hp⟩ := dapWordAAD_injective haad
    cases q
    simp_all
  · intro h
    subst h
    rfl

private theorem take_encSilentOption_dapReportOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (sk : List Bool) (q : DAPReportQuery) :
    (encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole sk q)).take
        (q.ct.length + pad + 1) =
      encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole sk q) := by
  apply List.take_of_length_le
  cases hopen : dapReportOpenFn E ks aead labelBits targetRole sk q with
  | none => simp [encSilentOption]
  | some m =>
    simp only [dapReportOpenFn, Option.bind_eq_some_iff] at hopen
    rcases hopen with ⟨ss, _, hdec⟩
    have hm := hPtLen _ q.ct _ _ m hdec
    simp only [encSilentOption, encOption, Function.Embedding.coeFn_mk, Option.elim_some,
      encBits_apply, List.length_cons]
    omega

/-- **Exact experiment equivalence:** running `dapReportConfExperiment` with `A` has the exact
same distribution as running `hpkeBaseIndCca2Experiment` with `dapToHpkeBaseAdv`. Injectivity of
`dapWordAAD` guarantees identical Phase-2 challenge-ciphertext rejection, and `hPtLen` guarantees
that the reply cap `q.ct.length + pad + 1` is lossless. -/
theorem eval_dapReportConfExperiment_eq_hpkeBase
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : DAPReportConfAdv) (bit : Bool) :
    ProbComp.eval (dapReportConfExperiment E ks aead labelBits targetRole valid A bit) =
      ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead valid
        (dapToHpkeBaseAdv labelBits targetRole pad A) bit) := by
  simp only [dapReportConfExperiment, hpkeBaseIndCca2Experiment, dapToHpkeBaseAdv,
    dapQueryToHpkeHandler, runWith_norm, pmf_norm]
  congr 1; funext keys
  have h1 :
      OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool =>
            PMF.pure (encSilentOption encBits
              (dapReportOpenFn E ks aead labelBits targetRole keys.2
                (decDAPReportQuery.decode req.2))))
          (A.choose keys.1) =
        OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool =>
            PMF.pure ((hpkeBasePhase1Oracle E ks aead keys.2
              ((), encHPKEBaseQuery ⟨(decDAPReportQuery.decode req.2).enc,
                dapWordInfo labelBits targetRole,
                dapWordAAD (decDAPReportQuery.decode req.2).taskId
                  (decDAPReportQuery.decode req.2).metaBits
                  (decDAPReportQuery.decode req.2).publicShare,
                (decDAPReportQuery.decode req.2).ct⟩)).take
                ((decDAPReportQuery.decode req.2).ct.length + pad + 1)))
          (A.choose keys.1) := by
    congr 2; funext req
    have heq : hpkeBasePhase1Oracle E ks aead keys.2
        ((), encHPKEBaseQuery ⟨(decDAPReportQuery.decode req.2).enc,
          dapWordInfo labelBits targetRole,
          dapWordAAD (decDAPReportQuery.decode req.2).taskId
            (decDAPReportQuery.decode req.2).metaBits
            (decDAPReportQuery.decode req.2).publicShare,
          (decDAPReportQuery.decode req.2).ct⟩) =
        encSilentOption encBits
          (dapReportOpenFn E ks aead labelBits targetRole keys.2
            (decDAPReportQuery.decode req.2)) := by
      simp only [hpkeBasePhase1Oracle, hpkeBaseOpenFn, dapReportOpenFn,
        decHPKEBaseQuery.decode_enc]
    rw [heq, take_encSilentOption_dapReportOpenFn E ks aead labelBits targetRole hPtLen keys.2]
  rw [h1]
  congr 1; funext choice
  cases valid choice.share₀ choice.share₁
  · rfl
  · simp only [↓reduceIte, ProbComp.eval_bind, dapQueryToHpkeHandler, runWith_norm, pmf_norm]
    congr 1; funext encOut
    congr 2; funext req
    simp only [hpkeBasePhase2Oracle, decHPKEBaseQuery.decode_enc,
      dapQuery_beq_eq_hpkeBaseQuery_beq]
    by_cases hq : (decDAPReportQuery.decode req.2 ==
        ⟨encOut.1, choice.taskId, choice.metaBits, choice.publicShare,
          aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
            (if bit then choice.share₁ else choice.share₀)
            (dapWordAAD choice.taskId choice.metaBits choice.publicShare)
            (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩) = true
    · simp only [hq, ↓reduceIte, ProbComp.eval_pure, List.take_nil]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
      have heq : hpkeBaseOpenFn E ks aead keys.2
          ⟨(decDAPReportQuery.decode req.2).enc,
            dapWordInfo labelBits targetRole,
            dapWordAAD (decDAPReportQuery.decode req.2).taskId
              (decDAPReportQuery.decode req.2).metaBits
              (decDAPReportQuery.decode req.2).publicShare,
            (decDAPReportQuery.decode req.2).ct⟩ =
          dapReportOpenFn E ks aead labelBits targetRole keys.2
            (decDAPReportQuery.decode req.2) := rfl
      rw [heq, take_encSilentOption_dapReportOpenFn E ks aead labelBits targetRole hPtLen keys.2]

/-- `dapToHpkeBaseAdv` preserves the exact Phase-1 decryption-oracle query bound `q₁`. -/
theorem isQueryBounded_dapToHpkeBaseAdv_choose (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv) {q₁ : ℕ} (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁) :
    ∀ pk, ((dapToHpkeBaseAdv labelBits targetRole pad A).choose pk).IsQueryBounded q₁ := by
  intro pk
  have hInterp :
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (dapQueryToHpkeHandler labelBits targetRole pad))
        (A.choose pk)).IsQueryBounded q₁ :=
    (hQ₁ pk).interpret fun q => by
      cases q with
      | inl n => exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin n)
      | inr req =>
        simpa only [dapQueryToHpkeHandler, map_eq_bind_pure_comp, Function.comp_def,
          Sum.elim_inr, Nat.add_zero] using
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  simpa only [dapToHpkeBaseAdv, Nat.add_zero] using hInterp.bind fun _ => .pure _ 0

/-- **Concrete DAP Report Confidentiality Theorem (composing `HPKE.BaseSecurity`):**
for any correct KEM `E`, KDF key schedule `ks`, nonce-based AEAD `aead`, target aggregator role
`targetRole` (Leader or Helper), and two-stage adaptive adversary `A` making at most `q₁` Phase-1
decryption queries, the DAP report-confidentiality distinguishing advantage is bounded by twice
the KEM-CCA advantage of `dapKemRed`, plus `2 * q₁ * γ`, plus twice the KDF-PRF advantage of
`dapKdfRed`, plus the AEAD-CCA advantage of `dapAeadRed`. -/
theorem dap_reportConf_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (A : DAPReportConfAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (dapReportConfExperiment E ks aead labelBits targetRole valid A false)
        (dapReportConfExperiment E ks aead labelBits targetRole valid A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS
            (dapKemRed ks aead labelBits targetRole valid ssLen pad A) false)
          (kemIndCcaExperiment E sampleSS
            (dapKemRed ks aead labelBits targetRole valid ssLen pad A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (dapKdfRed E ks aead labelBits targetRole valid knCap pad A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (dapKdfRed E ks aead labelBits targetRole valid knCap pad A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (dapAeadRed E ks sampleKN aead labelBits targetRole pad A) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (dapAeadRed E ks sampleKN aead labelBits targetRole pad A) true) := by
  simp only [Experiment.advantage,
    eval_dapReportConfExperiment_eq_hpkeBase E ks aead labelBits targetRole valid hPtLen A]
  exact hpkeBase_indCca2_adv_le E hCorr sampleSS sampleKN ks aead valid
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    (isQueryBounded_dapToHpkeBaseAdv_choose labelBits targetRole pad A hQ₁)
    hEncGuess hSSLen hKnCap hKnSupp hPtLen

/-! ### 2. Strict Oracle-PPT Certificates for DAP Report-Confidentiality Reductions -/

private theorem isOraclePPTOn_dapQueryToHpkeHandler
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) :
    IsOraclePPTOn (encProd encUnit encBits) encBits
      (dapQueryToHpkeHandler labelBits targetRole pad) := by
  unfold dapQueryToHpkeHandler
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Strict oracle-PPT certificate for `(dapToHpkeBaseAdv ...).choose`**. -/
theorem isOraclePPTOn_dapToHpkeBaseAdv_choose (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice
      (dapToHpkeBaseAdv labelBits targetRole pad A).choose := by
  have hHandler := isOraclePPTOn_dapQueryToHpkeHandler labelBits targetRole pad
  have hInterp : IsOraclePPTOn encBits encDAPReportChoice
      (fun pk => OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (dapQueryToHpkeHandler labelBits targetRole pad))
        (A.choose pk)) :=
    hChoose.interpret_preprocess_open (operationEncoding := encUnit) (prepare := id)
      (by realize_ppt)
      (hHandler.preprocess (prepare := Prod.snd)
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold dapToHpkeBaseAdv
  dsimp only
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Strict oracle-PPT certificate for `(dapToHpkeBaseAdv ...).guess`**. -/
theorem isOraclePPTOn_dapToHpkeBaseAdv_guess (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapToHpkeBaseAdv labelBits targetRole pad A).guess p.1 p.2.1 p.2.2) := by
  have hHandler := isOraclePPTOn_dapQueryToHpkeHandler labelBits targetRole pad
  exact hGuess.interpret_preprocess_open (operationEncoding := encUnit) (prepare := id)
    (by realize_ppt)
    (hHandler.preprocess (prepare := Prod.snd)
      (by dsimp only [encStatelessHandlerCall]; realize_ppt))

/-- **Strict oracle-PPT certificate for `dapKemRed`**. -/
theorem isOraclePPTOn_dapKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : DAPReportConfAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool
      (dapKemRed ks aead labelBits targetRole valid ssLen pad A) :=
  isOraclePPTOn_hpkeBaseKemRed ks aead valid ssLen (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKs hEnc hDec hValid
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-- **Strict oracle-PPT certificate for `dapKdfRed`**. -/
theorem isOraclePPTOn_dapKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (knCap pad : ℕ) (A : DAPReportConfAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool
      (fun _ => dapKdfRed E ks aead labelBits targetRole valid knCap pad A) :=
  isOraclePPTOn_hpkeBaseKdfRed E ks aead valid knCap (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKeyGen hEncaps hDecaps hKs hEnc hDec hValid
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-- **Strict-PPT certificate for `(dapAeadRed ...).choose`**. -/
@[program_certificate]
theorem isPPTOn_dapAeadRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) (A : DAPReportConfAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose) :
    IsPPTOn encUnit encAEADChoice
      (fun _ => (dapAeadRed E ks sampleKN aead labelBits targetRole pad A).choose) :=
  isPPTOn_hpkeBaseAeadRed_choose E ks sampleKN aead pad
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKeyGen hEncaps hDecaps hKs hDec
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)

/-- **Strict oracle-PPT certificate for `(dapAeadRed ...).guess`**. -/
theorem isOraclePPTOn_dapAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) {knCap : ℕ} (pad : ℕ) (A : DAPReportConfAdv)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (dapAeadRed E ks sampleKN aead labelBits targetRole pad A).guess p.1 p.2) :=
  isOraclePPTOn_hpkeBaseAeadRed_guess E ks sampleKN aead pad
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    hDecaps hKs hSampleKN hKnSupp hDec
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-! ### 3. Multi-Report HPKE Honest-Share Hybrid with Certified 0-Query Reduction -/

/-- Word-level payload describing one report's honest-aggregator share to be HPKE-encrypted under
the honest aggregator's public key. -/
@[ext]
structure DAPEncryptedPayload where
  /-- Task identifier bound into `InputShareAad`. -/
  taskId : List Bool
  /-- Serialized `ReportMetadata` bound into `InputShareAad`. -/
  metaBits : List Bool
  /-- Serialized VDAF public share bound into `InputShareAad`. -/
  pubShareBits : List Bool
  /-- Serialized honest-aggregator VDAF input share. -/
  honestShareBits : List Bool
  deriving DecidableEq

/-- Default empty `DAPEncryptedPayload` for total list indexing. -/
@[expose] def defaultDAPEncryptedPayload : DAPEncryptedPayload :=
  ⟨[], [], [], []⟩

/-- Framed bit-string encoding and total decoder of `DAPEncryptedPayload`. -/
dec_structure encDAPEncryptedPayload decDAPEncryptedPayload : DAPEncryptedPayload where
  taskId : Decoder.bits, metaBits : Decoder.bits,
  pubShareBits : Decoder.bits, honestShareBits : Decoder.bits

/-- Internal state passed between Phase 1 and Phase 2 of `dapMultiReportHpkeRed`. -/
@[ext]
structure DAPMultiReportState where
  /-- Honest aggregator's HPKE public key. -/
  pkHon : List Bool
  /-- Encoded VDAF coalition view across all batches. -/
  viewBits : List Bool
  /-- Dummy-encrypted ciphertexts for reports strictly before the challenge index. -/
  prefCts : List (List Bool × List Bool)
  /-- Real-encrypted ciphertexts for reports strictly after the challenge index. -/
  suffCts : List (List Bool × List Bool)
  deriving DecidableEq

/-- Total decoder for a framed list of ciphertext pairs `(enc, ct)`. -/
abbrev decCtList : Decoder (encList (encProd encBits encBits)) :=
  Decoder.list (Decoder.pair Decoder.bits Decoder.bits)

/-- Framed bit-string encoding and total decoder of `DAPMultiReportState`. -/
dec_structure encDAPMultiReportState decDAPMultiReportState : DAPMultiReportState where
  pkHon : Decoder.bits, viewBits : Decoder.bits,
  prefCts : decCtList, suffCts : decCtList

/-- Canonical word encoding of the complete DAP multi-report adversary view
`(pkHon, viewBits, encryptedHonestShares)`. -/
abbrev encDAPMultiReportView :
    (List Bool × List Bool × List (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits (encList (encProd encBits encBits)))

/-- Encrypt one report's honest-aggregator share (or `dummyShare` when `useDummy = true`) under
`pkHon` with `(dapWordInfo labelBits targetRole, dapWordAAD p.taskId p.metaBits p.pubShareBits)`. -/
@[expose] def dapEncryptOnePayload
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool) (useDummy : Bool)
    (pkHon : List Bool) (p : DAPEncryptedPayload) : ProbComp (List Bool × List Bool) := do
  let encOut ← E.encaps pkHon
  let kn := ks encOut.2 (dapWordInfo labelBits targetRole)
  let aad := dapWordAAD p.taskId p.metaBits p.pubShareBits
  let pt := if useDummy then dummyShare else p.honestShareBits
  pure (encOut.1, aead.encrypt kn.1 pt aad kn.2)

/-- Encrypt a list of `DAPEncryptedPayload`s with real honest-aggregator shares. -/
@[expose] def dapEncryptPayloads
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pkHon : List Bool)
    (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) :=
  payloads.mapM (dapEncryptOnePayload E ks aead labelBits targetRole [] false pkHon)

/-- Encrypt a list of `DAPEncryptedPayload`s replacing every honest share with `dummyShare`. -/
@[expose] def dapEncryptPayloadsDummy
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool)
    (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) :=
  payloads.mapM (dapEncryptOnePayload E ks aead labelBits targetRole dummyShare true pkHon)

/-- Hybrid encryption encrypting the first `idx` payloads with `dummyShare` and the remaining
payloads with their real honest-aggregator shares. -/
@[expose] def dapEncryptPayloadsHybrid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool)
    (idx : ℕ) (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) := do
  let prefCts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
    (payloads.take idx)
  let suffCts ← dapEncryptPayloads E ks aead labelBits targetRole pkHon (payloads.drop idx)
  pure (prefCts ++ suffCts)

/-- Real multi-report DAP wire view: sample honest aggregator's HPKE keypair, sample the VDAF
transcript & honest payloads via `sampleTranscript`, and encrypt every honest share under `pkHon`.
-/
@[expose] def dapMultiReportView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloads E ks aead labelBits targetRole keys.1 tr.2
  pure (keys.1, tr.1, cts)

/-- Dummy-ciphertext multi-report DAP view: identical to `dapMultiReportView`, except every
honest-aggregator HPKE ciphertext encrypts `dummyShare` instead of `p.honestShareBits`. -/
@[expose] def dapMultiReportDummyView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare keys.1 tr.2
  pure (keys.1, tr.1, cts)

private def dapMultiReportHybridView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloadsHybrid E ks aead labelBits targetRole dummyShare keys.1 idx tr.2
  pure (keys.1, tr.1, cts)

/-- **Explicit 0-query HPKE report-confidentiality reduction for multi-report DAP:** at hop index
`idx`, encrypts reports `< idx` as `dummyShare`, embeds the `dapReportConfExperiment` challenge
ciphertext at report `idx`, and encrypts reports `> idx` with their real honest shares. -/
@[expose] def dapMultiReportHpkeRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    DAPReportConfAdv where
  choose pkHon := ProbOracleComp.sample do
    let tr ← sampleTranscript
    let prefCts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
      (tr.2.take idx)
    let suffCts ← dapEncryptPayloads E ks aead labelBits targetRole pkHon (tr.2.drop (idx + 1))
    let cur := tr.2.getD idx defaultDAPEncryptedPayload
    let st := encDAPMultiReportState ⟨pkHon, tr.1, prefCts, suffCts⟩
    pure ⟨cur.honestShareBits, dummyShare, cur.taskId, cur.metaBits, cur.pubShareBits, st⟩
  guess state encStar ctStar := ProbOracleComp.sample do
    let st := decDAPMultiReportState.decode state
    D (st.pkHon, st.viewBits, st.prefCts ++ (encStar, ctStar) :: st.suffCts)

/-- `dapMultiReportHpkeRed` makes `0` Phase-1 decryption-oracle queries (`q₁ = 0`). -/
theorem isQueryBounded_dapMultiReportHpkeRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    ∀ pk, ((dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx
      D).choose pk).IsQueryBounded 0 :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem isPPTOn_dapEncryptOnePayload
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool) (useDummy : Bool)
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits) :
    IsPPTOn (encProd encBits encDAPEncryptedPayload) (encProd encBits encBits)
      (fun p =>
        dapEncryptOnePayload E ks aead labelBits targetRole dummyShare useDummy p.1 p.2) := by
  unfold dapEncryptOnePayload
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Strict oracle-PPT certificate for `(dapMultiReportHpkeRed ...).choose`**. -/
theorem isOraclePPTOn_dapMultiReportHpkeRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSample : IsPPTOn encUnit (encProd encBits (encList encDAPEncryptedPayload))
      (fun _ => sampleTranscript)) :
    IsOraclePPTOn encBits encDAPReportChoice
      (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx
        D).choose := by
  have hOneD := isPPTOn_dapEncryptOnePayload E ks aead labelBits targetRole dummyShare true
    hEncaps hKs hEnc
  have hOneR := isPPTOn_dapEncryptOnePayload E ks aead labelBits targetRole [] false
    hEncaps hKs hEnc
  have hPref : IsPPTOn (encProd encBits (encList encDAPEncryptedPayload))
      (encList (encProd encBits encBits))
      (fun p => dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare p.1
        (p.2.take idx)) :=
    IsPPTOn.mapMWith
      (input := encProd encBits (encList encDAPEncryptedPayload))
      (element := encDAPEncryptedPayload)
      (list := fun p => p.2.take idx)
      (hOneD.preprocess
        (input := encProd (encProd encBits (encList encDAPEncryptedPayload)) encDAPEncryptedPayload)
        (prepare := fun p => (p.1.1, p.2)) (by realize_ppt))
      (by realize_ppt)
  have hSuff : IsPPTOn (encProd encBits (encList encDAPEncryptedPayload))
      (encList (encProd encBits encBits))
      (fun p => dapEncryptPayloads E ks aead labelBits targetRole p.1
        (p.2.drop (idx + 1))) :=
    IsPPTOn.mapMWith
      (input := encProd encBits (encList encDAPEncryptedPayload))
      (element := encDAPEncryptedPayload)
      (list := fun p => p.2.drop (idx + 1))
      (hOneR.preprocess
        (input := encProd (encProd encBits (encList encDAPEncryptedPayload)) encDAPEncryptedPayload)
        (prepare := fun p => (p.1.1, p.2)) (by realize_ppt))
      (by realize_ppt)
  unfold dapMultiReportHpkeRed
  dsimp only
  realize_ppt [defaultDAPEncryptedPayload]

/-- **Strict oracle-PPT certificate for `(dapMultiReportHpkeRed ...).guess`**. -/
theorem isOraclePPTOn_dapMultiReportHpkeRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (hD : IsPPTOn encDAPMultiReportView encBool D) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
        idx D).guess p.1 p.2.1 p.2.2) := by
  unfold dapMultiReportHpkeRed
  dsimp only
  realize_ppt

private theorem eval_mapM_append {α β : Type} (f : α → ProbComp β) :
    ∀ (xs ys : List α),
      ProbComp.eval ((xs ++ ys).mapM f) =
        ProbComp.eval (do let a ← xs.mapM f; let b ← ys.mapM f; pure (a ++ b))
  | [], ys => by simp [pmf_norm]
  | x :: xs, ys => by
    simp only [List.cons_append, List.mapM_cons, pmf_norm, eval_mapM_append f xs ys, PMF.bind_bind]

private theorem eval_dapMultiReportHpkeRed_step
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (valid : List Bool → List Bool → Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    {N : ℕ} (idx : ℕ) (hidx : idx < N)
    (hLen : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, tr.2.length = N)
    (hValid : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, ∀ p ∈ tr.2,
      valid p.honestShareBits dummyShare = true) (bit : Bool) :
    ProbComp.eval (dapReportConfExperiment E ks aead labelBits targetRole valid
        (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx D)
        bit) =
      ProbComp.eval (dapMultiReportHybridView E ks aead labelBits targetRole dummyShare
        sampleTranscript (if bit then idx + 1 else idx) >>= D) := by
  simp only [dapReportConfExperiment, dapMultiReportHpkeRed, dapMultiReportHybridView,
    dapEncryptPayloadsHybrid, runWith_norm, pmf_norm, decDAPMultiReportState.decode_enc]
  congr 1; funext keys
  refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
  have hlt : idx < tr.2.length := (hLen tr htr).symm ▸ hidx
  have hcurMem : tr.2.getD idx defaultDAPEncryptedPayload ∈ tr.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hval : valid (tr.2.getD idx defaultDAPEncryptedPayload).honestShareBits dummyShare = true :=
    hValid tr htr _ hcurMem
  have htakeSucc : tr.2.take (idx + 1) =
      tr.2.take idx ++ [tr.2.getD idx defaultDAPEncryptedPayload] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hdropEq : tr.2.drop idx =
      tr.2.getD idx defaultDAPEncryptedPayload :: tr.2.drop (idx + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.drop_eq_getElem_cons hlt
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, hval, dapEncryptPayloads, dapEncryptPayloadsDummy,
      hdropEq, List.mapM_cons, dapEncryptOnePayload, runWith_norm, pmf_norm]
    congr 1; funext prefCts
    rw [PMF.bind_comm]
  · simp only [↓reduceIte, hval, dapEncryptPayloads, dapEncryptPayloadsDummy, htakeSucc,
      eval_mapM_append, List.mapM_cons, List.mapM_nil, dapEncryptOnePayload, runWith_norm,
      pmf_norm]
    congr 1; funext prefCts
    rw [PMF.bind_comm]
    congr 1; funext encOut
    simp only [List.append_assoc, List.singleton_append]

private theorem advantage_hybrid_fin_le {N : ℕ} (H : ℕ → Game) :
    Game.advantage (H 0) (H N) ≤ ∑ i : Fin N, Game.advantage (H i.val) (H (i.val + 1)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    exact (Game.advantage_triangle (H 0) (H m) (H (m + 1))).trans (add_le_add ih le_rfl)

/-- **Certified Multi-Report HPKE Honest-Share Hybrid Theorem:** replacing every honest-aggregator
HPKE ciphertext across `N` reports with an encryption of `dummyShare` shifts any distinguisher
`D`'s acceptance probability by at most the sum over `idx : Fin N` of the single-report DAP
confidentiality advantages of the 0-query certified reduction `dapMultiReportHpkeRed`. -/
theorem dap_multiReport_hpke_hybrid_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (valid : List Bool → List Bool → Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (N : ℕ)
    (hLen : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, tr.2.length = N)
    (hValid : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, ∀ p ∈ tr.2,
      valid p.honestShareBits dummyShare = true) :
    Game.advantage
        (ProbComp.eval (dapMultiReportView E ks aead labelBits targetRole sampleTranscript >>= D))
        (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
          sampleTranscript >>= D)) ≤
      ∑ idx : Fin N,
        Experiment.advantage
          (dapReportConfExperiment E ks aead labelBits targetRole valid
            (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
              idx.val D) false)
          (dapReportConfExperiment E ks aead labelBits targetRole valid
            (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
              idx.val D) true) := by
  let H : ℕ → Game := fun k =>
    ProbComp.eval (dapMultiReportHybridView E ks aead labelBits targetRole dummyShare
      sampleTranscript k >>= D)
  have h0 : H 0 = ProbComp.eval
      (dapMultiReportView E ks aead labelBits targetRole sampleTranscript >>= D) := by
    simp only [H, dapMultiReportHybridView, dapMultiReportView, dapEncryptPayloadsHybrid,
      dapEncryptPayloadsDummy, List.take_zero, List.drop_zero, List.mapM_nil, pmf_norm,
      List.nil_append]
  have hN : H N = ProbComp.eval
      (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        sampleTranscript >>= D) := by
    simp only [H, dapMultiReportHybridView, dapMultiReportDummyView, dapEncryptPayloadsHybrid,
      dapEncryptPayloads, pmf_norm]
    congr 1; funext keys
    refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
    have hlt : tr.2.length ≤ N := (hLen tr htr).le
    simp only [List.take_of_length_le hlt, List.drop_of_length_le hlt, List.mapM_nil, pmf_norm,
      List.append_nil]
  rw [← h0, ← hN]
  refine (advantage_hybrid_fin_le H).trans (Finset.sum_le_sum fun idx _ => ?_)
  simp only [Experiment.advantage,
    eval_dapMultiReportHpkeRed_step E ks aead labelBits targetRole dummyShare valid
      sampleTranscript D idx.val idx.isLt hLen hValid,
    Bool.false_eq_true, ↓reduceIte]
  exact le_rfl

/-! ### 4. Anti-Replay Batch Isolation & End-to-End DAP Single-Corrupt-Aggregator Privacy -/

/-- A client report inside a DAP batch combining its public anti-replay `reportId`, timestamp,
serialized `ReportMetadata`, private VDAF measurement, and VDAF nonce. -/
structure DAPBatchReport (Measurement Nonce : Type) where
  /-- Unique per-report anti-replay identifier (`ReportMetadata.report_id`). -/
  reportId : List Byte
  /-- Client upload timestamp (`ReportMetadata.time`). -/
  time : ℕ
  /-- Serialized `ReportMetadata` bytes (encoded as bits) bound into HPKE AAD. -/
  metaBits : List Bool
  /-- Client's private VDAF measurement. -/
  measurement : Measurement
  /-- Public VDAF per-report nonce. -/
  nonce : Nonce

/-- Project a `DAPBatchReport` to a `DAPClientInput`. -/
@[expose] def DAPBatchReport.toClientInput {Measurement Nonce : Type}
    (r : DAPBatchReport Measurement Nonce) : DAPClientInput Measurement :=
  ⟨⟨r.reportId, r.time, []⟩, r.measurement⟩

/-- Project a `DAPBatchReport` to a `VDAF.Report`. -/
@[expose] def DAPBatchReport.toVdafReport {Measurement Nonce : Type}
    (r : DAPBatchReport Measurement Nonce) : VDAF.Report Measurement Nonce :=
  ⟨r.measurement, r.nonce⟩

/-- **Anti-Replay Batch-Isolation Property:** when a collection of DAP batches satisfies
`BatchCollectionValid minBatchSize` (as enforced by `acceptBatch_implies_valid` and
`acceptBatch_preserves_valid` in `DAP.Spec`), (1) every batch has at least `minBatchSize`
reports, (2) no report ID is replayed within a batch (blocking Sybil replay), and (3) distinct
batches share zero report IDs (blocking cross-batch overlap subtraction). -/
theorem dap_batchCollectionValid_no_cross_batch_overlap {Measurement Nonce : Type}
    (minBatchSize : ℕ) (batches : List (List (DAPBatchReport Measurement Nonce)))
    (hvalid : BatchCollectionValid minBatchSize
      (batches.map (List.map DAPBatchReport.reportId))) :
    (∀ b ∈ batches, minBatchSize ≤ b.length ∧ (b.map DAPBatchReport.reportId).Nodup) ∧
    (∀ (i j : ℕ) (hi : i < batches.length) (hj : j < batches.length), i ≠ j →
      ∀ r₁ ∈ batches[i], ∀ r₂ ∈ batches[j], r₁.reportId ≠ r₂.reportId) := by
  have h1 : ∀ b ∈ batches, minBatchSize ≤ b.length ∧ (b.map DAPBatchReport.reportId).Nodup := by
    intro b hb
    have hmem : b.map DAPBatchReport.reportId ∈
        batches.map (List.map DAPBatchReport.reportId) := List.mem_map_of_mem hb
    obtain ⟨hsz, hnd⟩ := hvalid.1 _ hmem
    simpa only [List.length_map] using And.intro hsz hnd
  refine ⟨h1, ?_⟩
  intro i j hi hj hne r₁ hr₁ r₂ hr₂ heq
  have hpw := List.pairwise_iff_getElem.mp hvalid.2
  have hi' : i < (batches.map (List.map DAPBatchReport.reportId)).length := by simpa using hi
  have hj' : j < (batches.map (List.map DAPBatchReport.reportId)).length := by simpa using hj
  have hm₁ : r₁.reportId ∈ (batches.map (List.map DAPBatchReport.reportId))[i]'hi' := by
    simp only [List.getElem_map]; exact List.mem_map_of_mem hr₁
  have hm₂ : r₂.reportId ∈ (batches.map (List.map DAPBatchReport.reportId))[j]'hj' := by
    simp only [List.getElem_map]; exact List.mem_map_of_mem hr₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpw i j hi' hj' hlt hm₁ (heq ▸ hm₂)
  · exact hpw j i hj' hi' hgt hm₂ (heq.symm ▸ hm₁)

section EndToEndPrivacy

variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}

/-- Shard and prepare a single batch of `DAPBatchReport`s under a 2-aggregator VDAF `v`,
simultaneously recording the coalition `I`'s `VDAF.BatchPrepTrace` and each report's
`DAPEncryptedPayload` carrying honest aggregator `j₀`'s serialized input share. -/
@[expose] def dapVdafBatchPrepWithHonest
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (DAPBatchReport Measurement Nonce) →
      ProbComp (VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload)
  | [] => pure (⟨[], fun _ => [], true⟩, [])
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let (tailTrace, tailPayloads) ←
        dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam rest
      let rv : VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin 2 → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tailTrace.outShares j
        | none => tailTrace.outShares j
      let pay : DAPEncryptedPayload :=
        ⟨taskId, rep.metaBits, encodePub sh.publicShare, encodeShare (sh.inputShares j₀)⟩
      pure (⟨rv :: tailTrace.reportViews, outs, tr.allAccepted && tailTrace.allReportsAccepted⟩,
        pay :: tailPayloads)

/-- Build dummy `DAPEncryptedPayload`s solely from a batch's public `ReportCoalitionView`s and
public report metadata (independent of any honest-aggregator input share). -/
@[expose] def dapDummyPayloadsOfBatchView {I : Finset (Fin 2)}
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (batch : List (DAPBatchReport Measurement Nonce))
    (rv : List (VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I)) :
    List DAPEncryptedPayload :=
  (batch.zip rv).map fun p =>
    ⟨taskId, p.1.metaBits, encodePub p.2.publicShare, dummyShare⟩

/-- Real multi-batch 2-aggregator VDAF transcript sampler producing the encoded list of per-batch
`BatchCoalitionView`s together with the flattened list of honest-aggregator `DAPEncryptedPayload`s
across all batches in `batchPlan`. -/
@[expose] def dapRealMultiBatchTranscript
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce))) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let res ← batchPlan.mapM fun bp => do
    let vk ← v.sampleVerifyKey
    let (trace, payloads) ←
      dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
    let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I :=
      ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
    pure (bv, payloads)
  pure (encodeBatchViews (res.map Prod.fst), (res.map Prod.snd).flatten)

/-- Ideal multi-batch simulator transcript sampler using ONLY per-batch ideal aggregates
`aggFn bp.1 (bp.2.map measurement)`, per-report nonces, and public metadata — never any individual
client measurement. -/
@[expose] def dapIdealMultiBatchTranscript
    (I : Finset (Fin 2))
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce))) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let res ← batchPlan.mapM fun bp => do
    let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
      (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
    pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)
  pure (encodeBatchViews (res.map Prod.fst), (res.map Prod.snd).flatten)

private theorem dapVdafBatchPrepWithHonest_support
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (dummyShare : List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce))
      (res : VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload),
      res ∈ (ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare
        vk aggParam batch)).support →
      res.2.length = batch.length ∧
      res.2.map (fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩) =
        dapDummyPayloadsOfBatchView taskId encodePub dummyShare batch res.1.reportViews ∧
      ∀ p ∈ res.2, ∃ sh, p.honestShareBits = encodeShare sh
  | [], res, hmem => by
    simp only [dapVdafBatchPrepWithHonest, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | rep :: rest, res, hmem => by
    simp only [dapVdafBatchPrepWithHonest, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨sh, _, tail, htail, rfl⟩
    obtain ⟨hlen, hmap, hsh⟩ := dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub
      encodeShare dummyShare vk aggParam rest tail htail
    refine ⟨by simp [hlen], by simp [dapDummyPayloadsOfBatchView, hmap], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨sh.inputShares j₀, rfl⟩
    · exact hsh p hp'

private theorem dapVdafBatchPrepWithHonest_map_fst
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce)),
      (ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare
        vk aggParam batch)).map Prod.fst =
      ProbComp.eval (v.runBatchPrep I vk aggParam (batch.map DAPBatchReport.toVdafReport))
  | [] => by simp [dapVdafBatchPrepWithHonest, VDAF.runBatchPrep, pmf_norm]
  | rep :: rest => by
    simp only [dapVdafBatchPrepWithHonest, VDAF.runBatchPrep, List.map_cons,
      DAPBatchReport.toVdafReport, pmf_norm, PMF.map_bind]
    congr 1; funext sh
    rw [← dapVdafBatchPrepWithHonest_map_fst v I j₀ taskId encodePub encodeShare vk aggParam rest]
    simp only [PMF.bind_map, Function.comp_def]
    rfl

private theorem dapEncryptPayloadsDummy_map_dummy
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool) :
    ∀ (payloads : List DAPEncryptedPayload),
      dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon payloads =
        dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
          (payloads.map fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩)
  | [] => rfl
  | p :: ps => by
    have ih := dapEncryptPayloadsDummy_map_dummy E ks aead labelBits targetRole dummyShare pkHon ps
    simp only [dapEncryptPayloadsDummy, List.map_cons, List.mapM_cons] at ih ⊢
    rw [ih]
    rfl

private theorem eval_dapRealBatch_dummy_eq_sim
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (dummyShare : List Bool)
    (aggParam : AggParam) (batch : List (DAPBatchReport Measurement Nonce))
    (hSim : ProbComp.eval (v.realBatchView I aggParam (batch.map DAPBatchReport.toVdafReport)) =
      ProbComp.eval (sim aggParam ((batch.map DAPBatchReport.toVdafReport).map VDAF.Report.nonce)
        (aggFn aggParam ((batch.map DAPBatchReport.toVdafReport).map VDAF.Report.measurement)))) :
    (ProbComp.eval do
      let vk ← v.sampleVerifyKey
      let (trace, payloads) ←
        dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam batch
      let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare 2 I :=
        ⟨vk, trace.reportViews, fun j => v.aggregate aggParam (trace.outShares j)⟩
      pure (bv, payloads.map fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩)) =
    ProbComp.eval (do
      let bv ← sim aggParam (batch.map DAPBatchReport.nonce)
        (aggFn aggParam (batch.map DAPBatchReport.measurement))
      pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare batch bv.reportViews)) := by
  have h1 :
      (ProbComp.eval do
        let vk ← v.sampleVerifyKey
        let (trace, payloads) ←
          dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam batch
        let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I :=
          ⟨vk, trace.reportViews, fun j => v.aggregate aggParam (trace.outShares j)⟩
        pure (bv, payloads.map fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩)) =
      (ProbComp.eval (v.realBatchView I aggParam (batch.map DAPBatchReport.toVdafReport))).map
        fun bv =>
          (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare batch bv.reportViews) := by
    simp only [VDAF.realBatchView, pmf_norm, PMF.map_bind, PMF.pure_map]
    congr 1; funext vk
    rw [← dapVdafBatchPrepWithHonest_map_fst v I j₀ taskId encodePub encodeShare vk aggParam batch]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
    have hsupp := (dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub encodeShare
      dummyShare vk aggParam batch res hres).2.1
    simp only [hsupp]
  rw [h1, hSim]
  simp only [List.map_map, Function.comp_def, DAPBatchReport.toVdafReport, pmf_norm, PMF.map]

private theorem eval_dapMultiReportDummyView_real_eq_ideal
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (hSim : ∀ (aggParam : AggParam) (reports : List (VDAF.Report Measurement Nonce)),
      (∀ r ∈ reports, valid aggParam r.measurement) →
      ProbComp.eval (v.realBatchView I aggParam reports) =
        ProbComp.eval (sim aggParam (reports.map VDAF.Report.nonce)
          (aggFn aggParam (reports.map VDAF.Report.measurement))))
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (hValid : ∀ bp ∈ batchPlan, ∀ r ∈ bp.2, valid bp.1 r.measurement) :
    ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare encodeBatchViews
          batchPlan)) =
      ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        (dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare encodeBatchViews
          batchPlan)) := by
  let strip := fun p : DAPEncryptedPayload =>
    (⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩ : DAPEncryptedPayload)
  let realOne : (AggParam × List (DAPBatchReport Measurement Nonce)) →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload) := fun bp => do
    let vk ← v.sampleVerifyKey
    let (trace, payloads) ←
      dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
    pure (⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩, payloads)
  let idealOne : (AggParam × List (DAPBatchReport Measurement Nonce)) →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload) := fun bp => do
    let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
      (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
    pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)
  have hmapM : ∀ (plan : List (AggParam × List (DAPBatchReport Measurement Nonce))),
      (∀ bp ∈ plan, ∀ r ∈ bp.2, valid bp.1 r.measurement) →
      (ProbComp.eval (plan.mapM realOne)).map (List.map fun x => (x.1, x.2.map strip)) =
        ProbComp.eval (plan.mapM idealOne) := by
    intro plan
    induction plan with
    | nil => intro _; simp [pmf_norm]
    | cons bp rest ih =>
      intro hvp
      have hhead : ∀ r ∈ bp.2.map DAPBatchReport.toVdafReport, valid bp.1 r.measurement := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨rep, hrep, rfl⟩
        exact hvp bp List.mem_cons_self rep hrep
      have hrest : ∀ bp' ∈ rest, ∀ r ∈ bp'.2, valid bp'.1 r.measurement :=
        fun bp' hbp' => hvp bp' (List.mem_cons_of_mem bp hbp')
      have hheadEq : (ProbComp.eval (realOne bp)).map (fun x => (x.1, x.2.map strip)) =
          ProbComp.eval (idealOne bp) := by
        simpa only [realOne, idealOne, strip, pmf_norm, PMF.map_bind, PMF.pure_map] using
          eval_dapRealBatch_dummy_eq_sim v I j₀ aggFn sim taskId encodePub encodeShare
            dummyShare bp.1 bp.2 (hSim bp.1 _ hhead)
      simp only [List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map, List.map_cons]
      rw [← hheadEq, ← ih hrest]
      simp only [PMF.bind_map, Function.comp_def]
  have htr :
      (ProbComp.eval (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
          encodeBatchViews batchPlan)).map (fun tr => (tr.1, tr.2.map strip)) =
        ProbComp.eval (dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare
          encodeBatchViews batchPlan) := by
    simp only [dapRealMultiBatchTranscript, dapIdealMultiBatchTranscript, pmf_norm, PMF.map_bind,
      PMF.pure_map]
    change (ProbComp.eval (batchPlan.mapM realOne)).bind _ =
      (ProbComp.eval (batchPlan.mapM idealOne)).bind _
    rw [← hmapM batchPlan hValid, PMF.bind_map]
    congr 1; funext rs
    simp only [Function.comp_def, List.map_map, List.map_flatten]
  simp only [dapMultiReportDummyView, pmf_norm]
  congr 1; funext keys
  rw [← htr, PMF.bind_map]
  congr 1; funext tr
  simp only [Function.comp_def, strip, ← dapEncryptPayloadsDummy_map_dummy]

private theorem dapRealMultiBatchTranscript_support
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (tr : List Bool × List DAPEncryptedPayload)
    (htr : tr ∈ (ProbComp.eval (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
      encodeBatchViews batchPlan)).support) :
    tr.2.length = (batchPlan.map fun bp => bp.2.length).sum ∧
    ∀ p ∈ tr.2, ∃ sh, p.honestShareBits = encodeShare sh := by
  have haux : ∀ (plan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
      (rs : List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload)),
      rs ∈ (ProbComp.eval (plan.mapM fun bp => do
        let vk ← v.sampleVerifyKey
        let (trace, payloads) ←
          dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
        let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I :=
          ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
        pure (bv, payloads))).support →
      (rs.map Prod.snd).flatten.length = (plan.map fun bp => bp.2.length).sum ∧
      ∀ p ∈ (rs.map Prod.snd).flatten, ∃ sh, p.honestShareBits = encodeShare sh := by
    intro plan
    induction plan with
    | nil =>
      intro rs hrs
      simp only [List.mapM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrs
      subst hrs; exact ⟨rfl, fun _ h => nomatch h⟩
    | cons bp rest ih =>
      intro rs hrs
      simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hrs
      rcases hrs with ⟨hd, ⟨vk, _, res, hres, rfl⟩, tl, htl, rfl⟩
      obtain ⟨hlenHd, _, hshHd⟩ := dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub
        encodeShare [] vk bp.1 bp.2 res hres
      obtain ⟨hlenTl, hshTl⟩ := ih tl htl
      refine ⟨by simp [hlenHd, hlenTl], fun p hp => ?_⟩
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hp
      rcases hp with hpHd | hpTl
      · exact hshHd p hpHd
      · exact hshTl p hpTl
  simp only [dapRealMultiBatchTranscript, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at htr
  rcases htr with ⟨rs, hrs, rfl⟩
  exact haux batchPlan rs hrs

/-- **Flagship End-to-End DAP Single-Corrupt-Aggregator Privacy & Anti-Replay Batch Isolation
Theorem:** for any 2-aggregator VDAF `v` satisfying `v.IsTPrivate 1 valid aggFn`, any static corrupt
coalition `I : Finset (Fin 2)` with `I.card ≤ 1` (selecting honest aggregator `j₀ ∉ I`), any
anti-replay disjoint batch plan satisfying `BatchCollectionValid minBatchSize` with valid client
measurements, and any distinguisher `D`, there exists an ideal simulator `sim` (receiving only
per-batch ideal aggregates, nonces, and public metadata) such that the distinguishing advantage
between the real end-to-end DAP multi-batch view (with HPKE-encrypted honest-aggregator shares) and
the ideal multi-batch view is bounded by the sum over all `N` reports of the single-report DAP
report-confidentiality advantages of the 0-query certified reduction `dapMultiReportHpkeRed`. -/
theorem dap_endToEnd_privacy_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (dummyShare : List Bool)
    (validShare : List Bool → List Bool → Bool)
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (hPriv : v.IsTPrivate 1 valid aggFn)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hj₀ : j₀ ∉ I)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (hValidShare : ∀ sh : InputShare, validShare (encodeShare sh) dummyShare = true)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (minBatchSize : ℕ)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (hDisjoint : BatchCollectionValid minBatchSize
      ((batchPlan.map Prod.snd).map (List.map DAPBatchReport.reportId)))
    (hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ bp.2, valid bp.1 r.measurement)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    ((∀ bp ∈ batchPlan, minBatchSize ≤ bp.2.length ∧ (bp.2.map DAPBatchReport.reportId).Nodup) ∧
      (∀ (i j : ℕ) (hi : i < batchPlan.length) (hj : j < batchPlan.length), i ≠ j →
        ∀ r₁ ∈ batchPlan[i].2, ∀ r₂ ∈ batchPlan[j].2, r₁.reportId ≠ r₂.reportId)) ∧
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare 2 I),
      let realTr := dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeBatchViews batchPlan
      let idealTr := dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare
        encodeBatchViews batchPlan
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin (batchPlan.map fun bp => bp.2.length).sum,
          Experiment.advantage
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex j₀) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare realTr
                idx.val D) false)
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex j₀) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare realTr
                idx.val D) true) := by
  have hI : I.card ≤ 1 := by
    have hsub : I ⊆ Finset.univ.erase j₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hx), Finset.mem_univ x⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀)] at hcard
    simpa using hcard
  have hIso := dap_batchCollectionValid_no_cross_batch_overlap minBatchSize
    (batchPlan.map Prod.snd) hDisjoint
  have hBatchIso :
      (∀ bp ∈ batchPlan, minBatchSize ≤ bp.2.length ∧ (bp.2.map DAPBatchReport.reportId).Nodup) ∧
      (∀ (i j : ℕ) (hi : i < batchPlan.length) (hj : j < batchPlan.length), i ≠ j →
        ∀ r₁ ∈ batchPlan[i].2, ∀ r₂ ∈ batchPlan[j].2, r₁.reportId ≠ r₂.reportId) := by
    refine ⟨fun bp hbp => hIso.1 bp.2 (List.mem_map_of_mem hbp), fun i j hi hj hne r₁ hr₁ r₂ hr₂ =>
      hIso.2 i j (by simpa using hi) (by simpa using hj) hne r₁ (by simpa using hr₁) r₂
        (by simpa using hr₂)⟩
  obtain ⟨sim, hSim⟩ := hPriv I hI
  refine ⟨hBatchIso, sim, ?_⟩
  dsimp only
  set realTr := dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
    encodeBatchViews batchPlan
  set idealTr := dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare
    encodeBatchViews batchPlan
  set N := (batchPlan.map fun bp => bp.2.length).sum
  have hLen : ∀ tr ∈ (ProbComp.eval realTr).support, tr.2.length = N := fun tr htr =>
    (dapRealMultiBatchTranscript_support v I j₀ taskId encodePub encodeShare encodeBatchViews
      batchPlan tr htr).1
  have hValP : ∀ tr ∈ (ProbComp.eval realTr).support, ∀ p ∈ tr.2,
      validShare p.honestShareBits dummyShare = true := by
    intro tr htr p hp
    obtain ⟨sh, hsh⟩ := (dapRealMultiBatchTranscript_support v I j₀ taskId encodePub encodeShare
      encodeBatchViews batchPlan tr htr).2 p hp
    exact hsh ▸ hValidShare sh
  have hHop1 := dap_multiReport_hpke_hybrid_le E ks aead labelBits (Role.ofAggIndex j₀)
    dummyShare validShare realTr D N hLen hValP
  have hHop2Eq :
      ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare realTr >>= D) =
        ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare idealTr >>= D) := by
    simp only [ProbComp.eval_bind]
    rw [eval_dapMultiReportDummyView_real_eq_ideal E ks aead labelBits (Role.ofAggIndex j₀)
      dummyShare v I j₀ valid aggFn sim hSim taskId encodePub encodeShare encodeBatchViews
      batchPlan hValidMeas]
  have hHop2 :
      Game.advantage
        (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare realTr >>= D))
        (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare idealTr >>= D)) = 0 := by
    rw [hHop2Eq]; exact Game.advantage_self _
  simpa only [add_zero] using
    (Game.advantage_triangle
      (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
      (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
        dummyShare realTr >>= D))
      (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
        dummyShare idealTr >>= D))).trans (add_le_add hHop1 hHop2.le)

/-- **Concrete End-to-End `Prio3` + `HPKE` DAP Single-Corrupt-Aggregator Privacy Theorem:**
composes `VDAF.prio3_privacy` (`VDAF.Prio3`) and `dap_reportConf_adv_le` (`HPKE.BaseSecurity`) via
`dap_endToEnd_privacy_le`. Because `dapMultiReportHpkeRed` makes `0` Phase-1 decryption queries
(`q₁ = 0`), the Phase-1 ciphertext-guessing term vanishes (`2 * 0 * γ = 0`), bounding the
end-to-end distinguishing advantage directly by the sum over all `N` reports in the valid disjoint
batch collection of `2 * Adv_KEM + 2 * Adv_KDF + Adv_AEAD`. -/
theorem dap_prio3_endToEnd_privacy_le
    {F Agg : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Agg]
    {inputLen numMul : ℕ}
    (flp : FLP F inputLen numMul) (truncate : (Fin inputLen → F) →+ Agg)
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (dummyShare : List Bool)
    (validShare : List Bool → List Bool → Bool)
    {ssLen knCap pad : ℕ}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hj₀ : j₀ ∉ I)
    (taskId : List Bool)
    (encodeShare : Prio3InputShare F inputLen numMul → List Bool)
    (hValidShare : ∀ sh, validShare (encodeShare sh) dummyShare = true)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare F inputLen numMul)
        (FLPVerifierMsg F) (FLPVerifierMsg F) Agg 2 I) → List Bool)
    (minBatchSize : ℕ)
    (batchPlan : List (Unit × List (DAPBatchReport (Fin inputLen → F) Unit)))
    (hDisjoint : BatchCollectionValid minBatchSize
      ((batchPlan.map Prod.snd).map (List.map DAPBatchReport.reportId)))
    (hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ bp.2, flp.circuit.Valid r.measurement)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    ((∀ bp ∈ batchPlan, minBatchSize ≤ bp.2.length ∧ (bp.2.map DAPBatchReport.reportId).Nodup) ∧
      (∀ (i j : ℕ) (hi : i < batchPlan.length) (hj : j < batchPlan.length), i ≠ j →
        ∀ r₁ ∈ batchPlan[i].2, ∀ r₂ ∈ batchPlan[j].2, r₁.reportId ≠ r₂.reportId)) ∧
    ∃ sim : Unit → List Unit → Agg →
        ProbComp (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare F inputLen numMul)
          (FLPVerifierMsg F) (FLPVerifierMsg F) Agg 2 I),
      let realTr := dapRealMultiBatchTranscript (prio3VDAF flp truncate 2) I j₀ taskId
        (fun _ => []) encodeShare encodeBatchViews batchPlan
      let idealTr := dapIdealMultiBatchTranscript I (fun _ ms => (ms.map truncate).sum) sim taskId
        (fun _ => []) dummyShare encodeBatchViews batchPlan
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin (batchPlan.map fun bp => bp.2.length).sum,
          let A := dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare
            realTr idx.val D
          (2 * Experiment.advantage
              (kemIndCcaExperiment E sampleSS
                (dapKemRed ks aead labelBits (Role.ofAggIndex j₀) validShare ssLen pad A) false)
              (kemIndCcaExperiment E sampleSS
                (dapKemRed ks aead labelBits (Role.ofAggIndex j₀) validShare ssLen pad A) true) +
            2 * Experiment.advantage
              (kdfPrfExperiment ks sampleSS sampleKN
                (dapKdfRed E ks aead labelBits (Role.ofAggIndex j₀) validShare knCap pad A) false)
              (kdfPrfExperiment ks sampleSS sampleKN
                (dapKdfRed E ks aead labelBits (Role.ofAggIndex j₀) validShare knCap pad A) true) +
            Experiment.advantage
              (aeadIndCcaExperiment aead sampleKN validShare
                (dapAeadRed E ks sampleKN aead labelBits (Role.ofAggIndex j₀) pad A) false)
              (aeadIndCcaExperiment aead sampleKN validShare
                (dapAeadRed E ks sampleKN aead labelBits (Role.ofAggIndex j₀) pad A) true)) := by
  obtain ⟨hIso, sim, hE2E⟩ := dap_endToEnd_privacy_le E ks aead labelBits dummyShare validShare
    (prio3VDAF flp truncate 2) (fun _ x => flp.circuit.Valid x) (fun _ ms => (ms.map truncate).sum)
    (prio3_privacy flp truncate 2) I j₀ hj₀ taskId (fun _ => []) encodeShare hValidShare
    encodeBatchViews minBatchSize batchPlan hDisjoint hValidMeas D
  refine ⟨hIso, sim, hE2E.trans (Finset.sum_le_sum fun idx _ => ?_)⟩
  have hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ ((1 : ℝ≥0) : ℝ) := by
    intro _ _ _
    exact Game.succProbability_le_one _
  have hRep := dap_reportConf_adv_le E hCorr sampleSS sampleKN ks aead labelBits
    (Role.ofAggIndex j₀) validShare
    (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare
      (dapRealMultiBatchTranscript (prio3VDAF flp truncate 2) I j₀ taskId (fun _ => [])
        encodeShare encodeBatchViews batchPlan) idx.val D)
    (isQueryBounded_dapMultiReportHpkeRed_choose E ks aead labelBits (Role.ofAggIndex j₀)
      dummyShare _ idx.val D)
    hEncGuess hSSLen hKnCap hKnSupp hPtLen
  simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using hRep

end EndToEndPrivacy

end Cslib.Crypto.Protocols.DAP
