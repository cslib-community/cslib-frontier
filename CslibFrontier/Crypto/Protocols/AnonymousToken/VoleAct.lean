/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.HashAndSign
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBinding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissue
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Conservation
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Unlinkability
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Collision
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Proof-Free Degree-32 `VOLE-ACT`: Reductions, IPM Bounds, and CRT Decoupling

Entry module for the concrete proof-free degree-`32` instantiation of Anonymous Credit Tokens
(`VOLE-ACT`, [VOLEACT2026], [VoleMole2026]) over `Keccak-p[800, 12]` (`KP800`, [NISTFIPS202]).
Re-exports `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme` (concrete scheme,
spend-circuit equivalence, multi-round correctness, and proof-free-issuance necessity ablations),
defines the `ActTagInput` hash-and-sign view, collision-injectivity bridges, and `actComPermSpec`,
and proves the protocol-level security reductions (credit conservation, the complete `ACT-ChalBind`
trichotomy, and malicious-Moderator unlinkability), standalone bidirectional `KP800`
ideal-permutation bounds, numeric security cutoffs, and degree-`32` CRT witness-reuse bounds.

## Scope

* **Concrete finite-query security reductions (`#7068`).** All protocol-level security bounds in
  this module (`voleActScheme_consExperiment_succProbability_le`,
  `voleAct_chalBindNoReissue_succProbability_le`, `voleActDerivedNf_chalBind_succProbability_le`,
  `voleActScheme_unlinkExperiment_advantage_le`, `voleAct_d32_crtDecouple_advantage_le`) are
  concrete, finite-query reductions over `ProbComp` and `ProbOracleComp`, parameterized by explicit
  straight-line extractors where needed; asymptotic PPT runtime certificates remain open under
  `#7068`.
* **Fixed-permutation protocol reductions vs. bidirectional IPM bounds (`#4987`).** Protocol-level
  reductions hold for any fixed permutation `π : Equiv.Perm (FixedBytes 100)` (in particular
  `keccakP800Perm rc`). The standalone bidirectional ideal-permutation bounds
  (`voleAct_tag_ipmCollision_le`, `voleAct_tag_ipmPreimage_le`, `voleAct_com_ipmCollision_le`,
  `voleAct_com_ipmHiding_le`) bound each `KP800` primitive separately under a uniform random
  permutation `π`. In the hash-and-sign view (`voleActTagSig`), `kp800ActTag4OfInput π` is absorbed
  into `Signature.hashAndSignScheme` on `ActTagInput`, avoiding raw-UOV zero-preimage forgeries
  (`UOV.rawZeroForger`) and aligning with `UOV.HashAndSign.detRomWorldEufCma_succProbability_le`
  (`M := ActTagInput`) in the classical ROM.
* **Correctness vs. unforgeability hypotheses.** The conservation, `NoReissue` challenge-binding,
  derived-`nf` challenge-binding, and unlinkability bounds do **not** assume `sig.Correct`
  (avoiding vacuity for raw ideal UOV whose key-generation support contains `P = 0`).
  `voleAct_chalBind_rawNf_eq_one` takes a generic `sig : Signature.Scheme` with
  `hSig : sig.Correct`.
* **Numeric IPM cutoffs.** `voleAct_ipm_numeric_cutoffs` verifies the concrete `KP800` IPM security
  cutoffs.

## Main definitions

* `voleActTagSigCarriers`, `voleActTagSig`, `voleActTagSigConfig`: `ActTagInput` hash-and-sign
  view of `VOLE-ACT`.
* `actComPermSpec`: `PermCommitmentSpec` for `VOLE-ACT` `Com` reusing `kp800ComSlotPermSpec`.
* `voleActDerivedNfConfig`: hardened `VOLE-ACT` configuration replacing `deriveNf = id` with a
  one-way `24 → 24`-byte nullifier derivation.

## Main results

* `voleActTagSig_spendRel_iff`, `voleActTagSig_scheme_eq`,
  `voleAct_comBinding_to_actComState_collision`, `voleAct_tagCollision_to_actTagState_collision`:
  hash-and-sign view equivalence and collision-injectivity bridges to `KP800` input states.
* `voleActTagSig_tagCollision_eq_zero`, `voleActScheme_consExperiment_succProbability_le`: 3-term
  hash-and-sign credit conservation (`.pub` and `.priv`) with zero tag-collision term.
* `voleAct_tag_ipmCollision_le`, `voleAct_tag_ipmPreimage_le`, `voleAct_com_ipmCollision_le`,
  `voleAct_com_ipmHiding_le`, `voleAct_ipm_numeric_cutoffs`: symbolic and numeric bidirectional
  `KP800` IPM bounds.
* `voleAct_chalBind_rawNf_eq_one`, `voleAct_chalBindNoReissue_succProbability_le`,
  `voleActDerivedNf_chalBind_succProbability_le`: complete `ACT-ChalBind` trichotomy.
* `voleActScheme_unlinkExperiment_advantage_le`, `voleAct_d32_crtMaskView_eq`,
  `voleAct_d32_crtDecouple_advantage_le`: malicious-Moderator unlinkability and degree-`32`
  `r`-first CRT witness-reuse independence / decoupling bounds.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [W. Beullens et al., *UOV*, v3.0, Appendix A][UOV2026].
* [T. Zhang and C. Patton, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.OracleComp (IsCostBounded)
open Cslib.RandomPermutation (PermOracleSpec)
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.CRTHazard
open Cslib.Crypto.AnonymousToken.CRTDecoupling
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.Protocols.Commitment.IdealPerm

/-! ### Hash-and-sign view, collision-injectivity bridges, and `PermCommitmentSpec` -/

/-- Hash-and-sign `ActCarriers` view for `VOLE-ACT` where `Target := ActTagInput`, absorbing
`kp800ActTag4OfInput π` into `Signature.hashAndSignScheme` to eliminate both the raw-UOV
`(P 0, some 0)` pitfall and the separate `actTagCollisionExperiment` term. -/
abbrev voleActTagSigCarriers (PK SK Sig SpendProof : Type) : ActCarriers where
  PK := PK
  SK := SK
  Context := FixedBytes 16
  Challenge := FixedBytes 32
  NfSecret := FixedBytes 24
  Nullifier := FixedBytes 24
  Com := FixedBytes 32
  Opening := FixedBytes 16
  Target := ActTagInput
  Sig := Sig
  IssueProof := Unit
  SpendProof := SpendProof

/-- `Tag`-composed hash-and-sign `Signature.Scheme` on `ActTagInput`. -/
@[expose] def voleActTagSig {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig) :
    Signature.Scheme PK SK ActTagInput Sig :=
  Signature.hashAndSignScheme (kp800ActTag4OfInput π) rawSig

/-- Hash-and-sign `ActConfig` view of the exact same `VOLE-ACT` scheme (`mint.tag = toActTagInput`,
`mint.sig = voleActTagSig π rawSig`). -/
@[expose] noncomputable def voleActTagSigConfig {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActTagSigCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) toActTagInput (voleActTagSig π rawSig) stmt wit) :
    ActConfig (voleActTagSigCarriers PK SK Sig SpendProof) where
  maxCredit := u64Max
  nfSecretGen := ProbComp.uniform (FixedBytes 24)
  deriveNf := id
  proofFreeIssue := true
  mint :=
    { com := voleActBlindCom π
      tag := toActTagInput
      sig := voleActTagSig π rawSig
      issueProof := proofFreeIssueSystem _ _ }
  spendSys := spendSys
  spendRel_iff := hRel
  issueRel_iff := fun _ _ => Iff.rfl

/-- The spend relations of the `ActTagInput` hash-and-sign view and the `FixedBytes 45` view are
equivalent (so any `hRel` proved for `voleActCarriers` instantiates `voleActTagSigConfig`). -/
theorem voleActTagSig_spendRel_iff {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig) :
    ActSpendRel (C := voleActTagSigCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) toActTagInput (voleActTagSig π rawSig) stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) rawSig stmt wit :=
  ⟨fun h => ⟨h.t_le, h.x_le, h.tNext_le, h.debit_le, h.balance_eq, h.init_guard, h.nf_eq, h.com_eq,
      h.sig_valid, h.comNext_eq⟩,
   fun h => ⟨h.t_le, h.x_le, h.tNext_le, h.debit_le, h.balance_eq, h.init_guard, h.nf_eq, h.com_eq,
      h.sig_valid, h.comNext_eq⟩⟩

/-- The `FixedBytes 45` view and the `ActTagInput` hash-and-sign view produce the exact same
`ACT.Scheme` (since `actTypes` does not expose `Target`). -/
theorem voleActTagSig_scheme_eq {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel₁ : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) rawSig stmt wit)
    (hRel₂ : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActTagSigCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) toActTagInput (voleActTagSig π rawSig) stmt wit) :
    commitProveACT (voleActTagSigConfig π rawSig spendSys hRel₂) =
      voleActScheme π rawSig spendSys hRel₁ :=
  rfl

/-- Injectivity bridge from a `voleActBlindCom` binding collision (with both committed credits
`≤ u64Max`) to two distinct `100`-byte states in `actComValidSet` sharing the same `32`-byte
`π`-prefix. -/
theorem voleAct_comBinding_to_actComState_collision
    (π : Equiv.Perm (FixedBytes 100))
    {m₁ m₂ : ActComMsg (FixedBytes 24) (FixedBytes 16)} {r₁ r₂ : FixedBytes 16}
    (h₁ : m₁.credit ≤ u64Max) (h₂ : m₂.credit ≤ u64Max)
    (hne : m₁ ≠ m₂) (heq : kp800ActCom π m₁ r₁ = kp800ActCom π m₂ r₂) :
    let s₁ := actComState ⟨m₁.nfSec, m₁.ctxIss, natToFixedBytesLE 8 m₁.credit, r₁⟩
    let s₂ := actComState ⟨m₂.nfSec, m₂.ctxIss, natToFixedBytesLE 8 m₂.credit, r₂⟩
    s₁ ∈ actComValidSet ∧ s₂ ∈ actComValidSet ∧ s₁ ≠ s₂ ∧
      (kp800StateSplitEquiv (π s₁)).1 = (kp800StateSplitEquiv (π s₂)).1 := by
  refine ⟨mem_actComValidSet.mpr ⟨_, rfl⟩, mem_actComValidSet.mpr ⟨_, rfl⟩, fun hs => hne ?_, heq⟩
  rcases m₁ with ⟨nf₁, ctx₁, t₁⟩
  rcases m₂ with ⟨nf₂, ctx₂, t₂⟩
  have hinj := actComState_injective hs
  simp only [ActComInput.mk.injEq] at hinj
  obtain ⟨rfl, rfl, ht, _⟩ := hinj
  have hlt : (2 : ℕ) ^ 64 - 1 < 2 ^ (8 * 8) := Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  exact congrArg (ActComMsg.mk nf₁ ctx₁)
    (natToFixedBytesLE_injOn 8 (Nat.lt_of_le_of_lt h₁ hlt) (Nat.lt_of_le_of_lt h₂ hlt) ht)

/-- Injectivity bridge from a `kp800ActTag4` collision (with both deltas `≤ u64Max`) to two
distinct `100`-byte states in `actTagValidSet` sharing the same `45`-byte `π`-prefix. -/
theorem voleAct_tagCollision_to_actTagState_collision
    (π : Equiv.Perm (FixedBytes 100))
    {p₁ p₂ : ActTagPair (FixedBytes 32) (FixedBytes 16)}
    (h₁ : p₁.attr.delta ≤ u64Max) (h₂ : p₂.attr.delta ≤ u64Max)
    (hne : p₁ ≠ p₂) (heq : kp800ActTag4 π p₁.c p₁.attr = kp800ActTag4 π p₂.c p₂.attr) :
    let s₁ := actTagState (toActTagInput p₁.c p₁.attr)
    let s₂ := actTagState (toActTagInput p₂.c p₂.attr)
    s₁ ∈ actTagValidSet ∧ s₂ ∈ actTagValidSet ∧ s₁ ≠ s₂ ∧
      (uovTargetOutputEquiv (π s₁)).1 = (uovTargetOutputEquiv (π s₂)).1 := by
  refine ⟨mem_actTagValidSet.mpr ⟨_, rfl⟩, mem_actTagValidSet.mpr ⟨_, rfl⟩, fun hs => hne ?_, heq⟩
  rcases p₁ with ⟨c₁, a₁⟩
  rcases p₂ with ⟨c₂, a₂⟩
  obtain ⟨rfl, rfl⟩ := toActTagInput_inj_of_le h₁ h₂ (actTagState_injective hs)
  rfl

/-- `PermCommitmentSpec` for `VOLE-ACT` `Com`, reusing `kp800ComSlotPermSpec kp800ComDefault`. -/
abbrev actComPermSpec :
    PermCommitmentSpec (ComInput 16 8 24) (FixedBytes 16) (FixedBytes 32) (FixedBytes 68)
      (FixedBytes 100) :=
  kp800ComSlotPermSpec kp800ComDefault (by decide) (by decide)

/-! ### Fiscal soundness / credit conservation (`ACT.consExperiment`) -/

private lemma toActTagInput_tagCollision_eq_zero {PK SK Sig SpendProof : Type}
    (distinct : ActTagPair (FixedBytes 32) (FixedBytes 16) →
      ActTagPair (FixedBytes 32) (FixedBytes 16) → Bool)
    (hdist : ∀ p, distinct p p = false)
    (B : ProbComp (Option (ActTagPair (FixedBytes 32) (FixedBytes 16) ×
      ActTagPair (FixedBytes 32) (FixedBytes 16)))) :
    Experiment.succProbability
      (actTagCollisionExperiment (C := voleActTagSigCarriers PK SK Sig SpendProof)
        u64Max toActTagInput distinct B) = 0 := by
  have heval : (actTagCollisionExperiment (C := voleActTagSigCarriers PK SK Sig SpendProof)
      u64Max toActTagInput distinct B).eval = PMF.pure false := by
    simp only [actTagCollisionExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun opt _ => ?_
    cases opt with
    | none => exact ProbComp.eval_pure false
    | some pair =>
      rcases pair with ⟨⟨c₁, a₁⟩, ⟨c₂, a₂⟩⟩
      simp only [ProbComp.eval_pure]
      congr 1
      by_cases hle : a₁.delta ≤ u64Max ∧ a₂.delta ≤ u64Max
      · by_cases heq : toActTagInput c₁ a₁ = toActTagInput c₂ a₂
        · obtain ⟨rfl, rfl⟩ := toActTagInput_inj_of_le hle.1 hle.2 heq
          simp only [hdist, Bool.false_and]
        · simp only [heq, decide_false, Bool.and_false]
      · simp only [hle, decide_false, Bool.and_false, Bool.false_and]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- In the `ActTagInput` hash-and-sign view, `toActTagInput` is injective on `delta ≤ 2^64 - 1`,
so the `actTagCollisionExperiment` term vanishes identically to `0`. -/
theorem voleActTagSig_tagCollision_eq_zero {PK SK Sig SpendProof : Type}
    (B : ProbComp (Option (ActTagPair (FixedBytes 32) (FixedBytes 16) ×
      ActTagPair (FixedBytes 32) (FixedBytes 16)))) :
    Experiment.succProbability
      (actTagCollisionExperiment (C := voleActTagSigCarriers PK SK Sig SpendProof)
        u64Max toActTagInput
        (actTagDistinctFull (C := voleActTagSigCarriers PK SK Sig SpendProof)) B) = 0 :=
  toActTagInput_tagCollision_eq_zero _
    (fun p => by simp only [actTagDistinctFull, ne_eq, not_true_eq_false, decide_false]) B

/-- Concrete `VOLE-ACT` fiscal-soundness / credit-conservation reduction (hash-and-sign view,
`3` terms, zero tag-collision term): reduces unmodified `ACT.consExperiment` (in both `.pub` and
`.priv` modes) to EUF-CMA of `voleActTagSig π rawSig` on `ActTagInput`, binding of
`voleActBlindCom π`, and multi-instance extraction failure of `spendSys`. Does not assume
`rawSig.Correct`. Concrete finite-query reduction lemma (`#7068`). -/
theorem voleActScheme_consExperiment_succProbability_le
    {PK SK Sig SpendProof : Type} [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActTagSigCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) toActTagInput (voleActTagSig π rawSig) stmt wit)
    (mode : ACT.VerifiabilityMode)
    (spendExtract : VoleActSpendStmt PK → SpendProof → Option (VoleActSpendWit Sig))
    (A : ACT.ConsAdversary (actTypes (voleActTagSigCarriers PK SK Sig SpendProof))) :
    let cfg := voleActTagSigConfig π rawSig spendSys hRel
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) mode A) ≤
      Experiment.succProbability
        ((voleActTagSig π rawSig).eufCmaExperiment
          (actConsSigForger cfg mode spendExtract A)) +
      Experiment.succProbability
        ((voleActBlindCom π).toCommitmentScheme.bindingExperiment
          (actConsComBinder cfg mode (0 : FixedBytes 16) none spendExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment spendSys spendExtract
          (actConsSpendExtractAdv cfg mode A)) := by
  intro cfg
  have hmain := commitProveACT_consExperiment_succProbability_le
    cfg rfl mode (0 : FixedBytes 16) spendExtract A
  have htag : Experiment.succProbability
      (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctFull
        (actConsTagCollider cfg mode actTagDistinctFull spendExtract A)) = 0 :=
    voleActTagSig_tagCollision_eq_zero (PK := PK) (SK := SK) (Sig := Sig)
      (SpendProof := SpendProof) _
  rwa [htag, add_zero] at hmain

/-! ### Concrete `KP800` bidirectional IPM bounds (symbolic and numeric) -/

private lemma card_fixedBytes (n m : ℕ) (h : 8 * n = m) : Fintype.card (FixedBytes n) = 2 ^ m := by
  rw [FixedBytes.card, h]

/-- Symbolic bidirectional IPM collision bound for four-argument `VOLE-ACT` `Tag`
(`|State| = 2^800`, `|Tail| = 2^440`, `|Valid| = 2^449`). -/
theorem voleAct_tag_ipmCollision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability (permCollisionGame uovTargetOutputEquiv actTagValidSet A) : ℝ≥0∞) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 440 + Q_inv * 2 ^ 449 : ℕ) : ℝ≥0∞) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permCollision_succProbability_le uovTargetOutputEquiv actTagValidSet A hFwd hInv
  rwa [card_fixedBytes 55 440 rfl, card_fixedBytes 100 800 rfl, card_actTagValidSet] at h

/-- Symbolic bidirectional IPM target-preimage bound for four-argument `VOLE-ACT` `Tag`
(`|State| = 2^800`, `|Tail| = 2^440`, `|Valid| = 2^449`). -/
theorem voleAct_tag_ipmPreimage_le (yStar : FixedBytes 45)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability
        (permComTargetPreimageGame uovTargetOutputEquiv actTagValidSet yStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * (2 ^ 440 : ℝ≥0∞) + (Q_inv : ℝ≥0∞) * (2 ^ 449 : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permComTargetPreimage_succProbability_le
    uovTargetOutputEquiv actTagValidSet yStar A hFwd hInv
  simpa only [card_fixedBytes 55 440 rfl, card_fixedBytes 100 800 rfl, card_actTagValidSet,
    Nat.cast_pow, Nat.cast_ofNat] using h

/-- Symbolic bidirectional IPM collision bound for `VOLE-ACT` `Com`
(`|State| = 2^800`, `|Tail| = 2^544`, `|Valid| = 2^512`). -/
theorem voleAct_com_ipmCollision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability (permCollisionGame kp800StateSplitEquiv actComValidSet A) : ℝ≥0∞) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 544 + Q_inv * 2 ^ 512 : ℕ) : ℝ≥0∞) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permCollision_succProbability_le kp800StateSplitEquiv actComValidSet A hFwd hInv
  rwa [card_fixedBytes 68 544 rfl, card_fixedBytes 100 800 rfl, card_actComValidSet] at h

/-- Symbolic bidirectional IPM static hiding bound for `VOLE-ACT` `Com`
(`|Open| = 2^128`, `|Tail| = 2^544`). -/
theorem voleAct_com_ipmHiding_le (m₀ m₁ : ComInput 16 8 24)
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool) {Q : ℕ}
    (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld actComPermSpec m₀ A)
        (permComHidingWorld actComPermSpec m₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 : ℝ≥0) ^ 128)⁻¹ + ((2 : ℝ≥0) ^ 544)⁻¹) := by
  have h := permComHiding_advantage_le actComPermSpec m₀ m₁ A hQ
  simpa only [card_fixedBytes 16 128 rfl, card_fixedBytes 68 544 rfl, Nat.cast_pow, Nat.cast_ofNat]
    using h

private lemma ennreal_frac_lt_inv_two_pow {a b c k : ℕ} (h : a * 2 ^ k + b < c) :
    (a : ℝ≥0∞) * ((c - b : ℕ) : ℝ≥0∞)⁻¹ < ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have h2cast : (2 : ℝ≥0∞) ^ k = ((2 ^ k : ℕ) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hb : 0 < c - b := Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.le_add_left b _) h)
  have hb0 : ((c - b : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have h20 : ((2 : ℝ≥0∞) ^ k) ≠ 0 :=
    h2cast ▸ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos k))
  have h2t : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := h2cast ▸ ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hb0) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl h20) (Or.inl h2t),
    h2cast, ← Nat.cast_mul]
  exact Nat.cast_lt.mpr (Nat.lt_sub_of_add_lt h)

private lemma nnreal_two_pow_mul_inv {m n : ℕ} (h : m ≤ n) :
    ((2 : ℝ≥0) ^ m) * ((2 : ℝ≥0) ^ n)⁻¹ = ((2 : ℝ≥0) ^ (n - m))⁻¹ := by
  have hpos : (2 : ℝ≥0) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt two_pos)
  conv_lhs => rw [show n = m + (n - m) by omega, pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hpos, one_mul]

private lemma two_pow_dup_add_le {k c : ℕ} (hk : 1 ≤ k) (hc : c ≤ 2) :
    2 ^ k + 2 ^ k + c ≤ 2 ^ (k + 2) := by
  have hck : c ≤ 2 ^ k := le_trans hc (Nat.pow_le_pow_right Nat.zero_lt_two hk)
  calc 2 ^ k + 2 ^ k + c ≤ 2 ^ k + 2 ^ k + 2 ^ k := Nat.add_le_add_left hck _
    _ ≤ 2 ^ k * 4 := by
      generalize 2 ^ k = p
      omega
    _ = 2 ^ (k + 2) := by rw [pow_add]; rfl

private lemma choose_two_pow_add_two_le (m : ℕ) (hm : 1 ≤ m) :
    (2 ^ (m + 3) + 2).choose 2 ≤ 2 ^ (2 * m + 5) + 2 ^ (2 * m + 4) := by
  have h2 : 2 ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two hm
  have hbound : 2 ^ (m + 3) + 2 ≤ 9 * 2 ^ m := by
    rw [pow_add]
    generalize 2 ^ m = p at h2 ⊢
    omega
  rw [Nat.choose_two_right]
  refine Nat.div_le_of_le_mul ((Nat.mul_le_mul hbound ((Nat.sub_le _ _).trans hbound)).trans ?_)
  rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_add (2 : ℕ) (2 * m) 5,
    pow_add (2 : ℕ) (2 * m) 4]
  generalize 2 ^ (2 * m) = q
  omega

/-- Concrete numeric `VOLE-ACT` `KP800` IPM security cutoffs:
* `Tag` collision at `Q_fwd = Q_inv = 2^128`: `< 2^{-104}`
* `Tag` target preimage at `Q_fwd = Q_inv = 2^128`: `< 2^{-222}`
* `Com` collision at `Q_fwd = Q_inv = 2^120`: `< 2^{-16}`
* `Com` static hiding at `Q = 2^120`: `< 2^{-6}` -/
theorem voleAct_ipm_numeric_cutoffs :
    (((2 ^ 128 + 2).choose 2 * 2 ^ 440 + 2 ^ 128 * 2 ^ 449 : ℕ) : ℝ≥0∞) *
        ((2 ^ 800 - (2 ^ 128 + 2 ^ 128 + 2) : ℕ) : ℝ≥0∞)⁻¹ < ((2 : ℝ≥0∞) ^ 104)⁻¹ ∧
    (((2 ^ 128 + 1 : ℕ) : ℝ≥0∞) * (2 ^ 440 : ℝ≥0∞) +
        ((2 ^ 128 : ℕ) : ℝ≥0∞) * (2 ^ 449 : ℝ≥0∞)) *
        ((2 ^ 800 - (2 ^ 128 + 2 ^ 128 + 1) : ℕ) : ℝ≥0∞)⁻¹ < ((2 : ℝ≥0∞) ^ 222)⁻¹ ∧
    (((2 ^ 120 + 2).choose 2 * 2 ^ 544 + 2 ^ 120 * 2 ^ 512 : ℕ) : ℝ≥0∞) *
        ((2 ^ 800 - (2 ^ 120 + 2 ^ 120 + 2) : ℕ) : ℝ≥0∞)⁻¹ < ((2 : ℝ≥0∞) ^ 16)⁻¹ ∧
    (2 : ℝ≥0) * ((2 : ℝ≥0) ^ 120) * (((2 : ℝ≥0) ^ 128)⁻¹ + ((2 : ℝ≥0) ^ 544)⁻¹) <
        ((2 : ℝ≥0) ^ 6)⁻¹ := by
  have h800 : 2 ^ 799 + 2 ^ 798 + 2 ^ 797 + 2 ^ 797 = 2 ^ 800 := by
    rw [show 800 = 3 + 797 from rfl, show 799 = 2 + 797 from rfl,
      show 798 = 1 + 797 from rfl, pow_add, pow_add, pow_add]
    generalize 2 ^ 797 = p
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ennreal_frac_lt_inv_two_pow ?_
    have hch : (2 ^ 128 + 2).choose 2 ≤ 2 ^ 255 + 2 ^ 254 :=
      choose_two_pow_add_two_le 125 (by decide)
    rw [add_mul, ← h800]
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)).trans_eq (by
        rw [add_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show 255 + 440 + 104 = 799 from rfl, show 254 + 440 + 104 = 798 from rfl]))
      (by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by decide) (by decide : 128 + 449 + 104 ≤ 797)))
      (lt_of_le_of_lt (two_pow_dup_add_le (by decide : 1 ≤ 128) le_rfl)
        (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 130 < 797)))
  · rw [show (((2 ^ 128 + 1 : ℕ) : ℝ≥0∞) * 2 ^ 440 + ((2 ^ 128 : ℕ) : ℝ≥0∞) * 2 ^ 449) =
        (((2 ^ 128 + 1) * 2 ^ 440 + 2 ^ 128 * 2 ^ 449 : ℕ) : ℝ≥0∞) by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
    refine ennreal_frac_lt_inv_two_pow ?_
    have h800' : 2 ^ 798 + 2 ^ 797 + 2 ^ 799 + 2 ^ 797 = 2 ^ 800 := by
      rw [← h800]
      generalize 2 ^ 797 = a
      generalize 2 ^ 798 = b
      generalize 2 ^ 799 = c
      omega
    rw [add_mul, add_mul, one_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
      ← h800']
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (pow_le_pow_right₀ (by decide) (by decide : 128 + 440 + 222 ≤ 798))
      (pow_le_pow_right₀ (by decide) (by decide : 440 + 222 ≤ 797)))
      (pow_le_pow_right₀ (by decide) (by decide : 128 + 449 + 222 ≤ 799)))
      (lt_of_le_of_lt (two_pow_dup_add_le (by decide : 1 ≤ 128) (by decide))
        (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 130 < 797)))
  · refine ennreal_frac_lt_inv_two_pow ?_
    have hch : (2 ^ 120 + 2).choose 2 ≤ 2 ^ 239 + 2 ^ 238 :=
      choose_two_pow_add_two_le 117 (by decide)
    rw [add_mul, ← h800]
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)).trans_eq (by
        rw [add_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show 239 + 544 + 16 = 799 from rfl, show 238 + 544 + 16 = 798 from rfl]))
      (by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by decide) (by decide : 120 + 512 + 16 ≤ 797)))
      (lt_of_le_of_lt (two_pow_dup_add_le (by decide : 1 ≤ 120) le_rfl)
        (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 122 < 797)))
  · have hinvlt : ((2 : ℝ≥0) ^ 544)⁻¹ < ((2 : ℝ≥0) ^ 128)⁻¹ :=
      inv_strictAnti₀ (pow_pos two_pos 128) (pow_lt_pow_right₀ one_lt_two (by decide))
    refine (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hinvlt)
      (mul_pos two_pos (pow_pos two_pos 120))).trans_eq ?_
    rw [← two_mul, mul_comm 2 ((2 : ℝ≥0) ^ 128)⁻¹, ← mul_assoc, mul_comm _ (2 : ℝ≥0),
      ← mul_assoc, ← pow_succ', ← pow_succ', nnreal_two_pow_mul_inv (by decide : 122 ≤ 128)]

/-! ### `ACT-ChalBind` trichotomy (raw-`nf` attack, `NoReissue`, and `deriveNf` fix) -/

private lemma one_le_u64Max : 1 ≤ u64Max := by decide

/-- Unconditional probability-`1` colluding-reissue attack on raw-`nf` `VOLE-ACT`: because the
scheme commits the raw `24`-byte nullifier (`deriveNf = id`), the `3`-query adversary
`colludingReissueChalBindAdv` (`clientIssue`, `clientSpend`, colluding `issue` reusing the observed
`nf₀`) wins unmodified `ACT.chalBindExperiment` with probability `1` in both `.pub` and `.priv`
modes. -/
theorem voleAct_chalBind_rawNf_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit)
    (mode : ACT.VerifiabilityMode) (ctx : FixedBytes 16)
    {chal₁ chal₂ : FixedBytes 32} (hne : chal₁ ≠ chal₂) :
    Experiment.succProbability
      (ACT.chalBindExperiment (voleActScheme π sig spendSys hRel) mode
        (colludingReissueChalBindAdv (voleActConfig π sig spendSys hRel) id ctx chal₁ chal₂)) = 1 :=
  succProbability_colludingReissueChalBindAdv_eq_one
    (voleActConfig π sig spendSys hRel) mode id (fun _ => rfl) one_le_u64Max hSig
    (proofFreeIssueSystem_complete _ _) hSpend ctx hne

/-- Positive `ACT-ChalBind-NoReissue` bound for raw-`nf` `VOLE-ACT` (hash-and-sign view, with the
commitment-only tag-collision term eliminated to `0`): against any `Q`-query network adversary
making zero colluding `.issue` queries (`QueriesSatisfy isNotColludingIssue`), raw-`nf` `VOLE-ACT`
achieves challenge binding. Concrete finite-query reduction lemma (`#7068`). -/
theorem voleAct_chalBindNoReissue_succProbability_le
    {PK SK Sig SpendProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActTagSigCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) toActTagInput (voleActTagSig π rawSig) stmt wit)
    (mode : ACT.VerifiabilityMode)
    (spendExtract : VoleActSpendStmt PK → SpendProof → Option (VoleActSpendWit Sig))
    (A : ACT.ChalBindAdversary (actTypes (voleActTagSigCarriers PK SK Sig SpendProof)))
    {Q : ℕ} (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q)
    (hNoIssue : ∀ pk vk?, (A pk vk?).QueriesSatisfy isNotColludingIssue) :
    let cfg := voleActTagSigConfig π rawSig spendSys hRel
    let dNf : FixedBytes 24 := 0
    let dCtx : FixedBytes 16 := 0
    Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) mode A) ≤
      secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dNf dCtx Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dNf dCtx Q A) true) +
      Experiment.succProbability
        (simExtractFailExperiment spendSys spendExtract
          (actNoReissueSimExtAdv cfg mode dNf dCtx A)) +
      Experiment.succProbability
        ((voleActTagSig π rawSig).eufCmaExperiment
          (actNoReissueSigForger cfg mode dNf dCtx spendExtract A)) +
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder cfg mode dNf dCtx spendExtract A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment (ProbComp.uniform (FixedBytes 16))
          (kp800ActCom π ⟨dNf, dCtx, 0⟩)
          (actNoReissueOpenInverter cfg mode dNf dCtx Q spendExtract A)) := by
  intro cfg dNf dCtx
  have hmain := commitProveACT_chalBindNoReissue_succProbability_le
    cfg hSpend mode dNf dCtx spendExtract A hQ hNoIssue
  have htag : Experiment.succProbability
      (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctCom
        (actNoReissueTagCollider cfg mode dNf dCtx spendExtract A)) = 0 :=
    toActTagInput_tagCollision_eq_zero (PK := PK) (SK := SK) (Sig := Sig)
      (SpendProof := SpendProof)
      (actTagDistinctCom (C := voleActTagSigCarriers PK SK Sig SpendProof))
      (fun p => by simp only [actTagDistinctCom, ne_eq, not_true_eq_false, decide_false]) _
  rwa [htag, add_zero] at hmain

/-- Hardened `VOLE-ACT` variant replacing `deriveNf = id` with a one-way `24 → 24`-byte nullifier
derivation `deriveNf` (e.g., a domain-separated `KP800` call on a secret `24`-byte seed). -/
@[expose] noncomputable def voleActDerivedNfConfig {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (deriveNf : FixedBytes 24 → FixedBytes 24)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true deriveNf
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit) :
    ActConfig (voleActCarriers PK SK Sig SpendProof) where
  maxCredit := u64Max
  nfSecretGen := ProbComp.uniform (FixedBytes 24)
  deriveNf := deriveNf
  proofFreeIssue := true
  mint :=
    { com := voleActBlindCom π
      tag := kp800ActTag4 π
      sig := sig
      issueProof := proofFreeIssueSystem _ _ }
  spendSys := spendSys
  spendRel_iff := hRel
  issueRel_iff := fun _ _ => Iff.rfl

/-- Full `ACT.chalBindExperiment` bound (including colluding `.issue` queries) for the hardened
one-way `deriveNf` variant of `VOLE-ACT`. Concrete finite-query reduction lemma (`#7068`). -/
theorem voleActDerivedNf_chalBind_succProbability_le
    {PK SK Sig SpendProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (deriveNf : FixedBytes 24 → FixedBytes 24)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true deriveNf
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit)
    (mode : ACT.VerifiabilityMode)
    (spendExtract : VoleActSpendStmt PK → SpendProof → Option (VoleActSpendWit Sig))
    (A : ACT.ChalBindAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)))
    {Q : ℕ} (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    let cfg := voleActDerivedNfConfig π deriveNf sig spendSys hRel
    let dNf : FixedBytes 24 := 0
    let dCtx : FixedBytes 16 := 0
    Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) mode A) ≤
      secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dNf dCtx Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dNf dCtx Q A) true) +
      Experiment.succProbability
        (simExtractFailExperiment spendSys spendExtract
          (actChalBindSimExtAdv cfg mode dNf dCtx A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment (ProbComp.uniform (FixedBytes 24)) deriveNf
          (actChalBindInverter cfg mode dNf dCtx Q spendExtract A)) :=
  commitProveACT_chalBindExperiment_succProbability_le
    (voleActDerivedNfConfig π deriveNf sig spendSys hRel) hSpend mode
    (0 : FixedBytes 24) (0 : FixedBytes 16) spendExtract A hQ

/-! ### Malicious-Moderator unlinkability and degree-32 CRT witness-reuse bounds -/

/-- Concrete `VOLE-ACT` malicious-Moderator unlinkability and balance-hiding bound
(`ACT.unlinkExperiment`): `≤ 2 * Adv^{SO-ZK} + 2 * Q * Adv^{hide}` (requires neither `sig.Correct`
nor `spendSys.Complete`). Concrete finite-query reduction lemma (`#7068`). -/
theorem voleActScheme_unlinkExperiment_advantage_le
    {PK SK Sig SpendProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit)
    (A : ACT.UnlinkAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)))
    {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    let cfg := voleActConfig π sig spendSys hRel
    let dNf : FixedBytes 24 := 0
    let dCtx : FixedBytes 16 := 0
    Experiment.advantage
        (ACT.unlinkExperiment (voleActScheme π sig spendSys hRel) A false)
        (ACT.unlinkExperiment (voleActScheme π sig spendSys hRel) A true) ≤
      2 * secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
            (actUnlinkZKDist cfg A) +
      2 * (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfg dNf dCtx Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfg dNf dCtx Q A) true) :=
  commitProveACT_unlinkExperiment_advantage_le
    (voleActConfig π sig spendSys hRel) (0 : FixedBytes 24) (0 : FixedBytes 16) A hQ

/-- `r`-first CRT witness-reuse mask-view independence at degree-`32` parameters (`lam = 128`,
`nMult = 312`, `nMask = 35`): direct specialization of `CRTHazard.rFirstCRTMaskView_eq`. -/
theorem voleAct_d32_crtMaskView_eq {IV Meta : Type}
    (iv : IV) (L0 : Fin 312 → (Fin 128 → ZMod 2))
    (active : Fin 312 → Bool)
    (F : Matrix (Fin 312) (Fin 128) (ZMod 2))
    (maskInput : Meta → Fin 35 → (Fin 128 → ZMod 2))
    (meta₀ meta₁ : Meta) :
    rFirstCRTMaskView iv L0 active F maskInput meta₀ =
      rFirstCRTMaskView iv L0 active F maskInput meta₁ :=
  rFirstCRTMaskView_eq iv L0 active F maskInput meta₀ meta₁

/-- `CRTDecoupling` (`G8 → G8.5`) instantiation for degree-`32` `VOLE-ACT` (`C = FixedBytes 32`,
`Nullifier = FixedBytes 24`, `Context = FixedBytes 16`, `IV = FixedBytes 16`, `nMult = 312`,
`lam = 128`, `nMask = 35`). Concrete finite-query reduction lemma (`#7068`). -/
theorem voleAct_d32_crtDecouple_advantage_le {qTok : ℕ} [NeZero qTok]
    (setup : G85Setup Unit (FixedBytes 32) (FixedBytes 24) (FixedBytes 16) (FixedBytes 16)
      312 128 35 qTok) :
    (Game.advantage (g8Game setup) (g85Game setup) : ℝ) ≤
      (qTok : ℝ) *
        ((Experiment.advantage
          (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) false)
          (setup.Com.toScheme.hidingExperiment (badH5HidingReduction setup) true) : ℝ) +
          (Experiment.succProbability
            (setup.Com.toScheme.bindingExperiment (badH5BindingReduction setup)) : ℝ)) +
        g85IvCollisionProb setup :=
  crtDecouple_advantage_le setup

/-! ### Checked non-vacuity witness for reductions and raw-`nf` attack -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSys : PresentationSystem (VoleActSpendStmt Bool)
        (VoleActSpendWit (Bool × FixedBytes 45)) (VoleActSpendWit (Bool × FixedBytes 45)) :=
      ⟨fun stmt wit => ∃ aux, VoleActSpendCircuit rc sig stmt wit aux,
        fun _ wit => pure wit,
        fun stmt pf => checkActSpendRel (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
            (VoleActSpendWit (Bool × FixedBytes 45)))
          u64Max true id (voleActBlindCom π) (kp800ActTag4 π) sig stmt pf,
        fun _ => pure ⟨0, 0, 0, 0, false, 0, (false, 0), 0, 0, 0⟩⟩
    let hRel₁ := fun stmt wit => voleActSpendCircuit_iff
      (SpendProof := VoleActSpendWit (Bool × FixedBytes 45)) rc sig stmt wit
    let S := voleActScheme π sig spendSys hRel₁
    let chal₁ : FixedBytes 32 := 0
    let chal₂ : FixedBytes 32 := fun _ => 1
    Experiment.succProbability (ACT.chalBindExperiment S .pub
      (colludingReissueChalBindAdv (voleActConfig π sig spendSys hRel₁)
        id (0 : FixedBytes 16) chal₁ chal₂)) = 1 := by
  intro rc π sig spendSys hRel₁ S chal₁ chal₂
  let hRel₂ := fun stmt wit => (hRel₁ stmt wit).trans
    (voleActTagSig_spendRel_iff π sig stmt wit).symm
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend : spendSys.Complete := fun stmt wit hrel pf hpf => by
    simp only [spendSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkActSpendRel_eq_true_iff (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
      (VoleActSpendWit (Bool × FixedBytes 45))) _ _ _ _ _ _ _ _).mpr ((hRel₁ stmt pf).mp hrel)
  have hchalNe : chal₁ ≠ chal₂ := fun h =>
    absurd (congrFun h ⟨0, by decide⟩) (by decide : (0 : Byte) ≠ 1)
  have _ := voleActScheme_consExperiment_succProbability_le
    π sig spendSys hRel₂ .pub (fun _ pf => some pf) (fun _ _ => pure ())
  have _ := voleAct_chalBindNoReissue_succProbability_le
    π sig spendSys hSpend hRel₂ .pub (fun _ pf => some pf)
    (fun _ _ => pure ⟨⟨0, 0, 0, ⟨0, 0, 0, 0, false, 0, (false, 0), 0, 0, 0⟩⟩, 0, chal₁⟩)
    (fun _ _ => .pure _ 0) (fun _ _ => OracleComp.QueriesSatisfy.pure _)
  have _ := voleActScheme_unlinkExperiment_advantage_le
    π sig spendSys hRel₁ (pure false) (.pure false 0)
  exact voleAct_chalBind_rawNf_eq_one π sig hSig spendSys hSpend hRel₁ .pub (0 : FixedBytes 16)
    hchalNe

end Cslib.Crypto.AnonymousToken.VoleAct
