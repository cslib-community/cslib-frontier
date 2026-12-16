/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.HashAndSign
public import CslibFrontier.Crypto.Primitives.PRF.IdealPermModel
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBinding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.OMUF
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Unlinkability
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32.Scheme
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Collision
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Degree-32 `VOLE-IHAT`: Hash-and-Sign OMUF, IPM Bounds, and CRT Decoupling

Entry module for the concrete degree-`32` instantiation of Issuer-Hiding Anonymous Tokens
(`VOLE-IHAT`, [VOLEIHAT2026], [VoleMole2026]) over `Keccak-p[800, 12]` (`KP800`, [NISTFIPS202]).
Re-exports `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32.Scheme` (concrete scheme,
degree-`32` issue/redeem circuit equivalences, bounded-wire correctness, cap-boundary witness, and
nullifier determinism) and proves the direct `MintPresent.IHAT` protocol reductions (OMUF,
challenge binding, and unlinkability), the `IhatComInput` hash-and-sign OMUF bridge, finite-domain
PRF bridge, bidirectional `KP800` ideal-permutation bounds, numeric security cutoffs, and
`CRTDecoupling` instantiation.

## Scope

* **Concrete finite-query security reductions (`#7068`).** All security bounds in this module
  (`voleIhatScheme_omufExperiment_succProbability_le`,
  `voleIhatScheme_chalBindExperiment_succProbability_le`,
  `voleIhatScheme_unlinkExperiment_advantage_le`, `voleIhat_omuf_hashAndSign_le`, and
  `voleIhat_d32_crtDecouple_advantage_le`) are concrete, finite-query reductions over `ProbComp`
  and `ProbOracleComp`, parameterized by explicit straight-line extractors where needed; asymptotic
  PPT runtime certificates remain open under `#7068`.
* **Fixed-permutation protocol reductions vs. bidirectional IPM bounds (`#4987`).** Protocol-level
  OMUF holds for any fixed permutation `π : Equiv.Perm (FixedBytes 100)` (in particular
  `keccakP800Perm rc`), while the standalone bidirectional ideal-permutation bounds
  (`voleIhat_com_ipmCollision_le`, `voleIhat_com_ipmHiding_le`, `voleIhat_derive_ipmPreimage_le`,
  `voleIhat_derive_ipmPrf_le`) bound each `KP800` primitive separately under a uniform random
  permutation `π`. Joint composition of the ROM hash-and-sign `OV(256, 119, 45)` layer
  (`UOV.HashAndSign.detRomWorldEufCma_succProbability_le`) with bidirectional IPM primitives
  remains tracked under `#4987` and `#7068`.
* Concrete `KP800` IPM numeric security cutoffs (`voleIhat_ipm_numeric_cutoffs`) are also verified
  as an auxiliary check.

## Main definitions

* `voleIhatDummyMsg`: default dummy commitment message for `VOLE-IHAT` hiding reductions.
* `voleIhatComSig`, `voleIhatComSigSignHandler`, `voleIhatComSigFindForge`,
  `voleIhatComSigMultiForger`, `voleIhatComSigSingleForger`: `IhatComInput` hash-and-sign adapter,
  shared signing-oracle handler / forgery scan, and explicit multi-key/single-key OMUF forgers.
* `IhatDeriveFiniteArg`, `ihatDeriveEncode`, `toFiniteDeriveDist`: finite `18`-byte PRF domain
  adapter for `VOLE-IHAT` nullifier derivation.
* `ihatComPermSpec`: `PermCommitmentSpec` for `VOLE-IHAT` `Com` reusing `MintPresent.IhatComMsg`.

## Main results

* `voleIhatScheme_omufExperiment_succProbability_le`,
  `voleIhatScheme_chalBindExperiment_succProbability_le`,
  `voleIhatScheme_unlinkExperiment_advantage_le`: concrete multishow OMUF (with zero tag-collision
  term), challenge-binding, and unified malicious-Anchor unlinkability / issuer-hiding bounds.
* `voleIhatComSigSingleForger_queryBound`, `voleIhat_omuf_hashAndSign_le`: concrete multishow
  OMUF reduction (with zero tag-collision term) through `IhatComInput` hash-and-sign EUF-CMA,
  directly composable with `UOV.HashAndSign.detScheme`.
* `ihatDeriveEncode_injective2`, `voleIhat_prfAdvantage_eq_finite`: exact finite-domain PRF
  bridge for `u16`-capped `IhatDeriveArg` distinguishers.
* `voleIhat_com_ipmCollision_le`, `voleIhat_com_ipmHiding_le`, `voleIhat_derive_ipmPreimage_le`,
  `voleIhat_derive_ipmPrf_le`: symbolic bidirectional `KP800` IPM security bounds for `VOLE-IHAT`
  `Com` and `Derive`.
* `voleIhat_d32_crtDecouple_advantage_le`: `CRTDecoupling` (`G8 → G8.5`) instantiation at
  `nMult = 312`, `lam = 128`, `nMask = 35`.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [W. Beullens et al., *UOV*, v3.0, Appendix A][UOV2026].
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.AnonymousToken.VoleIhatD32

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.OracleComp (IsCostBounded)
open Cslib.RandomPermutation (PermOracleSpec)
open Cslib.Crypto.PRF
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.CRTDecoupling
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.Protocols.Commitment.IdealPerm

/-! ### Direct `MintPresent.IHAT` OMUF, challenge-binding, and unlinkability reductions -/

/-- Default dummy message for `VOLE-IHAT` hiding reductions. -/
@[expose] def voleIhatDummyMsg : MintPresent.IhatComMsg (FixedBytes 16) (FixedBytes 16) :=
  { nfKey := 0, ctxIss := 0 }

/-- Concrete `VOLE-IHAT` multishow OMUF reduction (4-term bound; tag-collision term eliminated to
`0` via `ihatTagCollisionExperiment_eq_zero_of_com_inj`): for any `N` honest Anchors (including
`N = 0` and duplicate `pks`), reduces unmodified `IHAT.omufExperiment` to single-key EUF-CMA on
`sig` (factor `N`), `voleIhatBlindCom π` binding, `issueSys` extraction, and `redeemSys`
extraction. Concrete finite-query reduction lemma (`#7068`). For raw trapdoor-preimage UOV,
use `voleIhat_omuf_hashAndSign_le` below. -/
theorem voleIhatScheme_omufExperiment_succProbability_le
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) (N : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) N) :
    let cfg := voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel
    Experiment.succProbability (IHAT.omufExperiment (commitProveIHAT cfg) N A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (sig.eufCmaExperiment (ihatOmufSingleKeyForger cfg N redExtract A)) +
      Experiment.succProbability
        ((voleIhatBlindCom π).toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder cfg N (0 : FixedBytes 16) issExtract redExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment issueSys issExtract
          (ihatOmufIssueExtractAdv cfg N A)) +
      Experiment.succProbability
        (multiExtractFailExperiment redeemSys redExtract
          (ihatOmufRedeemExtractAdv cfg N A)) := by
  intro cfg
  have hmain := commitProveIHAT_omufExperiment_succProbability_le
    cfg N (0 : FixedBytes 16) issExtract redExtract A
  have htag : Experiment.succProbability
      (ihatTagCollisionExperiment cfg (ihatOmufTagCollider cfg N redExtract A)) = 0 :=
    ihatTagCollisionExperiment_eq_zero_of_com_inj cfg rfl (fun _ _ _ _ h => h) _
  rw [htag, add_zero, show cfg.proofFreeIssue = false from rfl] at hmain
  simp only [Bool.false_eq_true, ↓reduceIte] at hmain
  exact hmain

/-- Concrete `VOLE-IHAT` redemption challenge binding (full `IHAT.chalBindExperiment`, including
colluding `.issue` queries and `List.Perm` Anchor-Set matching). Concrete finite-query reduction
lemma (`#7068`). -/
theorem voleIhatScheme_chalBindExperiment_succProbability_le
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRed : redeemSys.Complete) (hIssRel) (hRedRel) (N : ℕ)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) N)
    {Q : ℕ} (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    let cfg := voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel
    Experiment.succProbability (IHAT.chalBindExperiment (commitProveIHAT cfg) N A) ≤
      secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatChalBindZKDist cfg N A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist cfg N voleIhatDummyMsg Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist cfg N voleIhatDummyMsg Q A) true) +
      (Q : ℝ≥0) * prfAdvantage (ProbComp.uniform (FixedBytes 16)) cfg.deriveEval
        (ihatChalBindPrfDist cfg N voleIhatDummyMsg Q A) +
      Experiment.succProbability
        (simExtractFailExperiment redeemSys redExtract
          (ihatChalBindSimExtAdv cfg N voleIhatDummyMsg A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (deriveTargetPreimageExperiment cfg
          (ihatChalBindPreimageAdv cfg N voleIhatDummyMsg Q redExtract A)) :=
  commitProveIHAT_chalBindExperiment_succProbability_le
    (voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel) hRed N voleIhatDummyMsg
    redExtract A hQ

/-- Concrete `VOLE-IHAT` unlinkability and issuer-hiding (`IHAT.unlinkExperiment`):
`≤ 2 * Adv^{SO-ZK} + 2 * Q * Adv^{hide} + 2 * Q * Adv^{PRF}` (requires no `sig.Correct` or
completeness hypothesis). Concrete finite-query reduction lemma (`#7068`). -/
theorem voleIhatScheme_unlinkExperiment_advantage_le
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel)
    (A : IHAT.UnlinkAdversary (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)))
    {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    let cfg := voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel
    Experiment.advantage
        (IHAT.unlinkExperiment (commitProveIHAT cfg) A false)
        (IHAT.unlinkExperiment (commitProveIHAT cfg) A true) ≤
      2 * secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
            (ihatUnlinkZKDist cfg A) +
      2 * (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg voleIhatDummyMsg Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg voleIhatDummyMsg Q A) true) +
      2 * (Q : ℝ≥0) * prfAdvantage (ProbComp.uniform (FixedBytes 16)) cfg.deriveEval
        (ihatUnlinkPrfDist cfg voleIhatDummyMsg Q A) :=
  commitProveIHAT_unlinkExperiment_advantage_le
    (voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel) voleIhatDummyMsg A hQ

/-! ### Extracted `IhatComInput` hash-and-sign OMUF bridge -/

/-- `Com`-composed hash-and-sign `Signature.Scheme` on `IhatComInput` (matching `UOV.detScheme`
with `M := IhatComInput` when `kp800IhatComOfInput π` is modeled as a random oracle). -/
@[expose] def voleIhatComSig {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig) :
    Signature.Scheme PK SK IhatComInput Sig :=
  Signature.hashAndSignScheme (kp800IhatComOfInput π) rawSig

/-- Stateful issuance-query handler for `voleIhatComSigMultiForger`: verifies the issuance proof,
extracts the committed `IhatComInput` opening, and forwards valid queries to the multi-key
`IhatComInput` signing oracle while logging `(anchor, c)`. -/
@[expose] def voleIhatComSigSignHandler {PK SK Sig IssueProof RedeemProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (q : IHAT.OmufQuery
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1)) :
    StateT (List (Fin (n + 1) × FixedBytes 45))
      (ProbOracleComp (fun _ : Signature.MultiKeySignQuery (n + 1) IhatComInput => Sig))
      (Option Sig) := fun log =>
  if !issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof then pure (none, log)
  else match issExtract ⟨q.ctxIss, q.req.c⟩ q.req.proof with
    | none => pure (none, log)
    | some w =>
      let inp : IhatComInput := ⟨w.nfKey, q.ctxIss, w.r⟩
      if kp800IhatComOfInput π inp = q.req.c then do
        let s ← ProbOracleComp.query ⟨q.anchor, inp⟩
        return (some s, (q.anchor, q.req.c) :: log)
      else pure (none, log)

/-- Forgery-extraction scan for `voleIhatComSigMultiForger`: inspects output redemptions with
`redExtract` and returns an unsigned `IhatComInput` multi-key forgery when one exists. -/
@[expose] def voleIhatComSigFindForge {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (n : ℕ)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (pks : Fin (n + 1) → PK)
    (out : IHAT.OmufOutput (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)))
    (log : List (Fin (n + 1) × FixedBytes 45)) :
    Option (Signature.MultiKeyForgery (n + 1) IhatComInput Sig) :=
  out.redemptions.findSome? fun r =>
    let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
    if !redeemSys.verify stmt r.req.proof then none
    else match redExtract stmt r.req.proof with
      | none => none
      | some w =>
        match out.anchors[w.anchorIdx]? with
        | none => none
        | some pk =>
          let inp : IhatComInput := ⟨w.nfKey, out.ctxIss, w.r⟩
          let c := kp800IhatComOfInput π inp
          if rawSig.verify pk c w.sig then
            match (List.finRange (n + 1)).find? fun k => decide (pks k = pk ∧ (k, c) ∉ log) with
            | some k =>
              if (List.finRange (n + 1)).all fun k' =>
                  decide (pks k' = pk → (k', c) ∉ log) then
                some (Signature.MultiKeyForgery.mk k inp w.sig)
              else none
            | none => none
          else none

/-- Extracted multi-key hash-and-sign forger for `VOLE-IHAT`: on each verifying `.issue` query
`(anchor, ctxIss, ⟨c, pf⟩)`, runs `issExtract` to recover `inp = ⟨nfKey, ctxIss, r⟩` with
`kp800IhatComOfInput π inp = c` and queries the `IhatComInput` signing oracle at `⟨anchor, inp⟩`;
at the end, runs `redExtract` to output an unsigned `⟨k, inp*, s*⟩` without requiring `rawSig`
itself to be EUF-CMA on arbitrary `FixedBytes 45`. -/
@[expose] def voleIhatComSigMultiForger
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1)) :
    Signature.MultiKeyForger (n + 1) PK IhatComInput Sig :=
  fun pks => do
    let dummyInp : IhatComInput := ⟨0, 0, 0⟩
    let (out, log) ← (ProbOracleComp.simulateState
      (voleIhatComSigSignHandler (PK := PK) (SK := SK) (Sig := Sig)
        (RedeemProof := RedeemProof) π issueSys n issExtract) (A pks)).run []
    return (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out log).getD
      ⟨0, dummyInp, default⟩

/-- Single-key `IhatComInput` hash-and-sign forger for `VOLE-IHAT` (handles `N = 0` via dummy). -/
@[expose] def voleIhatComSigSingleForger
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (N : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) N) :
    Signature.Forger PK IhatComInput Sig :=
  match N with
  | 0 => fun _ => pure (⟨0, 0, 0⟩, default)
  | n + 1 =>
    Signature.singleKeyOfMultiKeyForger (voleIhatComSig π rawSig) n
      (voleIhatComSigMultiForger π rawSig issueSys redeemSys n issExtract redExtract A)

/-- `voleIhatComSigSingleForger` makes at most `Q` signing queries for any `Q`-query adversary. -/
theorem voleIhatComSigSingleForger_queryBound
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (N : ℕ) (issExtract) (redExtract)
    (A : IHAT.OmufAdversary (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) N)
    {Q : ℕ} (hQ : ∀ pks, (A pks).IsQueryBounded Q) (pk : PK) :
    (voleIhatComSigSingleForger π rawSig issueSys redeemSys N
      issExtract redExtract A pk).IsQueryBounded Q := by
  cases N with
  | zero => exact .pure _ Q
  | succ n =>
    refine Signature.singleKeyOfMultiKeyForger_queryBound (voleIhatComSig π rawSig) n _
      (fun pks => ?_) pk
    dsimp only [voleIhatComSigMultiForger]
    have hsim := ProbOracleComp.simulateState_isQueryBounded
      (voleIhatComSigSignHandler (PK := PK) (SK := SK) (Sig := Sig)
        (RedeemProof := RedeemProof) π issueSys n issExtract)
      (k := 1) (fun q log => by
        dsimp only [voleIhatComSigSignHandler]
        split_ifs
        · exact .pure _ 1
        · cases issExtract ⟨q.ctxIss, q.req.c⟩ q.req.proof with
          | none => exact .pure _ 1
          | some w =>
            dsimp only
            split_ifs
            · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
            · exact .pure _ 1) (hQ pks) []
    rw [Nat.one_mul] at hsim
    exact hsim.bind_pure

section HashAndSignOMUF

variable {PK SK Sig IssueProof RedeemProof : Type}

private def comSigExtractBad (π : Equiv.Perm (FixedBytes 100))
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (ctxIss : FixedBytes 16) (c : FixedBytes 45) (pf : IssueProof) : Bool :=
  match issExtract ⟨ctxIss, c⟩ pf with
  | none => true
  | some w => !decide (kp800IhatComOfInput π ⟨w.nfKey, ctxIss, w.r⟩ = c)

private noncomputable def comSigRealStep (RedeemProof : Type)
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (n : ℕ) (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (keys : Fin (n + 1) → PK × SK)
    (q : IHAT.OmufQuery
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (log : List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1))) :
    PMF (Option Sig ×
      (List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1)) ×
        Bool)) :=
  if !issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof then PMF.pure (none, (log, false))
  else
    let bad := comSigExtractBad π issExtract q.ctxIss q.req.c q.req.proof
    (rawSig.sign (keys q.anchor).2 q.req.c).eval.map fun s =>
      (some s, (⟨q.anchor, q.ctxIss, q.req.c, q.req.proof⟩ :: log, bad))

private noncomputable def comSigForgerStep (RedeemProof : Type)
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (n : ℕ) (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (keys : Fin (n + 1) → PK × SK)
    (q : IHAT.OmufQuery
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (log : List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1))) :
    PMF (Option Sig ×
      (List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1)) ×
        Bool)) :=
  if !issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof then PMF.pure (none, (log, false))
  else if comSigExtractBad π issExtract q.ctxIss q.req.c q.req.proof then
    PMF.pure (none, (log, true))
  else
    (rawSig.sign (keys q.anchor).2 q.req.c).eval.map fun s =>
      (some s, (⟨q.anchor, q.ctxIss, q.req.c, q.req.proof⟩ :: log, false))

private lemma comSig_identicalUntilBad (RedeemProof : Type)
    (π : Equiv.Perm (FixedBytes 100)) (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (keys : Fin (n + 1) → PK × SK) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
      (OracleComp.withBadFlag (comSigForgerStep RedeemProof π rawSig issueSys n issExtract keys))
      OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q log a log' => ?_
  dsimp only [comSigRealStep, comSigForgerStep]
  split_ifs with h1 h2
  · rfl
  · simp only [h2, PMF.map_apply, PMF.pure_apply, Prod.mk.injEq, Bool.false_eq_true, and_false,
      ↓reduceIte, tsum_zero]
  · simp only [h2]

private lemma comSigFindForge_some_valid [DecidableEq PK] (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (n : ℕ) (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    {pks : Fin (n + 1) → PK}
    {out : IHAT.OmufOutput (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof))}
    {log : List (Fin (n + 1) × FixedBytes 45)}
    {f : Signature.MultiKeyForgery (n + 1) IhatComInput Sig}
    (hf : voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out log = some f) :
    (voleIhatComSig π rawSig).verify (pks f.slot) f.msg f.sig = true ∧
      (f.slot, kp800IhatComOfInput π f.msg) ∉ log := by
  obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some hf
  dsimp only at hr
  split at hr
  · exact nomatch hr
  · split at hr
    · exact nomatch hr
    · split at hr
      · exact nomatch hr
      · split at hr
        · rename_i hsig
          split at hr
          · rename_i k hfind
            split at hr
            · cases Option.some.inj hr
              have hk := List.find?_some hfind
              simp only [decide_eq_true_eq] at hk
              exact ⟨hk.1.symm ▸ hsig, hk.2⟩
            · exact nomatch hr
          · exact nomatch hr
        · exact nomatch hr

private lemma comSig_noForge_of_findNone [DecidableEq PK] (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (n : ℕ) (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    {pks : Fin (n + 1) → PK}
    {out : IHAT.OmufOutput (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof))}
    {log : List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1))}
    {redWits : Fin out.redemptions.length → VoleIhatRedeemWit Sig}
    (hHonest : IHAT.allHonestAnchors pks out.anchors = true)
    (hFindNone : voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
      (log.map fun e => (e.anchor, e.c)) = none)
    (hVerAll : ∀ r ∈ out.redemptions, redeemSys.verify
      (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof = true)
    (hRedExt : ∀ j : Fin out.redemptions.length,
      redExtract (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
        out.redemptions[j].req.nf) out.redemptions[j].req.proof = some (redWits j))
    (hRedRel : ∀ j : Fin out.redemptions.length,
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
        (voleIhatBlindCom π) (fun c _ => c) rawSig
        (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
          out.redemptions[j].req.nf) (redWits j)) :
    ∀ j : Fin out.redemptions.length, ∃ a : Fin log.length,
      pks log[a].anchor = out.anchors[(redWits j).anchorIdx]'(hRedRel j).anchorIdx_lt ∧
      log[a].c = kp800IhatCom π ⟨(redWits j).nfKey, out.ctxIss⟩ (redWits j).r := by
  intro j
  have hlt : (redWits j).anchorIdx < out.anchors.length := (hRedRel j).anchorIdx_lt
  have hsig : rawSig.verify (out.anchors[(redWits j).anchorIdx]'hlt)
      (kp800IhatComOfInput π ⟨(redWits j).nfKey, out.ctxIss, (redWits j).r⟩)
      (redWits j).sig = true := (hRedRel j).sig_valid
  have hnone := List.findSome?_eq_none_iff.mp hFindNone out.redemptions[j]
    (List.getElem_mem j.isLt)
  have hv := hVerAll out.redemptions[j] (List.getElem_mem j.isLt)
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRedExt j,
    List.getElem?_eq_getElem hlt, hsig] at hnone
  have hmem : ∃ k' : Fin (n + 1), pks k' = out.anchors[(redWits j).anchorIdx]'hlt ∧
      (k', kp800IhatComOfInput π ⟨(redWits j).nfKey, out.ctxIss, (redWits j).r⟩) ∈
        log.map fun e => (e.anchor, e.c) := by
    cases hfk : (List.finRange (n + 1)).find? (fun k => decide (pks k =
        out.anchors[(redWits j).anchorIdx]'hlt ∧
        (k, kp800IhatComOfInput π ⟨(redWits j).nfKey, out.ctxIss, (redWits j).r⟩) ∉
          log.map fun e => (e.anchor, e.c))) with
    | none =>
      obtain ⟨k₀, hk₀m, hk₀⟩ := List.any_eq_true.mp (List.all_eq_true.mp hHonest
        (out.anchors[(redWits j).anchorIdx]'hlt) (List.getElem_mem _))
      have hnot := List.find?_eq_none.mp hfk k₀ hk₀m
      simp only [decide_eq_true_eq, not_and, not_not] at hnot hk₀
      exact ⟨k₀, hk₀, hnot hk₀⟩
    | some k =>
      simp only [hfk] at hnone
      split at hnone
      · exact nomatch hnone
      · rename_i hall
        simp only [List.all_eq_true, decide_eq_true_eq, not_forall, not_not] at hall
        obtain ⟨k', _, hpk', hin⟩ := hall
        exact ⟨k', hpk', hin⟩
  obtain ⟨k', hpk', hin⟩ := hmem
  obtain ⟨e, he, hpair⟩ := List.mem_map.mp hin
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨hanch, hc⟩ := Prod.mk.inj hpair
  exact ⟨⟨a, ha⟩, hanch ▸ hpk', hc⟩

private lemma comSig_extract_iss (π : Equiv.Perm (FixedBytes 100)) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    {log : List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1))}
    (hNoIss : log.any (fun e => comSigExtractBad π issExtract e.ctxIss e.c e.proof) = false)
    (a : Fin log.length) :
    ∃ iw, issExtract ⟨log[a].ctxIss, log[a].c⟩ log[a].proof = some iw ∧
      kp800IhatCom π ⟨iw.nfKey, log[a].ctxIss⟩ iw.r = log[a].c := by
  have hb := List.any_eq_false.mp hNoIss log[a] (List.getElem_mem a.isLt)
  cases he : issExtract ⟨log[a].ctxIss, log[a].c⟩ log[a].proof with
  | none => simp only [comSigExtractBad, he, not_true_eq_false] at hb
  | some iw =>
    simp only [comSigExtractBad, he, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hb
    exact ⟨iw, rfl, hb⟩

private lemma comSig_real_implies_forge [DecidableEq PK] (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    {pks : Fin (n + 1) → PK}
    {out : IHAT.OmufOutput (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof))}
    {log : List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1))}
    (hAcc : omufEvAcc (voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel)
      (pks, out, log) = true)
    (hNoIss : log.any (fun e => comSigExtractBad π issExtract e.ctxIss e.c e.proof) = false)
    (hNoRed : omufEvRed (voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel)
      redExtract (pks, out, log) = false)
    (hNoBind : omufEvBind (voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel)
      issExtract redExtract (pks, out, log) = false) :
    (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
      (log.map fun e => (e.anchor, e.c))).isSome = true := by
  by_contra hNone
  have hFindNone : voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
      (log.map fun e => (e.anchor, e.c)) = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr hNone))
  let cfg := voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel
  obtain ⟨hHonest, hNfs, hCap, hVerAll, hRedExt⟩ := omufAccept_unpack cfg redExtract hAcc hNoRed
  have hIssExt (a : Fin log.length) := comSig_extract_iss π n issExtract hNoIss a
  let redWits := fun j => Classical.choose (hRedExt j)
  let issWits := fun a => Classical.choose (hIssExt a)
  dsimp only [omufEvBind, omufOpenedMsgs, voleIhatConfig] at hNoBind
  simp only [Bool.false_eq_true, ↓reduceIte] at hNoBind
  have hBindAll := findBindingCollision_eq_none_iff.mp
    (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hNoBind))
  have hSub : ∀ x ∈ (List.ofFn fun a : Fin log.length =>
        (⟨⟨(issWits a).nfKey, log[a].ctxIss⟩, (issWits a).r⟩ :
          OpenedMsg (MintPresent.IhatComMsg (FixedBytes 16) (FixedBytes 16))
            (FixedBytes 16))) ++
      List.ofFn (fun j : Fin out.redemptions.length =>
        ⟨⟨(redWits j).nfKey, out.ctxIss⟩, (redWits j).r⟩),
      x ∈ (log.filterMap fun e =>
          (issExtract ⟨e.ctxIss, e.c⟩ e.proof).map fun iw => ⟨⟨iw.nfKey, e.ctxIss⟩, iw.r⟩) ++
        out.redemptions.filterMap fun r =>
          (redExtract (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf)
            r.req.proof).map fun w => ⟨⟨w.nfKey, out.ctxIss⟩, w.r⟩ := fun x hx =>
    (List.mem_append.mp hx).elim
      (fun hxi => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hxi
        exact List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨log[a], List.getElem_mem a.isLt,
            congrArg (Option.map _) (Classical.choose_spec (hIssExt a)).1⟩))
      (fun hxr => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxr
        exact List.mem_append_right _ (List.mem_filterMap.mpr
          ⟨out.redemptions[j], List.getElem_mem j.isLt,
            congrArg (Option.map _) (Classical.choose_spec (hRedExt j)).1⟩))
  exact Nat.not_lt.mpr (ihatOmuf_pigeonhole_le cfg pks log issWits out redWits hNfs
    (fun a => (Classical.choose_spec (hIssExt a)).2)
    (fun j => (hRedRel _ _).mp (Classical.choose_spec (hRedExt j)).2)
    (comSig_noForge_of_findNone π rawSig redeemSys n redExtract hHonest hFindNone hVerAll
      (fun j => (Classical.choose_spec (hRedExt j)).1)
      (fun j => (hRedRel _ _).mp (Classical.choose_spec (hRedExt j)).2))
    (fun _ _ h => by
      simp only [ihatTagDistinct, cfg, voleIhatConfig, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [h, ne_eq, not_true_eq_false, decide_false])
    (fun x hx y hy heq => hBindAll x (hSub x hx) y (hSub y hy) heq)) hCap

private noncomputable def comSigLogOracle (RedeemProof : Type)
    (π : Equiv.Perm (FixedBytes 100)) (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (keys : Fin (n + 1) → PK × SK)
    (q : IHAT.OmufQuery
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (log : List (Fin (n + 1) × FixedBytes 45)) :
    PMF (Option Sig × List (Fin (n + 1) × FixedBytes 45)) :=
  (((voleIhatComSigSignHandler (SK := SK) (RedeemProof := RedeemProof) π issueSys n issExtract
      q).run log).run fun sq => (voleIhatComSig π rawSig).sign (keys sq.slot).2 sq.msg).eval

private noncomputable def comSigJointOracle (RedeemProof : Type)
    (π : Equiv.Perm (FixedBytes 100)) (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (keys : Fin (n + 1) → PK × SK)
    (q : IHAT.OmufQuery
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (st : List (Fin (n + 1) × FixedBytes 45) ×
      List (Signature.MultiKeySignQuery (n + 1) IhatComInput × Sig)) :
    PMF (Option Sig × (List (Fin (n + 1) × FixedBytes 45) ×
      List (Signature.MultiKeySignQuery (n + 1) IhatComInput × Sig))) :=
  PMF.map (fun ((r, l), sl) => (r, l, sl)) (ProbOracleComp.runWith
    (fun sq sl => PMF.map (fun r => (r, sl ++ [(sq, r)]))
      ((voleIhatComSig π rawSig).sign (keys sq.slot).2 sq.msg).eval)
    ((voleIhatComSigSignHandler (SK := SK) (RedeemProof := RedeemProof) π issueSys n issExtract
      q).run st.1) st.2)

private lemma comSig_proj_forger (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (keys : Fin (n + 1) → PK × SK) :
    (ProbOracleComp.runWith
        (OracleComp.withBadFlag (comSigForgerStep RedeemProof π rawSig issueSys n issExtract keys))
        (A fun k => (keys k).1) ([], false)).map
      (fun (a, s) => (a, s.1.map fun e => (e.anchor, e.c))) =
    ProbOracleComp.runWith
      (comSigLogOracle RedeemProof π rawSig issueSys n issExtract keys)
      (A fun k => (keys k).1) [] :=
  ProbOracleComp.runWith_map_state
    (OracleComp.withBadFlag (comSigForgerStep RedeemProof π rawSig issueSys n issExtract keys))
    (comSigLogOracle RedeemProof π rawSig issueSys n issExtract keys)
    (fun p => p.1.map fun e => (e.anchor, e.c))
    (fun q ⟨log, b⟩ => by
      dsimp only [OracleComp.withBadFlag, comSigForgerStep, comSigLogOracle,
        StateT.run, voleIhatComSigSignHandler]
      cases hv : issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hopt : issExtract ⟨q.ctxIss, q.req.c⟩ q.req.proof with
        | none =>
          simp only [comSigExtractBad, hopt, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm,
            Prod.map, id_eq]
        | some w =>
          by_cases hc : kp800IhatComOfInput π ⟨w.nfKey, q.ctxIss, w.r⟩ = q.req.c
          · simp only [comSigExtractBad, hopt, hc, decide_true, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_query,
              ProbOracleComp.run_pure, voleIhatComSig, Signature.hashAndSignScheme, List.map_cons,
              pmf_norm, Prod.map, id_eq, PMF.map]
          · simp only [comSigExtractBad, hopt, hc, decide_false, Bool.not_false, ↓reduceIte,
              ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq])
    (A fun k => (keys k).1) ([], false)

private lemma comSig_proj_joint (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (keys : Fin (n + 1) → PK × SK) :
    (ProbOracleComp.runWith
        (comSigJointOracle RedeemProof π rawSig issueSys n issExtract keys)
        (A fun k => (keys k).1) ([], [])).map (fun (a, s) => (a, s.1)) =
    ProbOracleComp.runWith
      (comSigLogOracle RedeemProof π rawSig issueSys n issExtract keys)
      (A fun k => (keys k).1) [] :=
  ProbOracleComp.runWith_map_state
    (comSigJointOracle RedeemProof π rawSig issueSys n issExtract keys)
    (comSigLogOracle RedeemProof π rawSig issueSys n issExtract keys)
    Prod.fst (fun q ⟨log, sl⟩ => by
      dsimp only [comSigJointOracle, comSigLogOracle, StateT.run, voleIhatComSigSignHandler]
      cases hv : issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, ProbOracleComp.run_pure,
          pmf_norm]
      | true =>
        cases he : issExtract ⟨q.ctxIss, q.req.c⟩ q.req.proof with
        | none =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            ProbOracleComp.run_pure, pmf_norm]
        | some w =>
          by_cases hc : kp800IhatComOfInput π ⟨w.nfKey, q.ctxIss, w.r⟩ = q.req.c
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, ProbOracleComp.run_bind, ProbOracleComp.run_query,
              ProbOracleComp.run_pure, pmf_norm]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc,
              ProbOracleComp.runWith_pure, ProbOracleComp.run_pure, pmf_norm])
    (A fun k => (keys k).1) ([], [])

private lemma comSig_inv_joint (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (keys : Fin (n + 1) → PK × SK) :
    ∀ out st, (out, st) ∈ (ProbOracleComp.runWith
        (comSigJointOracle RedeemProof π rawSig issueSys n issExtract keys)
        (A fun k => (keys k).1) ([], [])).support →
      ∀ sq ∈ st.2.map Prod.fst, (sq.slot, kp800IhatComOfInput π sq.msg) ∈ st.1 :=
  ProbOracleComp.runWith_invariant
    (comSigJointOracle RedeemProof π rawSig issueSys n issExtract keys)
    (fun st => ∀ sq ∈ st.2.map Prod.fst, (sq.slot, kp800IhatComOfInput π sq.msg) ∈ st.1)
    (fun q ⟨log, sl⟩ hinv a ⟨log', sl'⟩ hstep => by
      dsimp only [comSigJointOracle, StateT.run, voleIhatComSigSignHandler] at hstep
      supp_cases hstep with ⟨⟨⟨r', l'⟩, sl''⟩, hinner, hEq⟩
      dsimp only at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      cases hv : issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof with
      | false =>
        simp only [hv, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure] at hinner
        supp_cases hinner
        exact hinv
      | true =>
        cases he : issExtract ⟨q.ctxIss, q.req.c⟩ q.req.proof with
        | none =>
          simp only [hv, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_pure] at hinner
          supp_cases hinner
          exact hinv
        | some w =>
          by_cases hc : kp800IhatComOfInput π ⟨w.nfKey, q.ctxIss, w.r⟩ = q.req.c
          · simp only [hv, he, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure] at hinner
            supp_cases hinner
            intro sq hsq
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton] at hsq
            rcases hsq with hsq | rfl
            · exact List.mem_cons_of_mem _ (hinv sq hsq)
            · simp only [hc, List.mem_cons, true_or]
          · simp only [hv, he, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_pure] at hinner
            supp_cases hinner
            exact hinv)
    (A fun k => (keys k).1) ([], []) (fun _ h => by
      simp only [List.map_nil, List.not_mem_nil] at h)

private lemma comSig_realRun_le_forger [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100)) (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (n : ℕ) (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (keys : Fin (n + 1) → PK × SK) :
    let pks : Fin (n + 1) → PK := fun k => (keys k).1
    let μR := ProbOracleComp.runWith
      (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
      (A pks) ([], false)
    (μR.map fun (out, log, b) => !b &&
      (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
        (log.map fun e => (e.anchor, e.c))).isSome) true ≤
    (((voleIhatComSigMultiForger π rawSig issueSys redeemSys n issExtract redExtract A pks).runLog
        fun q => (voleIhatComSig π rawSig).sign (keys q.slot).2 q.msg).eval.map fun (f, sl) =>
      (voleIhatComSig π rawSig).verify (keys f.slot).1 f.msg f.sig &&
        decide (⟨f.slot, f.msg⟩ ∉ sl.map Prod.fst)) true := by
  intro pks μR
  let μF := ProbOracleComp.runWith
    (OracleComp.withBadFlag (comSigForgerStep RedeemProof π rawSig issueSys n issExtract keys))
    (A pks) ([], false)
  have hIUB := comSig_identicalUntilBad RedeemProof π rawSig issueSys n issExtract keys
  have hGoodEq :
      (μR.map fun (out, log, b) => !b &&
        (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
          (log.map fun e => (e.anchor, e.c))).isSome) true =
      (μF.map fun (out, log, b) => !b &&
        (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
          (log.map fun e => (e.anchor, e.c))).isSome) true := by
    simp only [PMF.map_apply]
    refine tsum_congr fun ⟨out, log, b⟩ => ?_
    cases b with
    | true => simp only [Bool.not_true, Bool.false_and, Bool.true_eq_false, ↓reduceIte]
    | false => rw [hIUB.run_apply (A pks) ([], false) out (log, false) Bool.false_ne_true]
  rw [hGoodEq]
  have hStep1 :
      (μF.map fun (out, log, b) => !b &&
        (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out
          (log.map fun e => (e.anchor, e.c))).isSome) true ≤
      ((ProbOracleComp.runWith
          (comSigLogOracle RedeemProof π rawSig issueSys n issExtract keys)
          (A pks) []).map fun (out, log) =>
        (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out log).isSome) true := by
    rw [← comSig_proj_forger π rawSig issueSys n issExtract A keys, PMF.map_comp]
    refine Probability.PMF.map_true_mono μF fun ⟨out, log, b⟩ _ h =>
      (Bool.and_eq_true _ _ |>.mp h).2
  refine hStep1.trans ?_
  rw [← comSig_proj_joint π rawSig issueSys n issExtract A keys, PMF.map_comp]
  have hRHS :
      (((voleIhatComSigMultiForger π rawSig issueSys redeemSys n issExtract redExtract A pks).runLog
          fun q => (voleIhatComSig π rawSig).sign (keys q.slot).2 q.msg).eval.map fun (f, sl) =>
        (voleIhatComSig π rawSig).verify (keys f.slot).1 f.msg f.sig &&
          decide (Signature.MultiKeySignQuery.mk f.slot f.msg ∉ sl.map Prod.fst)) =
      (ProbOracleComp.runWith
          (comSigJointOracle RedeemProof π rawSig issueSys n issExtract keys)
          (A pks) ([], [])).map fun (out, log, sl) =>
        let f := (voleIhatComSigFindForge π rawSig redeemSys n redExtract pks out log).getD
          ⟨0, ⟨0, 0, 0⟩, default⟩
        (voleIhatComSig π rawSig).verify (keys f.slot).1 f.msg f.sig &&
          decide (Signature.MultiKeySignQuery.mk f.slot f.msg ∉ sl.map Prod.fst) := by
    simp only [voleIhatComSigMultiForger, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
      ProbOracleComp.runState_simulateState, ProbOracleComp.eval_runState, pmf_norm]
    rfl
  rw [hRHS]
  refine Probability.PMF.map_true_mono
    (ProbOracleComp.runWith (comSigJointOracle RedeemProof π rawSig issueSys n issExtract keys)
      (A pks) ([], [])) fun ⟨out, log, sl⟩ hmem hsome => ?_
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hver, hnotlog⟩ := comSigFindForge_some_valid π rawSig redeemSys n redExtract hf
  dsimp only [pks] at hver
  have hinv := comSig_inv_joint π rawSig issueSys n issExtract A keys out (log, sl) hmem
  dsimp only at hinv
  simp only [hf, Option.getD_some, hver, Bool.true_and, decide_eq_true_eq]
  exact fun hmemSl => hnotlog (hinv ⟨f.slot, f.msg⟩ hmemSl)

private lemma comSig_realRun_drop [DecidableEq PK] (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (keys : Fin (n + 1) → PK × SK) :
    let cfg := voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel
    (ProbOracleComp.runWith
        (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
        (A fun k => (keys k).1) ([], false)).map (fun (a, s) => (a, s.1)) =
      ProbOracleComp.runWith
        (fun q log => (((ihatOmufSignHandler cfg (n + 1) q).run log).run
          fun sq => cfg.mint.sig.sign (keys sq.slot).2 sq.msg).eval)
        (A fun k => (keys k).1) [] :=
  ProbOracleComp.runWith_map_state
    (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
    (fun q log => (((ihatOmufSignHandler
      (voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel) (n + 1) q).run log).run
      fun sq => rawSig.sign (keys sq.slot).2 sq.msg).eval)
    Prod.fst (fun q ⟨log, b⟩ => by
      dsimp only [OracleComp.withBadFlag, comSigRealStep, StateT.run, ihatOmufSignHandler,
        voleIhatConfig]
      cases issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_query, pmf_norm,
          Prod.map, id_eq, PMF.map])
    (A fun k => (keys k).1) ([], false)

private lemma comSig_realRun_inv (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1))
    (keys : Fin (n + 1) → PK × SK) :
    ∀ out st, (out, st) ∈ (ProbOracleComp.runWith
        (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
        (A fun k => (keys k).1) ([], false)).support →
      (∀ e ∈ st.1, issueSys.verify ⟨e.ctxIss, e.c⟩ e.proof = true) ∧
      st.2 = st.1.any fun e => comSigExtractBad π issExtract e.ctxIss e.c e.proof :=
  ProbOracleComp.runWith_invariant
    (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
    (fun st => (∀ e ∈ st.1, issueSys.verify ⟨e.ctxIss, e.c⟩ e.proof = true) ∧
      st.2 = st.1.any fun e => comSigExtractBad π issExtract e.ctxIss e.c e.proof)
    (fun q ⟨log, b⟩ ⟨hv, hb⟩ a ⟨log', b'⟩ hstep => by
      dsimp only [OracleComp.withBadFlag, comSigRealStep] at hstep hv hb
      supp_cases hstep with ⟨⟨a', log'', b''⟩, hinner, hEq⟩
      simp only [Prod.map, id_eq] at hEq
      rcases Prod.mk.inj hEq with ⟨_, hst⟩
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      cases hq : issueSys.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof with
      | false =>
        simp only [hq, Bool.not_false, true_and, not_true_eq_false, false_and, or_false] at hinner
        rcases Prod.mk.inj hinner with ⟨_, hst'⟩
        rcases Prod.mk.inj hst' with ⟨rfl, rfl⟩
        exact ⟨hv, by simpa only [Bool.or_false] using hb⟩
      | true =>
        simp only [hq, Bool.not_true, Bool.false_eq_true, false_and, not_false_eq_true, true_and,
          false_or] at hinner
        rcases hinner with ⟨s, _, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨_, hst'⟩
        rcases Prod.mk.inj hst' with ⟨rfl, rfl⟩
        exact ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hq) (hv e), by
          simp only [hb, List.any_cons, Bool.or_comm]⟩)
    (A fun k => (keys k).1) ([], false) ⟨fun _ h => (List.not_mem_nil h).elim, rfl⟩

private lemma comSig_eval_transcript [DecidableEq PK] (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1)) :
    let cfg := voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel
    (runIhatOmufTranscript cfg (n + 1) A).eval =
      (ProbComp.eval (OracleComp.replicateFin (n + 1) rawSig.keyGen)).bind fun keys =>
        (ProbOracleComp.runWith
          (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
          (A fun k => (keys k).1) ([], false)).map fun (out, log, _) =>
            (fun k => (keys k).1, out, log) := by
  intro cfg
  simp only [runIhatOmufTranscript, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  rw [← comSig_realRun_drop π rawSig issueSys redeemSys hIssRel hRedRel n issExtract A keys,
    PMF.bind_map]
  rfl

private lemma comSig_eval_iss_true [DecidableEq PK] (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) (n : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1)) :
    let cfg := voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel
    (multiExtractFailExperiment issueSys issExtract (ihatOmufIssueExtractAdv cfg (n + 1) A)).eval
        true =
      ((ProbComp.eval (OracleComp.replicateFin (n + 1) rawSig.keyGen)).bind fun keys =>
        (ProbOracleComp.runWith
          (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
          (A fun k => (keys k).1) ([], false)).map fun (_, _, b) => b) true := by
  intro cfg
  have h : (multiExtractFailExperiment issueSys issExtract
      (ihatOmufIssueExtractAdv cfg (n + 1) A)).eval true =
      ((runIhatOmufTranscript cfg (n + 1) A).eval.map (omufEvIss cfg issExtract)) true :=
    eval_issExtractAdv_true_eq cfg (n + 1) issExtract A
  rw [h, comSig_eval_transcript π rawSig issueSys redeemSys hIssRel hRedRel n issExtract A,
    PMF.map_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun keys => ?_))
  rw [PMF.map_comp]
  refine PMF.ext fun b => ?_
  simp only [PMF.map_apply]
  refine tsum_congr fun ⟨out, log, fl⟩ => ?_
  by_cases h0 : ProbOracleComp.runWith
      (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
      (A fun k => (keys k).1) ([], false) (out, log, fl) = 0
  · simp only [h0, ite_self]
  · obtain ⟨hLogV, hfl⟩ := comSig_realRun_inv π rawSig issueSys n issExtract A keys out (log, fl) h0
    dsimp only [Function.comp_apply, omufEvIss, cfg, voleIhatConfig] at hLogV hfl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hEq : omufListExtractFail issueSys issExtract
        (log.map fun e => (⟨e.ctxIss, e.c⟩, e.proof)) = fl := by
      rw [hfl, omufListExtractFail, List.any_map, Bool.eq_iff_iff, List.any_eq_true,
        List.any_eq_true]
      refine exists_congr fun e => and_congr_right fun he => ?_
      have hv := hLogV e he
      cases hex : issExtract ⟨e.ctxIss, e.c⟩ e.proof with
      | none => simp only [Function.comp_apply, comSigExtractBad, hv, hex, Bool.and_true]
      | some w =>
        simp only [Function.comp_apply, comSigExtractBad, hv, hex, Bool.true_and,
          Bool.not_eq_true', decide_eq_false_iff_not]
        exact not_congr ((hIssRel ⟨e.ctxIss, e.c⟩ w).trans (by
          simp only [IhatIssueRel, voleIhatBlindCom, kp800IhatCom, Bool.false_eq_true, ↓reduceIte]))
    by_cases hbf : b = fl
    · simp only [hEq, hbf, ↓reduceIte]
    · simp only [hEq, hbf, ↓reduceIte]

private lemma comSig_eval_forge [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100)) (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (n : ℕ) (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) (n + 1)) :
    (Signature.multiKeyEufCmaExperiment (voleIhatComSig π rawSig) (n + 1)
      (voleIhatComSigMultiForger π rawSig issueSys redeemSys n
        issExtract redExtract A)).eval =
      (ProbComp.eval (OracleComp.replicateFin (n + 1) rawSig.keyGen)).bind fun keys =>
        ((voleIhatComSigMultiForger π rawSig issueSys redeemSys n issExtract redExtract A
          fun k => (keys k).1).runLog fun q =>
            (voleIhatComSig π rawSig).sign (keys q.slot).2 q.msg).eval.map fun (f, sl) =>
          (voleIhatComSig π rawSig).verify (keys f.slot).1 f.msg f.sig &&
            decide (⟨f.slot, f.msg⟩ ∉ sl.map Prod.fst) := by
  simp only [Signature.multiKeyEufCmaExperiment, pmf_norm]
  rfl

end HashAndSignOMUF

/-- Concrete `VOLE-IHAT` multishow OMUF reduced to `IhatComInput` hash-and-sign EUF-CMA (directly
composable with `UOV.HashAndSign.detScheme` and
`UOV.HashAndSign.detRomWorldEufCma_succProbability_le` at `M = IhatComInput`, avoiding raw-UOV
zero-query forgeries). Concrete finite-query reduction lemma (`#7068`). -/
theorem voleIhat_omuf_hashAndSign_le
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (rawSig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) (N : ℕ)
    (issExtract : VoleIhatIssueStmt → IssueProof → Option VoleIhatIssueWit)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) N) :
    let cfg := voleIhatConfig π rawSig issueSys redeemSys hIssRel hRedRel
    Experiment.succProbability (IHAT.omufExperiment (commitProveIHAT cfg) N A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        ((voleIhatComSig π rawSig).eufCmaExperiment
          (voleIhatComSigSingleForger π rawSig issueSys redeemSys N
            issExtract redExtract A)) +
      Experiment.succProbability
        ((voleIhatBlindCom π).toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder cfg N (0 : FixedBytes 16) issExtract redExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment issueSys issExtract
          (ihatOmufIssueExtractAdv cfg N A)) +
      Experiment.succProbability
        (multiExtractFailExperiment redeemSys redExtract
          (ihatOmufRedeemExtractAdv cfg N A)) := by
  intro cfg
  cases N with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul] using
      voleIhatScheme_omufExperiment_succProbability_le π rawSig issueSys redeemSys
        hIssRel hRedRel 0 issExtract redExtract A
  | succ n =>
    let S := voleIhatComSig π rawSig
    let M := voleIhatComSigMultiForger π rawSig issueSys redeemSys n issExtract redExtract A
    refine le_trans (b := Experiment.succProbability
        (Signature.multiKeyEufCmaExperiment S (n + 1) M) + _ + _ + _) ?_
      (add_le_add (add_le_add (add_le_add
        (Signature.multiKeyEufCma_succProbability_le S n M) le_rfl) le_rfl) le_rfl)
    rw [← ENNReal.coe_le_coe]
    simp only [ENNReal.coe_add, Experiment.succProbability, Game.succProbability,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    rw [eval_omufExperiment_eq_map_transcript cfg (n + 1) A,
      show ((voleIhatBlindCom π).toCommitmentScheme.bindingExperiment _).eval = _ from
        eval_comBinder_eq_map_transcript cfg (n + 1) (0 : FixedBytes 16) issExtract redExtract A,
      show (multiExtractFailExperiment redeemSys redExtract _).eval = _ from
        eval_redExtractAdv_eq_map_transcript cfg (n + 1) redExtract A,
      comSig_eval_transcript π rawSig issueSys redeemSys hIssRel hRedRel n issExtract A,
      comSig_eval_forge π rawSig issueSys redeemSys n issExtract redExtract A,
      comSig_eval_iss_true π rawSig issueSys redeemSys hIssRel hRedRel n issExtract A]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply]
    rw [← tsum_add, ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun keys => ?_
    rw [← mul_add, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    let μR := ProbOracleComp.runWith
      (OracleComp.withBadFlag (comSigRealStep RedeemProof π rawSig issueSys n issExtract keys))
      (A fun k => (keys k).1) ([], false)
    let evs : Fin 4 →
        IHAT.OmufOutput (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) ×
        List (IhatIssueRecord (voleIhatCarriers PK SK Sig IssueProof RedeemProof) (n + 1)) × Bool →
        Bool :=
      ![fun (out, log, b) => !b && (voleIhatComSigFindForge π rawSig redeemSys n redExtract
          (fun k => (keys k).1) out (log.map fun e => (e.anchor, e.c))).isSome,
        fun (out, log, _) => omufEvBind cfg issExtract redExtract (fun k => (keys k).1, out, log),
        fun (_, _, b) => b,
        fun (out, log, _) => omufEvRed cfg redExtract (fun k => (keys k).1, out, log)]
    have hU := Probability.PMF.map_true_le_sum μR Finset.univ
      (E := fun (out, log, _) => omufEvAcc cfg (fun k => (keys k).1, out, log)) (F := evs)
      fun ⟨out, log, b⟩ hmem hacc => by
        by_contra hnot
        have hf (i : Fin 4) : evs i (out, log, b) = false :=
          Bool.eq_false_iff.mpr fun ht => hnot ⟨i, Finset.mem_univ i, ht⟩
        have hbEq := (comSig_realRun_inv π rawSig issueSys n issExtract A keys out (log, b) hmem).2
        have hbF : b = false := hf 2
        have hForge := comSig_real_implies_forge π rawSig issueSys redeemSys hIssRel hRedRel n
          issExtract redExtract hacc (hbEq.symm.trans hbF) (hf 3) (hf 1)
        simpa only [evs, Matrix.cons_val_zero, hbF, Bool.not_false, Bool.true_and, hForge,
          Bool.true_eq_false] using hf 0
    simp only [Fin.sum_univ_four, evs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hU
    exact hU.trans (add_le_add (add_le_add (add_le_add
      (comSig_realRun_le_forger π rawSig issueSys redeemSys n issExtract redExtract A keys)
      le_rfl) le_rfl) le_rfl)

/-! ### Finite-domain PRF bridge and concrete `KP800` bidirectional IPM bounds -/

/-- Finite `18`-byte PRF input `(ctx_red, show_index_le2)` for `VOLE-IHAT` `Derive`, enabling
`Function.Injective2 ihatDeriveEncode` as required by `Cslib.Crypto.PRF.permPrf_advantage_le`. -/
structure IhatDeriveFiniteArg where
  /-- `16`-byte redemption context. -/
  ctxRed : FixedBytes 16
  /-- `2`-byte little-endian show index (`u16`). -/
  showIndex : FixedBytes 2
  deriving DecidableEq

/-- Two-argument `KP800` encoder
`(nfKey, arg) ↦ ihatDeriveState ⟨nfKey, arg.ctxRed, arg.showIndex⟩`. -/
@[expose] def ihatDeriveEncode (nfKey : FixedBytes 16) (arg : IhatDeriveFiniteArg) :
    FixedBytes 100 :=
  ihatDeriveState ⟨nfKey, arg.ctxRed, arg.showIndex⟩

/-- `ihatDeriveEncode` is jointly injective in `(nfKey, arg)`. -/
theorem ihatDeriveEncode_injective2 : Function.Injective2 ihatDeriveEncode := by
  rintro k₁ k₂ ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := IhatDeriveInput.mk.inj (ihatDeriveState_injective h)
  exact ⟨rfl, rfl⟩

/-- Push an `ℕ`-indexed `IhatDeriveArg` PRF distinguisher down to the finite `IhatDeriveFiniteArg`
domain by encoding `showIndex` with `natToFixedBytesLE 2`. -/
@[expose] def toFiniteDeriveDist
    (D : ProbOracleComp (fun _ : IhatDeriveArg (FixedBytes 16) => FixedBytes 24) Bool) :
    ProbOracleComp (fun _ : IhatDeriveFiniteArg => FixedBytes 24) Bool :=
  ProbOracleComp.simulate
    (fun arg => ProbOracleComp.query ⟨arg.ctxRed, natToFixedBytesLE 2 arg.showIndex⟩) D

private def encodeDeriveArg (arg : IhatDeriveArg (FixedBytes 16)) : IhatDeriveFiniteArg :=
  ⟨arg.ctxRed, natToFixedBytesLE 2 arg.showIndex⟩

private lemma encodeDeriveArg_inj {a₁ a₂ : IhatDeriveArg (FixedBytes 16)}
    (h₁ : a₁.showIndex < ihatMaxShows) (h₂ : a₂.showIndex < ihatMaxShows)
    (heq : encodeDeriveArg a₁ = encodeDeriveArg a₂) : a₁ = a₂ := by
  rcases a₁ with ⟨c₁, i₁⟩
  rcases a₂ with ⟨c₂, i₂⟩
  dsimp only [ihatMaxShows] at h₁ h₂
  simp only [encodeDeriveArg, IhatDeriveFiniteArg.mk.injEq] at heq
  have hidx := natToFixedBytesLE_injOn 2 (Set.mem_Iio.mpr (by omega))
    (Set.mem_Iio.mpr (by omega)) heq.2
  exact congrArg₂ IhatDeriveArg.mk heq.1 hidx

private lemma lookup_map_encodeDeriveArg
    (s : List (IhatDeriveArg (FixedBytes 16) × FixedBytes 24))
    (hs : ∀ p ∈ s, p.1.showIndex < ihatMaxShows)
    {arg : IhatDeriveArg (FixedBytes 16)} (harg : arg.showIndex < ihatMaxShows) :
    (s.map fun p => (encodeDeriveArg p.1, p.2)).lookup (encodeDeriveArg arg) = s.lookup arg := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hhd : k.showIndex < ihatMaxShows := hs (k, v) List.mem_cons_self
    have htl : ∀ p ∈ tl, p.1.showIndex < ihatMaxShows :=
      fun p hp => hs p (List.mem_cons_of_mem (k, v) hp)
    simp only [List.map_cons, List.lookup_cons]
    by_cases heq : arg = k
    · subst heq
      simp only [beq_self_eq_true]
    · have hne : encodeDeriveArg arg ≠ encodeDeriveArg k :=
        fun h => heq (encodeDeriveArg_inj harg hhd h)
      rw [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hne]
      exact ih htl

private lemma eval_memoize_toFiniteDeriveDist
    (D : ProbOracleComp (fun _ : IhatDeriveArg (FixedBytes 16) => FixedBytes 24) Bool)
    (hCap : D.QueriesSatisfy fun arg => arg.showIndex < ihatMaxShows)
    (s : List (IhatDeriveArg (FixedBytes 16) × FixedBytes 24))
    (hs : ∀ p ∈ s, p.1.showIndex < ihatMaxShows) :
    ((D.runState (memoize fun _ => ProbComp.uniform (FixedBytes 24))).run s).eval.map Prod.fst =
      (((toFiniteDeriveDist D).runState (memoize fun _ => ProbComp.uniform (FixedBytes 24))).run
        (s.map fun p => (encodeDeriveArg p.1, p.2))).eval.map Prod.fst := by
  induction D generalizing s with
  | pure a =>
    change (((pure a : ProbOracleComp (fun _ : IhatDeriveArg (FixedBytes 16) => FixedBytes 24)
        Bool).runState _).run s).eval.map Prod.fst =
      (((toFiniteDeriveDist (pure a)).runState _).run _).eval.map Prod.fst
    simp only [toFiniteDeriveDist, ProbOracleComp.simulate_pure, ProbOracleComp.runState_pure,
      StateT.run_pure, pmf_norm]
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hCap
    cases q with
    | inl n =>
      change (((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).runState _).run s).eval.map
          Prod.fst =
        (((toFiniteDeriveDist (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)).runState
          _).run _).eval.map Prod.fst
      simp only [toFiniteDeriveDist, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
        StateT.run_lift, pmf_norm]
      refine congrArg (ProbComp.unifFin n).eval.bind (funext fun r => ?_)
      exact ih r (hcont r) s hs
    | inr arg =>
      change (((ProbOracleComp.query (spec := fun _ : IhatDeriveArg (FixedBytes 16) =>
          FixedBytes 24) arg >>= cont).runState _).run s).eval.map Prod.fst =
        (((toFiniteDeriveDist (ProbOracleComp.query
          (spec := fun _ : IhatDeriveArg (FixedBytes 16) => FixedBytes 24) arg >>= cont)).runState
          _).run _).eval.map Prod.fst
      simp only [toFiniteDeriveDist, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
      simp only [StateT.run, memoize, pmf_norm]
      rw [show (⟨arg.ctxRed, natToFixedBytesLE 2 arg.showIndex⟩ : IhatDeriveFiniteArg) =
          encodeDeriveArg arg from rfl, lookup_map_encodeDeriveArg s hs hq]
      cases hlu : s.lookup arg with
      | some v =>
        simp only [pmf_norm]
        exact ih v (hcont v) s hs
      | none =>
        simp only [pmf_norm]
        refine congrArg (ProbComp.uniform (FixedBytes 24)).eval.bind (funext fun v => ?_)
        have hcons : ∀ p ∈ (arg, v) :: s, p.1.showIndex < ihatMaxShows :=
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hq) (hs p)
        simpa only [toFiniteDeriveDist, StateT.run, List.map_cons] using
          ih v (hcont v) ((arg, v) :: s) hcons

/-- Exact finite-domain PRF bridge: because `natToFixedBytesLE 2` is injective on `< 2^16`, any
distinguisher satisfying `QueriesSatisfy (·.showIndex < 65535)` (certified by
`ihatChalBindPrfDist_queriesSatisfy` and `ihatUnlinkPrfDist_queriesSatisfy`) has identical
`prfAdvantage` on `IhatDeriveArg` and on the finite `IhatDeriveFiniteArg` domain. -/
theorem voleIhat_prfAdvantage_eq_finite (π : Equiv.Perm (FixedBytes 100))
    (D : ProbOracleComp (fun _ : IhatDeriveArg (FixedBytes 16) => FixedBytes 24) Bool)
    (hCap : D.QueriesSatisfy fun arg => arg.showIndex < ihatMaxShows) :
    prfAdvantage (ProbComp.uniform (FixedBytes 16))
        (fun k arg => kp800IhatDerive π k arg.ctxRed arg.showIndex) D =
      prfAdvantage (ProbComp.uniform (FixedBytes 16))
        (fun k arg => kp800IhatDeriveBytes π k arg.ctxRed arg.showIndex)
        (toFiniteDeriveDist D) := by
  have hreal : (prfExperiment (ProbComp.uniform (FixedBytes 16))
      (fun k arg => kp800IhatDerive π k arg.ctxRed arg.showIndex) D false).eval =
    (prfExperiment (ProbComp.uniform (FixedBytes 16))
      (fun k arg => kp800IhatDeriveBytes π k arg.ctxRed arg.showIndex)
      (toFiniteDeriveDist D) false).eval := by
    simp only [prfExperiment, Bool.false_eq_true, ↓reduceIte, toFiniteDeriveDist,
      ProbOracleComp.run_simulate, ProbOracleComp.run_query, kp800IhatDerive]
  have hideal : (prfExperiment (ProbComp.uniform (FixedBytes 16))
      (fun k arg => kp800IhatDerive π k arg.ctxRed arg.showIndex) D true).eval =
    (prfExperiment (ProbComp.uniform (FixedBytes 16))
      (fun k arg => kp800IhatDeriveBytes π k arg.ctxRed arg.showIndex)
      (toFiniteDeriveDist D) true).eval := by
    simpa only [prfExperiment, ↓reduceIte, ProbComp.eval_map, List.map_nil] using
      eval_memoize_toFiniteDeriveDist D hCap [] (fun _ h => nomatch h)
  simp only [prfAdvantage, Experiment.advantage, hreal, hideal]

private lemma card_fixedBytes (n m : ℕ) (h : 8 * n = m) : Fintype.card (FixedBytes n) = 2 ^ m := by
  rw [FixedBytes.card, h]

/-- Symbolic bidirectional IPM collision bound for `VOLE-IHAT` `Com`
(`|State| = 2^800, |Tail| = 2^440, |Valid| = 2^384`). -/
theorem voleIhat_com_ipmCollision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability (permCollisionGame uovTargetOutputEquiv ihatComValidSet A) : ℝ≥0∞) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 440 + Q_inv * 2 ^ 384 : ℕ) : ℝ≥0∞) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permCollision_succProbability_le uovTargetOutputEquiv ihatComValidSet A hFwd hInv
  rwa [card_fixedBytes 55 440 rfl, card_fixedBytes 100 800 rfl, card_ihatComValidSet] at h

/-- `PermCommitmentSpec` for `VOLE-IHAT` `Com` (`45`-byte UOV target, `55`-byte tail),
reusing `MintPresent.IhatComMsg`. -/
@[expose] def ihatComPermSpec :
    PermCommitmentSpec (MintPresent.IhatComMsg (FixedBytes 16) (FixedBytes 16))
      (FixedBytes 16) (FixedBytes 45) (FixedBytes 55) (FixedBytes 100) where
  stateEquiv := uovTargetOutputEquiv
  encode m r := ihatComState ⟨m.nfKey, m.ctxIss, r⟩
  encode_inj _ _ _ h := congrArg IhatComInput.r (ihatComState_injective h)

/-- Symbolic bidirectional IPM hiding bound for `VOLE-IHAT` `Com`
(`|Open| = 2^128, |Tail| = 2^440`). -/
theorem voleIhat_com_ipmHiding_le (m₀ m₁ : MintPresent.IhatComMsg (FixedBytes 16) (FixedBytes 16))
    (A : FixedBytes 45 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool) {Q : ℕ}
    (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld ihatComPermSpec m₀ A)
        (permComHidingWorld ihatComPermSpec m₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 : ℝ≥0) ^ 128)⁻¹ + ((2 : ℝ≥0) ^ 440)⁻¹) := by
  have h := permComHiding_advantage_le ihatComPermSpec m₀ m₁ A hQ
  simpa only [card_fixedBytes 16 128 rfl, card_fixedBytes 55 440 rfl, Nat.cast_pow, Nat.cast_ofNat]
    using h

/-- Symbolic bidirectional IPM target-preimage bound for `VOLE-IHAT` `Derive`
(`|State| = 2^800, |Tail| = 2^608, |Valid| = 2^272`). -/
theorem voleIhat_derive_ipmPreimage_le (nfStar : FixedBytes 24)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability
        (permComTargetPreimageGame ihatDeriveOutputEquiv ihatDeriveValidSet nfStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * (2 ^ 608 : ℝ≥0∞) + (Q_inv : ℝ≥0∞) * (2 ^ 272 : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permComTargetPreimage_succProbability_le
    ihatDeriveOutputEquiv ihatDeriveValidSet nfStar A hFwd hInv
  simpa only [card_fixedBytes 76 608 rfl, card_fixedBytes 100 800 rfl, card_ihatDeriveValidSet,
    Nat.cast_pow, Nat.cast_ofNat] using h

/-- Sharp symbolic bidirectional IPM keyed-PRF bound for `VOLE-IHAT` `Derive` (direct
specialization of `Cslib.Crypto.PRF.permPrf_advantage_le` with `|State| = 2^800, |Key| = 2^128,
|Tail| = 2^608`, with zero `Q_eval^2 / |Key|` birthday loss). -/
theorem voleIhat_derive_ipmPrf_le
    (A : ProbOracleComp
      (PermPrfOracleSpec IhatDeriveFiniteArg (FixedBytes 24) (FixedBytes 100)) Bool)
    {Q_eval Q_perm : ℕ}
    (hEval : IsCostBounded
      (Sum.elim (fun _ => 0) (permPrfEvalCost IhatDeriveFiniteArg (FixedBytes 100))) A Q_eval)
    (hPerm : IsCostBounded
      (Sum.elim (fun _ => 0) (permPrfPermCost IhatDeriveFiniteArg (FixedBytes 100))) A Q_perm) :
    Game.advantage
        (permPrfRealGame ihatDeriveOutputEquiv ihatDeriveEncode A)
        (permPrfIdealGame A) ≤
      (((Q_eval + Q_perm).choose 2 + Q_perm.choose 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 800)⁻¹ +
      (Q_perm : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ +
      ((Q_eval * Q_perm : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 608)⁻¹ := by
  have h := permPrf_advantage_le ihatDeriveOutputEquiv ihatDeriveEncode_injective2 A hEval hPerm
  simpa only [card_fixedBytes 100 800 rfl, card_fixedBytes 16 128 rfl, card_fixedBytes 76 608 rfl,
    Nat.cast_pow, Nat.cast_ofNat] using h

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

private lemma two_pow_add_le {a b : ℕ} (h : a ≤ b) : 2 ^ a + 2 ^ b ≤ 2 ^ (b + 1) := by
  have hdup : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
    rw [pow_succ, mul_two]
  exact hdup ▸ Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) _

private lemma two_pow_128_add_le_130 {c : ℕ} (hc : c ≤ 2) : 2 ^ 128 + 2 ^ 128 + c ≤ 2 ^ 130 := by
  have h128 : c ≤ 2 ^ 128 :=
    le_trans hc (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 1 ≤ 128))
  calc 2 ^ 128 + 2 ^ 128 + c ≤ 2 ^ 128 + 2 ^ 128 + 2 ^ 128 := Nat.add_le_add_left h128 _
    _ ≤ 4 * 2 ^ 128 := by
      set p := 2 ^ 128
      omega
    _ = 2 ^ 130 := by
      rw [show 130 = 2 + 128 from rfl, pow_add]
      rfl

/-- Concrete numeric `VOLE-IHAT` `KP800` IPM security cutoffs:
* `Com` collision at `Q_fwd = Q_inv = 2^128`: `< 2^{-104}`
* `Com` static hiding at `Q = 2^120`: `< 2^{-6}`
* `Derive` target preimage at `Q_fwd = Q_inv = 2^128`: `< 2^{-63}`
* `Derive` keyed-PRF at `Q_eval = 2^64, Q_perm = 2^120`: `< 2^{-7}` -/
theorem voleIhat_ipm_numeric_cutoffs :
    (((2 ^ 128 + 2).choose 2 * 2 ^ 440 + 2 ^ 128 * 2 ^ 384 : ℕ) : ℝ≥0∞) *
        ((2 ^ 800 - (2 ^ 128 + 2 ^ 128 + 2) : ℕ) : ℝ≥0∞)⁻¹ < ((2 : ℝ≥0∞) ^ 104)⁻¹ ∧
    (2 : ℝ≥0) * ((2 : ℝ≥0) ^ 120) * (((2 : ℝ≥0) ^ 128)⁻¹ + ((2 : ℝ≥0) ^ 440)⁻¹) <
        ((2 : ℝ≥0) ^ 6)⁻¹ ∧
    (((2 ^ 128 + 1 : ℕ) : ℝ≥0∞) * (2 ^ 608 : ℝ≥0∞) +
        ((2 ^ 128 : ℕ) : ℝ≥0∞) * (2 ^ 272 : ℝ≥0∞)) *
        ((2 ^ 800 - (2 ^ 128 + 2 ^ 128 + 1) : ℕ) : ℝ≥0∞)⁻¹ < ((2 : ℝ≥0∞) ^ 63)⁻¹ ∧
    (((2 ^ 64 + 2 ^ 120).choose 2 + (2 ^ 120).choose 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 800)⁻¹ +
        ((2 : ℝ≥0) ^ 120) * ((2 : ℝ≥0) ^ 128)⁻¹ +
        ((2 ^ 64 * 2 ^ 120 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 608)⁻¹ < ((2 : ℝ≥0) ^ 7)⁻¹ := by
  have h800 : 2 ^ 799 + 2 ^ 798 + 2 ^ 797 + 2 ^ 797 = 2 ^ 800 := by
    rw [show 800 = 3 + 797 from rfl, show 799 = 2 + 797 from rfl,
      show 798 = 1 + 797 from rfl, pow_add, pow_add, pow_add]
    generalize 2 ^ 797 = p
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ennreal_frac_lt_inv_two_pow ?_
    have hch : (2 ^ 128 + 2).choose 2 ≤ 2 ^ 255 + 2 ^ 254 := by
      have hm : 2 ^ 128 + 2 ≤ 9 * 2 ^ 125 := by
        have h2 : 2 ≤ 2 ^ 125 := pow_le_pow_right₀ (a := 2) (by decide) (by decide : 1 ≤ 125)
        rw [show 128 = 3 + 125 from rfl, pow_add]
        omega
      refine Nat.choose_two_right _ ▸ Nat.div_le_of_le_mul
        ((Nat.mul_le_mul hm ((Nat.sub_le _ _).trans hm)).trans ?_)
      rw [mul_mul_mul_comm, ← pow_add, show 125 + 125 = 250 from rfl,
        show 255 = 5 + 250 from rfl, show 254 = 4 + 250 from rfl, pow_add, pow_add]
      generalize 2 ^ 250 = q
      omega
    rw [add_mul, ← h800]
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)).trans_eq (by
        rw [add_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show 255 + 440 + 104 = 799 from rfl, show 254 + 440 + 104 = 798 from rfl]))
      (by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by decide) (by decide : 128 + 384 + 104 ≤ 797)))
      (lt_of_le_of_lt (two_pow_128_add_le_130 le_rfl)
        (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 130 < 797)))
  · have hinvlt : ((2 : ℝ≥0) ^ 440)⁻¹ < ((2 : ℝ≥0) ^ 128)⁻¹ :=
      inv_strictAnti₀ (pow_pos two_pos 128) (pow_lt_pow_right₀ one_lt_two (by decide))
    refine (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hinvlt)
      (mul_pos two_pos (pow_pos two_pos 120))).trans_eq ?_
    rw [← two_mul, mul_comm 2 ((2 : ℝ≥0) ^ 128)⁻¹, ← mul_assoc, mul_comm _ (2 : ℝ≥0),
      ← mul_assoc, ← pow_succ', ← pow_succ', nnreal_two_pow_mul_inv (by decide : 122 ≤ 128)]
  · rw [show (((2 ^ 128 + 1 : ℕ) : ℝ≥0∞) * 2 ^ 608 + ((2 ^ 128 : ℕ) : ℝ≥0∞) * 2 ^ 272) =
        (((2 ^ 128 + 1) * 2 ^ 608 + 2 ^ 128 * 2 ^ 272 : ℕ) : ℝ≥0∞) by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
    refine ennreal_frac_lt_inv_two_pow ?_
    rw [add_mul, add_mul, one_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
      ← h800]
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (pow_le_pow_right₀ (by decide) (by decide : 128 + 608 + 63 ≤ 799))
      (pow_le_pow_right₀ (by decide) (by decide : 608 + 63 ≤ 798)))
      (pow_le_pow_right₀ (by decide) (by decide : 128 + 272 + 63 ≤ 797)))
      (lt_of_le_of_lt (two_pow_128_add_le_130 (by decide))
        (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 130 < 797)))
  · have hch (m k : ℕ) (h : m ≤ 2 ^ k) : m.choose 2 ≤ 2 ^ (2 * k) := by
      rw [Nat.choose_two_right, two_mul, pow_add]
      exact Nat.div_le_of_le_mul ((Nat.mul_le_mul h ((Nat.sub_le _ _).trans h)).trans
        (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))
    have hnat : (2 ^ 64 + 2 ^ 120).choose 2 + (2 ^ 120).choose 2 < 2 ^ 791 :=
      lt_of_le_of_lt ((Nat.add_le_add (hch _ 121 (two_pow_add_le (by decide)))
        (hch _ 120 le_rfl)).trans (Nat.add_comm _ _ ▸ two_pow_add_le (by decide : 240 ≤ 242)))
        (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 243 < 791))
    have ht1 : _ < ((2 : ℝ≥0) ^ 9)⁻¹ := (mul_lt_mul_of_pos_right
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ≥0)).mpr hnat)
      (inv_pos.mpr (pow_pos two_pos 800))).trans_eq
        (nnreal_two_pow_mul_inv (by decide : 791 ≤ 800))
    have ht3 : ((2 ^ 64 * 2 ^ 120 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 608)⁻¹ < ((2 : ℝ≥0) ^ 9)⁻¹ := by
      rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat,
        nnreal_two_pow_mul_inv (by decide : 64 + 120 ≤ 608)]
      exact inv_strictAnti₀ (pow_pos two_pos 9) (pow_lt_pow_right₀ one_lt_two (by decide))
    have hhalf (k : ℕ) : ((2 : ℝ≥0) ^ (k + 1))⁻¹ + ((2 : ℝ≥0) ^ (k + 1))⁻¹ = ((2 : ℝ≥0) ^ k)⁻¹ := by
      simpa only [pow_one, two_mul, Nat.add_sub_cancel] using
        nnreal_two_pow_mul_inv (m := 1) (n := k + 1) (Nat.le_add_left 1 k)
    rw [nnreal_two_pow_mul_inv (by decide : 120 ≤ 128), ← hhalf 7, ← hhalf 8, ← add_right_comm]
    exact add_lt_add_of_lt_of_le (add_lt_add ht1 ht3) le_rfl

/-- `CRTDecoupling` (`G8 → G8.5`) instantiation for degree-`32` `VOLE-IHAT` (`C = FixedBytes 45`,
`nMult = 312`, `lam = 128`, `nMask = 35`). Concrete finite-query reduction lemma (`#7068`). -/
theorem voleIhat_d32_crtDecouple_advantage_le {qTok : ℕ} [NeZero qTok]
    (setup : G85Setup Unit (FixedBytes 45) (FixedBytes 16) (FixedBytes 16) (FixedBytes 16)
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

/-! ### Checked non-vacuity and boundary witness -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let issSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit VoleIhatIssueWit :=
      ⟨fun stmt wit => ∃ s7, VoleIhatIssueCircuit rc stmt wit s7,
        fun _ wit => pure wit,
        fun stmt pf => decide (kp800IhatCom π ⟨pf.nfKey, stmt.ctxIss⟩ pf.r = stmt.c),
        fun _ => pure ⟨0, 0⟩⟩
    let redSys : PresentationSystem (VoleIhatRedeemStmt Bool)
        (VoleIhatRedeemWit (Bool × FixedBytes 45)) (VoleIhatRedeemWit (Bool × FixedBytes 45)) :=
      ⟨fun stmt wit => ∃ aux, VoleIhatRedeemCircuit rc sig stmt wit aux,
        fun _ wit => pure wit,
        fun stmt pf => checkIhatRedeemRel (C := voleIhatCarriers Bool Bool (Bool × FixedBytes 45)
            VoleIhatIssueWit (VoleIhatRedeemWit (Bool × FixedBytes 45)))
          (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π) (voleIhatBlindCom π)
          (fun c _ => c) sig stmt pf,
        fun _ => pure ⟨0, 0, 0, 0, (false, 0)⟩⟩
    let S := voleIhatScheme π sig issSys redSys
      (fun stmt wit => voleIhatIssueCircuit_iff rc stmt wit)
      (fun stmt wit => voleIhatRedeemCircuit_iff rc sig stmt wit)
    let dupStmt : VoleIhatRedeemStmt Bool :=
      ⟨[true, true], 0, 0, 0, 1, 0⟩
    let dummyWit : VoleIhatRedeemWit (Bool × FixedBytes 45) :=
      ⟨0, 0, 0, 0, (true, 0)⟩
    S.IssueCorrect ∧ ¬ S.RedeemCorrect ∧ S.NullifierDeterministic ∧
      (¬ ∃ aux, VoleIhatRedeemCircuit rc sig dupStmt dummyWit aux) ∧
      (∀ kp tok, S.HonestIssue kp (0 : FixedBytes 16) tok →
        let params : IHAT.RedeemParams (ihatTypes (voleIhatCarriers Bool Bool
          (Bool × FixedBytes 45) VoleIhatIssueWit (VoleIhatRedeemWit (Bool × FixedBytes 45)))) :=
          ⟨[kp.pk], 0, 0, 0, 1⟩
        ∀ rreq? ∈ (ProbComp.eval (S.redeemReq tok params 0)).support,
          ∃ rreq, rreq? = some rreq ∧
            S.verifyRedeem params rreq = some (kp800IhatDerive π tok.nfKey (0 : FixedBytes 16) 0)) ∧
      anchorSelectorBits ihatMaxAnchors + 2 ≤ 32 := by
  intro rc π sig issSys redSys S dupStmt dummyWit
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hIss : issSys.Complete := fun stmt wit hrel pf hpf => by
    simp only [issSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact decide_eq_true ((voleIhatIssueCircuit_iff (PK := Bool) (SK := Bool)
      (Sig := Bool × FixedBytes 45) (IssueProof := VoleIhatIssueWit)
      (RedeemProof := VoleIhatRedeemWit (Bool × FixedBytes 45)) rc stmt pf).mp hrel)
  have hRed : redSys.Complete := fun stmt wit hrel pf hpf => by
    simp only [redSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkIhatRedeemRel_eq_true_iff (C := voleIhatCarriers Bool Bool (Bool × FixedBytes 45)
      VoleIhatIssueWit (VoleIhatRedeemWit (Bool × FixedBytes 45))) _ _ _ _ _ _ _ _).mpr
      ((voleIhatRedeemCircuit_iff rc sig stmt pf).mp hrel)
  refine ⟨voleIhatScheme_issueCorrect π sig hSig issSys hIss redSys _ _,
    voleIhatScheme_not_unbounded_redeemCorrect π sig hSig issSys hIss redSys _ _,
    voleIhatScheme_nullifierDeterministic π sig issSys redSys _ _,
    fun ⟨_, h⟩ => (List.nodup_cons.mp h.anchors_nodup).1 (List.mem_singleton_self true),
    fun kp tok hiss => voleIhatScheme_redeemCorrect_withinCaps π sig issSys redSys hRed _ _ hiss
      { validAnchors := by
          simp only [IHAT.validAnchorSet, List.isEmpty_cons, Bool.not_false, List.nodup_singleton,
            decide_true, Bool.and_self]
        issuer_mem := List.mem_singleton_self kp.pk
        ctxIss_eq := rfl
        showIndex_lt := Nat.zero_lt_one }
      (show 1 ≤ ihatMaxShows by decide) (show 1 ≤ ihatMaxAnchors by decide),
    anchorSelectorBits_add_two_le_32 le_rfl⟩

end Cslib.Crypto.AnonymousToken.VoleIhatD32
