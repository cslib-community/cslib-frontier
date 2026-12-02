/-
Copyright (c) 2026 Mayank Rathee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.BatchJohnsonSoundness.SmoothBridge
import CslibFrontier.Crypto.Protocols.FRI.BatchJohnsonSoundness.Helpers

/-!
# Smooth Closed-Form Johnson & `η`-Gap Batched BCS-FRI Random-Oracle Soundness Bounds

Adaptive two-channel BCS random-oracle soundness bounds for `friSmoothBatchIOP` in the closed-form
Johnson and `η`-gap regimes, on both `batchProximityLang` and `batchCorrAgreeLang`
([BenSassonCarmonIshaiKoppartySaraf2020]; [BenSassonChiesaSpooner2016]; [ChiesaYogev2024]).

## Main results

* `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_romSoundness_bound_of_johnson`,
  `FRI.friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_romSoundness_bound_of_johnson_eta`,
  `FRI.friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson_eta`: adaptive two-channel
  smooth batched BCS-FRI ROM soundness bounds on `batchProximityLang`.
* `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_corrAgree_romSoundness_bound_of_johnson`,
  `FRI.friSmoothBatchBCS_corrAgree_romSoundness_bound_of_prover_verifier_of_johnson`: adaptive
  two-channel smooth batched BCS-FRI ROM soundness bounds on `batchCorrAgreeLang`.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators ENNReal FRIBatchNotation
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothClosedFormJohnsonROM

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F) (t : ℕ)

section ProximityJohnson

variable {e mJ : ℕ} (hmJ : 1 ≤ mJ)
  (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
    1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
      Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : BatchROMProver(F, params.d, params.q, t, params.m + 2)}
include hmJ he hdec

/-- **Original explicit-constant Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_johnson {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      friBatchBCSROMBound(F, params.d, params.q, t, params.m + 2, t_FS,
        friSmoothBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friSmoothJohnsonCommitBound params mJ),
        Q_MT, σ) :=
  friSmoothBatchBCS_romSoundness_bound_of_escape params t
    (smoothBatchRound0Escape_of_johnson params t hmJ he)
    (weightedCurveGapBound_of_johnson params hmJ he) hdec σ hFS hMT

/-- **Original explicit-constant Johnson adaptive two-channel smooth batched BCS-FRI ROM soundness
with separate prover/verifier Merkle budgets** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson {t_MT t_FS L_path : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      friBatchBCSROMBound(F, params.d, params.q, t, params.m + 2, t_FS,
        friSmoothBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friSmoothJohnsonCommitBound params mJ),
        t_MT + params.proofOracleQueries * (L_path + 1), σ) :=
  friSmoothBatchBCS_romSoundness_bound_of_johnson params t hmJ he hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end ProximityJohnson

section ProximityEta

variable {e : ℕ} {η : ℝ} (hη : 0 < η)
  (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
    1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : BatchROMProver(F, params.d, params.q, t, params.m + 2)}
include hη he hdec

/-- **Original explicit-constant `η`-gap Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_johnson_eta {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      friBatchBCSROMBound(F, params.d, params.q, t, params.m + 2, t_FS,
        friSmoothBatchRBRError params
          (ENNReal.ofReal (115200 * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ))))
          e (friSmoothJohnsonEtaCommitBound params η),
        Q_MT, σ) :=
  friSmoothBatchBCS_romSoundness_bound_of_escape params t
    (smoothBatchRound0Escape_of_johnson_eta params t hη he)
    (weightedCurveGapBound_of_johnson_eta params hη he) hdec σ hFS hMT

/-- **Original explicit-constant `η`-gap Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness with separate prover/verifier Merkle budgets** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson_eta
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      friBatchBCSROMBound(F, params.d, params.q, t, params.m + 2, t_FS,
        friSmoothBatchRBRError params
          (ENNReal.ofReal (115200 * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ))))
          e (friSmoothJohnsonEtaCommitBound params η),
        t_MT + params.proofOracleQueries * (L_path + 1), σ) :=
  friSmoothBatchBCS_romSoundness_bound_of_johnson_eta params t hη he hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end ProximityEta

section CorrAgreeJohnson

variable {mJ : ℕ} (hmJ : 1 ≤ mJ) {α : ℝ}
  (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (1 + 1 / (2 * (mJ : ℝ))) ≤ α)
  (hα_le : α ≤ 1)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : BatchROMProver(F, params.d, params.q, t, params.m + 2)}
include hmJ hα hα_le hdec

/-- **Original explicit-constant real-`α` Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness on `batchCorrAgreeLang`** (`√ρ * (1 + 1 / (2 * mJ)) ≤ α ≤ 1`;
[BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_corrAgree_romSoundness_bound_of_johnson {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P σ true ≤
      friBatchBCSROMBound(F, params.d, params.q, t, params.m + 2, t_FS,
        max (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
              (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          (max ((friSmoothJohnsonCommitBound params mJ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
            (ENNReal.ofReal (α ^ params.q))),
        Q_MT, σ) := by
  have hα_pos := (smooth_johnson_slack_of_le params hmJ hα le_rfl).1
  have he_slack := (smooth_johnson_slack_of_le params hmJ hα
    (friBatchCeilThreshold_bounds params.d hα_pos hα_le).2.2).2
  exact friSmoothBatchBCS_corrAgree_romSoundness_bound_of_escape params t hα_pos hα_le
    (smoothBatchRound0Escape_of_johnson params t hmJ he_slack)
    (weightedCurveGapBound_of_johnson params hmJ he_slack) hdec σ hFS hMT

/-- **Original explicit-constant real-`α` Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness with separate prover/verifier Merkle budgets on `batchCorrAgreeLang`**
(`√ρ * (1 + 1 / (2 * mJ)) ≤ α ≤ 1`; [BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_corrAgree_romSoundness_bound_of_prover_verifier_of_johnson
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P σ true ≤
      friBatchBCSROMBound(F, params.d, params.q, t, params.m + 2, t_FS,
        max (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
              (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          (max ((friSmoothJohnsonCommitBound params mJ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
            (ENNReal.ofReal (α ^ params.q))),
        t_MT + params.proofOracleQueries * (L_path + 1), σ) :=
  friSmoothBatchBCS_corrAgree_romSoundness_bound_of_johnson params t hmJ hα hα_le hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end CorrAgreeJohnson

end SmoothClosedFormJohnsonROM

end Cslib.Crypto.Protocols.FRI
