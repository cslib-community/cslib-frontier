/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.KP800Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.PrefixUnpredictableZK
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import Mathlib.Tactic.Linarith

/-!
# Concrete Malicious-Moderator Unlinkability and `r`-First CRT Witness Reuse for `VOLE-ACT`

This module instantiates and composes the merged malicious-issuer unlinkability, CRT witness-reuse,
and prefix-unpredictable zero-knowledge frameworks (`Unlinkability`, `CRTDecoupling`, `CRTHazard`,
and `VoleVitH.PrefixUnpredictableZK`) for concrete `VOLE-ACT` (`vole-mole-rs` commit `653e0e88`,
`src/act/spend.rs`, `src/voleith/crt.rs`, `src/voleith/params.rs`):

1. **Concrete `r`-first `REUSE_CRT_WITNESS = true` witness layout (`src/act/spend.rs:22-36, 100`):**
   * `voleAct653RPrefixSplit`: exact bijection splitting the `24`-byte commitment opening `r`
     (`SPEND_WIT_OFF_R = 0`) into its `128`-bit CRT witness prefix `r[0..16] : Fin 128 → ZMod 2`
     and `8`-byte tail `r[16..24]`, with `voleAct653RPrefix_uniform` proving the projected `128`-bit
     CRT prefix is uniformly distributed.
   * `voleAct653SpendWireLayout`: exact `VoleithWireLayout := ⟨556, 32, true⟩`
     (`SPEND_WITNESS_BYTES = 556`, `QS_DEGREE = 32`, `REUSE_CRT_WITNESS = true`, `nMask = 35`,
     `N_MULT = 312`), proving `Valid`, `nMask = 35`, exact `FAEST-EM-128f` proof size, and the
     `256`-byte CRT witness-reuse proof-size savings (`16 * (17 - 1)`).
2. **Concrete `VOLE-ACT` instantiations of `Unlinkability`, `CRTDecoupling`, and `CRTHazard`:**
   * `voleActOpeningCom`: concrete `OpeningCommitment` wrapping `kp800ActCom π` with `128`-bit
     opening prefix `Fin 128 → ZMod 2` (`voleActOpeningCom_toScheme_correct`). Note that because
     `kp800ActCom` encodes `CommitMsg.bal : ℕ` mod `2^64` via `natToFixedBytesLE 8`,
     `voleActOpeningCom.toScheme` is not binding against arbitrary unbounded-`ℕ` messages, whereas
     `CRTDecoupling.badH5BindingReduction` exclusively outputs `(m, m.bumpBal)` whose balances
     differ by `1`, forcing distinct `actComState` inputs (`voleActOpeningCom_bumpBal_ne_state`).
   * `voleAct_unlinkability_advantage_le`: concrete black-box adaptive malicious-issuer
     unlinkability bound at `bound = 2 ^ 64` using the certified `zkDistinguisher` and
     `unlinkHidingReduction`.
   * `voleAct_crtDecouple_advantage_le`: concrete non-black-box `G8 -> G8.5` CRT witness-reuse
     decoupling bound at `(lam := 128, nMult := 312, nMask := 35)` using the certified
     `badH5HidingReduction` and `badH5BindingReduction`.
   * `voleAct_rFirstCRTMaskView_closeTo` and `voleAct_rFirst_distinguishes_uniformSim`: concrete
     zero-query `2⁻¹ ^ 128` CRT offset-collision bound and witness-knowing uniform-simulator
     separation at `(lam := 128, nMult := 312, nMask := 35)`.
3. **Intermediate malicious-moderator unlinkability step via Prefix-Unpredictable ZK
   (`VoleVitH.PrefixUnpredictableZK`):**
   * `toOuterMeasure_prefixHit_uniform_le` and `toOuterMeasure_prefixHit_r24_le`: for any fixed
     guess list `L` of length `≤ qH`, uniform `128`-bit CRT witness prefixes (or uniform `24`-byte
     openings `r` projected via `voleAct653RPrefixSplit`) satisfy
     `Pr[PrefixHit] ≤ qH * 2⁻¹ ^ 128`.
   * `voleAct653_unlinkability_of_prefixUnpredictableZK` and `voleAct653_unlinkability_em128f_le`:
     intermediate composition steps over channel-separated `(P, V)` worlds `pv₀, pv₁` on
     `VoleAct653SpendStmt` with `128`-bit `r[0..16]` witness prefix under the registered
     `SatisfiesPrefixUnpredictableZK` vocabulary assumption, bounding real-world distinguishing
     advantage by `2 * ε_zk + idealPVHitProb(pv₀) + idealPVHitProb(pv₁) + Adv(Ideal(pv₀),
     Ideal(pv₁))` and specializing `ε_zk` to `FAEST-EM-128f` via `epsZkBound_em128f_le`.
4. **Sharp witness-order and abort-guard necessity corollaries:**
   * `voleAct_tFirst_crtBreak_ge`: concrete `(wBal := 64, wRand := 64, nMult := 312, nMask := 35)`
     balance-prefix break when `t : u64` precedes `r` under `REUSE_CRT_WITNESS = true`.
   * `voleAct_unguarded_balancePartition_eq_one` and `voleAct_guarded_balancePartition_eq_zero`:
     sharp `1` vs `0` advantage separation demonstrating necessity of the cross-branch non-abort
     guard at `bound = 2 ^ 64`.

Full FAEST v3 random-oracle / ideal-cipher instantiation of `SatisfiesPrefixUnpredictableZK` and
end-to-end game-hopping from `ACT.unlinkExperiment` into `SeparatedPV` remain open under `#24661`.

## Main definitions

* `fixedBytes16EquivZMod2Bits`, `voleAct653RPrefixSplit`: bit/byte bijections extracting the
  `128`-bit CRT witness prefix `r[0..16]` from a `24`-byte opening `r` (reusing
  `BitString.bitEquiv`).
* `voleAct653SpendWireLayout`: exact `vole-mole-rs` (`653e0e88`) spend wire layout (`556 B`,
  degree `32`, `REUSE_CRT_WITNESS = true`).
* `voleActOpeningCom`: concrete `VOLE-ACT` `OpeningCommitment` over `kp800ActCom`.

## Main results

* `voleAct653RPrefix_uniform`, `voleAct653SpendWireLayout_valid`,
  `voleAct653SpendWireLayout_nMask`, `voleAct653SpendWireLayout_crtSavings`.
* `voleActOpeningCom_toScheme_correct`, `voleActOpeningCom_bumpBal_ne_state`,
  `voleAct_unlinkability_advantage_le`, `voleAct_crtDecouple_advantage_le`,
  `voleAct_rFirstCRTMaskView_closeTo`, `voleAct_rFirst_distinguishes_uniformSim`.
* `toOuterMeasure_prefixHit_uniform_le`, `toOuterMeasure_prefixHit_r24_le`,
  `voleAct653_unlinkability_of_prefixUnpredictableZK`, `voleAct653_unlinkability_em128f_le`.
* `voleAct_tFirst_crtBreak_ge`, `voleAct_unguarded_balancePartition_eq_one`,
  `voleAct_guarded_balancePartition_eq_zero`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTHazard
open Cslib.Crypto.AnonymousToken.CRTDecoupling
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.VoleVitH
open scoped ENNReal NNReal

/-! ### 1. Concrete `r`-first `REUSE_CRT_WITNESS = true` witness prefix layout (`653e0e88`) -/

/-- Little-endian bijection `FixedBytes 16 ≃ (Fin 128 → ZMod 2)` mapping the `16`-byte CRT witness
prefix `r[0..16]` to `128` `ZMod 2` label-offset bits (reusing `BitString.bitEquiv`). -/
@[expose] def fixedBytes16EquivZMod2Bits : FixedBytes 16 ≃ (Fin 128 → ZMod 2) :=
  (Keccak.fixedBytesEquivBitsLE 16).trans
    (Equiv.piCongrRight fun _ => BitString.bitEquiv.symm.toEquiv)

/-- Split `FixedBytes 24 ≃ FixedBytes 16 × FixedBytes 8` isolating `r[0..16]` and `r[16..24]`. -/
@[expose] def fixedBytes24Split16Equiv : FixedBytes 24 ≃ FixedBytes 16 × FixedBytes 8 where
  toFun r := (fun i => r ⟨i.val, by omega⟩, fun j => r ⟨16 + j.val, by omega⟩)
  invFun p i := if h : i.val < 16 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 16, by omega⟩
  left_inv r := by
    funext i
    by_cases h : i.val < 16
    · simp [h]
    · have heq : 16 + (i.val - 16) = i.val := by omega
      simp [h, heq]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [i.isLt]
    · have hlt : ¬ (16 + j.val < 16) := by omega
      have hsub : 16 + j.val - 16 = j.val := by omega
      simp [hlt, hsub]

/-- Exact bijection `FixedBytes 24 ≃ (Fin 128 → ZMod 2) × FixedBytes 8` splitting the `24`-byte
opening `r` (`SPEND_WIT_OFF_R = 0`) into its `128`-bit CRT witness prefix and `8`-byte tail. -/
@[expose] def voleAct653RPrefixSplit : FixedBytes 24 ≃ (Fin 128 → ZMod 2) × FixedBytes 8 :=
  fixedBytes24Split16Equiv.trans (Equiv.prodCongr fixedBytes16EquivZMod2Bits (Equiv.refl _))

/-- Under uniform `r ← FixedBytes 24`, the leading `128`-bit CRT witness prefix `r[0..16]` is
uniformly distributed on `Fin 128 → ZMod 2`. -/
theorem voleAct653RPrefix_uniform :
    (PMF.uniformOfFintype (FixedBytes 24)).map (Prod.fst ∘ voleAct653RPrefixSplit) =
      PMF.uniformOfFintype (Fin 128 → ZMod 2) := by
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv voleAct653RPrefixSplit,
    PMF.uniformOfFintype_prod_map_fst]

/-- Exact `vole-mole-rs` (`653e0e88`) spend VOLEitH wire layout (`src/act/spend.rs:22-36, 97-104`):
`SPEND_WITNESS_BYTES = 556` (`24 + 8 + 8 + 32 + 8 + 24 + 119 + 8 + 8 + 1 + 16 + 3 * 100`),
`QS_DEGREE = 32` (`keccak800::Small`), `REUSE_CRT_WITNESS = true`. -/
@[expose] def voleAct653SpendWireLayout : VoleithWireLayout :=
  ⟨556, 32, true⟩

/-- `voleAct653SpendWireLayout` satisfies `VoleithWireLayout.Valid`. -/
@[simp] theorem voleAct653SpendWireLayout_valid :
    voleAct653SpendWireLayout.Valid := by
  decide

/-- `voleAct653SpendWireLayout` uses `nMask = (32 - 1) + 4 = 35` CRT masks (`N_MULT = 312`). -/
@[simp, scoped grind =] theorem voleAct653SpendWireLayout_nMask :
    voleAct653SpendWireLayout.nMask = 35 := rfl

/-- Enabling `REUSE_CRT_WITNESS = true` on `voleAct653SpendWireLayout` saves exactly `256` bytes
(`16 * (17 - 1)`) per `FAEST-EM-128f` spend proof compared to separate CRT masking. -/
theorem voleAct653SpendWireLayout_crtSavings :
    (VoleithWireLayout.mk 556 32 false).em128fProofBytes =
      voleAct653SpendWireLayout.em128fProofBytes + 256 := by
  simpa [VoleithWireLayout.em128fProofBytes, voleAct653SpendWireLayout] using
    VoleithWireLayout.proofBytes_separate_sub_reuse 556 32 17 105

/-! ### 2. Concrete `VOLE-ACT` instantiations of `Unlinkability` and CRT decoupling -/

/-- Concrete `VOLE-ACT` `OpeningCommitment` wrapping `kp800ActCom π` with uniform `128`-bit
`r`-first opening prefix `Fin 128 → ZMod 2` (matching `Unlinkability` and `CRTDecoupling`). Note
that `kp800ActCom` encodes `CommitMsg.bal : ℕ` mod `2^64` via `natToFixedBytesLE 8`, so
`toScheme` is used here for hiding (`voleAct_unlinkability_advantage_le`) and for the specific
`badH5BindingReduction` adversary (`voleAct_crtDecouple_advantage_le`), which only tests pairs
`(m, m.bumpBal)` whose `actComState` inputs always differ (`voleActOpeningCom_bumpBal_ne_state`). -/
@[expose] noncomputable def voleActOpeningCom (π : Equiv.Perm (FixedBytes 100)) :
    OpeningCommitment Unit (CommitMsg (FixedBytes 24) (FixedBytes 16)) (FixedBytes 32)
      (Fin 128 → ZMod 2) where
  keyGen := pure ()
  openSample := ProbComp.uniform (Fin 128 → ZMod 2)
  eval _ m rBits := kp800ActCom π ⟨m.nf, m.ctx, m.bal⟩ (fixedBytes16EquivZMod2Bits.symm rBits)

/-- Honest openings emitted by `(voleActOpeningCom π).toScheme` verify with probability `1`. -/
theorem voleActOpeningCom_toScheme_correct (π : Equiv.Perm (FixedBytes 100)) :
    (voleActOpeningCom π).toScheme.Correct :=
  OpeningCommitment.toScheme_correct (voleActOpeningCom π)

/-- Ruling out mod-`2^64` wraparound in `CRTDecoupling.badH5BindingReduction`: for every
`CommitMsg` `m`, `m.bal` and `m.bumpBal.bal = m.bal + 1` differ at byte `0` of
`natToFixedBytesLE 8`, so `actComState` maps `(m, r₁)` and `(m.bumpBal, r₂)` to distinct valid
`100`-byte `KP800` states in `actComValidSet` (regardless of `m.bal`, `r₁`, `r₂`). -/
theorem voleActOpeningCom_bumpBal_ne_state (m : CommitMsg (FixedBytes 24) (FixedBytes 16))
    (r₁ r₂ : FixedBytes 16) :
    actComState ⟨m.nf, m.ctx, natToFixedBytesLE 8 m.bal, r₁⟩ ≠
      actComState ⟨m.bumpBal.nf, m.bumpBal.ctx, natToFixedBytesLE 8 m.bumpBal.bal, r₂⟩ := by
  intro h
  have ht := (ActComInput.mk.inj (actComState_injective h)).2.2.1
  have h0 := congrArg (fun b : FixedBytes 8 => (b ⟨0, by decide⟩).val) ht
  simp only [natToFixedBytesLE, CommitMsg.bumpBal, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
  omega

/-- **Concrete black-box adaptive malicious-issuer unlinkability for `VOLE-ACT`**:
instantiates `Unlinkability.unlinkabilityExperiment_advantage_le` on `voleActOpeningCom π` with
uniform `24`-byte nullifiers, `kp800ActTag2 π`, and `bound = 2 ^ 64` (retaining the cross-branch
non-abort guard and reusing the certified `zkDistinguisher` and `unlinkHidingReduction`). -/
theorem voleAct_unlinkability_advantage_le {PK Sig SK Proof State : Type}
    {preRounds challengeSpends : ℕ}
    (π : Equiv.Perm (FixedBytes 100))
    (S : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (sys : ProverSystem Unit PK (FixedBytes 32) (FixedBytes 16) (FixedBytes 24)
      (Fin 128 → ZMod 2) Sig Proof)
    (adv : UnlinkAdversary Unit PK (FixedBytes 16) (FixedBytes 32) (FixedBytes 24) Proof Sig State
      preRounds challengeSpends) :
    let Com := voleActOpeningCom π
    let nfGen := ProbComp.uniform (FixedBytes 24)
    let tag : FixedBytes 32 → ℕ → FixedBytes 45 := fun c x => kp800ActTag2 π c ⟨false, x, 0⟩
    (Game.advantage
      (unlinkabilityExperiment Com nfGen tag S (2 ^ 64) sys adv false)
      (unlinkabilityExperiment Com nfGen tag S (2 ^ 64) sys adv true) : ℝ) ≤
      2 * (Game.advantage
        (multiProofZKRealGame Com tag S (2 ^ 64) sys
          (zkDistinguisher Com nfGen tag S (2 ^ 64) adv))
        (multiProofZKSimGame Com tag S (2 ^ 64) sys
          (zkDistinguisher Com nfGen tag S (2 ^ 64) adv)) : ℝ) +
        2 * ((2 + preRounds + challengeSpends : ℕ) : ℝ) *
          (Experiment.advantage
            (Com.toScheme.hidingExperiment
              (unlinkHidingReduction Com nfGen tag S (2 ^ 64) sys adv) false)
            (Com.toScheme.hidingExperiment
              (unlinkHidingReduction Com nfGen tag S (2 ^ 64) sys adv) true) : ℝ) :=
  unlinkabilityExperiment_advantage_le (voleActOpeningCom π) (ProbComp.uniform (FixedBytes 24))
    (fun c x => kp800ActTag2 π c ⟨false, x, 0⟩) S (2 ^ 64) sys adv

/-- **Concrete non-black-box `G8 -> G8.5` CRT witness-reuse decoupling for `VOLE-ACT`**:
instantiates `CRTDecoupling.crtDecouple_advantage_le` at the exact `vole-mole-rs` (`653e0e88`)
`FAEST-EM-128f` + `keccak800::Small` parameters (`nMult = 312`, `lam = 128`, `nMask = 35`) with
`voleActOpeningCom π` (reusing the certified `badH5HidingReduction` and `badH5BindingReduction`;
by `voleActOpeningCom_bumpBal_ne_state`, `badH5BindingReduction` only tests `(m, m.bumpBal)` pairs
with distinct `actComState` inputs, avoiding mod-`2^64` wraparound). -/
theorem voleAct_crtDecouple_advantage_le {IV : Type} [Fintype IV] [DecidableEq IV]
    {qTok : ℕ} [NeZero qTok]
    (π : Equiv.Perm (FixedBytes 100))
    (msgs : Unit → Fin qTok → CommitMsg (FixedBytes 24) (FixedBytes 16))
    (ivGen : Unit → Fin qTok → ProbComp IV)
    (baseLabel : Unit → Fin qTok → Fin 312 → Fin 128 → ZMod 2)
    (adv : Unit → (Fin qTok → CRTProofToken (FixedBytes 32) IV 312 128 35) →
      ProbOracleComp (H5Spec IV 312 128 35) Bool) :
    let setup : G85Setup Unit (FixedBytes 32) (FixedBytes 24) (FixedBytes 16) IV 312 128 35 qTok :=
      ⟨voleActOpeningCom π, msgs, ivGen, baseLabel, adv⟩
    (Game.advantage (g8Game setup) (g85Game setup) : ℝ) ≤
      (qTok : ℝ) *
        ((Experiment.advantage
          ((voleActOpeningCom π).toScheme.hidingExperiment (badH5HidingReduction setup) false)
          ((voleActOpeningCom π).toScheme.hidingExperiment (badH5HidingReduction setup) true) : ℝ) +
          (Experiment.succProbability
            ((voleActOpeningCom π).toScheme.bindingExperiment (badH5BindingReduction setup)) :
              ℝ)) +
        g85IvCollisionProb setup :=
  crtDecouple_advantage_le ⟨voleActOpeningCom π, msgs, ivGen, baseLabel, adv⟩

/-- **Concrete zero-query `r`-first CRT offset-collision bound (`2⁻¹ ^ 128`)**:
instantiates `CRTHazard.rFirstCRTMaskView_closeTo` at `(nMult = 312, lam = 128, nMask = 35)`
(tracking the exact `u = 0` offset-collision term). -/
theorem voleAct_rFirstCRTMaskView_closeTo {IV Meta : Type} [Fintype IV] [DecidableEq IV]
    (iv : IV) (L0 : Fin 312 → (Fin 128 → ZMod 2)) (active : Fin 312 → Bool)
    (F : Matrix (Fin 312) (Fin 128) (ZMod 2))
    (maskInput : Meta → Fin 35 → (Fin 128 → ZMod 2))
    (meta₀ meta₁ : Meta) :
    CloseTo
      (rFirstCRTMaskView iv L0 active F maskInput meta₀)
      (rFirstCRTMaskView iv L0 active F maskInput meta₁)
      (((2 : ℝ≥0)⁻¹ ^ 128 : ℝ≥0)) :=
  rFirstCRTMaskView_closeTo iv L0 active F maskInput meta₀ meta₁

/-- **Concrete witness-knowing separation against unprogrammed uniform CRT simulators**:
instantiates `CRTHazard.rFirst_distinguishes_uniformSim` at `(nMult = 312, lam = 128, nMask = 35)`,
motivating Definition 6 (`SatisfiesPrefixUnpredictableZK`) below for adaptive malicious-moderator
unlinkability under `REUSE_CRT_WITNESS = true`. -/
theorem voleAct_rFirst_distinguishes_uniformSim {IV : Type} [Fintype IV] [DecidableEq IV]
    {kGates rSub : ℕ} (sub : Fin kGates ↪ Fin 312)
    (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin 312) (Fin 128) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin 312 → (Fin 128 → ZMod 2))
    (uPrefix r : Fin 128 → ZMod 2) (active : Fin 312 → Bool)
    (maskInput : Fin 35 → (Fin 128 → ZMod 2)) :
    1 - (2 : ℝ)⁻¹ ^ (35 * rSub) ≤
      (Game.advantage
        (witnessKnowingRealGame sub Hsub iv L0 uPrefix r active F maskInput)
        (witnessKnowingUniformSimGame 35 sub Hsub iv L0 uPrefix r active) : ℝ) :=
  rFirst_distinguishes_uniformSim sub Hsub F hHF hsurj iv L0 uPrefix r active maskInput

/-! ### 3. Malicious-moderator unlinkability via Prefix-Unpredictable ZK (`REUSE_CRT_WITNESS`) -/

private lemma toOuterMeasure_prefixHit_uniform_ennreal_le (qP : ℕ)
    (L : List (ℕ × (Fin 128 → ZMod 2))) :
    (PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2)).toOuterMeasure
        {w | PrefixHit (List.ofFn w) L} ≤
      (L.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  induction L with
  | nil =>
    have hemp : {w : Fin qP → Fin 128 → ZMod 2 | PrefixHit (List.ofFn w) []} = ∅ := by
      ext w
      simp [PrefixHit]
    simp [hemp]
  | cons g rest ih =>
    rcases g with ⟨idx, wHat⟩
    have hunion : {w : Fin qP → Fin 128 → ZMod 2 | PrefixHit (List.ofFn w) ((idx, wHat) :: rest)} =
        {w | (List.ofFn w)[idx]? = some wHat} ∪ {w | PrefixHit (List.ofFn w) rest} := by
      ext w
      simp [PrefixHit]
    rw [hunion]
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    have hhead : (PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2)).toOuterMeasure
          {w | (List.ofFn w)[idx]? = some wHat} ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
      by_cases hlt : idx < qP
      · have hpre : {w : Fin qP → Fin 128 → ZMod 2 | (List.ofFn w)[idx]? = some wHat} =
            (fun w : Fin qP → Fin 128 → ZMod 2 => w ⟨idx, hlt⟩) ⁻¹' {wHat} := by
          ext w
          simp [hlt]
        rw [hpre, ← PMF.toOuterMeasure_map_apply,
          PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin qP => Fin 128 → ZMod 2)
            (⟨idx, hlt⟩ : Fin qP),
          PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.inv_pow, le_rfl]
      · have hemp : {w : Fin qP → Fin 128 → ZMod 2 | (List.ofFn w)[idx]? = some wHat} = ∅ := by
          ext w
          simp [hlt]
        rw [hemp]
        simp
    refine (add_le_add hhead ih).trans_eq ?_
    simp [List.length_cons, Nat.cast_add, add_mul, one_mul, add_comm]

/-- **Uniform `128`-bit CRT witness-prefix unpredictability bound**:
for any guess list `L` of length `≤ qH`, `qP` independent uniform `128`-bit prefixes satisfy
`Pr[PrefixHit (List.ofFn w) L] ≤ qH * 2⁻¹ ^ 128`. -/
theorem toOuterMeasure_prefixHit_uniform_le {qP qH : ℕ}
    (L : List (ℕ × (Fin 128 → ZMod 2))) (hL : L.length ≤ qH) :
    ((PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2)).toOuterMeasure
        {w | PrefixHit (List.ofFn w) L}).toReal ≤
      (qH : ℝ) * (2 : ℝ)⁻¹ ^ 128 := by
  have h1 := toOuterMeasure_prefixHit_uniform_ennreal_le qP L
  have h2 : (L.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 ≤ (qH : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le
  have hle := h1.trans h2
  ennreal_to_real at hle
  simpa [inv_pow] using hle

/-- **Concrete `24`-byte `vole-mole-rs` opening prefix unpredictability bound**:
projecting `qP` independent uniform `24`-byte openings `r : Fin qP → FixedBytes 24` to their
`128`-bit `r[0..16]` CRT witness prefixes via `voleAct653RPrefixSplit` hits any fixed guess list
`L` (`L.length ≤ qH`) with probability at most `qH * 2⁻¹ ^ 128`. -/
theorem toOuterMeasure_prefixHit_r24_le {qP qH : ℕ}
    (L : List (ℕ × (Fin 128 → ZMod 2))) (hL : L.length ≤ qH) :
    ((PMF.uniformOfFintype (Fin qP → FixedBytes 24)).toOuterMeasure
        {rs | PrefixHit (List.ofFn fun i => (voleAct653RPrefixSplit (rs i)).1) L}).toReal ≤
      (qH : ℝ) * (2 : ℝ)⁻¹ ^ 128 := by
  let eAll : (Fin qP → FixedBytes 24) ≃
      (Fin qP → Fin 128 → ZMod 2) × (Fin qP → FixedBytes 8) :=
    (Equiv.piCongrRight fun _ => voleAct653RPrefixSplit).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hmap : (PMF.uniformOfFintype (Fin qP → FixedBytes 24)).map
        (fun rs i => (voleAct653RPrefixSplit (rs i)).1) =
      PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2) := by
    have hcomp : (fun (rs : Fin qP → FixedBytes 24) (i : Fin qP) =>
        (voleAct653RPrefixSplit (rs i)).1) = Prod.fst ∘ eAll := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eAll,
      PMF.uniformOfFintype_prod_map_fst]
  have hpre : {rs : Fin qP → FixedBytes 24 |
        PrefixHit (List.ofFn fun i => (voleAct653RPrefixSplit (rs i)).1) L} =
      (fun rs i => (voleAct653RPrefixSplit (rs i)).1) ⁻¹' {w | PrefixHit (List.ofFn w) L} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  exact toOuterMeasure_prefixHit_uniform_le L hL

/-- **Intermediate malicious-moderator unlinkability composition step for `VOLE-ACT` under `r`-first
`REUSE_CRT_WITNESS = true` via `SatisfiesPrefixUnpredictableZK`**:
for any two channel-separated `(P, V)` malicious-moderator unlinkability worlds `pv₀, pv₁` over
`VoleAct653SpendStmt PK` with `128`-bit `r[0..16]` witness prefix `Fin 128 → ZMod 2`, bounded by
`(cP, cV, cF)` queries per round, any spend proof system satisfying the registered
`SatisfiesPrefixUnpredictableZK` vocabulary assumption bounds their real-world distinguishing
advantage by `2 * ε_zk + idealPVHitProb(pv₀) + idealPVHitProb(pv₁) + Adv(Ideal(pv₀), Ideal(pv₁))`.

Concrete FAEST v3 random-oracle / ideal-cipher instantiation of `SatisfiesPrefixUnpredictableZK`
and end-to-end game-hopping from `ACT.unlinkExperiment` into `SeparatedPV` remain open under
`#24661`. -/
theorem voleAct653_unlinkability_of_prefixUnpredictableZK
    {PK WitSuf Proof ROQuery ROState SimState StP StV MsgPV MsgVP : Type}
    {ROResp : ROQuery → Type}
    {rel : VoleAct653SpendStmt PK → (Fin 128 → ZMod 2) × WitSuf → Bool}
    {prove : VoleAct653SpendStmt PK → (Fin 128 → ZMod 2) × WitSuf →
      StateT ROState PMF (Option Proof)}
    {ro : (q : ROQuery) → StateT ROState PMF (ROResp q)}
    {initRO : ROState}
    {sim : PrefixSim (VoleAct653SpendStmt PK) (Fin 128 → ZMod 2) Proof ROQuery ROResp SimState}
    {cP cV cF : ℕ} {ε_zk : ℝ}
    (pv₀ pv₁ : SeparatedPV (VoleAct653SpendStmt PK) (Fin 128 → ZMod 2) WitSuf Proof
      ROQuery ROResp StP StV MsgPV MsgVP)
    (hrounds : pv₀.rounds = pv₁.rounds)
    (hP₀ : ∀ r st msg, (pv₀.stepP r st msg).IsQueryBounded cP)
    (hV₀ : ∀ r st msg, (pv₀.stepV r st msg).IsQueryBounded cV)
    (hF₀ : ∀ st, (pv₀.finishV st).IsQueryBounded cF)
    (hP₁ : ∀ r st msg, (pv₁.stepP r st msg).IsQueryBounded cP)
    (hV₁ : ∀ r st msg, (pv₁.stepV r st msg).IsQueryBounded cV)
    (hF₁ : ∀ st, (pv₁.finishV st).IsQueryBounded cF)
    (hzk : SatisfiesPrefixUnpredictableZK rel prove ro initRO sim
      (pv₀.rounds * cP) (pv₀.rounds * cV + cF) ε_zk) :
    (Game.advantage
        (realPVGame rel prove ro initRO pv₀.toProgram)
        (realPVGame rel prove ro initRO pv₁.toProgram) : ℝ) ≤
      2 * ε_zk +
      idealPVHitProb rel sim pv₀.toProgram +
      idealPVHitProb rel sim pv₁.toProgram +
      (Game.advantage
        (idealPVGame rel sim pv₀.toProgram)
        (idealPVGame rel sim pv₁.toProgram) : ℝ) := by
  have h0 := pv₀.advantage_le_of_prefixUnpredictableZK hP₀ hV₀ hF₀ hzk
  have h1 := pv₁.advantage_le_of_prefixUnpredictableZK hP₁ hV₁ hF₁ (hrounds ▸ hzk)
  game_trans [idealPVGame rel sim pv₀.toProgram, idealPVGame rel sim pv₁.toProgram]
    using [h0, le_rfl, h1]

/-- **Intermediate `FAEST-EM-128f` malicious-moderator unlinkability specialization (`vole-mole-rs`
`653e0e88`)**:
specializes `voleAct653_unlinkability_of_prefixUnpredictableZK` to the `FAEST-EM-128f` BAVC
parameters (`T = 105`, `τ = 17`, `T + 2τ - 1 = 138`) via `VoleVitH.epsZkBound_em128f_le`,
explicitly tracking `epsSeed`, `epsFresh`, `138 * epsPrf`, the `2 * qP * 2⁻¹ ^ 128` CRT zero-offset
leak, the `2 * qP * Real.exp (-2 ^ 11)` counter-exhaustion term, both `idealPVHitProb` terms, and
the witness-free ideal-world unlinkability gap. Concrete FAEST v3 instantiation of
`SatisfiesPrefixUnpredictableZK` and `ACT.unlinkExperiment` wiring remain open under `#24661`. -/
theorem voleAct653_unlinkability_em128f_le
    {PK WitSuf Proof ROQuery ROState SimState StP StV MsgPV MsgVP : Type}
    {ROResp : ROQuery → Type}
    {rel : VoleAct653SpendStmt PK → (Fin 128 → ZMod 2) × WitSuf → Bool}
    {prove : VoleAct653SpendStmt PK → (Fin 128 → ZMod 2) × WitSuf →
      StateT ROState PMF (Option Proof)}
    {ro : (q : ROQuery) → StateT ROState PMF (ROResp q)}
    {initRO : ROState}
    {sim : PrefixSim (VoleAct653SpendStmt PK) (Fin 128 → ZMod 2) Proof ROQuery ROResp SimState}
    {cP cV cF : ℕ} {epsPrf : ℝ}
    (pv₀ pv₁ : SeparatedPV (VoleAct653SpendStmt PK) (Fin 128 → ZMod 2) WitSuf Proof
      ROQuery ROResp StP StV MsgPV MsgVP)
    (hrounds : pv₀.rounds = pv₁.rounds)
    (hP₀ : ∀ r st msg, (pv₀.stepP r st msg).IsQueryBounded cP)
    (hV₀ : ∀ r st msg, (pv₀.stepV r st msg).IsQueryBounded cV)
    (hF₀ : ∀ st, (pv₀.finishV st).IsQueryBounded cF)
    (hP₁ : ∀ r st msg, (pv₁.stepP r st msg).IsQueryBounded cP)
    (hV₁ : ∀ r st msg, (pv₁.stepV r st msg).IsQueryBounded cV)
    (hF₁ : ∀ st, (pv₁.finishV st).IsQueryBounded cF)
    (hzk : SatisfiesPrefixUnpredictableZK rel prove ro initRO sim
      (pv₀.rounds * cP) (pv₀.rounds * cV + cF)
      (epsZkBound (pv₀.rounds * cP) (pv₀.rounds * cV + cF)
        105 17 epsPrf em128fOpeningSuccessProb)) :
    let qP := pv₀.rounds * cP
    let qH := pv₀.rounds * cV + cF
    (Game.advantage
        (realPVGame rel prove ro initRO pv₀.toProgram)
        (realPVGame rel prove ro initRO pv₁.toProgram) : ℝ) ≤
      2 * (epsSeed qP qH + epsFresh qP qH + (qP : ℝ) * 138 * epsPrf +
        (qP : ℝ) * ((2 : ℝ)⁻¹ ^ 128 + Real.exp (-(2 ^ 11 : ℝ)))) +
      idealPVHitProb rel sim pv₀.toProgram +
      idealPVHitProb rel sim pv₁.toProgram +
      (Game.advantage
        (idealPVGame rel sim pv₀.toProgram)
        (idealPVGame rel sim pv₁.toProgram) : ℝ) := by
  intro qP qH
  have hmain := voleAct653_unlinkability_of_prefixUnpredictableZK
    pv₀ pv₁ hrounds hP₀ hV₀ hF₀ hP₁ hV₁ hF₁ hzk
  have hem : epsZkBound qP qH 105 17 epsPrf em128fOpeningSuccessProb ≤
      epsSeed qP qH + epsFresh qP qH + (qP : ℝ) * 138 * epsPrf +
        (qP : ℝ) * ((2 : ℝ)⁻¹ ^ 128 + Real.exp (-(2 ^ 11 : ℝ))) :=
    epsZkBound_em128f_le qP qH epsPrf
  linarith

/-! ### 4. Sharp witness-order (`t`-first) and abort-guard necessity corollaries for `VOLE-ACT` -/

/-- **Sharp `t`-first witness-order necessity corollary**:
placing the `64`-bit balance `t` before the `64`-bit trailing randomness prefix in the `128`-bit
CRT witness prefix (at `nMult = 312`, `nMask = 35`) yields the concrete balance-prefix break
`1 - 2 ^ 64 * (2⁻¹ ^ (35 * rSub) + 2⁻¹ ^ 128) ≤ Game.advantage`, formally justifying
`SPEND_WIT_OFF_R = 0` (`r`-first) in `vole-mole-rs` (`src/act/spend.rs:22, 98-100`). -/
theorem voleAct_tFirst_crtBreak_ge {IV : Type} [Fintype IV] [DecidableEq IV]
    {kGates rSub : ℕ} (sub : Fin kGates ↪ Fin 312)
    (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin 312) (Fin (64 + 64)) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin 312 → (Fin (64 + 64) → ZMod 2))
    (active : Fin 312 → Bool) (maskInput : Fin 35 → (Fin (64 + 64) → ZMod 2))
    {t₀ t₁ : Fin 64 → ZMod 2} (hne : t₀ ≠ t₁) (rReal : Fin 64 → ZMod 2) :
    1 - (2 : ℝ) ^ 64 * ((2 : ℝ)⁻¹ ^ (35 * rSub) + (2 : ℝ)⁻¹ ^ (64 + 64)) ≤
      (Game.advantage
        (crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal false)
        (crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal true) : ℝ) :=
  crtSpendBalancePrefix_advantage_ge sub Hsub F hHF hsurj iv L0 active maskInput hne rReal

/-- **Sharp abort-guard necessity for concrete `VOLE-ACT` (unguarded break = `1`)**:
without the cross-branch non-abort guard, `balancePartitionInitAdversary` distinguishes the two
worlds of `voleActOpeningCom π` (`bound = 2 ^ 64`) with advantage `1`. -/
theorem voleAct_unguarded_balancePartition_eq_one {PK SK Sig Proof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (S : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (sys : ProverSystem Unit PK (FixedBytes 32) (FixedBytes 16) (FixedBytes 24)
      (Fin 128 → ZMod 2) Sig Proof)
    (pk : PK) (ctx : FixedBytes 16) (mkSig : FixedBytes 45 → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) :
    let tag : FixedBytes 32 → ℕ → FixedBytes 45 := fun c x => kp800ActTag2 π c ⟨false, x, 0⟩
    Game.advantage
      (unguardedUnlinkabilityExperiment (voleActOpeningCom π) (ProbComp.uniform (FixedBytes 24))
        tag S (2 ^ 64) sys (balancePartitionInitAdversary tag pk ctx mkSig) false)
      (unguardedUnlinkabilityExperiment (voleActOpeningCom π) (ProbComp.uniform (FixedBytes 24))
        tag S (2 ^ 64) sys (balancePartitionInitAdversary tag pk ctx mkSig) true) = 1 :=
  balancePartitionInit_unguarded_advantage_eq_one (voleActOpeningCom π)
    (ProbComp.uniform (FixedBytes 24)) (fun c x => kp800ActTag2 π c ⟨false, x, 0⟩) S (2 ^ 64) sys
    (by decide) pk ctx mkSig hmksig

/-- **Sharp abort-guard repair for concrete `VOLE-ACT` (guarded advantage = `0`)**:
enabling the cross-branch non-abort guard collapses `balancePartitionInitAdversary` to advantage
`0` on `voleActOpeningCom π` (`bound = 2 ^ 64`). -/
theorem voleAct_guarded_balancePartition_eq_zero {PK SK Sig Proof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (S : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (sys : ProverSystem Unit PK (FixedBytes 32) (FixedBytes 16) (FixedBytes 24)
      (Fin 128 → ZMod 2) Sig Proof)
    (pk : PK) (ctx : FixedBytes 16) (mkSig : FixedBytes 45 → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) :
    let tag : FixedBytes 32 → ℕ → FixedBytes 45 := fun c x => kp800ActTag2 π c ⟨false, x, 0⟩
    Game.advantage
      (unlinkabilityExperiment (voleActOpeningCom π) (ProbComp.uniform (FixedBytes 24))
        tag S (2 ^ 64) sys (balancePartitionInitAdversary tag pk ctx mkSig) false)
      (unlinkabilityExperiment (voleActOpeningCom π) (ProbComp.uniform (FixedBytes 24))
        tag S (2 ^ 64) sys (balancePartitionInitAdversary tag pk ctx mkSig) true) = 0 :=
  balancePartitionInit_guarded_advantage_eq_zero (voleActOpeningCom π)
    (ProbComp.uniform (FixedBytes 24)) (fun c x => kp800ActTag2 π c ⟨false, x, 0⟩) S (2 ^ 64) sys
    (by decide) pk ctx mkSig hmksig

/-! ### Non-vacuity sanity check -/

private example :
    voleAct653SpendWireLayout.Valid ∧
    voleAct653SpendWireLayout.nMask = 35 ∧
    (voleActOpeningCom (Equiv.refl (FixedBytes 100))).toScheme.Correct ∧
    (PMF.uniformOfFintype (FixedBytes 24)).map (Prod.fst ∘ voleAct653RPrefixSplit) =
      PMF.uniformOfFintype (Fin 128 → ZMod 2) :=
  ⟨voleAct653SpendWireLayout_valid, by grind,
    voleActOpeningCom_toScheme_correct _, voleAct653RPrefix_uniform⟩

end Cslib.Crypto.AnonymousToken.VoleAct
