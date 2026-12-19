/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.SAEPKSecurity
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Privacy and Client/Network Unlinkability Analysis of WPA3 SAE, SAEv2/SAEv3, SAE-PK, and SAE-PK+

Formalizes the privacy and unlinkability analysis of WPA3 SAE, `SAEv2`, `SAEv3`, SAE-PK, and
`SAE-PK+` (Chen–Pan–Sanina, EUROCRYPT 2026 / IACR ePrint 2026/348):

1. **Sharpness without MAC randomization (`not_unlinkable_without_mac_randomization`):** If a
   client reuses a fixed hardware MAC address drawn uniformly from a finite `Mac` space across two
   sessions, the 0-query passive distinguisher `macEqualityDistinguisher` separates same-client
   sessions from two independent clients with **exact advantage `1 - 1 / |Mac|`** across every SAE
   and SAE-PK variant.
2. **Unconditional commit-layer unlinkability under MAC randomization
   (`sae_commit_unlinkable_of_mac_randomization`,
   `sae_commit_unit_unlinkable_of_mac_randomization`):** With fresh randomized MACs per session,
   prime-order full Dragonfly commits have **zero** statistical distance across arbitrary distinct
   networks/passwords (and RFC 7664 unit-scalar commits stay within `8 / q`).
3. **Single-session and two-session shared-ROM unlinkability under MAC randomization
   (`sae_macRand_unlink_single_le`, `sae_crossNetwork_unlinkability_le`,
   `sae_twoSession_sharedRO_unlinkability_le`):** In `.saev2` and `.saev3` (where STA and AP
   confirm inputs are unconditionally distinct via `saeConfirmInputs_ne_of_ne_sae`), full passive
   transcripts—even across **two sessions sharing a single lazy random oracle**—are
   computationally indistinguishable from a completely profile-independent uniform ideal game,
   hiding client identity, password, SSID, and PWE mode under DDH + MAC randomization.
4. **SAE-PK vs `SAE-PK+` privacy separation (`saepk_plaintext_kAp_breaks_ap_unlinkability`,
   `saepkPlus_macRand_unlinkability_le`, `saepkPlus_crossNetwork_unlinkability_le`):** Standard
   SAE-PK transmits `K_AP` in plaintext, enabling exact advantage-`1` AP/network linkability even
   under MAC randomization, whereas hardened `SAE-PK+` encrypts `(M, K_AP, KeyAuth)` under `KEK`
   and achieves full client and AP/network unlinkability.

## References

* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Probability
open scoped ENNReal NNReal

/-! ### Section 1: Network Profiles and Fixed-MAC Linkability Separation -/

/-- Wi-Fi network / client session profile for WPA3 SAE privacy experiments. -/
structure SAENetworkProfile where
  /-- Network SSID bytes. -/
  ssid : List Byte
  /-- Pre-shared password bytes. -/
  password : List Byte
  /-- Optional password identifier bytes. -/
  passwordId : List Byte
  /-- Access point MAC address (BSSID). -/
  apMac : List Byte
  /-- Protocol variant (`.sae`, `.saev2`, or `.saev3`). -/
  variant : SAEVariant
  /-- PWE derivation mode (`.huntingAndPecking` or `.hashToElement`). -/
  mode : PWEMode
  /-- STA send-confirm counter. -/
  scA : ℕ
  /-- AP send-confirm counter. -/
  scB : ℕ
  deriving DecidableEq

/-- Build the STA `SAESessionCtx` for `prof` using client MAC bytes `staMac`. -/
def SAENetworkProfile.toCtx (prof : SAENetworkProfile) (staMac : List Byte) : SAESessionCtx :=
  ⟨prof.ssid, prof.password, prof.passwordId, staMac, prof.apMac, .sta⟩

/-- Derive the session PWE for `prof` and client MAC bytes `staMac`. -/
def SAENetworkProfile.pweForMac {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (prof : SAENetworkProfile) (p : DragonflyParams q G) (staMac : List Byte) : G :=
  derivePWE p prof.mode prof.ssid prof.password prof.passwordId staMac prof.apMac

section FixedMacSeparation

/-- Two-session same-client game **without** MAC randomization: draws ONE hardware MAC
`mac ← U(Mac)` and runs both sessions under the same `mac`. -/
noncomputable def fixedMacSameClientGame {Mac τ : Type} [Fintype Mac] [Nonempty Mac]
    (run₁ run₂ : Mac → PMF τ) (D : (Mac × τ) → (Mac × τ) → Bool) : Game :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (run₁ mac).bind fun t₁ =>
      (run₂ mac).bind fun t₂ =>
        PMF.pure (D (mac, t₁) (mac, t₂))

/-- Two-session two-independent-clients game **without** MAC randomization: draws two independent
MACs `mac₁, mac₂ ← U(Mac)` and runs session 1 under `mac₁` and session 2 under `mac₂`. -/
noncomputable def fixedMacTwoClientsGame {Mac τ : Type} [Fintype Mac] [Nonempty Mac]
    (run₁ run₂ : Mac → PMF τ) (D : (Mac × τ) → (Mac × τ) → Bool) : Game :=
  (PMF.uniformOfFintype Mac).bind fun mac₁ =>
    (PMF.uniformOfFintype Mac).bind fun mac₂ =>
      (run₁ mac₁).bind fun t₁ =>
        (run₂ mac₂).bind fun t₂ =>
          PMF.pure (D (mac₁, t₁) (mac₂, t₂))

/-- 0-query passive distinguisher checking whether two observed sessions share the same client MAC.
-/
def macEqualityDistinguisher {Mac τ : Type} [DecidableEq Mac] (v₁ v₂ : Mac × τ) : Bool :=
  decide (v₁.1 = v₂.1)

/-- **Sharpness Without MAC Randomization:** for ANY per-session transcript distributions
`(run₁, run₂)` (covering `.sae`, `.saev2`, `.saev3`, SAE-PK, and `SAE-PK+`), reusing a fixed client
MAC drawn uniformly from `Mac` allows the 0-query distinguisher `macEqualityDistinguisher` to
separate same-client sessions from two independent clients with **exact advantage
`1 - 1 / |Mac|`**. -/
theorem not_unlinkable_without_mac_randomization {Mac τ : Type} [Fintype Mac] [Nonempty Mac]
    [DecidableEq Mac] (run₁ run₂ : Mac → PMF τ) :
    Game.advantage (fixedMacSameClientGame run₁ run₂ macEqualityDistinguisher)
        (fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher) =
      1 - (Fintype.card Mac : ℝ≥0)⁻¹ := by
  have hsame : fixedMacSameClientGame run₁ run₂ macEqualityDistinguisher = PMF.pure true := by
    simp only [fixedMacSameClientGame, macEqualityDistinguisher, decide_true, PMF.bind_const]
  have htwo_eq : fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher =
      (PMF.uniformOfFintype Mac).bind fun m₁ =>
        (PMF.uniformOfFintype Mac).map fun m₂ => decide (m₂ = m₁) := by
    simp only [fixedMacTwoClientsGame, macEqualityDistinguisher, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun m₁ => congrArg _ (funext fun m₂ => ?_))
    have hconst : ∀ (t₁ t₂ : τ),
        PMF.pure (decide ((m₁, t₁).1 = (m₂, t₂).1)) = PMF.pure (decide (m₂ = m₁)) := fun _ _ => by
      simp [eq_comm]
    simp only [hconst, PMF.bind_const]
  have htwo_true : (fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher) true =
      (Fintype.card Mac : ℝ≥0∞)⁻¹ := by
    rw [htwo_eq, PMF.bind_apply]
    simp only [PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, tsum_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  have hp1 : Game.succProbability (fixedMacSameClientGame run₁ run₂ macEqualityDistinguisher) =
      1 := by
    simp [hsame, Game.succProbability]
  have hp2 : Game.succProbability (fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher) =
      (Fintype.card Mac : ℝ≥0)⁻¹ := by
    apply ENNReal.coe_injective
    rw [Game.coe_succProbability_ennreal, htwo_true,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  have hle : (Fintype.card Mac : ℝ≥0)⁻¹ ≤ 1 := by
    have hcard : (1 : ℝ≥0) ≤ (Fintype.card Mac : ℝ≥0) := by
      exact_mod_cast Fintype.card_pos (α := Mac)
    exact inv_le_one_of_one_le₀ hcard
  apply NNReal.eq
  rw [Game.coe_advantage, hp1, hp2, NNReal.coe_sub hle, NNReal.coe_one]
  exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))

end FixedMacSeparation

/-! ### Section 2: Unconditional Commit-Layer Unlinkability Under MAC Randomization -/

section CommitUnlinkability

/-- Single-session MAC-randomized full Dragonfly commit distribution `(mac, msgA, msgB)`. -/
noncomputable def macRandCommitFullLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] (q : ℕ)
    [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G] (pweOf : Mac → G) :
    PMF (Mac × CommitMsg q G × CommitMsg q G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (passiveCommitFullLaw q (pweOf mac)).map fun msgs => (mac, msgs)

/-- Single-session MAC-randomized RFC 7664 unit-scalar Dragonfly commit distribution. -/
noncomputable def macRandCommitUnitLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] (q : ℕ)
    [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] (pweOf : Mac → G) :
    PMF (Mac × CommitMsg q G × CommitMsg q G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (passiveCommitUnitLaw q (pweOf mac)).map fun msgs => (mac, msgs)

/-- **Unconditional Full-Commit Unlinkability Under MAC Randomization:** for any two networks or
client profiles with nonzero PWE maps `pweOf₁, pweOf₂ : Mac → G`, fresh MAC randomization yields
identically distributed `(mac, msgA, msgB)` commit views (`0` statistical distance). -/
theorem sae_commit_unlinkable_of_mac_randomization (q : ℕ) [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (hcard : Fintype.card G = q) {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (pweOf₁ pweOf₂ : Mac → G) (h₁ : ∀ m, pweOf₁ m ≠ 0) (h₂ : ∀ m, pweOf₂ m ≠ 0) :
    macRandCommitFullLaw q pweOf₁ = macRandCommitFullLaw q pweOf₂ := by
  simp only [macRandCommitFullLaw]
  refine congrArg _ (funext fun mac => ?_)
  rw [passiveCommitFullLaw_eq_of_ne_zero q hcard (h₁ mac) (h₂ mac)]

/-- **Unit-Scalar Commit Unlinkability Under MAC Randomization:** under RFC 7664 unit-scalar
sampling, MAC-randomized commit views across arbitrary nonzero PWE maps stay within `8 / q`. -/
theorem sae_commit_unit_unlinkable_of_mac_randomization (q : ℕ) [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (hcard : Fintype.card G = q) {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (pweOf₁ pweOf₂ : Mac → G) (h₁ : ∀ m, pweOf₁ m ≠ 0) (h₂ : ∀ m, pweOf₂ m ≠ 0) :
    CloseTo (macRandCommitUnitLaw q pweOf₁) (macRandCommitUnitLaw q pweOf₂)
      (8 * (q : ℝ≥0∞)⁻¹) := by
  simp only [macRandCommitUnitLaw]
  refine CloseTo.bind_right (PMF.uniformOfFintype Mac) fun mac _ => ?_
  exact (closeTo_passiveCommitUnitLaw_of_ne_zero q hcard (h₁ mac) (h₂ mac)).map
    (fun msgs => (mac, msgs))

end CommitUnlinkability

/-! ### Section 3: Single-Session and Two-Session Shared-ROM Unlinkability (SAE / SAEv2 / SAEv3) -/

section SharedROMUnlinkability

variable {q bKck bConfirm w : ℕ} [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- In `.saev2` and `.saev3`, the STA and AP Confirm inputs are unconditionally distinct for every
pair of commits and counters (because `ctxSTA.role = .sta ≠ .ap = ctxSTA.peerCtx.role`). -/
theorem saeConfirmInputs_ne_of_ne_sae (p : DragonflyParams q G) {variant : SAEVariant}
    (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (msgA msgB : CommitMsg q G) :
    bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA) ≠
      bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB) := by
  intro hbits
  have hbytes : saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA =
      saeConfirmInput p variant ctxSTA scA msgA msgB := by
    have h1 := congrArg bitsToBytesBE? hbits
    simpa only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] using h1
  cases variant with
  | sae => exact hv rfl
  | saev2 =>
    have hinj := saeConfirmInput_saev2_injective p hbytes
    exact SAERole.dual_ne_self ctxSTA.role hinj.2.2.2.2.2
  | saev3 =>
    have hinj := saeConfirmInput_saev3_injective p hbytes
    exact SAERole.dual_ne_self ctxSTA.role hinj.2.2.2.2.2.1

/-- Observed passive SAE session view under MAC randomization: `(staMac, transcript)`. -/
structure SAEMacRandView (Mac : Type) (q bConfirm : ℕ) (G : Type) where
  /-- Freshly randomized client MAC address. -/
  staMac : Mac
  /-- Passive SAE commit and confirm transcript. -/
  transcript : SAEPassiveTranscriptView q bConfirm G
  deriving DecidableEq

/-- Completely profile-independent uniform passive SAE transcript distribution (used as the common
ideal world for cross-network and multi-session unlinkability): uniform commits, uniform confirm
tags, and an empty RO cache. -/
noncomputable def saeUniformTranscriptIdealGame [Fintype G]
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let cA ← sampleBits bConfirm
  let cB ← sampleBits bConfirm
  let out ← ((A ⟨msgA, msgB, cA, cB⟩).runState (roHandler w)).run []
  return out.1

private theorem bind_saeConfirmTags_eq_uniform {α : Type*} (p : DragonflyParams q G)
    {variant : SAEVariant} (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (hbConf : bConfirm ≤ w) (msgA msgB : CommitMsg q G)
    (f : BitString bConfirm → BitString bConfirm → PMF α) :
    ((BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
        let tags := saeConfirmTags bConfirm
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB
        f tags.1 tags.2) =
    ((PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
      (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB => f cA cB) := by
  have hne := saeConfirmInputs_ne_of_ne_sae p hv ctxSTA scA scB msgA msgB
  simp only [saeConfirmTags, hne, ↓reduceIte, ← map_ofList_uniformList hbConf, pmf_norm, PMF.map,
    Function.comp_def]

private theorem eval_saePassiveTranscriptIdeal_eq_uniform [Fintype G] (p : DragonflyParams q G)
    {variant : SAEVariant} (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (hbConf : bConfirm ≤ w)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A) =
      ProbComp.eval (saeUniformTranscriptIdealGame (w := w) A) := by
  have hsample : ProbComp.eval (sampleBits bConfirm) =
      PMF.uniformOfFintype (BitString bConfirm) := by
    simpa only [sampleBits, ProbComp.eval_map, BitString.eval_sampleList] using
      map_ofList_uniformList (m := bConfirm) (w := bConfirm) le_rfl
  simp only [saePassiveTranscriptIdealGame, saeUniformTranscriptIdealGame,
    ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform,
    hsample, pmf_norm]
  refine congrArg _ (funext fun msgA => congrArg _ (funext fun msgB => ?_))
  exact bind_saeConfirmTags_eq_uniform p hv ctxSTA scA scB hbConf msgA msgB (fun cA cB =>
    (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB⟩) []).bind
      fun a => PMF.pure a.1)

/-- Single-session MAC-randomized passive SAE game for profile `prof`. -/
noncomputable def saeMacRandRealGame {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let mac ← ProbComp.uniform Mac
  saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac))
    (fun tr => A ⟨mac, tr⟩)

/-- Profile-independent ideal single-session MAC-randomized game: uniform `mac`, uniform commits,
uniform confirm tags, empty RO cache. -/
noncomputable def saeMacRandIdealGame {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G]
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let mac ← ProbComp.uniform Mac
  saeUniformTranscriptIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)

/-- **Single-Session MAC-Randomized Unlinkability (`SAEv2` / `SAEv3`):** for any profile `prof`
with `prof.variant ≠ .sae` and nonzero derived PWEs, a `qMax`-query passive ROM adversary
distinguishes `saeMacRandRealGame prof` from the completely profile-independent
`saeMacRandIdealGame` with advantage at most `ddhBound + qMax / q + qMax / 2 ^ bKck`. -/
theorem sae_macRand_unlink_single_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (prof : SAENetworkProfile) (hv : prof.variant ≠ .sae)
    (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax)
    {ddhBound : ℝ≥0}
    (hDdh : ∀ mac : Mac,
      ddhAdvantage q (prof.pweForMac p (macBytes mac))
        (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof.variant
          (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac))
          (fun tr => A ⟨mac, tr⟩)) ≤ ddhBound) :
    Experiment.advantage
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof A)
        (saeMacRandIdealGame (w := w) A) ≤
      ddhBound + (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  rw [Experiment.advantage, ← Game.closeTo_iff_advantage_le]
  simp only [saeMacRandRealGame, saeMacRandIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine CloseTo.bind_right (PMF.uniformOfFintype Mac) fun mac _ => ?_
  rw [Game.closeTo_iff_advantage_le,
    ← eval_saePassiveTranscriptIdeal_eq_uniform p hv (prof.toCtx (macBytes mac)) prof.scA prof.scB
      hbConf]
  have hadv := sae_passive_transcript_adv_le (bKck := bKck) (w := w) p encG prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB hcard (hpwe mac) hbKck
    (fun tr => A ⟨mac, tr⟩) (fun tr => hQ ⟨mac, tr⟩)
  exact hadv.trans (add_le_add (add_le_add (hDdh mac) le_rfl) le_rfl)

/-- **Cross-Network Passive Unlinkability (`SAEv2` / `SAEv3`, MAC Randomization):** distinguishing
any two arbitrary profiles `prof₁` and `prof₂` (distinct SSIDs, passwords, APs, PWE modes, or
variants in `{.saev2, .saev3}`) under MAC randomization has advantage at most
`ddhBound₁ + ddhBound₂ + 2 * qMax / q + 2 * qMax / 2 ^ bKck`. -/
theorem sae_crossNetwork_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax)
    {ddhBound₁ ddhBound₂ : ℝ≥0}
    (hDdh₁ : ∀ mac : Mac,
      ddhAdvantage q (prof₁.pweForMac p (macBytes mac))
        (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
          (prof₁.toCtx (macBytes mac)) prof₁.scA prof₁.scB (prof₁.pweForMac p (macBytes mac))
          (fun tr => A ⟨mac, tr⟩)) ≤ ddhBound₁)
    (hDdh₂ : ∀ mac : Mac,
      ddhAdvantage q (prof₂.pweForMac p (macBytes mac))
        (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
          (prof₂.toCtx (macBytes mac)) prof₂.scA prof₂.scB (prof₂.pweForMac p (macBytes mac))
          (fun tr => A ⟨mac, tr⟩)) ≤ ddhBound₂) :
    Experiment.advantage
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ A)
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof₂ A) ≤
      ddhBound₁ + ddhBound₂ +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  have hb₁ := sae_macRand_unlink_single_le (bKck := bKck) (w := w) p encG macBytes hcard prof₁
    hv₁ hpwe₁ hbKck hbConf A hQ hDdh₁
  have hb₂ := sae_macRand_unlink_single_le (bKck := bKck) (w := w) p encG macBytes hcard prof₂
    hv₂ hpwe₂ hbKck hbConf A hQ hDdh₂
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saeMacRandIdealGame (w := w) A)] using [hb₁, hb₂]

/-! #### Two-Session Shared-ROM Unlinkability -/

/-- DDH distinguisher for one SAE session embedded against an arbitrary background RO cache
`tail` (enabling compositional multi-session hybrid proofs over a shared lazy ROM). -/
noncomputable def saeTailDdhDistinguisher (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saeConfirmCache kck inA inB rawCA rawCB ++ tail)
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run initCache
  return out.1

/-- Single SAE session executed on top of an arbitrary background RO cache `tail`. -/
noncomputable def saeSessionWithTailGame (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    (saeConfirmCache kck inA inB rawCA rawCB ++ tail)
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩) initCache).map
    Prod.fst

/-- Profile-independent uniform SAE session on top of an arbitrary background RO cache `tail`. -/
noncomputable def saeUniformWithTailGame [Fintype G] (tail : List (List Bool × List Bool))
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB =>
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB⟩) tail).map Prod.fst

private noncomputable def saeTailRun (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool)
    (cache : List (List Bool × List Bool)) : Game :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩) cache).map Prod.fst

private noncomputable def saeTailMidGame (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
      (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
        (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB ++
          tail)

private theorem sae_session_drop_with_tail [Fact q.Prime] [Fintype G]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) {variant : SAEVariant} (hv : variant ≠ .sae)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) (hcard : Fintype.card G = q)
    {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (tail : List (List Bool × List Bool))
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A)
        (saeUniformWithTailGame (w := w) tail A) ≤
      ddhAdvantage q pwe
        (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let D := saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A
  let mid := saeTailMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe tail A
  have hreal : ProbComp.eval (ddhRealExperiment q pwe D) =
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A := by
    simp only [ddhRealExperiment, D, saeTailDdhDistinguisher, saeSessionWithTailGame,
      deriveSharedGroup_commitFull, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
    exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
      (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
        saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
          ((saeKdfQueryKey encG ((rA * rB) • pwe)
            (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
            (saeConfirmCache (BitString.ofList bKck rawKdf)
              (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
              (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
              rawCA rawCB ++ tail))).symm
  have hhop1 : Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe D)) mid ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
    have hlhs : ProbComp.eval (ddhRandomExperiment q pwe D) =
        withPubShares pwe fun msgA msgB =>
        (BitString.uniformList w).bind fun rawKdf =>
        (BitString.uniformList w).bind fun rawCA =>
        (BitString.uniformList w).bind fun rawCB =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c =>
          saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
            ((saeKdfQueryKey encG (c • pwe)
              (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
              (saeConfirmCache (BitString.ofList bKck rawKdf)
                (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
                (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
                rawCA rawCB ++ tail)) := by
      simp only [ddhRandomExperiment, D, saeTailDdhDistinguisher, withPubShares, saeTailRun,
        ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
        ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
      refine congrArg _ (funext fun rA => congrArg _ (funext fun rB => ?_))
      pmf_swap
    have hmid_raw : mid =
        withPubShares pwe fun msgA msgB =>
        (BitString.uniformList w).bind fun rawKdf =>
        (BitString.uniformList w).bind fun rawCA =>
        (BitString.uniformList w).bind fun rawCB =>
          saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
            (saeConfirmCache (BitString.ofList bKck rawKdf)
              (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
              (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
              rawCA rawCB ++ tail) := by
      dsimp only [mid, saeTailMidGame, withPubShares]
      refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
        congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
      rw [← map_ofList_uniformList hbKck]
      simp only [pmf_norm, PMF.map, Function.comp_def]
      pmf_swap
    rw [hlhs, hmid_raw, ← Game.closeTo_iff_advantage_le]
    dsimp only [withPubShares]
    peel_binds rA rB scaA scaB rawKdf rawCA rawCB
    exact closeTo_drop_saeKdf_entry (w := w) p encG variant ctxSTA hcard hpwe _ _ rawKdf _ _ (hQ _)
  have hhop2 : Game.advantage mid (saeUniformWithTailGame (w := w) tail A) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
    have hunif : saeUniformWithTailGame (w := w) tail A =
        withPubShares pwe fun msgA msgB =>
        (BitString.uniformList w).bind fun rawCA =>
        (BitString.uniformList w).bind fun rawCB =>
          saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB tail := by
      dsimp only [saeUniformWithTailGame]
      rw [withPubShares_eq_uniform_commits hcard hpwe]
      refine congrArg (withPubShares pwe) (funext fun msgA => funext fun msgB => ?_)
      exact (bind_saeConfirmTags_eq_uniform p hv ctxSTA scA scB hbConf msgA msgB (fun cA cB =>
        (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB⟩) tail).map Prod.fst)).symm
    rw [hunif, ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
    dsimp only [mid, saeTailMidGame, withPubShares, saeTailRun]
    peel_binds rA rB scaA scaB rawCA rawCB
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      closeTo_drop_cache_entries (α := BitString bKck) w
        (fun kck => saeConfirmCache kck _ _ rawCA rawCB)
        (saeConfirmCache_subsingleton _ _ rawCA rawCB) tail _ (hQ _)
  simp only [ddhAdvantage, ← hreal]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D), mid] using [le_rfl, hhop1, hhop2]

/-- Single MAC-randomized passive SAE session sampling law producing the observed view together with
its lazy-RO cache entries `(view, cache)`. -/
noncomputable def saeSessionSampleLaw {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile) :
    PMF (SAEMacRandView Mac q bConfirm G × List (List Bool × List Bool)) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  let ctx := prof.toCtx (macBytes mac)
  let pwe := prof.pweForMac p (macBytes mac)
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p prof.variant ctx msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p prof.variant ctx prof.scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p prof.variant ctx.peerCtx prof.scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let cache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  PMF.pure (⟨mac, ⟨msgA, msgB, tags.1, tags.2⟩⟩, cache)

/-- **Two-Session Shared-ROM Real Unlinkability Game (MAC Randomization):** runs two independent
honest passive SAE sessions (for profiles `prof₁` and `prof₂`) with freshly randomized client MACs
`mac₁, mac₂ ← U(Mac)` against ONE shared lazy random oracle containing both sessions' KDF and
Confirm entries. -/
noncomputable def saeTwoSessionRealGame {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof₁ prof₂ : SAENetworkProfile)
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool) : Game :=
  (saeSessionSampleLaw (bKck := bKck) (w := w) p encG macBytes prof₂).bind fun (v₂, cache₂) =>
    (PMF.uniformOfFintype Mac).bind fun mac₁ =>
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG prof₁.variant
        (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB (prof₁.pweForMac p (macBytes mac₁))
        cache₂ (fun tr₁ => A ⟨mac₁, tr₁⟩ v₂)

/-- Completely profile-independent two-session ideal unlinkability game: fresh uniform MACs,
uniform commits and confirm tags for both sessions, and an empty shared RO cache. -/
noncomputable def saeTwoSessionIdealGame {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G]
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype Mac).bind fun mac₁ =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA₁ =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB₁ =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA₁ =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB₁ =>
  (PMF.uniformOfFintype Mac).bind fun mac₂ =>
    saeUniformWithTailGame (w := w) []
      (fun tr₂ => A ⟨mac₁, ⟨msgA₁, msgB₁, cA₁, cB₁⟩⟩ ⟨mac₂, tr₂⟩)

/-- **Two-Session Shared-ROM Client & Network Unlinkability (`SAEv2` / `SAEv3`):** against any
`qMax`-query passive adversary with access to a single shared lazy RO across two MAC-randomized
sessions `(prof₁, prof₂)`, distinguishing the two-session real view from the completely
profile-independent `saeTwoSessionIdealGame` has advantage at most
`ddhBound₁ + ddhBound₂ + 2 * qMax / q + 2 * qMax / 2 ^ bKck`. -/
theorem sae_twoSession_sharedRO_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v₁ v₂, (A v₁ v₂).IsQueryBounded qMax)
    {ddhBound₁ ddhBound₂ : ℝ≥0}
    (hDdh₁ : ∀ (mac₁ : Mac) (tail : List (List Bool × List Bool))
      (v₂ : SAEMacRandView Mac q bConfirm G),
      ddhAdvantage q (prof₁.pweForMac p (macBytes mac₁))
        (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
          (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB (prof₁.pweForMac p (macBytes mac₁))
          tail (fun tr₁ => A ⟨mac₁, tr₁⟩ v₂)) ≤ ddhBound₁)
    (hDdh₂ : ∀ (mac₂ : Mac) (v₁ : SAEMacRandView Mac q bConfirm G),
      ddhAdvantage q (prof₂.pweForMac p (macBytes mac₂))
        (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
          (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB (prof₂.pweForMac p (macBytes mac₂))
          [] (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩)) ≤ ddhBound₂) :
    Game.advantage
        (saeTwoSessionRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ prof₂ A)
        (saeTwoSessionIdealGame (w := w) A) ≤
      ddhBound₁ + ddhBound₂ +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  let μ₁ : PMF (SAEMacRandView Mac q bConfirm G) :=
    (PMF.uniformOfFintype Mac).bind fun mac₁ =>
    (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA₁ =>
    (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB₁ =>
    (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA₁ =>
    (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB₁ =>
      PMF.pure ⟨mac₁, ⟨msgA₁, msgB₁, cA₁, cB₁⟩⟩
  let mid : Game :=
    μ₁.bind fun v₁ =>
      (PMF.uniformOfFintype Mac).bind fun mac₂ =>
        saeSessionWithTailGame (bKck := bKck) (w := w) p encG prof₂.variant
          (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB (prof₂.pweForMac p (macBytes mac₂)) []
          (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩)
  have hmid_eq : mid =
      (saeSessionSampleLaw (bKck := bKck) (w := w) p encG macBytes prof₂).bind fun (v₂, cache₂) =>
        (PMF.uniformOfFintype Mac).bind fun mac₁ =>
          saeUniformWithTailGame (w := w) cache₂ (fun tr₁ => A ⟨mac₁, tr₁⟩ v₂) := by
    have hcomm := PMF.bind_comm μ₁
      (saeSessionSampleLaw (bKck := bKck) (w := w) p encG macBytes prof₂) fun v₁ p₂ =>
        (ProbOracleComp.runWith (roDistHandler w) (A v₁ p₂.1) p₂.2).map Prod.fst
    simpa only [mid, μ₁, saeSessionSampleLaw, saeSessionWithTailGame, saeUniformWithTailGame,
      List.append_nil, pmf_norm] using hcomm
  have h1 : Game.advantage
      (saeTwoSessionRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ prof₂ A) mid ≤
      ddhBound₁ + (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
    rw [hmid_eq, ← Game.closeTo_iff_advantage_le]
    dsimp only [saeTwoSessionRealGame]
    peel_binds p₂ mac₁
    rcases p₂ with ⟨v₂, cache₂⟩
    rw [Game.closeTo_iff_advantage_le]
    exact (sae_session_drop_with_tail (bKck := bKck) (w := w) p encG hv₁
      (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB hcard (hpwe₁ mac₁) hbKck hbConf cache₂
      (fun tr₁ => A ⟨mac₁, tr₁⟩ v₂) (fun _ => hQ _ _)).trans
      (add_le_add (add_le_add (hDdh₁ mac₁ cache₂ v₂) le_rfl) le_rfl)
  have h2 : Game.advantage mid (saeTwoSessionIdealGame (w := w) A) ≤
      ddhBound₂ + (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
    rw [← Game.closeTo_iff_advantage_le]
    dsimp only [mid, μ₁, saeTwoSessionIdealGame]
    simp only [pmf_norm]
    peel_binds mac₁ msgA₁ msgB₁ cA₁ cB₁ mac₂
    rw [Game.closeTo_iff_advantage_le]
    exact (sae_session_drop_with_tail (bKck := bKck) (w := w) p encG hv₂
      (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB hcard (hpwe₂ mac₂) hbKck hbConf []
      (fun tr₂ => A ⟨mac₁, ⟨msgA₁, msgB₁, cA₁, cB₁⟩⟩ ⟨mac₂, tr₂⟩) (fun _ => hQ _ _)).trans
      (add_le_add (add_le_add (hDdh₂ mac₂ _) le_rfl) le_rfl)
  game_trans [mid] using [h1, h2]

end SharedROMUnlinkability

/-! ### Section 4: SAE-PK Plaintext-`K_AP` AP-Linkability Attack vs `SAE-PK+` Full Unlinkability -/

section SAEPKPrivacySeparation

variable {q bKck bPmk bKek bConfirm bBundle w : ℕ} [NeZero q]
  {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- 0-query passive distinguisher against standard SAE-PK checking whether `payload.kAp` matches a
target AP public key `targetKAp`. -/
def saePkApKeyDistinguisher (targetKAp : List Byte)
    (payload : SAEPKConfirmPayload bConfirm) : Bool :=
  decide (payload.kAp = targetKAp)

omit [NeZero q] in
/-- **Standard SAE-PK Breaks AP/Network Unlinkability (Exact Advantage `1`):** because standard
SAE-PK transmits `kAp` in plaintext in `SAEPKConfirmPayload`, for ANY two APs with distinct public
keys `kAp₁ ≠ kAp₂` (even with freshly randomized client MACs and arbitrary modifiers/secrets), the
0-query distinguisher `saePkApKeyDistinguisher kAp₁` separates their confirm payloads with **exact
advantage `1`**. -/
theorem saepk_plaintext_kAp_breaks_ap_unlinkability (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant₁ variant₂ : SAEVariant) (ctxAP₁ ctxAP₂ : SAESessionCtx)
    (kck₁ kck₂ : BitString bKck) (kek₁ kek₂ : BitString bKek) (sc₁ sc₂ : ℕ)
    (apMsg₁ staMsg₁ apMsg₂ staMsg₂ : CommitMsg q G)
    (mod₁ mod₂ kAp₁ kAp₂ : List Byte) (sk₁ sk₂ : List Bool) (hne : kAp₁ ≠ kAp₂) :
    Game.advantage
        ((ProbComp.eval (saePkApConfirm p ks cfg variant₁ ctxAP₁ kck₁ kek₁ sc₁ apMsg₁ staMsg₁
          mod₁ kAp₁ sk₁)).map (saePkApKeyDistinguisher kAp₁))
        ((ProbComp.eval (saePkApConfirm p ks cfg variant₂ ctxAP₂ kck₂ kek₂ sc₂ apMsg₂ staMsg₂
          mod₂ kAp₂ sk₂)).map (saePkApKeyDistinguisher kAp₁)) = 1 := by
  have h1 : (ProbComp.eval (saePkApConfirm p ks cfg variant₁ ctxAP₁ kck₁ kek₁ sc₁ apMsg₁ staMsg₁
      mod₁ kAp₁ sk₁)).map (saePkApKeyDistinguisher kAp₁) = PMF.pure true := by
    simp only [saePkApConfirm, saePkApKeyDistinguisher, pmf_norm, PMF.map, Function.comp_def,
      decide_true, PMF.bind_const]
  have h2 : (ProbComp.eval (saePkApConfirm p ks cfg variant₂ ctxAP₂ kck₂ kek₂ sc₂ apMsg₂ staMsg₂
      mod₂ kAp₂ sk₂)).map (saePkApKeyDistinguisher kAp₁) = PMF.pure false := by
    simp only [saePkApConfirm, saePkApKeyDistinguisher, pmf_norm, PMF.map, Function.comp_def,
      hne.symm, decide_false, PMF.bind_const]
  rw [h1, h2]
  apply NNReal.eq
  simp [Game.succProbability]

/-- Observed passive `SAE-PK+` session view under MAC randomization: `(staMac, transcript)`. -/
structure SAEPKPlusMacRandView (Mac : Type) (q bConfirm bBundle : ℕ) (G : Type) where
  /-- Freshly randomized client MAC address. -/
  staMac : Mac
  /-- Passive `SAE-PK+` transcript including the `KEK`-wrapped `(M, K_AP, KeyAuth)` bundle. -/
  transcript : SAEPKPlusPassiveView q bConfirm bBundle G
  deriving DecidableEq

/-- Completely profile- and AP-key-independent uniform `SAE-PK+` passive ideal game. -/
noncomputable def saePkPlusUniformIdealGame [Fintype G]
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let cA ← sampleBits bConfirm
  let cB ← sampleBits bConfirm
  let ct ← sampleBits bBundle
  let out ← ((A ⟨msgA, msgB, cA, cB, ct⟩).runState (roHandler w)).run []
  return out.1

private theorem eval_saePkPlusIdeal_eq_uniform [Fintype G] (p : DragonflyParams q G)
    {variant : SAEVariant} (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (hbConf : bConfirm ≤ w)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A) =
      ProbComp.eval (saePkPlusUniformIdealGame (w := w) A) := by
  have hsampleC : ProbComp.eval (sampleBits bConfirm) =
      PMF.uniformOfFintype (BitString bConfirm) := by
    simpa only [sampleBits, ProbComp.eval_map, BitString.eval_sampleList] using
      map_ofList_uniformList (m := bConfirm) (w := bConfirm) le_rfl
  simp only [saePkPlusPassiveIdealGame, saePkPlusUniformIdealGame,
    ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform,
    hsampleC, pmf_norm]
  refine congrArg _ (funext fun msgA => congrArg _ (funext fun msgB => ?_))
  exact bind_saeConfirmTags_eq_uniform p hv ctxSTA scA scB hbConf msgA msgB (fun cA cB =>
    (ProbComp.eval (sampleBits bBundle)).bind fun ct =>
      (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB, ct⟩) []).bind
        fun a => PMF.pure a.1)

/-- Single-session MAC-randomized passive `SAE-PK+` game for profile `prof` and bundle builder
`mkBundle`. -/
noncomputable def saePkPlusMacRandRealGame {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile)
    (mkBundle : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let mac ← ProbComp.uniform Mac
  saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac)) (mkBundle mac)
    (fun tr => A ⟨mac, tr⟩)

/-- Profile- and AP-key-independent ideal MAC-randomized `SAE-PK+` game. -/
noncomputable def saePkPlusMacRandIdealGame {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G]
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let mac ← ProbComp.uniform Mac
  saePkPlusUniformIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)

/-- **Full Client and AP/Network Unlinkability of Hardened `SAE-PK+`:** unlike standard SAE-PK
(broken with advantage `1` via `saepk_plaintext_kAp_breaks_ap_unlinkability`), encrypting
`(M, K_AP, KeyAuth)` under `KEK` hides `K_AP`, `M`, `SSID`, password, and client identity
simultaneously under MAC randomization, with advantage at most
`ddhBound + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek`. -/
theorem saepkPlus_macRand_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (prof : SAENetworkProfile) (hv : prof.variant ≠ .sae)
    (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbConf : bConfirm ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax)
    {ddhBound : ℝ≥0}
    (hDdh : ∀ mac : Mac,
      ddhAdvantage q (prof.pweForMac p (macBytes mac))
        (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
          (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac))
          (mkBundle mac) (fun tr => A ⟨mac, tr⟩)) ≤ ddhBound) :
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof
          mkBundle A)
        (saePkPlusMacRandIdealGame (w := w) A) ≤
      ddhBound + (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  rw [Experiment.advantage, ← Game.closeTo_iff_advantage_le]
  simp only [saePkPlusMacRandRealGame, saePkPlusMacRandIdealGame, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine CloseTo.bind_right (PMF.uniformOfFintype Mac) fun mac _ => ?_
  rw [Game.closeTo_iff_advantage_le,
    ← eval_saePkPlusIdeal_eq_uniform p hv (prof.toCtx (macBytes mac)) prof.scA prof.scB hbConf]
  have hadv := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    prof.variant (prof.toCtx (macBytes mac)) prof.scA prof.scB hcard (hpwe mac) hbKdf hbBundle
    (mkBundle mac) (fun tr => A ⟨mac, tr⟩) (fun tr => hQ ⟨mac, tr⟩)
  exact hadv.trans (add_le_add (add_le_add (add_le_add (hDdh mac) le_rfl) le_rfl) le_rfl)

/-- **Cross-Network & Cross-AP Unlinkability of Hardened `SAE-PK+`:** distinguishing any two
`SAE-PK+` networks `(prof₁, mkBundle₁)` and `(prof₂, mkBundle₂)` (even with completely distinct AP
public keys `kAp₁ ≠ kAp₂` and SSIDs) has advantage at most
`ddhBound₁ + ddhBound₂ + 2 * (qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek)`. -/
theorem saepkPlus_crossNetwork_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbConf : bConfirm ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle₁ mkBundle₂ : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax)
    {ddhBound₁ ddhBound₂ : ℝ≥0}
    (hDdh₁ : ∀ mac : Mac,
      ddhAdvantage q (prof₁.pweForMac p (macBytes mac))
        (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof₁.variant
          (prof₁.toCtx (macBytes mac)) prof₁.scA prof₁.scB (prof₁.pweForMac p (macBytes mac))
          (mkBundle₁ mac) (fun tr => A ⟨mac, tr⟩)) ≤ ddhBound₁)
    (hDdh₂ : ∀ mac : Mac,
      ddhAdvantage q (prof₂.pweForMac p (macBytes mac))
        (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof₂.variant
          (prof₂.toCtx (macBytes mac)) prof₂.scA prof₂.scB (prof₂.pweForMac p (macBytes mac))
          (mkBundle₂ mac) (fun tr => A ⟨mac, tr⟩)) ≤ ddhBound₂) :
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof₁
          mkBundle₁ A)
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof₂
          mkBundle₂ A) ≤
      ddhBound₁ + ddhBound₂ +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)) := by
  have hb₁ := saepkPlus_macRand_unlinkability_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    macBytes hcard prof₁ hv₁ hpwe₁ hbKdf hbConf hbBundle mkBundle₁ A hQ hDdh₁
  have hb₂ := saepkPlus_macRand_unlinkability_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    macBytes hcard prof₂ hv₂ hpwe₂ hbKdf hbConf hbBundle mkBundle₂ A hQ hDdh₂
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saePkPlusMacRandIdealGame (w := w) A)] using [hb₁, hb₂]

end SAEPKPrivacySeparation

/-! ### Section 5: Concrete Privacy and Unlinkability Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`) -/

section Witnesses

open Cslib.Crypto.Protocols.PAKE.CPace Turing.MultiTapeTM

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def privEncZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def privDecZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem privDecZ7_enc (x : ZMod 7) : privDecZ7 (privEncZ7 x) = some x := by
  simp [privEncZ7, privDecZ7, x.val_lt]

private def privParamsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := privEncZ7
  encodeShared := privEncZ7
  decode := privDecZ7
  decode_encode := privDecZ7_enc
  hashPWE _ _ := 1
  hashToPT _ _ _ := 1
  deriveMacScalar _ := 1

private def privEncZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (privEncZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← privDecZ7_enc x, ← privDecZ7_enc y, h1])

private def privKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def privTrivialSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def privPkConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash _ := List.replicate 16 false
  sigScheme := privTrivialSig
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap :=
    { wrap := fun _ b => lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0]
      unwrap := fun _ c => do
        let (m, r1) ← parsePrependLen c
        let (k, r2) ← parsePrependLen r1
        let (sigB, _) ← parsePrependLen r2
        some ⟨m, k, sigB.map fun x => x != 0⟩
      unwrap_wrap := fun _ b => by
        have hdec : (b.keyAuth.map fun x => if x then (1 : Byte) else 0).map (fun x => x != 0) =
            b.keyAuth := by
          rw [List.map_map]
          have hfn : ((fun x : Byte => x != 0) ∘ fun x : Bool => if x then (1 : Byte) else 0) =
              id := by funext x; cases x <;> decide
          simp [hfn]
        have hlast : parsePrependLen (prependLen (b.keyAuth.map fun x => if x then 1 else 0)) =
            some (b.keyAuth.map (fun x => if x then 1 else 0), []) := by
          simpa only [List.append_nil] using
            parsePrependLen_append (b.keyAuth.map fun x => if x then 1 else 0) []
        simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
          parsePrependLen_append, Option.bind_some, hlast, hdec] }

private example :
    let macSta : List Byte := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
    let macAp : List Byte := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60]
    let ctxSta : SAESessionCtx :=
      ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [], macSta, macAp, .sta⟩
    let secA : CommitSecrets 7 := ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩
    let secB : CommitSecrets 7 := ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩
    let macBytes : Fin 4 → List Byte := fun i => [⟨i.val, by omega⟩, 0x02, 0x03, 0x04, 0x05, 0x06]
    let prof₁ : SAENetworkProfile :=
      ⟨asciiBytes "CafeWiFi", asciiBytes "pass-one", [], macAp, .saev3, .hashToElement, 1, 1⟩
    let prof₂ : SAENetworkProfile :=
      ⟨asciiBytes "HomeWiFi", asciiBytes "pass-two", [], macSta, .saev2, .huntingAndPecking, 1, 1⟩
    let A1 : SAEMacRandView (Fin 4) 7 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    let A2 : SAEMacRandView (Fin 4) 7 4 (ZMod 7) → SAEMacRandView (Fin 4) 7 4 (ZMod 7) →
        FunctionOracleComp Unit Bool := fun _ _ => pure false
    let APk : SAEPKPlusMacRandView (Fin 4) 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    let mkB₁ : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => false
    let mkB₂ : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => true
    let msgA := commit (1 : ZMod 7) secA
    let msgB := commit (1 : ZMod 7) secB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    Game.advantage
        (fixedMacSameClientGame (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ())
          macEqualityDistinguisher)
        (fixedMacTwoClientsGame (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ())
          macEqualityDistinguisher) =
      1 - (Fintype.card (Fin 4) : ℝ≥0)⁻¹ ∧
    macRandCommitFullLaw 7 (fun m : Fin 4 => prof₁.pweForMac privParamsZ7 (macBytes m)) =
      macRandCommitFullLaw 7 (fun m : Fin 4 => prof₂.pweForMac privParamsZ7 (macBytes m)) ∧
    Experiment.advantage
        (saeMacRandRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits macBytes prof₁ A1)
        (saeMacRandRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits macBytes prof₂ A1) ≤
      1 + 1 + 2 * (((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0)) +
        2 * (((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    Game.advantage
        (saeTwoSessionRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits macBytes prof₁
          prof₂ A2)
        (saeTwoSessionIdealGame (w := 8) A2) ≤
      1 + 1 + 2 * (((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0)) +
        2 * (((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    Game.advantage
        ((ProbComp.eval (saePkApConfirm privParamsZ7 privKeySchedule privPkConfig .saev3
          ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).map
          (saePkApKeyDistinguisher [0xaa]))
        ((ProbComp.eval (saePkApConfirm privParamsZ7 privKeySchedule privPkConfig .saev3
          ctxSta.peerCtx kck kek 1 msgB msgA [0x43] [0xbb] [true])).map
          (saePkApKeyDistinguisher [0xaa])) = 1 ∧
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          macBytes prof₁ mkB₁ APk)
        (saePkPlusMacRandRealGame (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          macBytes prof₂ mkB₂ APk) ≤
      1 + 1 + 2 * (((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0)) +
        2 * (((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 * (((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0)) := by
  intro macSta macAp ctxSta secA secB macBytes prof₁ prof₂ A1 A2 APk mkB₁ mkB₂ msgA msgB kck kek
  have hpwe₁ : ∀ m : Fin 4, prof₁.pweForMac privParamsZ7 (macBytes m) ≠ 0 := by
    intro m; fin_cases m <;> decide
  have hpwe₂ : ∀ m : Fin 4, prof₂.pweForMac privParamsZ7 (macBytes m) ≠ 0 := by
    intro m; fin_cases m <;> decide
  exact ⟨
    not_unlinkable_without_mac_randomization (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ()),
    sae_commit_unlinkable_of_mac_randomization 7 (ZMod.card 7) _ _ hpwe₁ hpwe₂,
    sae_crossNetwork_unlinkability_le (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits macBytes
      (ZMod.card 7) prof₁ prof₂ (by decide) (by decide) hpwe₁ hpwe₂ (by decide) (by decide) A1
      (qMax := 0) (fun _ => .pure _ 0) (ddhBound₁ := 1) (ddhBound₂ := 1)
      (fun _ => Game.advantage_le_one _ _) (fun _ => Game.advantage_le_one _ _),
    sae_twoSession_sharedRO_unlinkability_le (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits
      macBytes (ZMod.card 7) prof₁ prof₂ (by decide) (by decide) hpwe₁ hpwe₂ (by decide)
      (by decide) A2 (qMax := 0) (fun _ _ => .pure _ 0) (ddhBound₁ := 1) (ddhBound₂ := 1)
      (fun _ _ _ => Game.advantage_le_one _ _) (fun _ _ => Game.advantage_le_one _ _),
    saepk_plaintext_kAp_breaks_ap_unlinkability privParamsZ7 privKeySchedule privPkConfig .saev3
      .saev3 ctxSta.peerCtx ctxSta.peerCtx kck kck kek kek 1 1 msgB msgA msgB msgA
      [0x42] [0x43] [0xaa] [0xbb] [true] [true] (by decide),
    saepkPlus_crossNetwork_unlinkability_le (bKck := 4) (bKek := 4) (w := 8) privParamsZ7
      privEncZ7Bits macBytes (ZMod.card 7) prof₁ prof₂ (by decide) (by decide) hpwe₁ hpwe₂
      (by decide) (by decide) (by decide) mkB₁ mkB₂ APk (qMax := 0) (fun _ => .pure _ 0)
      (ddhBound₁ := 1) (ddhBound₂ := 1)
      (fun _ => Game.advantage_le_one _ _) (fun _ => Game.advantage_le_one _ _)⟩

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
