/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.SAEPKSecurity
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Privacy and Client/Network Unlinkability Analysis of WPA3 SAE, SAEv2/SAEv3, SAE-PK, and SAE-PK+

Formalizes the passive privacy and unlinkability analysis of WPA3 SAE, `SAEv2`, `SAEv3`, SAE-PK,
and `SAE-PK+` motivated by Chen–Pan–Sanina (EUROCRYPT 2026 / IACR ePrint 2026/348, abstract
verified):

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
   hiding client identity, password, SSID, and PWE mode under DDH + MAC randomization, with the
   expected DDH advantages of the approximate-PPT reductions directly in the bound (and strict
   fixed-parameter `IsPPTOn` certificate `isPPTOn_saeTailDdhDistinguisher`).
4. **SAE-PK vs `SAE-PK+` privacy separation (`saepk_plaintext_kAp_breaks_ap_unlinkability`,
   `saepkPlus_macRand_unlinkability_le`, `saepkPlus_crossNetwork_unlinkability_le`):** Standard
   SAE-PK transmits `K_AP` in plaintext, enabling exact advantage-`1` AP/network linkability even
   under MAC randomization, whereas hardened `SAE-PK+` encrypts `(M, K_AP, KeyAuth)` under `KEK`
   and achieves full client and AP/network unlinkability.

## Model Scope

Passive unlinkability reductions assume unconstrained `commitFull` sampling (`ZMod q × ZMod q`,
within `8 / q` of RFC 7664 unit-scalar commits per session) and an injective KDF group-element
encoding `encG : G ↪ List Bool`. All DDH reductions sample scalars with fair-coin
`ProbComp.sampleModNat sampleWidth q` so strict `IsPPTOn` holds unconditionally for every prime
group order `q`, carrying an explicit `4 * (q / 2 ^ sampleWidth)` (`8 * (q / 2 ^ sampleWidth)` for
two-profile/two-session bounds) approximate-sampling term.

## References

* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Probability Turing.MultiTapeTM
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
  transcript : WPA3SAETranscript q bConfirm G
  deriving DecidableEq

/-- Completely profile-independent uniform passive SAE transcript distribution (used as the common
ideal world for cross-network and multi-session unlinkability): uniform commits, uniform confirm
tags, and an empty RO cache. -/
noncomputable def saeUniformTranscriptIdealGame [Fintype G]
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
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
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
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

private theorem avg_le_one {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ≥0)
    (hf : ∀ a, f a ≤ 1) : (Fintype.card α : ℝ≥0)⁻¹ * ∑ a : α, f a ≤ 1 := by
  have hcardNe : (Fintype.card α : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ a : α, f a ≤ (Fintype.card α : ℝ≥0) := by
    calc ∑ a : α, f a ≤ ∑ _a : α, (1 : ℝ≥0) := Finset.sum_le_sum fun a _ => hf a
      _ = (Fintype.card α : ℝ≥0) := by simp
  calc (Fintype.card α : ℝ≥0)⁻¹ * ∑ a : α, f a
      ≤ (Fintype.card α : ℝ≥0)⁻¹ * (Fintype.card α : ℝ≥0) :=
        mul_le_mul_of_nonneg_left hsum zero_le
    _ = 1 := inv_mul_cancel₀ hcardNe

private theorem advantage_bind_le_tsum_add {α : Type} (μ : PMF α) (f g : α → Game)
    (err : α → ℝ≥0) (c : ℝ≥0) (herr : ∀ a, err a ≤ 1)
    (h : ∀ a ∈ μ.support, Game.advantage (f a) (g a) ≤ err a + c) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ (∑' a, (μ a).toNNReal * err a) + c := by
  have hsum_mu : Summable (fun a => (μ a).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_err : Summable (fun a => (μ a).toNNReal * err a) :=
    NNReal.summable_coe.mp <| (NNReal.summable_coe.mpr hsum_mu).of_nonneg_of_le
      (fun _ => NNReal.coe_nonneg _)
      (fun a => by
        exact_mod_cast (by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (herr a) zero_le :
          (μ a).toNNReal * err a ≤ (μ a).toNNReal))
  have hcoe : (∑' a, μ a * ((err a + c : ℝ≥0) : ℝ≥0∞)) =
      (((∑' a, (μ a).toNNReal * err a) + c : ℝ≥0) : ℝ≥0∞) := by
    have h1 : (∑' a, μ a * ((err a + c : ℝ≥0) : ℝ≥0∞)) =
        (∑' a, (((μ a).toNNReal * err a : ℝ≥0) : ℝ≥0∞)) + (∑' a, μ a * (c : ℝ≥0∞)) := by
      rw [← tsum_add]
      refine tsum_congr fun a => ?_
      simp only [ENNReal.coe_add, mul_add, ENNReal.coe_mul,
        ENNReal.coe_toNNReal (PMF.apply_ne_top μ a)]
    rw [h1, ← ENNReal.coe_tsum hsum_err, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      ENNReal.coe_add]
  rw [← Game.closeTo_iff_advantage_le, ← hcoe]
  refine CloseTo.bind_right_tsum μ fun a ha => ?_
  exact Game.closeTo_iff_advantage_le.mpr (h a ha)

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
`saeMacRandIdealGame` with advantage at most the `Mac`-averaged approximate-PPT DDH advantage plus
`4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck`. -/
theorem sae_macRand_unlink_single_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hv : prof.variant ≠ .sae) (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof A)
        (saeMacRandIdealGame (w := w) A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
        ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
            (prof.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let f (mac : Mac) : ℝ≥0 :=
    ddhAdvantage q (prof.pweForMac p (macBytes mac))
      (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof.variant
        (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
        (prof.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩))
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
    (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)
  have hclose : CloseTo
      (ProbComp.eval (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof A))
      (ProbComp.eval (saeMacRandIdealGame (w := w) A))
      (((Fintype.card Mac : ℝ≥0)⁻¹ * ∑ mac : Mac, f mac + c : ℝ≥0) : ℝ≥0∞) := by
    rw [← tsum_uniformOfFintype_add f c]
    simp only [saeMacRandRealGame, saeMacRandIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Mac) fun mac _ => ?_
    rw [Game.closeTo_iff_advantage_le,
      ← eval_saePassiveTranscriptIdeal_eq_uniform p hv (prof.toCtx (macBytes mac)) prof.scA prof.scB
        hbConf]
    have hadv := sae_passive_transcript_adv_le (bKck := bKck) (w := w) p encG prof.variant
      (prof.toCtx (macBytes mac)) prof.scA prof.scB hcard sampleWidth (hpwe mac) hbKck
      (fun tr => A ⟨mac, tr⟩) (fun tr => hQ ⟨mac, tr⟩)
    simpa only [f, c, add_assoc] using hadv
  exact (Game.closeTo_iff_advantage_le.mp hclose).trans_eq (by dsimp only [f, c]; ring)

/-- **Cross-Network Passive Unlinkability (`SAEv2` / `SAEv3`, MAC Randomization):** distinguishing
any two arbitrary profiles `prof₁` and `prof₂` (distinct SSIDs, passwords, APs, PWE modes, or
variants in `{.saev2, .saev3}`) under MAC randomization has advantage at most the sum of their
`Mac`-averaged approximate-PPT DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q) + 2 * (qMax / 2 ^ bKck)`. -/
theorem sae_crossNetwork_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ A)
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof₂ A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac))
            (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
              (prof₁.toCtx (macBytes mac)) prof₁.scA prof₁.scB sampleWidth
              (prof₁.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac))
            (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
              (prof₂.toCtx (macBytes mac)) prof₂.scA prof₂.scB sampleWidth
              (prof₂.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  have hb₁ := sae_macRand_unlink_single_le (bKck := bKck) (w := w) p encG macBytes hcard
    sampleWidth prof₁ hv₁ hpwe₁ hbKck hbConf A hQ
  have hb₂ := sae_macRand_unlink_single_le (bKck := bKck) (w := w) p encG macBytes hcard
    sampleWidth prof₂ hv₂ hpwe₂ hbKck hbConf A hQ
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saeMacRandIdealGame (w := w) A)] using [hb₁, hb₂]

/-! #### Two-Session Shared-ROM Unlinkability -/

/-- Approximate-PPT DDH distinguisher for one SAE session embedded against an arbitrary background
RO cache `tail` (enabling compositional multi-session hybrid proofs over a shared lazy ROM),
sampling scalar masks via fair-coin `ProbComp.sampleModNat sampleWidth q`. -/
noncomputable def saeTailDdhDistinguisher (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB sampleWidth : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaANat ← ProbComp.sampleModNat sampleWidth q
  let scaBNat ← ProbComp.sampleModNat sampleWidth q
  let scaA : ZMod q := (scaANat : ZMod q)
  let scaB : ZMod q := (scaBNat : ZMod q)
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

private noncomputable def saeTailDdhDistinguisherExact (p : DragonflyParams q G)
    (encG : G ↪ List Bool) (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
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

attribute [local fun_prop] isPPTOn_sampleModNat

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saeTailDdhDistinguisher` on encoded
DDH triples `(u, v, z) : G × G × G` using fair-coin `ProbComp.sampleModNat sampleWidth q`. -/
theorem isPPTOn_saeTailDdhDistinguisher (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (encZ : ZMod q ↪ List Bool)
    (sampleWidth : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    {A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encWPA3SAETranscript encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
        sampleWidth pwe tail A t.1 t.2.1 t.2.2) := by
  have _ := computableInPolyTime_natCast_zmod (q := q) encZ
  have hrun : IsPPTOn
      (encProd (encWPA3SAETranscript encZ encG) (encMemoCache encBits encBits)) encBool
      (fun x => Prod.fst <$> ((A x.1).runState (roHandler w)).run x.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encProd encG (encProd encG encG))
      (encProd (encWPA3SAETranscript encZ encG) (encMemoCache encBits encBits))
      (fun t => do
        let scaANat ← ProbComp.sampleModNat sampleWidth q
        let scaBNat ← ProbComp.sampleModNat sampleWidth q
        let scaA : ZMod q := (scaANat : ZMod q)
        let scaB : ZMod q := (scaBNat : ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, t.1 - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, t.2.1 - scaB • pwe⟩
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        return (⟨msgA, msgB, tags.1, tags.2⟩,
          (saeKdfQueryKey encG t.2.2 kdfCtx, rawKdf) ::
            (saeConfirmCache kck inA inB rawCA rawCB ++ tail))) := by
    realize_ppt [saeKdfQueryKey, tagSaeKdf, encMemoCache]
  exact (hprep.bind hrun).congr fun t => by
    simp only [saeTailDdhDistinguisher, pmf_norm, PMF.map, Function.comp_def]

/-- Single SAE session executed on top of an arbitrary background RO cache `tail`. -/
noncomputable def saeSessionWithTailGame (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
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
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB =>
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB⟩) tail).map Prod.fst

private noncomputable def saeTailRun (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool)
    (cache : List (List Bool × List Bool)) : Game :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩) cache).map Prod.fst

private noncomputable def saeTailMidGame (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
      (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
        (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB ++
          tail)

private noncomputable def saeTailDdhInner (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (z : G) : Game :=
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
    saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
      ((saeKdfQueryKey encG z (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
        (saeConfirmCache (BitString.ofList bKck rawKdf)
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
          rawCA rawCB ++ tail))

private theorem eval_ddhReal_saeTailExact (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
      (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail
        A)) =
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A := by
  simp only [ddhRealExperiment, saeTailDdhDistinguisherExact, saeSessionWithTailGame,
    deriveSharedGroup_commitFull, ProbOracleComp.eval_runState, eval_roHandler,
    BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    saeTailDdhInner (bKck := bKck) (w := w) p encG variant ctxSTA scA scB tail A msgA msgB
      ((rA * rB) • pwe)).symm

private theorem advantage_saeTailDdhDistinguisher_exact_le (p : DragonflyParams q G)
    (encG : G ↪ List Bool) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (scA scB sampleWidth : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) (u v z : G) :
    Game.advantage
        (ProbComp.eval (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB sampleWidth pwe tail A u v z))
        (ProbComp.eval (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB pwe tail A u v z)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  simp only [saeTailDdhDistinguisher, saeTailDdhDistinguisherExact, ProbOracleComp.eval_runState,
    eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm]
  exact advantage_sampleModNat_pair_zmod_le sampleWidth fun scaA scaB =>
    saeTailDdhInner (bKck := bKck) (w := w) p encG variant ctxSTA scA scB tail A
      ⟨scaA, u - scaA • pwe⟩ ⟨scaB, v - scaB • pwe⟩ z

private theorem saeTail_hop_drop_kdf [Fact q.Prime]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (ProbComp.eval (ddhRandomExperiment q pwe
          (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe
            tail A)))
        (saeTailMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe tail A) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
  have hlhs : ProbComp.eval (ddhRandomExperiment q pwe
        (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe
          tail A)) =
      withPubShares pwe fun msgA msgB => (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA => (BitString.uniformList w).bind fun rawCB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
          ((saeKdfQueryKey encG (c • pwe)
            (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
            (saeConfirmCache (BitString.ofList bKck rawKdf)
              (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
              (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
              rawCA rawCB ++ tail)) := by
    simp only [ddhRandomExperiment, saeTailDdhDistinguisherExact, withPubShares, saeTailRun,
      ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
      ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB => ?_))
    pmf_swap
  have hmid_raw : saeTailMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe tail A =
      withPubShares pwe fun msgA msgB => (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA => (BitString.uniformList w).bind fun rawCB =>
        saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
          (saeConfirmCache (BitString.ofList bKck rawKdf)
            (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
            (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
            rawCA rawCB ++ tail) := by
    dsimp only [saeTailMidGame, withPubShares]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
      congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
    rw [← map_ofList_uniformList hbKck]
    simp only [pmf_norm, PMF.map, Function.comp_def]
    pmf_swap
  rw [hlhs, hmid_raw, ← Game.closeTo_iff_advantage_le]
  dsimp only [withPubShares]
  peel_binds rA rB scaA scaB rawKdf rawCA rawCB
  exact closeTo_drop_saeKdf_entry (w := w) p encG variant ctxSTA hpwe _ _ rawKdf _ _ (hQ _)

private theorem sae_session_drop_with_tail [Fact q.Prime] [Fintype G]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) {variant : SAEVariant} (hv : variant ≠ .sae)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) (hcard : Fintype.card G = q) (sampleWidth : ℕ)
    {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A)
        (saeUniformWithTailGame (w := w) tail A) ≤
      ddhAdvantage q pwe
          (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe tail A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let D := saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
    sampleWidth pwe tail A
  let D₀ := saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe
    tail A
  let mid := saeTailMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe tail A
  have hddh : Game.advantage
      (saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A)
      (ProbComp.eval (ddhRandomExperiment q pwe D₀)) ≤
      ddhAdvantage q pwe D + 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) :=
    (advantage_ddhReal_ddhRandomExact_le pwe _ D D₀ _
      (eval_ddhReal_saeTailExact p encG variant ctxSTA scA scB pwe tail A)
      (advantage_saeTailDdhDistinguisher_exact_le p encG variant ctxSTA scA scB sampleWidth pwe tail
        A)).trans_eq (by ring)
  have hhop1 := saeTail_hop_drop_kdf (bKck := bKck) (w := w) p encG variant ctxSTA scA scB hpwe
    hbKck tail A hQ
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
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D₀), mid] using [hddh, hhop1, hhop2]

/-- Profile-independent uniform single-session MAC-randomized passive SAE view law. -/
noncomputable def saeUniformMacRandViewLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G] :
    PMF (SAEMacRandView Mac q bConfirm G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB =>
    PMF.pure ⟨mac, ⟨msgA, msgB, cA, cB⟩⟩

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
profile-independent `saeTwoSessionIdealGame` has advantage at most the sum of the two expected
approximate-PPT `saeTailDdhDistinguisher` DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q) + 2 * (qMax / 2 ^ bKck)`. -/
theorem sae_twoSession_sharedRO_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v₁ v₂, (A v₁ v₂).IsQueryBounded qMax) :
    Game.advantage
        (saeTwoSessionRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ prof₂ A)
        (saeTwoSessionIdealGame (w := w) A) ≤
      (∑' p₂, (saeSessionSampleLaw (bKck := bKck) (w := w) p encG macBytes prof₂ p₂).toNNReal *
          ((Fintype.card Mac : ℝ≥0)⁻¹ *
            ∑ mac₁ : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac₁))
              (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
                (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB sampleWidth
                (prof₁.pweForMac p (macBytes mac₁)) p₂.2 (fun tr₁ => A ⟨mac₁, tr₁⟩ p₂.1)))) +
        (∑' v₁, (saeUniformMacRandViewLaw (Mac := Mac) (q := q) (bConfirm := bConfirm)
            (G := G) v₁).toNNReal *
          ((Fintype.card Mac : ℝ≥0)⁻¹ *
            ∑ mac₂ : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac₂))
              (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
                (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB sampleWidth
                (prof₂.pweForMac p (macBytes mac₂)) [] (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩)))) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  let μ₁ := saeUniformMacRandViewLaw (Mac := Mac) (q := q) (bConfirm := bConfirm) (G := G)
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
    (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)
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
    simpa only [mid, μ₁, saeUniformMacRandViewLaw, saeSessionSampleLaw, saeSessionWithTailGame,
      saeUniformWithTailGame, List.append_nil, pmf_norm] using hcomm
  have hideal_eq : saeTwoSessionIdealGame (w := w) A =
      μ₁.bind fun v₁ =>
        (PMF.uniformOfFintype Mac).bind fun mac₂ =>
          saeUniformWithTailGame (w := w) [] (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩) := by
    simp only [saeTwoSessionIdealGame, μ₁, saeUniformMacRandViewLaw, pmf_norm]
  have h1 : Game.advantage
      (saeTwoSessionRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ prof₂ A) mid ≤
      (∑' p₂, (saeSessionSampleLaw (bKck := bKck) (w := w) p encG macBytes prof₂ p₂).toNNReal *
        ((Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac₁ : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac₁))
            (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
              (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB sampleWidth
              (prof₁.pweForMac p (macBytes mac₁)) p₂.2 (fun tr₁ => A ⟨mac₁, tr₁⟩ p₂.1)))) + c := by
    rw [hmid_eq]
    refine advantage_bind_le_tsum_add _ _ _ _ c
      (fun _ => avg_le_one _ fun _ => Game.advantage_le_one _ _) fun p₂ _ => ?_
    rcases p₂ with ⟨v₂, cache₂⟩
    rw [← Game.closeTo_iff_advantage_le, ← tsum_uniformOfFintype_add _ c]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Mac) fun mac₁ _ => ?_
    rw [Game.closeTo_iff_advantage_le]
    simpa only [c, add_assoc] using
      sae_session_drop_with_tail (bKck := bKck) (w := w) p encG hv₁ (prof₁.toCtx (macBytes mac₁))
        prof₁.scA prof₁.scB hcard sampleWidth (hpwe₁ mac₁) hbKck hbConf cache₂
        (fun tr₁ => A ⟨mac₁, tr₁⟩ v₂) (fun _ => hQ _ _)
  have h2 : Game.advantage mid (saeTwoSessionIdealGame (w := w) A) ≤
      (∑' v₁, (μ₁ v₁).toNNReal *
        ((Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac₂ : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac₂))
            (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
              (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB sampleWidth
              (prof₂.pweForMac p (macBytes mac₂)) [] (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩)))) + c := by
    rw [hideal_eq]
    refine advantage_bind_le_tsum_add _ _ _ _ c
      (fun _ => avg_le_one _ fun _ => Game.advantage_le_one _ _) fun v₁ _ => ?_
    rw [← Game.closeTo_iff_advantage_le, ← tsum_uniformOfFintype_add _ c]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Mac) fun mac₂ _ => ?_
    rw [Game.closeTo_iff_advantage_le]
    simpa only [c, add_assoc] using
      sae_session_drop_with_tail (bKck := bKck) (w := w) p encG hv₂ (prof₂.toCtx (macBytes mac₂))
        prof₂.scA prof₂.scB hcard sampleWidth (hpwe₂ mac₂) hbKck hbConf []
        (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩) (fun _ => hQ _ _)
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
  let out ← ((A ⟨⟨msgA, msgB, cA, cB⟩, ct⟩).runState (roHandler w)).run []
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
      (ProbOracleComp.runWith (roDistHandler w) (A ⟨⟨msgA, msgB, cA, cB⟩, ct⟩) []).bind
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
simultaneously under MAC randomization, with advantage at most the `Mac`-averaged approximate-PPT
DDH advantage plus `4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek`. -/
theorem saepkPlus_macRand_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hv : prof.variant ≠ .sae) (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbConf : bConfirm ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof
          mkBundle A)
        (saePkPlusMacRandIdealGame (w := w) A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
        ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
            (prof.pweForMac p (macBytes mac)) (mkBundle mac) (fun tr => A ⟨mac, tr⟩)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  let f (mac : Mac) : ℝ≥0 :=
    ddhAdvantage q (prof.pweForMac p (macBytes mac))
      (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
        (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
        (prof.pweForMac p (macBytes mac)) (mkBundle mac) (fun tr => A ⟨mac, tr⟩))
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
    (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)
  have hclose : CloseTo
      (ProbComp.eval (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG
        macBytes prof mkBundle A))
      (ProbComp.eval (saePkPlusMacRandIdealGame (w := w) A))
      (((Fintype.card Mac : ℝ≥0)⁻¹ * ∑ mac : Mac, f mac + c : ℝ≥0) : ℝ≥0∞) := by
    rw [← tsum_uniformOfFintype_add f c]
    simp only [saePkPlusMacRandRealGame, saePkPlusMacRandIdealGame, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Mac) fun mac _ => ?_
    rw [Game.closeTo_iff_advantage_le,
      ← eval_saePkPlusIdeal_eq_uniform p hv (prof.toCtx (macBytes mac)) prof.scA prof.scB hbConf]
    have hadv := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
      prof.variant (prof.toCtx (macBytes mac)) prof.scA prof.scB hcard sampleWidth (hpwe mac) hbKdf
      hbBundle (mkBundle mac) (fun tr => A ⟨mac, tr⟩) (fun tr => hQ ⟨mac, tr⟩)
    simpa only [f, c, add_assoc] using hadv
  exact (Game.closeTo_iff_advantage_le.mp hclose).trans_eq (by dsimp only [f, c]; ring)

/-- **Cross-Network & Cross-AP Unlinkability of Hardened `SAE-PK+`:** distinguishing any two
`SAE-PK+` networks `(prof₁, mkBundle₁)` and `(prof₂, mkBundle₂)` (even with completely distinct AP
public keys `kAp₁ ≠ kAp₂` and SSIDs) has advantage at most the sum of their `Mac`-averaged
approximate-PPT DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek)`. -/
theorem saepkPlus_crossNetwork_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbConf : bConfirm ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle₁ mkBundle₂ : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof₁
          mkBundle₁ A)
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof₂
          mkBundle₂ A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac))
            (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof₁.variant
              (prof₁.toCtx (macBytes mac)) prof₁.scA prof₁.scB sampleWidth
              (prof₁.pweForMac p (macBytes mac)) (mkBundle₁ mac) (fun tr => A ⟨mac, tr⟩)) +
        (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac))
            (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof₂.variant
              (prof₂.toCtx (macBytes mac)) prof₂.scA prof₂.scB sampleWidth
              (prof₂.pweForMac p (macBytes mac)) (mkBundle₂ mac) (fun tr => A ⟨mac, tr⟩)) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)) := by
  have hb₁ := saepkPlus_macRand_unlinkability_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    macBytes hcard sampleWidth prof₁ hv₁ hpwe₁ hbKdf hbConf hbBundle mkBundle₁ A hQ
  have hb₂ := saepkPlus_macRand_unlinkability_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    macBytes hcard sampleWidth prof₂ hv₂ hpwe₂ hbKdf hbConf hbBundle mkBundle₂ A hQ
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saePkPlusMacRandIdealGame (w := w) A)] using [hb₁, hb₂]

end SAEPKPrivacySeparation

/-! ### Section 5: Concrete Privacy Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`, `qMax = 1`) -/

section Witnesses

open Cslib.Crypto.Protocols.PAKE.CPace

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

private def privMacSta : List Byte := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
private def privMacAp : List Byte := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60]

private def privMacBytes (i : Fin 4) : List Byte :=
  [⟨i.val, by omega⟩, 0x02, 0x03, 0x04, 0x05, 0x06]

private def privProf₁ : SAENetworkProfile :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "pass-one", [], privMacAp, .saev3, .hashToElement, 1, 1⟩

private def privProf₂ : SAENetworkProfile :=
  ⟨asciiBytes "HomeWiFi", asciiBytes "pass-two", [], privMacSta, .saev2, .huntingAndPecking, 1, 1⟩

private theorem privProf₁_pwe_ne_zero (m : Fin 4) :
    privProf₁.pweForMac privParamsZ7 (privMacBytes m) ≠ 0 := by
  fin_cases m <;> decide

private theorem privProf₂_pwe_ne_zero (m : Fin 4) :
    privProf₂.pweForMac privParamsZ7 (privMacBytes m) ≠ 0 := by
  fin_cases m <;> decide

/-- Non-vacuous fixed-MAC sharpness, commit-layer unlinkability, and single/two-session shared-ROM
unlinkability witnesses on `ZMod 7`, `Fin 4`, `sampleWidth = 8`, `qMax = 1` (< 1 explicit bound). -/
private example :
    let A1 : SAEMacRandView (Fin 4) 7 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let A2 : SAEMacRandView (Fin 4) 7 4 (ZMod 7) → SAEMacRandView (Fin 4) 7 4 (ZMod 7) →
        FunctionOracleComp Unit Bool :=
      fun _ _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    Game.advantage
        (fixedMacSameClientGame (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ())
          macEqualityDistinguisher)
        (fixedMacTwoClientsGame (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ())
          macEqualityDistinguisher) =
      1 - (Fintype.card (Fin 4) : ℝ≥0)⁻¹ ∧
    macRandCommitFullLaw 7 (fun m : Fin 4 => privProf₁.pweForMac privParamsZ7 (privMacBytes m)) =
      macRandCommitFullLaw 7
        (fun m : Fin 4 => privProf₂.pweForMac privParamsZ7 (privMacBytes m)) ∧
    Experiment.advantage
        (saeMacRandRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits privMacBytes privProf₁
          A1)
        (saeMacRandRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits privMacBytes privProf₂
          A1) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    Game.advantage
        (saeTwoSessionRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits privMacBytes
          privProf₁ privProf₂ A2)
        (saeTwoSessionIdealGame (w := 8) A2) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    (8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) < 1) := by
  intro A1 A2
  have hQ1 : ∀ v, (A1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQ2 : ∀ v₁ v₂, (A2 v₁ v₂).IsQueryBounded 1 := fun _ _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hddh1 (prof : SAENetworkProfile) (m : Fin 4) :
      ddhAdvantage 7 (prof.pweForMac privParamsZ7 (privMacBytes m))
        (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits prof.variant
          (prof.toCtx (privMacBytes m)) prof.scA prof.scB 8
          (prof.pweForMac privParamsZ7 (privMacBytes m)) (fun tr => A1 ⟨m, tr⟩)) = 0 := by
    simp only [A1, ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeTranscriptDdhDistinguisher, saeDdhDistinguisher, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      eval_roHandler, pmf_norm, PMF.bind_const, Game.advantage_self]
  have hddh2 (prof : SAENetworkProfile) (m : Fin 4) (tail : List (List Bool × List Bool)) :
      ddhAdvantage 7 (prof.pweForMac privParamsZ7 (privMacBytes m))
        (saeTailDdhDistinguisher (bKck := 4) (bConfirm := 4) (w := 8) privParamsZ7 privEncZ7Bits
          prof.variant (prof.toCtx (privMacBytes m)) prof.scA prof.scB 8
          (prof.pweForMac privParamsZ7 (privMacBytes m)) tail
          (fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false)) = 0 := by
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeTailDdhDistinguisher, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hcross := sae_crossNetwork_unlinkability_le (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits
    privMacBytes (ZMod.card 7) 8 privProf₁ privProf₂ (by decide) (by decide) privProf₁_pwe_ne_zero
    privProf₂_pwe_ne_zero (by decide) (by decide) A1 hQ1
  simp only [hddh1, Finset.sum_const_zero, mul_zero, zero_add] at hcross
  have htwo := sae_twoSession_sharedRO_unlinkability_le (bKck := 4) (w := 8) privParamsZ7
    privEncZ7Bits privMacBytes (ZMod.card 7) 8 privProf₁ privProf₂ (by decide) (by decide)
    privProf₁_pwe_ne_zero privProf₂_pwe_ne_zero (by decide) (by decide) A2 hQ2
  simp only [A2, hddh2, Finset.sum_const_zero, mul_zero, tsum_zero, zero_add] at htwo
  exact ⟨
    not_unlinkable_without_mac_randomization (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ()),
    sae_commit_unlinkable_of_mac_randomization 7 (ZMod.card 7) _ _ privProf₁_pwe_ne_zero
      privProf₂_pwe_ne_zero,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hcross,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using htwo,
    by norm_num⟩

/-- Non-vacuous SAE-PK vs `SAE-PK+` AP-unlinkability separation witness on `ZMod 7`, `Fin 4`,
`sampleWidth = 8`, `qMax = 1` (< 1 explicit bound for `SAE-PK+`, exact `1` break for SAE-PK). -/
private example :
    let ctxSta : SAESessionCtx :=
      ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [], privMacSta, privMacAp, .sta⟩
    let secA : CommitSecrets 7 := ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩
    let secB : CommitSecrets 7 := ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩
    let APk : SAEPKPlusMacRandView (Fin 4) 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let mkB₁ : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => false
    let mkB₂ : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => true
    let msgA := commit (1 : ZMod 7) secA
    let msgB := commit (1 : ZMod 7) secB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    Game.advantage
        ((ProbComp.eval (saePkApConfirm privParamsZ7 privKeySchedule privPkConfig .saev3
          ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).map
          (saePkApKeyDistinguisher [0xaa]))
        ((ProbComp.eval (saePkApConfirm privParamsZ7 privKeySchedule privPkConfig .saev3
          ctxSta.peerCtx kck kek 1 msgB msgA [0x43] [0xbb] [true])).map
          (saePkApKeyDistinguisher [0xaa])) = 1 ∧
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          privMacBytes privProf₁ mkB₁ APk)
        (saePkPlusMacRandRealGame (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          privMacBytes privProf₂ mkB₂ APk) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    (8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) < 1) := by
  intro ctxSta secA secB APk mkB₁ mkB₂ msgA msgB kck kek
  have hQPk : ∀ v, (APk v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hddhPk (prof : SAENetworkProfile)
      (mkB : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4) (m : Fin 4) :
      ddhAdvantage 7 (prof.pweForMac privParamsZ7 (privMacBytes m))
        (saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          prof.variant (prof.toCtx (privMacBytes m)) prof.scA prof.scB 8
          (prof.pweForMac privParamsZ7 (privMacBytes m)) (mkB m) (fun tr => APk ⟨m, tr⟩)) = 0 := by
    simp only [APk, ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saePkPlusDdhDistinguisher, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hpk := saepkPlus_crossNetwork_unlinkability_le (bKck := 4) (bKek := 4) (w := 8) privParamsZ7
    privEncZ7Bits privMacBytes (ZMod.card 7) 8 privProf₁ privProf₂ (by decide) (by decide)
    privProf₁_pwe_ne_zero privProf₂_pwe_ne_zero (by decide) (by decide) (by decide) mkB₁ mkB₂ APk
    hQPk
  simp only [hddhPk, Finset.sum_const_zero, mul_zero, zero_add] at hpk
  exact ⟨
    saepk_plaintext_kAp_breaks_ap_unlinkability privParamsZ7 privKeySchedule privPkConfig .saev3
      .saev3 ctxSta.peerCtx ctxSta.peerCtx kck kck kek kek 1 1 msgB msgA msgB msgA
      [0x42] [0x43] [0xaa] [0xbb] [true] [true] (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hpk,
    by norm_num⟩

/-- Checked concrete `IsPPTOn` witness on odd prime `ZMod 7` (`sampleWidth = 8`), proving
non-vacuity of `isPPTOn_saeTailDdhDistinguisher`. -/
private example :
    let ctxSta : SAESessionCtx :=
      ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [],
        [0x01, 0x02, 0x03, 0x04, 0x05, 0x06], [0x10, 0x20, 0x30, 0x40, 0x50, 0x60], .sta⟩
    let A0 : WPA3SAETranscript 7 4 (ZMod 7) → FunctionOracleComp Unit Bool := fun _ => pure false
    IsPPTOn (encProd privEncZ7Bits (encProd privEncZ7Bits privEncZ7Bits)) encBool
      (fun t => saeTailDdhDistinguisher (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits .saev3
        ctxSta 1 1 8 (1 : ZMod 7) [] A0 t.1 t.2.1 t.2.2) := by
  intro ctxSta A0
  exact isPPTOn_saeTailDdhDistinguisher (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits .saev3
    ctxSta 1 1 privEncZ7Bits 8 (1 : ZMod 7) []
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.const false).isOraclePPTOn

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
