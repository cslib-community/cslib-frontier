/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.VoleItHSecurity
public import CslibFrontier.Crypto.Protocols.VOLE.KOSLinearHash
import CslibFrontier.Probability.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Degree-32 QuickSilver Extended Grinding, Dual-Batch RLC, and KOS Bounds

Formalizes the degree-`32` QuickSilver challenge-grinding, dual-batching, and multi-row KOS
response-graph bounds building on `CslibFrontier.Crypto.Protocols.FAEST.VoleItHSecurity` and
`CslibFrontier.Crypto.Protocols.VOLE.KOSLinearHash`:

* **Extended challenge grinding:** `extraGrindingOk` checks `wExtra` low-order zero bits on a
  `32`-bit little-endian word (`extraGrindingOk_card`, `extraGrindingMask`,
  `extraGrindingMask_and_eq_zero_iff`; an inline private witness checks the `wExtra = 32` shift-wrap
  hazard of naive `((1 : UInt32) <<< w) - 1`), and `extraGrindingDecode` pairs `grindingDecode`
  with `wExtra` extra zero bits to tighten the single-query degree-`d_zk` QuickSilver escape bound
  to `d_zk / 2 ^ (λ + wExtra)` (`extraGrindingDecode_qs_escape_le`), whose concrete arithmetic
  comparison `32 / 2 ^ (128 + 2) = 8 / 2 ^ 128 < 9 / 2 ^ 128` is recorded in
  `qs_d32_w2_escape_eq_and_lt`.
* **Ideal-commitment 5-move VOLEitH bounds:** instantiates `voleItHIdeal5MoveIOPWith_rbr_escape_le`
  (`voleItHIdeal5Move_extraGrinding_rbr_escape_le`) and
  `voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound`
  (`voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound`) with `extraGrindingDecode`.
* **Dual-batch RLC, KOS, and grinding loop:** proves exact `|F|⁻¹` false-acceptance probability for
  dual-family random linear combinations (`qs_dual_batch_falseAccept_eq_inv_card`), the concrete
  `k = 4, w = 128` KOS multi-linear-hash response-graph bound
  (`kos_d32_binaryField128_graph_failure_le`), and the exact `(1 - 2 ^ (-wTotal)) ^ M` all-fail
  probability across `M` independent grinding trials (`grindingLoop_allFail_prob_eq`).

## Scope

* **Ideal-commitment VOLEitH model:** `voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound`
  and `voleItHIdeal5Move_extraGrinding_rbr_escape_le` instantiate the ideal-commitment 5-move IOP
  of `FAEST.VoleItHSecurity`, not full BAVC-backed VOLE-in-the-Head or FAEST signatures (#4987).
* **Full-randomness KOS model:** `kos_d32_binaryField128_graph_failure_le` instantiates the
  independent `4`-row matrix hash `kosMultiLinearHash` over `BinaryField 128`, not a compact
  XOF-expanded challenge seed or FAEST's compact `VOLEHash` (#4987).
* **Single-shot, i.i.d., and `UInt32` mask models:** `extraGrindingDecode_qs_escape_le` models
  single-shot verifier rejection on a uniform `(λ + wExtra)`-bit challenge,
  `grindingLoop_allFail_prob_eq` models `M` independent uniform `wTotal`-bit trials rather than an
  explicit stateful XOF counter, and `extraGrindingMask` explicitly saturates at `32 ≤ wExtra` to
  avoid `UInt32` modular shift wraparound at `wExtra = 32` (witnessed privately below).
* **Source correspondence:** explicit-constant parameterizations motivated by [BaumBMRS2023],
  [BaumEtAl2026FAEST], [KellerOrsiniScholl2015], and [VoleMole2026] (exact source theorem locators
  are not verified).

## Main definitions

* `Cslib.Crypto.FAEST.extraGrindingOk`: `wExtra`-bit low-order zero predicate on `BitString 32`.
* `Cslib.Crypto.FAEST.extraGrindingMask`: shift-safe `32`-bit grinding bitmask on `UInt32`.
* `Cslib.Crypto.FAEST.extraGrindingDecode`: combined FAEST `grindingDecode` and `wExtra`-bit
  extended grinding challenge decoder.

## Main results

* `Cslib.Crypto.FAEST.extraGrindingOk_card`,
  `Cslib.Crypto.FAEST.extraGrindingMask_and_eq_zero_iff`: accepted word count `2 ^ (32 - wExtra)`
  and exact `UInt32` bitmask equivalence with `extraGrindingOk`.
* `Cslib.Crypto.FAEST.extraGrindingDecode_qs_escape_le`: single-query QuickSilver escape bound
  `d_zk / 2 ^ (λ + wExtra)`.
* `Cslib.Crypto.FAEST.voleItHIdeal5Move_extraGrinding_rbr_escape_le`,
  `Cslib.Crypto.FAEST.voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound`:
  ideal-commitment 5-move RBR escape and classical-ROM BCS knowledge-soundness bounds under
  `extraGrindingDecode`.
* `Cslib.Crypto.FAEST.qs_dual_batch_falseAccept_eq_inv_card`: exact `|F|⁻¹` dual-batch RLC bound.
* `Cslib.Crypto.FAEST.kos_d32_binaryField128_graph_failure_le`: `2 ^ (-512) * choose(|S|, 3)`
  `4`-row KOS response-graph bound over `BinaryField 128`.
* `Cslib.Crypto.FAEST.grindingLoop_allFail_prob_eq`: exact `(1 - 2 ^ (-wTotal)) ^ M` all-fail
  probability across `M` independent grinding trials.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head*][BaumBMRS2023], CRYPTO 2023 (locator not verified).
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], version 3.0
  (locator not verified).
* [M. Keller, E. Orsini, and P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015 (locator not verified).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026] (locator not verified).
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Extended Grinding Predicate, Cardinality, and `UInt32` Mask Safety -/

/-- Low-order `wExtra`-bit zero predicate on a `32`-bit little-endian extended grinding word. -/
@[expose] def extraGrindingOk (wExtra : ℕ) (extra : BitString 32) : Bool :=
  decide (∀ i : Fin 32, i.val < wExtra → extra i = false)

/-- Propositional characterization of `extraGrindingOk wExtra extra = true`. -/
theorem extraGrindingOk_eq_true_iff (wExtra : ℕ) (extra : BitString 32) :
    extraGrindingOk wExtra extra = true ↔ ∀ i : Fin 32, i.val < wExtra → extra i = false := by
  unfold extraGrindingOk
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Exact count of `32`-bit words passing `extraGrindingOk wExtra` when `wExtra ≤ 32`: fixing the
low `wExtra` coordinates to `false` leaves `32 - wExtra` unconstrained bits. -/
theorem extraGrindingOk_card {wExtra : ℕ} (hw : wExtra ≤ 32) :
    (Finset.univ.filter fun e : BitString 32 => extraGrindingOk wExtra e = true).card =
      2 ^ (32 - wExtra) := by
  have hgen : ∀ (n : ℕ), wExtra ≤ n → ∀ (P : BitString n → Prop) [DecidablePred P],
      (∀ e, P e ↔ ∀ i : Fin n, i.val < wExtra → e i = false) →
      (Finset.univ.filter P).card = 2 ^ (n - wExtra) := by
    intro n hn P _ hP
    let toWord : BitString (n - wExtra) → BitString n := fun hi i =>
      if h : i.val < wExtra then false else hi ⟨i.val - wExtra, by omega⟩
    let fromWord : BitString n → BitString (n - wExtra) := fun e j =>
      e ⟨wExtra + j.val, by omega⟩
    have hcard : (Finset.univ.filter P).card =
        (Finset.univ : Finset (BitString (n - wExtra))).card := by
      refine (Finset.card_nbij' toWord fromWord ?_ ?_ ?_ ?_).symm
      · intro hi _
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          (hP _).mpr fun i hiLt => by simp only [toWord, hiLt, ↓reduceDIte]⟩
      · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro hi _
        funext j
        simp only [fromWord, toWord, Nat.not_lt.mpr (Nat.le_add_right wExtra j.val), ↓reduceDIte,
          Nat.add_sub_cancel_left]
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        funext i
        by_cases hi : i.val < wExtra
        · simp only [toWord, hi, ↓reduceDIte]; exact ((hP e).mp he.2 i hi).symm
        · simp only [toWord, fromWord, hi, ↓reduceDIte]
          exact congrArg e (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi)))
    rw [hcard, Finset.card_univ, BitString.card]
  exact hgen 32 hw _ (extraGrindingOk_eq_true_iff wExtra)

/-- Shift-safe `32`-bit grinding mask selecting the low `min wExtra 32` bits of a `UInt32`.
Explicitly saturating at `32 ≤ wExtra` avoids `UInt32` modular shift wraparound at `wExtra = 32`. -/
@[expose] def extraGrindingMask (wExtra : ℕ) : UInt32 :=
  if 32 ≤ wExtra then 0xFFFFFFFF else ((1 : UInt32) <<< UInt32.ofNat wExtra) - 1

private theorem toNat_extraGrindingMask (wExtra : ℕ) :
    (extraGrindingMask wExtra).toNat = 2 ^ min wExtra 32 - 1 := by
  by_cases hw : 32 ≤ wExtra
  · simp only [extraGrindingMask, hw, ↓reduceIte, Nat.min_eq_right hw]
    decide
  · have hlt : wExtra < 32 := Nat.lt_of_not_ge hw
    have hpow : 2 ^ wExtra < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlt
    have hpos : 0 < 2 ^ wExtra := Nat.two_pow_pos wExtra
    simp only [extraGrindingMask, hw, ↓reduceIte, Nat.min_eq_left hlt.le]
    have hshift : ((1 : UInt32) <<< UInt32.ofNat wExtra).toNat = 2 ^ wExtra := by
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_one, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (lt_trans hlt (by decide : 32 < 2 ^ 32)),
        Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]
    have hle : (1 : UInt32) ≤ (1 : UInt32) <<< UInt32.ofNat wExtra := by
      rw [UInt32.le_iff_toNat_le, hshift, UInt32.toNat_one]; omega
    rw [UInt32.toNat_sub_of_le _ _ hle, hshift, UInt32.toNat_one]

/-- Masking the little-endian `UInt32` encoding of `extra : BitString 32` with
`extraGrindingMask wExtra` yields `0` if and only if `extraGrindingOk wExtra extra = true`. -/
theorem extraGrindingMask_and_eq_zero_iff (wExtra : ℕ) (extra : BitString 32) :
    (UInt32.ofNat (BitString.equivFin 32 extra : ℕ) &&& extraGrindingMask wExtra = 0) ↔
      extraGrindingOk wExtra extra = true := by
  have hval : (UInt32.ofNat (BitString.equivFin 32 extra : ℕ)).toNat =
      (BitString.equivFin 32 extra : ℕ) := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (BitString.equivFin 32 extra).isLt
  rw [← UInt32.toNat_inj, UInt32.toNat_and, UInt32.toNat_zero, hval,
    toNat_extraGrindingMask wExtra, extraGrindingOk_eq_true_iff]
  constructor
  · intro hzero i hi
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) hzero
    simp only [Nat.testBit_and, Nat.zero_testBit, BitString.testBit_equivFin,
      Nat.testBit_two_pow_sub_one, Nat.lt_min, hi, i.isLt, and_self, decide_true,
      Bool.and_true] at hbit
    exact hbit
  · intro hok
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < min wExtra 32
    · have hk32 : k < 32 := lt_of_lt_of_le hk (Nat.min_le_right _ _)
      have hkw : k < wExtra := lt_of_lt_of_le hk (Nat.min_le_left _ _)
      simp only [BitString.testBit_equivFin extra ⟨k, hk32⟩, hok ⟨k, hk32⟩ hkw, Bool.false_and]
    · simp only [decide_eq_false hk, Bool.and_false]

/-! ### 2. Extended Challenge Decoder, Escape Bound, and Ideal-Commitment VOLEitH Soundness -/

/-- Combined final-challenge decoder checking FAEST `w_grind`-bit trailing grinding via
`grindingDecode` together with `wExtra` additional all-zero grinding bits. -/
@[expose] def extraGrindingDecode {F : Type}
    (pChal : ChallengeParams) (wExtra : ℕ) (ι : BitString pChal.nonGrindingBits ↪ F)
    (cd : BitString pChal.securityBits × BitString wExtra) : Option F :=
  if decide (∀ i : Fin wExtra, cd.2 i = false) then
    grindingDecode pChal ι cd.1
  else none

/-- Single-query QuickSilver escape bound with `wExtra` extra grinding bits: for any degree-`≤ d_zk`
polynomial `P` with nonzero degree-`d_zk` coefficient and any claimed lower-degree reply vector
`a : Fin d_zk → F`, a uniform `(λ + wExtra)`-bit challenge passes both grinding checks and hits a
root of `P - qsPolySum d_zk a` with probability at most `d_zk / 2 ^ (λ + wExtra)`. -/
theorem extraGrindingDecode_qs_escape_le {F : Type} [Field F]
    {d_zk : ℕ} (pChal : ChallengeParams) (wExtra : ℕ)
    (ι : BitString pChal.nonGrindingBits ↪ F)
    {P : Polynomial F} (hdeg : P.natDegree ≤ d_zk) (hlead : P.coeff d_zk ≠ 0)
    (a : Fin d_zk → F) :
    (PMF.uniformOfFintype (BitString pChal.securityBits × BitString wExtra)).toOuterMeasure
      {cd | ∃ pt, extraGrindingDecode pChal wExtra ι cd = some pt ∧
        P.eval pt = qsPolySum d_zk a pt} ≤
      (d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra)) := by
  classical
  let hit : BitString pChal.securityBits × BitString wExtra → Prop := fun cd =>
    match extraGrindingDecode pChal wExtra ι cd with
    | some pt => P.eval pt = qsPolySum d_zk a pt
    | none => False
  have hset : {cd | ∃ pt, extraGrindingDecode pChal wExtra ι cd = some pt ∧
        P.eval pt = qsPolySum d_zk a pt} = {cd | hit cd} := by
    ext cd; simp only [Set.mem_ofPred_eq, hit]
    cases extraGrindingDecode pChal wExtra ι cd <;> simp
  let emb : BitString pChal.nonGrindingBits →
      BitString pChal.securityBits × BitString wExtra := fun c =>
    (((grindingAcceptedEquiv pChal).symm c).val, fun _ => false)
  have hemb_inj : Function.Injective emb := fun _ _ h =>
    (grindingAcceptedEquiv pChal).symm.injective (Subtype.ext (congrArg Prod.fst h))
  have hfilter : Finset.univ.filter hit =
      (Finset.univ.filter fun c : BitString pChal.nonGrindingBits =>
        P.eval (ι c) = qsPolySum d_zk a (ι c)).image emb := by
    ext ⟨c₁, c₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hit]
    constructor
    · intro hhit
      by_cases h2 : ∀ i : Fin wExtra, c₂ i = false
      · rw [extraGrindingDecode, decide_eq_true h2, ite_eq_left rfl, grindingDecode] at hhit
        by_cases h1 : grindingAccepted pChal c₁ = true
        · rw [dite_eq_left h1] at hhit
          exact ⟨grindingAcceptedEquiv pChal ⟨c₁, h1⟩, hhit,
            Prod.ext (congrArg Subtype.val ((grindingAcceptedEquiv pChal).symm_apply_apply _))
              (funext fun i => (h2 i).symm)⟩
        · rw [dite_eq_right h1] at hhit; exact hhit.elim
      · rw [extraGrindingDecode, decide_eq_false h2, ite_eq_right Bool.false_ne_true] at hhit
        exact hhit.elim
    · rintro ⟨c, hc, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hacc := ((grindingAcceptedEquiv pChal).symm c).property
      have hzero : decide (∀ i : Fin wExtra, (fun _ : Fin wExtra => false) i = false) = true :=
        decide_eq_true fun _ => rfl
      rw [extraGrindingDecode, hzero, ite_eq_left rfl, grindingDecode, dite_eq_left hacc]
      simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using hc
  have hcard_le : (Finset.univ.filter hit).card ≤ d_zk := by
    rw [hfilter, Finset.card_image_of_injective _ hemb_inj]
    exact card_filter_qsCheck_le ι hdeg hlead a
  have hdom : (Fintype.card (BitString pChal.securityBits × BitString wExtra) : ℝ≥0∞) =
      (2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra) := by
    rw [Fintype.card_prod, BitString.card, BitString.card, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [hset, PMF.toOuterMeasure_uniformOfFintype, hdom, div_eq_mul_inv]
  simp only [Set.mem_ofPred_eq]
  gcongr

/-- Concrete degree-`32`, `wExtra = 2` vs. degree-`9`, `wExtra = 0` QuickSilver escape comparison:
`32 / 2 ^ (128 + 2) = 8 / 2 ^ 128 < 9 / 2 ^ 128`. -/
theorem qs_d32_w2_escape_eq_and_lt :
    (32 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (128 + 2)) = (8 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 128) ∧
      (8 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 128) < (9 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 128) := by
  constructor
  · have h32 : (32 : ℝ≥0∞) = 8 * (2 : ℝ≥0∞) ^ 2 := by norm_num
    rw [h32, pow_add, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    have hpow_ne_zero : ((2 : ℝ≥0∞) ^ 128) ≠ 0 := by positivity
    have hpow_ne_top : ((2 : ℝ≥0∞) ^ 128) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    exact ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hpow_ne_top)
      (ENNReal.inv_ne_top.mpr hpow_ne_zero) (by norm_num : (8 : ℝ≥0∞) < 9)

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH; #4987): per-round RBR escape bound
for `voleItHIdeal5MoveIOPWith` equipped with `extraGrindingDecode` (tracking both `uTrees`
consistency and `voleItHRel`), giving `max (max ε_vh |F|⁻¹) (d_zk / 2 ^ (λ + wExtra))`. -/
theorem voleItHIdeal5Move_extraGrinding_rbr_escape_le
    {F X Y K_vh : Type} [Field F] [Fintype F]
    [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) (wExtra : ℕ)
    {H_vh : K_vh → X → Y} {ε_vh : ℝ≥0∞}
    (hU : IsUniversalHash (PMF.uniformOfFintype K_vh) H_vh ε_vh)
    (ι : BitString pChal.nonGrindingBits ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
      VoleItHChal F K_vh t (BitString pChal.securityBits × BitString wExtra)))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (hdom : voleItHDoomedWith H_vh (extraGrindingDecode pChal wExtra ι) x pref) :
    (PMF.uniformOfFintype
        (VoleItHChal F K_vh t (BitString pChal.securityBits × BitString wExtra))).toOuterMeasure
        {c | ¬ voleItHGoodStepWith H_vh (extraGrindingDecode pChal wExtra ι) x pref π c} ≤
      max (max ε_vh (Fintype.card F : ℝ≥0∞)⁻¹)
        ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra))) :=
  voleItHIdeal5MoveIOPWith_rbr_escape_le hU (extraGrindingDecode pChal wExtra ι)
    (fun hdeg hlead a => extraGrindingDecode_qs_escape_le pChal wExtra ι hdeg hlead a)
    x pref π hdom

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH; #4987): 5-move classical-ROM
BCS knowledge-soundness bound for `voleItHIdeal5MoveIOPWith` equipped with `extraGrindingDecode`
(instantiating `d_zk = 32, λ = 128, wExtra = 2` gives `ε_qs = 8 / 2 ^ 128`). -/
theorem voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound
    {F X Y K_vh : Type} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Y] [DecidableEq K_vh] [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) (wExtra : ℕ)
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (v0 : Fin n → F) (u0 : X)
    {encSym : VoleItHSym F X Y n τ d_zk → List Bool}
    {decSym : List Bool → VoleItHSym F X Y n τ d_zk}
    (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk) (σ : ℕ)
    {P : Cslib.OracleComp
      (BCSROMSpec (VoleItHStmt F n t d_zk)
        (VoleItHChal F K_vh t (BitString pChal.securityBits × BitString wExtra)))
      (VoleItHStmt F n t d_zk × BCSProof 2 (VoleItHSym F X Y n τ d_zk))}
    {t_MT t_FS : ℕ}
    (hMT : Cslib.OracleComp.IsCostBounded bcsMTCost P t_MT)
    (hFS : Cslib.OracleComp.IsCostBounded bcsFSCost P t_FS)
    (hPath : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ 0) :
    let ε_rbr : ℝ≥0∞ :=
      max (Fintype.card F : ℝ≥0∞)⁻¹
        ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra)))
    bcsKnowledgeSoundnessGame
        (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk)
          H_vh (extraGrindingDecode pChal wExtra ι) v0 u0)
        voleItHRel voleItHIopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) * (ε_rbr + ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal F K_vh t
            (BitString pChal.securityBits × BitString wExtra)))) +
        ((t_MT + 2 : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + 2) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound H_vh (extraGrindingDecode pChal wExtra ι)
    (fun hdeg hlead a => extraGrindingDecode_qs_escape_le pChal wExtra ι hdeg hlead a)
    v0 u0 hdec defaultSym σ hMT hFS hPath

/-! ### 3. Dual-Batch RLC, KOS `k = 4` Response-Graph Bound, and Grinding Loop -/

/-- Dual-batch QuickSilver random linear combination soundness: when batching two independent
constraint families (`m₁` residuals `r₁` and `m₂` residuals `r₂`) with independent uniform
challenges `(χ₁, χ₂) ∈ F ^ m₁ × F ^ m₂`, if either residual vector is nonzero then the combined
inner product vanishes with exact probability `|F|⁻¹`. -/
theorem qs_dual_batch_falseAccept_eq_inv_card
    {F : Type} [Field F] [Fintype F] {m₁ m₂ : ℕ}
    (r₁ : Fin m₁ → F) (r₂ : Fin m₂ → F) (hne : r₁ ≠ 0 ∨ r₂ ≠ 0) :
    (PMF.uniformOfFintype ((Fin m₁ → F) × (Fin m₂ → F))).toOuterMeasure
      {χ | (∑ i, χ.1 i * r₁ i) + (∑ j, χ.2 j * r₂ j) = 0} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let e : (Fin m₁ ⊕ Fin m₂ → F) ≃ (Fin m₁ → F) × (Fin m₂ → F) :=
    Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) F
  let r : Fin m₁ ⊕ Fin m₂ → F := Sum.elim r₁ r₂
  have ⟨k₀, hk₀⟩ : ∃ k, r k ≠ 0 := by
    rcases hne with h₁ | h₂
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h₁; exact ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h₂; exact ⟨Sum.inr j, hj⟩
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.toOuterMeasure_map_apply]
  have hpre : e ⁻¹' {χ | (∑ i, χ.1 i * r₁ i) + (∑ j, χ.2 j * r₂ j) = 0} =
      {χ | ∑ k, χ k * r k = 0} := by
    ext χ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.sum_sum_type]
    rfl
  rw [hpre, toOuterMeasure_uniform_linearComb_eq_zero hk₀, one_div]

/-- Concrete `k = 4, w = 128` KOS multi-linear-hash response-graph failure bound (idealized
independent-vector model over `BinaryField 128`, not a compact XOF-expanded challenge seed; direct
specialization of `kosMultiLinearHash_binaryField_graph_failure_le`): at most
`2 ^ (-512) * choose(|S|, 3)` for any response graph `S`. -/
theorem kos_d32_binaryField128_graph_failure_le {m : ℕ}
    {responses : List (BinaryField 128 ×
      ((Fin m → BinaryField 128) × (Fin 4 → BinaryField 128)))}
    (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin 4 → Fin m → BinaryField 128)).toOuterMeasure
      {chi | ∃ (target : KOSLine (Fin 4 → BinaryField 128))
        (p : BinaryField 128 × ((Fin m → BinaryField 128) × (Fin 4 → BinaryField 128))),
        p ∈ responses ∧ kosMultiLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosMultiLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((2 : ℝ≥0∞) ^ 512)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  kosMultiLinearHash_binaryField_graph_failure_le (w := 128) (by decide) (k := 4) hgraph

/-- Independent `M`-trial grinding-loop termination failure probability: if each of `M` independent
uniform `wTotal`-bit grinding checks accepts only on the all-zero word (probability
`2 ^ (-wTotal)`), then the probability that all `M` trials fail is `(1 - 2 ^ (-wTotal)) ^ M`. -/
theorem grindingLoop_allFail_prob_eq (wTotal M : ℕ) :
    (PMF.uniformOfFintype (Fin M → BitString wTotal)).toOuterMeasure
      {xs | ∀ j : Fin M, ∃ i : Fin wTotal, xs j i = true} =
      (1 - ((2 : ℝ≥0∞) ^ wTotal)⁻¹) ^ M := by
  let fail : BitString wTotal → Prop := fun x => ∃ i : Fin wTotal, x i = true
  have hnot_fail : Finset.univ.filter (fun x : BitString wTotal => ¬ fail x) =
      {fun _ => false} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fail,
      not_exists, Bool.not_eq_true]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hfail_card : (Finset.univ.filter fail).card = 2 ^ wTotal - 1 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString wTotal))) fail
    rw [hnot_fail, Finset.card_singleton, Finset.card_univ, BitString.card] at hsum; omega
  have hpi : (Finset.univ.filter fun xs : Fin M → BitString wTotal => ∀ j : Fin M, fail (xs j)) =
      Fintype.piFinset (fun _ : Fin M => Finset.univ.filter fail) := by
    ext xs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  have hpow_ne_zero : ((2 : ℝ≥0∞) ^ wTotal) ≠ 0 := by positivity
  have hpow_ne_top : ((2 : ℝ≥0∞) ^ wTotal) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hbase : ((2 ^ wTotal - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ wTotal)⁻¹ =
      1 - ((2 : ℝ≥0∞) ^ wTotal)⁻¹ := by
    rw [ENNReal.natCast_sub, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hpow_ne_zero),
      ENNReal.mul_inv_cancel hpow_ne_zero hpow_ne_top, one_mul]
  rw [PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq]
  change ((Finset.univ.filter fun xs : Fin M → BitString wTotal =>
      ∀ j : Fin M, fail (xs j)).card : ℝ≥0∞) *
      (Fintype.card (Fin M → BitString wTotal) : ℝ≥0∞)⁻¹ = _
  rw [hpi, Fintype.card_piFinset_const, hfail_card, Fintype.card_fun, BitString.card,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_pow, ← mul_pow, hbase]

/-! ### 4. Concrete Non-Vacuity and Boundary Witnesses -/

section NonVacuity

-- Shift-wrap hazard witness at `wExtra = 32`: naive `((1 : UInt32) <<< 32) - 1` reduces the
-- shift count modulo `32` and evaluates to `0`, erroneously accepting the all-ones word rejected
-- by `extraGrindingOk 32`, whereas `extraGrindingMask 32 = 0xFFFFFFFF` rejects it.
private example :
    ((1 : UInt32) <<< 32) - 1 = 0 ∧
      extraGrindingMask 32 = 0xFFFFFFFF ∧
      extraGrindingOk 32 (fun _ => true) = false ∧
      UInt32.ofNat (BitString.equivFin 32 (fun _ => true) : ℕ) &&&
        (((1 : UInt32) <<< 32) - 1) = 0 ∧
      UInt32.ofNat (BitString.equivFin 32 (fun _ => true) : ℕ) &&&
        extraGrindingMask 32 ≠ 0 := by
  have hrej : extraGrindingOk 32 (fun _ => true) = false := by decide
  refine ⟨by decide, by decide, hrej, ?_, ?_⟩
  · rw [show ((1 : UInt32) <<< 32) - 1 = 0 by decide]; exact UInt32.and_zero
  · intro hzero
    have htrue := (extraGrindingMask_and_eq_zero_iff 32 (fun _ => true)).mp hzero
    rw [hrej] at htrue
    exact Bool.false_ne_true htrue

-- Non-vacuity and extra-bit rejection boundary witness for `extraGrindingDecode_qs_escape_le`
-- over `BinaryField 4` (`λ = 6`, `w_grind = 2`, `wExtra = 2`, `d_zk = 1`, `P = X`, `a = 0`).
private example :
    let pChal : ChallengeParams := ⟨6, 1, 2, by decide, by decide, by decide⟩
    let ι : BitString pChal.nonGrindingBits ↪ BinaryField 4 :=
      (BinaryField.equivBits (by decide : (4 : ℕ) ≠ 0)).symm.toEquiv.toEmbedding
    let lhs := (PMF.uniformOfFintype (BitString pChal.securityBits × BitString 2)).toOuterMeasure
      {cd | ∃ pt, extraGrindingDecode pChal 2 ι cd = some pt ∧
        (Polynomial.X : Polynomial (BinaryField 4)).eval pt = qsPolySum 1 0 pt}
    let rhs : ℝ≥0∞ := (1 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + 2))
    extraGrindingDecode pChal 2 ι (0, fun _ => true) = none ∧
      extraGrindingDecode pChal 2 ι (0, fun _ => false) = some 0 ∧
      0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  intro pChal ι lhs rhs
  have hacc0 : grindingAccepted pChal 0 = true := by decide
  have hdec0 : extraGrindingDecode pChal 2 ι (0, fun _ => false) = some 0 := by
    have hzero : decide (∀ i : Fin 2, (fun _ : Fin 2 => false) i = false) = true := by decide
    rw [extraGrindingDecode, hzero, ite_eq_left rfl, grindingDecode, dite_eq_left hacc0]
    exact congrArg some (show (BinaryField.equivBits (by decide : (4 : ℕ) ≠ 0)).symm 0 = 0 from
      map_zero _)
  have hrej : extraGrindingDecode pChal 2 ι (0, fun _ => true) = none := by
    have hone : decide (∀ i : Fin 2, (fun _ : Fin 2 => true) i = false) = false := by decide
    rw [extraGrindingDecode, hone, ite_eq_right Bool.false_ne_true]
  have hlhs_pos : 0 < lhs := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr
      ⟨0, hdec0, by simp [qsPolySum]⟩))
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  refine ⟨hrej, hdec0, hlhs_pos, by
    simpa only [Nat.cast_one] using extraGrindingDecode_qs_escape_le (F := BinaryField 4)
      (d_zk := 1) pChal 2 ι (P := Polynomial.X) (by simp) (by simp) 0, ?_⟩
  dsimp only [rhs, pChal]; rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)

-- Non-vacuity witness for `qs_dual_batch_falseAccept_eq_inv_card` over `BinaryField 4`.
private example :
    let r₁ : Fin 1 → BinaryField 4 := fun _ => 1
    let r₂ : Fin 1 → BinaryField 4 := 0
    let lhs := (PMF.uniformOfFintype
      ((Fin 1 → BinaryField 4) × (Fin 1 → BinaryField 4))).toOuterMeasure
      {χ | (∑ i, χ.1 i * r₁ i) + (∑ j, χ.2 j * r₂ j) = 0}
    0 < lhs ∧ lhs = (Fintype.card (BinaryField 4) : ℝ≥0∞)⁻¹ ∧
      (Fintype.card (BinaryField 4) : ℝ≥0∞)⁻¹ < 1 := by
  intro r₁ r₂ lhs
  have hcard : Fintype.card (BinaryField 4) = 16 := by
    rw [BinaryField.card (by decide : (4 : ℕ) ≠ 0)]; norm_num
  have heq : lhs = (Fintype.card (BinaryField 4) : ℝ≥0∞)⁻¹ :=
    qs_dual_batch_falseAccept_eq_inv_card r₁ r₂
      (Or.inl fun h => one_ne_zero (α := BinaryField 4) (congrFun h 0))
  refine ⟨?_, heq, ?_⟩
  · rw [heq, hcard, Nat.cast_ofNat]; exact ENNReal.inv_pos.mpr (by norm_num)
  · rw [hcard, Nat.cast_ofNat]; exact ENNReal.inv_lt_one.mpr (by norm_num)

-- Non-vacuity and `wTotal = 0` boundary witness for `grindingLoop_allFail_prob_eq`.
private example :
    let lhs := (PMF.uniformOfFintype (Fin 3 → BitString 2)).toOuterMeasure
      {xs | ∀ j : Fin 3, ∃ i : Fin 2, xs j i = true}
    let rhs : ℝ≥0∞ := (1 - ((2 : ℝ≥0∞) ^ 2)⁻¹) ^ 3
    0 < lhs ∧ lhs = rhs ∧ rhs < 1 ∧
      (PMF.uniformOfFintype (Fin 1 → BitString 0)).toOuterMeasure
        {xs | ∀ j : Fin 1, ∃ i : Fin 0, xs j i = true} = 0 := by
  intro lhs rhs
  have heq : lhs = rhs := grindingLoop_allFail_prob_eq 2 3
  have hrhs_eq : rhs = ((((3 : NNReal) / 4 : NNReal) ^ 3 : NNReal) : ℝ≥0∞) := by
    have h4 : ((2 : ℝ≥0∞) ^ 2)⁻¹ = (((1 : NNReal) / 4 : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]; norm_num
    have hbase : (1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ 2)⁻¹ = (((3 : NNReal) / 4 : NNReal) : ℝ≥0∞) := by
      rw [h4, ← ENNReal.coe_one, ← ENNReal.coe_sub]
      exact congrArg ENNReal.ofNNReal
        (tsub_eq_of_eq_add (by norm_num : (1 : NNReal) = 3 / 4 + 1 / 4))
    dsimp only [rhs]; rw [hbase, ← ENNReal.coe_pow]
  refine ⟨?_, heq, ?_, by rw [grindingLoop_allFail_prob_eq 0 1]; simp⟩
  · rw [heq, hrhs_eq]; exact ENNReal.coe_pos.mpr (by norm_num)
  · rw [hrhs_eq, ← ENNReal.coe_one]; exact ENNReal.coe_lt_coe.mpr (by norm_num)

end NonVacuity

end Cslib.Crypto.FAEST
