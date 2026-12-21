/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SlotDecodeProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Tactic.Realize

/-!
# Salted Intra-Bucket Base Types, `evalSaltedAtProg`, and `AuxRegion 27` Framing

This module provides the shared base layer for salted intra-bucket table building in the
large-capacity quotiented `k`-kick tree (`kickThreshold c ≤ n_max`,
[BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 4.1–4.3 and 5.1–5.3):

1. **Mini-Table Sizing & Layout Constructors**: `bktTableCells_le_z2PageCells` bounding
   `bktTableCells m ≤ z2PageCells n_max` via `z2CapKick_le_slabScale_sq`, together with
   `baseSubChunk`, `mkFRTablesParams`, `mkSlotPayloadCtx`, `sPrefVBAParams`, and
   `slotPayloadEnv_mkSlotPayloadCtx` / `sPrefVBAEnv_mkSlotPayloadCtx` (plus flat
   `word_enc_structure` input records `SaltBuildDims`, `SaltBuildInput`, `SaltedEvalInput` and
   `Aux27Footprint`).
2. **Arbitrary-Salt Hash Evaluation (`evalSaltedProg`, `evalSaltedAtProg`)**: `O_c(1)` opaque
   evaluation wrappers over `BitPackedDoubleTabulation.evalGenProg` supporting arbitrary salts
   `salt < 2 ^ SuccinctWhp.bCharWhp n_max`, certified with `RealizesBounded .exact`,
   `Realizes .exact`, `Memory.FramedTriple` (`∅` frame), and exact `evalSingleSeed` specs.
3. **`AuxRegion 27` Framing (`aux27_cap_fit`, `slotDecodeInvs_of_outside_aux27`)**: proves the
   `AuxRegion 27` scratch buffer fits inside one `auxRegionWords w n_max` block and preserves
   `SeedPrefixRep`, `FRTablesRep`, `LevelTabsRep`, `VarBitArrayRep` (`coVBA`, `offVBA`, and
   `sPrefVBAParams`), and `slotRecordAt` across any transition modifying only `Aux27Footprint`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.baseSubChunk`,
  `mkFRTablesParams`, `mkSlotPayloadCtx`, `sPrefVBAParams`: canonical Four-Russians, sub-chunk, and
  payload constructors for `largeParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildDims`, `saltBuildDimsWords`,
  `SaltBuildInput`, `saltBuildInputWords`, `SaltBuildEnv`, `Aux27Footprint`: flat
  `word_enc_structure` table-builder records, safety envelope, and `AuxRegion 27` word footprint.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalSaltedProg`, `SaltedEvalInput`,
  `saltedEvalInputWords`, `SaltedEvalEnv`, `evalSaltedAtProg`: `O_c(1)` arbitrary-salt hash
  evaluation subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bktTableCells_le_z2PageCells`: mini-table cell
  bound `bktTableCells m ≤ z2PageCells n_max` for `m ≤ z2CapKick c n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.slotPayloadEnv_mkSlotPayloadCtx`,
  `sPrefVBAEnv_mkSlotPayloadCtx`: safety envelopes for `mkSlotPayloadCtx` and `sPrefVBAParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_evalSalted`,
  `realizes_evalSalted`, `evalSaltedProg_framedTriple`, `evalSaltedProg_spec`,
  `realizesBounded_evalSaltedAt`, `realizes_evalSaltedAt`, `evalSaltedAtProg_framedTriple`,
  `evalSaltedAtProg_spec`: compilation certificates, `∅`-frame `Memory.FramedTriple`, and exact
  `evalSingleSeed` specs for `evalSaltedProg` and `evalSaltedAtProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.aux27_cap_fit`,
  `slotDecodeInvs_of_outside_aux27`: `AuxRegion 27` fit and cross-region invariant preservation.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.HashFamily.WordRAM

/-! ### 1. Zone-2 mini-table cell bound and canonical layout constructors -/

/-- For any bucket of size `m ≤ z2CapKick c n_max` above `kickThreshold c`, the salted
intra-bucket mini-table exponent and cell count fit inside one `Z2_dir` page
(`z2PageCells n_max`). -/
theorem bktTableCells_le_z2PageCells {c n_max m : ℕ}
    (hth : kickThreshold c ≤ n_max) (hm : m ≤ z2CapKick c n_max) :
    bktTableExp m ≤ 6 * Dynamic.logLogFactor n_max + 2 ∧
      bktTableCells m ≤ z2PageCells n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have hsq := z2CapKick_le_slabScale_sq hth
  set ell := Dynamic.logLogFactor n_max
  have hpow2 : 2 ≤ 2 ^ (2 * ell) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hcap_le : max m 2 ≤ 2 ^ (2 * ell) := by
    refine max_le (hm.trans (hsq.trans_eq ?_)) hpow2
    unfold slabScale
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hcl_le : Nat.clog 2 (max m 2) ≤ 2 * ell :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hcap_le
  have hexp : bktTableExp m ≤ 6 * ell + 2 := by
    unfold bktTableExp
    omega
  exact ⟨hexp, Nat.pow_le_pow_right two_pos hexp⟩

/-- Sub-chunk entry count `2 ^ (3 * ⌊log₂ (logLogFactor n_max)⌋)` for `SlotOffset` (`offVBA`)
and `sPref` (`sPrefVBAParams`). -/
@[expose] def baseSubChunk (n_max : ℕ) : ℕ :=
  2 ^ (3 * Nat.log 2 (Dynamic.logLogFactor n_max))

/-- Canonical `FRTablesParams` (`AuxRegions 0, 2, 3`) for `(c, w, n_max, base)`. -/
@[expose] def mkFRTablesParams (c w n_max base : ℕ) : FRTablesParams where
  base := base
  offPop := offAuxRegion c w n_max 0
  offSel := offAuxRegion c w n_max 2
  offKick := offAuxRegion c w n_max 3
  b := bfr n_max
  powB := 2 ^ bfr n_max
  powBHalf := 2 ^ (bfr n_max / 2)
  w := w

/-- Canonical `SlotPayloadCtx` (`largeParams`, `AuxRegions 0, 2, 3`, `coVBA` at `14..16`, `offVBA`
at `17..19`) for `(c, U, V, w, k, n_max, base)`. -/
@[expose] def mkSlotPayloadCtx (c U V w k n_max base : ℕ) : SlotPayloadCtx :=
  let p := largeParams c U V w k n_max
  let ell := Dynamic.logLogFactor n_max
  ⟨mkFRTablesParams c w n_max base, mkSlotRouterCtx c w n_max base,
    ⟨cubbiesPerFac n_max, cubbyCoDepthG ell, baseSubChunk n_max, vbaSlicePages p ell⟩,
    ⟨offQuot p, quotBits p, offVal p, valBits V, offOcc p, offMeta p⟩⟩

/-- `sPref` `VBAParams` (`instIdx = 1`, `AuxRegions 20..22`) projected from `pcx`. -/
@[expose] def sPrefVBAParams (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.baseG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 20,
    pcx.rc.regWords, pcx.arrs.offMeta, 1, pcx.dims.maxPages⟩

private theorem packedWords_le_aux {N b w n_max : ℕ} (hw : 0 < w) (hnb : N * b ≤ n_max) :
    packedWords N b w ≤ auxRegionWords w n_max := by
  unfold packedWords auxRegionWords
  have hmod := Nat.mod_lt n_max hw
  have hdm := Nat.div_add_mod n_max w
  have hlt : N * b + w - 1 < w * (n_max / w + 2) := by
    rw [Nat.mul_add]
    omega
  have hdiv : (N * b + w - 1) / w ≤ n_max / w + 2 := (Nat.div_lt_of_lt_mul hlt).le
  omega

private theorem pow6_scaled_le_two_pow_pred {e : ℕ} (he : 65 ≤ e) :
    46656 * 128 * e ^ 6 ≤ 2 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h6 : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
      have h10 : (10 * (m + 1)) ^ 6 ≤ (11 * m) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      rw [Nat.mul_pow, Nat.mul_pow] at h10
      have h20 : 10 ^ 6 * (m + 1) ^ 6 ≤ 10 ^ 6 * (2 * m ^ 6) :=
        h10.trans (by
          rw [← Nat.mul_left_comm 2 (10 ^ 6) (m ^ 6), ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right (m ^ 6) (by decide : 11 ^ 6 ≤ 2 * 10 ^ 6))
      exact Nat.le_of_mul_le_mul_left h20 (by decide)
    calc 46656 * 128 * (m + 1) ^ 6
        ≤ 46656 * 128 * (2 * m ^ 6) := Nat.mul_le_mul_left _ h6
      _ = 2 * (46656 * 128 * m ^ 6) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1 - 1) := by
          rw [Nat.add_sub_cancel]
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ']

private theorem bfr_bounds_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let ell := Dynamic.logLogFactor n_max
    bfr n_max = Nat.log 2 n_max / 64 ∧
      bfr n_max ≤ 2 ^ ell / 64 ∧
      64 * ell < bfr n_max ∧
      64 * bfr n_max ≤ Nat.log 2 n_max ∧
      46656 * ell ^ 6 ≤ bfr n_max / 2 := by
  have hm_ge := log_ge_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have hn4 : 4 ≤ n_max := by
    have h2 : 2 ≤ Nat.log 2 n_max := by omega
    have h2n : 2 ^ 2 ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos h2
    have hpow := Nat.pow_log_le_self 2 hn0
    omega
  have hbfr_eq : bfr n_max = Nat.log 2 n_max / 64 := max_eq_right (by omega)
  have hell_eq : Dynamic.logLogFactor n_max = Nat.clog 2 (Nat.clog 2 n_max) := by
    unfold Dynamic.logLogFactor
    rw [max_eq_left hn4]
  have hcl_le : Nat.clog 2 n_max ≤ 2 ^ Dynamic.logLogFactor n_max :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hell_eq.ge
  have hlog_le_pow : Nat.log 2 n_max ≤ 2 ^ Dynamic.logLogFactor n_max :=
    (Nat.log_le_clog 2 n_max).trans hcl_le
  have hbfr_le : bfr n_max ≤ 2 ^ Dynamic.logLogFactor n_max / 64 :=
    hbfr_eq ▸ Nat.div_le_div_right hlog_le_pow
  have hpow_lt_cl : 2 ^ (Dynamic.logLogFactor n_max - 1) < Nat.clog 2 n_max := by
    by_contra hle
    have h1 : Dynamic.logLogFactor n_max ≤ Dynamic.logLogFactor n_max - 1 := by
      rw [hell_eq, Nat.clog_le_iff_le_pow Nat.one_lt_two, ← hell_eq]
      exact not_lt.mp hle
    omega
  have hcl_le_log : Nat.clog 2 n_max ≤ Nat.log 2 n_max + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
  have hpow_le_log : 2 ^ (Dynamic.logLogFactor n_max - 1) ≤ Nat.log 2 n_max := by omega
  have h46 := (pow6_scaled_le_two_pow_pred hell).trans hpow_le_log
  have hdiv128 : 46656 * Dynamic.logLogFactor n_max ^ 6 ≤ Nat.log 2 n_max / 128 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr ?_
    rw [Nat.mul_comm, Nat.mul_left_comm, ← Nat.mul_assoc]
    exact h46
  have hdiv2 : Nat.log 2 n_max / 128 = bfr n_max / 2 := by
    rw [hbfr_eq, Nat.div_div_eq_div_mul]
  have hell_lt_46 :
      64 * Dynamic.logLogFactor n_max < 46656 * Dynamic.logLogFactor n_max ^ 6 := by
    have h1 :=
      Nat.mul_le_mul_left 64 (Nat.le_self_pow (by decide : 6 ≠ 0) (Dynamic.logLogFactor n_max))
    have h2 : 1 ≤ Dynamic.logLogFactor n_max ^ 6 := one_le_pow₀ (by omega)
    omega
  refine ⟨hbfr_eq, hbfr_le, ?_, ?_, hdiv2 ▸ hdiv128⟩
  · omega
  · rw [hbfr_eq]
    exact Nat.mul_div_le _ 64

private theorem baseSubChunk_bounds_of_ell {ell : ℕ} (hell : 65 ≤ ell) :
    let n_max_dummy_G := 2 ^ (3 * Nat.log 2 ell)
    2 ≤ n_max_dummy_G ∧ 8 * ell ≤ n_max_dummy_G ∧ n_max_dummy_G ≤ ell ^ 3 ∧
      n_max_dummy_G ∣ 2 ^ (6 * ell) := by
  intro G
  have hlg_ge : 6 ≤ Nat.log 2 ell :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 6 ≤ ell)
  have hpow_le : 2 ^ Nat.log 2 ell ≤ ell := Nat.pow_log_le_self 2 (by omega)
  have hell_lt : ell < 2 * 2 ^ Nat.log 2 ell := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two ell
    rw [Nat.pow_succ'] at h1
    exact h1
  have hG_eq : G = (2 ^ Nat.log 2 ell) ^ 3 := by
    dsimp only [G]
    rw [Nat.mul_comm 3, Nat.pow_mul]
  have h2_64 : 64 ≤ 2 ^ Nat.log 2 ell :=
    (by decide : 64 = 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos hlg_ge)
  have h8 : 8 * ell ≤ G := by
    have hsq : 16 * 2 ^ Nat.log 2 ell ≤ (2 ^ Nat.log 2 ell) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ ((by decide : 16 ≤ 64).trans h2_64)
    have hcube : (2 ^ Nat.log 2 ell) ^ 2 ≤ (2 ^ Nat.log 2 ell) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    rw [hG_eq]
    omega
  have hle_cube : G ≤ ell ^ 3 := by
    rw [hG_eq]
    exact Nat.pow_le_pow_left hpow_le 3
  have hlog_le : Nat.log 2 ell ≤ ell := (Nat.log_le_self 2 ell)
  exact ⟨by omega, h8, hle_cube, Nat.pow_dvd_pow 2 (by omega)⟩

private theorem coDepthG_ge_eight_mul {ell : ℕ} (hell : 65 ≤ ell) :
    8 * ell ≤ cubbyCoDepthG ell := by
  have hell_lt : 6 * ell < 2 * 2 ^ Nat.log 2 (6 * ell) := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two (6 * ell)
    rw [Nat.pow_succ'] at h1
    exact h1
  have h3e : 3 * ell ≤ 2 ^ Nat.log 2 (6 * ell) := by omega
  have h1 : 1 ≤ 2 ^ Nat.log 2 (6 * ell) := Nat.two_pow_pos _
  have hsq : (3 * ell) ^ 2 ≤ (2 ^ Nat.log 2 (6 * ell)) ^ 6 :=
    (Nat.pow_le_pow_left h3e 2).trans (Nat.pow_le_pow_right h1 (by decide))
  have hcd_eq : cubbyCoDepthG ell = (2 ^ Nat.log 2 (6 * ell)) ^ 6 := by
    unfold cubbyCoDepthG
    rw [Nat.mul_comm 6, Nat.pow_mul]
  have h8 : 8 * ell ≤ (3 * ell) ^ 2 := by
    have h9 :
        9 * ell ≤ 9 * (ell * ell) := Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_right ell (by omega))
    have h3sq : (3 * ell) ^ 2 = 9 * (ell * ell) := by
      rw [Nat.mul_pow, show (3 : ℕ) ^ 2 = 9 from rfl, sq]
    omega
  exact h8.trans (hsq.trans_eq hcd_eq.symm)

private theorem frTablesBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 ^ bfr n_max * bfr n_max ≤ n_max ∧
      (2 ^ bfr n_max * bfr n_max) * bfr n_max ≤ n_max ∧
      (2 ^ (bfr n_max / 2) * bfr n_max * bfr n_max) * bfr n_max ≤ n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  obtain ⟨hbfr_eq, -, -, h64b, -⟩ := bfr_bounds_of_kickThreshold hth
  set b := bfr n_max
  have hb_ge : 1000 ≤ b := by
    dsimp only [b]
    omega
  have hb_pow : b ≤ 2 ^ b := (@Nat.lt_two_pow_self b).le
  have h2 : (2 ^ b * b) * b ≤ n_max := by
    calc (2 ^ b * b) * b
        ≤ (2 ^ b * 2 ^ b) * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hb_pow) hb_pow
      _ = 2 ^ (3 * b) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
      _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ n_max := Nat.pow_log_le_self 2 hn0
  have h1 : 2 ^ b * b ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans h2
  have hhalf : 2 ^ (b / 2) * b ≤ 2 ^ b := by
    have hb2 : 2 ^ (b / 2) * b ≤ 2 ^ (b / 2) * 2 ^ (b / 2) := by
      have hpow_b2 : b ≤ 2 ^ (b / 2) := by
        have h10 : 10 ≤ b / 2 := by omega
        have h2p : ∀ m, 10 ≤ m → 2 * m + 1 ≤ 2 ^ m := fun m hm10 => by
          induction m, hm10 using Nat.le_induction with
          | base => decide
          | succ k _ ih =>
            rw [Nat.pow_succ]
            omega
        have := h2p (b / 2) h10
        omega
      exact Nat.mul_le_mul_left _ hpow_b2
    exact hb2.trans ((Nat.pow_add 2 (b / 2) (b / 2)).symm.trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))
  have h3 : (2 ^ (b / 2) * b * b) * b ≤ n_max :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hhalf)).trans h2
  exact ⟨h1, h2, h3⟩

private theorem fits_w_of_totalSpace {c U V w k n_max base : ℕ}
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    0 < w ∧ Fits w (base + headerWords + hashTotalWords c w n_max + auxTotalWords w n_max) := by
  have htot := totalSpace_eq (largeParams c U V w k n_max)
  have hp_h : (largeParams c U V w k n_max).hSpace =
      headerWords + hashTotalWords c w n_max + auxTotalWords w n_max := rfl
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    have h64_0 : 64 ≤ base + totalSpace (largeParams c U V 0 k n_max) := by
      rw [totalSpace_eq]
      have : (largeParams c U V 0 k n_max).hSpace =
          headerWords + hashTotalWords c 0 n_max + auxTotalWords 0 n_max := rfl
      unfold headerWords at this
      omega
    unfold Fits at hfit
    rw [pow_zero] at hfit
    omega
  exact ⟨hw, hfit.of_le (by
    rw [htot, hp_h]
    omega)⟩

private theorem vbaBits_le_nMax {c n_max G : ℕ} (hth : kickThreshold c ≤ n_max)
    (hG8 : 8 * Dynamic.logLogFactor n_max ≤ G) :
    let ell := Dynamic.logLogFactor n_max
    totalCubbies n_max * (2 ^ (6 * ell) / G) * (8 * ell) ≤ n_max ∧
      totalCubbies n_max * (2 * vbaPLocal ell) * (10 * ell) ≤ n_max ∧
      totalCubbies n_max * vbaPLocal ell * (64 * bfr n_max) ≤ n_max := by
  set ell := Dynamic.logLogFactor n_max
  have hcub_z1 := numFac_mul_cubbies_mul_cubbySize_le n_max
  obtain ⟨-, hbfr_pow, h64e_b, -, -⟩ := bfr_bounds_of_kickThreshold hth
  have h64b_2e : 64 * bfr n_max ≤ 2 ^ ell := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hbfr_pow
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hG8).trans
      (Nat.div_mul_le_self _ _))).trans hcub_z1
  · have h20 : 20 * ell ≤ 2 ^ (2 * ell) :=
      (by omega : 20 * ell ≤ 3 * (8 * ell)).trans
        ((Nat.mul_le_mul (by omega : 3 ≤ 2 ^ ell) (by omega : 8 * ell ≤ 2 ^ ell)).trans_eq
          (by rw [← Nat.pow_add, ← Nat.two_mul]))
    have h1 : 2 * vbaPLocal ell * (10 * ell) ≤ 2 ^ (6 * ell) := by
      unfold vbaPLocal
      rw [Nat.mul_comm 2, Nat.mul_assoc _ 2, show 2 * (10 * ell) = 20 * ell by omega]
      exact (Nat.mul_le_mul_left _ h20).trans_eq
        (by rw [← Nat.pow_add, show 4 * ell + 2 * ell = 6 * ell by omega])
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans hcub_z1
  · have h64b_2ell : 64 * bfr n_max ≤ 2 ^ (2 * ell) :=
      h64b_2e.trans (Nat.pow_le_pow_right two_pos (by omega))
    have h1 : vbaPLocal ell * (64 * bfr n_max) ≤ 2 ^ (6 * ell) := by
      unfold vbaPLocal
      exact (Nat.mul_le_mul_left _ h64b_2ell).trans_eq
        (by rw [← Nat.pow_add, show 4 * ell + 2 * ell = 6 * ell by omega])
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans hcub_z1

private theorem vbaEnv_mkParams {c U V w k n_max base G offAux instIdx : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hG2 : 2 ≤ G) (hG8 : 8 * Dynamic.logLogFactor n_max ≤ G)
    (hGb : G ≤ bfr n_max / 2) (hGdvd : G ∣ 2 ^ (6 * Dynamic.logLogFactor n_max))
    (hinst : instIdx < 3)
    (haux : offAux + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 32) :
    let p := largeParams c U V w k n_max
    let ell := Dynamic.logLogFactor n_max
    VBAEnv w ⟨mkFRTablesParams c w n_max base, G, ell, totalCubbies n_max,
      offAux, auxRegionWords w n_max, offMeta p, instIdx, vbaSlicePages p ell⟩ := by
  intro p ell
  obtain ⟨hw, hfit_h⟩ := fits_w_of_totalSpace hfit
  have hrc := slotRouterEnv_mkSlotRouterCtx hth hn hfit_h
  have hell := sixtyFive_le_logLogFactor hth
  obtain ⟨-, hbfr_pow, h64e_b, h64b_log, -⟩ := bfr_bounds_of_kickThreshold hth
  have hlog_lt : Nat.log 2 n_max < w :=
    Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le hth).ne' hn
  have h64b_w : 64 * bfr n_max < w := h64b_log.trans_lt hlog_lt
  obtain ⟨hdir_bits, haux1_bits, hpgoff_bits⟩ := vbaBits_le_nMax hth hG8
  have hfit_aux : Fits w (base + offAux + 3 * auxRegionWords w n_max) := by
    have haux_tot : auxTotalWords w n_max = 32 * auxRegionWords w n_max := by
      unfold auxTotalWords auxRegionWords numAuxRegions
      rfl
    unfold offAuxRegion at haux
    rw [haux_tot] at hfit_h
    exact hfit_h.of_le (by omega)
  have hfit_meta : Fits w (base + offMeta p +
      ((instIdx + 1) * vbaSlicePages p ell * vbaPageBits ell) / w + 2) := by
    have hm_le : ((instIdx + 1) * vbaSlicePages p ell * vbaPageBits ell) / w + 2 ≤ metaWords p :=
      (vbaSlicePages_bounds (c := c) (U := U) (V := V) (k := k)
        (n_max := n_max)).2.1 hw instIdx hinst
    have hmeta_end : offMeta p + metaWords p ≤ totalSpace (largeParams c U V w k n_max) :=
      meta_end_le_totalSpace p
    exact hfit.of_le (by omega)
  refine ⟨rfl, hell, h64e_b, h64b_w, hbfr_pow, hG2, hGb, hGdvd, hinst,
    vbaSlicePages_lt_two_pow_bfr hth, hrc.cubbiesSucc_lt,
    packedWords_le_aux hw hdir_bits, packedWords_le_aux hw haux1_bits,
    packedWords_le_aux hw hpgoff_bits, hfit_aux, hfit_meta⟩

private theorem vbaEnv_baseSubChunk {c U V w k n_max base offAux instIdx : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hinst : instIdx < 3)
    (haux : offAux + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 32) :
    let p := largeParams c U V w k n_max
    let ell := Dynamic.logLogFactor n_max
    VBAEnv w ⟨mkFRTablesParams c w n_max base, baseSubChunk n_max, ell, totalCubbies n_max,
      offAux, auxRegionWords w n_max, offMeta p, instIdx, vbaSlicePages p ell⟩ := by
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  obtain ⟨-, -, -, -, h46⟩ := bfr_bounds_of_kickThreshold hth
  obtain ⟨hb2, hb8, hbe3, hbdvd⟩ := baseSubChunk_bounds_of_ell hell
  have he3 : ell ^ 3 ≤ 46656 * ell ^ 6 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  exact vbaEnv_mkParams hth hn hfit hb2 hb8 (hbe3.trans (he3.trans h46)) hbdvd hinst haux

/-- Construct `SlotPayloadEnv w (mkSlotPayloadCtx c U V w k n_max base)` in the large-capacity
regime when `n_max ≤ U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and `base + totalSpace (largeParams ...)` fits in
`w` bits. -/
theorem slotPayloadEnv_mkSlotPayloadCtx {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    SlotPayloadEnv w (mkSlotPayloadCtx c U V w k n_max base) := by
  obtain ⟨hw, hfit_h⟩ := fits_w_of_totalSpace hfit
  have hrc := slotRouterEnv_mkSlotRouterCtx hth hn hfit_h
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  obtain ⟨-, -, -, -, h46⟩ := bfr_bounds_of_kickThreshold hth
  have hco2 := two_le_cubbyCoDepthG (ell := ell) (by omega)
  have hco8 := coDepthG_ge_eight_mul hell
  have hcof_b : cubbyCoDepthG ell ≤ bfr n_max / 2 :=
    (cubbyCoDepthG_le (by omega)).trans h46
  have hcodvd := cubbyCoDepthG_dvd (ell := ell) (by omega)
  have hcoEnv : VBAEnv w (mkSlotPayloadCtx c U V w k n_max base).coVBA :=
    vbaEnv_mkParams hth hn hfit hco2 hco8 hcof_b hcodvd (by decide) (by
      dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
      unfold offAuxRegion
      omega)
  have hoffEnv : VBAEnv w (mkSlotPayloadCtx c U V w k n_max base).offVBA :=
    vbaEnv_baseSubChunk hth hn hfit (by decide) (by
      dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
      unfold offAuxRegion
      omega)
  have hqb : fullQuotBits U n_max ≤ w := by
    have h1 := bucketIndexBits_le_keyBits hnU
    have ha_w : keyBits U ≤ w := Nat.clog_le_of_le_pow hU
    have hm_ge := log_ge_of_kickThreshold hth
    have hadd := (numFac_mul_scale_pow12_eq hth)
    unfold fullQuotBits bucketIndexBits
    have := Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le hth).ne' hn
    omega
  have hvb : valBits V ≤ w := Nat.clog_le_of_le_pow hV
  have hcf_pos := (cubbiesPerFac_bounds hth).bot_lt
  exact ⟨hrc, hcoEnv, hoffEnv, rfl, hcf_pos, hqb, hvb⟩

/-- Construct `VBAEnv w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))` in the
large-capacity regime. -/
theorem sPrefVBAEnv_mkSlotPayloadCtx {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    VBAEnv w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) :=
  vbaEnv_baseSubChunk hth hn hfit (by decide) (by
    dsimp only [sPrefVBAParams, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    unfold offAuxRegion
    omega)

/-- Bucket-specific parameters `(m, tExp, tCells, sIdx, sMax)` for salted intra-bucket table
building. -/
structure SaltBuildDims where
  /-- Bucket cardinality `m` (`2 ≤ m ≤ z2CapKick c n_max`). -/
  m : ℕ
  /-- Table exponent `bktTableExp m`. -/
  tExp : ℕ
  /-- Table cell count `bktTableCells m = 2 ^ tExp`. -/
  tCells : ℕ
  /-- Seed index `sIdx < 32` (`25` for Zone-1 `sPrefVBA`, `26` for `Z2_dir`). -/
  sIdx : ℕ
  /-- Salt search cap `sMaxKick c n_max`. -/
  sMax : ℕ
deriving DecidableEq, Repr

/-- Explicit 5-word register encoding of `SaltBuildDims`. -/
word_enc_structure saltBuildDimsWords : SaltBuildDims where
  m : wordWords,
  tExp : wordWords,
  tCells : wordWords,
  sIdx : wordWords,
  sMax : wordWords

instance : WordEncoding SaltBuildDims := ⟨5, saltBuildDimsWords⟩

/-- Full runtime input `(pcx, qenv, dims)` for salted intra-bucket table builders. -/
structure SaltBuildInput where
  /-- Slot-payload runtime context. -/
  pcx : SlotPayloadCtx
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Salted table dimensions and seed index. -/
  dims : SaltBuildDims

/-- Explicit 61-word register encoding of `SaltBuildInput`. -/
word_enc_structure saltBuildInputWords : SaltBuildInput where
  pcx : slotPayloadCtxWords,
  qenv : encQEnv,
  dims : saltBuildDimsWords

instance : WordEncoding SaltBuildInput := ⟨61, saltBuildInputWords⟩

/-- Static parameter safety envelope for salted table building (`SaltBuildInput`). -/
inductive SaltBuildEnv (w : ℕ) (d : SaltBuildInput) : Prop
  /-- Construct a `SaltBuildEnv` witness from valid large-regime parameters. -/
  | mk (c U V k n_max base : ℕ)
      (hth : kickThreshold c ≤ n_max)
      (hn : n_max < 2 ^ w)
      (hnU : n_max ≤ U)
      (hU : U ≤ 2 ^ w)
      (hV : V ≤ 2 ^ w)
      (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
      (hpcx : d.pcx = mkSlotPayloadCtx c U V w k n_max base)
      (hqenv : d.qenv = mkQEnv c U w k n_max base)
      (hm2 : 2 ≤ d.dims.m)
      (hmCap : d.dims.m ≤ z2CapKick c n_max)
      (hte : d.dims.tExp = bktTableExp d.dims.m)
      (htc : d.dims.tCells = bktTableCells d.dims.m)
      (hsi : d.dims.sIdx < 32)
      (hsm : d.dims.sMax = sMaxKick c n_max)

/-- Word-address footprint `[rc.base + rc.offReg 27, rc.base + rc.offReg 27 + rc.regWords)` of
`AuxRegion 27`. -/
@[expose, region_simps] def Aux27Footprint (rc : SlotRouterCtx) : Set ℕ :=
  Set.Ico (rc.base + rc.offReg 27) (rc.base + rc.offReg 27 + rc.regWords)

/-! ### 2. Opaque arbitrary-salt hash evaluators (`evalSaltedProg`, `evalSaltedAtProg`) -/

/-- Opaque wrapper around `BitPackedDoubleTabulation.evalGenProg` preventing WHNF blowup in
salted table-builder callers. -/
def evalSaltedProg (d : BitPackedDoubleTabulation.HashParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  BitPackedDoubleTabulation.evalGenProg d

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for `evalSaltedProg`. -/
theorem realizesBounded_evalSalted :
    RealizesBounded .exact evalSaltedProg
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      BitPackedDoubleTabulation.EvalGenPre
      (fun _ _ => 0) :=
  BitPackedDoubleTabulation.realizesBounded_evalGen

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`) certificate for `evalSaltedProg`. -/
theorem realizes_evalSalted :
    Realizes .exact evalSaltedProg
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      BitPackedDoubleTabulation.EvalGenPre
      (fun _ _ => 0) :=
  realizesBounded_evalSalted.toRealizes

/-- `evalSaltedProg` leaves the memory state unchanged. -/
theorem clientState_evalSaltedProg
    (d : BitPackedDoubleTabulation.HashParams × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalSaltedProg d) = s :=
  BitPackedDoubleTabulation.clientState_evalGenProg d s

attribute [irreducible] evalSaltedProg

private theorem evalSaltedProg_ft_aux {w w₀ R c_tab d b_char M_out sBase salt xWord r cost : ℕ}
    {hp : BitPackedDoubleTabulation.HashParams} {s : Memory.State}
    (hhp : hp = BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char M_out)
    (hw : 0 < w) (hs_lt : salt < 2 ^ b_char)
    (hfr : sBase + BitPackedDoubleTabulation.space w c_tab d b_char M_out ≤ s.frontier)
    (hres : (Memory.spec 0).clientResult s
      (evalSaltedProg (hp, ((sBase, salt), xWord))) = r)
    (hcost : 1 + 2 * d * (c_tab + 2) ≤ cost) :
    Memory.FramedTriple w s (evalSaltedProg (hp, ((sBase, salt), xWord)))
      cost ∅ fun r' t => r' = r ∧ t = s := by
  unfold evalSaltedProg at hres ⊢
  exact Memory.FramedTriple.of_readOnly
    (BitPackedDoubleTabulation.validHistory_evalGenProg hhp hw hs_lt hfr)
    (BitPackedDoubleTabulation.clientState_evalGenProg _ s)
    hres
    ((BitPackedDoubleTabulation.memoryCost_evalGenProg _ s).le.trans
      (by
        simpa only [hhp, BitPackedDoubleTabulation.hpD_mk,
          BitPackedDoubleTabulation.hpCTab_mk] using hcost))

/-- Read-only `Memory.FramedTriple` specification (`∅` frame, `singleEvalCost c` charges) for
`evalSaltedProg` at arbitrary salt `salt < 2 ^ SuccinctWhp.bCharWhp n_max`. -/
theorem evalSaltedProg_framedTriple {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    Memory.FramedTriple w s
      (evalSaltedProg
        ((mkQEnv c U w k n_max base).hp,
          ((base + headerWords + idx.val * seedSpace c w n_max, salt), uVal)))
      (singleEvalCost c) ∅ fun r t =>
        r = evalSingleSeed c U n_max idx θ salt uVal (SuccinctWhp.bCharWhp n_max) ∧
        t = s := by
  have hx_w0 : uVal < 2 ^ SuccinctWhp.w0Whp U := hw.geom.hmax_a ▸ hu
  have hsp := (BitPackedDoubleTabulation.evalProg_spec (U := 2 ^ SuccinctWhp.w0Whp U)
    (R := redBitsKick c n_max) (SuccinctWhp.w0Whp_pos U) le_rfl (hrep idx)
    ⟨salt, hsalt⟩ ⟨uVal, hx_w0⟩).1
  have hsfin : (⟨salt % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨salt, hsalt⟩ := Fin.ext (Nat.mod_eq_of_lt hsalt)
  have hxfin : (⟨uVal % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨uVal, hx_w0⟩ := Fin.ext (Nat.mod_eq_of_lt hx_w0)
  have hres : (Memory.spec 0).clientResult s
      (evalSaltedProg ((mkQEnv c U w k n_max base).hp,
        ((base + headerWords + idx.val * seedSpace c w n_max, salt), uVal))) =
      evalSingleSeed c U n_max idx θ salt uVal (SuccinctWhp.bCharWhp n_max) := by
    unfold evalSaltedProg
    dsimp only [mkQEnv]
    change (Memory.spec 0).clientResult s
      (BitPackedDoubleTabulation.evalProg w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
        (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
        ((seedBase c w n_max base idx.val, salt), uVal)) = _
    rw [hsp]
    unfold evalSingleSeed
    rw [Nat.and_two_pow_sub_one_eq_mod, hsfin, hxfin]
    exact (Nat.mod_eq_of_lt (BitPackedDoubleTabulation.evalSalted _ _ _ _ _ _ _ _ _ _).isLt).symm
  exact evalSaltedProg_ft_aux (mkQEnv_hp c U w k n_max base)
    (lt_of_le_of_lt (Nat.zero_le _) hw.geom.hm_lt_w) hsalt
    (by simpa only [seedBase, seedSpace] using seed_in_frontier hfr idx.isLt) hres le_rfl

private theorem evalSingleSeed_and_mask_self {c U n_max : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {salt uVal sOut : ℕ} :
    evalSingleSeed c U n_max idx θ salt uVal (SuccinctWhp.bCharWhp n_max) &&& (2 ^ sOut - 1) =
      evalSingleSeed c U n_max idx θ salt uVal sOut := by
  unfold evalSingleSeed
  dsimp only
  set x := BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
    (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max)
    (θ idx) (⟨salt % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      ⟨uVal % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  rw [Nat.and_two_pow_sub_one_eq_mod x.val (SuccinctWhp.bCharWhp n_max), Nat.mod_eq_of_lt x.isLt]

/-- Exact `ValidHistory`, `memoryCost`, `clientState`, and masked `clientResult` spec for
`evalSaltedProg`. -/
theorem evalSaltedProg_spec {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    let qenv := mkQEnv c U w k n_max base
    let sBase := base + headerWords + idx.val * seedSpace c w n_max
    let prog := evalSaltedProg (qenv.hp, ((sBase, salt), uVal))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s = singleEvalCost c ∧
      (Memory.spec 0).clientState s prog = s ∧
      ∀ sOut, ((Memory.spec 0).clientResult s prog) &&& (2 ^ sOut - 1) =
        evalSingleSeed c U n_max idx θ salt uVal sOut := by
  have hft := evalSaltedProg_framedTriple (idx := idx) hw hrep hfr hsalt hu
  obtain ⟨r, t, hr_eq, ht_eq, -, -, hres_eq, hst_eq⟩ := hft.exists_eq
  have hcost : memoryCost (evalSaltedProg ((mkQEnv c U w k n_max base).hp,
      ((base + headerWords + idx.val * seedSpace c w n_max, salt), uVal))) s =
      singleEvalCost c := by
    unfold evalSaltedProg
    exact BitPackedDoubleTabulation.memoryCost_evalGenProg _ s
  refine ⟨Memory.FramedTriple.validHistory hft, hcost, ht_eq.trans hst_eq, fun sOut => ?_⟩
  rw [hr_eq, hres_eq]
  exact evalSingleSeed_and_mask_self

/-- Input record `(qenv, sIdx, salt, uVal)` for state-independent salted hash evaluation. -/
structure SaltedEvalInput where
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Seed index `< 32`. -/
  sIdx : ℕ
  /-- Salt word `< 2 ^ SuccinctWhp.bCharWhp n_max`. -/
  salt : ℕ
  /-- Key word `< 2 ^ keyBits U`. -/
  uVal : ℕ

/-- Explicit 33-word register encoding of `SaltedEvalInput`. -/
word_enc_structure saltedEvalInputWords : SaltedEvalInput where
  qenv : encQEnv,
  sIdx : wordWords,
  salt : wordWords,
  uVal : wordWords

instance : WordEncoding SaltedEvalInput := ⟨33, saltedEvalInputWords⟩

/-- Static parameter envelope for `evalSaltedAtProg` (independent of `s : Memory.State`). -/
inductive SaltedEvalEnv (w : ℕ) (d : SaltedEvalInput) : Prop
  /-- Construct a `SaltedEvalEnv` witness when `Seeds 0..31` fit in `w`-bit addresses. -/
  | mk (c U k n_max base : ℕ)
      (hth : kickThreshold c ≤ n_max)
      (hn : n_max < 2 ^ w)
      (hnU : n_max ≤ U)
      (hU : U ≤ 2 ^ w)
      (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
      (hqenv : d.qenv = mkQEnv c U w k n_max base)

/-- State-independent `O_c(1)` wrapper evaluating `(d.salt, d.uVal)` under `Seed d.sIdx`. -/
def evalSaltedAtProg (d : SaltedEvalInput) : Memory.Prog ℕ := do
  if d.sIdx < 32 then
    let powB ← pure (BitPackedDoubleTabulation.hpPowB d.qenv.hp)
    if d.salt < powB then
      let mHalf ← pure (BitPackedDoubleTabulation.hpMaskM d.qenv.hp)
      let maskU ← pure ((mHalf <<< 1) + 1)
      if d.uVal ≤ maskU then
        let sBase ← pure (d.qenv.qp.sBase0 + d.sIdx * d.qenv.qp.sStride)
        let alpha ← Memory.read sBase
        if alpha ≤ mHalf then
          evalSaltedProg (d.qenv.hp, ((sBase, d.salt), d.uVal))
        else pure 0
      else pure 0
    else pure 0
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`evalSaltedAtProg`. -/
theorem realizesBounded_evalSaltedAt :
    RealizesBounded .exact evalSaltedAtProg saltedEvalInputWords WordEncoding.encode
      (fun w d _ => SaltedEvalEnv w d) (fun _ _ => 0) := by
  unfold evalSaltedAtProg
  realize [realizesBounded_evalSalted]
  all_goals (
    rcases d with ⟨qenv, sIdx, salt, uVal⟩
    obtain ⟨c, U, k, n_max, base, hth, hn, hnU, hU, hfit, hqenv⟩ := h
    dsimp only at *
    subst hqenv
    have hqw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) ⟨fun _ => 0, 0⟩ :=
      ⟨hth, hn, hnU, hU, hfit, fun _ _ => Nat.zero_le _, rfl⟩
    have g := hqw.geom
    have hw_pow := @Nat.lt_two_pow_self w
    have h64 := g.hm_ge
    have hm_lt_w := g.hm_lt_w
    have hw64 : 64 ≤ w := by omega
    have h32_w : 32 < 2 ^ w :=
      (by decide : 32 < 2 ^ 6).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    have h2_w : 2 ≤ 2 ^ w :=
      (by decide : 2 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos (by omega : 6 ≤ w))
    have hmask_lt : ((BitPackedDoubleTabulation.hpMaskM (mkQEnv c U w k n_max base).hp <<< 1) + 1) <
        2 ^ w := by
      dsimp only [mkQEnv, BitPackedDoubleTabulation.hpMaskM_mk]
      have hw0_pos : 0 < SuccinctWhp.w0Whp U := SuccinctWhp.w0Whp_pos U
      have hw0_le : SuccinctWhp.w0Whp U ≤ w := g.hmax_a ▸ g.ha_le_w
      rw [Nat.shiftLeft_eq, pow_one]
      have h1 : 1 ≤ 2 ^ (SuccinctWhp.w0Whp U - 1) := Nat.two_pow_pos _
      have h2 : 2 ^ SuccinctWhp.w0Whp U = 2 ^ (SuccinctWhp.w0Whp U - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hw0_pos, Nat.pow_succ]
      have h3 : 2 ^ SuccinctWhp.w0Whp U ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw0_le
      omega)
  all_goals first
    | exact h2_w
    | exact h32_w
    | exact hmask_lt
    | omega
    | exact (hqw.seedSlot ‹sIdx < 32›).baseFits
    | exact ⟨(hqw.seedSlot ‹sIdx < 32›).hashEnv, by omega, ‹_›, by omega⟩

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`) certificate for `evalSaltedAtProg`. -/
theorem realizes_evalSaltedAt :
    Realizes .exact evalSaltedAtProg saltedEvalInputWords WordEncoding.encode
      (fun w d _ => SaltedEvalEnv w d) (fun _ _ => 0) :=
  realizesBounded_evalSaltedAt.toRealizes

attribute [irreducible] evalSaltedAtProg

private theorem evalSaltedAtProg_eq {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    let qenv := mkQEnv c U w k n_max base
    let sAddr := base + headerWords + idx.val * seedSpace c w n_max
    evalSaltedAtProg ⟨qenv, idx.val, salt, uVal⟩ =
        (Memory.read sAddr >>= fun alpha =>
          if alpha ≤ BitPackedDoubleTabulation.hpMaskM qenv.hp then
            evalSaltedProg (qenv.hp, ((sAddr, salt), uVal))
          else pure 0) ∧
      s.mem sAddr ≤ BitPackedDoubleTabulation.hpMaskM qenv.hp := by
  have hsalt_p : salt < BitPackedDoubleTabulation.hpPowB (mkQEnv c U w k n_max base).hp := by
    simpa only [mkQEnv, BitPackedDoubleTabulation.hpPowB_mk] using hsalt
  have hu_le : uVal ≤
      (BitPackedDoubleTabulation.hpMaskM (mkQEnv c U w k n_max base).hp <<< 1) + 1 :=
    le_maskM_of_lt_keyBits hw hu le_rfl
  have hs_eq : (mkQEnv c U w k n_max base).qp.sBase0 +
      idx.val * (mkQEnv c U w k n_max base).qp.sStride =
      base + headerWords + idx.val * seedSpace c w n_max := by
    dsimp only [mkQEnv, mkQuotientParams]
  have halpha_le : s.mem (base + headerWords + idx.val * seedSpace c w n_max) ≤
      BitPackedDoubleTabulation.hpMaskM (mkQEnv c U w k n_max base).hp := by
    simpa only [hs_eq] using (hw.seedSlot idx.isLt).alphaLe
  refine ⟨?_, halpha_le⟩
  unfold evalSaltedAtProg
  dsimp only
  simp only [idx.isLt, hsalt_p, hu_le, hs_eq, pure_bind, ↓reduceIte]

/-- Read-only `Memory.FramedTriple` specification (`∅` frame, `singleEvalCost c + 1` charges) for
`evalSaltedAtProg`. -/
theorem evalSaltedAtProg_framedTriple {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    Memory.FramedTriple w s
      (evalSaltedAtProg ⟨mkQEnv c U w k n_max base, idx.val, salt, uVal⟩)
      (singleEvalCost c + 1) ∅ fun r t =>
        r = evalSingleSeed c U n_max idx θ salt uVal (SuccinctWhp.bCharWhp n_max) ∧
        t = s := by
  obtain ⟨hprog, halpha_le⟩ := evalSaltedAtProg_eq hw hsalt hu
  have hpos : 0 < seedSpace c w n_max := by
    unfold seedSpace BitPackedDoubleTabulation.space
    omega
  have hs_lt_fr : base + headerWords + idx.val * seedSpace c w n_max < s.frontier := by
    have hmul : (idx.val + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max :=
      Nat.mul_le_mul_right _ idx.isLt
    rw [Nat.add_one_mul] at hmul
    omega
  rw [hprog]
  refine Memory.FramedTriple.read_bind hs_lt_fr ?_
  rw [ite_eq_left halpha_le]
  exact evalSaltedProg_framedTriple (idx := idx) hw hrep hfr hsalt hu

/-- Exact `ValidHistory`, `memoryCost`, `clientState`, and masked `clientResult` spec for
`evalSaltedAtProg`. -/
theorem evalSaltedAtProg_spec {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    let prog := evalSaltedAtProg ⟨mkQEnv c U w k n_max base, idx.val, salt, uVal⟩
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s = singleEvalCost c + 1 ∧
      (Memory.spec 0).clientState s prog = s ∧
      ∀ sOut, ((Memory.spec 0).clientResult s prog) &&& (2 ^ sOut - 1) =
        evalSingleSeed c U n_max idx θ salt uVal sOut := by
  have hft := evalSaltedAtProg_framedTriple (idx := idx) hw hrep hfr hsalt hu
  obtain ⟨r, t, hr_eq, ht_eq, -, -, hres_eq, hst_eq⟩ := hft.exists_eq
  obtain ⟨hprog, halpha_le⟩ := evalSaltedAtProg_eq hw hsalt hu
  have hspec := evalSaltedProg_spec (idx := idx) hw hrep hfr hsalt hu
  have hcost : memoryCost (evalSaltedAtProg ⟨mkQEnv c U w k n_max base, idx.val, salt, uVal⟩) s =
      singleEvalCost c + 1 := by
    rw [hprog]
    simp only [memoryCost_bind', show memoryCost (Memory.read _) s = 1 from rfl,
      show (Memory.spec 0).clientState s (Memory.read _) = s from rfl,
      show (Memory.spec 0).clientResult s (Memory.read _) = s.mem _ from rfl,
      halpha_le, ↓reduceIte, hspec.2.1]
    omega
  refine ⟨Memory.FramedTriple.validHistory hft, hcost, ht_eq.trans hst_eq, fun sOut => ?_⟩
  rw [hr_eq, hres_eq]
  exact evalSingleSeed_and_mask_self

/-! ### 3. `AuxRegion 27` capacity fit and cross-invariant framing -/

private theorem offAuxRegion_mono {c w n_max r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    offAuxRegion c w n_max r₁ ≤ offAuxRegion c w n_max r₂ := by
  unfold offAuxRegion
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem offAuxRegion_add {c w n_max r k : ℕ} :
    offAuxRegion c w n_max r + k * auxRegionWords w n_max = offAuxRegion c w n_max (r + k) := by
  unfold offAuxRegion
  rw [Nat.add_mul, Nat.add_assoc]

private theorem offAuxRegion_succ_le {c w n_max r₁ r₂ : ℕ} (h : r₁ + 1 ≤ r₂) :
    offAuxRegion c w n_max r₁ + auxRegionWords w n_max ≤ offAuxRegion c w n_max r₂ := by
  rw [← Nat.one_mul (auxRegionWords w n_max), offAuxRegion_add]
  exact offAuxRegion_mono h

/-- `AuxRegion 27` holds `z2PageCells n_max + z2CapKick c n_max + 2` `ptrBits n_max`-bit entries
inside one `auxRegionWords w n_max` stride and fits in `w`-bit addresses. -/
theorem aux27_cap_fit {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    let rc := (mkSlotPayloadCtx c U V w k n_max base).rc
    let cap27 := z2PageCells n_max + z2CapKick c n_max + 2
    packedWords cap27 rc.ptrB w ≤ rc.regWords ∧
      Fits w (rc.base + rc.offReg 27 + packedWords cap27 rc.ptrB w) ∧
      Fits w rc.base ∧
      Fits w cap27 := by
  intro rc cap27
  obtain ⟨hw, hfit_h⟩ := fits_w_of_totalSpace hfit
  have hbits := (routerAuxBits_le_nMax hth).2.2.2.2.2
  have hpw : packedWords cap27 (ptrBits n_max) w ≤ auxRegionWords w n_max :=
    packedWords_le_aux hw hbits
  have h28 : 28 * auxRegionWords w n_max ≤ 32 * auxRegionWords w n_max :=
    Nat.mul_le_mul_right _ (by decide)
  have hfit27 : Fits w (rc.base + rc.offReg 27 + packedWords cap27 rc.ptrB w) := by
    have haux_tot : auxTotalWords w n_max = 32 * auxRegionWords w n_max := by
      unfold auxTotalWords auxRegionWords numAuxRegions
      rfl
    dsimp only [rc, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    unfold offAuxRegion
    rw [haux_tot] at hfit_h
    exact hfit_h.of_le (by omega)
  have hcap_le_n : cap27 ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (ptrBits_pos n_max)).trans hbits
  exact ⟨hpw, hfit27, hfit27.of_le (by omega), hcap_le_n.trans_lt hn⟩

private theorem not_aux27_of_lt_or_hSpace {c U V w k n_max base : ℕ} :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    (∀ a < base + offAuxRegion c w n_max 27, a ∉ Aux27Footprint pcx.rc) ∧
      (∀ a, base + (largeParams c U V w k n_max).hSpace ≤ a → a ∉ Aux27Footprint pcx.rc) := by
  intro pcx
  refine ⟨fun a ha hin => ?_, fun a ha hin => ?_⟩
  · simp only [Aux27Footprint, Set.mem_Ico, pcx, mkSlotPayloadCtx, mkSlotRouterCtx,
      SlotRouterCtx.offReg] at hin
    unfold offAuxRegion at ha hin
    omega
  · simp only [Aux27Footprint, Set.mem_Ico, pcx, mkSlotPayloadCtx, mkSlotRouterCtx,
      SlotRouterCtx.offReg] at hin
    have hph : (largeParams c U V w k n_max).hSpace =
        headerWords + hashTotalWords c w n_max + 32 * auxRegionWords w n_max := rfl
    have h28 : 28 * auxRegionWords w n_max ≤ 32 * auxRegionWords w n_max :=
      Nat.mul_le_mul_right _ (by decide)
    unfold offAuxRegion at hin
    omega

private theorem readPacked_aux_congr_of_outside_aux27 {c U V w k n_max base : ℕ}
    {s s' : Memory.State} (hw : 0 < w)
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc, s'.mem a = s.mem a)
    {j N b : ℕ} (hj : j ≤ 26) (hbits : N * b ≤ n_max) {idx : ℕ} (hidx : idx < N) :
    readPacked (base + offAuxRegion c w n_max j) b w s'.mem idx =
      readPacked (base + offAuxRegion c w n_max j) b w s.mem idx := by
  refine readPacked_congr hw (N := N) (fun addr haddr => hout addr ?_) hidx
  have hpw := packedWords_le_aux hw hbits
  refine (not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V) (k := k)).1 addr ?_
  unfold offAuxRegion at haddr ⊢
  have : (j + 1) * auxRegionWords w n_max ≤ 27 * auxRegionWords w n_max :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_one_mul] at this
  omega

private theorem hvba_outside_aux27 {c U V w k n_max base : ℕ}
    {s s' : Memory.State} (vp : VBAParams) {arr : ℕ → MiniArray ℕ vp.G}
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc, s'.mem a = s.mem a)
    (hvba_env : VBAEnv vp.frp.w vp) (hvb : vp.frp.base = base)
    (hvr : vp.regWords = auxRegionWords w n_max)
    (hva : vp.offAux + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 27)
    (hvm : vp.offMeta = offMeta (largeParams c U V w k n_max))
    (hrep : VarBitArrayRep vp arr s.mem) :
    VarBitArrayRep vp arr s'.mem := by
  obtain ⟨hnot_below, hnot_above⟩ := not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V)
    (k := k) (w := w) (n_max := n_max) (base := base)
  have hiI : vp.instIdx < 3 := hvba_env.instIdx_lt
  have hhdr_lt : ∀ off < 2, vp.frp.base + 16 + 2 * vp.instIdx + off <
      base + offAuxRegion c w n_max 27 := fun off hoff => by
    rw [hvb]
    unfold offAuxRegion headerWords
    omega
  refine VarBitArrayRep.congr_mem hvba_env hrep
    ⟨by simpa only [Nat.add_zero] using hout _ (hnot_below _ (hhdr_lt 0 (by decide))),
      hout _ (hnot_below _ (hhdr_lt 1 (by decide)))⟩
    (fun addr haddr => hout addr (hnot_below addr (by
      rw [hvb, hvr] at haddr
      omega)))
    (fun p _ => ?_)
  rw [hout _ (hnot_above _ ?_)]
  rw [hvb, hvm]
  unfold offMeta offElev offOcc offVal offQuot
  have := Nat.zero_le (p / vp.frp.w)
  omega

private theorem slotRecordAt_outside_aux27 {c U V w k n_max base : ℕ}
    {s s' : Memory.State} (hw : 0 < w) (hth : kickThreshold c ≤ n_max)
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc, s'.mem a = s.mem a)
    (coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max)))
    (offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)) (slot : ℕ) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    slotRecordAt pcx k s'.mem coArr offArr slot =
      slotRecordAt pcx k s.mem coArr offArr slot := by
  intro pcx
  have hrb := routerAuxBits_le_nMax hth
  let p := largeParams c U V w k n_max
  unfold slotRecordAt
  by_cases hcond : slot < pcx.rc.nMax ∧ 0 < pcx.dims.coDepthG ∧ 0 < pcx.dims.baseG ∧
      0 < pcx.dims.cPerFac
  swap
  · rw [dite_eq_right hcond, dite_eq_right hcond]
  rw [dite_eq_left hcond, dite_eq_left hcond]
  have hs_lt : slot < n_max := hcond.1
  have hmain_disj {off N b : ℕ} (hoff : (largeParams c U V w k n_max).hSpace ≤ off)
      {idx : ℕ} (hidx : idx < N) :
      readPacked (base + off) b w s'.mem idx = readPacked (base + off) b w s.mem idx :=
    readPacked_congr hw (N := N) (fun addr haddr => hout addr
      ((not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V) (k := k)).2 addr (by omega))) hidx
  have hocc_eq : readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s'.mem slot =
      readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s.mem slot :=
    hmain_disj ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hs_lt
  have hquot_eq : readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w
      s'.mem slot = readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w
      s.mem slot := hmain_disj le_rfl hs_lt
  have hval_eq : readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w
      s'.mem slot = readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w
      s.mem slot := hmain_disj (Nat.le_add_right _ _) hs_lt
  have hoff_eq (j : ℕ) : pcx.rc.base + pcx.rc.offReg j = base + offAuxRegion c w n_max j := by
    dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    rw [offAuxRegion_add, Nat.zero_add]
  have hbw_eq : bWrapAt pcx.rc s'.mem slot = bWrapAt pcx.rc s.mem slot := by
    unfold bWrapAt
    rw [hoff_eq 4, show pcx.rc.w = w from rfl]
    exact readPacked_aux_congr_of_outside_aux27 (U := U) (V := V) (k := k) (j := 4)
      hw hout (by decide) (by omega) hs_lt
  rw [hocc_eq]
  split_ifs with hocc0 hz1
  · rfl
  · rw [hquot_eq, hval_eq, hbw_eq]
  · have hz2_lt : slot - pcx.rc.z1Slots < zone2Slots n_max := by
      have hz1_eq : pcx.rc.z1Slots =
          SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max := by
        dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.z1Slots]
        rw [← cubbyExp, ← cubbySize]
        rfl
      unfold zone2Slots
      rw [← hz1_eq]
      omega
    have hfc_eq : z2SlotFcAt pcx.rc s'.mem (slot - pcx.rc.z1Slots) =
        z2SlotFcAt pcx.rc s.mem (slot - pcx.rc.z1Slots) := by
      unfold z2SlotFcAt
      rw [hoff_eq 7, show pcx.rc.w = w from rfl, show pcx.rc.ptrB = ptrBits n_max from rfl]
      exact readPacked_aux_congr_of_outside_aux27 (U := U) (V := V) (k := k) (j := 7)
        hw hout (by decide) hrb.2.2.1 hz2_lt
    have hsp_eq : z2SlotSPrefAt pcx.rc s'.mem (slot - pcx.rc.z1Slots) =
        z2SlotSPrefAt pcx.rc s.mem (slot - pcx.rc.z1Slots) := by
      unfold z2SlotSPrefAt
      rw [hoff_eq 23, show pcx.rc.w = w from rfl,
        show 6 * pcx.rc.ell = 6 * Dynamic.logLogFactor n_max from rfl]
      exact readPacked_aux_congr_of_outside_aux27 (U := U) (V := V) (k := k) (j := 23)
        hw hout (by decide) hrb.2.2.2.1 hz2_lt
    rw [hquot_eq, hval_eq, hbw_eq]
    simp only [hfc_eq, hsp_eq]

private theorem lvlTabsBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (Dynamic.logLogFactor n_max + 2) * Dynamic.logLogFactor n_max ≤ n_max := by
  obtain ⟨-, h1, h2, -⟩ := bfr_bounds_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  have h2L : 0 < slabScale n_max := (by decide : 0 < 2).trans_le (two_le_slabScale n_max)
  have hpow2 : (Dynamic.logLogFactor n_max + 2) * Dynamic.logLogFactor n_max ≤
      (slabScale n_max) ^ 2 :=
    (Nat.mul_le_mul (by omega) Nat.lt_two_pow_self.le).trans_eq (sq _).symm
  exact hpow2.trans
    ((Nat.pow_le_pow_right h2L (by decide : 2 ≤ 12)).trans (slabScale_pow12_le_nMax hth))

/-- Preservation of `SeedPrefixRep`, `FRTablesRep`, `LevelTabsRep`, `VarBitArrayRep` (`coVBA`,
`offVBA`, `sPrefVBAParams`), and `slotRecordAt` across any transition modifying only
`AuxRegion 27`. -/
theorem slotDecodeInvs_of_outside_aux27 {c U V w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s s' : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {spArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc,
      s'.mem a = s.mem a) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    (SeedPrefixRep base c U w n_max 32 θ s.mem → SeedPrefixRep base c U w n_max 32 θ s'.mem) ∧
      (FRTablesRep pcx.frp s.mem → FRTablesRep pcx.frp s'.mem) ∧
      (LevelTabsRep pcx.ltp k s.mem → LevelTabsRep pcx.ltp k s'.mem) ∧
      (VarBitArrayRep pcx.coVBA coArr s.mem → VarBitArrayRep pcx.coVBA coArr s'.mem) ∧
      (VarBitArrayRep pcx.offVBA offArr s.mem → VarBitArrayRep pcx.offVBA offArr s'.mem) ∧
      (VarBitArrayRep (sPrefVBAParams pcx) spArr s.mem →
        VarBitArrayRep (sPrefVBAParams pcx) spArr s'.mem) ∧
      (∀ slot, slotRecordAt pcx k s'.mem coArr offArr slot =
        slotRecordAt pcx k s.mem coArr offArr slot) := by
  intro pcx
  obtain ⟨hw, -⟩ := fits_w_of_totalSpace hfit
  have henv_pcx := slotPayloadEnv_mkSlotPayloadCtx (k := k) hth hn hnU hU hV hfit
  have hsp_env := sPrefVBAEnv_mkSlotPayloadCtx (k := k) hth hn hfit
  obtain ⟨hbP, hbS, hbK⟩ := frTablesBits_le_nMax hth
  have hnot_below := (not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V) (k := k)
    (w := w) (n_max := n_max) (base := base)).1
  have hreg_disj := fun j N b hj hbits idx hidx =>
    readPacked_aux_congr_of_outside_aux27 (U := U) (V := V) (k := k) (j := j) (N := N) (b := b)
      hw hout hj hbits (idx := idx) hidx
  have hreg27 {r : ℕ} (hr : r + 3 ≤ 27) :
      pcx.rc.offReg r + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 27 := by
    dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    rw [offAuxRegion_add, Nat.zero_add, offAuxRegion_add]
    exact offAuxRegion_mono hr
  refine ⟨?_, ?_, ?_,
    hvba_outside_aux27 pcx.coVBA hout henv_pcx.coEnv rfl rfl (hreg27 (by decide)) rfl,
    hvba_outside_aux27 pcx.offVBA hout henv_pcx.offEnv rfl rfl (hreg27 (by decide)) rfl,
    hvba_outside_aux27 (sPrefVBAParams pcx) hout hsp_env rfl rfl (hreg27 (by decide)) rfl,
    slotRecordAt_outside_aux27 hw hth hout coArr offArr⟩
  · intro hs
    refine hs.congr_mem hw fun a ha1 ha2 => hout a (hnot_below a ?_)
    unfold offAuxRegion hashTotalWords
    have : 32 * seedSpace c w n_max ≤ numHashSeeds c * seedSpace c w n_max :=
      Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds c))
    omega
  · intro ⟨hP, hS, hK⟩
    refine ⟨fun x hx => (hreg_disj 0 _ _ (by decide) hbP x hx).trans (hP x hx),
      fun x hx r hr => (hreg_disj 2 _ _ (by decide) hbS _ (pcx.frp.selIdx_lt hx hr)).trans
        (hS x hx r hr),
      fun pk hpk bl hbl th hth_lt => (hreg_disj 3 _ _ (by decide) hbK _
        (pcx.frp.kickIdx_lt hpk hbl hth_lt)).trans (hK pk hpk bl hbl th hth_lt)⟩
  · intro ⟨h1, h2, h3⟩
    have hell_eq : pcx.ltp.ell = Dynamic.logLogFactor n_max := rfl
    have hoff_eq : pcx.ltp.frp.base + pcx.ltp.offLvl = base + offAuxRegion c w n_max 1 := by
      dsimp only [pcx, mkSlotPayloadCtx, SlotPayloadCtx.ltp, mkFRTablesParams, mkSlotRouterCtx,
        SlotRouterCtx.offReg]
      rw [offAuxRegion_add, Nat.zero_add]
    have hw_eq : pcx.ltp.frp.w = w := rfl
    unfold LevelTabsRep
    rw [hell_eq, hoff_eq, hw_eq] at h1 h2 h3 ⊢
    have hreg1 := fun idx hidx =>
      hreg_disj 1 (Dynamic.logLogFactor n_max + 2) (Dynamic.logLogFactor n_max)
        (by decide) (lvlTabsBits_le_nMax hth) idx hidx
    exact ⟨fun j hj => (hreg1 j (by omega)).trans (h1 j hj),
      (hreg1 _ (by omega)).trans h2, (hreg1 _ (by omega)).trans h3⟩

/-! ### 4. Closed non-vacuity and concrete execution witness -/

private def witM : ℕ := bMinKick 1
private def witNMax : ℕ := kickThreshold 1
private def witW : ℕ := 2 * witM + 100
private def witTotal : ℕ := totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)

private theorem witM_ge : 26224640 ≤ witM := le_bMinKick 1
private theorem witNMax_eq : witNMax = 2 ^ witM := rfl
private theorem witW_eq : witW = 2 * witM + 100 := rfl
private theorem wit_hth : kickThreshold 1 ≤ witNMax := le_rfl
private theorem wit_hn_lt : witNMax < 2 ^ witW :=
  witNMax_eq ▸ witW_eq ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by
    have := witM_ge
    omega)

private theorem wit_m20_le_w : witM + 20 ≤ witW := by
  have := witM_ge
  rw [witW_eq]
  omega

private theorem witness_total_fits : Fits witW witTotal := by
  set p := largeParams 1 witNMax witNMax witW 1 witNMax
  have hw_def : witW = 2 * witM + 100 := witW_eq
  have hn_eq : witNMax = 2 ^ witM := witNMax_eq
  have hm26 : 26224640 ≤ witM := witM_ge
  have hpw : ∀ {N kB : ℕ}, kB ≤ witW → N ≤ 65536 * witNMax →
      packedWords N kB witW ≤ 65536 * witNMax + 2 := fun {N kB} hk hN => by
    unfold packedWords
    have hmul : N * kB ≤ (65536 * witNMax) * witW := Nat.mul_le_mul hN hk
    have h1 : N * kB + witW - 1 < witW * (65536 * witNMax + 1) := by
      rw [Nat.mul_add, mul_one, Nat.mul_comm witW (65536 * witNMax)]
      omega
    exact Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1)) 2
  have hhash : hashTotalWords 1 witW witNMax ≤ witNMax + 7 * numHashSeeds 1 :=
    (mul_seedSpace_le (c := 1) (w := witW) (by omega) wit_hth le_rfl).trans
      (Nat.add_le_add (Nat.div_le_self _ _) le_rfl)
  have hkey_le : keyBits witNMax ≤ witM + 1 :=
    Nat.clog_le_of_le_pow (hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega))
  have hqb : quotBits p ≤ witW := by
    dsimp only [p, largeParams, mkKickTreeParams, quotBits]
    simp only [↓reduceIte]
    unfold fullQuotBits
    exact (Nat.sub_le _ _).trans (by omega)
  have hvb : valBits witNMax ≤ witW :=
    (Nat.clog_le_of_le_pow hn_eq.le).trans (by omega)
  have hw_pos : 0 < witW := by omega
  have hmb : metaBits p ≤ witW := metaBits_le_of_lt_pow hw_pos
    (show p.nMax < 2 ^ p.w from wit_hn_lt)
  have htot := totalSpace_eq p
  have hph : p.hSpace = headerWords + hashTotalWords 1 witW witNMax + auxTotalWords witW witNMax :=
    rfl
  have hpq : quotWords p ≤ 65536 * witNMax + 2 :=
    hpw hqb (Nat.le_mul_of_pos_left witNMax (by decide))
  have hpv : valWords p ≤ 65536 * witNMax + 2 :=
    hpw hvb (Nat.le_mul_of_pos_left witNMax (by decide))
  have hpo : occWords p ≤ 65536 * witNMax + 2 :=
    hpw (by omega) (by
      change 4 * witNMax ≤ _
      omega)
  have hpe : elevWords p ≤ 65536 * witNMax + 2 :=
    hpw (by omega : 1 ≤ witW) (Nat.le_mul_of_pos_left witNMax (by decide))
  have hpm : metaWords p ≤ 65536 * witNMax + 2 := hpw hmb le_rfl
  have hnum_le : numHashSeeds 1 ≤ 4000 := by
    unfold numHashSeeds SuccinctWhp.cEff
    decide
  have hle : witTotal ≤ 400000 * witNMax + 30000 := by
    change totalSpace p ≤ _
    rw [htot, hph]
    unfold auxTotalWords headerWords numAuxRegions
    have := Nat.div_le_self witNMax witW
    omega
  have hn9 : 30000 ≤ witNMax := hn_eq ▸ (by decide : 30000 ≤ 2 ^ 15).trans
    (Nat.pow_le_pow_right two_pos (by omega))
  have hlt2 : 400001 * witNMax < 2 ^ (witM + 20) := by
    rw [hn_eq, Nat.add_comm witM 20, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  have h400 : 400000 * witNMax + 30000 ≤ 400001 * witNMax :=
    (Nat.add_le_add_left hn9 (400000 * witNMax)).trans_eq (Nat.succ_mul 400000 witNMax).symm
  exact hle.trans_lt ((h400.trans_lt hlt2).trans_le
    (Nat.pow_le_pow_right two_pos wit_m20_le_w))

private theorem witness_zero_total_fits :
    Fits witW (0 + totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)) := by
  rw [Nat.zero_add]
  exact witness_total_fits

private theorem wit_payloadEnv :
    SlotPayloadEnv witW (mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0) :=
  slotPayloadEnv_mkSlotPayloadCtx wit_hth wit_hn_lt le_rfl wit_hn_lt.le wit_hn_lt.le
    witness_zero_total_fits

private theorem wit_h32_le : offAuxRegion 1 witW witNMax 32 ≤ witTotal := by
  have haux_tot : auxTotalWords witW witNMax = 32 * auxRegionWords witW witNMax := by
    unfold auxTotalWords auxRegionWords numAuxRegions
    rfl
  have hlp : (largeParams 1 witNMax witNMax witW 1 witNMax).hSpace =
      offAuxRegion 1 witW witNMax 32 := by
    unfold offAuxRegion
    rw [← haux_tot]
    rfl
  change _ ≤ totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)
  rw [totalSpace_eq, hlp]
  omega

private theorem wit_frp_valid :
    (mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0).frp.Valid witTotal := by
  have hbits := frTablesBits_le_nMax wit_hth
  have hpw0 := packedWords_le_aux wit_payloadEnv.rcEnv.w_pos hbits.1
  have hpw2 := packedWords_le_aux wit_payloadEnv.rcEnv.w_pos hbits.2.1
  have hpw3 := packedWords_le_aux wit_payloadEnv.rcEnv.w_pos hbits.2.2
  have hb := bfr_bounds_of_kickThreshold wit_hth
  have hell := sixtyFive_le_logLogFactor wit_hth
  have hlog := Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le wit_hth).ne' wit_hn_lt
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · change 2 ≤ bfr witNMax
    omega
  · change 4 * bfr witNMax < witW
    omega
  all_goals
    dsimp only [mkSlotPayloadCtx, mkFRTablesParams, mkSlotRouterCtx, SlotRouterCtx.offReg]
    simp only [Nat.zero_add]
  · exact ((offAuxRegion_succ_le (by decide : 0 + 1 ≤ 32)).trans wit_h32_le).trans'
      (Nat.add_le_add_left hpw0 _)
  · exact ((offAuxRegion_succ_le (by decide : 2 + 1 ≤ 32)).trans wit_h32_le).trans'
      (Nat.add_le_add_left hpw2 _)
  · exact ((offAuxRegion_succ_le (by decide : 3 + 1 ≤ 32)).trans wit_h32_le).trans'
      (Nat.add_le_add_left hpw3 _)
  · exact (Nat.add_le_add_left hpw0 _).trans (offAuxRegion_succ_le (by decide : 0 + 1 ≤ 2))
  · exact (Nat.add_le_add_left hpw0 _).trans (offAuxRegion_succ_le (by decide : 0 + 1 ≤ 3))
  · exact (Nat.add_le_add_left hpw2 _).trans (offAuxRegion_succ_le (by decide : 2 + 1 ≤ 3))

private theorem witness_payload_pre :
    let pcx := mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0
    SlotPayloadPre witW pcx ⟨fun _ => 0, witTotal⟩ ∧
      VBAEnv witW (sPrefVBAParams pcx) ∧
      Memory.WellFormed witW ⟨fun _ => 0, witTotal⟩ := by
  have hsp_env := sPrefVBAEnv_mkSlotPayloadCtx wit_hth wit_hn_lt witness_zero_total_fits
  let p := largeParams 1 witNMax witNMax witW 1 witNMax
  have hpre : SlotPayloadPre witW (mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0)
      ⟨fun _ => 0, witTotal⟩ := by
    refine ⟨wit_payloadEnv, wit_frp_valid, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx]
    all_goals simp only [Nat.zero_add]
    · rw [offAuxRegion_add, Nat.zero_add]
      exact wit_h32_le
    · exact quot_end_le_totalSpace p
    · exact val_end_le_totalSpace p
    · have hpo_le : packedWords witNMax 1 witW ≤ occWords p := by
        unfold occWords occLen packedWords
        exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left witNMax (by decide))) _)) 2
      exact (Nat.add_le_add_left hpo_le _).trans (occ_end_le_totalSpace p)
    · have hmeta_le := (vbaSlicePages_bounds (c := 1) (U := witNMax) (V := witNMax) (k := 1)
        (n_max := witNMax)).2.1 wit_payloadEnv.rcEnv.w_pos 2 (by decide)
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using hmeta_le) _).trans
        (meta_end_le_totalSpace p)
  exact ⟨hpre, hsp_env, witness_total_fits, fun _ => Nat.two_pow_pos _⟩

private theorem witness_ltp_mem_bounds {a : ℕ}
    (ha : a ∈ (mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0).ltp.region) :
    offAuxRegion 1 witW witNMax 1 ≤ a ∧ a < offAuxRegion 1 witW witNMax 2 := by
  have hm26 := witM_ge
  have hw_def := witW_eq
  have hcub_pos : 0 < (mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0).rc.numCubbies :=
    Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds wit_hth).bot_lt
  have hltp_pw := ltp_packedWords_le wit_payloadEnv.rcEnv hcub_pos
  dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx] at hltp_pw
  simp only [mkSlotPayloadCtx, SlotPayloadCtx.ltp, mkFRTablesParams, mkSlotRouterCtx,
    SlotRouterCtx.offReg, LevelTabsParams.region, Set.mem_Ico, Nat.zero_add,
    offAuxRegion_add] at ha
  have h12 : offAuxRegion 1 witW witNMax 1 + auxRegionWords witW witNMax =
      offAuxRegion 1 witW witNMax 2 := by
    rw [← Nat.one_mul (auxRegionWords witW witNMax), offAuxRegion_add]
  omega

private theorem witness_frp_mem_bounds {a : ℕ}
    (ha : a ∈ (mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0).frp.allRegion) :
    (offAuxRegion 1 witW witNMax 0 ≤ a ∧ a < offAuxRegion 1 witW witNMax 1) ∨
      (offAuxRegion 1 witW witNMax 2 ≤ a ∧ a < offAuxRegion 1 witW witNMax 4) := by
  have hm26 := witM_ge
  have hw_def := witW_eq
  have hbits := frTablesBits_le_nMax wit_hth
  have hpw0 := packedWords_le_aux (by omega : 0 < witW) hbits.1
  have hpw2 := packedWords_le_aux (by omega : 0 < witW) hbits.2.1
  have hpw3 := packedWords_le_aux (by omega : 0 < witW) hbits.2.2
  have h01 := offAuxRegion_succ_le (c := 1) (w := witW) (n_max := witNMax) (by decide : 0 + 1 ≤ 1)
  have h24 := offAuxRegion_succ_le (c := 1) (w := witW) (n_max := witNMax) (by decide : 2 + 1 ≤ 4)
  have h34 := offAuxRegion_succ_le (c := 1) (w := witW) (n_max := witNMax) (by decide : 3 + 1 ≤ 4)
  simp only [mkSlotPayloadCtx, mkFRTablesParams, mkSlotRouterCtx,
    FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
    FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico, Nat.zero_add] at ha
  rcases ha with (hP | hS) | hK
  · exact Or.inl ⟨hP.1, by omega⟩
  · exact Or.inr ⟨hS.1, by omega⟩
  · have := offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) (by decide : 2 ≤ 3)
    exact Or.inr ⟨by omega, by omega⟩

private theorem witness_init_state :
    let pcx := mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0
    ∃ t₂ : Memory.State, Memory.WellFormed witW t₂ ∧ t₂.frontier = witTotal ∧
      FRTablesRep pcx.frp t₂.mem ∧ LevelTabsRep pcx.ltp 1 t₂.mem ∧
      VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) t₂.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) t₂.mem ∧
      VarBitArrayRep (sPrefVBAParams pcx) (fun _ => MiniArray.init 0) t₂.mem ∧
      SeedPrefixRep 0 1 witNMax witW witNMax 32
        (extractSeedPrefix 0 1 witNMax witW witNMax 32 (fun _ => 0)) t₂.mem := by
  set pcx := mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0
  obtain ⟨hpre, hsp_env, hwf0⟩ := witness_payload_pre
  obtain ⟨_, t₁, _, _, _, hmod₁, hfr₁, hwf₁, hrep₁⟩ :=
    (framedTriple_initFRTablesGen pcx.frp ⟨fun _ => 0, witTotal⟩ hwf0 hpre.frpValid).exists_eq
  have hcub_pos : 0 < pcx.rc.numCubbies :=
    Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds wit_hth).bot_lt
  obtain ⟨_, _, hltp_pre⟩ := vbaPre_of_pre hpre hcub_pos
  have hdisj₁ : Disjoint pcx.ltp.region pcx.ltp.frp.allRegion :=
    Set.disjoint_left.mpr fun a ha hfrp => by
      have hl := witness_ltp_mem_bounds ha
      rcases witness_frp_mem_bounds hfrp with hlo | hhi <;> omega
  obtain ⟨_, t₂, _, _, _, hmod₂, hlvl₂, hfr₂, hwf₂, hrep₂⟩ :=
    (framedTriple_initLevelTabsGen (k := 1) ⟨hltp_pre.1, hfr₁ ▸ hltp_pre.2.1, hfr₁ ▸ hltp_pre.2.2⟩
      hrep₁ hwf₁ hdisj₁).exists_eq
  have h0_lt_tot : offAuxRegion 1 witW witNMax 0 ≤ witTotal :=
    (offAuxRegion_mono (by decide : 0 ≤ 32)).trans wit_h32_le
  have hclr : ∀ x, x < witTotal →
      x < offAuxRegion 1 witW witNMax 0 ∨ offAuxRegion 1 witW witNMax 4 ≤ x →
      t₂.mem x = 0 := fun x hx h => by
    have h01 := offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) (by decide : 0 ≤ 1)
    have h02 := offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) (by decide : 0 ≤ 2)
    have h14 := offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) (by decide : 1 ≤ 4)
    have h24 := offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) (by decide : 2 ≤ 4)
    refine (hmod₂.2 x (hfr₁.symm ▸ hx) fun hltp => ?_).trans (hmod₁.2 x hx fun hfrp => ?_)
    · have := witness_ltp_mem_bounds hltp
      omega
    · rcases witness_frp_mem_bounds hfrp with hlo | hhi <;> omega
  have hvba0 (vp : VBAParams) (henv : VBAEnv vp.frp.w vp) (h16 : vp.frp.base = 0) {r : ℕ}
      (hr : 4 ≤ r ∧ r + 3 ≤ 32) (hoff : vp.offAux = offAuxRegion 1 witW witNMax r)
      (hreg : vp.regWords = auxRegionWords witW witNMax) :
      VarBitArrayRep vp (fun _ => MiniArray.init 0) t₂.mem := by
    have hinst := henv.instIdx_lt
    have hlo := (offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) hr.1).trans_eq hoff.symm
    have hhi : vp.offAux + 3 * vp.regWords ≤ offAuxRegion 1 witW witNMax 32 := by
      rw [hoff, hreg, offAuxRegion_add]
      exact offAuxRegion_mono hr.2
    have h64_0 : headerWords ≤ offAuxRegion 1 witW witNMax 0 := by
      unfold offAuxRegion
      omega
    unfold headerWords at h64_0
    have h32 := wit_h32_le
    exact vbaRep_of_zero henv
      ⟨hclr _ (by omega) (Or.inl (by omega)), hclr _ (by omega) (Or.inl (by omega))⟩
      fun a ⟨ha1, ha2⟩ => hclr a (by omega) (Or.inr (by omega))
  have hreg_off : ∀ r, pcx.rc.offReg r = offAuxRegion 1 witW witNMax r := fun r => by
    dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    rw [offAuxRegion_add, Nat.zero_add]
  refine ⟨t₂, hwf₂, hfr₂.trans hfr₁, hrep₂, hlvl₂,
    hvba0 pcx.coVBA hpre.env.coEnv rfl (by decide) (hreg_off 14) rfl,
    hvba0 pcx.offVBA hpre.env.offEnv rfl (by decide) (hreg_off 17) rfl,
    hvba0 (sPrefVBAParams pcx) hsp_env rfl (by decide) (hreg_off 20) rfl,
    SeedPrefixRep.congr_mem wit_payloadEnv.rcEnv.w_pos
      (fun _ => BitPackedDoubleTabulation.seedRep_extractSeed (Nat.two_pow_pos _))
      fun a _ ha2 => by
        have h32 : 32 * seedSpace 1 witW witNMax ≤ hashTotalWords 1 witW witNMax :=
          Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 1))
        have ha_lt : a < offAuxRegion 1 witW witNMax 0 := by
          unfold offAuxRegion
          omega
        exact hclr a (ha_lt.trans_le h0_lt_tot) (Or.inl ha_lt)⟩

private example :
    ∃ (c U V w k n_max base : ℕ) (s s' : Memory.State),
      let pcx := mkSlotPayloadCtx c U V w k n_max base
      let qenv := mkQEnv c U w k n_max base
      let θ := extractSeedPrefix base c U w n_max 32 s.mem
      SaltBuildEnv w ⟨pcx, qenv, ⟨2, bktTableExp 2, bktTableCells 2, 0, sMaxKick c n_max⟩⟩ ∧
      SaltedEvalEnv w ⟨qenv, 0, 0, 0⟩ ∧ bktTableCells 2 ≤ z2PageCells n_max ∧
      Memory.FramedTriple w s (evalSaltedAtProg ⟨qenv, 0, 0, 0⟩) (singleEvalCost c + 1) ∅
        (fun r t => r = evalSingleSeed c U n_max 0 θ 0 0 (SuccinctWhp.bCharWhp n_max) ∧
          t = s) ∧
      (∀ a ∉ Aux27Footprint pcx.rc, s'.mem a = s.mem a) ∧
      SeedPrefixRep base c U w n_max 32 θ s'.mem ∧ FRTablesRep pcx.frp s'.mem ∧
      LevelTabsRep pcx.ltp k s'.mem ∧ VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) s'.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) s'.mem ∧
      VarBitArrayRep (sPrefVBAParams pcx) (fun _ => MiniArray.init 0) s'.mem := by
  obtain ⟨t₂, _, hfr_eq, hrep₂, hlvl₂, hco₂, hoff₂, hsp₂, hseeds₂⟩ := witness_init_state
  set pcx := mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0
  set qenv := mkQEnv 1 witNMax witW 1 witNMax 0
  set θ := extractSeedPrefix 0 1 witNMax witW witNMax 32 t₂.mem
  have hθ_eq : θ = extractSeedPrefix 0 1 witNMax witW witNMax 32 (fun _ => 0) :=
    funext fun i => BitPackedDoubleTabulation.extractSeed_eq_of_seedRep (hseeds₂ i)
  rw [← hθ_eq] at hseeds₂
  have hle_seeds : 0 + headerWords + 32 * seedSpace 1 witW witNMax ≤ witTotal := by
    have h32 : 32 * seedSpace 1 witW witNMax ≤ hashTotalWords 1 witW witNMax :=
      Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 1))
    have h0 := wit_h32_le
    unfold offAuxRegion at h0
    omega
  have hfit_seeds : Fits witW (0 + headerWords + 32 * seedSpace 1 witW witNMax) :=
    witness_total_fits.of_le hle_seeds
  have hqw := quotientWitness_of_seedPrefixRep (k := 1) wit_hth wit_hn_lt le_rfl wit_hn_lt.le
    hfit_seeds hseeds₂
  have hm2_cap : 2 ≤ z2CapKick 1 witNMax := (bktCapKick_le_z2CapKick wit_hth).trans' (by
    unfold bktCapKick
    have := sixtyFive_le_logLogFactor wit_hth
    omega)
  let s' : Memory.State := ⟨Function.update t₂.mem (pcx.rc.base + pcx.rc.offReg 27) 1, t₂.frontier⟩
  have hout : ∀ a ∉ Aux27Footprint pcx.rc, s'.mem a = t₂.mem a := fun a ha =>
    Function.update_of_ne (fun heq => ha ⟨heq.ge, by
      rw [heq]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (by decide))⟩) 1 t₂.mem
  have hinv := slotDecodeInvs_of_outside_aux27 (c := 1) (U := witNMax) (V := witNMax)
    (k := 1) (θ := θ) wit_hth wit_hn_lt le_rfl wit_hn_lt.le wit_hn_lt.le witness_zero_total_fits
    (coArr := fun _ => MiniArray.init 0) (offArr := fun _ => MiniArray.init 0)
    (spArr := fun _ => MiniArray.init 0) hout
  exact ⟨1, witNMax, witNMax, witW, 1, witNMax, 0, t₂, s',
    SaltBuildEnv.mk 1 witNMax witNMax 1 witNMax 0 wit_hth wit_hn_lt le_rfl wit_hn_lt.le wit_hn_lt.le
      witness_zero_total_fits rfl rfl le_rfl hm2_cap rfl rfl (by decide) rfl,
    SaltedEvalEnv.mk 1 witNMax 1 witNMax 0 wit_hth wit_hn_lt le_rfl wit_hn_lt.le hfit_seeds rfl,
    (bktTableCells_le_z2PageCells wit_hth hm2_cap).2,
    evalSaltedAtProg_framedTriple (idx := ⟨0, by decide⟩) hqw hseeds₂ (hfr_eq ▸ hle_seeds)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    hout, hinv.1 hseeds₂, hinv.2.1 hrep₂, hinv.2.2.1 hlvl₂,
    hinv.2.2.2.1 hco₂, hinv.2.2.2.2.1 hoff₂, hinv.2.2.2.2.2.1 hsp₂⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
