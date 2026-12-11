/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.IntraNR
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Injective Key Quotienting and Auxiliary Hash Codecs for `k`-Kick Trees

This module defines and verifies the three parameter-free Word-RAM `Memory.Prog` evaluators
(`evalAuxKeyGenProg`, `encodeKeyGenProg`, `decodeKeyGenProg`), their specialized forms
(`evalAuxKeyProg`, `encodeKeyProg`, `decodeKeyProg`), uniform width-free `Realizes .exact`
certificates, exact `O_c(1)` memory charges, and read-only `Memory.FramedTriple` refinement
specifications against `evalAuxKey`, `encodeKey`, and `decodeKey`, supporting Sections 5.1 and
5.3 of [BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalAuxKeyGenProg`, `encodeKeyGenProg`,
  `decodeKeyGenProg`: parameter-free `Memory.Prog` evaluators for auxiliary hashes, forward key
  quotienting, and left-inverse key reconstruction.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalAuxKeyProg`, `encodeKeyProg`,
  `decodeKeyProg`: specialized evaluators at `(c, U, w, k, n_max, base)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_evalAuxKeyGen`,
  `realizes_encodeKeyGen`, `realizes_decodeKeyGen`, `clientState_evalAuxKeyGenProg`,
  `clientState_encodeKeyGenProg`, `clientState_decodeKeyGenProg`: uniform width-free
  (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificates and read-only state
  preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.memoryCost_evalAuxKeyProg`,
  `memoryCost_encodeKeyProg`, `memoryCost_decodeKeyProg`: exact memory charges
  (`4 * singleEvalCost c`, `28 * singleEvalCost c`, `28 * singleEvalCost c`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalAuxKeyProg_spec`, `encodeKeyProg_spec`,
  `decodeKeyProg_spec`: read-only `Memory.FramedTriple` specifications (empty frame `∅`,
  `ValidHistory` admissibility, unchanged state, exact pure refinement).

## Implementation notes

Packed intermediate words (`inCubWord`, `pfxWord`, `inPreWord`, `uRestWord`) are kept as private
reducible `abbrev`s paired with `Prop`-valued bound structures (`InCubBounds`, `InPreBounds`,
`URestReconstructBounds`, `InCubRealize`, `InPreRealize`, `EncodeKeyWordBounds`,
`DecodeKeyWordBounds`) so realization and framed-triple proofs access every sub-bound by name
without `let`-bindings in theorem statements or nested conjunction projections. The intra-cubby
7-block Naor–Reingold loop (`QuotientCodeProg.IntraNR`) is imported privately since none of its
declarations appear in the public API signatures here.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local wram_arith] cubbyExp bChunk

/-! ### Private Bit-Packing Range Bounds and Realization Helpers -/

private abbrev inCubWord (fBits shCubQ fac uSlot quot : ℕ) : ℕ :=
  (fac ||| (uSlot <<< fBits)) ||| (quot <<< shCubQ)

private abbrev pfxWord (fBits fac cLocal : ℕ) : ℕ :=
  fac ||| (cLocal <<< fBits)

private abbrev inPreWord (fBits shPfxHi shPreQ fac cLocal bWrap quot : ℕ) : ℕ :=
  (pfxWord fBits fac cLocal ||| (bWrap <<< shPfxHi)) ||| (quot <<< shPreQ)

private abbrev uRestWord (sixEll uCub uSlot quot : ℕ) : ℕ :=
  (uCub ||| (uSlot <<< sixEll)) ||| (quot <<< (sixEll + sixEll))

private structure InCubBounds (U n_max fac uSlot quot : ℕ) : Prop where
  slotShiftLt : uSlot <<< SuccinctWhp.bWhp n_max < 2 ^ (keyBits U - cubbyExp n_max)
  quotShiftLt : quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max) <
    2 ^ (keyBits U - cubbyExp n_max)
  facSlotLt : fac ||| (uSlot <<< SuccinctWhp.bWhp n_max) < 2 ^ (keyBits U - cubbyExp n_max)
  packedLt : inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
    fac uSlot quot < 2 ^ (keyBits U - cubbyExp n_max)

private theorem inCubBounds_of_geom {U w n_max fac uSlot quot : ℕ} (g : KickGeom U w n_max)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hslot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InCubBounds U n_max fac uSlot quot := by
  have hadd := g.hadd_m
  have hma := g.hm_le_a
  unfold fullQuotBits bucketIndexBits at hquot
  refine ⟨by fits, by fits, by fits, ?_⟩
  dsimp only [inCubWord]
  fits

private structure InPreBounds (U n_max fac cLocal bWrap quot : ℕ) : Prop where
  cLocalShiftLt : cLocal <<< SuccinctWhp.bWhp n_max <
    2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
  pfxLt : pfxWord (SuccinctWhp.bWhp n_max) fac cLocal <
    2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
  bWrapShiftLt : bWrap <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) <
    2 ^ (keyBits U - cubbyExp n_max + 2)
  quotShiftLt : quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) <
    2 ^ (keyBits U - cubbyExp n_max + 2)
  pfxWrapLt : pfxWord (SuccinctWhp.bWhp n_max) fac cLocal |||
    (bWrap <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) <
      2 ^ (keyBits U - cubbyExp n_max + 2)
  packedLt : inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
    (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot <
      2 ^ (keyBits U - cubbyExp n_max + 2)
  expLeKeyBits : keyBits U - cubbyExp n_max + 2 ≤ keyBits U

private theorem inPreBounds_of_geom {U w n_max fac cLocal bWrap quot : ℕ} (g : KickGeom U w n_max)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InPreBounds U n_max fac cLocal bWrap quot := by
  have hadd := g.hadd_m
  have hma := g.hm_le_a
  have hcf := hcLocal.trans g.hcf_lt
  have hbWrap' : bWrap < 2 ^ 1 := hbWrap
  have hell := g.hell1
  unfold fullQuotBits bucketIndexBits at hquot
  constructor
  all_goals
    try dsimp only [inPreWord, pfxWord]
    unfold cubbyExp at *
    first | fits | omega

private structure URestReconstructBounds (U n_max uCub uSlot quot uFac : ℕ) : Prop where
  slotShiftLt : uSlot <<< cubbyExp n_max < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max)
  quotShiftLt : quot <<< (cubbyExp n_max + cubbyExp n_max) <
    2 ^ (keyBits U - SuccinctWhp.bWhp n_max)
  cubSlotLt : uCub ||| (uSlot <<< cubbyExp n_max) < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max)
  uRestLt : uRestWord (cubbyExp n_max) uCub uSlot quot < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max)
  uRestShiftLt : uRestWord (cubbyExp n_max) uCub uSlot quot <<< SuccinctWhp.bWhp n_max <
    2 ^ keyBits U
  reconstructedLt :
    uFac ||| (uRestWord (cubbyExp n_max) uCub uSlot quot <<< SuccinctWhp.bWhp n_max) < 2 ^ keyBits U

private theorem uRestReconstructBounds_of_geom {U w n_max uCub uSlot quot uFac : ℕ}
    (g : KickGeom U w n_max) (huCub : uCub < 2 ^ cubbyExp n_max)
    (huSlot : uSlot < 2 ^ cubbyExp n_max) (hquot : quot < 2 ^ fullQuotBits U n_max)
    (huFac : uFac < 2 ^ SuccinctWhp.bWhp n_max) :
    URestReconstructBounds U n_max uCub uSlot quot uFac := by
  have hadd := g.hadd_m
  have hma := g.hm_le_a
  unfold fullQuotBits bucketIndexBits at hquot
  have huRest : ((uCub ||| (uSlot <<< cubbyExp n_max)) |||
      (quot <<< (cubbyExp n_max + cubbyExp n_max))) < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max) := by
    fits
  constructor
  all_goals
    try dsimp only [uRestWord]
    first | exact huRest | fits

section WitnessRealizeHelpers

variable {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}

private theorem multiLimbPre_fac_of_witness (hw : QuotientWitness w c U k n_max base qenv s)
    {uVal : ℕ} (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    MultiLimbDoubleTabulation.MultiLimbPre w
      ⟨qenv.hp, qenv.qp.sBase0, uVal, 0, 5, qenv.qp.fBits⟩ s := by
  have g := hw.geom
  have hslot0 := hw.seedSlot (idx := 0) (by decide)
  have hα_le : s.mem qenv.qp.sBase0 ≤ BitPackedDoubleTabulation.hpMaskM qenv.hp := by
    simpa only [Nat.zero_mul, Nat.add_zero] using hslot0.alphaLe
  have henv : BitPackedDoubleTabulation.HashEnv w qenv.hp qenv.qp.sBase0 := by
    simpa only [Nat.zero_mul, Nat.add_zero] using hslot0.hashEnv
  refine ⟨henv, hα_le, hu, ?_, ?_, ?_⟩
  · rw [hw.hqenv]
    dsimp only [mkQEnv, mkQuotientParams]
    have := g.hm_lt_w
    wram_omega
  · rw [hw.hqenv]
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpPowB_mk]
    have hb_ge := g.bChar_ge_16
    exact (by decide : 0 + 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  · rw [hw.hqenv]
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpBChar_mk]
    have : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
    fits [g.h4b, g.hm_ge, g.hm_lt_w]

private theorem clientResult_evalMultiLimbFac_lt {uRest : ℕ}
    (hw : QuotientWitness w c U k n_max base qenv s) :
    (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨qenv.hp, qenv.qp.sBase0, uRest, 0, 5, qenv.qp.fBits⟩) < 2 ^ SuccinctWhp.bWhp n_max :=
  hw.fBits_eq ▸ MultiLimbDoubleTabulation.clientResult_evalMultiLimbGenProg_lt (by
    rw [hw.hqenv, mkQEnv_hp, BitPackedDoubleTabulation.hpMaskB_mk,
      BitPackedDoubleTabulation.hpBChar_mk])

private theorem add_lt_two_pow_of_cubby {x y : ℕ} (g : KickGeom U w n_max)
    (hx : x ≤ 2 ^ (cubbyExp n_max + 1)) (hy : y < 2 ^ (cubbyExp n_max + 1)) : x + y < 2 ^ w := by
  have h1 : x + y < 2 ^ (cubbyExp n_max + 3) := by
    rw [Nat.pow_add]
    change x + y < 2 ^ cubbyExp n_max * 8
    have h2 : 2 ^ (cubbyExp n_max + 1) = 2 ^ cubbyExp n_max * 2 := Nat.pow_succ _ _
    omega
  exact h1.trans ((Nat.pow_le_pow_right two_pos (by
    have := g.hadd_m
    have := g.hell1
    wram_omega)).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two g.hm_lt_w))

private structure WitnessQpSetup (w c U k n_max base : ℕ) (qenv : QEnv) : Prop where
  geom : KickGeom U w n_max
  qpEq : qenv.qp = mkQuotientParams c w k n_max base
  cPerFacEq : qenv.qp.cPerFac = cubbiesPerFac n_max
  fBitsEq : qenv.qp.fBits = SuccinctWhp.bWhp n_max
  sixEllEq : qenv.qp.sixEll = cubbyExp n_max
  sBase1Fits : Fits w (qenv.qp.sBase0 + qenv.qp.sStride)
  sBase2Fits : Fits w (qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride)
  doubleSixEllFits : Fits w (qenv.qp.sixEll + qenv.qp.sixEll)

private theorem witnessQpSetup (hw : QuotientWitness w c U k n_max base qenv s) :
    WitnessQpSetup w c U k n_max base qenv := by
  have g := hw.geom
  have hs1 : qenv.qp.sBase0 + qenv.qp.sStride = qenv.qp.sBase0 + 1 * qenv.qp.sStride := by
    rw [one_mul]
  have hs2 : qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride =
      qenv.qp.sBase0 + 2 * qenv.qp.sStride := by ring
  have h26 : Fits w (qenv.qp.sixEll + qenv.qp.sixEll) := by
    rw [hw.sixEll_eq]
    have := g.hadd_m
    have := g.hm_lt_w
    exact (by omega : cubbyExp n_max + cubbyExp n_max < w).trans Nat.lt_two_pow_self
  exact ⟨g, hw.qp_eq, hw.cPerFac_eq, hw.fBits_eq, hw.sixEll_eq,
    hs1 ▸ (hw.seedSlot (idx := 1) (by decide)).baseFits,
    hs2 ▸ (hw.seedSlot (idx := 2) (by decide)).baseFits, h26⟩

private structure InCubRealize (w : ℕ) (qenv : QEnv) (s : Memory.State)
    (fac uSlot quot : ℕ) : Prop where
  slotShiftFits : Fits w (uSlot <<< qenv.qp.fBits)
  quotShiftFits : Fits w (quot <<< qenv.qp.shCubQ)
  facSlotFits : Fits w (fac ||| (uSlot <<< qenv.qp.fBits))
  packedFits : Fits w (inCubWord qenv.qp.fBits qenv.qp.shCubQ fac uSlot quot)
  evalPre : BitPackedDoubleTabulation.EvalGenPre w
    (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0),
      inCubWord qenv.qp.fBits qenv.qp.shCubQ fac uSlot quot)) s

private theorem inCubRealize_of_witness {fac uSlot quot : ℕ}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (huSlot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InCubRealize w qenv s fac uSlot quot := by
  have hcub := inCubBounds_of_geom hw.geom hfac huSlot hquot
  have hs1 : qenv.qp.sBase0 + qenv.qp.sStride = qenv.qp.sBase0 + 1 * qenv.qp.sStride := by
    rw [one_mul]
  refine ⟨?_, ?_, ?_, ?_, hs1 ▸ evalGenPre_of_witness hw (idx := 1) (by decide) (by decide) ?_⟩
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hcub.slotShiftLt (Nat.sub_le _ _)
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hcub.quotShiftLt (Nat.sub_le _ _)
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hcub.facSlotLt (Nat.sub_le _ _)
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hcub.packedLt (Nat.sub_le _ _)
  · rw [hw.qp_eq]
    exact le_maskM_of_lt_keyBits hw hcub.packedLt (Nat.sub_le _ _)

private structure InPreRealize (w : ℕ) (qenv : QEnv) (s : Memory.State)
    (fac cLocal bWrap quot : ℕ) : Prop where
  pfxLt : pfxWord qenv.qp.fBits fac cLocal < 2 ^ qenv.qp.shPfxHi
  cLocalShiftFits : Fits w (cLocal <<< qenv.qp.fBits)
  pfxFits : Fits w (pfxWord qenv.qp.fBits fac cLocal)
  bWrapShiftFits : Fits w (bWrap <<< qenv.qp.shPfxHi)
  quotShiftFits : Fits w (quot <<< qenv.qp.shPreQ)
  pfxWrapFits : Fits w (pfxWord qenv.qp.fBits fac cLocal ||| (bWrap <<< qenv.qp.shPfxHi))
  packedFits : Fits w
    (inPreWord qenv.qp.fBits qenv.qp.shPfxHi qenv.qp.shPreQ fac cLocal bWrap quot)
  evalPre : BitPackedDoubleTabulation.EvalGenPre w
    (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0),
      inPreWord qenv.qp.fBits qenv.qp.shPfxHi qenv.qp.shPreQ fac cLocal bWrap quot)) s

private theorem inPreRealize_of_witness {fac cLocal bWrap quot : ℕ}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InPreRealize w qenv s fac cLocal bWrap quot := by
  have g := hw.geom
  have hpre := inPreBounds_of_geom g hfac hcLocal hbWrap hquot
  have hs2 : qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride =
      qenv.qp.sBase0 + 2 * qenv.qp.sStride := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hs2 ▸ evalGenPre_of_witness hw (idx := 2) (by decide) (by decide) ?_⟩
  · rw [hw.qp_eq]
    exact hpre.pfxLt
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hpre.cLocalShiftLt g.shPfxHi_le_keyBits
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hpre.pfxLt g.shPfxHi_le_keyBits
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hpre.bWrapShiftLt hpre.expLeKeyBits
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hpre.quotShiftLt hpre.expLeKeyBits
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hpre.pfxWrapLt hpre.expLeKeyBits
  · rw [hw.qp_eq]
    exact fits_of_lt_keyBits hw hpre.packedLt hpre.expLeKeyBits
  · rw [hw.qp_eq]
    exact le_maskM_of_lt_keyBits hw hpre.packedLt hpre.expLeKeyBits

end WitnessRealizeHelpers

/-! ### Auxiliary Hash Compilation (`evalAuxKeyGenProg`, `evalAuxKeyProg`) -/

/-- Parameter-free `Memory.Prog` auxiliary hash evaluator `uVal ↦ AuxKeyHashes`. -/
def evalAuxKeyGenProg : QEnv × ℕ → Memory.Prog AuxKeyHashes
  | (qenv, uVal) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let c24 ← pure 24
    let sBase24 ← pure (qp.sBase0 + c24 * qp.sStride)
    let c0 ← pure 0
    let r0 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c0), uVal))
    let c1 ← pure 1
    let r1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c1), uVal))
    let c2 ← pure 2
    let r2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c2), uVal))
    let c3 ← pure 3
    let r3 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c3), uVal))
    pure ⟨r0 &&& qp.maskCap, r1 &&& qp.maskCub, r2 &&& qp.maskBChunk, r3⟩

/-- `evalAuxKeyGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_evalAuxKeyGenProg (d : QEnv × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalAuxKeyGenProg d) = s := by
  unfold evalAuxKeyGenProg
  simp only [pure_bind]
  repeat
    rw [StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg]
  rfl

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`evalAuxKeyGenProg` on 31 input words (`words 0..29` = `encQEnv`, `word 30` = key `uVal`) and
4 output words (`encAuxKeyHashes`). -/
theorem realizes_evalAuxKeyGen :
    Realizes .exact evalAuxKeyGenProg
      (appendWords encQEnv wordWords) encAuxKeyHashes
      EncodeKeyPre (fun _ _ => 0) := by
  unfold evalAuxKeyGenProg
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
  all_goals
    rcases d with ⟨qenv, uVal⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hu⟩ := h
    dsimp only at hw hu ⊢
    repeat rw [BitPackedDoubleTabulation.clientState_evalGenProg]
    first
    | exact fits_of_lt_pow64 hw (by omega)
    | exact (hw.seedSlot (idx := 24) (by decide)).baseFits
    | (refine evalGenPre_of_witness hw (idx := 24) (by decide) ?_ hu
       decide)

/-! ### Forward Key-Quotienting Encoder (`encodeKeyGenProg`, `encodeKeyProg`) -/

/-- Parameter-free `Memory.Prog` forward injective key-quotienting encoder
`uVal ↦ EncodedKey`. -/
def encodeKeyGenProg : QEnv × ℕ → Memory.Prog EncodedKey
  | (qenv, uVal) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let uRest ← pure (uVal >>> qp.fBits)
    let c0 ← pure 0
    let c5 ← pure 5
    let fMask ← MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨hp, qp.sBase0, uRest, c0, c5, qp.fBits⟩
    let fac ← pure ((uVal &&& qp.maskFac) ^^^ fMask)
    let uCub ← pure (uRest &&& qp.maskCub)
    let uRest2 ← pure (uRest >>> qp.sixEll)
    let uSlot ← pure (uRest2 &&& qp.maskCub)
    let quot ← pure (uRest2 >>> qp.sixEll)
    let sBase1 ← pure (qp.sBase0 + qp.sStride)
    let inCub ← pure ((fac ||| (uSlot <<< qp.fBits)) ||| (quot <<< qp.shCubQ))
    let raw1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase1, c0), inCub))
    let cLocal ← pure ((uCub + raw1 % qp.cPerFac) % qp.cPerFac)
    let bWrap ← pure (uCub / qp.cPerFac)
    let sBase2 ← pure (sBase1 + qp.sStride)
    let pfx ← pure (fac ||| (cLocal <<< qp.fBits))
    let inPre ← pure ((pfx ||| (bWrap <<< qp.shPfxHi)) ||| (quot <<< qp.shPreQ))
    let raw2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase2, c0), inPre))
    let s1 ← pure (uSlot ^^^ (raw2 &&& qp.maskCub))
    let c21 ← pure 21
    let sPref ← nrIntraLoopGenProg ⟨qenv, pfx, c0, s1, c21⟩
    pure ⟨fac, cLocal, bWrap, sPref, quot⟩

/-- `encodeKeyGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_encodeKeyGenProg (d : QEnv × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (encodeKeyGenProg d) = s := by
  unfold encodeKeyGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind,
    MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg,
    StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
    StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
    StateTransitionSpec.clientState_bind, clientState_nrIntraLoopGenProg]
  rfl

private structure EncodeKeyWordBounds (U n_max : ℕ) (qenv : QEnv)
    (uVal fMask raw1 raw2 : ℕ) : Prop where
  facLt : (uVal &&& qenv.qp.maskFac) ^^^ fMask < 2 ^ SuccinctWhp.bWhp n_max
  uCubLt : (uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub < 2 ^ cubbyExp n_max
  uSlotLt : ((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) &&& qenv.qp.maskCub <
    2 ^ cubbyExp n_max
  quotLt : ((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) >>> qenv.qp.sixEll <
    2 ^ fullQuotBits U n_max
  raw1ModLt : raw1 % qenv.qp.cPerFac < cubbiesPerFac n_max
  cLocalLt : (((uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub) + raw1 % qenv.qp.cPerFac) %
    qenv.qp.cPerFac < cubbiesPerFac n_max
  bWrapLt : ((uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub) / qenv.qp.cPerFac < 2
  s1Lt : (((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) &&& qenv.qp.maskCub) ^^^
    (raw2 &&& qenv.qp.maskCub) < 2 ^ cubbyExp n_max

private theorem encodeKeyWordBounds {w c U k n_max base uVal fMask raw1 raw2 : ℕ}
    {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1)
    (hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max) :
    EncodeKeyWordBounds U n_max qenv uVal fMask raw1 raw2 := by
  have g := hw.geom
  have huCub : (uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub < 2 ^ cubbyExp n_max :=
    hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt _ _
  have huSlot : ((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) &&& qenv.qp.maskCub <
      2 ^ cubbyExp n_max :=
    hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt _ _
  refine ⟨Nat.xor_lt_two_pow (hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt _ _) hfMask,
    huCub, huSlot,
    hw.qp_eq.symm ▸ quot_lt_fullQuotBits hw.hth (lt_keyBits_of_le_maskM hw hu),
    hw.cPerFac_eq.symm ▸ Nat.mod_lt _ g.hcf_pos,
    hw.cPerFac_eq.symm ▸ Nat.mod_lt _ g.hcf_pos,
    hw.cPerFac_eq.symm ▸ Nat.div_lt_of_lt_mul (by linarith [g.h2cf]),
    Nat.xor_lt_two_pow huSlot (hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt _ _)⟩

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`encodeKeyGenProg` on 31 input words (`words 0..29` = `encQEnv`, `word 30` = key `uVal`) and
5 output words (`encEncodedKey`). -/
theorem realizes_encodeKeyGen :
    Realizes .exact encodeKeyGenProg
      (appendWords encQEnv wordWords) encEncodedKey
      EncodeKeyPre (fun _ _ => 0) := by
  unfold encodeKeyGenProg
  realize [MultiLimbDoubleTabulation.realizes_evalMultiLimbGen,
    BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes, realizes_nrIntraLoopGen]
  all_goals
    -- Unpack the precondition and normalize intermediate states back to `s`.
    rcases d with ⟨qenv, uVal⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hu⟩ := h
    dsimp only at hw hu ⊢
    repeat first
      | rw [MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg]
      | rw [BitPackedDoubleTabulation.clientState_evalGenProg]
    have hsetup := witnessQpSetup hw
    have g := hsetup.geom
    have hadd := g.hadd_m
    have hma := g.hm_le_a
    -- Name the intermediate values produced by Seeds 0, 1, and 2 and collect their bounds.
    let uRest := uVal >>> qenv.qp.fBits
    have hml := multiLimbPre_fac_of_witness hw ((Nat.shiftRight_le uVal qenv.qp.fBits).trans hu)
    let fMask := (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨qenv.hp, qenv.qp.sBase0, uRest, 0, 5, qenv.qp.fBits⟩)
    let fac := (uVal &&& qenv.qp.maskFac) ^^^ fMask
    let uCub := uRest &&& qenv.qp.maskCub
    let uSlot := (uRest >>> qenv.qp.sixEll) &&& qenv.qp.maskCub
    let quot := (uRest >>> qenv.qp.sixEll) >>> qenv.qp.sixEll
    let raw1 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0),
        inCubWord qenv.qp.fBits qenv.qp.shCubQ fac uSlot quot)))
    let cLocal := (uCub + raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac
    let bWrap := uCub / qenv.qp.cPerFac
    let raw2 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0),
        inPreWord qenv.qp.fBits qenv.qp.shPfxHi qenv.qp.shPreQ fac cLocal bWrap quot)))
    have hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max := clientResult_evalMultiLimbFac_lt hw
    have hb := encodeKeyWordBounds hw hu hfMask (raw1 := raw1) (raw2 := raw2)
    have hcub := inCubRealize_of_witness hw hb.facLt hb.uSlotLt hb.quotLt
    have hpre := inPreRealize_of_witness hw hb.facLt hb.cLocalLt hb.bWrapLt hb.quotLt
    -- Discharge every side condition generated by `realize`.
    first
    | exact fits_of_lt_pow64 hw (by decide)
    | exact hml | exact hsetup.sBase1Fits | exact hsetup.sBase2Fits
    | exact fits_of_lt_keyBits hw hb.facLt (by omega)
    | exact hcub.packedFits | exact hcub.evalPre
    | exact hsetup.cPerFacEq.symm ▸ g.hcf_pos.ne'
    | exact add_lt_two_pow_of_cubby g
        (hb.uCubLt.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
        (hb.raw1ModLt.trans g.hcf_lt)
    | exact hpre.pfxFits | exact hpre.packedFits | exact hpre.evalPre
    | exact fits_of_lt_keyBits hw hb.s1Lt (by omega)
    | exact ⟨⟨c, U, k, n_max, base, hw⟩, le_rfl, fits_of_lt_pow64 hw (by decide : 0 < 2 ^ 64),
        hpre.pfxLt, Nat.lt_of_lt_of_eq hb.s1Lt (congrArg (2 ^ ·) hsetup.sixEllEq.symm)⟩

/-! ### Left-Inverse Key Reconstruction (`decodeKeyGenProg`, `decodeKeyProg`) -/

/-- Parameter-free `Memory.Prog` left-inverse key reconstruction `EncodedKey ↦ ℕ`. -/
def decodeKeyGenProg : QEnv × EncodedKey → Memory.Prog ℕ
  | (qenv, ek) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let pfx ← pure (ek.fac ||| (ek.cLocal <<< qp.fBits))
    let c1 ← pure 1
    let c21 ← pure 21
    let s1 ← nrIntraLoopGenProg ⟨qenv, pfx, c1, ek.sPref, c21⟩
    let sBase1 ← pure (qp.sBase0 + qp.sStride)
    let sBase2 ← pure (sBase1 + qp.sStride)
    let c0 ← pure 0
    let inPre ← pure ((pfx ||| (ek.bWrap <<< qp.shPfxHi)) ||| (ek.quot <<< qp.shPreQ))
    let raw2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase2, c0), inPre))
    let uSlot ← pure (s1 ^^^ (raw2 &&& qp.maskCub))
    let inCub ← pure ((ek.fac ||| (uSlot <<< qp.fBits)) ||| (ek.quot <<< qp.shCubQ))
    let raw1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase1, c0), inCub))
    let rShift ← pure (raw1 % qp.cPerFac)
    let modLocal ← pure ((ek.cLocal + qp.cPerFac - rShift) % qp.cPerFac)
    let uCub ← pure ((ek.bWrap * qp.cPerFac + modLocal) &&& qp.maskCub)
    let uRest ← pure
      ((uCub ||| (uSlot <<< qp.sixEll)) ||| (ek.quot <<< (qp.sixEll + qp.sixEll)))
    let c5 ← pure 5
    let fMask ← MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨hp, qp.sBase0, uRest, c0, c5, qp.fBits⟩
    pure ((ek.fac ^^^ fMask) ||| (uRest <<< qp.fBits))

/-- `decodeKeyGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_decodeKeyGenProg (d : QEnv × EncodedKey) (s : Memory.State) :
    (Memory.spec 0).clientState s (decodeKeyGenProg d) = s := by
  unfold decodeKeyGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, clientState_nrIntraLoopGenProg,
    StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
    StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
    StateTransitionSpec.clientState_bind,
    MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg]
  rfl

private structure DecodeKeyWordBounds (U n_max : ℕ) (qenv : QEnv) (ek : EncodedKey)
    (s1 raw2 raw1 fMask : ℕ) : Prop where
  uSlotLt : s1 ^^^ (raw2 &&& qenv.qp.maskCub) < 2 ^ cubbyExp n_max
  wrapMulLe : ek.bWrap * qenv.qp.cPerFac ≤ 2 ^ (cubbyExp n_max + 1)
  modLocLt : (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac <
    2 ^ (cubbyExp n_max + 1)
  uRestLt : uRestWord qenv.qp.sixEll
    ((ek.bWrap * qenv.qp.cPerFac +
      (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac) &&&
      qenv.qp.maskCub)
    (s1 ^^^ (raw2 &&& qenv.qp.maskCub)) ek.quot < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max)
  keyLt : (ek.fac ^^^ fMask) |||
    (uRestWord qenv.qp.sixEll
      ((ek.bWrap * qenv.qp.cPerFac +
        (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac) &&&
        qenv.qp.maskCub)
      (s1 ^^^ (raw2 &&& qenv.qp.maskCub)) ek.quot <<< qenv.qp.fBits) < 2 ^ keyBits U

private theorem decodeKeyWordBounds {w c U k n_max base s1 raw2 raw1 fMask : ℕ}
    {qenv : QEnv} {ek : EncodedKey} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : ek.fac < 2 ^ SuccinctWhp.bWhp n_max)
    (hbWrap : ek.bWrap < 2)
    (hquot : ek.quot < 2 ^ fullQuotBits U n_max)
    (hs1 : s1 < 2 ^ cubbyExp n_max)
    (hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max) :
    DecodeKeyWordBounds U n_max qenv ek s1 raw2 raw1 fMask := by
  have g := hw.geom
  have huSlot : s1 ^^^ (raw2 &&& qenv.qp.maskCub) < 2 ^ cubbyExp n_max :=
    Nat.xor_lt_two_pow hs1 (hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt _ _)
  have hwrap_le : ek.bWrap * qenv.qp.cPerFac ≤ 2 ^ (cubbyExp n_max + 1) :=
    hw.cPerFac_eq.symm ▸
      (((Nat.mul_le_mul_right _ (by omega : ek.bWrap ≤ 1)).trans_eq (one_mul _)).trans g.hcf_lt.le)
  have hmodLt : (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac <
      2 ^ (cubbyExp n_max + 1) :=
    Nat.lt_trans (hw.cPerFac_eq.symm ▸ Nat.mod_lt _ g.hcf_pos) g.hcf_lt
  have huCub : (ek.bWrap * qenv.qp.cPerFac +
      (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac) &&&
      qenv.qp.maskCub < 2 ^ cubbyExp n_max :=
    hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt _ _
  have hrec0 := uRestReconstructBounds_of_geom g huCub huSlot hquot hfac
  have hrec := uRestReconstructBounds_of_geom g huCub huSlot hquot (Nat.xor_lt_two_pow hfac hfMask)
  exact ⟨huSlot, hwrap_le, hmodLt, hw.sixEll_eq.symm ▸ hrec0.uRestLt,
    hw.fBits_eq.symm ▸ hw.sixEll_eq.symm ▸ hrec.reconstructedLt⟩

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`decodeKeyGenProg` on 35 input words (`words 0..29` = `encQEnv`, `words 30..34` = `encEncodedKey`)
and 1 output word (`wordWords`). -/
theorem realizes_decodeKeyGen :
    Realizes .exact decodeKeyGenProg
      (appendWords encQEnv encEncodedKey) wordWords
      DecodeKeyPre (fun _ _ => 0) := by
  unfold decodeKeyGenProg
  realize [realizes_nrIntraLoopGen, BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes,
    MultiLimbDoubleTabulation.realizes_evalMultiLimbGen]
  all_goals
    -- Unpack `DecodeKeyPre` and normalize intermediate states back to `s`.
    rcases d with ⟨qenv, ek⟩
    obtain ⟨c, U, k, n_max, base, hw, hfac, hcLocal, hbWrap, hsPref, hquot⟩ := h
    dsimp only at hw hfac hcLocal hbWrap hsPref hquot ⊢
    repeat first
      | rw [clientState_nrIntraLoopGenProg]
      | rw [BitPackedDoubleTabulation.clientState_evalGenProg]
    have hsetup := witnessQpSetup hw
    have g := hsetup.geom
    have hadd := g.hadd_m
    have hma := g.hm_le_a
    have hpre := inPreRealize_of_witness hw hfac hcLocal hbWrap hquot
    -- Name the outputs of the inverse NR loop and Seeds 2, 1, and 0, then bound each step.
    let pfx := pfxWord qenv.qp.fBits ek.fac ek.cLocal
    have hnrPre : NrIntraLoopPre w ⟨qenv, pfx, 1, ek.sPref, 21⟩ s :=
      ⟨⟨c, U, k, n_max, base, hw⟩, le_rfl, fits_of_lt_pow64 hw (by decide : 1 < 2 ^ 64),
        hpre.pfxLt, hsetup.sixEllEq.symm ▸ hsPref⟩
    let s1 := (Memory.spec 0).clientResult s (nrIntraLoopGenProg ⟨qenv, pfx, 1, ek.sPref, 21⟩)
    let raw2 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0),
        inPreWord qenv.qp.fBits qenv.qp.shPfxHi qenv.qp.shPreQ
          ek.fac ek.cLocal ek.bWrap ek.quot)))
    let uSlot := s1 ^^^ (raw2 &&& qenv.qp.maskCub)
    let raw1 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0),
        inCubWord qenv.qp.fBits qenv.qp.shCubQ ek.fac uSlot ek.quot)))
    let modLoc := (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac
    let uCub := (ek.bWrap * qenv.qp.cPerFac + modLoc) &&& qenv.qp.maskCub
    let uRest := uRestWord qenv.qp.sixEll uCub uSlot ek.quot
    let fMask := (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨qenv.hp, qenv.qp.sBase0, uRest, 0, 5, qenv.qp.fBits⟩)
    have hs1 : s1 < 2 ^ cubbyExp n_max :=
      hsetup.sixEllEq ▸ clientResult_nrIntraLoopGenProg_lt hnrPre
    have hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max := clientResult_evalMultiLimbFac_lt hw
    have hb := decodeKeyWordBounds hw hfac hbWrap hquot hs1 hfMask (raw2 := raw2) (raw1 := raw1)
    have hcub := inCubRealize_of_witness hw hfac hb.uSlotLt hquot
    have hml := multiLimbPre_fac_of_witness (uVal := uRest) hw
      (le_maskM_of_lt_keyBits hw hb.uRestLt (Nat.sub_le _ _))
    -- Discharge every side condition generated by `realize`.
    first
    | exact fits_of_lt_pow64 hw (by decide)
    | exact hnrPre | exact hsetup.sBase1Fits | exact hsetup.sBase2Fits
    | exact hpre.pfxFits | exact hpre.packedFits | exact hpre.evalPre
    | exact fits_of_lt_keyBits hw hb.uSlotLt (by omega)
    | exact hcub.packedFits | exact hcub.evalPre
    | exact hsetup.cPerFacEq.symm ▸ g.hcf_pos.ne'
    | exact hsetup.cPerFacEq.symm ▸ (Nat.mod_lt _ g.hcf_pos).le.trans (Nat.le_add_left _ _)
    | exact add_lt_two_pow_of_cubby g (hcLocal.trans g.hcf_lt).le (hsetup.cPerFacEq ▸ g.hcf_lt)
    | exact add_lt_two_pow_of_cubby g hb.wrapMulLe hb.modLocLt
    | exact hsetup.doubleSixEllFits
    | exact fits_of_lt_keyBits hw hb.uRestLt (Nat.sub_le _ _)
    | exact hml | exact fits_of_lt_keyBits hw hb.keyLt le_rfl

/-! ### Specialized Evaluators and Exact Memory Charges -/

/-- Specialized `Memory.Prog` auxiliary hash evaluator at `(c, U, w, k, n_max, base, uVal)`. -/
abbrev evalAuxKeyProg (c U w k n_max base uVal : ℕ) : Memory.Prog AuxKeyHashes :=
  evalAuxKeyGenProg (mkQEnv c U w k n_max base, uVal)

/-- Specialized `Memory.Prog` forward key-quotienting evaluator at
`(c, U, w, k, n_max, base, uVal)`. -/
abbrev encodeKeyProg (c U w k n_max base uVal : ℕ) : Memory.Prog EncodedKey :=
  encodeKeyGenProg (mkQEnv c U w k n_max base, uVal)

/-- Specialized `Memory.Prog` left-inverse key reconstruction at `(c, U, w, k, n_max, base, ek)`. -/
abbrev decodeKeyProg (c U w k n_max base : ℕ) (ek : EncodedKey) : Memory.Prog ℕ :=
  decodeKeyGenProg (mkQEnv c U w k n_max base, ek)

private theorem memoryCost_evalMultiLimb_mkQEnv (c U w k n_max base sBase uVal sStart L sOut : ℕ)
    (s : Memory.State) :
    memoryCost (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨(mkQEnv c U w k n_max base).hp, sBase, uVal, sStart, L, sOut⟩) s =
      L * singleEvalCost c :=
  MultiLimbDoubleTabulation.memoryCost_evalMultiLimbProg w (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    sBase uVal sStart L sOut s

/-- Exact memory charge of `evalAuxKeyProg`: `4 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_evalAuxKeyProg (c U w k n_max base uVal : ℕ) (s : Memory.State) :
    memoryCost (evalAuxKeyProg c U w k n_max base uVal) s = 4 * singleEvalCost c := by
  unfold evalAuxKeyProg evalAuxKeyGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_evalGen_mkQEnv, memoryCost_pure]
  ring

/-- Exact memory charge of `encodeKeyProg`: `28 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_encodeKeyProg (c U w k n_max base uVal : ℕ) (s : Memory.State) :
    memoryCost (encodeKeyProg c U w k n_max base uVal) s = 28 * singleEvalCost c := by
  unfold encodeKeyProg encodeKeyGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_pure]
  simp only [memoryCost_evalGen_mkQEnv, memoryCost_nrIntraLoop_mkQEnv,
    memoryCost_evalMultiLimb_mkQEnv]
  ring

/-- Exact memory charge of `decodeKeyProg`: `28 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_decodeKeyProg (c U w k n_max base : ℕ) (ek : EncodedKey) (s : Memory.State) :
    memoryCost (decodeKeyProg c U w k n_max base ek) s = 28 * singleEvalCost c := by
  unfold decodeKeyProg decodeKeyGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_pure]
  simp only [memoryCost_evalGen_mkQEnv, memoryCost_nrIntraLoop_mkQEnv,
    memoryCost_evalMultiLimb_mkQEnv]
  ring

/-! ### Read-Only Framed-Triple Specifications -/

section FramedSpecs

variable {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}

private abbrev ReadOnlyTriple {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α)
    (cost : ℕ) (v : α) : Prop :=
  Memory.FramedTriple w s p cost ∅ fun r t => r = v ∧ t = s

private theorem evalFac_framedTriple {xWord : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hx : xWord < 2 ^ keyBits U) :
    ReadOnlyTriple w s
      (MultiLimbDoubleTabulation.evalMultiLimbGenProg
        ⟨BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          base + headerWords, xWord, 0, 5, SuccinctWhp.bWhp n_max⟩)
      (5 * singleEvalCost c) (evalFacSeed c U n_max θ xWord) := by
  have g := hw.geom
  have hx_w0 : xWord < 2 ^ SuccinctWhp.w0Whp U := by rwa [g.hmax_a]
  have hml := multiLimbPre_fac_of_witness hw (le_maskM_of_lt_keyBits hw hx le_rfl)
  rw [mkQEnv_hp, mkQEnv_qp] at hml
  dsimp only [mkQuotientParams] at hml
  have hrep0 := hrep 0
  simp only [seedBase, Fin.val_zero, Nat.zero_mul, Nat.add_zero] at hrep0
  have hfr0 : base + headerWords + BitPackedDoubleTabulation.space w
      (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) ≤
      s.frontier := by
    simpa only [seedBase, seedSpace, Nat.zero_mul, Nat.add_zero] using
      seed_in_frontier hfr (idx := 0) (by decide)
  have hft := MultiLimbDoubleTabulation.evalMultiLimbProg_spec
    (U := 2 ^ SuccinctWhp.w0Whp U) (R := redBitsKick c n_max)
    (sStart := 0) (L := 5) (sOut := SuccinctWhp.bWhp n_max)
    (SuccinctWhp.w0Whp_pos U) hrep0 ⟨xWord, hx_w0⟩ hml hfr0
  refine hft.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨?_, ht⟩
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by
    have := hml.saltsLe
    dsimp only [BitPackedDoubleTabulation.hpPowB_mk] at this
    omega
  rw [hr]
  unfold evalFacSeed
  rw [dite_eq_left hs5]
  dsimp only
  have hxfin : (⟨xWord % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨xWord, hx_w0⟩ := Fin.ext (Nat.mod_eq_of_lt hx_w0)
  rw [hxfin]

private theorem evalSeed1_framedTriple {fac uSlot quot : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (huSlot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    ReadOnlyTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + seedSpace c w n_max, 0),
            inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
              fac uSlot quot)))
      (singleEvalCost c)
      (evalSingleSeed c U n_max 1 θ 0
        (inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
          fac uSlot quot)
        (SuccinctWhp.bCharWhp n_max)) := by
  have hcub := inCubBounds_of_geom hw.geom hfac huSlot hquot
  have hft := evalGen_framedTriple (idx := 1) (salt := 0) hw hrep hfr (by decide)
    (hcub.packedLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
  simpa only [Fin.val_one, one_mul] using hft

private theorem evalSeed2_framedTriple {fac cLocal bWrap quot : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    ReadOnlyTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + seedSpace c w n_max + seedSpace c w n_max, 0),
            inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
              (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot)))
      (singleEvalCost c)
      (evalSingleSeed c U n_max 2 θ 0
        (inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
          (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot)
        (SuccinctWhp.bCharWhp n_max)) := by
  have hpre := inPreBounds_of_geom hw.geom hfac hcLocal hbWrap hquot
  have hft := evalGen_framedTriple (idx := 2) (salt := 0) hw hrep hfr (by decide)
    (hpre.packedLt.trans_le (Nat.pow_le_pow_right two_pos hpre.expLeKeyBits))
  have hbase2 : base + headerWords + (2 : Fin 32).val * seedSpace c w n_max =
      base + headerWords + seedSpace c w n_max + seedSpace c w n_max := by
    change base + headerWords + 2 * seedSpace c w n_max = _
    ring
  rwa [hbase2] at hft

private theorem framedTriple_seq4 {α₁ α₂ α₃ α₄ β : Type}
    {p₁ : Memory.Prog α₁} {p₂ : α₁ → Memory.Prog α₂} {p₃ : α₁ → α₂ → Memory.Prog α₃}
    {p₄ : α₁ → α₂ → α₃ → Memory.Prog α₄} {out : α₁ → α₂ → α₃ → α₄ → β}
    {c₁ c₂ c₃ c₄ cTot : ℕ} {v₁ : α₁} {v₂ : α₂} {v₃ : α₃} {v₄ : α₄} {vOut : β}
    (h₁ : ReadOnlyTriple w s p₁ c₁ v₁)
    (h₂ : ReadOnlyTriple w s (p₂ v₁) c₂ v₂)
    (h₃ : ReadOnlyTriple w s (p₃ v₁ v₂) c₃ v₃)
    (h₄ : ReadOnlyTriple w s (p₄ v₁ v₂ v₃) c₄ v₄)
    (hcost : c₁ + (c₂ + (c₃ + (c₄ + 0))) ≤ cTot)
    (hout : out v₁ v₂ v₃ v₄ = vOut) :
    ReadOnlyTriple w s
      (p₁ >>= fun x₁ => p₂ x₁ >>= fun x₂ => p₃ x₁ x₂ >>= fun x₃ =>
        p₄ x₁ x₂ x₃ >>= fun x₄ => pure (out x₁ x₂ x₃ x₄))
      cTot vOut := by
  unfold ReadOnlyTriple at *
  framed_triple

private theorem evalSeed2_and_mask (g : KickGeom U w n_max)
    (θ : KickSeedPrefix c U n_max 32) (inPre : ℕ) :
    evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) &&&
      (cubbySize n_max - 1) = evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) := by
  have h640 := g.h640
  exact evalSingleSeed_and_mask (by wram_omega)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `4 * singleEvalCost c`, and exact pure refinement against `evalAuxKey`) for
`evalAuxKeyProg`. -/
theorem evalAuxKeyProg_spec
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (u : Fin U) :
    Memory.FramedTriple w s (evalAuxKeyProg c U w k n_max base u.val)
      (4 * singleEvalCost c) ∅ fun r t => r = evalAuxKey c U k n_max θ u ∧ t = s := by
  have hu : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  have h0 := evalGen_framedTriple (idx := 24) (salt := 0) hw hrep hfr (by decide) hu
  have h1 := evalGen_framedTriple (idx := 24) (salt := 1) hw hrep hfr (by decide) hu
  have h2 := evalGen_framedTriple (idx := 24) (salt := 2) hw hrep hfr (by decide) hu
  have h3 := evalGen_framedTriple (idx := 24) (salt := 3) hw hrep hfr (by decide) hu
  have h24 : (24 : Fin 32).val = 24 := rfl
  rw [h24] at h0 h1 h2 h3
  have g := hw.geom
  unfold evalAuxKeyProg evalAuxKeyGenProg
  simp only [pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  have h640 := g.h640
  have hm_ge := g.hm_ge
  refine framedTriple_seq4 h0 h1 h2 h3 (by omega) ?_
  unfold evalAuxKey
  congr 1
  · exact evalSingleSeed_and_mask ((cubbyCapBits_le_cubbyExp k n_max).trans (by wram_omega))
  · exact evalSingleSeed_and_mask (by wram_omega)
  · exact evalSingleSeed_and_mask (by wram_omega)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `28 * singleEvalCost c`, and exact pure refinement against `encodeKey`) for
`encodeKeyProg`. -/
theorem encodeKeyProg_spec
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (u : Fin U) :
    Memory.FramedTriple w s (encodeKeyProg c U w k n_max base u.val)
      (28 * singleEvalCost c) ∅ fun r t => r = encodeKey c U n_max θ u ∧ t = s := by
  -- Stage 0 and Stage 1: facility Feistel mask (`Seed 0`) and modular cubby shift (`Seed 1`).
  have g := hw.geom
  have hu : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  set uRest := u.val >>> SuccinctWhp.bWhp n_max
  have hfacFt := evalFac_framedTriple hw hrep hfr
    ((Nat.shiftRight_le u.val (SuccinctWhp.bWhp n_max)).trans_lt hu)
  set fac := (u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ evalFacSeed c U n_max θ uRest
  set uSlot := (uRest >>> cubbyExp n_max) &&& (cubbySize n_max - 1)
  set quot := (uRest >>> cubbyExp n_max) >>> cubbyExp n_max
  set inCub := inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
    fac uSlot quot
  obtain ⟨hfac_lt, _, hbWrap_lt, _, hquot_lt⟩ := valid_encodeKey hw.hth θ u
  have hraw1Ft := evalSeed1_framedTriple hw hrep hfr hfac_lt
    (Nat.and_two_pow_sub_one_lt (uRest >>> cubbyExp n_max) (cubbyExp n_max)) hquot_lt
  -- Stage 2 and Stage 3: pre-whitening (`Seed 2`) and 7-block intra-cubby NR loop (`Seeds 3..23`).
  set C_f := max 1 (cubbiesPerFac n_max)
  set cLocal := ((uRest &&& (cubbySize n_max - 1)) +
    evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max) % C_f) % C_f
  set bWrap := (uRest &&& (cubbySize n_max - 1)) / C_f
  set pfx := pfxWord (SuccinctWhp.bWhp n_max) fac cLocal
  set inPre := inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
    (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot
  have hcLocal_lt : cLocal < cubbiesPerFac n_max := by
    dsimp only [cLocal, C_f]
    rw [max_eq_right g.hcf_pos]
    exact Nat.mod_lt _ g.hcf_pos
  have hpre := inPreBounds_of_geom g hfac_lt hcLocal_lt hbWrap_lt hquot_lt
  have hraw2Ft := evalSeed2_framedTriple hw hrep hfr hfac_lt hcLocal_lt hbWrap_lt hquot_lt
  have hmask2 := evalSeed2_and_mask g θ inPre
  have hs1_lt : uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) < cubbySize n_max :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (Nat.and_two_pow_sub_one_lt _ _)
  have hnrFt := nrIntraLoop_framedTriple (dir := 0) hw hrep hfr hpre.pfxLt
    ⟨uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max), hs1_lt⟩
  simp only [↓reduceIte] at hnrFt
  -- Sequence all four read-only stages and match the resulting `EncodedKey` against `encodeKey`.
  unfold encodeKeyProg encodeKeyGenProg
  simp only [pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  have hnrFt' : ReadOnlyTriple w s
      (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, 0,
        uSlot ^^^ (evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) &&&
          (cubbySize n_max - 1)), 21⟩)
      (21 * singleEvalCost c)
      (intraNREquiv c U n_max θ pfx
        ⟨uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max), hs1_lt⟩).val := by
    rw [hmask2]
    exact hnrFt
  refine framedTriple_seq4 hfacFt hraw1Ft hraw2Ft hnrFt' (by omega) ?_
  have henc : encodeKey c U n_max θ u = ⟨fac, cLocal, bWrap,
      (intraNREquiv c U n_max θ pfx ⟨(uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre
        (cubbyExp n_max)) % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val, quot⟩ := rfl
  rw [henc]
  congr 1
  exact congrArg (fun x => (intraNREquiv c U n_max θ pfx x).val)
    (Fin.ext (Nat.mod_eq_of_lt hs1_lt).symm)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `28 * singleEvalCost c`, and exact pure refinement against `decodeKey`) for
`decodeKeyProg`. -/
theorem decodeKeyProg_spec {ek : EncodedKey}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hval : ek.Valid U n_max) :
    Memory.FramedTriple w s (decodeKeyProg c U w k n_max base ek)
      (28 * singleEvalCost c) ∅ fun r t => r = decodeKey c U n_max θ ek ∧ t = s := by
  -- Invert Stage 3 (intra-cubby NR loop) and Stage 2 (`Seed 2` pre-whitening).
  have g := hw.geom
  obtain ⟨hfac_lt, hcLocal_lt, hbWrap_lt, hsPref_lt, hquot_lt⟩ := hval
  set pfx := pfxWord (SuccinctWhp.bWhp n_max) ek.fac ek.cLocal
  have hpre := inPreBounds_of_geom g hfac_lt hcLocal_lt hbWrap_lt hquot_lt
  have hnrFt := nrIntraLoop_framedTriple (dir := 1) hw hrep hfr hpre.pfxLt ⟨ek.sPref, hsPref_lt⟩
  simp only [one_ne_zero, ↓reduceIte] at hnrFt
  set s1 := ((intraNREquiv c U n_max θ pfx).symm ⟨ek.sPref, hsPref_lt⟩).val
  set inPre := inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
    (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) ek.fac ek.cLocal ek.bWrap ek.quot
  have hraw2Ft := evalSeed2_framedTriple hw hrep hfr hfac_lt hcLocal_lt hbWrap_lt hquot_lt
  have hmask2 := evalSeed2_and_mask g θ inPre
  set uSlot := s1 ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max)
  have huSlot_lt : uSlot < 2 ^ cubbyExp n_max :=
    Nat.xor_lt_two_pow ((intraNREquiv c U n_max θ pfx).symm ⟨ek.sPref, hsPref_lt⟩).isLt
      (Nat.and_two_pow_sub_one_lt _ _)
  -- Invert Stage 1 (`Seed 1` modular cubby shift) and Stage 0 (`Seed 0` facility mask).
  have hraw1Ft := evalSeed1_framedTriple hw hrep hfr hfac_lt huSlot_lt hquot_lt
  set C_f := max 1 (cubbiesPerFac n_max)
  set inCub := inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
    ek.fac uSlot ek.quot
  set rShift := evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max) % C_f
  set uCub := (ek.bWrap * C_f + (ek.cLocal + C_f - rShift) % C_f) &&& (cubbySize n_max - 1)
  have hrec := uRestReconstructBounds_of_geom g
    (Nat.and_two_pow_sub_one_lt (ek.bWrap * C_f + (ek.cLocal + C_f - rShift) % C_f)
      (cubbyExp n_max))
    huSlot_lt hquot_lt hfac_lt
  have hfacFt := evalFac_framedTriple hw hrep hfr
    (hrec.uRestLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
  -- Sequence the four read-only inverse stages and identify the reconstructed key with `decodeKey`.
  unfold decodeKeyProg decodeKeyGenProg
  simp only [pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4 hnrFt hraw2Ft
    (c₃ := singleEvalCost c) (c₄ := 5 * singleEvalCost c)
    (v₃ := evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max))
    (v₄ := evalFacSeed c U n_max θ (uRestWord (cubbyExp n_max) uCub uSlot ek.quot))
    ?_ ?_ (by omega) ?_
  · rw [hmask2]
    exact hraw1Ft
  · rw [hmask2]
    exact hfacFt
  · rw [hmask2]
    have hsPref_eq : (⟨ek.sPref % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (cubbySize n_max)) = ⟨ek.sPref, hsPref_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hsPref_lt)
    unfold decodeKey
    simp only [hsPref_eq]
    rfl

end FramedSpecs

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
