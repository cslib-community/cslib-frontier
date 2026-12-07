/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Bidirectional Coordinate Steps on the Word RAM

Word-RAM realization toward `#5349` ([LiLiangYuZhou2024], Section 5.1, `arXiv:2310.20536v1`).
Specializes `RouterEvalProg` and `TrinomialEvalProg` to the `TreeSchedule` coordinate pipeline in
`TreeRouting.lean` over `LevelCoordWord` (`node`, `id`, `quot`):

1. **Level `0 ↔ 1` conversion (`primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`)**:
   realizes `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse without forming
   multi-word `xL + 2 ^ s₀ * xR`, certified with concrete `Memory.FramedTriple` specs,
   parameter-free `Realizes .exact`, `TreeRouting` refinements (`primZeroToCoordOneGenProg_refines`,
   `coordOneToPrimZeroGenProg_refines`), and round-trip (`primZeroOne_roundtrip_framedTriple`).
2. **Bidirectional edge `m ↔ m + 1` steps (`stepCoordFwdGenProg`, `stepCoordInvGenProg`)**:
   realizes `SeedAssignment.stepCoordEquiv` and its inverse over the 36-word `StepCoordParams`
   bundle, certified with concrete `Memory.FramedTriple` specs, parameter-free `Realizes .exact`,
   `TreeRouting` refinements (`stepCoordFwdGenProg_refines`, `stepCoordInvGenProg_refines`), and
   round-trip (`stepCoord_roundtrip_framedTriple`) making `primR < 2 ^ remBitsM` explicit.

## Main definitions

* `LevelCoordWord`: 3-word `(node, id, quot)` coordinate matching `TreeSchedule.LevelCoord`.
* `PrimZeroOneParams`, `primZeroToCoordOneGenProg`, `PrimZeroToCoordOnePre`,
  `coordOneToPrimZeroGenProg`, `CoordOneToPrimZeroPre`: level `0 ↔ 1` parameters, forward/inverse
  programs, and safety domains.
* `StepCoordParams`, `setRouterBitOff`, `stepCoordFwdGenProg`, `StepCoordFwdPre`,
  `stepCoordInvGenProg`, `StepCoordInvPre`: edge `m ↔ m + 1` parameters, bit-offset updater,
  forward/inverse programs, and safety domains.
* `RouterLevelLayout`, `IdLevelLayout`: concrete Word-RAM seed-layout conditions linking
  `RouterEvalParams` and `TrinomialEvalParams` to `TreeSchedule` level parameters.

## Main results

* `primZeroToCoordOneGenProg_framedTriple`, `realizes_primZeroToCoordOneGen`,
  `coordOneToPrimZeroGenProg_framedTriple`, `realizes_coordOneToPrimZeroGen`,
  `primZeroOne_roundtrip_framedTriple`: concrete framed specs, `Realizes .exact` certificates, and
  round-trip correctness for `0 ↔ 1`.
* `stepCoordFwdGenProg_framedTriple`, `realizes_stepCoordFwdGen`,
  `stepCoordInvGenProg_framedTriple`, `realizes_stepCoordInvGen`,
  `stepCoord_roundtrip_framedTriple`: concrete framed specs, `Realizes .exact` certificates, and
  round-trip correctness for `m ↔ m + 1`.
* `primZeroToCoordOneGenProg_refines`, `coordOneToPrimZeroGenProg_refines`,
  `stepCoordFwdGenProg_refines`, `stepCoordInvGenProg_refines`: exact refinement of
  `primZeroToOneEquiv.trans primOneToCoordOneEquiv`, `SeedAssignment.stepCoordEquiv`, and their
  inverses via `extractNodeSeed`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

/-! ## Section 1: Coordinate record and shared two-call framed composition -/

/-- 3-word register representation of a level-`ℓ` coordinate matching `TreeSchedule.LevelCoord`. -/
structure LevelCoordWord where
  /-- Node index at level `ℓ`. -/
  node : ℕ
  /-- Compressed ID at level `ℓ`. -/
  id : ℕ
  /-- Quotient at level `ℓ`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `LevelCoordWord`. -/
word_enc_structure encLevelCoordWord : LevelCoordWord where
  node : wordWords, id : wordWords, quot : wordWords

instance : WordEncoding LevelCoordWord := ⟨3, encLevelCoordWord⟩

private theorem routerThenId_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {rp : RouterEvalParams} {zR : Fin U_R} {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I}
    {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ × ℕ → γ)
    (hdt : rp.usesDoubleTab = 1 →
      rp.dt.w = w ∧
      rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
        rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBitsR ∧
      rp.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier)
    (htri : rp.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR rp.tri s₀ ∧
      ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s₀.mem ∧ Fits w zR.val ∧
      zR.val < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR))
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w rp,
      ¬(tp_id.streamBase ≤ a ∧ a < tp_id.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w rp,
      ¬(tp_id.clmulBase ≤ a ∧
        a < tp_id.clmulBase + packedWords (2 ^ (2 * tp_id.bTri)) (2 * tp_id.bTri) w))
    (cont : ℕ → Memory.Prog (ℕ × ℕ))
    (hcont : ∀ f_r,
      (∀ _h1 : rp.usesDoubleTab = 1,
        let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
          rp.dt.b rp.dt.outBits w s₀.mem
        f_r = (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 zR).val) →
      (∀ h0 : rp.usesDoubleTab ≠ 1,
        let hvp := (htri h0).1
        let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
          rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        f_r = (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ zR).val) →
      cont f_r = idCompressorGenProg (tp_id, (xL', zI.val))) :
    let fR_val := if h1 : rp.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
          rp.dt.b rp.dt.outBits w s₀.mem
        (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 zR).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
          rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ zR).val
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let idRes := (xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val,
      zI.val)
    Memory.FramedTriple w s₀
      (do
        let r₁ ← routerRoundGenProg (rp, zR.val)
        let r₂ ← cont r₁
        pure (out r₁ r₂))
      (routerRoundCost rp + trinomialEvalCost tp_id.halfLimbs tp_id.kDeg)
      (routerScratchSet w rp ∪ triScratchSet w tp_id)
      fun r t => r = out fR_val idRes ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have hR := routerRoundGenProg_framedTriple hdt htri hwf₀
  obtain ⟨r₁, t₁, hr₁_res, hr₁_st, -, hmod₁, ⟨hr1_dt, hr1_tri, hfr₁, hwf₁⟩⟩ := hR.exists_eq
  have htab₁ : ClmulTabRep tp_id.clmulBase tp_id.bTri w t₁.mem :=
    htabI.congr hvpI.w_pos fun a hlo hhi =>
      hmod₁.2 a (lt_of_lt_of_le hhi hvpI.clmul_le_frontier)
        (fun ha => hdisj_clmul a ha ⟨hlo, hhi⟩)
  have hθ_eq : extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs
      tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff t₁.mem =
      extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs
        tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem :=
    extractTrinomialSeed_congr hvpI.w_pos hvpI.seed_end_le fun a hlo hhi =>
      hmod₁.2 a (lt_of_lt_of_le hhi hvpI.stream_le_frontier)
        (fun ha => hdisj_stream a ha ⟨hlo, hhi⟩)
  refine hR.seq Set.subset_union_left ?_
  rw [hr₁_res, hr₁_st, hcont r₁ hr1_dt hr1_tri]
  have hI := idCompressorGenProg_framedTriple (xL := xL')
    (hvpI.with_frontier hfr₁) hwf₁ htab₁ hzI_fit hzI_deg hfit_degI
  refine (hI.frame_mono Set.subset_union_right).call
    (c₂ := 0) subset_rfl fun r₂ t₂ ⟨hr₂, hfr₂, hwf₂⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨?_, hfr₂.trans hfr₁, hwf₂⟩
  rw [hr₂, hθ_eq]
  by_cases h1 : rp.usesDoubleTab = 1
  · rw [dite_eq_left h1, hr1_dt h1]
  · rw [dite_eq_right h1, hr1_tri h1]

private theorem idThenRouter_framedTriple {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I} {rp : RouterEvalParams}
    {zR : Fin U_R} {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ → γ)
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdt : rp.usesDoubleTab = 1 →
      rp.dt.w = w ∧
      rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
        rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBitsR ∧
      rp.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ triScratchSet w tp_id,
        ¬(rp.dt.streamBase ≤ a ∧ a < rp.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : rp.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR rp.tri s₀ ∧
      ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s₀.mem ∧ Fits w zR.val ∧
      zR.val < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR) ∧
      (∀ a ∈ triScratchSet w tp_id,
        ¬(rp.tri.streamBase ≤ a ∧ a < rp.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w tp_id,
        ¬(rp.tri.clmulBase ≤ a ∧
          a < rp.tri.clmulBase + packedWords (2 ^ (2 * rp.tri.bTri)) (2 * rp.tri.bTri) w))
    (cont : ℕ × ℕ → Memory.Prog ℕ)
    (hcont : ∀ primL,
      let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
        tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val →
      cont (primL, zI.val) = routerRoundGenProg (rp, zR.val)) :
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val
    let fR_val := if h1 : rp.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
          rp.dt.b rp.dt.outBits w s₀.mem
        (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 zR).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
          rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ zR).val
    Memory.FramedTriple w s₀
      (do
        let r₁ ← idCompressorGenProg (tp_id, (xL', zI.val))
        let r₂ ← cont r₁
        pure (out r₁.1 r₂))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = out primL fR_val ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have hI := idCompressorGenProg_framedTriple (xL := xL') hvpI hwf₀ htabI hzI_fit hzI_deg hfit_degI
  obtain ⟨r₁, t₁, hr₁_res, hr₁_st, -, hmod₁, ⟨hr₁, hfr₁, hwf₁⟩⟩ := hI.exists_eq
  refine hI.seq Set.subset_union_left ?_
  rw [hr₁_res, hr₁_st, hr₁, hcont _ rfl]
  have hR := routerRoundGenProg_framedTriple (w := w) (totalBits := totalBitsR) (t_step := t_stepR)
    (rp := rp) (z := zR) (s₀ := t₁)
    (fun h1 => ⟨(hdt h1).1, (hdt h1).2.1, hfr₁ ▸ (hdt h1).2.2.1⟩)
    (fun h0 =>
      let ⟨hvpR, htabR, hzR_fit, hzR_deg, hfit_degR, _, hdisjC⟩ := htri h0
      ⟨hvpR.with_frontier hfr₁, htabR.congr hvpI.w_pos fun a hlo hhi =>
        hmod₁.2 a (lt_of_lt_of_le hhi hvpR.clmul_le_frontier) fun ha => hdisjC a ha ⟨hlo, hhi⟩,
        hzR_fit, hzR_deg, hfit_degR⟩) hwf₁
  refine (hR.frame_mono Set.subset_union_right).call
    (c₂ := 0) subset_rfl fun r₂ t₂ ⟨hr2_dt, hr2_tri, hfr₂, hwf₂⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨?_, hfr₂.trans hfr₁, hwf₂⟩
  split_ifs with h1
  · have hdt_eq : extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
        rp.dt.b rp.dt.outBits w t₁.mem =
        extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
          rp.dt.b rp.dt.outBits w s₀.mem :=
      extractDoubleTabSeed_congr hvpI.w_pos (hdt h1).2.1 fun a hlo hhi =>
        hmod₁.2 a (lt_of_lt_of_le hhi (hdt h1).2.2.1) fun ha => (hdt h1).2.2.2 a ha ⟨hlo, hhi⟩
    rw [hr2_dt h1, hdt_eq]
  · have hvpR := (htri h1).1
    have htri_eq : extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
        rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvpR.two_mul_halfLimbs_mul_cEff t₁.mem =
        extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
          rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvpR.two_mul_halfLimbs_mul_cEff s₀.mem :=
      extractTrinomialSeed_congr hvpI.w_pos hvpR.seed_end_le fun a hlo hhi =>
        hmod₁.2 a (lt_of_lt_of_le hhi hvpR.stream_le_frontier)
          fun ha => (htri h1).2.2.2.2.2.1 a ha ⟨hlo, hhi⟩
    rw [hr2_tri h1, htri_eq]

/-! ## Section 2: Level `0 ↔ 1` conversion -/

/-- Minimal 5-field runtime parameter record for level `0 ↔ 1` conversion. -/
structure PrimZeroOneParams where
  /-- Top-level (`ℓ = 0`) router parameters. -/
  topRouter : RouterEvalParams
  /-- Starting bit offset of level-1 node seeds in `streamBase`. -/
  lvl1BaseBitOff : ℕ
  /-- Bit width `P.nodeHashSeedBits 1` per level-1 node. -/
  lvl1NodeSeedBits : ℕ
  /-- `P.idBits 1`. -/
  idBits1 : ℕ
  /-- Level-1 ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden at runtime). -/
  idTriTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 31-word register encoding of `PrimZeroOneParams`. -/
word_enc_structure encPrimZeroOneParams : PrimZeroOneParams where
  topRouter : encRouterEvalParams, lvl1BaseBitOff : wordWords,
  lvl1NodeSeedBits : wordWords, idBits1 : wordWords,
  idTriTemplate : encTrinomialEvalParams

instance : WordEncoding PrimZeroOneParams := ⟨31, encPrimZeroOneParams⟩

/-- Forward `0 → 1` routing step `(xL, xR) ↦ ⟨u₁, id₁, q₁⟩`. -/
def primZeroToCoordOneGenProg :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.Prog LevelCoordWord
  | (p, (xL, xR)) => do
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    let u1 := xL ^^^ f0
    let maskId1 := (1 <<< p.idBits1) - 1
    let primL := xR &&& maskId1
    let primR := xR >>> p.idBits1
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (id1, q1) ← idCompressorGenProg (tp1, (primL, primR))
    pure ⟨u1, id1, q1⟩

/-- Safety domain for `primZeroToCoordOneGenProg`. -/
@[expose] def PrimZeroToCoordOnePre (w : ℕ) :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.State → Prop
  | (p, (xL, xR)), s =>
    p.idBits1 < w ∧
    RouterRoundPre w (p.topRouter, xR) s ∧
    ∀ u1, u1 = xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (p.topRouter, xR)) →
      Fits w u1 ∧ Fits w (p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits) ∧
      IdCompressorPre w
        ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits },
          (xR &&& (2 ^ p.idBits1 - 1), xR >>> p.idBits1))
        ((Memory.spec 0).clientState s (routerRoundGenProg (p.topRouter, xR)))

/-- Concrete `Memory.FramedTriple` specification of `primZeroToCoordOneGenProg`. -/
theorem primZeroToCoordOneGenProg_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hdt : p.topRouter.usesDoubleTab = 1 →
      p.topRouter.dt.w = w ∧
      p.topRouter.dt.seedBitOff + p.topRouter.dt.c * p.topRouter.dt.d * 2 ^ p.topRouter.dt.b *
        p.topRouter.dt.b + p.topRouter.dt.d * 2 ^ p.topRouter.dt.b * p.topRouter.dt.outBits ≤
        totalBitsR ∧
      p.topRouter.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier)
    (htri : p.topRouter.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR p.topRouter.tri s₀ ∧
      ClmulTabRep p.topRouter.tri.clmulBase p.topRouter.tri.bTri w s₀.mem ∧ Fits w xR.val ∧
      xR.val < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = if h1 : p.topRouter.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed p.topRouter.dt.streamBase p.topRouter.dt.seedBitOff
          p.topRouter.dt.c p.topRouter.dt.d p.topRouter.dt.b p.topRouter.dt.outBits w s₀.mem
        (doubleTabHash p.topRouter.dt.c p.topRouter.dt.d p.topRouter.dt.b U_R
          p.topRouter.dt.outBits θ.1 θ.2 xR).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed p.topRouter.tri.streamBase p.topRouter.tri.seedBitOff
          p.topRouter.tri.cEff p.topRouter.tri.halfLimbs p.topRouter.tri.kDeg t_stepR w
          hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        (trinomialPolyHash t_stepR p.topRouter.tri.kDeg U_R p.topRouter.tri.sOut θ xR).val)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idBits1 < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idBits1))
    (hprimR_deg : xR.val >>> p.idBits1 < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w p.topRouter,
      ¬(p.idTriTemplate.streamBase ≤ a ∧
        a < p.idTriTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w p.topRouter,
      ¬(p.idTriTemplate.clmulBase ≤ a ∧
        a < p.idTriTemplate.clmulBase +
          packedWords (2 ^ (2 * p.idTriTemplate.bTri)) (2 * p.idTriTemplate.bTri) w)) :
    let u1 := xL ^^^ f0
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    let θ_id := extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xR.val &&& (2 ^ p.idBits1 - 1)
    let primR : Fin U_I := ⟨xR.val >>> p.idBits1, hprimR_lt⟩
    let id1 := primL ^^^ (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut θ_id primR).val
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL, xR.val)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = ⟨u1, id1, primR.val⟩ ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hf0
  have hcomp := routerThenId_framedTriple
    (zR := xR) (zI := ⟨xR.val >>> p.idBits1, hprimR_lt⟩)
    (xL' := xR.val &&& (2 ^ p.idBits1 - 1)) (fun f_r r => (⟨xL ^^^ f_r, r.1, r.2⟩ : LevelCoordWord))
    hdt htri hvpI htabI hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
    (fun f_r => idCompressorGenProg
      ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f_r) * p.lvl1NodeSeedBits },
        (xR.val &&& (2 ^ p.idBits1 - 1), xR.val >>> p.idBits1)))
    (fun f_r h1 h0 => by
      by_cases hd : p.topRouter.usesDoubleTab = 1
      · simp only [dite_eq_left hd, h1 hd]
      · simp only [dite_eq_right hd, h0 hd])
  simpa only [primZeroToCoordOneGenProg, Nat.shiftLeft_eq, one_mul] using hcomp

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`primZeroToCoordOneGenProg`. -/
theorem realizes_primZeroToCoordOneGen :
    Realizes .exact primZeroToCoordOneGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := LevelCoordWord))
      PrimZeroToCoordOnePre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen]
  all_goals (
    rcases d with ⟨p, ⟨xL, xR⟩⟩
    obtain ⟨hid1_lt, hr_pre, hcont⟩ := h
    obtain ⟨hu1_fit, hoff_fit, hid_pre⟩ := hcont _ rfl
    have hpow_id : Fits w (2 ^ p.idBits1) := Nat.pow_lt_pow_right Nat.one_lt_two hid1_lt)
  all_goals try rw [Nat.shiftLeft_eq, one_mul]
  all_goals first
    | exact hr_pre
    | exact hu1_fit
    | exact hpow_id
    | exact Nat.one_le_two_pow
    | exact hoff_fit
    | exact hid_pre

/-- Inverse `1 → 0` routing step `⟨u₁, id₁, q₁⟩ ↦ (xL, xR)` without forming `xL + 2 ^ s₀ * xR`. -/
def coordOneToPrimZeroGenProg :
    PrimZeroOneParams × LevelCoordWord → Memory.Prog (ℕ × ℕ)
  | (p, c) => do
    let childOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (primL, _) ← idCompressorGenProg (tp1, (c.id, c.quot))
    let xR := primL + (c.quot <<< p.idBits1)
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    pure (c.node ^^^ f0, xR)

/-- Safety domain for `coordOneToPrimZeroGenProg`. -/
@[expose] def CoordOneToPrimZeroPre (w : ℕ) :
    PrimZeroOneParams × LevelCoordWord → Memory.State → Prop
  | (p, c), s =>
    Fits w (p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits) ∧
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    IdCompressorPre w (tp1, (c.id, c.quot)) s ∧
    ∀ primL,
      primL = ((Memory.spec 0).clientResult s (idCompressorGenProg (tp1, (c.id, c.quot)))).1 →
      Fits w (primL + (c.quot <<< p.idBits1)) ∧
      RouterRoundPre w (p.topRouter, primL + (c.quot <<< p.idBits1))
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (c.id, c.quot)))) ∧
      Fits w (c.node ^^^ (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (c.id, c.quot))))
        (routerRoundGenProg (p.topRouter, primL + (c.quot <<< p.idBits1))))

/-- Concrete `Memory.FramedTriple` specification of `coordOneToPrimZeroGenProg`. -/
theorem coordOneToPrimZeroGenProg_framedTriple
    {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {p : PrimZeroOneParams} {c : LevelCoordWord} {hq : c.quot < U_I} {s₀ : Memory.State}
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hq_fit : Fits w c.quot) (hq_deg : c.quot < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI))
    (primL : ℕ)
    (hprimL : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
      let θ_id := extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
        t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = c.id ^^^ (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut θ_id ⟨c.quot, hq⟩).val)
    (hxR_lt : primL + (c.quot <<< p.idBits1) < U_R)
    (hdt : p.topRouter.usesDoubleTab = 1 →
      p.topRouter.dt.w = w ∧
      p.topRouter.dt.seedBitOff + p.topRouter.dt.c * p.topRouter.dt.d * 2 ^ p.topRouter.dt.b *
        p.topRouter.dt.b + p.topRouter.dt.d * 2 ^ p.topRouter.dt.b * p.topRouter.dt.outBits ≤
        totalBitsR ∧
      p.topRouter.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.dt.streamBase ≤ a ∧
          a < p.topRouter.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : p.topRouter.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR p.topRouter.tri s₀ ∧
      ClmulTabRep p.topRouter.tri.clmulBase p.topRouter.tri.bTri w s₀.mem ∧
      Fits w (primL + (c.quot <<< p.idBits1)) ∧
      primL + (c.quot <<< p.idBits1) < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR) ∧
      (∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.streamBase ≤ a ∧
          a < p.topRouter.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.clmulBase ≤ a ∧
          a < p.topRouter.tri.clmulBase +
            packedWords (2 ^ (2 * p.topRouter.tri.bTri)) (2 * p.topRouter.tri.bTri) w))
    (hwf₀ : Memory.WellFormed w s₀) :
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    let xR : Fin U_R := ⟨primL + (c.quot <<< p.idBits1), hxR_lt⟩
    let f0 := if h1 : p.topRouter.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed p.topRouter.dt.streamBase p.topRouter.dt.seedBitOff
          p.topRouter.dt.c p.topRouter.dt.d p.topRouter.dt.b p.topRouter.dt.outBits w s₀.mem
        (doubleTabHash p.topRouter.dt.c p.topRouter.dt.d p.topRouter.dt.b U_R
          p.topRouter.dt.outBits θ.1 θ.2 xR).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed p.topRouter.tri.streamBase p.topRouter.tri.seedBitOff
          p.topRouter.tri.cEff p.topRouter.tri.halfLimbs p.topRouter.tri.kDeg t_stepR w
          hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        (trinomialPolyHash t_stepR p.topRouter.tri.kDeg U_R p.topRouter.tri.sOut θ xR).val
    Memory.FramedTriple w s₀ (coordOneToPrimZeroGenProg (p, c))
      (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      fun r t =>
        r = (c.node ^^^ f0, xR.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hprimL
  exact idThenRouter_framedTriple
    (tp_id := { p.idTriTemplate with
      seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits })
    (xL' := c.id) (zI := ⟨c.quot, hq⟩) (rp := p.topRouter)
    (zR := ⟨_, hxR_lt⟩) (fun pL f0 => (c.node ^^^ f0, pL + (c.quot <<< p.idBits1)))
    hvpI htabI hq_fit hq_deg hfit_degI hwf₀ hdt htri
    (fun r => routerRoundGenProg (p.topRouter, r.1 + (c.quot <<< p.idBits1)))
    (fun pL hpL => by rw [hpL])

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`coordOneToPrimZeroGenProg`. -/
theorem realizes_coordOneToPrimZeroGen :
    Realizes .exact coordOneToPrimZeroGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × LevelCoordWord))
      (WordEncoding.encode (α := ℕ × ℕ))
      CoordOneToPrimZeroPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨p, c⟩
    obtain ⟨hoff_fit, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hr_pre, hxL_fit⟩ := hcont _ rfl)
  all_goals trivial

/-! ## Section 3: Bidirectional edge `m ↔ m + 1` coordinate steps -/

/-- Minimal 10-field runtime parameter record for bidirectional edge `m ↔ m + 1` coordinate steps
(`1 ≤ m < depth`). -/
structure StepCoordParams where
  /-- `P.branchBits m`. -/
  branchBitsM : ℕ
  /-- `P.idBits (m + 1)`. -/
  idBitsSucc : ℕ
  /-- `P.remBits m`. -/
  remBitsM : ℕ
  /-- Level-`m` base bit offset in `streamBase`. -/
  parentBaseBitOff : ℕ
  /-- `P.nodeHashSeedBits m`. -/
  parentNodeSeedBits : ℕ
  /-- `FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)`. -/
  parentIdSeedBits : ℕ
  /-- Level-`(m + 1)` base bit offset in `streamBase`. -/
  childBaseBitOff : ℕ
  /-- `P.nodeHashSeedBits (m + 1)`. -/
  childNodeSeedBits : ℕ
  /-- Level-`m` `RouterEvalParams` template (`seedBitOff` overridden at runtime). -/
  routerTemplate : RouterEvalParams
  /-- Level-`(m + 1)` ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden). -/
  childIdTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 36-word register encoding of `StepCoordParams`. -/
word_enc_structure encStepCoordParams : StepCoordParams where
  branchBitsM : wordWords, idBitsSucc : wordWords, remBitsM : wordWords,
  parentBaseBitOff : wordWords, parentNodeSeedBits : wordWords,
  parentIdSeedBits : wordWords, childBaseBitOff : wordWords,
  childNodeSeedBits : wordWords, routerTemplate : encRouterEvalParams,
  childIdTemplate : encTrinomialEvalParams

instance : WordEncoding StepCoordParams := ⟨36, encStepCoordParams⟩

/-- Instantiate `rt` at runtime bit offset `rOff` by updating both `dt.seedBitOff` and
`tri.seedBitOff`. Kept reducible so `realize` unfolds record updates to live words. -/
abbrev setRouterBitOff (rt : RouterEvalParams) (rOff : ℕ) : RouterEvalParams :=
  { usesDoubleTab := rt.usesDoubleTab
    dt := { rt.dt with seedBitOff := rOff }
    tri := { rt.tri with seedBitOff := rOff } }

/-- Forward edge `m → m + 1` coordinate step `⟨u_m, id_m, q_m⟩ ↦ ⟨u_next, id_next, q_next⟩`. -/
def stepCoordFwdGenProg : StepCoordParams × LevelCoordWord → Memory.Prog LevelCoordWord
  | (sp, c) => do
    let maskBM := (1 <<< sp.branchBitsM) - 1
    let xL := c.id &&& maskBM
    let xR := c.id >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let f_r ← routerRoundGenProg (rp, xR)
    let u_next := (c.node <<< sp.branchBitsM) + (xL ^^^ f_r)
    let maskIS := (1 <<< sp.idBitsSucc) - 1
    let primL := xR &&& maskIS
    let primR := xR >>> sp.idBitsSucc
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (id_next, _) ← idCompressorGenProg (tp_id, (primL, primR))
    let q_next := (c.quot <<< sp.remBitsM) + primR
    pure ⟨u_next, id_next, q_next⟩

/-- Safety domain for `stepCoordFwdGenProg`. -/
@[expose] def StepCoordFwdPre (w : ℕ) :
    StepCoordParams × LevelCoordWord → Memory.State → Prop
  | (sp, c), s =>
    sp.branchBitsM < w ∧ sp.idBitsSucc < w ∧
    Fits w ((c.quot <<< sp.remBitsM) + ((c.id >>> sp.branchBitsM) >>> sp.idBitsSucc)) ∧
    let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
    Fits w rOff ∧
    let rp := setRouterBitOff sp.routerTemplate rOff
    let xL := c.id &&& (2 ^ sp.branchBitsM - 1)
    let xR := c.id >>> sp.branchBitsM
    RouterRoundPre w (rp, xR) s ∧
    ∀ u_next, u_next = (c.node <<< sp.branchBitsM) +
        (xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (rp, xR))) →
      Fits w u_next ∧ Fits w (sp.childBaseBitOff + u_next * sp.childNodeSeedBits) ∧
      IdCompressorPre w
        ({ sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits },
          (xR &&& (2 ^ sp.idBitsSucc - 1), xR >>> sp.idBitsSucc))
        ((Memory.spec 0).clientState s (routerRoundGenProg (rp, xR)))

/-- Concrete `Memory.FramedTriple` specification of `stepCoordFwdGenProg`. -/
theorem stepCoordFwdGenProg_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {sp : StepCoordParams} {c : LevelCoordWord} {hxR_lt : c.id >>> sp.branchBitsM < U_R}
    {s₀ : Memory.State}
    (hdt : sp.routerTemplate.usesDoubleTab = 1 →
      let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      sp.routerTemplate.dt.w = w ∧
      rOff + sp.routerTemplate.dt.c * sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b *
        sp.routerTemplate.dt.b +
        sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b * sp.routerTemplate.dt.outBits ≤
        totalBitsR ∧
      sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier)
    (htri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      TrinomialParamsValid w totalBitsR t_stepR
        { sp.routerTemplate.tri with seedBitOff := rOff } s₀ ∧
      ClmulTabRep sp.routerTemplate.tri.clmulBase sp.routerTemplate.tri.bTri w s₀.mem ∧
      Fits w (c.id >>> sp.branchBitsM) ∧
      c.id >>> sp.branchBitsM < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR))
    (f_r : ℕ)
    (hf_r : let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      let rp := setRouterBitOff sp.routerTemplate rOff
      let xR : Fin U_R := ⟨c.id >>> sp.branchBitsM, hxR_lt⟩
      f_r = if h1 : rp.usesDoubleTab = 1 then
          let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
            rp.dt.b rp.dt.outBits w s₀.mem
          (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 xR).val
        else
          let hvp := (htri h1).1
          let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
            rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
          (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ xR).val)
    (hvpI : let u_next := (c.node <<< sp.branchBitsM) +
        ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep sp.childIdTemplate.clmulBase sp.childIdTemplate.bTri w s₀.mem)
    (hprimR_lt : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < U_I)
    (hprimR_fit : Fits w ((c.id >>> sp.branchBitsM) >>> sp.idBitsSucc))
    (hprimR_deg : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)),
      ¬(sp.childIdTemplate.streamBase ≤ a ∧
        a < sp.childIdTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)),
      ¬(sp.childIdTemplate.clmulBase ≤ a ∧
        a < sp.childIdTemplate.clmulBase +
          packedWords (2 ^ (2 * sp.childIdTemplate.bTri)) (2 * sp.childIdTemplate.bTri) w)) :
    let u_next := (c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let xR := c.id >>> sp.branchBitsM
    let primL := xR &&& (2 ^ sp.idBitsSucc - 1)
    let primR : Fin U_I := ⟨xR >>> sp.idBitsSucc, hprimR_lt⟩
    let id_next := primL ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id primR).val
    let q_next := (c.quot <<< sp.remBitsM) + primR.val
    Memory.FramedTriple w s₀ (stepCoordFwdGenProg (sp, c))
      (routerRoundCost (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) +
        trinomialEvalCost tp_id.halfLimbs tp_id.kDeg)
      (routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
        triScratchSet w tp_id)
      fun r t =>
        r = ⟨u_next, id_next, q_next⟩ ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hf_r
  have hcomp := routerThenId_framedTriple
    (zR := (⟨c.id >>> sp.branchBitsM, hxR_lt⟩ : Fin U_R))
    (zI := ⟨(c.id >>> sp.branchBitsM) >>> sp.idBitsSucc, hprimR_lt⟩)
    (xL' := (c.id >>> sp.branchBitsM) &&& (2 ^ sp.idBitsSucc - 1))
    (fun r0 r1 => (⟨(c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ r0),
      r1.1, (c.quot <<< sp.remBitsM) + ((c.id >>> sp.branchBitsM) >>> sp.idBitsSucc)⟩ :
        LevelCoordWord))
    hdt htri hvpI htabI hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
    (fun r0 => idCompressorGenProg
      ({ sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff +
            ((c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ r0)) *
              sp.childNodeSeedBits },
        ((c.id >>> sp.branchBitsM) &&& (2 ^ sp.idBitsSucc - 1),
          (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc)))
    (fun r0 h1 h0 => by
      dsimp only [setRouterBitOff]
      let mkProg : ℕ → Memory.Prog (ℕ × ℕ) := fun x => idCompressorGenProg
        ({ sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff +
              ((c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ x)) *
                sp.childNodeSeedBits },
          ((c.id >>> sp.branchBitsM) &&& (2 ^ sp.idBitsSucc - 1),
            (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc))
      change mkProg r0 = mkProg _
      by_cases hd : sp.routerTemplate.usesDoubleTab = 1
      · rw [dite_eq_left hd]
        exact congrArg mkProg (h1 hd)
      · rw [dite_eq_right hd]
        exact congrArg mkProg (h0 hd))
  simpa only [stepCoordFwdGenProg, Nat.shiftLeft_eq, one_mul] using hcomp

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `stepCoordFwdGenProg`. -/
theorem realizes_stepCoordFwdGen :
    Realizes .exact stepCoordFwdGenProg
      (WordEncoding.encode (α := StepCoordParams × LevelCoordWord))
      (WordEncoding.encode (α := LevelCoordWord))
      StepCoordFwdPre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen]
  all_goals (
    rcases d with ⟨sp, c⟩
    obtain ⟨hbm_lt, his_lt, hqn_fit, hrOff, hr_pre, hcont⟩ := h
    obtain ⟨hun_fit, hcoff_fit, hid_pre⟩ := hcont _ rfl
    have hpow_bm : Fits w (2 ^ sp.branchBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hbm_lt
    have hpow_is : Fits w (2 ^ sp.idBitsSucc) := Nat.pow_lt_pow_right Nat.one_lt_two his_lt
    dsimp only at *
    simp only [Nat.shiftLeft_eq, one_mul] at *)
  all_goals first
    | exact hpow_bm
    | exact hpow_is
    | exact Nat.one_le_two_pow
    | exact hrOff
    | exact hr_pre
    | exact hun_fit
    | exact hcoff_fit
    | exact hid_pre
    | exact hqn_fit

/-- Inverse edge `m + 1 → m` coordinate step `⟨u_next, id_next, q_next⟩ ↦ ⟨u_m, id_m, q_m⟩`. -/
def stepCoordInvGenProg : StepCoordParams × LevelCoordWord → Memory.Prog LevelCoordWord
  | (sp, c) => do
    let maskRM := (1 <<< sp.remBitsM) - 1
    let rem_m := c.quot &&& maskRM
    let q_m := c.quot >>> sp.remBitsM
    let cOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (primL, _) ← idCompressorGenProg (tp_id, (c.id, rem_m))
    let xR := primL + (rem_m <<< sp.idBitsSucc)
    let maskBM := (1 <<< sp.branchBitsM) - 1
    let b := c.node &&& maskBM
    let u_m := c.node >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let f_r ← routerRoundGenProg (rp, xR)
    let xL := b ^^^ f_r
    let id_m := xL + (xR <<< sp.branchBitsM)
    pure ⟨u_m, id_m, q_m⟩

/-- Safety domain for `stepCoordInvGenProg`. -/
@[expose] def StepCoordInvPre (w : ℕ) :
    StepCoordParams × LevelCoordWord → Memory.State → Prop
  | (sp, c), s =>
    sp.branchBitsM < w ∧ sp.remBitsM < w ∧
    let cOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits
    Fits w cOff ∧
    let u_m := c.node >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    Fits w rOff ∧
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    IdCompressorPre w (tp_id, (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))) s ∧
    ∀ primL, primL = ((Memory.spec 0).clientResult s
        (idCompressorGenProg (tp_id, (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))).1 →
      let xR := primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
      let rp := setRouterBitOff sp.routerTemplate rOff
      let s1 := (Memory.spec 0).clientState s
        (idCompressorGenProg (tp_id, (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))
      Fits w xR ∧ RouterRoundPre w (rp, xR) s1 ∧
      Fits w (((c.node &&& (2 ^ sp.branchBitsM - 1)) ^^^
        (Memory.spec 0).clientResult s1 (routerRoundGenProg (rp, xR))) +
        (xR <<< sp.branchBitsM))

/-- Concrete `Memory.FramedTriple` specification of `stepCoordInvGenProg`. -/
theorem stepCoordInvGenProg_framedTriple {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {sp : StepCoordParams} {c : LevelCoordWord} {hrem_lt : c.quot &&& (2 ^ sp.remBitsM - 1) < U_I}
    {s₀ : Memory.State}
    (hvpI : let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep sp.childIdTemplate.clmulBase sp.childIdTemplate.bTri w s₀.mem)
    (hrem_fit : Fits w (c.quot &&& (2 ^ sp.remBitsM - 1)))
    (hrem_deg : c.quot &&& (2 ^ sp.remBitsM - 1) < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI))
    (primL : ℕ)
    (hprimL : let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits }
      let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
        tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = c.id ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id
        ⟨c.quot &&& (2 ^ sp.remBitsM - 1), hrem_lt⟩).val)
    (hxR_lt : primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc) < U_R)
    (hdt : sp.routerTemplate.usesDoubleTab = 1 →
      let u_m := c.node >>> sp.branchBitsM
      let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
      sp.routerTemplate.dt.w = w ∧
      rOff + sp.routerTemplate.dt.c * sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b *
        sp.routerTemplate.dt.b +
        sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b * sp.routerTemplate.dt.outBits ≤
        totalBitsR ∧
      sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.dt.streamBase ≤ a ∧
          a < sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      let u_m := c.node >>> sp.branchBitsM
      let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
      let xR := primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
      TrinomialParamsValid w totalBitsR t_stepR
        { sp.routerTemplate.tri with seedBitOff := rOff } s₀ ∧
      ClmulTabRep sp.routerTemplate.tri.clmulBase sp.routerTemplate.tri.bTri w s₀.mem ∧
      Fits w xR ∧ xR < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR) ∧
      (∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.streamBase ≤ a ∧
          a < sp.routerTemplate.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.clmulBase ≤ a ∧
          a < sp.routerTemplate.tri.clmulBase +
            packedWords (2 ^ (2 * sp.routerTemplate.tri.bTri))
              (2 * sp.routerTemplate.tri.bTri) w))
    (hwf₀ : Memory.WellFormed w s₀) :
    let u_m := c.node >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits }
    let xR : Fin U_R := ⟨primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc), hxR_lt⟩
    let f_r := if h1 : rp.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
          rp.dt.b rp.dt.outBits w s₀.mem
        (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 xR).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
          rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ xR).val
    let id_m := ((c.node &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r) + (xR.val <<< sp.branchBitsM)
    Memory.FramedTriple w s₀ (stepCoordInvGenProg (sp, c))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = ⟨u_m, id_m, c.quot >>> sp.remBitsM⟩ ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hprimL
  let u_m := c.node >>> sp.branchBitsM
  let rp := setRouterBitOff sp.routerTemplate
    (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
  have hcomp := idThenRouter_framedTriple
    (tp_id := { sp.childIdTemplate with
      seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits })
    (xL' := c.id) (zI := ⟨c.quot &&& (2 ^ sp.remBitsM - 1), hrem_lt⟩)
    (rp := rp) (zR := ⟨_, hxR_lt⟩)
    (fun pL f_r => (⟨u_m, ((c.node &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r) +
      ((pL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)) <<< sp.branchBitsM),
      c.quot >>> sp.remBitsM⟩ : LevelCoordWord))
    hvpI htabI hrem_fit hrem_deg hfit_degI hwf₀ hdt htri
    (fun r => routerRoundGenProg (rp, r.1 + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)))
    (fun pL hpL => by rw [hpL])
  simpa only [stepCoordInvGenProg, Nat.shiftLeft_eq, one_mul] using hcomp

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `stepCoordInvGenProg`. -/
theorem realizes_stepCoordInvGen :
    Realizes .exact stepCoordInvGenProg
      (WordEncoding.encode (α := StepCoordParams × LevelCoordWord))
      (WordEncoding.encode (α := LevelCoordWord))
      StepCoordInvPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨sp, c⟩
    obtain ⟨hbm_lt, hrm_lt, hcoff_fit, hrOff, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hr_pre, hidm_fit⟩ := hcont _ rfl
    have hpow_rm : Fits w (2 ^ sp.remBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hrm_lt
    have hpow_bm : Fits w (2 ^ sp.branchBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hbm_lt
    dsimp only at *
    simp only [Nat.shiftLeft_eq, one_mul] at *)
  all_goals first
    | exact hpow_rm
    | exact hpow_bm
    | exact Nat.one_le_two_pow
    | exact hcoff_fit
    | exact hid_pre
    | exact hxR_fit
    | exact hrOff
    | exact hr_pre
    | exact hidm_fit

/-! ## Section 4: Forward-then-inverse round-trip correctness -/

private theorem pack_unpack_roundtrip {bits q r : ℕ} (hr : r < 2 ^ bits) :
    (q <<< bits + r) &&& (2 ^ bits - 1) = r ∧ (q <<< bits + r) >>> bits = q := by
  rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.mul_add_mod_of_lt hr,
    by rw [Nat.mul_comm q, Nat.mul_add_div (Nat.two_pow_pos bits), Nat.div_eq_of_lt hr,
      Nat.add_zero]⟩

private theorem unpack_pack_roundtrip (x bits : ℕ) :
    (x &&& (2 ^ bits - 1)) + ((x >>> bits) <<< bits) = x := by
  rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod x (2 ^ bits)

private theorem routerSeed_congr_modifies {w totalBitsR t_stepR U_R : ℕ}
    {rp : RouterEvalParams} {z : Fin U_R} {s₀ t₁ : Memory.State} {S : Set ℕ}
    (hw₀ : 0 < w) (hmod : Memory.Modifies S s₀ t₁)
    (hdt : rp.usesDoubleTab = 1 →
      rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
        rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBitsR ∧
      rp.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ S, ¬(rp.dt.streamBase ≤ a ∧ a < rp.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : rp.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR rp.tri s₀ ∧
      ∀ a ∈ S, ¬(rp.tri.streamBase ≤ a ∧ a < rp.tri.streamBase + packedWords totalBitsR 1 w))
    (hfr₁ : t₁.frontier = s₀.frontier) :
    (if h1 : rp.usesDoubleTab = 1 then
      let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
        rp.dt.b rp.dt.outBits w t₁.mem
      (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 z).val
    else
      let hvp := (htri h1).1.with_frontier hfr₁
      let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
        rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff t₁.mem
      (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ z).val) =
    (if h1 : rp.usesDoubleTab = 1 then
      let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
        rp.dt.b rp.dt.outBits w s₀.mem
      (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 z).val
    else
      let hvp := (htri h1).1
      let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
        rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
      (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ z).val) := by
  split_ifs with h1
  · have hdt_eq := extractDoubleTabSeed_congr hw₀ (hdt h1).1 fun a hlo hhi =>
      hmod.2 a (lt_of_lt_of_le hhi (hdt h1).2.1) fun ha => (hdt h1).2.2 a ha ⟨hlo, hhi⟩
    rw [hdt_eq]
  · have hvpR := (htri h1).1
    have htri_eq := extractTrinomialSeed_congr (hdeg := hvpR.two_mul_halfLimbs_mul_cEff) hw₀
      hvpR.seed_end_le fun a hlo hhi =>
        hmod.2 a (lt_of_lt_of_le hhi hvpR.stream_le_frontier) fun ha => (htri h1).2 a ha ⟨hlo, hhi⟩
    dsimp only
    congr 2

/-- Forward-then-inverse level `0 → 1 → 0` round-trip correctness under matching output bit-widths
and non-overlapping scratch sets. -/
theorem primZeroOne_roundtrip_framedTriple
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hdt : p.topRouter.usesDoubleTab = 1 →
      p.topRouter.dt.w = w ∧
      p.topRouter.dt.seedBitOff + p.topRouter.dt.c * p.topRouter.dt.d * 2 ^ p.topRouter.dt.b *
        p.topRouter.dt.b + p.topRouter.dt.d * 2 ^ p.topRouter.dt.b * p.topRouter.dt.outBits ≤
        totalBitsR ∧
      p.topRouter.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.dt.streamBase ≤ a ∧
          a < p.topRouter.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : p.topRouter.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR p.topRouter.tri s₀ ∧
      ClmulTabRep p.topRouter.tri.clmulBase p.topRouter.tri.bTri w s₀.mem ∧ Fits w xR.val ∧
      xR.val < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR) ∧
      (∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.streamBase ≤ a ∧
          a < p.topRouter.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.clmulBase ≤ a ∧
          a < p.topRouter.tri.clmulBase +
            packedWords (2 ^ (2 * p.topRouter.tri.bTri)) (2 * p.topRouter.tri.bTri) w))
    (f0 : ℕ)
    (hf0 : f0 = if h1 : p.topRouter.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed p.topRouter.dt.streamBase p.topRouter.dt.seedBitOff
          p.topRouter.dt.c p.topRouter.dt.d p.topRouter.dt.b p.topRouter.dt.outBits w s₀.mem
        (doubleTabHash p.topRouter.dt.c p.topRouter.dt.d p.topRouter.dt.b U_R
          p.topRouter.dt.outBits θ.1 θ.2 xR).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed p.topRouter.tri.streamBase p.topRouter.tri.seedBitOff
          p.topRouter.tri.cEff p.topRouter.tri.halfLimbs p.topRouter.tri.kDeg t_stepR w
          hvp.two_mul_halfLimbs_mul_cEff s₀.mem
        (trinomialPolyHash t_stepR p.topRouter.tri.kDeg U_R p.topRouter.tri.sOut θ xR).val)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idBits1 < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idBits1))
    (hprimR_deg : xR.val >>> p.idBits1 < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w p.topRouter,
      ¬(p.idTriTemplate.streamBase ≤ a ∧
        a < p.idTriTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w p.topRouter,
      ¬(p.idTriTemplate.clmulBase ≤ a ∧
        a < p.idTriTemplate.clmulBase +
          packedWords (2 ^ (2 * p.idTriTemplate.bTri)) (2 * p.idTriTemplate.bTri) w))
    (hdisj_sI : ∀ a ∈ routerScratchSet w p.topRouter ∪ triScratchSet w p.idTriTemplate,
      ¬(p.idTriTemplate.streamBase ≤ a ∧
        a < p.idTriTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_cI : ∀ a ∈ routerScratchSet w p.topRouter ∪ triScratchSet w p.idTriTemplate,
      ¬(p.idTriTemplate.clmulBase ≤ a ∧
        a < p.idTriTemplate.clmulBase +
          packedWords (2 ^ (2 * p.idTriTemplate.bTri)) (2 * p.idTriTemplate.bTri) w))
    (hdisj_sR_dt : p.topRouter.usesDoubleTab = 1 →
      ∀ a ∈ routerScratchSet w p.topRouter ∪ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.dt.streamBase ≤ a ∧
          a < p.topRouter.dt.streamBase + packedWords totalBitsR 1 w))
    (hdisj_sR_tri : p.topRouter.usesDoubleTab ≠ 1 →
      ∀ a ∈ routerScratchSet w p.topRouter ∪ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.streamBase ≤ a ∧
          a < p.topRouter.tri.streamBase + packedWords totalBitsR 1 w))
    (hdisj_cR_tri : p.topRouter.usesDoubleTab ≠ 1 →
      ∀ a ∈ routerScratchSet w p.topRouter ∪ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.clmulBase ≤ a ∧
          a < p.topRouter.tri.clmulBase +
            packedWords (2 ^ (2 * p.topRouter.tri.bTri)) (2 * p.topRouter.tri.bTri) w)) :
    let u1 := xL ^^^ f0
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀
      (do
        let c ← primZeroToCoordOneGenProg (p, (xL, xR.val))
        coordOneToPrimZeroGenProg (p, c))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg +
        (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter))
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = (xL, xR.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have hF := primZeroToCoordOneGenProg_framedTriple (xL := xL) (xR := xR) (p := p)
    (fun h1 => ⟨(hdt h1).1, (hdt h1).2.1, (hdt h1).2.2.1⟩)
    (fun h0 => ⟨(htri h0).1, (htri h0).2.1, (htri h0).2.2.1, (htri h0).2.2.2.1,
      (htri h0).2.2.2.2.1⟩)
    f0 hf0 hvpI htabI hprimR_lt hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
  obtain ⟨c₁, t₁, hc₁_res, hc₁_st, -, hmod₁, ⟨hc₁, hfr₁, hwf₁⟩⟩ := hF.exists_eq
  refine hF.seq subset_rfl ?_
  rw [hc₁_res, hc₁_st, hc₁]
  have hθI : ∀ hdeg1, extractTrinomialSeed p.idTriTemplate.streamBase
      (p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
      p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg t_stepI w hdeg1 t₁.mem =
      extractTrinomialSeed p.idTriTemplate.streamBase
        (p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
        p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg t_stepI w hdeg1 s₀.mem := fun hdeg1 =>
    extractTrinomialSeed_congr hvpI.w_pos hvpI.seed_end_le fun a hlo hhi =>
      hmod₁.2 a (lt_of_lt_of_le hhi hvpI.stream_le_frontier) fun ha => hdisj_sI a ha ⟨hlo, hhi⟩
  have hxR_rec : (xR.val &&& (2 ^ p.idBits1 - 1)) + ((xR.val >>> p.idBits1) <<< p.idBits1) =
      xR.val := unpack_pack_roundtrip xR.val p.idBits1
  set f1 := (trinomialPolyHash t_stepI p.idTriTemplate.kDeg U_I p.idTriTemplate.sOut
    (extractTrinomialSeed p.idTriTemplate.streamBase
      (p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
      p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff
      s₀.mem) ⟨xR.val >>> p.idBits1, hprimR_lt⟩).val
  have hprimL_rec : (xR.val &&& (2 ^ p.idBits1 - 1) ^^^ f1) ^^^ f1 =
      xR.val &&& (2 ^ p.idBits1 - 1) := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hInv := coordOneToPrimZeroGenProg_framedTriple (U_R := U_R)
    (c := ⟨xL ^^^ f0, xR.val &&& (2 ^ p.idBits1 - 1) ^^^ f1, xR.val >>> p.idBits1⟩)
    (hq := hprimR_lt) (hvpI := hvpI.with_frontier hfr₁)
    (htabI := htabI.congr hvpI.w_pos fun a hlo hhi =>
      hmod₁.2 a (lt_of_lt_of_le hhi hvpI.clmul_le_frontier) fun ha => hdisj_cI a ha ⟨hlo, hhi⟩)
    hprimR_fit hprimR_deg hfit_degI (xR.val &&& (2 ^ p.idBits1 - 1))
    (by
      dsimp only
      rw [hθI, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hxR_rec.symm ▸ xR.isLt)
    (fun h1 => ⟨(hdt h1).1, (hdt h1).2.1, hfr₁ ▸ (hdt h1).2.2.1, (hdt h1).2.2.2⟩)
    (fun h0 =>
      let ⟨hvpR, htabR, hxR_fit, hxR_deg, hfit_degR, hdsR, hdcR⟩ := htri h0
      ⟨hvpR.with_frontier hfr₁, htabR.congr hvpI.w_pos fun a hlo hhi =>
        hmod₁.2 a (lt_of_lt_of_le hhi hvpR.clmul_le_frontier)
          fun ha => hdisj_cR_tri h0 a ha ⟨hlo, hhi⟩,
        hxR_rec.symm ▸ hxR_fit, hxR_rec.symm ▸ hxR_deg, hfit_degR, hdsR, hdcR⟩)
    hwf₁
  refine (hInv.frame_mono (by
    simp only [triScratchSet]
    exact (Set.union_comm _ _).le)).mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ?_
  have hf0_eq := routerSeed_congr_modifies hvpI.w_pos hmod₁
    (fun h1 => ⟨(hdt h1).2.1, (hdt h1).2.2.1, hdisj_sR_dt h1⟩)
    (fun h0 => ⟨(htri h0).1, hdisj_sR_tri h0⟩) hfr₁
    (z := ⟨(xR.val &&& (2 ^ p.idBits1 - 1)) + xR.val >>> p.idBits1 <<< p.idBits1,
      hxR_rec.symm ▸ xR.isLt⟩)
  dsimp only at hf0_eq hf0
  refine ⟨?_, hfr.trans hfr₁, hwf⟩
  rw [hr]
  dsimp only
  rw [hf0_eq, show (⟨(xR.val &&& (2 ^ p.idBits1 - 1)) + xR.val >>> p.idBits1 <<< p.idBits1,
      hxR_rec.symm ▸ xR.isLt⟩ : Fin U_R) = xR from Fin.ext hxR_rec,
    ← hf0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_rec]

private theorem setRouterBitOff_eval_congr {t_step U : ℕ} (rp : RouterEvalParams)
    {off₁ off₂ : ℕ} {z₁ z₂ : Fin U} {w : ℕ} {s₀ : Memory.State}
    (hoff : off₁ = off₂) (hz : z₁.val = z₂.val)
    (hvp₁ : rp.usesDoubleTab ≠ 1 → 2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step)
    (hvp₂ : rp.usesDoubleTab ≠ 1 → 2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step) :
    (if h1 : rp.usesDoubleTab = 1 then
      (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U rp.dt.outBits
        (extractDoubleTabSeed rp.dt.streamBase off₁ rp.dt.c rp.dt.d rp.dt.b rp.dt.outBits
          w s₀.mem).1
        (extractDoubleTabSeed rp.dt.streamBase off₁ rp.dt.c rp.dt.d rp.dt.b rp.dt.outBits
          w s₀.mem).2 z₁).val
    else
      (trinomialPolyHash t_step rp.tri.kDeg U rp.tri.sOut
        (extractTrinomialSeed rp.tri.streamBase off₁ rp.tri.cEff rp.tri.halfLimbs rp.tri.kDeg
          t_step w (hvp₁ h1) s₀.mem) z₁).val) =
    (if h1 : rp.usesDoubleTab = 1 then
      (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U rp.dt.outBits
        (extractDoubleTabSeed rp.dt.streamBase off₂ rp.dt.c rp.dt.d rp.dt.b rp.dt.outBits
          w s₀.mem).1
        (extractDoubleTabSeed rp.dt.streamBase off₂ rp.dt.c rp.dt.d rp.dt.b rp.dt.outBits
          w s₀.mem).2 z₂).val
    else
      (trinomialPolyHash t_step rp.tri.kDeg U rp.tri.sOut
        (extractTrinomialSeed rp.tri.streamBase off₂ rp.tri.cEff rp.tri.halfLimbs rp.tri.kDeg
          t_step w (hvp₂ h1) s₀.mem) z₂).val) := by
  subst hoff
  have hz' : z₁ = z₂ := Fin.ext hz
  subst hz'
  rfl

private theorem stepCoord_xor_lt {a f bits : ℕ} (hf : f < 2 ^ bits) :
    ((a &&& (2 ^ bits - 1)) ^^^ f) < 2 ^ bits :=
  Nat.xor_lt_two_pow
    ((Nat.and_two_pow_sub_one_eq_mod _ _).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) hf

private theorem stepCoord_inv_step
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {sp : StepCoordParams} {c : LevelCoordWord} {hxR_lt : c.id >>> sp.branchBitsM < U_R}
    {s₀ t₁ : Memory.State}
    (hprimR_rem : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < 2 ^ sp.remBitsM)
    (hdt : sp.routerTemplate.usesDoubleTab = 1 →
      let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      sp.routerTemplate.dt.w = w ∧
      sp.routerTemplate.dt.outBits = sp.branchBitsM ∧
      rOff + sp.routerTemplate.dt.c * sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b *
        sp.routerTemplate.dt.b +
        sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b * sp.routerTemplate.dt.outBits ≤
        totalBitsR ∧
      sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.dt.streamBase ≤ a ∧
          a < sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      TrinomialParamsValid w totalBitsR t_stepR
        { sp.routerTemplate.tri with seedBitOff := rOff } s₀ ∧
      sp.routerTemplate.tri.sOut = sp.branchBitsM ∧
      ClmulTabRep sp.routerTemplate.tri.clmulBase sp.routerTemplate.tri.bTri w s₀.mem ∧
      Fits w (c.id >>> sp.branchBitsM) ∧
      c.id >>> sp.branchBitsM < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR) ∧
      (∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.streamBase ≤ a ∧
          a < sp.routerTemplate.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.clmulBase ≤ a ∧
          a < sp.routerTemplate.tri.clmulBase +
            packedWords (2 ^ (2 * sp.routerTemplate.tri.bTri))
              (2 * sp.routerTemplate.tri.bTri) w))
    (f_r : ℕ)
    (hf_r : let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      let rp := setRouterBitOff sp.routerTemplate rOff
      let xR : Fin U_R := ⟨c.id >>> sp.branchBitsM, hxR_lt⟩
      f_r = if h1 : rp.usesDoubleTab = 1 then
          let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
            rp.dt.b rp.dt.outBits w s₀.mem
          (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 xR).val
        else
          let hvp := (htri h1).1
          let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
            rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
          (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ xR).val)
    (hvpI : let u_next := (c.node <<< sp.branchBitsM) +
        ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep sp.childIdTemplate.clmulBase sp.childIdTemplate.bTri w s₀.mem)
    (hprimR_lt : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < U_I)
    (hprimR_fit : Fits w ((c.id >>> sp.branchBitsM) >>> sp.idBitsSucc))
    (hprimR_deg : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hfr₁ : t₁.frontier = s₀.frontier)
    (hwf₁ : Memory.WellFormed w t₁)
    (hmod₁ : Memory.Modifies (routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
        triScratchSet w sp.childIdTemplate) s₀ t₁)
    (hdisj_sI : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
          triScratchSet w sp.childIdTemplate,
      ¬(sp.childIdTemplate.streamBase ≤ a ∧
        a < sp.childIdTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_cI : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
          triScratchSet w sp.childIdTemplate,
      ¬(sp.childIdTemplate.clmulBase ≤ a ∧
        a < sp.childIdTemplate.clmulBase +
          packedWords (2 ^ (2 * sp.childIdTemplate.bTri)) (2 * sp.childIdTemplate.bTri) w))
    (hdisj_sR_dt : sp.routerTemplate.usesDoubleTab = 1 →
      ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
            triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.dt.streamBase ≤ a ∧
          a < sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w))
    (hdisj_sR_tri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
            triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.streamBase ≤ a ∧
          a < sp.routerTemplate.tri.streamBase + packedWords totalBitsR 1 w))
    (hdisj_cR_tri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
            triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.clmulBase ≤ a ∧
          a < sp.routerTemplate.tri.clmulBase +
            packedWords (2 ^ (2 * sp.routerTemplate.tri.bTri))
              (2 * sp.routerTemplate.tri.bTri) w)) :
    let u_next := (c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
    let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
    let xR := c.id >>> sp.branchBitsM
    let primR := xR >>> sp.idBitsSucc
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let id_next := (xR &&& (2 ^ sp.idBitsSucc - 1)) ^^^
      (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id ⟨primR, hprimR_lt⟩).val
    Memory.FramedTriple w t₁
      (stepCoordInvGenProg (sp, ⟨u_next, id_next, (c.quot <<< sp.remBitsM) + primR⟩))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = c ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have hf_lt : f_r < 2 ^ sp.branchBitsM := by
    rw [hf_r]
    split_ifs with h1
    · exact (Fin.isLt _).trans_eq (congrArg (2 ^ ·) (hdt h1).2.1)
    · exact (Fin.isLt _).trans_eq (congrArg (2 ^ ·) (htri h1).2.1)
  obtain ⟨hu_mod, hu_div⟩ := pack_unpack_roundtrip (q := c.node) (stepCoord_xor_lt hf_lt)
  obtain ⟨hq_mod, hq_div⟩ := pack_unpack_roundtrip (q := c.quot) hprimR_rem
  set xR := c.id >>> sp.branchBitsM
  set primR := xR >>> sp.idBitsSucc
  set u_next := (c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
  have hθI := extractTrinomialSeed_congr
    (seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits)
    (hdeg := hvpI.two_mul_halfLimbs_mul_cEff) hvpI.w_pos hvpI.seed_end_le fun a hlo hhi =>
      hmod₁.2 a (lt_of_lt_of_le hhi hvpI.stream_le_frontier) fun ha => hdisj_sI a ha ⟨hlo, hhi⟩
  have hxR_rec := unpack_pack_roundtrip xR sp.idBitsSucc
  set f_id := (trinomialPolyHash t_stepI sp.childIdTemplate.kDeg U_I sp.childIdTemplate.sOut
    (extractTrinomialSeed sp.childIdTemplate.streamBase
      (sp.childBaseBitOff + u_next * sp.childNodeSeedBits) sp.childIdTemplate.cEff
      sp.childIdTemplate.halfLimbs sp.childIdTemplate.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff
      s₀.mem) ⟨primR, hprimR_lt⟩).val
  have hInv := stepCoordInvGenProg_framedTriple (U_R := U_R) (sp := sp)
    (c := ⟨u_next, (xR &&& (2 ^ sp.idBitsSucc - 1)) ^^^ f_id, (c.quot <<< sp.remBitsM) + primR⟩)
    (hrem_lt := hq_mod.symm ▸ hprimR_lt) (hvpI := hvpI.with_frontier hfr₁)
    (htabI := htabI.congr hvpI.w_pos fun a hlo hhi =>
      hmod₁.2 a (lt_of_lt_of_le hhi hvpI.clmul_le_frontier) fun ha => hdisj_cI a ha ⟨hlo, hhi⟩)
    (hq_mod.symm ▸ hprimR_fit) (hq_mod.symm ▸ hprimR_deg) hfit_degI (xR &&& (2 ^ sp.idBitsSucc - 1))
    (by simp only [f_id, hq_mod, hθI, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hq_mod.symm ▸ hxR_rec.symm ▸ hxR_lt)
    (fun h1 => by
      dsimp only
      rw [hu_div]
      exact ⟨(hdt h1).1, (hdt h1).2.2.1, hfr₁ ▸ (hdt h1).2.2.2.1, (hdt h1).2.2.2.2⟩)
    (fun h0 => by
      dsimp only
      rw [hu_div, hq_mod, hxR_rec]
      let ⟨hvpR, _, htabR, hxR_fit, hxR_deg, hfit_degR, hdsR, hdcR⟩ := htri h0
      exact ⟨hvpR.with_frontier hfr₁, htabR.congr hvpI.w_pos fun a hlo hhi =>
        hmod₁.2 a (lt_of_lt_of_le hhi hvpR.clmul_le_frontier)
          fun ha => hdisj_cR_tri h0 a ha ⟨hlo, hhi⟩,
        hxR_fit, hxR_deg, hfit_degR, hdsR, hdcR⟩)
    hwf₁
  refine (hInv.frame_mono (by rw [hu_div])).mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ?_
  have hf_eq := routerSeed_congr_modifies
    (rp := setRouterBitOff sp.routerTemplate
      (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits))
    hvpI.w_pos hmod₁ (fun h1 => ⟨(hdt h1).2.2.1, (hdt h1).2.2.2.1, hdisj_sR_dt h1⟩)
    (fun h0 => ⟨(htri h0).1, hdisj_sR_tri h0⟩) hfr₁ (z := ⟨xR, hxR_lt⟩)
  have hdegR := fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff
  dsimp only at hf_eq hf_r
  refine ⟨?_, hfr.trans hfr₁, hwf⟩
  rw [hr]
  dsimp only
  rw [setRouterBitOff_eval_congr sp.routerTemplate (z₂ := ⟨xR, hxR_lt⟩) (by rw [hu_div])
      (by
        dsimp only
        rw [hq_mod, hxR_rec]) hdegR hdegR,
    hf_eq, ← hf_r, hu_div, hq_div, hu_mod, hq_mod, hxR_rec, Nat.xor_assoc, Nat.xor_self,
    Nat.xor_zero, unpack_pack_roundtrip c.id sp.branchBitsM]

/-- Forward-then-inverse edge `m → m + 1 → m` round-trip correctness under explicit output
bit-width bounds (`f_r < 2 ^ sp.branchBitsM` and `primR < 2 ^ sp.remBitsM`). -/
theorem stepCoord_roundtrip_framedTriple
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {sp : StepCoordParams} {c : LevelCoordWord} {hxR_lt : c.id >>> sp.branchBitsM < U_R}
    {s₀ : Memory.State}
    (hprimR_rem : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < 2 ^ sp.remBitsM)
    (hdt : sp.routerTemplate.usesDoubleTab = 1 →
      let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      sp.routerTemplate.dt.w = w ∧
      sp.routerTemplate.dt.outBits = sp.branchBitsM ∧
      rOff + sp.routerTemplate.dt.c * sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b *
        sp.routerTemplate.dt.b +
        sp.routerTemplate.dt.d * 2 ^ sp.routerTemplate.dt.b * sp.routerTemplate.dt.outBits ≤
        totalBitsR ∧
      sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w ≤ s₀.frontier ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.dt.streamBase ≤ a ∧
          a < sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w))
    (htri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      TrinomialParamsValid w totalBitsR t_stepR
        { sp.routerTemplate.tri with seedBitOff := rOff } s₀ ∧
      sp.routerTemplate.tri.sOut = sp.branchBitsM ∧
      ClmulTabRep sp.routerTemplate.tri.clmulBase sp.routerTemplate.tri.bTri w s₀.mem ∧
      Fits w (c.id >>> sp.branchBitsM) ∧
      c.id >>> sp.branchBitsM < 2 ^ (2 * 3 ^ t_stepR) ∧ Fits w (2 * 3 ^ t_stepR) ∧
      (∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.streamBase ≤ a ∧
          a < sp.routerTemplate.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.clmulBase ≤ a ∧
          a < sp.routerTemplate.tri.clmulBase +
            packedWords (2 ^ (2 * sp.routerTemplate.tri.bTri))
              (2 * sp.routerTemplate.tri.bTri) w))
    (f_r : ℕ)
    (hf_r : let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      let rp := setRouterBitOff sp.routerTemplate rOff
      let xR : Fin U_R := ⟨c.id >>> sp.branchBitsM, hxR_lt⟩
      f_r = if h1 : rp.usesDoubleTab = 1 then
          let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
            rp.dt.b rp.dt.outBits w s₀.mem
          (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U_R rp.dt.outBits θ.1 θ.2 xR).val
        else
          let hvp := (htri h1).1
          let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
            rp.tri.halfLimbs rp.tri.kDeg t_stepR w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
          (trinomialPolyHash t_stepR rp.tri.kDeg U_R rp.tri.sOut θ xR).val)
    (hvpI : let u_next := (c.node <<< sp.branchBitsM) +
        ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep sp.childIdTemplate.clmulBase sp.childIdTemplate.bTri w s₀.mem)
    (hprimR_lt : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < U_I)
    (hprimR_fit : Fits w ((c.id >>> sp.branchBitsM) >>> sp.idBitsSucc))
    (hprimR_deg : (c.id >>> sp.branchBitsM) >>> sp.idBitsSucc < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)),
      ¬(sp.childIdTemplate.streamBase ≤ a ∧
        a < sp.childIdTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)),
      ¬(sp.childIdTemplate.clmulBase ≤ a ∧
        a < sp.childIdTemplate.clmulBase +
          packedWords (2 ^ (2 * sp.childIdTemplate.bTri)) (2 * sp.childIdTemplate.bTri) w))
    (hdisj_sI : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
          triScratchSet w sp.childIdTemplate,
      ¬(sp.childIdTemplate.streamBase ≤ a ∧
        a < sp.childIdTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_cI : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
          triScratchSet w sp.childIdTemplate,
      ¬(sp.childIdTemplate.clmulBase ≤ a ∧
        a < sp.childIdTemplate.clmulBase +
          packedWords (2 ^ (2 * sp.childIdTemplate.bTri)) (2 * sp.childIdTemplate.bTri) w))
    (hdisj_sR_dt : sp.routerTemplate.usesDoubleTab = 1 →
      ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
            triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.dt.streamBase ≤ a ∧
          a < sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w))
    (hdisj_sR_tri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
            triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.streamBase ≤ a ∧
          a < sp.routerTemplate.tri.streamBase + packedWords totalBitsR 1 w))
    (hdisj_cR_tri : sp.routerTemplate.usesDoubleTab ≠ 1 →
      ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
          (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) ∪
            triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.clmulBase ≤ a ∧
          a < sp.routerTemplate.tri.clmulBase +
            packedWords (2 ^ (2 * sp.routerTemplate.tri.bTri))
              (2 * sp.routerTemplate.tri.bTri) w)) :
    let u_next := (c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
    let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
    Memory.FramedTriple w s₀
      (do
        let c' ← stepCoordFwdGenProg (sp, c)
        stepCoordInvGenProg (sp, c'))
      (routerRoundCost rp + trinomialEvalCost tp_id.halfLimbs tp_id.kDeg +
        (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp))
      (routerScratchSet w rp ∪ triScratchSet w tp_id)
      fun r t => r = c ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have hF := stepCoordFwdGenProg_framedTriple (sp := sp) (c := c) (hxR_lt := hxR_lt)
    (fun h1 => ⟨(hdt h1).1, (hdt h1).2.2.1, (hdt h1).2.2.2.1⟩)
    (fun h0 => ⟨(htri h0).1, (htri h0).2.2.1, (htri h0).2.2.2.1,
      (htri h0).2.2.2.2.1, (htri h0).2.2.2.2.2.1⟩)
    f_r hf_r hvpI htabI hprimR_lt hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
  obtain ⟨c₁, t₁, hc₁_res, hc₁_st, -, hmod₁, ⟨hc₁, hfr₁, hwf₁⟩⟩ := hF.exists_eq
  refine hF.seq subset_rfl ?_
  rw [hc₁_res, hc₁_st, hc₁]
  exact (stepCoord_inv_step hprimR_rem hdt htri f_r hf_r hvpI htabI hprimR_lt hprimR_fit
    hprimR_deg hfit_degI hfr₁ hwf₁ (by simpa only [triScratchSet] using hmod₁) hdisj_sI
    hdisj_cI hdisj_sR_dt hdisj_sR_tri hdisj_cR_tri).frame_mono (by
      simp only [triScratchSet]
      exact (Set.union_comm _ _).le)

/-! ## Section 5: Refinement of `TreeRouting.lean` coordinate equivalences -/

/-- Concrete Word-RAM layout realizing `P.routerRound ℓ (extractRouterSeed ...)` at `rp`. -/
structure RouterLevelLayout (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w totalBits : ℕ)
    (rp : RouterEvalParams) (s : Memory.State) : Prop where
  uses_iff : rp.usesDoubleTab = 1 ↔ P.usesDoubleTabRouter ℓ
  dt_spec : P.usesDoubleTabRouter ℓ →
    rp.dt = ⟨w, streamBase, bitOff, FeistelPerm.childRouterChars P.epsInv,
      2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * FeistelPerm.childRouterChars P.epsInv,
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ), P.branchBits ℓ⟩ ∧
    bitOff + P.routerSeedBits ℓ ≤ totalBits ∧
    streamBase + packedWords totalBits 1 w ≤ s.frontier
  tri_spec : ¬P.usesDoubleTabRouter ℓ →
    TrinomialParamsValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
      rp.tri s ∧
    ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s.mem ∧
    rp.tri.streamBase = streamBase ∧ rp.tri.seedBitOff = bitOff ∧
    rp.tri.cEff = ClmulTabProg.effChunkBits n_clmul
      (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ∧
    rp.tri.halfLimbs = effHalfLimbs n_clmul
      (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ∧
    rp.tri.kDeg = 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) ∧
    rp.tri.sOut = P.branchBits ℓ

/-- Concrete Word-RAM layout realizing `FeistelPerm.idCompressorRound` on `extractIdSeed` at
`tp`. -/
structure IdLevelLayout (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w totalBits : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop where
  vp : TrinomialParamsValid w totalBits (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) tp s
  tab : ClmulTabRep tp.clmulBase tp.bTri w s.mem
  stream_eq : tp.streamBase = streamBase
  off_eq : tp.seedBitOff = bitOff
  cEff_eq : tp.cEff = ClmulTabProg.effChunkBits n_clmul
    (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))
  half_eq : tp.halfLimbs = effHalfLimbs n_clmul
    (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))
  kDeg_eq : tp.kDeg = 2
  sOut_eq : tp.sOut = P.idBits ℓ

private theorem routerRound_eq_extractRouterSeed {P : TreeSchedule}
    {ℓ streamBase bitOff n_clmul w totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s)
    (hdt : rp.usesDoubleTab = 1 →
      rp.dt.w = w ∧
      rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
        rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBits ∧
      rp.dt.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htri : rp.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
        rp.tri s ∧
      ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s.mem ∧ Fits w (0 : ℕ) ∧
      (0 : ℕ) < 2 ^ (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ∧
      Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)))
    (z : Fin (P.routerRightUniv ℓ)) :
    (P.routerRound ℓ (extractRouterSeed P ℓ streamBase bitOff n_clmul w s.mem) z).val =
      if h1 : rp.usesDoubleTab = 1 then
        let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
          rp.dt.b rp.dt.outBits w s.mem
        (doubleTabHash rp.dt.c rp.dt.d rp.dt.b (P.routerRightUniv ℓ)
          rp.dt.outBits θ.1 θ.2 z).val
      else
        let hvp := (htri h1).1
        let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
          rp.tri.halfLimbs rp.tri.kDeg (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) w
          hvp.two_mul_halfLimbs_mul_cEff s.mem
        (trinomialPolyHash (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) rp.tri.kDeg
          (P.routerRightUniv ℓ) rp.tri.sOut θ z).val := by
  unfold extractRouterSeed
  split_ifs with h1 h2 h3
  · rw [TreeSchedule.routerRound_doubleTab, FeistelPerm.childRouterRound_apply,
      (hlay.dt_spec h1).1]
  · exact absurd (hlay.uses_iff.mpr h1) h2
  · exact absurd (hlay.uses_iff.mp h3) h1
  · obtain ⟨_, -, hs, ho, hc, hh, hk, hsOut⟩ := hlay.tri_spec h1
    dsimp only
    have hrt : ∀ seed : P.SmallRouterSeed ℓ, (P.routerRound ℓ (.trinomial h1 seed) z).val =
        (trinomialPolyHash (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
          (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ))
          (P.routerRightUniv ℓ) (P.branchBits ℓ) seed z).val := fun seed =>
      congrArg Fin.val (TreeSchedule.routerRound_trinomial P ℓ h1 seed z)
    dsimp only [TreeSchedule.SmallRouterSeed, trinomialDeg] at hrt
    rw [hrt]
    rcases rp with ⟨u, dt, ⟨w', sb, sbo, cb, bt, scb, ce, hl, kd, so⟩⟩
    dsimp only at hs ho hc hh hk hsOut
    subst hs ho hc hh hk hsOut
    rfl

private theorem idCompressor_eq_extractIdSeed {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : IdLevelLayout P ℓ streamBase bitOff n_clmul w totalBits tp s)
    (xL : Fin (2 ^ P.idBits ℓ)) (z : Fin (P.idCompRightUniv ℓ)) :
    (FeistelPerm.idCompressorPerm (P.idBits ℓ) (P.idCompRightUniv ℓ)
        (extractIdSeed P ℓ streamBase bitOff n_clmul w s.mem) (xL, z)).1.val =
      xL.val ^^^ (trinomialPolyHash (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) tp.kDeg
        (P.idCompRightUniv ℓ) tp.sOut
        (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
          (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) w hlay.vp.two_mul_halfLimbs_mul_cEff
          s.mem) z).val := by
  obtain ⟨vp, -, hs, ho, hc, hh, hk, hsOut⟩ := hlay
  rw [FeistelPerm.idCompressorPerm_apply]
  dsimp only [FeistelPerm.feistelPair]
  rw [FeistelPerm.val_feistelHead, FeistelPerm.idCompressorRound_apply]
  rcases tp with ⟨w', sb, sbo, cb, bt, scb, ce, hl, kd, so⟩
  dsimp only at hs ho hc hh hk hsOut
  subst hs ho hc hh hk hsOut
  rfl

private theorem routerLevelLayout_hdt {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s)
    (h1 : rp.usesDoubleTab = 1) :
    rp.dt.w = w ∧
    rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
      rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBits ∧
    rp.dt.streamBase + packedWords totalBits 1 w ≤ s.frontier := by
  obtain ⟨hdt_eq, hbd, hfr⟩ := hlay.dt_spec (hlay.uses_iff.mp h1)
  have hbits : P.routerSeedBits ℓ = rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
      rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits := by
    dsimp only [TreeSchedule.routerSeedBits]
    rw [ite_eq_left (show FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ from
      hlay.uses_iff.mp h1), FeistelPerm.childRouterSeedBits_eq, hdt_eq]
    ring
  rw [hdt_eq] at hbits ⊢
  dsimp only at hbits ⊢
  exact ⟨rfl, by omega, hfr⟩

private theorem primZeroOne_fwd_coords {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off lvl1Off lvl1Bits n_clmul w : ℕ} {mem : ℕ → ℕ}
    (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w mem)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node =
        extractNodeSeed P 1 streamBase (lvl1Off + c.node.val * lvl1Bits) n_clmul w mem) :
    let p1 := seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))
    let c := seeds.primOneToCoordOneEquiv p1
    let f0 := (P.routerRound 0 (extractRouterSeed P 0 streamBase lvl0Off n_clmul w mem) xR).val
    let idS1 := extractIdSeed P 1 streamBase (lvl1Off + c.node.val * lvl1Bits) n_clmul w mem
    c.node.val = xL.val ^^^ f0 ∧
    p1.2.1.val = xR.val &&& (2 ^ P.idBits 1 - 1) ∧
    p1.2.2.val = xR.val >>> P.idBits 1 ∧
    c.id.val = p1.2.1.val ^^^ (FeistelPerm.idCompressorRound (P.idBits 1) (P.idCompRightUniv 1)
      idS1 p1.2.2).val ∧
    c.quot.val = xR.val >>> P.idBits 1 := by
  intro p1 c f0 idS1
  have hu1 : c.node.val = xL.val ^^^ f0 := by
    have hfst := congrArg (fun q => q.1.val)
      (TreeSchedule.SeedAssignment.primOneToCoordOneEquiv_apply seeds p1)
    change c.node.val = p1.1.val at hfst
    rw [hfst, TreeSchedule.SeedAssignment.primZeroToOneEquiv_fst, h0_seed]
    dsimp only [extractNodeSeed, TreeSchedule.routerSeedOfNodeSeed]
    rw [P.val_childNodeEquiv, Fin.val_mk, Nat.zero_shiftLeft, Nat.zero_add,
      FeistelPerm.val_feistelHead]
  have hsnd := TreeSchedule.SeedAssignment.primZeroToOneEquiv_snd seeds
    (⟨0, P.numNodes_pos 0⟩, (xL, xR))
  dsimp only at hsnd
  have hp1_1 : p1.2.1.val = xR.val &&& (2 ^ P.idBits 1 - 1) := by
    dsimp only [p1]
    rw [hsnd]
    refine (FeistelPerm.val_mixedDomainEquiv_fst _ _ _).trans ?_
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyLow,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp1_2 : p1.2.2.val = xR.val >>> P.idBits 1 := by
    dsimp only [p1]
    rw [hsnd]
    refine (FeistelPerm.val_mixedDomainEquiv_snd _ _ _).trans ?_
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyQuotient,
      Nat.shiftRight_eq_div_pow]
  have ha := TreeSchedule.SeedAssignment.primOneToCoordOneEquiv_apply seeds p1
  have hid : c.id.val = p1.2.1.val ^^^ (FeistelPerm.idCompressorRound (P.idBits 1)
      (P.idCompRightUniv 1) idS1 p1.2.2).val := by
    have h := congrArg (fun q => q.2.1.val) ha
    change c.id.val = (FeistelPerm.feistelPair _ p1.2).1.val at h
    have hnode : c.node = p1.1 := congrArg (fun q => q.1) ha
    dsimp only [FeistelPerm.feistelPair] at h
    rw [h, FeistelPerm.val_feistelHead, ← hnode, h1_seed]
    dsimp only [extractNodeSeed, TreeSchedule.idSeedOfNodeSeed]
    rw [dite_eq_left (Nat.lt_of_lt_of_le Nat.one_lt_two P.two_le_depth)]
    rfl
  have hquot : c.quot.val = xR.val >>> P.idBits 1 := by
    have h := congrArg (fun q => q.2.2.val) ha
    change c.quot.val = p1.2.2.val at h
    rw [h, hp1_2]
  exact ⟨hu1, hp1_1, hp1_2, hid, hquot⟩

/-- `primZeroToCoordOneGenProg` refines `primZeroToOneEquiv.trans primOneToCoordOneEquiv` on
seeds extracted via `extractNodeSeed`. -/
theorem primZeroToCoordOneGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsR totalBitsI : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : Fits w xR.val)
    (hfit_degR : Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv 0) (P.branchBits 0)))
    (hbits1 : p.idBits1 = P.idBits 1)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node =
        extractNodeSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (hprimR_fit : Fits w (xR.val >>> p.idBits1))
    (hfit_degI : Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv 1) (P.idBits 1)))
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w p.topRouter,
      ¬(p.idTriTemplate.streamBase ≤ a ∧
        a < p.idTriTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w p.topRouter,
      ¬(p.idTriTemplate.clmulBase ≤ a ∧
        a < p.idTriTemplate.clmulBase +
          packedWords (2 ^ (2 * p.idTriTemplate.bTri)) (2 * p.idTriTemplate.bTri) w)) :
    let c := seeds.primOneToCoordOneEquiv
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL.val, xR.val)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = ⟨c.node.val, c.id.val, c.quot.val⟩ ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set c := seeds.primOneToCoordOneEquiv
    (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
  obtain ⟨hu1_eq, hp1_1, hp1_2, hid1_eq, hquot_eq⟩ :=
    primZeroOne_fwd_coords seeds xL xR h0_seed h1_seed
  have htriR : p.topRouter.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR
        (trinomialStep (P.routerRightUniv 0) (P.branchBits 0)) p.topRouter.tri s₀ ∧
      ClmulTabRep p.topRouter.tri.clmulBase p.topRouter.tri.bTri w s₀.mem ∧ Fits w xR.val ∧
      xR.val < 2 ^ (2 * 3 ^ trinomialStep (P.routerRightUniv 0) (P.branchBits 0)) ∧
      Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv 0) (P.branchBits 0)) := fun h0' =>
    ⟨(hR_lay.tri_spec (fun h => h0' (hR_lay.uses_iff.mpr h))).1,
      (hR_lay.tri_spec (fun h => h0' (hR_lay.uses_iff.mpr h))).2.1, hxR_fit,
      xR.isLt.trans_le (le_two_pow_trinomialDeg _ _), hfit_degR⟩
  have hf0 : (P.routerRound 0 (extractRouterSeed P 0 streamBase lvl0Off n_clmul w s₀.mem) xR).val =
      if h1 : p.topRouter.usesDoubleTab = 1 then _ else _ :=
    routerRound_eq_extractRouterSeed hR_lay (routerLevelLayout_hdt hR_lay)
      (fun h0' => let ⟨a, b, _, _, e⟩ := htriR h0'
        ⟨a, b, Nat.two_pow_pos w, Nat.two_pow_pos _, e⟩) xR
  have hprimR_lt : xR.val >>> p.idBits1 < P.idCompRightUniv 1 := by
    rw [hbits1, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (xR.isLt.trans_eq (by
      dsimp only [TreeSchedule.routerRightUniv, TreeSchedule.idCompRightUniv]
      simp only [↓reduceIte, Nat.le_refl]))
  have hid_eq := idCompressor_eq_extractIdSeed hI_lay
    (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))).2.1
    ⟨xR.val >>> p.idBits1, hprimR_lt⟩
  rw [FeistelPerm.idCompressorPerm_apply] at hid_eq
  dsimp only [FeistelPerm.feistelPair] at hid_eq
  rw [FeistelPerm.val_feistelHead] at hid_eq
  have hft := primZeroToCoordOneGenProg_framedTriple (xL := xL.val) (xR := xR) (p := p)
    (routerLevelLayout_hdt hR_lay) htriR _ hf0
    (by
      rw [← hu1_eq]
      exact hI_lay.vp)
    hI_lay.tab hprimR_lt hprimR_fit (hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _)) hfit_degI
    hwf₀ hdisj_stream hdisj_clmul
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hxR_low : xR.val &&& (2 ^ p.idBits1 - 1) =
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))).2.1.val := by
    rw [hbits1, hp1_1]
  have hp1_fin : (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))).2.2 =
      ⟨xR.val >>> p.idBits1, hprimR_lt⟩ :=
    Fin.ext (hp1_2.trans (congrArg (xR.val >>> ·) hbits1.symm))
  rw [hr, LevelCoordWord.mk.injEq]
  refine ⟨hu1_eq.symm, ?_, ?_⟩
  · have hθ := congrArg (fun u => extractTrinomialSeed p.idTriTemplate.streamBase
        (p.lvl1BaseBitOff + u * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
        p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg
        (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) w
        hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) hu1_eq.symm
    have htri_eq := congrArg (fun θ => (trinomialPolyHash
        (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) p.idTriTemplate.kDeg
        (P.idCompRightUniv 1) p.idTriTemplate.sOut θ ⟨xR.val >>> p.idBits1, hprimR_lt⟩).val) hθ
    rw [htri_eq, hxR_low, ← hid_eq, ← hp1_fin, ← hid1_eq]
  · dsimp only
    rw [hbits1, ← hquot_eq]

/-- `coordOneToPrimZeroGenProg` refines `(primZeroToOneEquiv.trans primOneToCoordOneEquiv).symm`
on seeds extracted via `extractNodeSeed`. -/
theorem coordOneToPrimZeroGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsI totalBitsR : ℕ} {p : PrimZeroOneParams}
    {c : P.LevelCoord 1} {s₀ : Memory.State}
    (hbits1 : p.idBits1 = P.idBits 1)
    (h1_seed : seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node =
      extractNodeSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w s₀.mem)
    (hI_lay : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (hq_fit : Fits w c.quot.val)
    (hfit_degI : Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv 1) (P.idBits 1)))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : let (_, _, xR0) :=
        (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
      Fits w xR0.val)
    (hfit_degR : Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv 0) (P.branchBits 0)))
    (hdt_disj : p.topRouter.usesDoubleTab = 1 →
      ∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.dt.streamBase ≤ a ∧
          a < p.topRouter.dt.streamBase + packedWords totalBitsR 1 w))
    (htri_disj : p.topRouter.usesDoubleTab ≠ 1 →
      (∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.streamBase ≤ a ∧
          a < p.topRouter.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w p.idTriTemplate,
        ¬(p.topRouter.tri.clmulBase ≤ a ∧
          a < p.topRouter.tri.clmulBase +
            packedWords (2 ^ (2 * p.topRouter.tri.bTri)) (2 * p.topRouter.tri.bTri) w))
    (hwf₀ : Memory.WellFormed w s₀) :
    let (_, xL0, xR0) := (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀
      (coordOneToPrimZeroGenProg (p, ⟨c.node.val, c.id.val, c.quot.val⟩))
      (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      fun r t => r = (xL0.val, xR0.val) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set p0 := (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
  change Fits w p0.2.2.val at hxR_fit
  change Memory.FramedTriple w s₀ _ _ _ fun r t =>
    r = (p0.2.1.val, p0.2.2.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t
  have hfwd : seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0) = c :=
    (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).apply_symm_apply c
  have hc_sub : (⟨0, P.numNodes_pos 0⟩, (p0.2.1, p0.2.2)) = p0 :=
    Prod.ext (Subsingleton.elim _ _).symm rfl
  obtain ⟨hc_node, hp1_1, hp1_2, hid_eq, hq_eq⟩ := primZeroOne_fwd_coords seeds p0.2.1 p0.2.2
    h0_seed (hc_sub.symm ▸ hfwd ▸ h1_seed)
  rw [hc_sub] at hc_node hp1_1 hp1_2 hid_eq hq_eq
  change (seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0)).node.val = _ at hc_node
  change (seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0)).id.val = _ at hid_eq
  change (seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0)).quot.val = _ at hq_eq
  rw [hfwd] at hc_node hid_eq hq_eq
  have hid_comp := idCompressor_eq_extractIdSeed hI_lay
    (seeds.primZeroToOneEquiv p0).2.1 (seeds.primZeroToOneEquiv p0).2.2
  simp only [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
    FeistelPerm.val_feistelHead] at hid_comp
  have hq_fin : (⟨c.quot.val, c.quot.isLt⟩ : Fin (P.idCompRightUniv 1)) =
      (seeds.primZeroToOneEquiv p0).2.2 := Fin.ext (hq_eq.trans hp1_2.symm)
  have hprimL_eq : (seeds.primZeroToOneEquiv p0).2.1.val = c.id.val ^^^
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) p.idTriTemplate.kDeg
        (P.idCompRightUniv 1) p.idTriTemplate.sOut
        (extractTrinomialSeed p.idTriTemplate.streamBase
          (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
          p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg
          (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) w
          hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) ⟨c.quot.val, c.quot.isLt⟩).val := by
    rw [hid_eq, hq_fin]
    rw [hid_comp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hxR_eq : (seeds.primZeroToOneEquiv p0).2.1.val + (c.quot.val <<< p.idBits1) =
      p0.2.2.val := by
    rw [hp1_1, hq_eq, hbits1]
    exact unpack_pack_roundtrip p0.2.2.val (P.idBits 1)
  have hft := coordOneToPrimZeroGenProg_framedTriple (p := p)
    (c := ⟨c.node.val, c.id.val, c.quot.val⟩) (hq := c.quot.isLt) hI_lay.vp hI_lay.tab hq_fit
    (c.quot.isLt.trans_le (le_two_pow_trinomialDeg _ _)) hfit_degI _ hprimL_eq
    (hxR_eq.symm ▸ p0.2.2.isLt)
    (fun h1 => let ⟨a, b, d⟩ := routerLevelLayout_hdt hR_lay h1
      ⟨a, b, d, hdt_disj h1⟩)
    (fun h0' => let h1' : ¬P.usesDoubleTabRouter 0 := fun h => h0' (hR_lay.uses_iff.mpr h)
      ⟨(hR_lay.tri_spec h1').1, (hR_lay.tri_spec h1').2.1, hxR_eq.symm ▸ hxR_fit,
        (by
          rw [hxR_eq]
          exact p0.2.2.isLt.trans_le (le_two_pow_trinomialDeg _ _)),
        hfit_degR, (htri_disj h0').1, (htri_disj h0').2⟩)
    hwf₀
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hr0 := routerRound_eq_extractRouterSeed hR_lay (routerLevelLayout_hdt hR_lay)
    (fun h0' => let h1' : ¬P.usesDoubleTabRouter 0 := fun h => h0' (hR_lay.uses_iff.mpr h)
      ⟨(hR_lay.tri_spec h1').1, (hR_lay.tri_spec h1').2.1, Nat.two_pow_pos w,
        Nat.two_pow_pos _, hfit_degR⟩) p0.2.2
  dsimp only at hr0
  rw [hr]
  dsimp only
  rw [show (⟨(seeds.primZeroToOneEquiv p0).2.1.val + c.quot.val <<< p.idBits1,
      hxR_eq.symm ▸ p0.2.2.isLt⟩ : Fin (P.routerRightUniv 0)) = p0.2.2 from Fin.ext hxR_eq,
    ← hr0, hc_node, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_eq]

private theorem stepCoord_xR_lt {P : TreeSchedule} {m : ℕ} (h1 : 1 ≤ m) (hm : m < P.depth)
    (c : P.LevelCoord m) :
    c.id.val >>> P.branchBits m < P.routerRightUniv m := by
  have hstep := P.idBits_step_le m h1 hm
  dsimp only [TreeSchedule.routerRightUniv]
  rw [ite_eq_right (by omega), Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul (c.id.isLt.trans_eq ?_)
  rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]

private theorem stepCoord_primR_lt {P : TreeSchedule} {m : ℕ} (h1 : 1 ≤ m) (hm : m < P.depth)
    (c : P.LevelCoord m) :
    (c.id.val >>> P.branchBits m) >>> P.idBits (m + 1) < P.idCompRightUniv (m + 1) := by
  have hstep := P.idBits_step_le m h1 hm
  have hxR := stepCoord_xR_lt h1 hm c
  dsimp only [TreeSchedule.idCompRightUniv, TreeSchedule.remBits]
  rw [ite_eq_right (by omega), Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul (hxR.trans_eq ?_)
  dsimp only [TreeSchedule.routerRightUniv]
  rw [ite_eq_right (by omega), ← Nat.pow_add, show m + 1 - 1 = m from by omega,
    Nat.add_sub_cancel' (by omega)]

private theorem stepCoord_fwd_coords {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth) {streamBase baseM bitsM baseS bitsS n_clmul w : ℕ}
    {mem : ℕ → ℕ} (c : P.LevelCoord m)
    (hm_seed : seeds.seed m hm.le c.node =
      extractNodeSeed P m streamBase (baseM + c.node.val * bitsM) n_clmul w mem)
    (hm1_seed : let c' := seeds.stepCoordEquiv h1 hm c
      seeds.seed (m + 1) hm c'.node =
        extractNodeSeed P (m + 1) streamBase (baseS + c'.node.val * bitsS) n_clmul w mem) :
    let c' := seeds.stepCoordEquiv h1 hm c
    let xR_val := c.id.val >>> P.branchBits m
    let primR_val := xR_val >>> P.idBits (m + 1)
    let rSeed := extractRouterSeed P m streamBase (baseM + c.node.val * bitsM +
      FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)) n_clmul w mem
    let idSeed := extractIdSeed P (m + 1) streamBase (baseS + c'.node.val * bitsS) n_clmul w mem
    c'.node.val = (c.node.val <<< P.branchBits m) +
      ((c.id.val &&& (2 ^ P.branchBits m - 1)) ^^^
        (P.routerRound m rSeed ⟨xR_val, stepCoord_xR_lt h1 hm c⟩).val) ∧
    c'.id.val = (xR_val &&& (2 ^ P.idBits (m + 1) - 1)) ^^^
      (FeistelPerm.idCompressorRound (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
        idSeed ⟨primR_val, stepCoord_primR_lt h1 hm c⟩).val ∧
    c'.quot.val = (c.quot.val <<< P.remBits m) + primR_val := by
  intro c' xR_val primR_val rSeed idSeed
  have hstep := P.idBits_step_le m h1 hm
  have hsL : P.branchBits m ≤ P.idBits m := by omega
  have hRight : 2 ^ (P.idBits m - P.branchBits m) = P.routerRightUniv m := by
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (by omega)]
  rcases (⟨m - 1, by omega⟩ : ∃ k, m = k + 1) with ⟨k, rfl⟩
  have hr_seed : P.routerSeedOfNodeSeed hm (seeds.seed (k + 1) hm.le c.node) = rSeed := by
    rw [hm_seed]
    dsimp only [extractNodeSeed]
    rw [dite_eq_left hm]
    rfl
  have hap :=
    seeds.primSuccToIdRemEquiv_apply h1 hm (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id))
  dsimp only at hap
  have hn_eq : c'.node = (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)).1 := by
    dsimp only [c', TreeSchedule.LevelCoord.node]
    rw [TreeSchedule.SeedAssignment.stepCoordEquiv_apply]
    exact hap.1
  have hu : c'.node.val = (c.node.val <<< P.branchBits (k + 1)) +
      ((c.id.val &&& (2 ^ P.branchBits (k + 1) - 1)) ^^^
        (P.routerRound (k + 1) rSeed ⟨xR_val, stepCoord_xR_lt h1 hm c⟩).val) := by
    rw [hn_eq, seeds.routeIdToPrimEquiv_fst h1 hm hsL hRight (c.node, c.id), hr_seed,
      P.val_childNodeEquiv, FeistelPerm.val_feistelHead]
    congr 2
    · simp [FeistelPerm.bitDomainEquiv, FeistelQuotient.keyLow, Nat.and_two_pow_sub_one_eq_mod]
    · congr 2
      ext
      simp [xR_val, FeistelPerm.bitDomainEquiv, FeistelQuotient.keyQuotient,
        Nat.shiftRight_eq_div_pow]
  have hsplit := seeds.routeIdToPrimEquiv_snd h1 hm (c.node, c.id)
  dsimp only at hsplit
  have hid : c'.id.val = (xR_val &&& (2 ^ P.idBits (k + 2) - 1)) ^^^
      (FeistelPerm.idCompressorRound (P.idBits (k + 2)) (P.idCompRightUniv (k + 2))
        idSeed ⟨primR_val, stepCoord_primR_lt h1 hm c⟩).val := by
    dsimp only [c', TreeSchedule.LevelCoord.id]
    rw [TreeSchedule.SeedAssignment.stepCoordEquiv_apply]
    have hm1' : P.idSeedOfNodeSeed (seeds.seed (k + 2) hm c'.node) = idSeed := by
      rw [hm1_seed]
      dsimp only [extractNodeSeed, TreeSchedule.idSeedOfNodeSeed]
      by_cases hlt : k + 1 + 1 < P.depth
      · rw [dite_eq_left hlt]
        rfl
      · rw [dite_eq_right hlt]
        rfl
    rw [hap.2.1]
    simp only [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
      FeistelPerm.val_feistelHead]
    rw [← hn_eq, hm1',
      show (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)).2.1.val =
        xR_val &&& (2 ^ P.idBits (k + 2) - 1) from hsplit.1,
      show (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)).2.2 =
        ⟨primR_val, stepCoord_primR_lt h1 hm c⟩ from Fin.ext hsplit.2]
  have hq : c'.quot.val = (c.quot.val <<< P.remBits (k + 1)) + primR_val := by
    dsimp only [c', TreeSchedule.LevelCoord.quot]
    rw [TreeSchedule.SeedAssignment.stepCoordEquiv_apply]
    change (TreeSchedule.SeedAssignment.quotMergeEquiv h1
      (c.quot, (seeds.primSuccToIdRemEquiv h1 hm _).2.2)).val = _
    rw [TreeSchedule.SeedAssignment.val_quotMergeEquiv, hap.2.2, hsplit.2]
  exact ⟨hu, hid, hq⟩

/-- `stepCoordFwdGenProg` refines `TreeSchedule.SeedAssignment.stepCoordEquiv` on seeds extracted
via `extractNodeSeed`. -/
theorem stepCoordFwdGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth)
    {streamBase n_clmul w totalBitsR totalBitsI : ℕ} {sp : StepCoordParams}
    {c : P.LevelCoord m} {s₀ : Memory.State}
    (hbm : sp.branchBitsM = P.branchBits m) (his : sp.idBitsSucc = P.idBits (m + 1))
    (hrm : sp.remBitsM = P.remBits m)
    (hpis : sp.parentIdSeedBits =
      FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m))
    (hm_seed : seeds.seed m hm.le c.node =
      extractNodeSeed P m streamBase (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits)
        n_clmul w s₀.mem)
    (hR_lay : let rOff := sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits +
        sp.parentIdSeedBits
      RouterLevelLayout P m streamBase rOff n_clmul w totalBitsR
        (setRouterBitOff sp.routerTemplate rOff) s₀)
    (hxR_fit : Fits w (c.id.val >>> sp.branchBitsM))
    (hfit_degR : Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv m) (P.branchBits m)))
    (hm1_seed : let c' := seeds.stepCoordEquiv h1 hm c
      seeds.seed (m + 1) hm c'.node =
        extractNodeSeed P (m + 1) streamBase
          (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) n_clmul w s₀.mem)
    (hI_lay : let c' := seeds.stepCoordEquiv h1 hm c
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits }
      IdLevelLayout P (m + 1) streamBase
        (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) n_clmul w totalBitsI tp_id s₀)
    (hprimR_fit : Fits w ((c.id.val >>> sp.branchBitsM) >>> sp.idBitsSucc))
    (hfit_degI : Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1))))
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits)),
      ¬(sp.childIdTemplate.streamBase ≤ a ∧
        a < sp.childIdTemplate.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w (setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits)),
      ¬(sp.childIdTemplate.clmulBase ≤ a ∧
        a < sp.childIdTemplate.clmulBase +
          packedWords (2 ^ (2 * sp.childIdTemplate.bTri)) (2 * sp.childIdTemplate.bTri) w)) :
    let c' := seeds.stepCoordEquiv h1 hm c
    let rOff := sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits }
    Memory.FramedTriple w s₀
      (stepCoordFwdGenProg (sp, ⟨c.node.val, c.id.val, c.quot.val⟩))
      (routerRoundCost rp + trinomialEvalCost tp_id.halfLimbs tp_id.kDeg)
      (routerScratchSet w rp ∪ triScratchSet w tp_id)
      fun r t => r = ⟨c'.node.val, c'.id.val, c'.quot.val⟩ ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set c' := seeds.stepCoordEquiv h1 hm c
  obtain ⟨hu_eq, hid_eq, hq_eq⟩ := stepCoord_fwd_coords seeds h1 hm c hm_seed hm1_seed
  have hxR_lt : c.id.val >>> sp.branchBitsM < P.routerRightUniv m :=
    hbm ▸ stepCoord_xR_lt h1 hm c
  have hprimR_lt : (c.id.val >>> P.branchBits m) >>> P.idBits (m + 1) <
      P.idCompRightUniv (m + 1) := stepCoord_primR_lt h1 hm c
  have hf_r_eq := routerRound_eq_extractRouterSeed hR_lay (routerLevelLayout_hdt hR_lay)
    (fun h0' => let h1' : ¬P.usesDoubleTabRouter m := fun h => h0' (hR_lay.uses_iff.mpr h)
      ⟨(hR_lay.tri_spec h1').1, (hR_lay.tri_spec h1').2.1, Nat.two_pow_pos w,
        Nat.two_pow_pos _, hfit_degR⟩)
    ⟨c.id.val >>> sp.branchBitsM, hxR_lt⟩
  have hid_comp := idCompressor_eq_extractIdSeed hI_lay
    ⟨(c.id.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1),
      (Nat.and_two_pow_sub_one_eq_mod _ _).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ⟨(c.id.val >>> P.branchBits m) >>> P.idBits (m + 1), hprimR_lt⟩
  simp only [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
    FeistelPerm.val_feistelHead] at hid_comp
  have hu_eq' : c.node.val <<< sp.branchBitsM +
      ((c.id.val &&& (2 ^ sp.branchBitsM - 1)) ^^^
        (P.routerRound m (extractRouterSeed P m streamBase
          (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits)
          n_clmul w s₀.mem) ⟨c.id.val >>> sp.branchBitsM, hxR_lt⟩).val) = c'.node.val := by
    simp only [hbm, hpis]
    exact hu_eq.symm
  have hft := stepCoordFwdGenProg_framedTriple (sp := sp)
    (c := ⟨c.node.val, c.id.val, c.quot.val⟩) (hxR_lt := hxR_lt)
    (routerLevelLayout_hdt hR_lay)
    (fun h0' => let h1' : ¬P.usesDoubleTabRouter m := fun h => h0' (hR_lay.uses_iff.mpr h)
      ⟨(hR_lay.tri_spec h1').1, (hR_lay.tri_spec h1').2.1, hxR_fit,
        hbm ▸ (stepCoord_xR_lt h1 hm c).trans_le (le_two_pow_trinomialDeg _ _), hfit_degR⟩)
    _ hf_r_eq
    (by
      dsimp only
      rw [hu_eq']
      exact hI_lay.vp)
    hI_lay.tab (hbm ▸ his ▸ hprimR_lt) hprimR_fit
    (by
      rw [his, hbm]
      exact hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _))
    hfit_degI hwf₀ hdisj_stream hdisj_clmul
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  rw [hr, LevelCoordWord.mk.injEq]
  refine ⟨hu_eq', ?_, ?_⟩
  · have hθ := congrArg (fun u => extractTrinomialSeed sp.childIdTemplate.streamBase
        (sp.childBaseBitOff + u * sp.childNodeSeedBits) sp.childIdTemplate.cEff
        sp.childIdTemplate.halfLimbs sp.childIdTemplate.kDeg
        (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1))) w
        hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) hu_eq'
    have hfin : (⟨(c.id.val >>> sp.branchBitsM) >>> sp.idBitsSucc,
        hbm ▸ his ▸ hprimR_lt⟩ : Fin (P.idCompRightUniv (m + 1))) =
        ⟨(c.id.val >>> P.branchBits m) >>> P.idBits (m + 1), hprimR_lt⟩ :=
      Fin.ext (by
        dsimp only
        rw [hbm, his])
    have htri_eq := congrArg Fin.val (congrArg₂
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1)))
        sp.childIdTemplate.kDeg (P.idCompRightUniv (m + 1)) sp.childIdTemplate.sOut) hθ hfin)
    rw [htri_eq, hbm, his, ← hid_comp, ← hid_eq]
  · dsimp only
    rw [hrm, hbm, his, ← hq_eq]

private theorem stepCoordInv_coord_eqs {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth) {streamBase n_clmul w totalBitsI : ℕ}
    {sp : StepCoordParams} {c' : P.LevelCoord (m + 1)} {s₀ : Memory.State}
    (hbm : sp.branchBitsM = P.branchBits m) (his : sp.idBitsSucc = P.idBits (m + 1))
    (hrm : sp.remBitsM = P.remBits m)
    (hm1_seed : seeds.seed (m + 1) hm c'.node =
      extractNodeSeed P (m + 1) streamBase
        (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) n_clmul w s₀.mem)
    (hI_lay : let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits }
      IdLevelLayout P (m + 1) streamBase
        (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) n_clmul w totalBitsI tp_id s₀)
    (hm_seed : let c := (seeds.stepCoordEquiv h1 hm).symm c'
      seeds.seed m hm.le c.node =
        extractNodeSeed P m streamBase (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits)
          n_clmul w s₀.mem) :
    let c := (seeds.stepCoordEquiv h1 hm).symm c'
    let rSeed := extractRouterSeed P m streamBase
      (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits +
        FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)) n_clmul w s₀.mem
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits }
    let xR_val := c.id.val >>> P.branchBits m
    let primR_val := xR_val >>> P.idBits (m + 1)
    let f_r := (P.routerRound m rSeed ⟨xR_val, stepCoord_xR_lt h1 hm c⟩).val
    let hrem_lt : c'.quot.val &&& (2 ^ sp.remBitsM - 1) < P.idCompRightUniv (m + 1) := by
      have := P.idBits_step_le m h1 hm
      dsimp only [TreeSchedule.idCompRightUniv]
      rw [ite_eq_right (by omega), hrm, show m + 1 - 1 = m from by omega,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    c'.node.val = (c.node.val <<< P.branchBits m) +
      ((c.id.val &&& (2 ^ P.branchBits m - 1)) ^^^ f_r) ∧
    c'.node.val >>> sp.branchBitsM = c.node.val ∧
    c'.quot.val >>> sp.remBitsM = c.quot.val ∧
    c'.quot.val &&& (2 ^ sp.remBitsM - 1) = primR_val ∧
    ((xR_val &&& (2 ^ P.idBits (m + 1) - 1)) +
      ((c'.quot.val &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc) = xR_val) ∧
    (xR_val &&& (2 ^ P.idBits (m + 1) - 1)) = c'.id.val ^^^
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1)))
        tp_id.kDeg (P.idCompRightUniv (m + 1)) tp_id.sOut
        (extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs
          tp_id.kDeg (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1))) w
          hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem)
        ⟨c'.quot.val &&& (2 ^ sp.remBitsM - 1), hrem_lt⟩).val := by
  intro c rSeed tp_id xR_val primR_val f_r hrem_lt
  have hfwd : seeds.stepCoordEquiv h1 hm c = c' :=
    (seeds.stepCoordEquiv h1 hm).apply_symm_apply c'
  obtain ⟨hu_eq, hid_eq, hq_eq⟩ := stepCoord_fwd_coords seeds h1 hm c hm_seed (by
    change seeds.seed (m + 1) hm (seeds.stepCoordEquiv h1 hm c).node = _
    rw [hfwd]
    exact hm1_seed)
  change (seeds.stepCoordEquiv h1 hm c).node.val = _ at hu_eq
  change (seeds.stepCoordEquiv h1 hm c).id.val = _ at hid_eq
  change (seeds.stepCoordEquiv h1 hm c).quot.val = _ at hq_eq
  rw [hfwd] at hu_eq hid_eq hq_eq
  have hstep := P.idBits_step_le m h1 hm
  have hprimR_rem : primR_val < 2 ^ P.remBits m := by
    have h := stepCoord_primR_lt h1 hm c
    dsimp only [TreeSchedule.idCompRightUniv] at h
    rwa [ite_eq_right (by omega)] at h
  obtain ⟨hq_mod, hq_div⟩ := pack_unpack_roundtrip (q := c.quot.val) hprimR_rem
  have hrem_eq : c'.quot.val &&& (2 ^ sp.remBitsM - 1) = primR_val := by
    rw [hq_eq, hrm, hq_mod]
  have hqc_eq : c'.quot.val >>> sp.remBitsM = c.quot.val := by rw [hq_eq, hrm, hq_div]
  have hb_lt : ((c.id.val &&& (2 ^ P.branchBits m - 1)) ^^^ f_r) < 2 ^ P.branchBits m :=
    Nat.xor_lt_two_pow
      ((Nat.and_two_pow_sub_one_eq_mod _ _).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)
  obtain ⟨-, hu_div⟩ := pack_unpack_roundtrip (q := c.node.val) hb_lt
  have hum_eq : c'.node.val >>> sp.branchBitsM = c.node.val := by rw [hu_eq, hbm, hu_div]
  have hxR_rec : (xR_val &&& (2 ^ P.idBits (m + 1) - 1)) +
      ((c'.quot.val &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc) = xR_val := by
    rw [hrem_eq, his]
    exact unpack_pack_roundtrip _ _
  have hid_comp := idCompressor_eq_extractIdSeed hI_lay
    ⟨xR_val &&& (2 ^ P.idBits (m + 1) - 1), by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ⟨c'.quot.val &&& (2 ^ sp.remBitsM - 1), hrem_lt⟩
  rw [FeistelPerm.idCompressorPerm_apply] at hid_comp
  dsimp only [FeistelPerm.feistelPair] at hid_comp
  rw [FeistelPerm.val_feistelHead] at hid_comp
  dsimp only at hid_comp
  dsimp only [xR_val] at hid_comp
  have hprimL_eq : xR_val &&& (2 ^ P.idBits (m + 1) - 1) = c'.id.val ^^^
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1)))
        sp.childIdTemplate.kDeg (P.idCompRightUniv (m + 1)) sp.childIdTemplate.sOut
        (extractTrinomialSeed sp.childIdTemplate.streamBase
          (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) sp.childIdTemplate.cEff
          sp.childIdTemplate.halfLimbs sp.childIdTemplate.kDeg
          (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1))) w
          hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem)
        ⟨c'.quot.val &&& (2 ^ sp.remBitsM - 1), hrem_lt⟩).val := by
    rw [hid_eq, show (⟨primR_val, stepCoord_primR_lt h1 hm c⟩ :
      Fin (P.idCompRightUniv (m + 1))) = ⟨c'.quot.val &&& (2 ^ sp.remBitsM - 1), hrem_lt⟩ from
        Fin.ext hrem_eq.symm]
    rw [hid_comp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact ⟨hu_eq, hum_eq, hqc_eq, hrem_eq, hxR_rec, hprimL_eq⟩

/-- `stepCoordInvGenProg` refines `(TreeSchedule.SeedAssignment.stepCoordEquiv).symm` on seeds
extracted via `extractNodeSeed`. -/
theorem stepCoordInvGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth)
    {streamBase n_clmul w totalBitsI totalBitsR : ℕ} {sp : StepCoordParams}
    {c' : P.LevelCoord (m + 1)} {s₀ : Memory.State}
    (hbm : sp.branchBitsM = P.branchBits m) (his : sp.idBitsSucc = P.idBits (m + 1))
    (hrm : sp.remBitsM = P.remBits m)
    (hpis : sp.parentIdSeedBits =
      FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m))
    (hm1_seed : seeds.seed (m + 1) hm c'.node =
      extractNodeSeed P (m + 1) streamBase
        (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) n_clmul w s₀.mem)
    (hI_lay : let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits }
      IdLevelLayout P (m + 1) streamBase
        (sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits) n_clmul w totalBitsI tp_id s₀)
    (hrem_fit : Fits w (c'.quot.val &&& (2 ^ sp.remBitsM - 1)))
    (hfit_degI : Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1))))
    (hm_seed : let c := (seeds.stepCoordEquiv h1 hm).symm c'
      seeds.seed m hm.le c.node =
        extractNodeSeed P m streamBase (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits)
          n_clmul w s₀.mem)
    (hR_lay : let c := (seeds.stepCoordEquiv h1 hm).symm c'
      let rOff := sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits +
        sp.parentIdSeedBits
      RouterLevelLayout P m streamBase rOff n_clmul w totalBitsR
        (setRouterBitOff sp.routerTemplate rOff) s₀)
    (hxR_fit : let c := (seeds.stepCoordEquiv h1 hm).symm c'
      Fits w (c.id.val >>> sp.branchBitsM))
    (hfit_degR : Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv m) (P.branchBits m)))
    (hdt_disj : sp.routerTemplate.usesDoubleTab = 1 →
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.dt.streamBase ≤ a ∧
          a < sp.routerTemplate.dt.streamBase + packedWords totalBitsR 1 w))
    (htri_disj : sp.routerTemplate.usesDoubleTab ≠ 1 →
      (∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.streamBase ≤ a ∧
          a < sp.routerTemplate.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w sp.childIdTemplate,
        ¬(sp.routerTemplate.tri.clmulBase ≤ a ∧
          a < sp.routerTemplate.tri.clmulBase +
            packedWords (2 ^ (2 * sp.routerTemplate.tri.bTri))
              (2 * sp.routerTemplate.tri.bTri) w))
    (hwf₀ : Memory.WellFormed w s₀) :
    let c := (seeds.stepCoordEquiv h1 hm).symm c'
    let rOff := sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c'.node.val * sp.childNodeSeedBits }
    Memory.FramedTriple w s₀
      (stepCoordInvGenProg (sp, ⟨c'.node.val, c'.id.val, c'.quot.val⟩))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = ⟨c.node.val, c.id.val, c.quot.val⟩ ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set c := (seeds.stepCoordEquiv h1 hm).symm c'
  obtain ⟨hu_eq, hum_eq, hqc_eq, hrem_eq, hxR_rec, hprimL_eq⟩ :=
    stepCoordInv_coord_eqs seeds h1 hm hbm his hrm hm1_seed hI_lay hm_seed
  have hstep := P.idBits_step_le m h1 hm
  have hrem_lt : c'.quot.val &&& (2 ^ sp.remBitsM - 1) < P.idCompRightUniv (m + 1) := by
    rw [hrem_eq]
    exact stepCoord_primR_lt h1 hm c
  have hxR_lt := stepCoord_xR_lt h1 hm c
  have hft := stepCoordInvGenProg_framedTriple (sp := sp)
    (c := ⟨c'.node.val, c'.id.val, c'.quot.val⟩) (hrem_lt := hrem_lt)
    hI_lay.vp hI_lay.tab hrem_fit (hrem_lt.trans_le (le_two_pow_trinomialDeg _ _)) hfit_degI
    ((c.id.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1)) hprimL_eq
    (hxR_rec.symm ▸ hxR_lt)
    (fun h1' => by
      dsimp only
      rw [hum_eq]
      exact let ⟨a, b, d⟩ := routerLevelLayout_hdt hR_lay h1'
      ⟨a, b, d, hdt_disj h1'⟩)
    (fun h0' => by
      dsimp only
      rw [hum_eq, hxR_rec, ← hbm]
      let h1' : ¬P.usesDoubleTabRouter m := fun h => h0' (hR_lay.uses_iff.mpr h)
      exact ⟨(hR_lay.tri_spec h1').1, (hR_lay.tri_spec h1').2.1, hxR_fit,
        (by
          rw [hbm]
          exact hxR_lt.trans_le (le_two_pow_trinomialDeg _ _)), hfit_degR,
        (htri_disj h0').1, (htri_disj h0').2⟩)
    hwf₀
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hf_r_eq := routerRound_eq_extractRouterSeed hR_lay (routerLevelLayout_hdt hR_lay)
    (fun h0' => let h1' : ¬P.usesDoubleTabRouter m := fun h => h0' (hR_lay.uses_iff.mpr h)
      ⟨(hR_lay.tri_spec h1').1, (hR_lay.tri_spec h1').2.1, Nat.two_pow_pos w,
        Nat.two_pow_pos _, hfit_degR⟩)
    ⟨c.id.val >>> P.branchBits m, hxR_lt⟩
  rw [hr, LevelCoordWord.mk.injEq]
  refine ⟨hum_eq, ?_, hqc_eq⟩
  dsimp only
  have hdegR : (setRouterBitOff sp.routerTemplate _).usesDoubleTab ≠ 1 → _ := fun h1' =>
    (hR_lay.tri_spec (fun h => h1' (hR_lay.uses_iff.mpr h))).1.two_mul_halfLimbs_mul_cEff
  dsimp only at hf_r_eq
  rw [setRouterBitOff_eval_congr sp.routerTemplate
      (z₂ := ⟨c.id.val >>> P.branchBits m, hxR_lt⟩) (by rw [hum_eq])
      (by
        dsimp only
        exact hxR_rec) hdegR hdegR,
    ← hf_r_eq, hpis, hu_eq, hbm]
  rw [(pack_unpack_roundtrip (q := c.node.val) (Nat.xor_lt_two_pow
      ((Nat.and_two_pow_sub_one_eq_mod _ _).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _))
      (Fin.isLt _))).1,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_rec,
    unpack_pack_roundtrip c.id.val (P.branchBits m)]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

end
