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
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize

/-!
# Level `0 ↔ 1` Coordinate Steps and Shared Router/Layout Facts on the Word RAM

Layer 1 toward `#5349` ([LiLiangYuZhou2024], Section 5.1, `arXiv:2310.20536v1`).
Specializes `RouterEvalProg` and `TrinomialEvalProg` to the level `0 ↔ 1` coordinate pipeline in
`TreeRouting.lean` over `LevelCoordWord` (`node`, `id`, `quot`), together with shared router/layout
and sequential composition lemmas (`routerRoundEval`, `RouterLevelLayout`, `IdLevelLayout`,
`routerThenId_framedTriple`, `idThenRouter_framedTriple`):

* **Level `0 ↔ 1` conversion (`primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`)**:
  realizes `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse without forming
  multi-word `xL + 2 ^ s₀ * xR`, certified with concrete `Memory.FramedTriple` specs,
  parameter-free `Realizes .exact`, `TreeRouting` refinements (`primZeroToCoordOneGenProg_refines`,
  `coordOneToPrimZeroGenProg_refines`), and round-trip (`primZeroOne_roundtrip_framedTriple`).

## Main definitions

* `LevelCoordWord`: 3-word `(node, id, quot)` coordinate matching `TreeSchedule.LevelCoord`.
* `routerRoundEval`: shared host-level value of `routerRoundGenProg` across both regimes.
* `PrimZeroOneParams`, `primZeroToCoordOneGenProg`, `PrimZeroToCoordOnePre`,
  `coordOneToPrimZeroGenProg`, `CoordOneToPrimZeroPre`: level `0 ↔ 1` parameters, forward/inverse
  programs, and safety domains.
* `RouterLevelLayout`, `IdLevelLayout`: concrete Word-RAM seed-layout conditions linking
  `RouterEvalParams` and `TrinomialEvalParams` to `TreeSchedule` level parameters.

## Main results

* `routerThenId_framedTriple`, `idThenRouter_framedTriple`: sequential router/ID and ID/router
  `Memory.FramedTriple` composition lemmas.
* `primZeroToCoordOneGenProg_framedTriple`, `realizes_primZeroToCoordOneGen`,
  `coordOneToPrimZeroGenProg_framedTriple`, `realizes_coordOneToPrimZeroGen`,
  `primZeroOne_roundtrip_framedTriple`: concrete framed specs, `Realizes .exact` certificates, and
  round-trip correctness for `0 ↔ 1`.
* `primZeroToCoordOneGenProg_refines`, `coordOneToPrimZeroGenProg_refines`: exact refinement of
  `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse via `extractNodeSeed`.

## References

* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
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

/-- Host-level value computed by `routerRoundGenProg` across the double-tabulation and trinomial
regimes. -/
@[expose] noncomputable def routerRoundEval (w t_step U : ℕ) (rp : RouterEvalParams)
    (mem : ℕ → ℕ)
    (hdeg : rp.usesDoubleTab ≠ 1 → 2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step)
    (z : Fin U) : ℕ :=
  if h1 : rp.usesDoubleTab = 1 then
    let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
      rp.dt.b rp.dt.outBits w mem
    (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U rp.dt.outBits θ.1 θ.2 z).val
  else
    let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
      rp.tri.halfLimbs rp.tri.kDeg t_step w (hdeg h1) mem
    (trinomialPolyHash t_step rp.tri.kDeg U rp.tri.sOut θ z).val

/-- Sequential router-then-ID `Memory.FramedTriple` composition across both router regimes. -/
theorem routerThenId_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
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
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem
        (fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff) zR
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
  dsimp only [routerRoundEval]
  by_cases h1 : rp.usesDoubleTab = 1
  · rw [dite_eq_left h1, hr1_dt h1]
  · rw [dite_eq_right h1, hr1_tri h1]

/-- Sequential ID-then-router `Memory.FramedTriple` composition across both router regimes. -/
theorem idThenRouter_framedTriple {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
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
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem
        (fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff) zR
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
  dsimp only [routerRoundEval]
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
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem
        (fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff) xR)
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
      · simp only [routerRoundEval, dite_eq_left hd, h1 hd]
      · simp only [routerRoundEval, dite_eq_right hd, h0 hd])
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
    let f0 := routerRoundEval w t_stepR U_R p.topRouter s₀.mem
        (fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff) xR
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

/-! ## Section 3: Forward-then-inverse round-trip correctness -/

/-- Bitwise low/high mask-and-shift reconstruction identity. -/
theorem unpack_pack_roundtrip (x bits : ℕ) :
    (x &&& (2 ^ bits - 1)) + ((x >>> bits) <<< bits) = x := by
  simpa only [Nat.shiftLeft_eq, one_mul] using (Nat.mask_split_pow x bits).1

/-- Scratch-set union disjointness combining `routerScratchSet` and `triScratchSet`. -/
theorem routerScratch_union_disj {w totalBitsI t_stepI totalBitsR t_stepR : ℕ}
    {rp : RouterEvalParams} {tp_id : TrinomialEvalParams} {offI : ℕ} {s₀ : Memory.State}
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI { tp_id with seedBitOff := offI } s₀)
    (hdisj_stream : ∀ a ∈ routerScratchSet w rp,
      ¬(tp_id.streamBase ≤ a ∧ a < tp_id.streamBase + packedWords totalBitsI 1 w))
    (hdisj_clmul : ∀ a ∈ routerScratchSet w rp,
      ¬(tp_id.clmulBase ≤ a ∧
        a < tp_id.clmulBase + packedWords (2 ^ (2 * tp_id.bTri)) (2 * tp_id.bTri) w))
    (hdt_disj : rp.usesDoubleTab = 1 → ∀ a ∈ triScratchSet w tp_id,
      ¬(rp.dt.streamBase ≤ a ∧ a < rp.dt.streamBase + packedWords totalBitsR 1 w))
    (htri_disj : rp.usesDoubleTab ≠ 1 →
      TrinomialParamsValid w totalBitsR t_stepR rp.tri s₀ ∧
      (∀ a ∈ triScratchSet w tp_id,
        ¬(rp.tri.streamBase ≤ a ∧ a < rp.tri.streamBase + packedWords totalBitsR 1 w)) ∧
      ∀ a ∈ triScratchSet w tp_id,
        ¬(rp.tri.clmulBase ≤ a ∧
          a < rp.tri.clmulBase +
            packedWords (2 ^ (2 * rp.tri.bTri)) (2 * rp.tri.bTri) w)) :
    (∀ a ∈ routerScratchSet w rp ∪ triScratchSet w tp_id,
      ¬(tp_id.streamBase ≤ a ∧ a < tp_id.streamBase + packedWords totalBitsI 1 w)) ∧
    (∀ a ∈ routerScratchSet w rp ∪ triScratchSet w tp_id,
      ¬(tp_id.clmulBase ≤ a ∧
        a < tp_id.clmulBase + packedWords (2 ^ (2 * tp_id.bTri)) (2 * tp_id.bTri) w)) ∧
    (rp.usesDoubleTab = 1 → ∀ a ∈ routerScratchSet w rp ∪ triScratchSet w tp_id,
      ¬(rp.dt.streamBase ≤ a ∧ a < rp.dt.streamBase + packedWords totalBitsR 1 w)) ∧
    (rp.usesDoubleTab ≠ 1 → ∀ a ∈ routerScratchSet w rp ∪ triScratchSet w tp_id,
      ¬(rp.tri.streamBase ≤ a ∧ a < rp.tri.streamBase + packedWords totalBitsR 1 w)) ∧
    (rp.usesDoubleTab ≠ 1 → ∀ a ∈ routerScratchSet w rp ∪ triScratchSet w tp_id,
      ¬(rp.tri.clmulBase ≤ a ∧
        a < rp.tri.clmulBase +
          packedWords (2 ^ (2 * rp.tri.bTri)) (2 * rp.tri.bTri) w)) := by
  refine ⟨fun a ha => ha.elim (hdisj_stream a) fun ha' => ?_,
    fun a ha => ha.elim (hdisj_clmul a) fun ha' => ?_,
    fun h1 a ha => ?_, fun h0 a ha => ?_, fun h0 a ha => ?_⟩
  · rcases hvpI.stream_disjoint_scratch with h | h <;>
      dsimp only at h <;> simp only [triScratchSet, Set.mem_Ico] at ha' h ⊢ <;> omega
  · rcases hvpI.clmul_disjoint_scratch with h | h <;>
      dsimp only at h <;> simp only [triScratchSet, Set.mem_Ico] at ha' h ⊢ <;> omega
  · rcases ha with ha | ha
    · simp only [routerScratchSet, ite_eq_left h1, Set.mem_empty_iff_false] at ha
    · exact hdt_disj h1 a ha
  · rcases ha with ha | ha
    · simp only [routerScratchSet, ite_eq_right h0, triScratchSet, Set.mem_Ico] at ha
      rcases (htri_disj h0).1.stream_disjoint_scratch with h | h <;> omega
    · exact (htri_disj h0).2.1 a ha
  · rcases ha with ha | ha
    · simp only [routerScratchSet, ite_eq_right h0, triScratchSet, Set.mem_Ico] at ha
      rcases (htri_disj h0).1.clmul_disjoint_scratch with h | h <;> omega
    · exact (htri_disj h0).2.2 a ha

/-- Invariance of `routerRoundEval` under memory modifications disjoint from seed streams. -/
theorem routerSeed_congr_modifies {w totalBitsR t_stepR U_R : ℕ}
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
    routerRoundEval w t_stepR U_R rp t₁.mem
        (fun h1 => ((htri h1).1.with_frontier hfr₁).two_mul_halfLimbs_mul_cEff) z =
      routerRoundEval w t_stepR U_R rp s₀.mem
        (fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff) z := by
  dsimp only [routerRoundEval]
  split_ifs with h1
  · have hdt_eq := extractDoubleTabSeed_congr hw₀ (hdt h1).1 fun a hlo hhi =>
      hmod.2 a (lt_of_lt_of_le hhi (hdt h1).2.1) fun ha => (hdt h1).2.2 a ha ⟨hlo, hhi⟩
    rw [hdt_eq]
  · have hvpR := (htri h1).1
    have htri_eq := extractTrinomialSeed_congr (hdeg := hvpR.two_mul_halfLimbs_mul_cEff) hw₀
      hvpR.seed_end_le fun a hlo hhi =>
        hmod.2 a (lt_of_lt_of_le hhi hvpR.stream_le_frontier) fun ha => (htri h1).2 a ha ⟨hlo, hhi⟩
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
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem
        (fun h1 => (htri h1).1.two_mul_halfLimbs_mul_cEff) xR)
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
  obtain ⟨hdisj_sI, hdisj_cI, hdisj_sR_dt, hdisj_sR_tri, hdisj_cR_tri⟩ :=
    routerScratch_union_disj hvpI hdisj_stream hdisj_clmul (fun h1 => (hdt h1).2.2.2)
      (fun h0 => ⟨(htri h0).1, (htri h0).2.2.2.2.2.1, (htri h0).2.2.2.2.2.2⟩)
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
    (fun h0 => let ⟨hvpR, htabR, hxR_fit, hxR_deg, hfit_degR, hdsR, hdcR⟩ := htri h0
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
    (fun h0 => ⟨(htri h0).1, hdisj_sR_tri h0⟩) hfr₁ (z := ⟨_, hxR_rec.symm ▸ xR.isLt⟩)
  refine ⟨?_, hfr.trans hfr₁, hwf⟩
  rw [hr]
  dsimp only
  rw [hf0_eq, show (⟨_, hxR_rec.symm ▸ xR.isLt⟩ : Fin U_R) = xR from Fin.ext hxR_rec,
    ← hf0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_rec]

/-! ## Section 4: Refinement of `TreeRouting.lean` coordinate equivalences -/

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

/-- Right shift preserves `Fits w`. -/
theorem fits_shiftRight {w a k : ℕ} (ha : Fits w a) : Fits w (a >>> k) :=
  lt_of_le_of_lt (by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _) ha

private theorem fits_deg_of_trinomial {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (hvp : TrinomialParamsValid w totalBits t_step tp s) (hk : 1 ≤ tp.kDeg) :
    Fits w (2 * 3 ^ t_step) := by
  have hle : 2 * 3 ^ t_step ≤ tp.kDeg * (2 * 3 ^ t_step) := Nat.le_mul_of_pos_left _ hk
  exact lt_of_le_of_lt (hle.trans ((Nat.le_add_left _ _).trans hvp.seed_end_le)) hvp.fits_totalBits

/-- Degree-bound word fit `Fits w (2 * 3 ^ t_step)` implied by `IdLevelLayout`. -/
theorem idLevelLayout_fit_deg {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : IdLevelLayout P ℓ streamBase bitOff n_clmul w totalBits tp s) :
    Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) :=
  fits_deg_of_trinomial hlay.vp (by
    rw [hlay.kDeg_eq]
    decide)

/-- Trinomial-regime router obligations implied by `RouterLevelLayout`. -/
theorem routerLevelLayout_htri {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s)
    (hz : ℕ) (hz_fit : Fits w hz) (hz_lt : hz < P.routerRightUniv ℓ)
    (h0 : rp.usesDoubleTab ≠ 1) :
    TrinomialParamsValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
      rp.tri s ∧
    ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s.mem ∧ Fits w hz ∧
    hz < 2 ^ (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ∧
    Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) := by
  have h1' : ¬P.usesDoubleTabRouter ℓ := fun h => h0 (hlay.uses_iff.mpr h)
  obtain ⟨hvp, htab, -, -, -, -, hk, -⟩ := hlay.tri_spec h1'
  have hk_pos : 1 ≤ rp.tri.kDeg := by
    rw [hk, FeistelPerm.childRouterHalfInd_eq]
    omega
  exact ⟨hvp, htab, hz_fit, hz_lt.trans_le (le_two_pow_trinomialDeg _ _),
    fits_deg_of_trinomial hvp hk_pos⟩

/-- Equivalence between `TreeSchedule.routerRound` on `extractRouterSeed` and `routerRoundEval`. -/
theorem routerRound_eq_extractRouterSeed {P : TreeSchedule}
    {ℓ streamBase bitOff n_clmul w totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s)
    (z : Fin (P.routerRightUniv ℓ)) :
    (P.routerRound ℓ (extractRouterSeed P ℓ streamBase bitOff n_clmul w s.mem) z).val =
      routerRoundEval w (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
        (P.routerRightUniv ℓ) rp s.mem
        (fun h1 =>
          (hlay.tri_spec (fun hp => h1 (hlay.uses_iff.mpr hp))).1.two_mul_halfLimbs_mul_cEff)
        z := by
  unfold extractRouterSeed routerRoundEval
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

/-- Equivalence between `FeistelPerm.idCompressorRound` on `extractIdSeed` and
`trinomialPolyHash`. -/
theorem idCompressor_eq_extractIdSeed {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : IdLevelLayout P ℓ streamBase bitOff n_clmul w totalBits tp s)
    (z : Fin (P.idCompRightUniv ℓ)) :
    (FeistelPerm.idCompressorRound (P.idBits ℓ) (P.idCompRightUniv ℓ)
        (extractIdSeed P ℓ streamBase bitOff n_clmul w s.mem) z).val =
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) tp.kDeg
        (P.idCompRightUniv ℓ) tp.sOut
        (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
          (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) w hlay.vp.two_mul_halfLimbs_mul_cEff
          s.mem) z).val := by
  obtain ⟨vp, -, hs, ho, hc, hh, hk, hsOut⟩ := hlay
  rw [FeistelPerm.idCompressorRound_apply]
  rcases tp with ⟨w', sb, sbo, cb, bt, scb, ce, hl, kd, so⟩
  dsimp only at hs ho hc hh hk hsOut
  subst hs ho hc hh hk hsOut
  rfl

/-- Double-tabulation router obligations implied by `RouterLevelLayout`. -/
theorem routerLevelLayout_hdt {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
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
  have hf0 := routerRound_eq_extractRouterSeed hR_lay xR
  have hprimR_lt : xR.val >>> p.idBits1 < P.idCompRightUniv 1 := by
    rw [hbits1, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (xR.isLt.trans_eq (by
      dsimp only [TreeSchedule.routerRightUniv, TreeSchedule.idCompRightUniv]
      simp only [↓reduceIte, Nat.le_refl]))
  have hid_eq := idCompressor_eq_extractIdSeed hI_lay ⟨xR.val >>> p.idBits1, hprimR_lt⟩
  have hft := primZeroToCoordOneGenProg_framedTriple (xL := xL.val) (xR := xR) (p := p)
    (routerLevelLayout_hdt hR_lay) (routerLevelLayout_htri hR_lay xR.val hxR_fit xR.isLt)
    _ hf0 (by
      rw [← hu1_eq]
      exact hI_lay.vp) hI_lay.tab hprimR_lt
    (fits_shiftRight hxR_fit) (hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _))
    (idLevelLayout_fit_deg hI_lay) hwf₀ hdisj_stream hdisj_clmul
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
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : let (_, _, xR0) :=
        (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
      Fits w xR0.val)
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
  have hid_comp := idCompressor_eq_extractIdSeed hI_lay (seeds.primZeroToOneEquiv p0).2.2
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
    rw [hid_eq, hq_fin, hid_comp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hxR_eq : (seeds.primZeroToOneEquiv p0).2.1.val + (c.quot.val <<< p.idBits1) =
      p0.2.2.val := by
    rw [hp1_1, hq_eq, hbits1]
    exact unpack_pack_roundtrip p0.2.2.val (P.idBits 1)
  have hq_fit : Fits w c.quot.val := by
    rw [hq_eq]
    exact fits_shiftRight hxR_fit
  have hft := coordOneToPrimZeroGenProg_framedTriple (p := p)
    (c := ⟨c.node.val, c.id.val, c.quot.val⟩) (hq := c.quot.isLt) hI_lay.vp hI_lay.tab hq_fit
    (c.quot.isLt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hI_lay) _ hprimL_eq
    (hxR_eq.symm ▸ p0.2.2.isLt)
    (fun h1 =>
      let ⟨a, b, d⟩ := routerLevelLayout_hdt hR_lay h1
      ⟨a, b, d, hdt_disj h1⟩)
    (fun h0' => let ⟨a, b, hf, hd, hfd⟩ := routerLevelLayout_htri hR_lay _ hxR_fit p0.2.2.isLt h0'
      ⟨a, b, hxR_eq.symm ▸ hf, hxR_eq.symm ▸ hd, hfd, (htri_disj h0').1, (htri_disj h0').2⟩)
    hwf₀
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hr0 := routerRound_eq_extractRouterSeed hR_lay p0.2.2
  rw [hr]
  dsimp only
  rw [show (⟨(seeds.primZeroToOneEquiv p0).2.1.val + c.quot.val <<< p.idBits1,
      hxR_eq.symm ▸ p0.2.2.isLt⟩ : Fin (P.routerRightUniv 0)) = p0.2.2 from Fin.ext hxR_eq,
    ← hr0, hc_node, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_eq]


end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg

end
