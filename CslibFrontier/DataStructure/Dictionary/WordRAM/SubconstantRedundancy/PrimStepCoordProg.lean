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
and sequential composition lemmas (`RouterLevelLayout`, `IdLevelLayout`,
`routerThenId_framedTriple`, `idThenRouter_framedTriple`):

* **Level `0 ↔ 1` conversion (`primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`)**:
  realizes `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse without forming
  multi-word `xL + 2 ^ s₀ * xR`, certified with concrete `Memory.FramedTriple` specs,
  parameter-free `Realizes .exact`, `TreeRouting` refinements (`primZeroToCoordOneGenProg_refines`,
  `coordOneToPrimZeroGenProg_refines`), and round-trip (`primZeroOne_roundtrip_framedTriple`).

## Main definitions

* `LevelCoordWord`: 3-word `(node, id, quot)` coordinate matching `TreeSchedule.LevelCoord`.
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
  `routerSeed_congr_modifies`, `primZeroOne_roundtrip_framedTriple`: concrete framed specs,
  `Realizes .exact` certificates, and round-trip correctness for `0 ↔ 1`.
* `routerLevelLayout_valid`, `idLevelLayout_fit_deg`, `routerRound_eq_extractRouterSeed`,
  `idCompressor_eq_extractIdSeed`, `primZeroToCoordOneGenProg_refines`,
  `coordOneToPrimZeroGenProg_refines`: layout validity and exact refinement of
  `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse via `extractRouterSeed` and
  `extractIdSeed`.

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

/-- Sequential router-then-ID `Memory.FramedTriple` composition across both router regimes. -/
theorem routerThenId_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {rp : RouterEvalParams} {zR : Fin U_R} {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I}
    {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ × ℕ → γ)
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hzR_fit : rp.usesDoubleTab ≠ 1 → Fits w zR.val)
    (hzR_deg : rp.usesDoubleTab ≠ 1 → zR.val < 2 ^ (2 * 3 ^ t_stepR))
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : Disjoint (routerScratchSet w rp) (triStreamSet w totalBitsI tp_id))
    (hdisj_clmul : Disjoint (routerScratchSet w rp) (triClmulSet w tp_id))
    (cont : ℕ → Memory.Prog (ℕ × ℕ))
    (hcont : ∀ f_r, f_r = routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR →
      cont f_r = idCompressorGenProg (tp_id, (xL', zI.val))) :
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR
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
  intro fR_val θ_id idRes
  have hR := routerRoundGenProg_framedTriple hr hzR_fit hzR_deg hwf₀
  refine hR.call Set.subset_union_left fun f_r t₁ ⟨hf_r, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hf_r, hcont _ rfl]
  have htab₁ := clmulTabRep_of_modifies_disjoint hvpI htabI hmod₁ hdisj_clmul
  have hθ_eq := trinomialSeed_eq_of_modifies hvpI hmod₁ hdisj_stream
  have hI := idCompressorGenProg_framedTriple (xL := xL') (hvpI.with_frontier hfr₁) hwf₁ htab₁
    hzI_fit hzI_deg hfit_degI
  rw [bind_pure_comp]
  exact ((hI.frame_mono Set.subset_union_right).mono le_rfl fun r₂ t₂ ⟨hr₂, hfr₂, hwf₂⟩ =>
    ⟨by rw [hr₂, hθ_eq], hfr₂.trans hfr₁, hwf₂⟩).map (out fR_val)

/-- Sequential ID-then-router `Memory.FramedTriple` composition across both router regimes. -/
theorem idThenRouter_framedTriple {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I} {rp : RouterEvalParams}
    {zR : Fin U_R} {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ → γ)
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hzR_fit : rp.usesDoubleTab ≠ 1 → Fits w zR.val)
    (hzR_deg : rp.usesDoubleTab ≠ 1 → zR.val < 2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream : Disjoint (triScratchSet w tp_id) (routerStreamSet w totalBitsR rp))
    (hdisj_clmul : Disjoint (triScratchSet w tp_id) (routerClmulSet w rp))
    (cont : ℕ × ℕ → Memory.Prog ℕ)
    (hcont : ∀ primL,
      let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
        tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val →
      cont (primL, zI.val) = routerRoundGenProg (rp, zR.val)) :
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR
    Memory.FramedTriple w s₀
      (do
        let r₁ ← idCompressorGenProg (tp_id, (xL', zI.val))
        let r₂ ← cont r₁
        pure (out r₁.1 r₂))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = out primL fR_val ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro θ_id primL fR_val
  have hI := idCompressorGenProg_framedTriple (xL := xL') hvpI hwf₀ htabI hzI_fit hzI_deg hfit_degI
  refine hI.call Set.subset_union_left fun r₁ t₁ ⟨hr₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hr₁, hcont _ rfl]
  have hr₁' := hr.of_modifies hmod₁ hfr₁ hdisj_clmul
  have hR := routerRoundGenProg_framedTriple hr₁' hzR_fit hzR_deg hwf₁
  have heval := hr.eval_eq_of_modifies hwf₀ hmod₁ hdisj_stream zR
  rw [bind_pure_comp]
  exact ((hR.frame_mono Set.subset_union_right).mono le_rfl fun r₂ t₂ ⟨hr₂, hfr₂, hwf₂⟩ =>
    ⟨by rw [hr₂, heval], hfr₂.trans hfr₁, hwf₂⟩).map (out primL)

/-! ## Section 2: Level `0 ↔ 1` conversion -/

/-- Minimal 5-field runtime parameter record for level `0 ↔ 1` conversion. -/
structure PrimZeroOneParams where
  /-- Top-level (`ℓ = 0`) router parameters. -/
  topRouter : RouterEvalParams
  /-- Starting bit offset of level-1 node seeds in `streamBase`. -/
  lvl1BaseBitOff : ℕ
  /-- Stride in bits between level-1 ID seed slots (`P.nodeHashSeedBits 1` in a full-node layout;
  ID seed width in an ID-only array). -/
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
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w xR.val)
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 → xR.val < 2 ^ (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idBits1 < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idBits1))
    (hprimR_deg : xR.val >>> p.idBits1 < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate)) :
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
    (xL' := xR.val &&& (2 ^ p.idBits1 - 1))
    (fun f_r r => (⟨xL ^^^ f_r, r.1, r.2⟩ : LevelCoordWord))
    hr hxR_fit hxR_deg hvpI htabI hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
    (fun f_r => idCompressorGenProg
      ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f_r) * p.lvl1NodeSeedBits },
        (xR.val &&& (2 ^ p.idBits1 - 1), xR.val >>> p.idBits1)))
    (fun f_r hf => by
      dsimp only
      rw [hf])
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
    dsimp only at *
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
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w (primL + (c.quot <<< p.idBits1)))
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 →
      primL + (c.quot <<< p.idBits1) < 2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_clmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter))
    (hwf₀ : Memory.WellFormed w s₀) :
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    let xR : Fin U_R := ⟨primL + (c.quot <<< p.idBits1), hxR_lt⟩
    let f0 := routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR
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
    hvpI htabI hq_fit hq_deg hfit_degI hwf₀ hr hxR_fit hxR_deg hdisj_stream hdisj_clmul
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
    dsimp only at *
    obtain ⟨hoff_fit, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hr_pre, hxL_fit⟩ := hcont _ rfl)
  all_goals trivial

/-! ## Section 3: Forward-then-inverse round-trip correctness -/

/-- Invariance of `routerRoundEval` under memory modifications disjoint from `routerStreamSet`. -/
theorem routerSeed_congr_modifies {w totalBitsR t_stepR U_R : ℕ}
    {rp : RouterEvalParams} {z : Fin U_R} {s₀ t₁ : Memory.State} {S : Set ℕ}
    (hwf₀ : Memory.WellFormed w s₀) (hmod : Memory.Modifies S s₀ t₁)
    (hdisj : Disjoint S (routerStreamSet w totalBitsR rp))
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀) :
    routerRoundEval w t_stepR U_R rp t₁.mem hr.deg_eq z =
      routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq z :=
  hr.eval_eq_of_modifies hwf₀ hmod hdisj z

/-- Forward-then-inverse level `0 → 1 → 0` round-trip correctness when each call's seed stream and
lookup table are disjoint from the other call's scratch region (the router and ID-compressor scratch
sets themselves may overlap or coincide), with XOR cancellation in each direction from repeating the
same round value. -/
theorem primZeroOne_roundtrip_framedTriple
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w xR.val)
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 → xR.val < 2 ^ (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idBits1 < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idBits1))
    (hprimR_deg : xR.val >>> p.idBits1 < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate))
    (hdisj_rstream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_rclmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter)) :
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
  intro u1 tp1
  have hF := primZeroToCoordOneGenProg_framedTriple (xL := xL) (xR := xR) (p := p)
    hr hxR_fit hxR_deg f0 hf0 hvpI htabI hprimR_lt hprimR_fit hprimR_deg hfit_degI hwf₀
    hdisj_stream hdisj_clmul
  refine hF.call subset_rfl fun c₁ t₁ ⟨hc₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hc₁]
  have hdisj_sI : Disjoint (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      (triStreamSet w totalBitsI tp1) :=
    Set.disjoint_union_left.mpr ⟨hdisj_stream, triScratch_disjoint_stream hvpI⟩
  have hdisj_cI : Disjoint (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      (triClmulSet w tp1) :=
    Set.disjoint_union_left.mpr ⟨hdisj_clmul, triScratch_disjoint_clmul hvpI⟩
  have hdisj_sR : Disjoint (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      (routerStreamSet w totalBitsR p.topRouter) :=
    Set.disjoint_union_left.mpr ⟨hr.scratch_disjoint_stream, hdisj_rstream⟩
  have hdisj_cR : Disjoint (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      (routerClmulSet w p.topRouter) :=
    Set.disjoint_union_left.mpr ⟨hr.scratch_disjoint_clmul, hdisj_rclmul⟩
  have hθI := trinomialSeed_eq_of_modifies hvpI hmod₁ hdisj_sI
  have htab₁ := clmulTabRep_of_modifies_disjoint hvpI htabI hmod₁ hdisj_cI
  have hr₁' := hr.of_modifies hmod₁ hfr₁ hdisj_cR
  have hxR_rec : (xR.val &&& (2 ^ p.idBits1 - 1)) + ((xR.val >>> p.idBits1) <<< p.idBits1) =
      xR.val := by
    simpa only [Nat.one_shiftLeft, Nat.shiftLeft_eq, one_mul] using
      (Nat.mask_split_pow xR.val p.idBits1).1
  set f1 := (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut
    (extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg t_stepI w
      hvpI.two_mul_halfLimbs_mul_cEff s₀.mem) ⟨xR.val >>> p.idBits1, hprimR_lt⟩).val
  have hInv := coordOneToPrimZeroGenProg_framedTriple (U_R := U_R)
    (c := ⟨xL ^^^ f0, (xR.val &&& (2 ^ p.idBits1 - 1)) ^^^ f1, xR.val >>> p.idBits1⟩)
    (hq := hprimR_lt) (hvpI := hvpI.with_frontier hfr₁) (htabI := htab₁)
    hprimR_fit hprimR_deg hfit_degI (xR.val &&& (2 ^ p.idBits1 - 1))
    (by
      dsimp only
      rw [hθI, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hxR_rec.symm ▸ xR.isLt) hr₁'
    (fun h0 => hxR_rec.symm ▸ hxR_fit h0) (fun h0 => hxR_rec.symm ▸ hxR_deg h0)
    hdisj_rstream hdisj_rclmul hwf₁
  refine (hInv.frame_mono (Set.union_comm _ _).subset).mono le_rfl
    fun r t ⟨hr_res, hfr, hwf⟩ => ?_
  have hf0_eq := routerSeed_congr_modifies hwf₀ hmod₁ hdisj_sR hr
    (z := ⟨_, hxR_rec.symm ▸ xR.isLt⟩)
  refine ⟨?_, hfr.trans hfr₁, hwf⟩
  rw [hr_res]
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

/-- Build `RouterRoundValid` from `RouterLevelLayout` across both router regimes. -/
theorem routerLevelLayout_valid {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s) :
    RouterRoundValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) rp s where
  dt_w_eq h1 := by rw [(hlay.dt_spec (hlay.uses_iff.mp h1)).1]
  dt_seed_end_le h1 := by
    obtain ⟨hdt_eq, hbd, -⟩ := hlay.dt_spec (hlay.uses_iff.mp h1)
    rw [routerSeedBitsEquiv_dt_eq P (hlay.uses_iff.mp h1)] at hbd
    rw [hdt_eq]
    dsimp only
    omega
  dt_stream_le_frontier h1 := by
    obtain ⟨hdt_eq, -, hfr⟩ := hlay.dt_spec (hlay.uses_iff.mp h1)
    rw [hdt_eq]
    exact hfr
  tri_vp h0 := (hlay.tri_spec fun h => h0 (hlay.uses_iff.mpr h)).1
  tri_tab h0 := (hlay.tri_spec fun h => h0 (hlay.uses_iff.mpr h)).2.1
  tri_fit_deg h0 := by
    obtain ⟨hvp, -, -, -, -, -, hk, -⟩ := hlay.tri_spec fun h => h0 (hlay.uses_iff.mpr h)
    have hk_pos : 1 ≤ rp.tri.kDeg := by
      rw [hk, FeistelPerm.childRouterHalfInd_eq]
      omega
    exact fits_deg_of_trinomial hvp hk_pos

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

private theorem primZeroOne_fwd_coords {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off lvl1Off lvl1Bits n_clmul w : ℕ} {mem : ℕ → ℕ}
    (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w mem)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (lvl1Off + c.node.val * lvl1Bits) n_clmul w mem) :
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
  have hquot : c.quot.val = xR.val >>> P.idBits 1 := by
    have h := congrArg (fun q => q.2.2.val) ha
    change c.quot.val = p1.2.2.val at h
    rw [h, hp1_2]
  exact ⟨hu1, hp1_1, hp1_2, hid, hquot⟩

/-- `primZeroToCoordOneGenProg` refines `primZeroToOneEquiv.trans primOneToCoordOneEquiv` on
seeds extracted via `extractNodeSeed` and `extractIdSeed`. -/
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
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate)) :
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
    (routerLevelLayout_valid hR_lay) (fun _ => hxR_fit)
    (fun _ => xR.isLt.trans_le (le_two_pow_trinomialDeg _ _))
    _ hf0 (by
      rw [← hu1_eq]
      exact hI_lay.vp) hI_lay.tab hprimR_lt
    (hxR_fit.of_le (Nat.shiftRight_le _ _)) (hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _))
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
on seeds extracted via `extractNodeSeed` and `extractIdSeed`. -/
theorem coordOneToPrimZeroGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsI totalBitsR : ℕ} {p : PrimZeroOneParams}
    {c : P.LevelCoord 1} {s₀ : Memory.State}
    (hbits1 : p.idBits1 = P.idBits 1)
    (h1_seed :
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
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
    (hdisj_stream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_clmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter))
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
    simpa only [Nat.one_shiftLeft, Nat.shiftLeft_eq, one_mul] using
      (Nat.mask_split_pow p0.2.2.val (P.idBits 1)).1
  have hq_fit : Fits w c.quot.val := by
    rw [hq_eq]
    exact hxR_fit.of_le (Nat.shiftRight_le _ _)
  have hft := coordOneToPrimZeroGenProg_framedTriple (p := p)
    (c := ⟨c.node.val, c.id.val, c.quot.val⟩) (hq := c.quot.isLt) hI_lay.vp hI_lay.tab hq_fit
    (c.quot.isLt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hI_lay) _ hprimL_eq
    (hxR_eq.symm ▸ p0.2.2.isLt) (routerLevelLayout_valid hR_lay)
    (fun _ => hxR_eq.symm ▸ hxR_fit)
    (fun _ => (hxR_eq.symm ▸ p0.2.2.isLt).trans_le (le_two_pow_trinomialDeg _ _))
    hdisj_stream hdisj_clmul hwf₀
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hr0 := routerRound_eq_extractRouterSeed hR_lay p0.2.2
  rw [hr]
  dsimp only
  rw [show (⟨(seeds.primZeroToOneEquiv p0).2.1.val + c.quot.val <<< p.idBits1,
      hxR_eq.symm ▸ p0.2.2.isLt⟩ : Fin (P.routerRightUniv 0)) = p0.2.2 from Fin.ext hxR_eq,
    ← hr0, hc_node, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_eq]


end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg

end
