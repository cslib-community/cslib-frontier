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
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Edge `m ↔ m + 1` Coordinate Steps on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Builds on `PrimStepCoordProg` and `RouterEvalProg` (`LevelCoordWord`,
`routerRoundEval`, `RouterRoundValid`, `RouterLevelLayout`, `IdLevelLayout`,
`routerThenId_framedTriple`, and `idThenRouter_framedTriple`) to realize bidirectional
successor-level coordinate transitions (`1 ≤ m < depth`):

* **Bidirectional edge `m ↔ m + 1` steps (`stepCoordFwdGenProg`, `stepCoordInvGenProg`)**:
  realizes `TreeSchedule.SeedAssignment.stepCoordEquiv` and its inverse over the 35-word
  `StepCoordParams` bundle, certified with concrete `Memory.FramedTriple` specs, parameter-free
  `Realizes .exact` certificates, `TreeRouting` refinements (`stepCoordFwdGenProg_refines`,
  `stepCoordInvGenProg_refines`), and round-trip correctness (`stepCoord_roundtrip_framedTriple`).

## Main definitions

* `StepCoordParams`, `setRouterBitOff`, `stepCoordFwdGenProg`, `StepCoordFwdPre`,
  `stepCoordInvGenProg`, `StepCoordInvPre`: edge `m ↔ m + 1` parameters, bit-offset updater,
  forward/inverse programs, and safety domains.

## Main results

* `stepCoordFwdGenProg_framedTriple`, `realizes_stepCoordFwdGen`,
  `stepCoordInvGenProg_framedTriple`, `realizes_stepCoordInvGen`,
  `stepCoord_roundtrip_framedTriple`: concrete framed specs, `Realizes .exact` certificates, and
  round-trip correctness for `m ↔ m + 1`.
* `stepCoordFwdGenProg_refines`, `stepCoordInvGenProg_refines`: exact refinement of
  `TreeSchedule.SeedAssignment.stepCoordEquiv` and its inverse via `extractNodeSeed`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

/-! ## Section 1: Bidirectional edge `m ↔ m + 1` coordinate steps -/

/-- Minimal 9-field runtime parameter record for bidirectional edge `m ↔ m + 1` coordinate steps
(`1 ≤ m < depth`). -/
structure StepCoordParams where
  /-- `P.branchBits m`. -/
  branchBitsM : ℕ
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
  /-- Level-`(m + 1)` ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden;
  `sOut = P.idBits (m + 1)`). -/
  childIdTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 35-word register encoding of `StepCoordParams`. -/
word_enc_structure encStepCoordParams : StepCoordParams where
  branchBitsM : wordWords, remBitsM : wordWords,
  parentBaseBitOff : wordWords, parentNodeSeedBits : wordWords,
  parentIdSeedBits : wordWords, childBaseBitOff : wordWords,
  childNodeSeedBits : wordWords, routerTemplate : encRouterEvalParams,
  childIdTemplate : encTrinomialEvalParams

instance : WordEncoding StepCoordParams := ⟨35, encStepCoordParams⟩

/-- Instantiate `rt` at runtime bit offset `rOff` by updating both `dt.seedBitOff` and
`tri.seedBitOff`. Kept reducible so `realize` unfolds record updates to live words. -/
abbrev setRouterBitOff (rt : RouterEvalParams) (rOff : ℕ) : RouterEvalParams :=
  { usesDoubleTab := rt.usesDoubleTab
    dt := { rt.dt with seedBitOff := rOff }
    tri := { rt.tri with seedBitOff := rOff } }

private theorem routerRound_seedBitOff_fits {w rOff zVal : ℕ} {rt : RouterEvalParams}
    {s : Memory.State} (hr_pre : RouterRoundPre w (setRouterBitOff rt rOff, zVal) s) :
    Fits w rOff := by
  dsimp only [RouterRoundPre] at hr_pre
  by_cases h1 : rt.usesDoubleTab = 1
  · rw [ite_eq_left h1] at hr_pre
    obtain ⟨_, _, _, _, _, hfit_end, _, _⟩ := hr_pre
    exact hfit_end.of_le (by
      dsimp only [setRouterBitOff] at *
      omega)
  · rw [ite_eq_right h1] at hr_pre
    obtain ⟨_, _, hvp, _⟩ := hr_pre
    exact hvp.fits_totalBits.of_le (by
      have := hvp.seed_end_le
      dsimp only [setRouterBitOff] at this
      omega)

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
    let maskIS := (1 <<< sp.childIdTemplate.sOut) - 1
    let primL := xR &&& maskIS
    let primR := xR >>> sp.childIdTemplate.sOut
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (id_next, _) ← idCompressorGenProg (tp_id, (primL, primR))
    let q_next := (c.quot <<< sp.remBitsM) + primR
    pure ⟨u_next, id_next, q_next⟩

/-- Safety domain for `stepCoordFwdGenProg`. -/
@[expose] def StepCoordFwdPre (w : ℕ) :
    StepCoordParams × LevelCoordWord → Memory.State → Prop
  | (sp, c), s =>
    sp.branchBitsM < w ∧
    Fits w ((c.quot <<< sp.remBitsM) + ((c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut)) ∧
    let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let xL := c.id &&& (2 ^ sp.branchBitsM - 1)
    let xR := c.id >>> sp.branchBitsM
    RouterRoundPre w (rp, xR) s ∧
    ∀ u_next, u_next = (c.node <<< sp.branchBitsM) +
        (xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (rp, xR))) →
      Fits w u_next ∧
      IdCompressorPre w
        ({ sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits },
          (xR &&& (2 ^ sp.childIdTemplate.sOut - 1), xR >>> sp.childIdTemplate.sOut))
        ((Memory.spec 0).clientState s (routerRoundGenProg (rp, xR)))

/-- Concrete `Memory.FramedTriple` specification of `stepCoordFwdGenProg`. -/
theorem stepCoordFwdGenProg_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {sp : StepCoordParams} {c : LevelCoordWord} {hxR_lt : c.id >>> sp.branchBitsM < U_R}
    {s₀ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR (setRouterBitOff sp.routerTemplate
      (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) s₀)
    (hxR_fit : sp.routerTemplate.usesDoubleTab ≠ 1 → Fits w (c.id >>> sp.branchBitsM))
    (hxR_deg : sp.routerTemplate.usesDoubleTab ≠ 1 →
      c.id >>> sp.branchBitsM < 2 ^ (2 * 3 ^ t_stepR))
    (f_r : ℕ)
    (hf_r : let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      let rp := setRouterBitOff sp.routerTemplate rOff
      let xR : Fin U_R := ⟨c.id >>> sp.branchBitsM, hxR_lt⟩
      f_r = routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq xR)
    (hvpI : let u_next := (c.node <<< sp.branchBitsM) +
        ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep sp.childIdTemplate.clmulBase sp.childIdTemplate.bTri w s₀.mem)
    (hprimR_lt : (c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut < U_I)
    (hprimR_fit : Fits w ((c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut))
    (hprimR_deg :
      (c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w sp.routerTemplate)
        (triStreamSet w totalBitsI sp.childIdTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w sp.routerTemplate) (triClmulSet w sp.childIdTemplate)) :
    let u_next := (c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let xR := c.id >>> sp.branchBitsM
    let primL := xR &&& (2 ^ sp.childIdTemplate.sOut - 1)
    let primR : Fin U_I := ⟨xR >>> sp.childIdTemplate.sOut, hprimR_lt⟩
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
    (zI := ⟨(c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut, hprimR_lt⟩)
    (xL' := (c.id >>> sp.branchBitsM) &&& (2 ^ sp.childIdTemplate.sOut - 1))
    (fun r0 r1 => (⟨(c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ r0),
      r1.1, (c.quot <<< sp.remBitsM) + ((c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut)⟩ :
        LevelCoordWord))
    hr hxR_fit hxR_deg hvpI htabI hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
    (fun r0 => idCompressorGenProg
      ({ sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff +
            ((c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ r0)) *
              sp.childNodeSeedBits },
        ((c.id >>> sp.branchBitsM) &&& (2 ^ sp.childIdTemplate.sOut - 1),
          (c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut)))
    (fun r0 hf => by
      dsimp only
      rw [hf])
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
    obtain ⟨hbm_lt, hqn_fit, hr_pre, hcont⟩ := h
    have hid_pre := hcont _ rfl
    have hid_pre' := hid_pre
    obtain ⟨hun_fit, totalBitsI, t_stepI, hvpI, _⟩ := hid_pre'
    have hpow_bm : Fits w (2 ^ sp.branchBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hbm_lt
    have hpow_is : Fits w (2 ^ sp.childIdTemplate.sOut) :=
      Nat.pow_lt_pow_right Nat.one_lt_two hvpI.sOut_lt_w
    have hrOff :
        Fits w (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits) :=
      routerRound_seedBitOff_fits hr_pre
    have hcoff_fit :
        Fits w (sp.childBaseBitOff +
          ((c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^
            (Memory.spec 0).clientResult s (routerRoundGenProg
              (setRouterBitOff sp.routerTemplate
                (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits),
                c.id >>> sp.branchBitsM)))) * sp.childNodeSeedBits) :=
      hvpI.fits_totalBits.of_le (by
        have := hvpI.seed_end_le
        dsimp only at this
        omega)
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
    | exact hid_pre.2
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
    let xR := primL + (rem_m <<< sp.childIdTemplate.sOut)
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
    let u_m := c.node >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    IdCompressorPre w (tp_id, (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))) s ∧
    ∀ primL, primL = ((Memory.spec 0).clientResult s
        (idCompressorGenProg (tp_id, (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))).1 →
      let xR := primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut)
      let rp := setRouterBitOff sp.routerTemplate rOff
      let s1 := (Memory.spec 0).clientState s
        (idCompressorGenProg (tp_id, (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))
      RouterRoundPre w (rp, xR) s1 ∧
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
    (hxR_lt : primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut) < U_R)
    (hr : RouterRoundValid w totalBitsR t_stepR (setRouterBitOff sp.routerTemplate
      (sp.parentBaseBitOff + (c.node >>> sp.branchBitsM) * sp.parentNodeSeedBits +
        sp.parentIdSeedBits)) s₀)
    (hxR_fit : sp.routerTemplate.usesDoubleTab ≠ 1 →
      Fits w (primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut)))
    (hxR_deg : sp.routerTemplate.usesDoubleTab ≠ 1 →
      primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut) <
        2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream :
      Disjoint (triScratchSet w sp.childIdTemplate)
        (routerStreamSet w totalBitsR sp.routerTemplate))
    (hdisj_clmul :
      Disjoint (triScratchSet w sp.childIdTemplate) (routerClmulSet w sp.routerTemplate))
    (hwf₀ : Memory.WellFormed w s₀) :
    let u_m := c.node >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits }
    let xR : Fin U_R :=
      ⟨primL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut), hxR_lt⟩
    let f_r := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq xR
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
      ((pL + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut)) <<<
        sp.branchBitsM),
      c.quot >>> sp.remBitsM⟩ : LevelCoordWord))
    hvpI htabI hrem_fit hrem_deg hfit_degI hwf₀ hr hxR_fit hxR_deg hdisj_stream hdisj_clmul
    (fun r => routerRoundGenProg
      (rp, r.1 + ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut)))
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
    obtain ⟨hbm_lt, hrm_lt, hid_pre, hcont⟩ := h
    have hid_pre' := hid_pre
    obtain ⟨totalBitsI, t_stepI, hvpI, _⟩ := hid_pre'
    obtain ⟨hr_pre, hidm_fit⟩ := hcont _ rfl
    have hpow_rm : Fits w (2 ^ sp.remBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hrm_lt
    have hpow_bm : Fits w (2 ^ sp.branchBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hbm_lt
    have hcoff_fit : Fits w (sp.childBaseBitOff + c.node * sp.childNodeSeedBits) :=
      hvpI.fits_totalBits.of_le (by
        have := hvpI.seed_end_le
        dsimp only at this
        omega)
    have hrOff :
        Fits w (sp.parentBaseBitOff + (c.node >>> sp.branchBitsM) * sp.parentNodeSeedBits +
          sp.parentIdSeedBits) :=
      routerRound_seedBitOff_fits hr_pre
    have hxR_le : ((Memory.spec 0).clientResult s
        (idCompressorGenProg ({ sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits },
          (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))).1 +
        ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut) ≤
        (((Memory.spec 0).clientResult s
          (idCompressorGenProg ({ sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits },
            (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))).1 +
          ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut)) <<<
          sp.branchBitsM := by
      rw [Nat.shiftLeft_eq _ sp.branchBitsM]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos sp.branchBitsM)
    have hxR_fit : Fits w (((Memory.spec 0).clientResult s
        (idCompressorGenProg ({ sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + c.node * sp.childNodeSeedBits },
          (c.id, c.quot &&& (2 ^ sp.remBitsM - 1))))).1 +
        ((c.quot &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut)) :=
      hidm_fit.of_le (hxR_le.trans (Nat.le_add_left _ _))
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

/-! ## Section 2: Forward-then-inverse round-trip correctness -/

private theorem pack_unpack_roundtrip {bits q r : ℕ} (hr : r < 2 ^ bits) :
    (q <<< bits + r) &&& (2 ^ bits - 1) = r ∧ (q <<< bits + r) >>> bits = q := by
  rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact ⟨by stride_omega, by stride_omega⟩

private theorem setRouterBitOff_eval_congr {t_step U : ℕ} (rp : RouterEvalParams)
    {off₁ off₂ : ℕ} {z₁ z₂ : Fin U} {w : ℕ} {mem : ℕ → ℕ}
    (hoff : off₁ = off₂) (hz : z₁.val = z₂.val)
    {hvp₁ : (setRouterBitOff rp off₁).usesDoubleTab ≠ 1 →
      2 * (setRouterBitOff rp off₁).tri.halfLimbs * (setRouterBitOff rp off₁).tri.cEff =
        2 * 3 ^ t_step}
    (hvp₂ : (setRouterBitOff rp off₂).usesDoubleTab ≠ 1 →
      2 * (setRouterBitOff rp off₂).tri.halfLimbs * (setRouterBitOff rp off₂).tri.cEff =
        2 * 3 ^ t_step) :
    routerRoundEval w t_step U (setRouterBitOff rp off₁) mem hvp₁ z₁ =
      routerRoundEval w t_step U (setRouterBitOff rp off₂) mem hvp₂ z₂ := by
  subst hoff
  have hz' : z₁ = z₂ := Fin.ext hz
  subst hz'
  rfl

private theorem stepCoord_xor_lt {a f bits : ℕ} (hf : f < 2 ^ bits) :
    ((a &&& (2 ^ bits - 1)) ^^^ f) < 2 ^ bits :=
  Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt a bits) hf

private theorem mask_split_pow_shiftLeft (x k : ℕ) :
    (x &&& (2 ^ k - 1)) + ((x >>> k) <<< k) = x := by
  simpa only [Nat.one_shiftLeft, Nat.shiftLeft_eq, one_mul] using (Nat.mask_split_pow x k).1

private theorem lt_two_pow_trinomialDeg {a U b : ℕ} (h : a < U) :
    a < 2 ^ (2 * 3 ^ trinomialStep U b) := by
  simpa only [trinomialDeg] using h.trans_le (le_two_pow_trinomialDeg U b)

private theorem stepCoord_roundtrip_transport {w totalBitsR t_stepR totalBitsI t_stepI : ℕ}
    {rp : RouterEvalParams} {tp_id : TrinomialEvalParams} {s₀ t₁ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hmod₁ : Memory.Modifies (routerScratchSet w rp ∪ triScratchSet w tp_id) s₀ t₁)
    (hdisj_stream : Disjoint (routerScratchSet w rp) (triStreamSet w totalBitsI tp_id))
    (hdisj_clmul : Disjoint (routerScratchSet w rp) (triClmulSet w tp_id))
    (hdisj_rstream : Disjoint (triScratchSet w tp_id) (routerStreamSet w totalBitsR rp))
    (hdisj_rclmul : Disjoint (triScratchSet w tp_id) (routerClmulSet w rp)) :
    extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs tp_id.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff t₁.mem =
    extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs tp_id.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem ∧
    ClmulTabRep tp_id.clmulBase tp_id.bTri w t₁.mem ∧
    RouterRoundValid w totalBitsR t_stepR rp t₁ ∧
    Disjoint (routerScratchSet w rp ∪ triScratchSet w tp_id) (routerStreamSet w totalBitsR rp) :=
  ⟨extractTrinomialSeed_of_modifies hvpI hvpI.two_mul_halfLimbs_mul_cEff hmod₁
      (Set.disjoint_union_left.mpr ⟨hdisj_stream, triScratch_disjoint_stream hvpI⟩),
    hvpI.clmulTabRep_of_modifies htabI hmod₁
      (Set.disjoint_union_left.mpr ⟨hdisj_clmul, triScratch_disjoint_clmul hvpI⟩),
    hr.of_modifies hmod₁
      (Set.disjoint_union_left.mpr ⟨hr.scratch_disjoint_clmul, hdisj_rclmul⟩),
    Set.disjoint_union_left.mpr ⟨hr.scratch_disjoint_stream, hdisj_rstream⟩⟩

/-- Forward-then-inverse edge `m → m + 1 → m` round-trip correctness under explicit output
bit-width bounds (`f_r < 2 ^ sp.branchBitsM` and `primR < 2 ^ sp.remBitsM`). -/
theorem stepCoord_roundtrip_framedTriple
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {sp : StepCoordParams} {c : LevelCoordWord} {hxR_lt : c.id >>> sp.branchBitsM < U_R}
    {s₀ : Memory.State}
    (hprimR_rem : (c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut < 2 ^ sp.remBitsM)
    (hr : RouterRoundValid w totalBitsR t_stepR (setRouterBitOff sp.routerTemplate
      (sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits)) s₀)
    (hdt_out : sp.routerTemplate.usesDoubleTab = 1 →
      sp.routerTemplate.dt.outBits = sp.branchBitsM)
    (htri_out : sp.routerTemplate.usesDoubleTab ≠ 1 →
      sp.routerTemplate.tri.sOut = sp.branchBitsM)
    (hxR_fit : sp.routerTemplate.usesDoubleTab ≠ 1 → Fits w (c.id >>> sp.branchBitsM))
    (hxR_deg : sp.routerTemplate.usesDoubleTab ≠ 1 →
      c.id >>> sp.branchBitsM < 2 ^ (2 * 3 ^ t_stepR))
    (f_r : ℕ)
    (hf_r : let rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
      let rp := setRouterBitOff sp.routerTemplate rOff
      let xR : Fin U_R := ⟨c.id >>> sp.branchBitsM, hxR_lt⟩
      f_r = routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq xR)
    (hvpI : let u_next := (c.node <<< sp.branchBitsM) +
        ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep sp.childIdTemplate.clmulBase sp.childIdTemplate.bTri w s₀.mem)
    (hprimR_lt : (c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut < U_I)
    (hprimR_fit : Fits w ((c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut))
    (hprimR_deg :
      (c.id >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w sp.routerTemplate)
        (triStreamSet w totalBitsI sp.childIdTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w sp.routerTemplate) (triClmulSet w sp.childIdTemplate))
    (hdisj_rstream :
      Disjoint (triScratchSet w sp.childIdTemplate)
        (routerStreamSet w totalBitsR sp.routerTemplate))
    (hdisj_rclmul :
      Disjoint (triScratchSet w sp.childIdTemplate) (routerClmulSet w sp.routerTemplate)) :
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
    hr hxR_fit hxR_deg f_r hf_r hvpI htabI hprimR_lt hprimR_fit hprimR_deg hfit_degI
    hwf₀ hdisj_stream hdisj_clmul
  refine hF.call subset_rfl fun c₁ t₁ ⟨hc₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hc₁]
  set xR := c.id >>> sp.branchBitsM
  set primR := xR >>> sp.childIdTemplate.sOut
  set u_next := (c.node <<< sp.branchBitsM) + ((c.id &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
  set rOff := sp.parentBaseBitOff + c.node * sp.parentNodeSeedBits + sp.parentIdSeedBits
  set rp := setRouterBitOff sp.routerTemplate rOff
  let tp_id : TrinomialEvalParams :=
    { sp.childIdTemplate with seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
  obtain ⟨hθI, htab₁, hr₁', hdisj_sR⟩ := stepCoord_roundtrip_transport hr hvpI htabI hmod₁
    hdisj_stream hdisj_clmul hdisj_rstream hdisj_rclmul
  have hf_lt : f_r < 2 ^ sp.branchBitsM := hf_r ▸ by
    dsimp only [routerRoundEval]
    split_ifs with h1 <;> exact (Fin.isLt _).trans_eq
      (congrArg (2 ^ ·) (by first | exact hdt_out h1 | exact htri_out h1))
  obtain ⟨hu_mod, hu_div⟩ := pack_unpack_roundtrip (q := c.node) (stepCoord_xor_lt hf_lt)
  obtain ⟨hq_mod, hq_div⟩ := pack_unpack_roundtrip (q := c.quot) hprimR_rem
  have hxR_rec := mask_split_pow_shiftLeft xR sp.childIdTemplate.sOut
  have hc_rec := mask_split_pow_shiftLeft c.id sp.branchBitsM
  set f_id := (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut
    (extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs
      tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem) ⟨primR, hprimR_lt⟩).val
  have hu_off : sp.parentBaseBitOff + (u_next >>> sp.branchBitsM) * sp.parentNodeSeedBits +
      sp.parentIdSeedBits = rOff := by
    dsimp only [u_next, rOff]
    rw [hu_div]
  have hxR_eq : (xR &&& (2 ^ sp.childIdTemplate.sOut - 1)) +
      (((c.quot <<< sp.remBitsM) + primR) &&& (2 ^ sp.remBitsM - 1)) <<<
        sp.childIdTemplate.sOut = xR := by
    dsimp only [primR]
    rw [hq_mod, hxR_rec]
  have hInv := stepCoordInvGenProg_framedTriple (U_R := U_R) (sp := sp)
    (c := ⟨u_next, (xR &&& (2 ^ sp.childIdTemplate.sOut - 1)) ^^^ f_id,
      (c.quot <<< sp.remBitsM) + primR⟩)
    (hrem_lt := hq_mod.symm ▸ hprimR_lt) (hvpI := hvpI.with_frontier hfr₁.symm.le)
    (htabI := htab₁) (hq_mod.symm ▸ hprimR_fit) (hq_mod.symm ▸ hprimR_deg) hfit_degI
    (xR &&& (2 ^ sp.childIdTemplate.sOut - 1))
    (by
      dsimp only
      rw [hθI, show (⟨_, hq_mod.symm ▸ hprimR_lt⟩ : Fin U_I) = ⟨primR, hprimR_lt⟩ from
          Fin.ext hq_mod,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hxR_eq.symm ▸ hxR_lt) (by simpa only [hu_off] using hr₁')
    (fun h0 => hxR_eq.symm ▸ hxR_fit h0) (fun h0 => hxR_eq.symm ▸ hxR_deg h0)
    hdisj_rstream hdisj_rclmul hwf₁
  refine (hInv.frame_mono (by simpa only [hu_off] using (Set.union_comm _ _).subset)).mono
    le_rfl fun r t ⟨hr_res, hfr, hwf⟩ => ⟨hr_res ▸ ?_, hfr.trans hfr₁, hwf⟩
  have hf0_eq := hr.eval_eq_of_modifies (hr.w_pos hwf₀) hmod₁ hdisj_sR ⟨xR, hxR_lt⟩
  dsimp only
  rw [setRouterBitOff_eval_congr sp.routerTemplate (z₂ := ⟨xR, hxR_lt⟩) hu_off
      (by simpa only [hq_mod] using hxR_rec) hr.deg_eq,
    hf0_eq, ← hf_r, hu_div, hq_div, hu_mod, hq_mod, hxR_rec, Nat.xor_assoc, Nat.xor_self,
    Nat.xor_zero, hc_rec]

/-! ## Section 3: Refinement of `TreeRouting.lean` coordinate equivalences -/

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
  have hn_eq : c'.node = (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)).1 := by
    rw [show c'.node = (seeds.stepCoordEquiv h1 hm c).node from rfl,
      TreeSchedule.SeedAssignment.stepCoordEquiv_apply]
    exact hap.1
  have hu : c'.node.val = (c.node.val <<< P.branchBits (k + 1)) +
      ((c.id.val &&& (2 ^ P.branchBits (k + 1) - 1)) ^^^
        (P.routerRound (k + 1) rSeed ⟨xR_val, stepCoord_xR_lt h1 hm c⟩).val) := by
    rw [hn_eq, seeds.routeIdToPrimEquiv_fst h1 hm hsL hRight (c.node, c.id), hr_seed,
      P.val_childNodeEquiv, FeistelPerm.val_feistelHead]
    congr 2
    · simp only [FeistelPerm.bitDomainEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        FeistelPerm.val_mixedDomainEquiv_fst, FeistelQuotient.keyLow,
        Nat.and_two_pow_sub_one_eq_mod]
    · congr 2
      ext
      simp only [xR_val, FeistelPerm.bitDomainEquiv, Equiv.trans_apply, finCongr_apply,
        Fin.val_cast, FeistelPerm.val_mixedDomainEquiv_snd, FeistelQuotient.keyQuotient,
        Nat.shiftRight_eq_div_pow]
  have hsplit := seeds.routeIdToPrimEquiv_snd h1 hm (c.node, c.id)
  have hid : c'.id.val = (xR_val &&& (2 ^ P.idBits (k + 2) - 1)) ^^^
      (FeistelPerm.idCompressorRound (P.idBits (k + 2)) (P.idCompRightUniv (k + 2))
        idSeed ⟨primR_val, stepCoord_primR_lt h1 hm c⟩).val := by
    have h_id := (congrArg TreeSchedule.LevelCoord.id
      (seeds.stepCoordEquiv_apply h1 hm c)).trans hap.2.1
    rw [show c'.id = (seeds.stepCoordEquiv h1 hm c).id from rfl, h_id]
    have hm1' : P.idSeedOfNodeSeed (seeds.seed (k + 2) hm c'.node) = idSeed := by
      rw [hm1_seed]
      dsimp only [extractNodeSeed, TreeSchedule.idSeedOfNodeSeed]
      split_ifs <;> rfl
    simp only [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
      FeistelPerm.val_feistelHead]
    rw [← hn_eq, hm1',
      show (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)).2.1.val =
        xR_val &&& (2 ^ P.idBits (k + 2) - 1) from hsplit.1,
      show (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)).2.2 =
        ⟨primR_val, stepCoord_primR_lt h1 hm c⟩ from Fin.ext hsplit.2]
  have hq : c'.quot.val = (c.quot.val <<< P.remBits (k + 1)) + primR_val := by
    have hq_lhs := congrArg (fun x => (TreeSchedule.LevelCoord.quot x).val)
      (seeds.stepCoordEquiv_apply h1 hm c)
    have hq_merge := (TreeSchedule.SeedAssignment.val_quotMergeEquiv h1 c.quot
      (seeds.primSuccToIdRemEquiv h1 hm
        (seeds.routeIdToPrimEquiv h1 hm (c.node, c.id))).2.2).trans
      (congrArg _ (hap.2.2.trans hsplit.2))
    exact hq_lhs.trans hq_merge
  exact ⟨hu, hid, hq⟩

/-- `stepCoordFwdGenProg` refines `TreeSchedule.SeedAssignment.stepCoordEquiv` on seeds extracted
via `extractNodeSeed`. -/
theorem stepCoordFwdGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth)
    {streamBase n_clmul w totalBitsR totalBitsI : ℕ} {sp : StepCoordParams}
    {c : P.LevelCoord m} {s₀ : Memory.State}
    (hbm : sp.branchBitsM = P.branchBits m) (hrm : sp.remBitsM = P.remBits m)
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
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w sp.routerTemplate)
        (triStreamSet w totalBitsI sp.childIdTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w sp.routerTemplate) (triClmulSet w sp.childIdTemplate)) :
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
  have hr_val := routerLevelLayout_valid hR_lay
  have hxR_lt : c.id.val >>> sp.branchBitsM < P.routerRightUniv m :=
    hbm ▸ stepCoord_xR_lt h1 hm c
  have hprimR_lt : (c.id.val >>> P.branchBits m) >>> P.idBits (m + 1) <
      P.idCompRightUniv (m + 1) := stepCoord_primR_lt h1 hm c
  have hf_r_eq := routerRound_eq_extractRouterSeed (mem := s₀.mem) hR_lay.toRouterLevelAgree
    hr_val.deg_eq ⟨c.id.val >>> sp.branchBitsM, hxR_lt⟩
  have hid_comp := idCompressor_eq_extractIdSeed (w := w) (mem := s₀.mem)
    hI_lay.toTrinomialLevelAgree hI_lay.vp.two_mul_halfLimbs_mul_cEff
    ⟨(c.id.val >>> P.branchBits m) >>> P.idBits (m + 1), hprimR_lt⟩
  have hu_eq' : c.node.val <<< sp.branchBitsM +
      ((c.id.val &&& (2 ^ sp.branchBitsM - 1)) ^^^
        (P.routerRound m (extractRouterSeed P m streamBase
          (sp.parentBaseBitOff + c.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits)
          n_clmul w s₀.mem) ⟨c.id.val >>> sp.branchBitsM, hxR_lt⟩).val) = c'.node.val := by
    simp only [hbm, hpis]
    exact hu_eq.symm
  have his : sp.childIdTemplate.sOut = P.idBits (m + 1) := hI_lay.sOut_eq
  have hft := stepCoordFwdGenProg_framedTriple (sp := sp)
    (c := ⟨c.node.val, c.id.val, c.quot.val⟩) (hxR_lt := hxR_lt)
    hr_val (fun _ => hxR_fit)
    (fun _ => hbm.symm ▸ lt_two_pow_trinomialDeg (stepCoord_xR_lt h1 hm c))
    _ hf_r_eq (hu_eq'.symm ▸ hI_lay.vp) hI_lay.tab (hbm ▸ his ▸ hprimR_lt)
    (hxR_fit.of_le (Nat.shiftRight_le _ _))
    (lt_two_pow_trinomialDeg (hbm ▸ his ▸ hprimR_lt))
    (idLevelLayout_fit_deg hI_lay) hwf₀ hdisj_stream hdisj_clmul
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  rw [hr, LevelCoordWord.mk.injEq]
  refine ⟨hu_eq', ?_, ?_⟩
  · dsimp only
    dsimp only at hid_comp
    have hθ := congrArg (fun u => extractTrinomialSeed sp.childIdTemplate.streamBase
        (sp.childBaseBitOff + u * sp.childNodeSeedBits) sp.childIdTemplate.cEff
        sp.childIdTemplate.halfLimbs sp.childIdTemplate.kDeg
        (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1))) w
        hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) hu_eq'
    have hfin : (⟨(c.id.val >>> sp.branchBitsM) >>> sp.childIdTemplate.sOut,
        hbm ▸ his ▸ hprimR_lt⟩ : Fin (P.idCompRightUniv (m + 1))) =
        ⟨(c.id.val >>> P.branchBits m) >>> P.idBits (m + 1), hprimR_lt⟩ :=
      Fin.ext (by
        dsimp only
        rw [hbm, his])
    have htri_eq := congrArg Fin.val (congrArg₂
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv (m + 1)) (P.idBits (m + 1)))
        sp.childIdTemplate.kDeg (P.idCompRightUniv (m + 1)) sp.childIdTemplate.sOut) hθ hfin)
    rw [htri_eq, ← hid_comp, hbm, his, ← hid_eq]
  · dsimp only
    rw [hrm, hbm, his, ← hq_eq]

/-- `stepCoordInvGenProg` refines `(TreeSchedule.SeedAssignment.stepCoordEquiv).symm` on seeds
extracted via `extractNodeSeed`. -/
theorem stepCoordInvGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth)
    {streamBase n_clmul w totalBitsI totalBitsR : ℕ} {sp : StepCoordParams}
    {c' : P.LevelCoord (m + 1)} {s₀ : Memory.State}
    (hbm : sp.branchBitsM = P.branchBits m) (hrm : sp.remBitsM = P.remBits m)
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
    (hdisj_stream :
      Disjoint (triScratchSet w sp.childIdTemplate)
        (routerStreamSet w totalBitsR sp.routerTemplate))
    (hdisj_clmul :
      Disjoint (triScratchSet w sp.childIdTemplate) (routerClmulSet w sp.routerTemplate))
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
  have hfwd : seeds.stepCoordEquiv h1 hm c = c' := (seeds.stepCoordEquiv h1 hm).apply_symm_apply c'
  obtain ⟨hu_eq, hid_eq, hq_eq⟩ := stepCoord_fwd_coords seeds h1 hm c hm_seed
    (by simpa only [hfwd] using hm1_seed)
  rw [hfwd] at hu_eq hid_eq hq_eq
  have hr_val := routerLevelLayout_valid hR_lay
  have hxR_lt := stepCoord_xR_lt h1 hm c
  have hprimR_lt := stepCoord_primR_lt h1 hm c
  have hprimR_rem : (c.id.val >>> P.branchBits m) >>> P.idBits (m + 1) < 2 ^ P.remBits m := by
    simpa only [TreeSchedule.idCompRightUniv, ite_eq_right (by omega : ¬m + 1 ≤ 1),
      show m + 1 - 1 = m from by omega] using hprimR_lt
  obtain ⟨hq_mod, hq_div⟩ := pack_unpack_roundtrip (q := c.quot.val) hprimR_rem
  obtain ⟨-, hu_div⟩ := pack_unpack_roundtrip (q := c.node.val) (stepCoord_xor_lt (Fin.isLt _))
  have hrem_eq : c'.quot.val &&& (2 ^ sp.remBitsM - 1) =
      (c.id.val >>> P.branchBits m) >>> P.idBits (m + 1) := by rw [hq_eq, hrm, hq_mod]
  have hqc_eq : c'.quot.val >>> sp.remBitsM = c.quot.val := by rw [hq_eq, hrm, hq_div]
  have hum_eq : c'.node.val >>> sp.branchBitsM = c.node.val := by rw [hu_eq, hbm, hu_div]
  have his : sp.childIdTemplate.sOut = P.idBits (m + 1) := hI_lay.sOut_eq
  have hxR_rec : ((c.id.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1)) +
      ((c'.quot.val &&& (2 ^ sp.remBitsM - 1)) <<< sp.childIdTemplate.sOut) =
      c.id.val >>> P.branchBits m := by
    rw [hrem_eq, his]
    exact mask_split_pow_shiftLeft _ _
  have hrem_lt := hrem_eq ▸ hprimR_lt
  have hft := stepCoordInvGenProg_framedTriple (totalBitsR := totalBitsR) (sp := sp)
    (c := ⟨c'.node.val, c'.id.val, c'.quot.val⟩) (hrem_lt := hrem_lt)
    hI_lay.vp hI_lay.tab (hrem_eq ▸ hbm ▸ hxR_fit.of_le (Nat.shiftRight_le _ _))
    (lt_two_pow_trinomialDeg hrem_lt) (idLevelLayout_fit_deg hI_lay)
    ((c.id.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1))
    (by
      dsimp only
      rw [hid_eq, show (⟨_, hprimR_lt⟩ : Fin (P.idCompRightUniv (m + 1))) = ⟨_, hrem_lt⟩ from
          Fin.ext hrem_eq.symm,
        idCompressor_eq_extractIdSeed (w := w) (mem := s₀.mem) hI_lay.toTrinomialLevelAgree
          hI_lay.vp.two_mul_halfLimbs_mul_cEff ⟨_, hrem_lt⟩,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hxR_rec.symm ▸ hxR_lt) (by simpa only [hum_eq] using hr_val)
    (fun _ => by
      dsimp only
      rwa [hxR_rec, ← hbm])
    (fun _ => by
      dsimp only
      rw [hxR_rec]
      exact lt_two_pow_trinomialDeg hxR_lt)
    hdisj_stream hdisj_clmul hwf₀
  refine (hft.frame_mono (by simpa only [hum_eq] using subset_rfl)).mono le_rfl
    fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hf_r_eq := routerRound_eq_extractRouterSeed (mem := s₀.mem) hR_lay.toRouterLevelAgree
    hr_val.deg_eq ⟨c.id.val >>> P.branchBits m, hxR_lt⟩
  rw [hr, LevelCoordWord.mk.injEq]
  refine ⟨hum_eq, ?_, hqc_eq⟩
  dsimp only
  rw [setRouterBitOff_eval_congr sp.routerTemplate (z₂ := ⟨_, hxR_lt⟩) (by rw [hum_eq])
      hxR_rec hr_val.deg_eq,
    ← hf_r_eq, hpis, hu_eq, hbm,
    (pack_unpack_roundtrip (q := c.node.val) (stepCoord_xor_lt (Fin.isLt _))).1,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_rec,
    mask_split_pow_shiftLeft c.id.val (P.branchBits m)]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

end
