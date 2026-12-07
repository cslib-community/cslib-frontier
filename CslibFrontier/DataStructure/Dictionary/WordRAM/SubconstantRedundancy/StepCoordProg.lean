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
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Bidirectional Coordinate Steps and Node-Seed Sampling on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Builds on `RouterEvalProg`, `TrinomialEvalProg`, and `BitstreamSample`:

1. **Level `0 ↔ 1` conversion (`primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`)**:
   implements the Word-RAM `0 ↔ 1` bit-slicing, router evaluation, and ID-compressor steps
   (matching the `primZeroToOneEquiv.trans primOneToCoordOneEquiv` layout without forming
   multi-word `xL + 2 ^ s₀ * xR`), certified with `Memory.FramedTriple` and parameter-free
   `Realizes .exact`.
2. **Bidirectional edge `m ↔ m + 1` steps (`stepCoordFwdGenProg`, `stepCoordInvGenProg`)**:
   implements the forward and inverse `m ↔ m + 1` coordinate transitions over the 36-word
   `StepCoordParams` bundle, certified with `Memory.FramedTriple` and parameter-free
   `Realizes .exact`.
3. **Node-seed sampling law (`sampleNodeSeed_law`)**: connects `sampleBitsLoop` to
   `PMF.uniformOfFintype (P.NodeSeed ℓ)` under `extractNodeSeed`.

Specialization to `TreeSchedule` / `SeedAssignment` equivalences follows in the integration
layer.

## Main definitions

* `PrimZeroOneParams`, `primZeroToCoordOneGenProg`, `PrimZeroToCoordOnePre`,
  `coordOneToPrimZeroGenProg`, `CoordOneToPrimZeroPre`: 31-word level `0 ↔ 1` parameter bundle,
  forward/inverse programs, and safety domains.
* `StepCoordParams`, `setRouterBitOff`, `stepCoordFwdGenProg`, `StepCoordFwdPre`,
  `stepCoordInvGenProg`, `StepCoordInvPre`: 36-word edge `m ↔ m + 1` parameter bundle, bit-offset
  updater, bidirectional step programs, and safety domains.

## Main results

* `primZeroToCoordOneGenProg_framedTriple`, `realizes_primZeroToCoordOneGen`,
  `coordOneToPrimZeroGenProg_framedTriple`, `realizes_coordOneToPrimZeroGen`: framed
  correctness-and-cost and parameter-free `Realizes .exact` certificates for `0 ↔ 1`.
* `stepCoordFwdGenProg_framedTriple`, `realizes_stepCoordFwdGen`,
  `stepCoordInvGenProg_framedTriple`, `realizes_stepCoordInvGen`: framed correctness-and-cost and
  parameter-free `Realizes .exact` certificates for `m ↔ m + 1`.
* `sampleNodeSeed_law`: uniform distribution law for `sampleBitsLoop` under `extractNodeSeed`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

private theorem framedTriple_seq2 {w c₁ c₂ : ℕ} {α β γ : Type} {s₀ : Memory.State}
    {S₁ S₂ : Set ℕ} {p₁ : Memory.Prog α} {p₂ : α → Memory.Prog β}
    {P₁ : α → Prop} {P₂ : β → Prop} {out : α → β → γ} {res : γ}
    (hout : ∀ r₁, P₁ r₁ → ∀ r₂, P₂ r₂ → out r₁ r₂ = res)
    (h₁ : Memory.FramedTriple w s₀ p₁ c₁ S₁
      fun r t => P₁ r ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (h₂ : ∀ t₁ r₁, t₁ = (Memory.spec 0).clientState s₀ p₁ → P₁ r₁ →
      Memory.FramedTriple w t₁ (p₂ r₁) c₂ S₂
        fun r t => P₂ r ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    Memory.FramedTriple w s₀
      (do
        let r₁ ← p₁
        let r₂ ← p₂ r₁
        pure (out r₁ r₂)) (c₁ + c₂) (S₁ ∪ S₂)
      fun r t => r = res ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have h₁' := (framedTriple_with_realization h₁).frame_mono (Set.subset_union_left (t := S₂))
  refine h₁'.call (c₂ := c₂) subset_rfl fun r₁ t₁ ⟨_, hs₁, hr₁, hfr₁, hwf₁⟩ _ => ?_
  have h₂' := (h₂ t₁ r₁ hs₁ hr₁).frame_mono (Set.subset_union_right (s := S₁))
  refine (Nat.add_zero c₂) ▸
    h₂'.call (c₂ := 0) subset_rfl fun r₂ t₂ ⟨hr₂, hfr₂, hwf₂⟩ _ => ?_
  exact Memory.FramedTriple.pure ⟨hout r₁ hr₁ r₂ hr₂, hfr₂.trans hfr₁, hwf₂⟩

/-- Minimal 5-field runtime parameter record for level `0 ↔ 1` conversion (drops redundant
`maskId1` since `(1 <<< idBits1) - 1` fits in `w` bits). -/
structure PrimZeroOneParams where
  /-- Top-level (`ℓ = 0`) router parameters. -/
  topRouter : RouterEvalParams
  /-- Starting bit offset of level-1 node seeds in `streamBase`. -/
  lvl1BaseBitOff : ℕ
  /-- Bit width `P.nodeHashSeedBits 1` per level-1 node. -/
  lvl1NodeSeedBits : ℕ
  /-- `P.idBits 1`. -/
  idBits1 : ℕ
  /-- Level-1 ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden at
  runtime). -/
  idTriTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 31-word register encoding of `PrimZeroOneParams`. -/
word_enc_structure encPrimZeroOneParams : PrimZeroOneParams where
  topRouter : encRouterEvalParams, lvl1BaseBitOff : wordWords,
  lvl1NodeSeedBits : wordWords, idBits1 : wordWords,
  idTriTemplate : encTrinomialEvalParams

instance : WordEncoding PrimZeroOneParams := ⟨31, encPrimZeroOneParams⟩

/-- Forward `0 → 1` routing step `(xL, xR) ↦ ((u₁, id₁), q₁)`. -/
def primZeroToCoordOneGenProg :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (p, (xL, xR)) => do
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    let u1 := xL ^^^ f0
    let twoPowId ← pure (1 <<< p.idBits1)
    let maskId1 ← pure (twoPowId - 1)
    let primL := xR &&& maskId1
    let primR := xR >>> p.idBits1
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (id1, q1) ← idCompressorGenProg (tp1, (primL, primR))
    pure ((u1, id1), q1)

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

/-- `Memory.FramedTriple` specification of `primZeroToCoordOneGenProg`. -/
theorem primZeroToCoordOneGenProg_framedTriple {w xL xR cR cI : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} {SR SI : Set ℕ} {f0 f1 : ℕ}
    (hR : Memory.FramedTriple w s₀ (routerRoundGenProg (p.topRouter, xR)) cR SR
      fun r t => r = f0 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hI : ∀ t₁, t₁ = (Memory.spec 0).clientState s₀ (routerRoundGenProg (p.topRouter, xR)) →
      let childOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits
      let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
      Memory.FramedTriple w t₁ (idCompressorGenProg (tp1, (xR &&& (2 ^ p.idBits1 - 1),
          xR >>> p.idBits1))) cI SI fun r t =>
        r = (f1, xR >>> p.idBits1) ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL, xR))) (cR + cI) (SR ∪ SI)
      fun r t =>
        r = ((xL ^^^ f0, f1), xR >>> p.idBits1) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold primZeroToCoordOneGenProg
  dsimp only
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  exact framedTriple_seq2
    (P₁ := fun r => r = f0) (P₂ := fun r => r = (f1, xR >>> p.idBits1))
    (p₂ := fun r0 => idCompressorGenProg
      ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ r0) * p.lvl1NodeSeedBits },
        (xR &&& (2 ^ p.idBits1 - 1), xR >>> p.idBits1)))
    (out := fun r0 r1 => ((xL ^^^ r0, r1.1), r1.2))
    (fun r0 hr0 r1 hr1 => by rw [hr0, hr1])
    hR (fun t₁ r0 ht₁ hr0 => hr0 ▸ hI t₁ ht₁)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`primZeroToCoordOneGenProg`. -/
theorem realizes_primZeroToCoordOneGen :
    Realizes .exact primZeroToCoordOneGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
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

/-- Inverse `1 → 0` routing step `((u₁, id₁), q₁) ↦ (xL, xR)` without forming
`xL + 2 ^ s₀ * xR`. -/
def coordOneToPrimZeroGenProg :
    PrimZeroOneParams × ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (p, ((u1, id1), q1)) => do
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (primL, _) ← idCompressorGenProg (tp1, (id1, q1))
    let xR := primL + (q1 <<< p.idBits1)
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    pure (u1 ^^^ f0, xR)

/-- Safety domain for `coordOneToPrimZeroGenProg`. -/
@[expose] def CoordOneToPrimZeroPre (w : ℕ) :
    PrimZeroOneParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (p, ((u1, id1), q1)), s =>
    p.idBits1 < w ∧ Fits w (q1 <<< p.idBits1) ∧
    Fits w (p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits) ∧
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    IdCompressorPre w (tp1, (id1, q1)) s ∧
    ∀ primL,
      primL = ((Memory.spec 0).clientResult s (idCompressorGenProg (tp1, (id1, q1)))).1 →
      Fits w (primL + (q1 <<< p.idBits1)) ∧
      RouterRoundPre w (p.topRouter, primL + (q1 <<< p.idBits1))
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (id1, q1)))) ∧
      Fits w (u1 ^^^ (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (id1, q1))))
        (routerRoundGenProg (p.topRouter, primL + (q1 <<< p.idBits1))))

/-- `Memory.FramedTriple` specification of `coordOneToPrimZeroGenProg`. -/
theorem coordOneToPrimZeroGenProg_framedTriple {w u1 id1 q1 cI cR : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} {SI SR : Set ℕ} {primL f0 : ℕ}
    (hI :
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
      Memory.FramedTriple w s₀ (idCompressorGenProg (tp1, (id1, q1))) cI SI
        fun r t => r.1 = primL ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hR : ∀ t₁,
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
      t₁ = (Memory.spec 0).clientState s₀ (idCompressorGenProg (tp1, (id1, q1))) →
      Memory.FramedTriple w t₁ (routerRoundGenProg (p.topRouter, primL + (q1 <<< p.idBits1)))
        cR SR fun r t => r = f0 ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    Memory.FramedTriple w s₀ (coordOneToPrimZeroGenProg (p, ((u1, id1), q1))) (cI + cR)
      (SI ∪ SR) fun r t =>
        r = (u1 ^^^ f0, primL + (q1 <<< p.idBits1)) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold coordOneToPrimZeroGenProg
  dsimp only
  simp only [Nat.shiftLeft_eq]
  exact framedTriple_seq2
    (P₁ := fun r : ℕ × ℕ => r.1 = primL) (P₂ := fun r : ℕ => r = f0)
    (p₂ := fun pL : ℕ × ℕ => routerRoundGenProg (p.topRouter, pL.1 + q1 * 2 ^ p.idBits1))
    (out := fun (pL : ℕ × ℕ) (r0 : ℕ) => (u1 ^^^ r0, pL.1 + q1 * 2 ^ p.idBits1))
    (fun (pL : ℕ × ℕ) hpL r0 hr0 => by rw [hpL, hr0])
    hI (fun t₁ (pL : ℕ × ℕ) ht₁ hpL => by
      rw [hpL]
      simpa only [Nat.shiftLeft_eq, one_mul] using hR t₁ ht₁)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`coordOneToPrimZeroGenProg`. -/
theorem realizes_coordOneToPrimZeroGen :
    Realizes .exact coordOneToPrimZeroGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CoordOneToPrimZeroPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨p, ⟨⟨u1, id1⟩, q1⟩⟩
    obtain ⟨hid1_lt, hq_sh, hoff_fit, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hr_pre, hxL_fit⟩ := hcont _ rfl)
  all_goals trivial

/-- Minimal 10-field runtime parameter record for bidirectional edge `m ↔ m + 1` coordinate steps
(`1 ≤ m < depth`). Drops redundant `maskBranchM`, `maskIdSucc`, and `maskRemM` because
`branchBitsM < w`, `idBitsSucc < w`, and `remBitsM < w` hold throughout. -/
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

/-- Forward edge `m → m + 1` coordinate step `((u_m, id_m), q_m) ↦ ((u_next, id_next), q_next)`. -/
def stepCoordFwdGenProg : StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (sp, ((u_m, id_m), q_m)) => do
    let twoPowBM ← pure (1 <<< sp.branchBitsM)
    let maskBM ← pure (twoPowBM - 1)
    let xL := id_m &&& maskBM
    let xR := id_m >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let f_r ← routerRoundGenProg (rp, xR)
    let b := xL ^^^ f_r
    let u_next := (u_m <<< sp.branchBitsM) + b
    let twoPowIS ← pure (1 <<< sp.idBitsSucc)
    let maskIS ← pure (twoPowIS - 1)
    let primL := xR &&& maskIS
    let primR := xR >>> sp.idBitsSucc
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (id_next, _) ← idCompressorGenProg (tp_id, (primL, primR))
    let q_next := (q_m <<< sp.remBitsM) + primR
    pure ((u_next, id_next), q_next)

/-- Safety domain for `stepCoordFwdGenProg`. -/
@[expose] def StepCoordFwdPre (w : ℕ) :
    StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (sp, ((u_m, id_m), q_m)), s =>
    sp.branchBitsM < w ∧ sp.idBitsSucc < w ∧
    Fits w ((q_m <<< sp.remBitsM) + ((id_m >>> sp.branchBitsM) >>> sp.idBitsSucc)) ∧
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    Fits w rOff ∧
    let rp := setRouterBitOff sp.routerTemplate rOff
    let xL := id_m &&& (2 ^ sp.branchBitsM - 1)
    let xR := id_m >>> sp.branchBitsM
    RouterRoundPre w (rp, xR) s ∧
    ∀ u_next, u_next = (u_m <<< sp.branchBitsM) +
        (xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (rp, xR))) →
      Fits w u_next ∧ Fits w (sp.childBaseBitOff + u_next * sp.childNodeSeedBits) ∧
      IdCompressorPre w
        ({ sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits },
          (xR &&& (2 ^ sp.idBitsSucc - 1), xR >>> sp.idBitsSucc))
        ((Memory.spec 0).clientState s (routerRoundGenProg (rp, xR)))

/-- `Memory.FramedTriple` specification of `stepCoordFwdGenProg`. -/
theorem stepCoordFwdGenProg_framedTriple {w u_m id_m q_m cR cI : ℕ} {sp : StepCoordParams}
    {s₀ : Memory.State} {SR SI : Set ℕ} {f_r id_next : ℕ}
    (hR :
      let xR := id_m >>> sp.branchBitsM
      let rp := setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
      Memory.FramedTriple w s₀ (routerRoundGenProg (rp, xR)) cR SR
        fun r t => r = f_r ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hI : ∀ t₁,
      let xL := id_m &&& (2 ^ sp.branchBitsM - 1)
      let xR := id_m >>> sp.branchBitsM
      let rp := setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
      let u_next := (u_m <<< sp.branchBitsM) + (xL ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      t₁ = (Memory.spec 0).clientState s₀ (routerRoundGenProg (rp, xR)) →
      Memory.FramedTriple w t₁
        (idCompressorGenProg (tp_id, (xR &&& (2 ^ sp.idBitsSucc - 1), xR >>> sp.idBitsSucc)))
        cI SI fun r t => r.1 = id_next ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    let u_next := (u_m <<< sp.branchBitsM) + ((id_m &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
    let q_next := (q_m <<< sp.remBitsM) + ((id_m >>> sp.branchBitsM) >>> sp.idBitsSucc)
    Memory.FramedTriple w s₀ (stepCoordFwdGenProg (sp, ((u_m, id_m), q_m))) (cR + cI)
      (SR ∪ SI) fun r t =>
        r = ((u_next, id_next), q_next) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold stepCoordFwdGenProg
  dsimp only
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  exact framedTriple_seq2
    (P₁ := fun r : ℕ => r = f_r) (P₂ := fun r : ℕ × ℕ => r.1 = id_next)
    (p₂ := fun r0 : ℕ => idCompressorGenProg
      ({ sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff +
            (u_m * 2 ^ sp.branchBitsM + ((id_m &&& 2 ^ sp.branchBitsM - 1) ^^^ r0)) *
              sp.childNodeSeedBits },
        ((id_m >>> sp.branchBitsM) &&& 2 ^ sp.idBitsSucc - 1,
          (id_m >>> sp.branchBitsM) >>> sp.idBitsSucc)))
    (out := fun (r0 : ℕ) (r1 : ℕ × ℕ) =>
      ((u_m * 2 ^ sp.branchBitsM + ((id_m &&& 2 ^ sp.branchBitsM - 1) ^^^ r0), r1.1),
        q_m * 2 ^ sp.remBitsM + (id_m >>> sp.branchBitsM) >>> sp.idBitsSucc))
    (fun r0 hr0 (r1 : ℕ × ℕ) hr1 => by rw [hr0, hr1])
    hR (fun t₁ r0 ht₁ hr0 => by
      rw [hr0]
      simpa only [Nat.shiftLeft_eq, one_mul] using hI t₁ ht₁)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`stepCoordFwdGenProg`. -/
theorem realizes_stepCoordFwdGen :
    Realizes .exact stepCoordFwdGenProg
      (WordEncoding.encode (α := StepCoordParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      StepCoordFwdPre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen]
  all_goals (
    rcases d with ⟨sp, ⟨⟨u_m, id_m⟩, q_m⟩⟩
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

/-- Inverse edge `m + 1 → m` coordinate step `((u_next, id_next), q_next) ↦ ((u_m, id_m), q_m)`.
-/
def stepCoordInvGenProg : StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (sp, ((u_next, id_next), q_next)) => do
    let twoPowRM ← pure (1 <<< sp.remBitsM)
    let maskRM ← pure (twoPowRM - 1)
    let rem_m := q_next &&& maskRM
    let q_m := q_next >>> sp.remBitsM
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (primL, _) ← idCompressorGenProg (tp_id, (id_next, rem_m))
    let xR := primL + (rem_m <<< sp.idBitsSucc)
    let twoPowBM ← pure (1 <<< sp.branchBitsM)
    let maskBM ← pure (twoPowBM - 1)
    let b := u_next &&& maskBM
    let u_m := u_next >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let f_r ← routerRoundGenProg (rp, xR)
    let xL := b ^^^ f_r
    let id_m := xL + (xR <<< sp.branchBitsM)
    pure ((u_m, id_m), q_m)

/-- Safety domain for `stepCoordInvGenProg`. -/
@[expose] def StepCoordInvPre (w : ℕ) :
    StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (sp, ((u_next, id_next), q_next)), s =>
    sp.branchBitsM < w ∧ sp.remBitsM < w ∧
    Fits w ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc) ∧
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    Fits w cOff ∧
    let u_m := u_next >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    Fits w rOff ∧
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    IdCompressorPre w (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1))) s ∧
    ∀ primL, primL = ((Memory.spec 0).clientResult s
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1))))).1 →
      let xR := primL + ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
      let rp := setRouterBitOff sp.routerTemplate rOff
      let s1 := (Memory.spec 0).clientState s
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1))))
      Fits w xR ∧ Fits w (xR <<< sp.branchBitsM) ∧
      RouterRoundPre w (rp, xR) s1 ∧
      Fits w (((u_next &&& (2 ^ sp.branchBitsM - 1)) ^^^
        (Memory.spec 0).clientResult s1 (routerRoundGenProg (rp, xR))) +
        (xR <<< sp.branchBitsM))

/-- `Memory.FramedTriple` specification of `stepCoordInvGenProg`. -/
theorem stepCoordInvGenProg_framedTriple {w u_next id_next q_next cI cR : ℕ}
    {sp : StepCoordParams} {s₀ : Memory.State} {SI SR : Set ℕ} {primL f_r : ℕ}
    (hI :
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      Memory.FramedTriple w s₀
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1)))) cI SI
        fun r t => r.1 = primL ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hR : ∀ t₁,
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      let xR := primL + ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
      let u_m := u_next >>> sp.branchBitsM
      let rp := setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
      t₁ = (Memory.spec 0).clientState s₀
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1)))) →
      Memory.FramedTriple w t₁ (routerRoundGenProg (rp, xR)) cR SR
        fun r t => r = f_r ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    let u_m := u_next >>> sp.branchBitsM
    let xR := primL + ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
    let id_m := ((u_next &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r) + (xR <<< sp.branchBitsM)
    Memory.FramedTriple w s₀ (stepCoordInvGenProg (sp, ((u_next, id_next), q_next))) (cI + cR)
      (SI ∪ SR) fun r t =>
        r = ((u_m, id_m), q_next >>> sp.remBitsM) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold stepCoordInvGenProg
  dsimp only
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  let u_m := u_next >>> sp.branchBitsM
  let rp := setRouterBitOff sp.routerTemplate
    (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
  exact framedTriple_seq2
    (P₁ := fun r : ℕ × ℕ => r.1 = primL) (P₂ := fun r : ℕ => r = f_r)
    (p₂ := fun pL : ℕ × ℕ =>
      routerRoundGenProg (rp, pL.1 + (q_next &&& 2 ^ sp.remBitsM - 1) * 2 ^ sp.idBitsSucc))
    (out := fun (pL : ℕ × ℕ) (r0 : ℕ) =>
      ((u_m, ((u_next &&& 2 ^ sp.branchBitsM - 1) ^^^ r0) +
          (pL.1 + (q_next &&& 2 ^ sp.remBitsM - 1) * 2 ^ sp.idBitsSucc) * 2 ^ sp.branchBitsM),
        q_next >>> sp.remBitsM))
    (fun (pL : ℕ × ℕ) hpL r0 hr0 => by rw [hpL, hr0])
    hI (fun t₁ (pL : ℕ × ℕ) ht₁ hpL => by
      rw [hpL]
      simpa only [Nat.shiftLeft_eq, one_mul] using hR t₁ ht₁)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`stepCoordInvGenProg`. -/
theorem realizes_stepCoordInvGen :
    Realizes .exact stepCoordInvGenProg
      (WordEncoding.encode (α := StepCoordParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      StepCoordInvPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨sp, ⟨⟨u_next, id_next⟩, q_next⟩⟩
    obtain ⟨hbm_lt, hrm_lt, hrem_sh, hcoff_fit, hrOff, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hxR_sh_fit, hr_pre, hidm_fit⟩ := hcont _ rfl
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

/-- Sampling `P.nodeHashSeedBits ℓ` bits via `sampleBitsLoop` (with `SampleBitEnv` instantiated at
`oneConst = 1`) induces the exact uniform distribution `PMF.uniformOfFintype (P.NodeSeed ℓ)` under
`extractNodeSeed`. -/
theorem sampleNodeSeed_law (P : TreeSchedule) {ℓ streamBase n_clmul w nodeBitOff : ℕ}
    (s₀ : Memory.State) (hw_pos : 0 < w)
    (hcl_id : ℓ ≠ 0 →
      ClmulTabProg.effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      ClmulTabProg.effChunkBits n_clmul
        (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w) :
    let env : SampleBitEnv := ⟨streamBase, w, 1⟩
    (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env (P.nodeHashSeedBits ℓ) nodeBitOff) s₀).map
      fun (_, s') => extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w s'.mem) =
      PMF.uniformOfFintype (P.NodeSeed ℓ) := by
  intro env
  have hcomp :
      (fun p : ℕ × Memory.State =>
        extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w p.2.mem) =
      (nodeSeedBitsEquiv P ℓ) ∘
        fun p : ℕ × Memory.State =>
          extractBits env.streamBase nodeBitOff (P.nodeHashSeedBits ℓ) env.w p.2.mem :=
    funext fun ⟨_, s'⟩ => extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt s'.mem
  rw [hcomp, ← PMF.map_comp,
    sampleBitsLoop_law (env := env) hw_pos rfl (P.nodeHashSeedBits ℓ) nodeBitOff s₀,
    PMF.uniformOfFintype_map_equiv]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

end
