/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Finite Honest-Coin Tape, Monotonic Tracking, and Pivot-Solving Real State Reconstruction

This internal proof-support module defines the finite honest-coin tape `FullTape oc κ`, its four
families of orthogonal coordinate `BoolLens`es (`lensA`, `lensCS`, `lensB`, `lensU`), monotonic
per-slot protocol tracking (`SlotTrack`, `MidTrack`), and the pivot-solving reconstruction `realOf`
mapping `(sim, ideal, track, τ)` to a `RealFlatState`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Finite honest-coin tape `FullTape` and coordinate `BoolLens`es -/

/-- Per-slot honest coin tape holding candidate ROT sender bits `a`, sender Blum coin shares `cS`,
candidate ROT receiver choices `b`, and Stage-1 mask `u`. -/
structure SlotTape (κ : ℕ) : Type where
  /-- Sender's candidate ROT bits `a(rIdx, β)`. -/
  a : Fin (numRots κ) → Bool → Bool
  /-- Sender's Blum coin-flip shares `c^S(pIdx)`. -/
  cS : Fin (numPairs κ) → Bool
  /-- Receiver's candidate ROT choice bits `b(rIdx)`. -/
  b : Fin (numRots κ) → Bool
  /-- Receiver's Stage-1 random mask `U`. -/
  u : Bool

/-- Global finite tape of honest coins across both directions and all `otId < oc`. -/
abbrev FullTape (oc κ : ℕ) : Type := Fin 2 → Fin oc → SlotTape κ

private def slotTapeEquiv (κ : ℕ) :
    SlotTape κ ≃
      (Fin (numRots κ) → Bool → Bool) × (Fin (numPairs κ) → Bool) ×
        (Fin (numRots κ) → Bool) × Bool where
  toFun t := (t.a, t.cS, t.b, t.u)
  invFun
    | (a, cS, b, u) => ⟨a, cS, b, u⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeSlotTape (κ : ℕ) : Fintype (SlotTape κ) :=
  Fintype.ofEquiv _ (slotTapeEquiv κ).symm

private instance instNonemptySlotTape (κ : ℕ) : Nonempty (SlotTape κ) :=
  ⟨⟨fun _ _ => false, fun _ => false, fun _ => false, false⟩⟩

private instance instInhabitedSlotTape (κ : ℕ) : Inhabited (SlotTape κ) :=
  ⟨⟨fun _ _ => false, fun _ => false, fun _ => false, false⟩⟩

/-- Read slot `(sender, otId)` from `τ`, defaulting to `default` when `otId ≥ oc`. -/
private def getSlotTape {oc κ : ℕ} (τ : FullTape oc κ) (sender : Fin 2) (otId : ℕ) : SlotTape κ :=
  if h : otId < oc then τ sender ⟨otId, h⟩ else default

/-- Pointwise update of `FullTape` at slot `(sender, otId)`. -/
private def updateSlotTape {oc κ : ℕ} (τ : FullTape oc κ) (sender : Fin 2) (otId : Fin oc)
    (f : SlotTape κ → SlotTape κ) : FullTape oc κ :=
  Function.update τ sender (Function.update (τ sender) otId (f (τ sender otId)))

private theorem updateSlotTape_self {oc κ : ℕ} (τ : FullTape oc κ) (sender : Fin 2)
    (otId : Fin oc) (f : SlotTape κ → SlotTape κ) :
    updateSlotTape τ sender otId f sender otId = f (τ sender otId) := by
  simp [updateSlotTape]

private theorem updateSlotTape_ne {oc κ : ℕ} (τ : FullTape oc κ) {s s' : Fin 2}
    {o o' : Fin oc} (h : s' ≠ s ∨ o' ≠ o) (f : SlotTape κ → SlotTape κ) :
    updateSlotTape τ s o f s' o' = τ s' o' := by
  unfold updateSlotTape
  by_cases hs : s' = s
  · subst hs
    have ho : o' ≠ o := h.resolve_left (not_not.mpr rfl)
    simp [ho]
  · simp [hs]

private theorem getSlotTape_update_of_ne {oc κ : ℕ} (τ : FullTape oc κ) {s s' : Fin 2}
    {o : Fin oc} {o' : ℕ} (h : s' ≠ s ∨ o' ≠ o.val) (f : SlotTape κ → SlotTape κ) :
    getSlotTape (updateSlotTape τ s o f) s' o' = getSlotTape τ s' o' := by
  unfold getSlotTape
  split_ifs with hlt
  · exact updateSlotTape_ne τ (h.imp id fun hne heq => hne (congrArg Fin.val heq)) f
  · rfl

private theorem updateSlotTape_comp {oc κ : ℕ} (τ : FullTape oc κ) (s : Fin 2) (o : Fin oc)
    (f g : SlotTape κ → SlotTape κ) :
    updateSlotTape (updateSlotTape τ s o f) s o g = updateSlotTape τ s o (g ∘ f) := by
  funext s' o'
  by_cases h : s' = s ∧ o' = o
  · rcases h with ⟨rfl, rfl⟩; simp [updateSlotTape]
  · have hne : s' ≠ s ∨ o' ≠ o := not_and_or.mp h
    rw [updateSlotTape_ne _ hne, updateSlotTape_ne _ hne, updateSlotTape_ne _ hne]

private theorem updateSlotTape_id {oc κ : ℕ} (τ : FullTape oc κ) (s : Fin 2) (o : Fin oc)
    {f : SlotTape κ → SlotTape κ} (hf : f (τ s o) = τ s o) :
    updateSlotTape τ s o f = τ := by
  funext s' o'
  by_cases h : s' = s ∧ o' = o
  · rcases h with ⟨rfl, rfl⟩; simp [updateSlotTape, hf]
  · exact updateSlotTape_ne _ (not_and_or.mp h) f

/-- Coordinate lens for sender candidate ROT bit `a(sender, otId, rIdx, β)`. -/
private def lensA {oc κ : ℕ} (sender : Fin 2) (otId : Fin oc)
    (rIdx : Fin (numRots κ)) (β : Bool) : BoolLens (FullTape oc κ) where
  get τ := (τ sender otId).a rIdx β
  set τ v := updateSlotTape τ sender otId fun t =>
    { t with a := Function.update t.a rIdx (Function.update (t.a rIdx) β v) }
  get_set τ v := by simp [updateSlotTape]
  set_set τ v₁ v₂ := by
    rw [updateSlotTape_comp]
    congr 1; funext t
    simp [Function.update_idem]
  set_get τ := updateSlotTape_id τ sender otId (by
    cases h : τ sender otId; simp [Function.update_eq_self])

/-- Coordinate lens for sender Blum coin-flip share `cS(sender, otId, pIdx)`. -/
private def lensCS {oc κ : ℕ} (sender : Fin 2) (otId : Fin oc)
    (pIdx : Fin (numPairs κ)) : BoolLens (FullTape oc κ) where
  get τ := (τ sender otId).cS pIdx
  set τ v := updateSlotTape τ sender otId fun t => { t with cS := Function.update t.cS pIdx v }
  get_set τ v := by simp [updateSlotTape]
  set_set τ v₁ v₂ := by
    rw [updateSlotTape_comp]; congr 1; funext t; simp [Function.update_idem]
  set_get τ := updateSlotTape_id τ sender otId (by
    cases h : τ sender otId; simp [Function.update_eq_self])

/-- Coordinate lens for receiver candidate ROT choice bit `b(sender, otId, rIdx)`. -/
private def lensB {oc κ : ℕ} (sender : Fin 2) (otId : Fin oc)
    (rIdx : Fin (numRots κ)) : BoolLens (FullTape oc κ) where
  get τ := (τ sender otId).b rIdx
  set τ v := updateSlotTape τ sender otId fun t => { t with b := Function.update t.b rIdx v }
  get_set τ v := by simp [updateSlotTape]
  set_set τ v₁ v₂ := by
    rw [updateSlotTape_comp]; congr 1; funext t; simp [Function.update_idem]
  set_get τ := updateSlotTape_id τ sender otId (by
    cases h : τ sender otId; simp [Function.update_eq_self])

/-- Coordinate lens for receiver Stage-1 random bit `u(sender, otId)`. -/
private def lensU {oc κ : ℕ} (sender : Fin 2) (otId : Fin oc) : BoolLens (FullTape oc κ) where
  get τ := (τ sender otId).u
  set τ v := updateSlotTape τ sender otId fun t => { t with u := v }
  get_set τ v := by simp [updateSlotTape]
  set_set τ v₁ v₂ := by
    rw [updateSlotTape_comp]; rfl
  set_get τ := updateSlotTape_id τ sender otId (by cases h : τ sender otId; rfl)

/-! ### Scratch-slot offset decoding and monotonic per-slot tracking -/

/-- Intra-block offset of scratch slot `id ≥ c` within its `comOTStride κ`-sized OT block. -/
private abbrev slotOff (c κ id : ℕ) : ℕ := (id - c) % comOTStride κ

private theorem slotOff_eq_of_offset {c κ otId off : ℕ} (hoff : off < comOTStride κ) :
    slotOff c κ (otBase c κ otId + off) = off := by
  unfold slotOff otBase
  have hsub : c + otId * comOTStride κ + off - c = comOTStride κ * otId + off := by
    rw [Nat.mul_comm otId]; omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

/-- Monotonic per-slot metadata persisted across all phases (including `.done` and `.aborted`). -/
private structure SlotTrack : Type where
  sCS : ℕ → Bool := fun _ => false
  sCR : ℕ → Bool := fun _ => false
  sDelta : ℕ → Bool := fun _ => false
  sAlign0 : ℕ → Bool := fun _ => false
  sAlign1 : ℕ → Bool := fun _ => false
  sDBit : Bool := false
  sE0 : Bool := false
  sE1 : Bool := false
  sOpenedCoin : ℕ := 0
  sOpenedAlign : ℕ := 1
  sOpenedE : Bool := false
  rFailedAny : Bool := false
  rBadBlock : ℕ → Bool := fun _ => false
  pivot : ℕ → Option ℕ := fun _ => none
  rCoinSent : ℕ := 0
  rAudited : ℕ := 0
  rAudSide : ℕ → Bool := fun _ => false
  rAudB : ℕ → Bool := fun _ => false
  rOpenedDelta : ℕ := 0
  rDelta : ℕ → Bool := fun _ => false
  rAlign0 : ℕ → Bool := fun _ => false
  rAlign1 : ℕ → Bool := fun _ => false
  rOpenedD : Bool := false
  rDBit : Bool := false
  sFailedAny : Bool := false
  sBadBlock : ℕ → Bool := fun _ => false

/-- Global monotonic tracking table indexed by `(sender, otId)`. -/
private abbrev MidTrack : Type := Fin 2 → ℕ → SlotTrack

private def MidTrack.set (tr : MidTrack) (sender : Fin 2) (otId : ℕ) (st : SlotTrack) :
    MidTrack :=
  Function.update tr sender (Function.update (tr sender) otId st)

/-- Remaining unopened cut-and-choose pairs in block `j` given `tr.sOpenedCoin`. -/
private def remFlip (κ : ℕ) (tr : SlotTrack) (j : ℕ) : ℕ :=
  min (privRep κ) ((j + 1) * privRep κ - tr.sOpenedCoin)

/-- Number of bad blocks accumulated against a corrupt receiver. -/
private def rBadCount (κ : ℕ) (tr : SlotTrack) : ℕ :=
  ((Finset.range (majWidth κ)).filter fun j => tr.rBadBlock j = true).card

/-- Number of bad blocks accumulated against a corrupt sender. -/
private def sBadCount (κ : ℕ) (tr : SlotTrack) : ℕ :=
  ((Finset.range (majWidth κ)).filter fun j => tr.sBadBlock j = true).card

/-- Whether any block `j < majWidth κ` finished all `privRep κ` coin flips without a pivot. -/
private def missingPivot (κ : ℕ) (tr : SlotTrack) : Bool :=
  (List.range (majWidth κ)).any fun j => decide (remFlip κ tr j = 0) && (tr.pivot j).isNone

/-- Corrupt-receiver escape condition: no audit failed, yet either `≥ majThreshold κ` bad blocks
occurred or some finished block lacks a privacy pivot. -/
private def escapeRecv (κ : ℕ) (tr : SlotTrack) : Bool :=
  !tr.rFailedAny && (decide (majThreshold κ ≤ rBadCount κ tr) || missingPivot κ tr)

/-- Corrupt-sender escape condition: no audit failed, yet `≥ majThreshold κ` bad blocks occurred. -/
private def escapeSend (κ : ℕ) (tr : SlotTrack) : Bool :=
  !tr.sFailedAny && decide (majThreshold κ ≤ sBadCount κ tr)

/-- Whether corrupt receiver's `fot` choice on `(j, k, side)` is already locked to its committed
`bSlot` bit (guaranteeing the complementary branch `!bCom` can never be queried via `fot`). -/
private def recvSideSafe (sim : ComOTSimState) (c κ : ℕ) (sender : Fin 2)
    (otId j k : ℕ) (side : Bool) : Bool :=
  let rBank := sim.simHCom.hcom.bank (1 - sender)
  let bCom := (rBank.bits (bSlot c κ otId j k side)).getD false
  let st := (sim.simFOT sender ⟨otId, j, k, side⟩).getD {}
  st.receiverChoice == some bCom

/-- Whether corrupt sender's `fot` message on branch `β` disagrees with its committed `aSlot`. -/
private def sideDisagree (sim : ComOTSimState) (c κ : ℕ) (sender : Fin 2)
    (otId j k : ℕ) (side β : Bool) : Bool :=
  let sBank := sim.simHCom.hcom.bank sender
  let aCom := (sBank.bits (aSlot c κ otId j k side β)).getD false
  let st := (sim.simFOT sender ⟨otId, j, k, side⟩).getD {}
  let mVal := match st.senderMsgs with | some msgs => msgs.select β | none => false
  mVal != aCom

/-- Whether corrupt sender's `fot` pair agrees with both committed `a0Slot` and `a1Slot`. -/
private def sideConsistent (sim : ComOTSimState) (c κ : ℕ) (sender : Fin 2)
    (otId j k : ℕ) (side : Bool) : Bool :=
  !sideDisagree sim c κ sender otId j k side false &&
    !sideDisagree sim c κ sender otId j k side true

/-! ### Effective honest bits and pivot-solving reconstruction `realOf` -/

/-- Effective honest sender Blum coin share `c^S_{j,k}`. -/
private def effCS (κ : ℕ) (tr : SlotTrack) (t : SlotTape κ) (pIdx : ℕ) : Bool :=
  if pIdx < tr.sOpenedCoin then tr.sCS pIdx
  else if h : pIdx < numPairs κ then t.cS ⟨pIdx, h⟩ else false

/-- Raw honest sender candidate ROT bit (reading `simABits` if fixed, else tape `t.a`). -/
private def rawA (sim : ComOTSimState) (κ : ℕ) (sender : Fin 2) (otId : ℕ) (t : SlotTape κ)
    (rIdx : ℕ) (β : Bool) : Bool :=
  match sim.simABits sender otId rIdx β with
  | some v => v
  | none => if h : rIdx < numRots κ then t.a ⟨rIdx, h⟩ β else false

/-- Pivot index `k` for block `j` (`tr.pivot j` when `r ∈ C`, `some 0` when `r ∉ C`). -/
private def pivOf (C : Finset (Fin 2)) (sender : Fin 2) (tr : SlotTrack) (j : ℕ) : Option ℕ :=
  if (1 - sender) ∈ C then tr.pivot j else some 0

/-- Surviving side `!(sCS ^^ sCR)` for pair `(j, k)` from `tr`. -/
private def trSurv (κ : ℕ) (tr : SlotTrack) (j k : ℕ) : Bool :=
  !(tr.sCS (pairIdx κ j k) ^^ tr.sCR (pairIdx κ j k))

/-- XOR of non-pivot `rawA` bits in block `j` on `branch`. -/
private def blockOthers (C : Finset (Fin 2)) (κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (tr : SlotTrack) (t : SlotTape κ) (j : ℕ) (branch : Bool) : Bool :=
  xorRange (fun k =>
    if pivOf C sender tr j = some k then false
    else rawA sim κ sender otId t (rotIdx κ j k (trSurv κ tr j k))
      (tr.sDelta (pairIdx κ j k) ^^ branch)) (privRep κ)

/-- Target block-`0` XOR `e_b ^^ m_b` after `deliverD` (`sOpenedE = true`). -/
private def targetE (sender : Fin 2) (otId : ℕ) (ideal : ComOTState) (tr : SlotTrack)
    (branch : Bool) : Bool :=
  let sBank := ideal.hcomAnd.hcom.bank sender
  let (m0, m1) := match (ideal.otSlots sender otId).senderSub with
    | some sub => ((sBank.bits sub.slot0).getD false, (sBank.bits sub.slot1).getD false)
    | none => (false, false)
  if branch == tr.sDBit then tr.sE0 ^^ m0 else tr.sE1 ^^ m1

/-- Effective block-`0` XOR `A_{0, branch}` on a pivot branch. -/
private def block0Val (C : Finset (Fin 2)) (κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (branch : Bool) : Bool :=
  if tr.sOpenedE then targetE sender otId ideal tr branch
  else
    let p0 := match pivOf C sender tr 0 with
      | some k0 =>
        rawA sim κ sender otId t (rotIdx κ 0 k0 (trSurv κ tr 0 k0))
          (tr.sDelta (pairIdx κ 0 k0) ^^ branch)
      | none => false
    p0 ^^ blockOthers C κ sender otId sim tr t 0 branch

/-- Pivot-solving effective honest sender bit `a(sender, otId, rIdx, β)`. -/
private def effA (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (rIdx : ℕ) (β : Bool) : Bool :=
  let ⟨j, k, side⟩ := decodeRot κ rIdx
  let branch := tr.sDelta (pairIdx κ j k) ^^ β
  let uCom := ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
  let isPivBranch := if (1 - sender) ∈ C then branch == !uCom else true
  if side == trSurv κ tr j k && pivOf C sender tr j == some k && isPivBranch then
    if j = 0 then
      if tr.sOpenedE then
        targetE sender otId ideal tr branch ^^ blockOthers C κ sender otId sim tr t 0 branch
      else rawA sim κ sender otId t rIdx β
    else
      if j < tr.sOpenedAlign then
        (if branch then tr.sAlign1 j else tr.sAlign0 j) ^^
          block0Val C κ sender otId sim ideal tr t branch ^^
          blockOthers C κ sender otId sim tr t j branch
      else rawA sim κ sender otId t rIdx β
  else rawA sim κ sender otId t rIdx β

/-- Honest receiver's committed choice bit `c` from `ideal`. -/
private def idealChoiceBit (sender : Fin 2) (otId : ℕ) (ideal : ComOTState) : Bool :=
  match (ideal.otSlots sender otId).recvSub with
  | some sub => ((ideal.hcomAnd.hcom.bank (1 - sender)).bits sub.slotC).getD false
  | none => false

/-- Effective honest receiver Stage-1 mask `U`. -/
private def effU {κ : ℕ} (sender : Fin 2) (otId : ℕ) (ideal : ComOTState) (tr : SlotTrack)
    (t : SlotTape κ) : Bool :=
  if tr.rOpenedD then tr.rDBit ^^ idealChoiceBit sender otId ideal else t.u

/-- Effective honest receiver candidate ROT choice bit `b(sender, otId, rIdx)`. -/
private def effB (C : Finset (Fin 2)) (κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ) (rIdx : ℕ) : Bool :=
  let ⟨j, k, side⟩ := decodeRot κ rIdx
  let pIdx := pairIdx κ j k
  let audFixed := if sender ∈ C then pIdx < tr.rCoinSent else pIdx < tr.rAudited
  if audFixed && side == tr.rAudSide pIdx then tr.rAudB pIdx
  else if pIdx < tr.rOpenedDelta && side == !tr.rAudSide pIdx then
    tr.rDelta pIdx ^^ effU sender otId ideal tr t
  else if h : rIdx < numRots κ then t.b ⟨rIdx, h⟩ else false

/-- Effective honest receiver candidate ROT output bit `y(sender, otId, rIdx)`. -/
private def effY (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (rIdx : ℕ) : Bool :=
  let b := effB C κ sender otId ideal tr t rIdx
  if sender ∈ C then
    let ⟨j, k, side⟩ := decodeRot κ rIdx
    match ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs with
    | some msgs => msgs.select b
    | none => false
  else effA C c κ sender otId sim ideal tr t rIdx b

/-- Effective Stage-1 block XOR `Y_j` for honest receiver `1 - sender`. -/
private def effBlockY (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (j : ℕ) : Bool :=
  xorRange (fun k =>
    let surv := !tr.rAudSide (pairIdx κ j k)
    effY C c κ sender otId sim ideal tr t (rotIdx κ j k surv)) (privRep κ)

/-- Effective Stage-2 input bit `Z_j` for honest receiver `1 - sender` (`false` if `j ≥ m`). -/
private def effZ (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (j : ℕ) : Bool :=
  if j < majWidth κ then
    effBlockY C c κ sender otId sim ideal tr t j ^^
      if effU sender otId ideal tr t then tr.rAlign1 j else tr.rAlign0 j
  else false

/-- Effective majority-circuit wire value `w` for honest receiver `1 - sender`. -/
private def effWire (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (w : ℕ) : Bool :=
  evalMajWires (majCircuit κ) (effZ C c κ sender otId sim ideal tr t) w

/-- Decode an honest party `p`'s scratch-slot bit from `(otId, off)`. -/
private def effScratchOff (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (p : Fin 2) (otId off : ℕ) :
    Bool :=
  if off < 4 * numPairs κ then
    effA C c κ p otId sim ideal (track p otId) (getSlotTape τ p otId) (off / 2)
      (decide (off % 2 = 1))
  else if off < 5 * numPairs κ then
    effCS κ (track p otId) (getSlotTape τ p otId) (off - 4 * numPairs κ)
  else
    let sender := 1 - p
    let tr := track sender otId
    let t := getSlotTape τ sender otId
    if off < 9 * numPairs κ then
      let rel := off - 5 * numPairs κ
      if rel % 2 = 0 then effB C κ sender otId ideal tr t (rel / 2)
      else effY C c κ sender otId sim ideal tr t (rel / 2)
    else if off = 9 * numPairs κ then
      effU sender otId ideal tr t
    else if off < 9 * numPairs κ + 1 + majWidth κ then
      effZ C c κ sender otId sim ideal tr t (off - (9 * numPairs κ + 1))
    else
      effWire C c κ sender otId sim ideal tr t (off - (9 * numPairs κ + 1))

/-- Decode an honest party `p`'s scratch-slot bit `id ≥ c` from `(sim, ideal, track, τ)`. -/
private def effScratchBit (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (p : Fin 2) (id : ℕ) : Bool :=
  effScratchOff C c oc κ sim ideal track τ p (slotOTId c κ id) (slotOff c κ id)

/-- Reconstruct `SenderOTData` from `SimSenderData` and effective honest bits up to progress counts
`(rotCnt, csCnt)`. -/
private def realSenderData (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (d : SimSenderData) (rotCnt csCnt : ℕ) : SenderOTData :=
  let sBank := ideal.hcomAnd.hcom.bank sender
  { slot0 := d.slot0
    slot1 := d.slot1
    slotOut := d.slotOut
    b0 := (sBank.bits d.slot0).getD false
    b1 := (sBank.bits d.slot1).getD false
    a0Bits := fun rIdx =>
      if rIdx < rotCnt then effA C c κ sender otId sim ideal tr t rIdx false else false
    a1Bits := fun rIdx =>
      if rIdx < rotCnt then effA C c κ sender otId sim ideal tr t rIdx true else false
    cSBits := fun pIdx => if pIdx < csCnt then effCS κ tr t pIdx else false
    cRBits := d.cRBits
    deltaBits := d.deltaBits
    align0 := d.align0
    align1 := d.align1 }

/-- Reconstruct honest `SenderOTPhase` for `(sender, otId)`. -/
private def realSenderPhase (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ) :
    SenderOTPhase :=
  if sender ∈ C then .idle
  else
    let mk := realSenderData C c κ sender otId sim ideal tr t
    match sim.simSender sender otId with
    | .idle =>
      match (ideal.otSlots sender otId).senderSub with
      | some sub =>
        .rotSend (mk { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut } 0 0) 0
      | none => .idle
    | .rotSend d idx => .rotSend (mk d idx 0) idx
    | .waitRecvRot d idx => .waitRecvRot (mk d (numRots κ) 0) idx
    | .coinCommit d idx => .coinCommit (mk d (numRots κ) idx) idx
    | .waitCoinR d idx => .waitCoinR (mk d (numRots κ) (numPairs κ)) idx
    | .coinOpen d idx => .coinOpen (mk d (numRots κ) (numPairs κ)) idx
    | .auditVerify d idx => .auditVerify (mk d (numRots κ) (numPairs κ)) idx
    | .waitDelta d idx => .waitDelta (mk d (numRots κ) (numPairs κ)) idx
    | .openAlign d j => .openAlign (mk d (numRots κ) (numPairs κ)) j
    | .verifyZ d j => .verifyZ (mk d (numRots κ) (numPairs κ)) j
    | .verifyCirc d g => .verifyCirc (mk d (numRots κ) (numPairs κ)) g
    | .waitD d => .waitD (mk d (numRots κ) (numPairs κ))
    | .waitFinal d slotC e0 e1 => .waitFinal (mk d (numRots κ) (numPairs κ)) slotC e0 e1
    | .done slotC slotOut => .done slotC slotOut
    | .aborted => .aborted

/-- Reconstruct `RecvOTData` from `SimRecvData` and effective honest bits up to progress counts
`(bCnt, yCnt, hasU, wireCnt)`. -/
private def realRecvData (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ)
    (d : SimRecvData) (bCnt yCnt : ℕ) (hasU : Bool) (wireCnt : ℕ) : RecvOTData :=
  { slotC := d.slotC
    slotOut := d.slotOut
    cBit := ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).getD false
    bBits := fun rIdx =>
      if rIdx < bCnt then effB C κ sender otId ideal tr t rIdx else false
    yBits := fun rIdx =>
      if rIdx < yCnt then effY C c κ sender otId sim ideal tr t rIdx else false
    cRBits := d.cRBits
    cSBits := d.cSBits
    uBit := if hasU then effU sender otId ideal tr t else false
    deltaBits := d.deltaBits
    wireVals := fun w =>
      if w < wireCnt then effWire C c κ sender otId sim ideal tr t w else false }

/-- Reconstruct honest `RecvOTPhase` for `(sender, otId)`. -/
private def realRecvPhase (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (tr : SlotTrack) (t : SlotTape κ) :
    RecvOTPhase :=
  if (1 - sender) ∈ C then .idle
  else
    let mk := realRecvData C c κ sender otId sim ideal tr t
    let totalWires := majWidth κ + (majCircuit κ).gates.length
    match sim.simRecv sender otId with
    | .idle =>
      match (ideal.otSlots sender otId).recvSub with
      | some sub =>
        .rotChoose (mk { slotC := sub.slotC, slotOut := sub.slotOut } 0 0 false 0) 0
      | none => .idle
    | .rotChoose d idx => .rotChoose (mk d idx 0 false 0) idx
    | .rotRecv d idx => .rotRecv (mk d (numRots κ) idx false 0) idx
    | .waitCoinS d idx => .waitCoinS (mk d (numRots κ) (numRots κ) false 0) idx
    | .coinSend d idx => .coinSend (mk d (numRots κ) (numRots κ) false 0) idx
    | .auditStep d idx => .auditStep (mk d (numRots κ) (numRots κ) false 0) idx
    | .stage1Init d => .stage1Init (mk d (numRots κ) (numRots κ) false 0)
    | .stage1Delta d idx => .stage1Delta (mk d (numRots κ) (numRots κ) true 0) idx
    | .stage2Z d j => .stage2Z (mk d (numRots κ) (numRots κ) true j) j
    | .stage2Circ d g => .stage2Circ (mk d (numRots κ) (numRots κ) true (majWidth κ + g)) g
    | .stage6OpenD d => .stage6OpenD (mk d (numRots κ) (numRots κ) true totalWires)
    | .stage6Finish d => .stage6Finish (mk d (numRots κ) (numRots κ) true totalWires)
    | .done slot0 slot1 slotOut =>
      .done slot0 slot1 slotOut ((ideal.otSlots sender otId).outputBit.getD false)
    | .aborted => .aborted

/-- Reconstruct `HComState` for bank `p` in `RealFlatState`. -/
private def realBank (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (p : Fin 2) : HComState :=
  let sBank := sim.simHCom.hcom.bank p
  let fBank := ideal.hcomAnd.hcom.bank p
  if p ∈ C then sBank
  else
    { cap := sBank.cap
      bits := fun id =>
        if id < c then fBank.bits id
        else if (sBank.bits id).isSome then
          some (effScratchBit C c oc κ sim ideal track τ p id)
        else none
      comDelivered := sBank.comDelivered
      opened := fun ids => if ids.all (· < c) then fBank.opened ids else sBank.opened ids
      openDelivered := sBank.openDelivered
      aborted := sBank.aborted }

/-- Reconstruct dynamic `fot Bool` table entry `(dir, sid)` in `RealFlatState`. -/
private def realFotEntry (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (dir : Fin 2)
    (sid : ComOTSid) : Option (OTState Bool) :=
  (sim.simFOT dir sid).map fun st =>
    if sid.otId < oc && sid.block < majWidth κ && sid.idx < privRep κ then
      let rIdx := rotIdx κ sid.block sid.idx sid.side
      let tr := track dir sid.otId
      let t := getSlotTape τ dir sid.otId
      { senderMsgs :=
          if dir ∈ C then st.senderMsgs
          else st.senderMsgs.map fun _ =>
            ⟨effA C c κ dir sid.otId sim ideal tr t rIdx false,
             effA C c κ dir sid.otId sim ideal tr t rIdx true⟩
        receiverChoice :=
          if (1 - dir) ∈ C then st.receiverChoice
          else st.receiverChoice.map fun _ => effB C κ dir sid.otId ideal tr t rIdx
        delivered := st.delivered
        aborted := st.aborted }
    else st

/-- Reconstruct the full flattened real state `RealFlatState` from `(sim, ideal, track, τ)`. -/
private def realOf (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) : RealFlatState where
  hyb :=
    { proverBits := fun p id =>
        if p ∈ C then none else if id < c then (ideal.hcomAnd.hcom.bank p).bits id else none
      senderAnn := fun s otId => if s ∈ C then none else (ideal.otSlots s otId).senderSub
      recvAnn := fun s otId => if (1 - s) ∈ C then none else (ideal.otSlots s otId).recvSub
      sentCoinR := sim.simSentCoinR
      senderPhase := fun s otId =>
        realSenderPhase C c κ s otId sim ideal (track s otId) (getSlotTape τ s otId)
      recvPhase := fun s otId =>
        realRecvPhase C c κ s otId sim ideal (track s otId) (getSlotTape τ s otId) }
  hcom :=
    { hcom := { bank := realBank C c oc κ sim ideal track τ }
      andSlots := fun p idD =>
        if p ∉ C ∧ idD < c then ideal.hcomAnd.andSlots p idD else sim.simHCom.andSlots p idD }
  fot := realFotEntry C c oc κ sim ideal track τ

/-! ### Reusable `xorRange` and `effScratchBit` algebraic helpers -/

private theorem xorRange_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ k < n, f k = g k) :
    xorRange f n = xorRange g n := by
  unfold xorRange
  have hgen : ∀ (l : List ℕ) (init : Bool), (∀ k ∈ l, f k = g k) →
      l.foldl (fun acc k => acc ^^ f k) init = l.foldl (fun acc k => acc ^^ g k) init := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro init ha
      simp only [List.foldl_cons, ha a (List.mem_cons_self ..)]
      exact ih _ fun k hk => ha k (List.mem_cons_of_mem a hk)
  exact hgen _ false fun k hk => h k (List.mem_range.mp hk)

private theorem xorRange_xor (f g : ℕ → Bool) (n : ℕ) :
    xorRange (fun k => f k ^^ g k) n = (xorRange f n ^^ xorRange g n) := by
  unfold xorRange
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases List.foldl (fun acc i => acc ^^ f i) false (List.range k) <;>
      cases List.foldl (fun acc i => acc ^^ g i) false (List.range k) <;>
      cases f k <;> cases g k <;> rfl

/-- Splitting a single index `p < n` out of `xorRange`. -/
private theorem xorRange_split_at (f : ℕ → Bool) {n p : ℕ} (hp : p < n) :
    xorRange f n = (f p ^^ xorRange (fun k => if k = p then false else f k) n) := by
  have hpoint : ∀ k < n, f k = ((if k = p then f p else false) ^^
      (if k = p then false else f k)) := fun k _ => by
    split_ifs with h <;> simp [h]
  rw [xorRange_congr hpoint, xorRange_xor]
  congr 1
  unfold xorRange
  have hsingle : ∀ m,
      (List.range m).foldl (fun acc k => acc ^^ if k = p then f p else false) false =
      if p < m then f p else false := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases h1 : p < m
      · have hne : m ≠ p := by omega
        have h2 : p < m + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : m = p
        · subst h2; simp
        · have h3 : ¬(p < m + 1) := by omega
          simp [h1, h2, h3]
  rw [hsingle n, ite_eq_left hp]

private theorem effScratchBit_of_offset (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (p : Fin 2)
    (otId off : ℕ) {id : ℕ} (hid : id = otBase c κ otId + off) (hoff : off < comOTStride κ) :
    effScratchBit C c oc κ sim ideal track τ p id =
      effScratchOff C c oc κ sim ideal track τ p otId off := by
  rw [effScratchBit, hid, slotOTId_eq_of_offset hoff, slotOff_eq_of_offset hoff]

private theorem effScratchBit_aSlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (p : Fin 2)
    {otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) (side β : Bool) :
    effScratchBit C c oc κ sim ideal track τ p (aSlot c κ otId j k side β) =
      effA C c κ p otId sim ideal (track p otId) (getSlotTape τ p otId)
        (rotIdx κ j k side) β := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  cases β
  · rw [effScratchBit_of_offset C c oc κ sim ideal track τ p otId (2 * rotIdx κ j k side)
      (by rfl) (by unfold comOTStride; omega)]
    simp only [effScratchOff, show 2 * rotIdx κ j k side < 4 * numPairs κ by omega, ↓reduceIte,
      show 2 * rotIdx κ j k side / 2 = rotIdx κ j k side by omega,
      decide_eq_false (show ¬(2 * rotIdx κ j k side % 2 = 1) by omega)]
  · rw [effScratchBit_of_offset C c oc κ sim ideal track τ p otId (2 * rotIdx κ j k side + 1)
      (by unfold aSlot a1Slot; simp only [↓reduceIte]; omega) (by unfold comOTStride; omega)]
    simp only [effScratchOff, show 2 * rotIdx κ j k side + 1 < 4 * numPairs κ by omega, ↓reduceIte,
      show (2 * rotIdx κ j k side + 1) / 2 = rotIdx κ j k side by omega,
      decide_eq_true (show (2 * rotIdx κ j k side + 1) % 2 = 1 by omega)]

private theorem effScratchBit_cSSlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (p : Fin 2)
    {otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) :
    effScratchBit C c oc κ sim ideal track τ p (cSSlot c κ otId j k) =
      effCS κ (track p otId) (getSlotTape τ p otId) (pairIdx κ j k) := by
  have hp := pairIdx_lt hj hk
  rw [effScratchBit_of_offset C c oc κ sim ideal track τ p otId (4 * numPairs κ + pairIdx κ j k)
    (by unfold cSSlot; omega) (by unfold comOTStride; omega)]
  simp only [effScratchOff, show ¬(4 * numPairs κ + pairIdx κ j k < 4 * numPairs κ) by omega,
    show 4 * numPairs κ + pairIdx κ j k < 5 * numPairs κ by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

private theorem effScratchBit_bSlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (sender : Fin 2)
    {otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) (side : Bool) :
    effScratchBit C c oc κ sim ideal track τ (1 - sender) (bSlot c κ otId j k side) =
      effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId)
        (rotIdx κ j k side) := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  have hs : (1 - (1 - sender)) = sender := by fin_cases sender <;> rfl
  rw [effScratchBit_of_offset C c oc κ sim ideal track τ (1 - sender) otId
    (5 * numPairs κ + 2 * rotIdx κ j k side) (by unfold bSlot; omega)
    (by unfold comOTStride; omega)]
  simp only [effScratchOff, hs,
    show ¬(5 * numPairs κ + 2 * rotIdx κ j k side < 4 * numPairs κ) by omega,
    show ¬(5 * numPairs κ + 2 * rotIdx κ j k side < 5 * numPairs κ) by omega,
    show 5 * numPairs κ + 2 * rotIdx κ j k side < 9 * numPairs κ by omega,
    show 5 * numPairs κ + 2 * rotIdx κ j k side - 5 * numPairs κ = 2 * rotIdx κ j k side by omega,
    show 2 * rotIdx κ j k side % 2 = 0 by omega,
    show 2 * rotIdx κ j k side / 2 = rotIdx κ j k side by omega, ↓reduceIte]

private theorem effScratchBit_ySlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (sender : Fin 2)
    {otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) (side : Bool) :
    effScratchBit C c oc κ sim ideal track τ (1 - sender) (ySlot c κ otId j k side) =
      effY C c κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId)
        (rotIdx κ j k side) := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  have hs : (1 - (1 - sender)) = sender := by fin_cases sender <;> rfl
  rw [effScratchBit_of_offset C c oc κ sim ideal track τ (1 - sender) otId
    (5 * numPairs κ + 2 * rotIdx κ j k side + 1) (by unfold ySlot; omega)
    (by unfold comOTStride; omega)]
  simp only [effScratchOff, hs,
    show ¬(5 * numPairs κ + 2 * rotIdx κ j k side + 1 < 4 * numPairs κ) by omega,
    show ¬(5 * numPairs κ + 2 * rotIdx κ j k side + 1 < 5 * numPairs κ) by omega,
    show 5 * numPairs κ + 2 * rotIdx κ j k side + 1 < 9 * numPairs κ by omega,
    show 5 * numPairs κ + 2 * rotIdx κ j k side + 1 - 5 * numPairs κ =
      2 * rotIdx κ j k side + 1 by omega,
    show ¬((2 * rotIdx κ j k side + 1) % 2 = 0) by omega,
    show (2 * rotIdx κ j k side + 1) / 2 = rotIdx κ j k side by omega, ↓reduceIte]

private theorem effScratchBit_uSlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (sender : Fin 2) (otId : ℕ) :
    effScratchBit C c oc κ sim ideal track τ (1 - sender) (uSlot c κ otId) =
      effU sender otId ideal (track sender otId) (getSlotTape τ sender otId) := by
  have hs : (1 - (1 - sender)) = sender := by fin_cases sender <;> rfl
  rw [effScratchBit_of_offset C c oc κ sim ideal track τ (1 - sender) otId (9 * numPairs κ)
    (by rfl) (by unfold comOTStride; omega)]
  simp only [effScratchOff, hs, show ¬(9 * numPairs κ < 4 * numPairs κ) by omega,
    show ¬(9 * numPairs κ < 5 * numPairs κ) by omega,
    show ¬(9 * numPairs κ < 9 * numPairs κ) by omega, ↓reduceIte]

private theorem effScratchBit_zSlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (sender : Fin 2)
    {otId j : ℕ} (hj : j < majWidth κ) :
    effScratchBit C c oc κ sim ideal track τ (1 - sender) (zSlot c κ otId j) =
      effZ C c κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) j := by
  have hs : (1 - (1 - sender)) = sender := by fin_cases sender <;> rfl
  rw [effScratchBit_of_offset C c oc κ sim ideal track τ (1 - sender) otId (9 * numPairs κ + 1 + j)
    (by unfold zSlot; omega) (by unfold comOTStride; omega)]
  simp only [effScratchOff, hs,
    show ¬(9 * numPairs κ + 1 + j < 4 * numPairs κ) by omega,
    show ¬(9 * numPairs κ + 1 + j < 5 * numPairs κ) by omega,
    show ¬(9 * numPairs κ + 1 + j < 9 * numPairs κ) by omega,
    show 9 * numPairs κ + 1 + j ≠ 9 * numPairs κ by omega,
    show 9 * numPairs κ + 1 + j < 9 * numPairs κ + 1 + majWidth κ by omega,
    Nat.add_sub_cancel_left, ↓reduceIte]

private theorem effScratchBit_circWireSlot (C : Finset (Fin 2)) (c oc κ : ℕ) (sim : ComOTSimState)
    (ideal : ComOTState) (track : MidTrack) (τ : FullTape oc κ) (sender : Fin 2)
    {otId g : ℕ} (hg : g < majCircuitMaxGates κ) :
    effScratchBit C c oc κ sim ideal track τ (1 - sender) (circWireSlot c κ otId g) =
      effWire C c κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId)
        (majWidth κ + g) := by
  have hs : (1 - (1 - sender)) = sender := by fin_cases sender <;> rfl
  rw [effScratchBit_of_offset C c oc κ sim ideal track τ (1 - sender) otId
    (9 * numPairs κ + 1 + majWidth κ + g) (by unfold circWireSlot; omega)
    (by unfold comOTStride; omega)]
  simp only [effScratchOff, hs,
    show ¬(9 * numPairs κ + 1 + majWidth κ + g < 4 * numPairs κ) by omega,
    show ¬(9 * numPairs κ + 1 + majWidth κ + g < 5 * numPairs κ) by omega,
    show ¬(9 * numPairs κ + 1 + majWidth κ + g < 9 * numPairs κ) by omega,
    show 9 * numPairs κ + 1 + majWidth κ + g ≠ 9 * numPairs κ by omega,
    show ¬(9 * numPairs κ + 1 + majWidth κ + g < 9 * numPairs κ + 1 + majWidth κ) by omega,
    show 9 * numPairs κ + 1 + majWidth κ + g - (9 * numPairs κ + 1) = majWidth κ + g by omega,
    ↓reduceIte]

end Cslib.Crypto.Protocols.UC
