/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.JointState
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith

/-!
# Committed-OT Dynamic Pass-Through, Disjoint Slot Layout, and Opening Lists

This module provides the shared addressing and layout layer for the unconditional UC committed-OT
construction `comOTProtocol`:

* `dynPassThrough`: minimal `1`-call dynamic-SID pass-through `DynHybridProtocol` wrapping a
  subroutine protocol behind `composeDyn` so `comOTHybrid` can invoke arbitrarily many dynamic
  `fot Bool` instances in both directions (`0 → 1` and `1 → 0`) while keeping every slot modularly
  replaceable via `Emulates.composeHetFamily` and `Emulates.composeDyn`.
* `ComOTSid`: structured session identifier `(otId, block, idx, side)` for dynamic `fot Bool`
  instances.
* `comOTStride`, `comOTExtCap`: polynomial extended capacity for `fHComAnd` with pairwise-disjoint
  per-`otId` sender-role (`a₀, a₁, c^S`) and receiver-role (`b, y, U, Z_j`, majority circuit wires)
  scratch slots `≥ cap κ`.
* Linear opening list constructors (`cSOpenList`, `auditA0List`, …, `finalCheckList`) with
  non-user (`all (· < cap κ) = false`) and `xorBits` evaluation lemmas.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynPassThrough`: `1`-call dynamic-SID pass-through hybrid protocol.
* `Cslib.Crypto.Protocols.UC.ComOTSid`: dynamic `fot Bool` session identifier.
* `Cslib.Crypto.Protocols.UC.comOTStride`, `comOTExtCap`: extended `fHComAnd` capacity.
* `Cslib.Crypto.Protocols.UC.a0Slot`, `a1Slot`, `aSlot`, `cSSlot`, `bSlot`, `ySlot`, `uSlot`,
  `zSlot`, `circWireSlot`, `majWireSlot`: disjoint scratch-slot indices.
* `Cslib.Crypto.Protocols.UC.blockASlots`, `blockYSlots`, `alignList`, `zCheckList`, `circXorList`,
  `dOpenList`, `eOpenList`, `finalCheckList`: XOR-homomorphic linear opening lists.

## Main results

* `Cslib.Crypto.Protocols.UC.dynPassThrough_polyBounded`,
  `Cslib.Crypto.Protocols.UC.comOTExtCap_polyBounded`: budget and polynomial-capacity preservation.
* `Cslib.Crypto.Protocols.UC.xorBits_zCheckList`, `xorBits_circXorList`, `xorBits_dOpenList`,
  `xorBits_eOpenList`, `xorBits_finalCheckList`: algebraic correctness of the linear checks.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial

/-! ### Dynamic-SID pass-through hybrid protocol -/

/-- Minimal `1`-call dynamic-SID pass-through `DynHybridProtocol`: forwards honest party `i ∉ C`
inputs `SubSessionInput SID SubIn` to dynamic session `x.ssid` and ignores corrupted party ports
and outer no-op queries `()`. -/
@[expose] def dynPassThrough (SID : Type) (n : ℕ) (SubIn SubOut : Type) :
    DynHybridProtocol SID n (SubSessionInput SID SubIn) SubOut Unit Unit SubIn SubOut :=
  fun _ C =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, x) => fun _ =>
            if i ∈ C then pure (none, ())
            else do
              let out ← ProbOracleComp.query (spec := dynPartySpec SID n SubIn SubOut)
                ⟨x.ssid, i, x.input⟩
              return (out, ())
        | .inr () => fun _ => pure ((), ()) }

/-- Every activation of `dynPassThrough` makes at most `1` subroutine call. -/
theorem dynPassThrough_polyBounded (SID : Type) (n : ℕ) (SubIn SubOut : Type) :
    (dynPassThrough SID n SubIn SubOut).PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · dsimp only [dynPassThrough, StateT.run]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Composing `dynPassThrough` with a zero-call ideal functionality has call budget `2`. -/
theorem composeDyn_dynPassThrough_zero_polyBounded (SID : Type) [DecidableEq SID] (n : ℕ)
    {SubIn SubOut NQ NR : Type} {σ : Protocol n SubIn SubOut NQ NR} (hσ : σ.PolyBounded 0) :
    (composeDyn (dynPassThrough SID n SubIn SubOut) σ).PolyBounded 2 :=
  (composeDyn_polyBounded (dynPassThrough_polyBounded SID n SubIn SubOut) hσ).mono fun κ => by
    simp [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat]

/-! ### Dynamic `fot Bool` session identifier and pair/ROT indexing -/

/-- Dynamic session identifier for one raw candidate ROT inside committed OT slot `otId`. -/
structure ComOTSid : Type where
  /-- Committed OT slot index (`otId < otCap κ`). -/
  otId : ℕ
  /-- Stage-2 majority block index (`block < majWidth κ`). -/
  block : ℕ
  /-- Stage-1 XOR repetition index (`idx < privRep κ`). -/
  idx : ℕ
  /-- Cut-and-choose side (`false` or `true`). -/
  side : Bool
  deriving DecidableEq, Repr

/-- Number of cut-and-choose pairs per committed OT (`majWidth κ * privRep κ`). -/
abbrev numPairs (κ : ℕ) : ℕ := majWidth κ * privRep κ

/-- Total number of raw candidate ROTs per committed OT (`2 * numPairs κ`). -/
abbrev numRots (κ : ℕ) : ℕ := 2 * numPairs κ

/-- Linear index of cut-and-choose pair `(j, k)` (`j < majWidth κ`, `k < privRep κ`). -/
abbrev pairIdx (κ j k : ℕ) : ℕ := j * privRep κ + k

/-- Linear index of raw candidate ROT `(j, k, side)`. -/
abbrev rotIdx (κ j k : ℕ) (side : Bool) : ℕ :=
  2 * pairIdx κ j k + if side then 1 else 0

/-- Decode a linear pair index `idx < numPairs κ` into `(j, k)`. -/
abbrev decodePair (κ idx : ℕ) : ℕ × ℕ := (idx / privRep κ, idx % privRep κ)

/-- Decoded candidate-ROT coordinates `(block, idx, side)`. -/
structure RotCoord : Type where
  /-- Stage-2 majority block index (`block < majWidth κ`). -/
  block : ℕ
  /-- Stage-1 XOR repetition index (`idx < privRep κ`). -/
  idx : ℕ
  /-- Cut-and-choose side (`false` or `true`). -/
  side : Bool
  deriving DecidableEq, Repr

/-- Decode a linear ROT index `idx < numRots κ` into `(block, idx, side)`. -/
abbrev decodeRot (κ idx : ℕ) : RotCoord :=
  let p := decodePair κ (idx / 2)
  ⟨p.1, p.2, decide (idx % 2 = 1)⟩

theorem privRep_pos (κ : ℕ) : 0 < privRep κ := by unfold privRep; omega

theorem pairIdx_lt {κ j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) :
    pairIdx κ j k < numPairs κ := by
  unfold pairIdx numPairs
  have h1 : (j + 1) * privRep κ ≤ majWidth κ * privRep κ := Nat.mul_le_mul_right _ hj
  linarith [Nat.add_mul j 1 (privRep κ)]

theorem rotIdx_lt {κ j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) (side : Bool) :
    rotIdx κ j k side < numRots κ := by
  have hp := pairIdx_lt hj hk
  unfold rotIdx numRots
  cases side <;> simp <;> omega

theorem decodePair_lt {κ idx : ℕ} (h : idx < numPairs κ) :
    (decodePair κ idx).1 < majWidth κ ∧ (decodePair κ idx).2 < privRep κ := by
  refine ⟨?_, Nat.mod_lt idx (privRep_pos κ)⟩
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

theorem pairIdx_decodePair (κ idx : ℕ) :
    pairIdx κ (decodePair κ idx).1 (decodePair κ idx).2 = idx := by
  unfold pairIdx decodePair
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx (privRep κ)

theorem decodePair_pairIdx {κ j k : ℕ} (hk : k < privRep κ) :
    decodePair κ (pairIdx κ j k) = (j, k) := by
  unfold decodePair pairIdx
  have hp := privRep_pos κ
  have h1 : (j * privRep κ + k) / privRep κ = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hp, Nat.div_eq_of_lt hk, Nat.add_zero]
  have h2 : (j * privRep κ + k) % privRep κ = k := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  exact Prod.ext h1 h2

theorem decodeRot_lt {κ idx : ℕ} (h : idx < numRots κ) :
    (decodeRot κ idx).block < majWidth κ ∧ (decodeRot κ idx).idx < privRep κ :=
  decodePair_lt (by unfold numRots at h; omega)

theorem rotIdx_decodeRot (κ idx : ℕ) :
    rotIdx κ (decodeRot κ idx).block (decodeRot κ idx).idx (decodeRot κ idx).side = idx := by
  unfold rotIdx decodeRot
  dsimp only
  rw [pairIdx_decodePair]
  have hmod : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h] <;> omega

theorem decodeRot_rotIdx {κ j k : ℕ} (hk : k < privRep κ) (side : Bool) :
    decodeRot κ (rotIdx κ j k side) = ⟨j, k, side⟩ := by
  unfold decodeRot rotIdx
  have hdiv : (2 * pairIdx κ j k + if side then 1 else 0) / 2 = pairIdx κ j k := by
    cases side <;> (simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  have hmod : decide ((2 * pairIdx κ j k + if side then 1 else 0) % 2 = 1) = side := by
    cases side <;> simp
  have hp := decodePair_pairIdx (κ := κ) (j := j) hk
  simp only [hdiv, hmod]
  exact congrArg (fun p : ℕ × ℕ => (⟨p.1, p.2, side⟩ : RotCoord)) hp

/-! ### Disjoint scratch-slot layout in `fHComAnd` -/

/-- Number of scratch slots reserved per `otId` on each commitment bank (sender-role slots occupy
offsets `< 5 * numPairs κ`; receiver-role slots occupy offsets `≥ 5 * numPairs κ`). -/
abbrev comOTStride (κ : ℕ) : ℕ :=
  9 * numPairs κ + 1 + majWidth κ + majCircuitMaxGates κ

/-- Extended `fHComAnd` slot capacity hosting `cap κ` user slots plus `otCap κ` disjoint
committed-OT scratch blocks. -/
abbrev comOTExtCap (cap otCap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  cap κ + otCap κ * comOTStride κ

/-- `comOTExtCap cap otCap` is polynomially bounded whenever `cap` and `otCap` are. -/
theorem comOTExtCap_polyBounded {cap otCap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) (hotCap : PolynomiallyBounded otCap) :
    PolynomiallyBounded (comOTExtCap cap otCap) := by
  unfold comOTExtCap comOTStride numPairs majCircuitMaxGates majWidth privRep
  fun_prop

/-- Base scratch-slot offset for committed OT slot `otId`. -/
abbrev otBase (c κ otId : ℕ) : ℕ := c + otId * comOTStride κ

/-- Sender scratch slot holding `a₀` for candidate ROT `(otId, j, k, side)`. -/
abbrev a0Slot (c κ otId j k : ℕ) (side : Bool) : ℕ :=
  otBase c κ otId + 2 * rotIdx κ j k side

/-- Sender scratch slot holding `a₁` for candidate ROT `(otId, j, k, side)`. -/
abbrev a1Slot (c κ otId j k : ℕ) (side : Bool) : ℕ :=
  otBase c κ otId + 2 * rotIdx κ j k side + 1

/-- Sender scratch slot holding `a_{which}` (`false ↦ a₀`, `true ↦ a₁`). -/
abbrev aSlot (c κ otId j k : ℕ) (side which : Bool) : ℕ :=
  if which then a1Slot c κ otId j k side else a0Slot c κ otId j k side

/-- Sender scratch slot holding coin-flip commitment `c^S_{j,k}`. -/
abbrev cSSlot (c κ otId j k : ℕ) : ℕ :=
  otBase c κ otId + 4 * numPairs κ + pairIdx κ j k

/-- Receiver scratch slot holding candidate ROT choice bit `b_{j,k,side}`. -/
abbrev bSlot (c κ otId j k : ℕ) (side : Bool) : ℕ :=
  otBase c κ otId + 5 * numPairs κ + 2 * rotIdx κ j k side

/-- Receiver scratch slot holding candidate ROT received bit `y_{j,k,side}`. -/
abbrev ySlot (c κ otId j k : ℕ) (side : Bool) : ℕ :=
  otBase c κ otId + 5 * numPairs κ + 2 * rotIdx κ j k side + 1

/-- Receiver scratch slot holding Stage-1 random bit `U`. -/
abbrev uSlot (c κ otId : ℕ) : ℕ :=
  otBase c κ otId + 9 * numPairs κ

/-- Receiver scratch slot holding Stage-2 input bit `Z_j` (`j < majWidth κ`). -/
abbrev zSlot (c κ otId j : ℕ) : ℕ :=
  otBase c κ otId + 9 * numPairs κ + 1 + j

/-- Receiver scratch slot holding majority-circuit gate `g`'s output wire (`g < gates.length`). -/
abbrev circWireSlot (c κ otId g : ℕ) : ℕ :=
  otBase c κ otId + 9 * numPairs κ + 1 + majWidth κ + g

/-- Map any wire `w` of `majCircuit κ` to its receiver scratch slot (`zSlot` for inputs,
`circWireSlot` for gate outputs). -/
abbrev majWireSlot (c κ otId w : ℕ) : ℕ :=
  if w < majWidth κ then zSlot c κ otId w else circWireSlot c κ otId (w - majWidth κ)

/-- Recover `otId` from any scratch slot index `id ≥ c` belonging to `otId`. -/
abbrev slotOTId (c κ id : ℕ) : ℕ := (id - c) / comOTStride κ

/-- Updating a curried 2-argument map at `(a, b)` leaves any other entry `(a', b')` unchanged. -/
theorem update₂_of_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) (a a' : α) (b b' : β) (v : γ) (h : a' ≠ a ∨ b' ≠ b) :
    Function.update f a (Function.update (f a) b v) a' b' = f a' b' := by
  by_cases ha : a' = a
  · subst ha; rw [Function.update_self, Function.update_of_ne (h.resolve_left (not_not.mpr rfl))]
  · rw [Function.update_of_ne ha]

/-- Any scratch offset `off < comOTStride κ` in OT slot `otId < oc` lies below the extended
commitment capacity `c + oc * comOTStride κ`. -/
theorem otBase_add_lt {c oc κ otId off : ℕ}
    (hot : otId < oc) (hoff : off < comOTStride κ) :
    otBase c κ otId + off < c + oc * comOTStride κ := by
  unfold otBase
  have h1 : (otId + 1) * comOTStride κ ≤ oc * comOTStride κ := Nat.mul_le_mul_right _ hot
  linarith [Nat.add_mul otId 1 (comOTStride κ)]

/-- Base-plus-offset encoding of scratch slots is injective for offsets below `comOTStride κ`. -/
theorem otBase_add_inj {c κ ot1 ot2 o1 o2 : ℕ}
    (h1 : o1 < comOTStride κ) (h2 : o2 < comOTStride κ)
    (heq : otBase c κ ot1 + o1 = otBase c κ ot2 + o2) :
    ot1 = ot2 ∧ o1 = o2 := by
  have hS : 0 < comOTStride κ := by unfold comOTStride; omega
  have hsub : comOTStride κ * ot1 + o1 = comOTStride κ * ot2 + o2 := by
    unfold otBase at heq; rw [Nat.mul_comm ot1, Nat.mul_comm ot2] at heq; omega
  have hdiv : (comOTStride κ * ot1 + o1) / comOTStride κ =
      (comOTStride κ * ot2 + o2) / comOTStride κ := congrArg (· / comOTStride κ) hsub
  have hmod : (comOTStride κ * ot1 + o1) % comOTStride κ =
      (comOTStride κ * ot2 + o2) % comOTStride κ := congrArg (· % comOTStride κ) hsub
  rw [Nat.mul_add_div hS, Nat.div_eq_of_lt h1, Nat.add_zero,
      Nat.mul_add_div hS, Nat.div_eq_of_lt h2, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2] at hmod
  exact ⟨hdiv, hmod⟩

theorem a0Slot_lt {c oc κ otId j k : ℕ} {side : Bool}
    (hot : otId < oc) (hj : j < majWidth κ) (hk : k < privRep κ) :
    a0Slot c κ otId j k side < c + oc * comOTStride κ := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  exact otBase_add_lt hot (by unfold comOTStride; omega)

theorem a1Slot_lt {c oc κ otId j k : ℕ} {side : Bool}
    (hot : otId < oc) (hj : j < majWidth κ) (hk : k < privRep κ) :
    a1Slot c κ otId j k side < c + oc * comOTStride κ := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  simpa only [a1Slot, Nat.add_assoc] using
    otBase_add_lt (c := c) (oc := oc) hot (by unfold comOTStride; omega)

theorem cSSlot_lt {c oc κ otId j k : ℕ}
    (hot : otId < oc) (hj : j < majWidth κ) (hk : k < privRep κ) :
    cSSlot c κ otId j k < c + oc * comOTStride κ := by
  have hp := pairIdx_lt hj hk
  simpa only [cSSlot, Nat.add_assoc] using
    otBase_add_lt (c := c) (oc := oc) hot (by unfold comOTStride; omega)

theorem bSlot_lt {c oc κ otId j k : ℕ} {side : Bool}
    (hot : otId < oc) (hj : j < majWidth κ) (hk : k < privRep κ) :
    bSlot c κ otId j k side < c + oc * comOTStride κ := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  simpa only [bSlot, Nat.add_assoc] using
    otBase_add_lt (c := c) (oc := oc) hot (by unfold comOTStride; omega)

theorem ySlot_lt {c oc κ otId j k : ℕ} {side : Bool}
    (hot : otId < oc) (hj : j < majWidth κ) (hk : k < privRep κ) :
    ySlot c κ otId j k side < c + oc * comOTStride κ := by
  have hr := rotIdx_lt hj hk side
  unfold numRots at hr
  simpa only [ySlot, Nat.add_assoc] using
    otBase_add_lt (c := c) (oc := oc) hot (by unfold comOTStride; omega)

theorem uSlot_lt {c oc κ otId : ℕ} (hot : otId < oc) :
    uSlot c κ otId < c + oc * comOTStride κ :=
  otBase_add_lt hot (by unfold comOTStride; omega)

theorem zSlot_lt {c oc κ otId j : ℕ} (hot : otId < oc) (hj : j < majWidth κ) :
    zSlot c κ otId j < c + oc * comOTStride κ := by
  have h : zSlot c κ otId j = otBase c κ otId + (9 * numPairs κ + 1 + j) := by
    unfold zSlot; omega
  rw [h]
  exact otBase_add_lt hot (by unfold comOTStride; omega)

theorem circWireSlot_lt {c oc κ otId g : ℕ} (hot : otId < oc) (hg : g < majCircuitMaxGates κ) :
    circWireSlot c κ otId g < c + oc * comOTStride κ := by
  have h : circWireSlot c κ otId g = otBase c κ otId + (9 * numPairs κ + 1 + majWidth κ + g) := by
    unfold circWireSlot; omega
  rw [h]
  exact otBase_add_lt hot (by unfold comOTStride; omega)

theorem majWireSlot_lt {c oc κ otId w : ℕ} (hot : otId < oc)
    (hw : w < majWidth κ + majCircuitMaxGates κ) :
    majWireSlot c κ otId w < c + oc * comOTStride κ := by
  unfold majWireSlot
  split_ifs with h
  · exact zSlot_lt hot h
  · exact circWireSlot_lt hot (by omega)

theorem majWireSlot_ge_cap (c κ otId w : ℕ) : c ≤ majWireSlot c κ otId w := by
  unfold majWireSlot zSlot circWireSlot otBase
  split_ifs <;> omega

theorem majWireSlot_inj {c κ otId w₁ w₂ : ℕ}
    (h : majWireSlot c κ otId w₁ = majWireSlot c κ otId w₂) : w₁ = w₂ := by
  unfold majWireSlot zSlot circWireSlot otBase at h
  split_ifs at h <;> omega

theorem slotOTId_eq_of_offset {c κ otId off : ℕ} (hoff : off < comOTStride κ) :
    slotOTId c κ (otBase c κ otId + off) = otId := by
  unfold slotOTId otBase
  have hpos : 0 < comOTStride κ := by unfold comOTStride; omega
  have hsub : c + otId * comOTStride κ + off - c = comOTStride κ * otId + off := by
    rw [Nat.mul_comm otId]; omega
  rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, Nat.add_zero]

/-! ### Linear opening lists and XOR algebra -/

/-- Sender's `privRep κ`-element slot list for Stage-1 block XOR `A_{j, branch}`. -/
@[expose] def blockASlots (c κ otId : ℕ) (surv delta : ℕ → Bool) (branch : Bool) (j : ℕ) :
    List ℕ :=
  (List.range (privRep κ)).map fun k => aSlot c κ otId j k (surv k) (delta k ^^ branch)

/-- Receiver's `privRep κ`-element slot list for Stage-1 block XOR `Y_j`. -/
@[expose] def blockYSlots (c κ otId : ℕ) (surv : ℕ → Bool) (j : ℕ) : List ℕ :=
  (List.range (privRep κ)).map fun k => ySlot c κ otId j k (surv k)

/-- Sender's Stage-2 alignment opening list for `δ_{j, branch} = A_{j, branch} ⊕ A_{0, branch}`. -/
@[expose] def alignList (c κ otId : ℕ) (surv delta : ℕ → ℕ → Bool) (branch : Bool) (j : ℕ) :
    List ℕ :=
  blockASlots c κ otId (surv j) (delta j) branch j ++
    blockASlots c κ otId (surv 0) (delta 0) branch 0

/-- Receiver's Stage-2 linear check enforcing `Z_j = Y_j ⊕ (if U then d1 else d0)` (opens to `d0`).
-/
@[expose] def zCheckList (c κ otId : ℕ) (surv : ℕ → Bool) (j : ℕ) (d0 d1 : Bool) : List ℕ :=
  zSlot c κ otId j :: (blockYSlots c κ otId surv j ++ if d0 != d1 then [uSlot c κ otId] else [])

/-- Receiver's XOR-gate linear check for `MajGate.xor dst srcs const` (opens to `const`). -/
@[expose] def circXorList (c κ otId dst : ℕ) (srcs : List ℕ) : List ℕ :=
  majWireSlot c κ otId dst :: srcs.map (majWireSlot c κ otId)

/-- Receiver's Stage-6 opening list for `d = U ⊕ c`. -/
@[expose] def dOpenList (c κ otId slotC : ℕ) : List ℕ :=
  [uSlot c κ otId, slotC]

/-- Sender's Stage-6 opening list for `e = R_{branch} ⊕ m`. -/
@[expose] def eOpenList (c κ otId : ℕ) (surv0 delta0 : ℕ → Bool) (branch : Bool)
    (msgSlot : ℕ) : List ℕ :=
  blockASlots c κ otId surv0 delta0 branch 0 ++ [msgSlot]

/-- Receiver's Stage-6 final consistency check enforcing `slotOut = W ⊕ (if c then e1 else e0)`
(opens to `e0`). -/
@[expose] def finalCheckList (c κ otId slotOut slotC : ℕ) (e0 e1 : Bool) : List ℕ :=
  slotOut :: majWireSlot c κ otId (majCircuit κ).outWire :: if e0 != e1 then [slotC] else []

/-- Helper computing XOR of a `ℕ → Bool` table over `0 .. n - 1`. -/
@[expose] def xorRange (f : ℕ → Bool) (n : ℕ) : Bool :=
  (List.range n).foldl (fun acc k => acc ^^ f k) false

private theorem xorBits_map_eq_foldl {α : Type} (bits : ℕ → Option Bool) (slot : α → ℕ)
    (f : α → Bool) (l : List α) (h : ∀ x ∈ l, bits (slot x) = some (f x)) :
    xorBits bits (l.map slot) = l.foldl (fun acc x => acc ^^ f x) false := by
  have hgen : ∀ init, (l.map slot).foldl (fun acc id => acc ^^ (bits id).getD false) init =
      l.foldl (fun acc x => acc ^^ f x) init := by
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, h x (List.mem_cons_self ..), Option.getD_some]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) _
  exact hgen false

theorem xorBits_blockASlots {bits : ℕ → Option Bool} {c κ otId j : ℕ}
    {surv delta : ℕ → Bool} {branch : Bool} {a : ℕ → Bool}
    (h : ∀ k < privRep κ, bits (aSlot c κ otId j k (surv k) (delta k ^^ branch)) = some (a k)) :
    xorBits bits (blockASlots c κ otId surv delta branch j) = xorRange a (privRep κ) :=
  xorBits_map_eq_foldl bits _ a _ fun k hk => h k (List.mem_range.mp hk)

theorem xorBits_blockYSlots {bits : ℕ → Option Bool} {c κ otId j : ℕ}
    {surv : ℕ → Bool} {y : ℕ → Bool}
    (h : ∀ k < privRep κ, bits (ySlot c κ otId j k (surv k)) = some (y k)) :
    xorBits bits (blockYSlots c κ otId surv j) = xorRange y (privRep κ) :=
  xorBits_map_eq_foldl bits _ y _ fun k hk => h k (List.mem_range.mp hk)

theorem xorBits_cons (bits : ℕ → Option Bool) (id : ℕ) (rest : List ℕ) :
    xorBits bits (id :: rest) = ((bits id).getD false ^^ xorBits bits rest) := by
  have h := xorBits_append bits [id] rest
  simpa [xorBits] using h

theorem xorBits_zCheckList {bits : ℕ → Option Bool} {c κ otId j : ℕ}
    {surv : ℕ → Bool} {d0 d1 zBit uBit yVal : Bool}
    (hz : bits (zSlot c κ otId j) = some zBit)
    (hu : bits (uSlot c κ otId) = some uBit)
    (hy : xorBits bits (blockYSlots c κ otId surv j) = yVal) :
    xorBits bits (zCheckList c κ otId surv j d0 d1) =
      (zBit ^^ yVal ^^ if d0 != d1 then uBit else false) := by
  unfold zCheckList
  rw [xorBits_cons, xorBits_append, hz, Option.getD_some, hy]
  cases d0 <;> cases d1 <;> simp [xorBits, hu]

theorem zCheck_iff (zBit yVal uBit d0 d1 : Bool) :
    (zBit ^^ yVal ^^ if d0 != d1 then uBit else false) = d0 ↔
      zBit = (yVal ^^ if uBit then d1 else d0) := by
  cases zBit <;> cases yVal <;> cases uBit <;> cases d0 <;> cases d1 <;> decide

theorem xorBits_circXorList {bits : ℕ → Option Bool} {c κ otId dst : ℕ} {srcs : List ℕ}
    {w : ℕ → Bool}
    (hd : bits (majWireSlot c κ otId dst) = some (w dst))
    (hs : ∀ x ∈ srcs, bits (majWireSlot c κ otId x) = some (w x)) :
    xorBits bits (circXorList c κ otId dst srcs) =
      (w dst ^^ srcs.foldl (fun acc x => acc ^^ w x) false) := by
  unfold circXorList
  rw [xorBits_cons, hd, Option.getD_some, xorBits_map_eq_foldl bits _ w srcs hs]

theorem circXor_iff (d v const : Bool) : (d ^^ v) = const ↔ d = (v ^^ const) := by
  cases d <;> cases v <;> cases const <;> decide

theorem xorBits_dOpenList {bits : ℕ → Option Bool} {c κ otId slotC : ℕ} {uBit cBit : Bool}
    (hu : bits (uSlot c κ otId) = some uBit) (hc : bits slotC = some cBit) :
    xorBits bits (dOpenList c κ otId slotC) = (uBit ^^ cBit) := by
  simp [dOpenList, xorBits, hu, hc]

theorem xorBits_eOpenList {bits : ℕ → Option Bool} {c κ otId msgSlot : ℕ}
    {surv0 delta0 : ℕ → Bool} {branch rVal mBit : Bool}
    (hr : xorBits bits (blockASlots c κ otId surv0 delta0 branch 0) = rVal)
    (hm : bits msgSlot = some mBit) :
    xorBits bits (eOpenList c κ otId surv0 delta0 branch msgSlot) = (rVal ^^ mBit) := by
  unfold eOpenList
  rw [xorBits_append, hr]
  simp [xorBits, hm]

theorem xorBits_finalCheckList {bits : ℕ → Option Bool} {c κ otId slotOut slotC : ℕ}
    {e0 e1 outBit wBit cBit : Bool}
    (ho : bits slotOut = some outBit)
    (hw : bits (majWireSlot c κ otId (majCircuit κ).outWire) = some wBit)
    (hc : bits slotC = some cBit) :
    xorBits bits (finalCheckList c κ otId slotOut slotC e0 e1) =
      (outBit ^^ wBit ^^ if e0 != e1 then cBit else false) := by
  unfold finalCheckList
  rw [xorBits_cons, xorBits_cons, ho, hw, Option.getD_some, Option.getD_some]
  cases e0 <;> cases e1 <;> simp [xorBits, hc]

theorem beaver_select (b0 b1 r0 r1 c u : Bool) :
    ((if u then r1 else r0) ^^
      if c then (if !(c ^^ u) then r1 else r0) ^^ b1
      else (if c ^^ u then r1 else r0) ^^ b0) = if c then b1 else b0 := by
  cases b0 <;> cases b1 <;> cases r0 <;> cases r1 <;> cases c <;> cases u <;> rfl

/-! ### Non-user list lemmas (`all (· < c) = false`) -/

theorem alignList_not_user (c κ otId : ℕ) (surv delta : ℕ → ℕ → Bool) (branch : Bool) (j : ℕ) :
    (alignList c κ otId surv delta branch j).all (· < c) = false := by
  have h0 : 0 ∈ List.range (privRep κ) := List.mem_range.mpr (privRep_pos κ)
  rw [List.all_eq_false]
  refine ⟨aSlot c κ otId j 0 (surv j 0) (delta j 0 ^^ branch), ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨0, h0, rfl⟩)
  · unfold aSlot a0Slot a1Slot otBase; split_ifs <;> simp <;> omega

theorem zCheckList_not_user (c κ otId : ℕ) (surv : ℕ → Bool) (j : ℕ) (d0 d1 : Bool) :
    (zCheckList c κ otId surv j d0 d1).all (· < c) = false := by
  simp only [zCheckList, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  left; unfold zSlot otBase; omega

theorem circXorList_not_user (c κ otId dst : ℕ) (srcs : List ℕ) :
    (circXorList c κ otId dst srcs).all (· < c) = false := by
  simp only [circXorList, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  left; exact majWireSlot_ge_cap c κ otId dst

theorem dOpenList_not_user (c κ otId slotC : ℕ) :
    (dOpenList c κ otId slotC).all (· < c) = false := by
  simp only [dOpenList, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  left; unfold uSlot otBase; omega

theorem eOpenList_not_user (c κ otId : ℕ) (surv0 delta0 : ℕ → Bool) (branch : Bool)
    (msgSlot : ℕ) :
    (eOpenList c κ otId surv0 delta0 branch msgSlot).all (· < c) = false := by
  have h0 : 0 ∈ List.range (privRep κ) := List.mem_range.mpr (privRep_pos κ)
  rw [List.all_eq_false]
  refine ⟨aSlot c κ otId 0 0 (surv0 0) (delta0 0 ^^ branch), ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨0, h0, rfl⟩)
  · unfold aSlot a0Slot a1Slot otBase; split_ifs <;> simp <;> omega

theorem finalCheckList_not_user (c κ otId slotOut slotC : ℕ) (e0 e1 : Bool) :
    (finalCheckList c κ otId slotOut slotC e0 e1).all (· < c) = false := by
  simp only [finalCheckList, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  right; left; exact majWireSlot_ge_cap c κ otId _

/-- Coin-commit slot `cSSlot` is disjoint from every in-range `a0Slot` of the same OT slot. -/
theorem cSSlot_ne_a0Slot {c κ otId j k : ℕ} {side : Bool}
    (hj : j < majWidth κ) (hk : k < privRep κ) :
    cSSlot c κ otId j k ≠ a0Slot c κ otId j k side := by
  have hr : rotIdx κ j k side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj hk side
  unfold cSSlot a0Slot
  omega

/-- Coin-commit slot `cSSlot` is disjoint from every in-range `a1Slot` of the same OT slot. -/
theorem cSSlot_ne_a1Slot {c κ otId j k : ℕ} {side : Bool}
    (hj : j < majWidth κ) (hk : k < privRep κ) :
    cSSlot c κ otId j k ≠ a1Slot c κ otId j k side := by
  have hr : rotIdx κ j k side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj hk side
  unfold cSSlot a1Slot
  omega

/-- `a0Slot` and `a1Slot` for the same `(otId, j, k, side)` are distinct. -/
theorem a0Slot_ne_a1Slot (c κ otId j k : ℕ) (side : Bool) :
    a0Slot c κ otId j k side ≠ a1Slot c κ otId j k side := by
  unfold a0Slot a1Slot
  omega

/-- `bSlot` and `ySlot` for the same `(otId, j, k, side)` are distinct. -/
theorem bSlot_ne_ySlot (c κ otId j k : ℕ) (side : Bool) :
    bSlot c κ otId j k side ≠ ySlot c κ otId j k side := by
  unfold bSlot ySlot
  omega

private theorem blockASlots_head? (c κ otId : ℕ) (surv delta : ℕ → Bool) (branch : Bool) (j : ℕ) :
    (blockASlots c κ otId surv delta branch j).head? =
      some (aSlot c κ otId j 0 (surv 0) (delta 0 ^^ branch)) := by
  cases hR : privRep κ with
  | zero => exact absurd hR (Nat.ne_of_gt (privRep_pos κ))
  | succ n => simp [blockASlots, List.range_succ_eq_map]

/-- The two Beaver-derandomization opening lists `eOpenList` for opposite branches are distinct. -/
theorem eOpenList_ne_branch (c κ otId slot0 slot1 : ℕ) (surv0 delta0 : ℕ → Bool) (dBit : Bool) :
    eOpenList c κ otId surv0 delta0 dBit slot0 ≠
      eOpenList c κ otId surv0 delta0 (!dBit) slot1 := fun h => by
  have hhd := congrArg List.head? h
  simp only [eOpenList, List.head?_append, blockASlots_head?, Option.some_or,
    Option.some.injEq] at hhd
  generalize delta0 0 = db at hhd
  cases db <;> cases dBit <;> simp [aSlot, a0Slot, a1Slot] at hhd

/-- The two Stage-2 block-alignment opening lists `alignList` for opposite branches are distinct. -/
theorem alignList_ne_branch (c κ otId j : ℕ) (surv delta : ℕ → ℕ → Bool) :
    alignList c κ otId surv delta false j ≠ alignList c κ otId surv delta true j := fun h => by
  have hhd := congrArg List.head? h
  simp only [alignList, List.head?_append, blockASlots_head?, Option.some_or,
    Option.some.injEq] at hhd
  generalize delta j 0 = db at hhd
  cases db <;> simp [aSlot, a0Slot, a1Slot] at hhd

end Cslib.Crypto.Protocols.UC
