/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSteps

/-!
# Honest Three-Party Environment for `authGMWProtocol 3 cap`: Definitions and Infrastructure

Defines the all-honest (`C = ∅`) three-party environment `authGMW3HonestEnv a b` for
`authGMWProtocol 3 cap` together with its phase sub-environments, the non-dependent subroutine
views `pairSt`/`mhSt` used to normalize reads of explicit update chains with `simp`, and the
phase-boundary fact bundles (`HonestBase`, `WireFresh`, `WireShared`, `SacFresh`, `OpenFresh`,
`SyncEffect`) shared by the honest completeness proof (`AuthGMWHonest.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW3HonestEnv`: honest three-party environment.
* `Cslib.Crypto.Protocols.UC.envHonestInit`, `envHonestInput`, `envHonestAnd`,
  `envHonestSacRound`, `envHonestOpen`: phase sub-environments.
* `Cslib.Crypto.Protocols.UC.pairSt`, `mhSt`: non-dependent subroutine views.
* `Cslib.Crypto.Protocols.UC.HonestBase`, `WireFresh`, `WireShared`, `SacFresh`, `OpenFresh`,
  `SyncEffect`: phase-boundary fact bundles.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_authGMWRunMul_honest`: honest multiplication runner with an
  explicit post-state.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Concrete three-party normalization lemmas -/

/-- `peerA3 0 = 1`. -/
@[simp] theorem peerA3_zero : peerA3 0 = 1 := by decide
/-- `peerA3 1 = 0`. -/
@[simp] theorem peerA3_one : peerA3 1 = 0 := by decide
/-- `peerA3 2 = 0`. -/
@[simp] theorem peerA3_two : peerA3 2 = 0 := by decide
/-- `peerB3 0 = 2`. -/
@[simp] theorem peerB3_zero : peerB3 0 = 2 := by decide
/-- `peerB3 1 = 2`. -/
@[simp] theorem peerB3_one : peerB3 1 = 2 := by decide
/-- `peerB3 2 = 1`. -/
@[simp] theorem peerB3_two : peerB3 2 = 1 := by decide

/-- Proof-free edge index of the unordered pair `{i, j}` among three parties. -/
def edge3 : Fin 3 → Fin 3 → Fin (pairCount 3)
  | 0, 2 | 2, 0 => authGMWE02
  | 1, 2 | 2, 1 => authGMWE12
  | _, _ => authGMWE01

/-- `findPair` on three parties agrees with the proof-free `edge3`. -/
@[simp] theorem findPair_eq_edge3 (i j : Fin 3) (h : i ≠ j) : findPair i j h = edge3 i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

/-- `edge3 0 1 = authGMWE01`. -/
@[simp] theorem edge3_01 : edge3 0 1 = authGMWE01 := rfl
/-- `edge3 1 0 = authGMWE01`. -/
@[simp] theorem edge3_10 : edge3 1 0 = authGMWE01 := rfl
/-- `edge3 0 2 = authGMWE02`. -/
@[simp] theorem edge3_02 : edge3 0 2 = authGMWE02 := rfl
/-- `edge3 2 0 = authGMWE02`. -/
@[simp] theorem edge3_20 : edge3 2 0 = authGMWE02 := rfl
/-- `edge3 1 2 = authGMWE12`. -/
@[simp] theorem edge3_12 : edge3 1 2 = authGMWE12 := rfl
/-- `edge3 2 1 = authGMWE12`. -/
@[simp] theorem edge3_21 : edge3 2 1 = authGMWE12 := rfl

/-- `pairRoleOf 0 1 = 0`. -/
@[simp] theorem pairRoleOf_01 : pairRoleOf (0 : Fin 3) 1 = 0 := by decide
/-- `pairRoleOf 1 0 = 1`. -/
@[simp] theorem pairRoleOf_10 : pairRoleOf (1 : Fin 3) 0 = 1 := by decide
/-- `pairRoleOf 0 2 = 0`. -/
@[simp] theorem pairRoleOf_02 : pairRoleOf (0 : Fin 3) 2 = 0 := by decide
/-- `pairRoleOf 2 0 = 1`. -/
@[simp] theorem pairRoleOf_20 : pairRoleOf (2 : Fin 3) 0 = 1 := by decide
/-- `pairRoleOf 1 2 = 0`. -/
@[simp] theorem pairRoleOf_12 : pairRoleOf (1 : Fin 3) 2 = 0 := by decide
/-- `pairRoleOf 2 1 = 1`. -/
@[simp] theorem pairRoleOf_21 : pairRoleOf (2 : Fin 3) 1 = 1 := by decide

/-- The three-party edges `authGMWE01` and `authGMWE02` differ. -/
@[simp] theorem e01_eq_e02 : (authGMWE01 = authGMWE02) = False := by decide
/-- The three-party edges `authGMWE02` and `authGMWE01` differ. -/
@[simp] theorem e02_eq_e01 : (authGMWE02 = authGMWE01) = False := by decide
/-- The three-party edges `authGMWE01` and `authGMWE12` differ. -/
@[simp] theorem e01_eq_e12 : (authGMWE01 = authGMWE12) = False := by decide
/-- The three-party edges `authGMWE12` and `authGMWE01` differ. -/
@[simp] theorem e12_eq_e01 : (authGMWE12 = authGMWE01) = False := by decide
/-- The three-party edges `authGMWE02` and `authGMWE12` differ. -/
@[simp] theorem e02_eq_e12 : (authGMWE02 = authGMWE12) = False := by decide
/-- The three-party edges `authGMWE12` and `authGMWE02` differ. -/
@[simp] theorem e12_eq_e02 : (authGMWE12 = authGMWE02) = False := by decide

attribute [simp] authGMWUpdSub0_zero authGMWUpdSub0_succ authGMWUpdSubPair_zero
  authGMWUpdSubPair_self authGMWUpdSubPair_ne

/-- `fMultiHCom` slot equality is equivalent to equality of wire and slot role. -/
@[simp] theorem mpGMWMultiSlot_eq_iff {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWMultiSlot 3}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) :
    mpGMWMultiSlot 3 κ w₁ s₁ = mpGMWMultiSlot 3 κ w₂ s₂ ↔ w₁ = w₂ ∧ s₁ = s₂ :=
  ⟨mpGMWMultiSlot_inj h1 h2, fun ⟨hw, hs⟩ => hw ▸ hs ▸ rfl⟩

/-- Pairwise slot equality is equivalent to equality of wire and slot role. -/
@[simp] theorem mpGMWPairSlot_eq_iff {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) :
    mpGMWPairSlot κ w₁ s₁ = mpGMWPairSlot κ w₂ s₂ ↔ w₁ = w₂ ∧ s₁ = s₂ :=
  ⟨mpGMWPairSlot_inj h1 h2, fun ⟨hw, hs⟩ => hw ▸ hs ▸ rfl⟩

/-- Pairwise multiplication-session equality is equivalent to equality of wire and role. -/
@[simp] theorem mpGMWMulId_eq_iff {κ w₁ w₂ : ℕ} {m₁ m₂ : AuthGMWMulId}
    (h1 : m₁.inBounds κ) (h2 : m₂.inBounds κ) :
    mpGMWMulId κ w₁ m₁ = mpGMWMulId κ w₂ m₂ ↔ w₁ = w₂ ∧ m₁ = m₂ :=
  ⟨mpGMWMulId_inj h1 h2, fun ⟨hw, hs⟩ => hw ▸ hs ▸ rfl⟩

/-- Every per-wire pairwise slot differs from the pairwise zero slot. -/
@[simp] theorem mpGMWPairSlot_eq_pairZero (κ w : ℕ) (sl : AuthGMWPairSlot) :
    (mpGMWPairSlot κ w sl = mpGMWPairZero) = False := by
  simp [mpGMWPairSlot, mpGMWPairZero]

/-- The pairwise zero slot differs from every per-wire pairwise slot. -/
@[simp] theorem mpGMWPairZero_eq_pairSlot (κ w : ℕ) (sl : AuthGMWPairSlot) :
    (mpGMWPairZero = mpGMWPairSlot κ w sl) = False := by
  simp only [mpGMWPairSlot, mpGMWPairZero, eq_iff_iff, iff_false]
  omega

section InBounds

variable {κ : ℕ}

/-- In-bounds `fMultiHCom` share slot. -/
@[simp] theorem multiSlot_inBounds_share :
    (AuthGMWMultiSlot.share : AuthGMWMultiSlot 3).inBounds κ := trivial
/-- In-bounds `fMultiHCom` local-AND slot. -/
@[simp] theorem multiSlot_inBounds_locAnd :
    (AuthGMWMultiSlot.locAnd : AuthGMWMultiSlot 3).inBounds κ := trivial
/-- In-bounds `fMultiHCom` cross slot. -/
@[simp] theorem multiSlot_inBounds_cross (p : Fin 3) :
    (AuthGMWMultiSlot.cross p : AuthGMWMultiSlot 3).inBounds κ := trivial
/-- Bounds of an `fMultiHCom` sacrifice-mask slot. -/
@[simp] theorem multiSlot_inBounds_sacMask (t : ℕ) :
    (AuthGMWMultiSlot.sacMask t : AuthGMWMultiSlot 3).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of an `fMultiHCom` sacrifice-product slot. -/
@[simp] theorem multiSlot_inBounds_sacProd (t : ℕ) :
    (AuthGMWMultiSlot.sacProd t : AuthGMWMultiSlot 3).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of an `fMultiHCom` sacrifice-coin slot. -/
@[simp] theorem multiSlot_inBounds_sacCoin (t : ℕ) :
    (AuthGMWMultiSlot.sacCoin t : AuthGMWMultiSlot 3).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of an `fMultiHCom` sync mask slot. -/
@[simp] theorem multiSlot_inBounds_mask (v : Fin 3) (k : AuthGMWSyncKind) (r : ℕ) :
    (AuthGMWMultiSlot.mask v k r : AuthGMWMultiSlot 3).inBounds κ ↔ k.inBounds κ ∧ r < κ + 1 :=
  Iff.rfl
/-- In-bounds pairwise share slot. -/
@[simp] theorem pairSlot_inBounds_share : AuthGMWPairSlot.share.inBounds κ := trivial
/-- In-bounds pairwise input-share slot. -/
@[simp] theorem pairSlot_inBounds_inShare : AuthGMWPairSlot.inShare.inBounds κ := trivial
/-- In-bounds pairwise local-AND slot. -/
@[simp] theorem pairSlot_inBounds_locAnd : AuthGMWPairSlot.locAnd.inBounds κ := trivial
/-- In-bounds pairwise `mulAB` slot. -/
@[simp] theorem pairSlot_inBounds_mulAB : AuthGMWPairSlot.mulAB.inBounds κ := trivial
/-- In-bounds pairwise `mulBA` slot. -/
@[simp] theorem pairSlot_inBounds_mulBA : AuthGMWPairSlot.mulBA.inBounds κ := trivial
/-- In-bounds pairwise cross slot. -/
@[simp] theorem pairSlot_inBounds_cross : AuthGMWPairSlot.cross.inBounds κ := trivial
/-- In-bounds pairwise pad slot. -/
@[simp] theorem pairSlot_inBounds_pad (r : Fin 2) : (AuthGMWPairSlot.pad r).inBounds κ := trivial
/-- Bounds of a pairwise sacrifice-mask slot. -/
@[simp] theorem pairSlot_inBounds_sacMask (t : ℕ) :
    (AuthGMWPairSlot.sacMask t).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of a pairwise sacrifice `a · y` slot. -/
@[simp] theorem pairSlot_inBounds_sacMulAY (t : ℕ) :
    (AuthGMWPairSlot.sacMulAY t).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of a pairwise sacrifice `y · a` slot. -/
@[simp] theorem pairSlot_inBounds_sacMulYA (t : ℕ) :
    (AuthGMWPairSlot.sacMulYA t).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of a pairwise sync mask slot. -/
@[simp] theorem pairSlot_inBounds_mask (k : AuthGMWSyncKind) (r : ℕ) :
    (AuthGMWPairSlot.mask k r).inBounds κ ↔ k.inBounds κ ∧ r < κ + 1 := Iff.rfl
/-- In-bounds input multiplication session. -/
@[simp] theorem mulId_inBounds_input : AuthGMWMulId.input.inBounds κ := trivial
/-- In-bounds `ab` multiplication session. -/
@[simp] theorem mulId_inBounds_ab : AuthGMWMulId.ab.inBounds κ := trivial
/-- In-bounds `ba` multiplication session. -/
@[simp] theorem mulId_inBounds_ba : AuthGMWMulId.ba.inBounds κ := trivial
/-- In-bounds pad multiplication session. -/
@[simp] theorem mulId_inBounds_pad (r : Fin 2) : (AuthGMWMulId.pad r).inBounds κ := trivial
/-- Bounds of a sacrifice `a · y` multiplication session. -/
@[simp] theorem mulId_inBounds_sacAY (t : ℕ) : (AuthGMWMulId.sacAY t).inBounds κ ↔ t < κ + 1 :=
  Iff.rfl
/-- Bounds of a sacrifice `y · a` multiplication session. -/
@[simp] theorem mulId_inBounds_sacYA (t : ℕ) : (AuthGMWMulId.sacYA t).inBounds κ ↔ t < κ + 1 :=
  Iff.rfl
/-- In-bounds share sync kind. -/
@[simp] theorem syncKind_inBounds_share : AuthGMWSyncKind.share.inBounds κ := trivial
/-- In-bounds local-AND sync kind. -/
@[simp] theorem syncKind_inBounds_locAnd : AuthGMWSyncKind.locAnd.inBounds κ := trivial
/-- In-bounds cross sync kind. -/
@[simp] theorem syncKind_inBounds_cross : AuthGMWSyncKind.cross.inBounds κ := trivial
/-- Bounds of a sacrifice-mask sync kind. -/
@[simp] theorem syncKind_inBounds_sacMask (t : ℕ) :
    (AuthGMWSyncKind.sacMask t).inBounds κ ↔ t < κ + 1 := Iff.rfl

end InBounds

/-! ### Non-dependent views of the subroutine state -/

/-- Non-dependent view of pairwise session `e` of a three-party subroutine state. -/
def pairSt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} (sub : AuthGMWSubState 3 cap κ C)
    (e : Fin (pairCount 3)) : HComMulState :=
  sub e.succ

/-- Non-dependent view of the `fMultiHCom` session `0` of a three-party subroutine state. -/
def mhSt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} (sub : AuthGMWSubState 3 cap κ C) :
    MultiHComState 3 :=
  sub 0

/-- Reading `hcomAnd` of pairwise session `e.succ` goes through `pairSt`. -/
@[simp] theorem sub_succ_hcomAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) :
    (sub e.succ).hcomAnd = (pairSt sub e).hcomAnd := rfl

/-- Reading `mulSlots` of pairwise session `e.succ` goes through `pairSt`. -/
@[simp] theorem sub_succ_mulSlots {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) :
    (sub e.succ).mulSlots = (pairSt sub e).mulSlots := rfl

/-- Reading `corrupt` of pairwise session `e.succ` goes through `pairSt`. -/
@[simp] theorem sub_succ_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) :
    (sub e.succ).corrupt = (pairSt sub e).corrupt := rfl

/-- Reading the banks of session `0` goes through `mhSt`. -/
@[simp] theorem sub_zero_bank {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) : (sub 0).bank = (mhSt sub).bank := rfl

/-- `pairSt` of a pairwise-session update is a non-dependent update. -/
@[simp] theorem pairSt_update_succ {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) (hm : HComMulState)
    (e' : Fin (pairCount 3)) :
    pairSt (Function.update sub e.succ hm) e' = Function.update (pairSt sub) e hm e' := by
  by_cases h : e' = e
  · subst h
    rw [Function.update_self]
    exact authGMWUpdSubPair_self sub e' hm
  · rw [Function.update_of_ne h]
    exact authGMWUpdSubPair_ne sub h hm

/-- `pairSt` ignores updates of session `0`. -/
@[simp] theorem pairSt_update_zero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (mh : MultiHComState 3) (e : Fin (pairCount 3)) :
    pairSt (Function.update sub 0 mh) e = pairSt sub e :=
  authGMWUpdSub0_succ sub mh e

/-- `mhSt` of an update of session `0`. -/
@[simp] theorem mhSt_update_zero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (mh : MultiHComState 3) :
    mhSt (Function.update sub 0 mh) = mh :=
  authGMWUpdSub0_zero sub mh

/-- `mhSt` ignores updates of pairwise sessions. -/
@[simp] theorem mhSt_update_succ {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) (hm : HComMulState) :
    mhSt (Function.update sub e.succ hm) = mhSt sub :=
  authGMWUpdSubPair_zero sub e hm

/-- Initial subroutine state used by `eval_exec_of_authGMWRunsProb` at `C = ∅`. -/
abbrev honestSub0 (cap : ℕ → ℕ) (κ : ℕ) : AuthGMWSubState 3 cap κ ∅ :=
  Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
    (fun e => HComMulState.init (authGMWPairCap cap κ)
      (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) ∅))

/-- Pairwise sessions of `honestSub0` are initial. -/
@[simp] theorem pairSt_honestSub0 (cap : ℕ → ℕ) (κ : ℕ) (e : Fin (pairCount 3)) :
    pairSt (honestSub0 cap κ) e = HComMulState.init (authGMWPairCap cap κ)
      (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) ∅) := rfl

/-- Session `0` of `honestSub0` is initial. -/
@[simp] theorem mhSt_honestSub0 (cap : ℕ → ℕ) (κ : ℕ) :
    mhSt (honestSub0 cap κ) = MultiHComState.init 3 (authGMWMultiCap 3 cap κ) := rfl

/-- Banks of an initial `HComMulState`. -/
@[simp] theorem HComMulState.init_bank (c : ℕ) (C : Finset (Fin 2)) (r : Fin 2) :
    (HComMulState.init c C).hcomAnd.hcom.bank r = { cap := c } := rfl

/-- AND slots of an initial `HComMulState`. -/
@[simp] theorem HComMulState.init_andSlots (c : ℕ) (C : Finset (Fin 2)) :
    (HComMulState.init c C).hcomAnd.andSlots = fun _ _ => .idle := rfl

/-- Multiplication slots of an initial `HComMulState`. -/
@[simp] theorem HComMulState.init_mulSlots (c : ℕ) (C : Finset (Fin 2)) :
    (HComMulState.init c C).mulSlots = fun _ => {} := rfl

/-- Corruption set of an initial `HComMulState`. -/
@[simp] theorem HComMulState.init_corrupt (c : ℕ) (C : Finset (Fin 2)) :
    (HComMulState.init c C).corrupt = C := rfl

/-- Banks of an initial three-party `MultiHComState`. -/
@[simp] theorem MultiHComState.init_bank_three (c : ℕ) (i : Fin 3) :
    (MultiHComState.init 3 c).bank i = { cap := c } := rfl

/-! ### Well-formedness and step automation -/

/-- WF after updating one `fMultiHCom` bank by a cap/abort-preserving function. -/
theorem AuthGMWSubWF.mhUpd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) (i : Fin 3)
    (f : MultiHComBank 3 → MultiHComBank 3) (hcap : ∀ bk, (f bk).cap = bk.cap)
    (hab : ∀ bk, (f bk).aborted = bk.aborted) :
    AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) i f)) :=
  authGMWSubWF_upd0 hwf (fun j => by
      by_cases h : j = i
      · subst h
        simp only [mhUpdBank, Function.update_self, hcap]
        exact hwf.mhCap j
      · simp only [mhUpdBank, Function.update_of_ne h]
        exact hwf.mhCap j)
    (fun j => by
      by_cases h : j = i
      · subst h
        simp only [mhUpdBank, Function.update_self, hab]
        exact hwf.mhNab j
      · simp only [mhUpdBank, Function.update_of_ne h]
        exact hwf.mhNab j)

/-- WF after replacing session `0` by a state with unchanged bank caps and abort flags. -/
theorem AuthGMWSubWF.mhSet {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) (mh : MultiHComState 3)
    (hcap : ∀ i, (mh.bank i).cap = ((sub 0).bank i).cap)
    (hab : ∀ i, (mh.bank i).aborted = ((sub 0).bank i).aborted) :
    AuthGMWSubWF cap κ C (Function.update sub 0 mh) :=
  authGMWSubWF_upd0 hwf (fun i => (hcap i).trans (hwf.mhCap i))
    (fun i => (hab i).trans (hwf.mhNab i))

/-- WF after replacing a pairwise session by a cap/abort/corruption-preserving state. -/
theorem AuthGMWSubWF.pairUpd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) (e : Fin (pairCount 3))
    (hm : HComMulState)
    (hcap : ∀ r, (hm.hcomAnd.hcom.bank r).cap = ((sub e.succ).hcomAnd.hcom.bank r).cap)
    (hab : ∀ r, (hm.hcomAnd.hcom.bank r).aborted = ((sub e.succ).hcomAnd.hcom.bank r).aborted)
    (hcor : hm.corrupt = (sub e.succ).corrupt) :
    AuthGMWSubWF cap κ C (Function.update sub e.succ hm) :=
  authGMWSubWF_updPair hwf e (fun r => (hcap r).trans (hwf.pairCap e r))
    (fun r => (hab r).trans (hwf.pairNab e r)) (hcor.trans (hwf.pairCor e))

/-- Consequence rule for `AuthGMWRunsUnit`. -/
theorem AuthGMWRunsUnit.mono {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {prog : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P Q : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (h : AuthGMWRunsUnit cap κ C st sub prog P) (hPQ : ∀ st' sub', P st' sub' → Q st' sub') :
    AuthGMWRunsUnit cap κ C st sub prog Q := fun k p hk =>
  h k p fun st' sub' hp => hk st' sub' (hPQ st' sub' hp)

/-- A subroutine state agreeing with `sub` off session `e.succ` is a single update of `sub`. -/
theorem sub_eq_update_of {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub sub' : AuthGMWSubState 3 cap κ C} {e : Fin (pairCount 3)} {hm : HComMulState}
    (hoth : ∀ j : Fin (pairCount 3 + 1), j ≠ e.succ → sub' j = sub j)
    (heq : sub' e.succ = hm) : sub' = Function.update sub e.succ hm := by
  funext j
  by_cases hj : j = e.succ
  · subst hj
    rw [heq]
    exact (authGMWUpdSubPair_self sub e hm).symm
  · rw [hoth j hj]
    exact (Function.update_of_ne hj _ sub).symm

/-- Honest (`C = ∅`) pairwise multiplication runner with an explicit post-state. -/
theorem runs_authGMWRunMul_honest {cap : ℕ → ℕ} {κ : ℕ}
    (e : Fin (pairCount 3)) (mId : ℕ) (sp : MulSpec) (vA vB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (hmId : mId < authGMWPairCap cap κ)
    (hreq0 : ((sub e.succ).mulSlots mId).req 0 = some sp)
    (hreq1 : ((sub e.succ).mulSlots mId).req 1 = some sp)
    (hsh : ((sub e.succ).mulSlots mId).shares = none)
    (hd0 : ((sub e.succ).mulSlots mId).delivered 0 = false)
    (hd1 : ((sub e.succ).mulSlots mId).delivered 1 = false)
    (ha0 : ((sub e.succ).mulSlots mId).aborted 0 = false)
    (ha1 : ((sub e.succ).mulSlots mId).aborted 1 = false)
    (hA : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idA = some vA)
    (hB : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idB = some vB)
    (hU : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idU = none)
    (hV : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idV = none) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvRunMul e mId) fun st' sub' =>
      st' = st ∧ ∃ u : Bool, sub' = Function.update sub e.succ
        ((((sub e.succ).setMul mId { (sub e.succ).mulSlots mId with
            shares := some (u, u ^^ (vA && vB)), outCommitted := fun _ => true,
            delivered := fun _ => true }).setBankBit 0 sp.idU u).setBankBit 1 sp.idV
          (u ^^ (vA && vB))) := by
  refine (runs_authGMWRunMul e mId sp vA vB hwf hmId hreq0 hreq1 hsh hd0 hd1 ha0 ha1 hA hB hU
    hV).mono fun st' sub' ⟨hst, _, hoth, u, v, huv, _, hsub⟩ => ⟨hst, u, ?_⟩
  have hv : v = (u ^^ (vA && vB)) := by
    rw [← huv]
    cases u <;> cases v <;> rfl
  subst hv
  exact sub_eq_update_of hoth hsub

/-! ### Environment -/

/-- Initialization phase: every party commits `false` at the pairwise zero slot. -/
def envHonestInit : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.initZero 0)
  let _ ← authGMWEnvN (.initZero 1)
  let _ ← authGMWEnvN (.initZero 2)
  pure ()

/-- All six ordered-pair honest sync schedules (`κ + 1` rounds each) for kind `k` on wire `w`. -/
def envHonestSync6 (κ : ℕ) (k : AuthGMWSyncKind) (w : ℕ) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvSyncHonestAll κ 0 1 (by decide) k w
  let _ ← authGMWEnvSyncHonestAll κ 0 2 (by decide) k w
  let _ ← authGMWEnvSyncHonestAll κ 1 0 (by decide) k w
  let _ ← authGMWEnvSyncHonestAll κ 1 2 (by decide) k w
  let _ ← authGMWEnvSyncHonestAll κ 2 0 (by decide) k w
  authGMWEnvSyncHonestAll κ 2 1 (by decide) k w

/-- Deliver every sender's `fMultiHCom` commitment at `slot` to both other parties. -/
def envHonestDelivCom6 (slot : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHBack (.deliverCommit 0 slot 1)
  let _ ← authGMWEnvMHBack (.deliverCommit 0 slot 2)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 slot 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 slot 2)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 slot 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 slot 1)
  pure ()

/-- Deliver every sender `s`'s `fMultiHCom` opening of `ids s` to both other parties. -/
def envHonestDelivOpen6 (ids : Fin 3 → List ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHBack (.deliverOpen 0 (ids 0) 1)
  let _ ← authGMWEnvMHBack (.deliverOpen 0 (ids 0) 2)
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (ids 1) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (ids 1) 2)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (ids 2) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (ids 2) 1)
  pure ()

/-- Deliver both roles' pairwise openings of `ids` on all three edges. -/
def envHonestDelivPairOpen6 (ids : List ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvDelivPairOpen authGMWE01 0 ids
  let _ ← authGMWEnvDelivPairOpen authGMWE01 1 ids
  let _ ← authGMWEnvDelivPairOpen authGMWE02 0 ids
  let _ ← authGMWEnvDelivPairOpen authGMWE02 1 ids
  let _ ← authGMWEnvDelivPairOpen authGMWE12 0 ids
  authGMWEnvDelivPairOpen authGMWE12 1 ids

/-- Deliver both roles' pending local-AND proofs at target slot `idD` on all three edges. -/
def envHonestDelivAnd6 (idD : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvPairBack authGMWE01 (.hcomAnd (.deliverAnd 0 idD))
  let _ ← authGMWEnvPairBack authGMWE01 (.hcomAnd (.deliverAnd 1 idD))
  let _ ← authGMWEnvPairBack authGMWE02 (.hcomAnd (.deliverAnd 0 idD))
  let _ ← authGMWEnvPairBack authGMWE02 (.hcomAnd (.deliverAnd 1 idD))
  let _ ← authGMWEnvPairBack authGMWE12 (.hcomAnd (.deliverAnd 0 idD))
  let _ ← authGMWEnvPairBack authGMWE12 (.hcomAnd (.deliverAnd 1 idD))
  pure ()

/-- Input-wire command and start sub-phase for wire `w` owned by `o` with input bit `b`. -/
def envHonestInputCmd (w : ℕ) (o : Fin 3) (b : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP o (.commitInput w o b)
  let _ ← authGMWEnvP (peerA3 o) (.commitInput w o false)
  let _ ← authGMWEnvP (peerB3 o) (.commitInput w o false)
  let _ ← authGMWEnvN (.startWire o w (.input o))
  let _ ← authGMWEnvN (.startWire (peerA3 o) w (.input o))
  let _ ← authGMWEnvN (.startWire (peerB3 o) w (.input o))
  pure ()

/-- Input-mask multiplication and share sub-phase for wire `w` owned by `o`. -/
def envHonestInputShare (κ w : ℕ) (o : Fin 3) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvRunMul (edge3 o (peerA3 o)) (mpGMWMulId κ w .input)
  let _ ← authGMWEnvRunMul (edge3 o (peerB3 o)) (mpGMWMulId κ w .input)
  let _ ← authGMWEnvN (.finishInputShare o w)
  let _ ← authGMWEnvN (.finishInputShare (peerA3 o) w)
  let _ ← authGMWEnvN (.finishInputShare (peerB3 o) w)
  pure ()

/-- Input-wire command, start, input-mask multiplication, and share sub-phase for wire `w` owned
by `o` with input bit `b`. -/
def envHonestInputStart (κ w : ℕ) (o : Fin 3) (b : Bool) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envHonestInputCmd w o b
  envHonestInputShare κ w o

/-- Input-wire check-delivery and finalization sub-phase for wire `w` owned by `o`. -/
def envHonestInputFinish (κ w : ℕ) (o : Fin 3) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ w .share)
  let _ ← authGMWEnvDelivPairOpen (edge3 o (peerA3 o)) (pairRoleOf (peerA3 o) o)
    (mpGMWPairLinIn κ w)
  let _ ← authGMWEnvDelivPairOpen (edge3 o (peerB3 o)) (pairRoleOf (peerB3 o) o)
    (mpGMWPairLinIn κ w)
  let _ ← authGMWEnvN (.finalizeWire w (.input o))
  pure ()

/-- Full honest input phase for wire `w` owned by `o` with input bit `b`. -/
def envHonestInput (κ w : ℕ) (o : Fin 3) (b : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envHonestInputStart κ w o b
  let _ ← envHonestSync6 κ .share w
  envHonestInputFinish κ w o

/-- AND-gate command, start, cross-term multiplication, and share sub-phase for wire
`2 = and 0 1`. -/
def envHonestAndStart (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.gate 2 (.and 0 1))
  let _ ← authGMWEnvP 1 (.gate 2 (.and 0 1))
  let _ ← authGMWEnvP 2 (.gate 2 (.and 0 1))
  let _ ← authGMWEnvN (.startWire 0 2 (.gate (.and 0 1)))
  let _ ← authGMWEnvN (.startWire 1 2 (.gate (.and 0 1)))
  let _ ← authGMWEnvN (.startWire 2 2 (.gate (.and 0 1)))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvRunMul authGMWE12 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE12 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvN (.finishAndShare 0 2)
  let _ ← authGMWEnvN (.finishAndShare 1 2)
  let _ ← authGMWEnvN (.finishAndShare 2 2)
  pure ()

/-- AND-gate check-delivery sub-phase for wire `2`. -/
def envHonestAndDeliver (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envHonestDelivAnd6 (mpGMWPairSlot κ 2 .locAnd)
  let _ ← envHonestDelivPairOpen6 (mpGMWPairLinCross κ 2)
  envHonestDelivOpen6 fun s => mpGMWLinAnd κ 2 s

/-- Full honest AND-gate phase for wire `2 = and 0 1` (before the sacrifice rounds). -/
def envHonestAnd (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envHonestAndStart κ
  let _ ← envHonestSync6 κ .share 2
  let _ ← envHonestSync6 κ .locAnd 2
  let _ ← envHonestSync6 κ .cross 2
  envHonestAndDeliver κ

/-- Sacrifice round `t` mask, sync, product, and commitment-delivery sub-phase on wire `2`. -/
def envHonestSacPrep (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.sacStart 0 2 t)
  let _ ← authGMWEnvN (.sacStart 1 2 t)
  let _ ← authGMWEnvN (.sacStart 2 2 t)
  let _ ← envHonestSync6 κ (.sacMask t) 2
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacAY t))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacYA t))
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacAY t))
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacYA t))
  let _ ← authGMWEnvRunMul authGMWE12 (mpGMWMulId κ 2 (.sacAY t))
  let _ ← authGMWEnvRunMul authGMWE12 (mpGMWMulId κ 2 (.sacYA t))
  let _ ← authGMWEnvN (.sacFinishProd 0 2 t)
  let _ ← authGMWEnvN (.sacFinishProd 1 2 t)
  let _ ← authGMWEnvN (.sacFinishProd 2 2 t)
  let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 .share)
  let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacMask t))
  envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacProd t))

/-- Sacrifice round `t` coin commit/open sub-phase on wire `2`. -/
def envHonestSacCoin (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.sacCommitCoin 0 2 t)
  let _ ← authGMWEnvN (.sacCommitCoin 1 2 t)
  let _ ← authGMWEnvN (.sacCommitCoin 2 2 t)
  let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacCoin t))
  let _ ← authGMWEnvN (.sacOpenCoin 0 2 t)
  let _ ← authGMWEnvN (.sacOpenCoin 1 2 t)
  let _ ← authGMWEnvN (.sacOpenCoin 2 2 t)
  envHonestDelivOpen6 fun _ => mpGMWSacCoinIds 3 κ 2 t

/-- XOR of the three senders' backdoor-observed `fMultiHCom` openings of `ids`. -/
def envHonestPublicXor (ids : List ℕ) : ProbOracleComp AuthGMWExecSpec3 Bool := do
  let r0 ← authGMWEnvMHBack (.queryOpen 0 ids)
  let r1 ← authGMWEnvMHBack (.queryOpen 1 ids)
  let r2 ← authGMWEnvMHBack (.queryOpen 2 ids)
  pure (authGMWExtractBackMHOpen 0 ids r0 ^^ authGMWExtractBackMHOpen 1 ids r1 ^^
    authGMWExtractBackMHOpen 2 ids r2)

/-- Sacrifice round `t` `d`/`v` open-and-verify sub-phase on wire `2`. -/
def envHonestSacCheck (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let e ← envHonestPublicXor (mpGMWSacCoinIds 3 κ 2 t)
  let _ ← authGMWEnvN (.sacOpenD 0 2 t)
  let _ ← authGMWEnvN (.sacOpenD 1 2 t)
  let _ ← authGMWEnvN (.sacOpenD 2 2 t)
  let _ ← envHonestDelivOpen6 fun _ => mpGMWSacDIds 3 κ 2 0 t e
  let d ← envHonestPublicXor (mpGMWSacDIds 3 κ 2 0 t e)
  let _ ← authGMWEnvN (.sacOpenV 0 2 t)
  let _ ← authGMWEnvN (.sacOpenV 1 2 t)
  let _ ← authGMWEnvN (.sacOpenV 2 2 t)
  let _ ← envHonestDelivOpen6 fun _ => mpGMWSacVIds 3 κ 2 1 t e d
  let _ ← authGMWEnvN (.sacVerify 0 2 t)
  let _ ← authGMWEnvN (.sacVerify 1 2 t)
  let _ ← authGMWEnvN (.sacVerify 2 2 t)
  pure ()

/-- Complete honest sacrifice round `t` on AND wire `2`. -/
def envHonestSacRound (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envHonestSacPrep κ t
  let _ ← envHonestSacCoin κ t
  envHonestSacCheck κ t

/-- Honest opening of wire `2` to party `0` via `0 × 0` pads on edges `{0, 1}` and `{0, 2}`. -/
def envHonestOpen (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.openTo 2 0)
  let _ ← authGMWEnvP 1 (.openTo 2 0)
  let _ ← authGMWEnvP 2 (.openTo 2 0)
  let _ ← authGMWEnvN (.startOpen 0 2 0)
  let _ ← authGMWEnvN (.startOpen 1 2 0)
  let _ ← authGMWEnvN (.startOpen 2 2 0)
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.pad 0))
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.pad 0))
  let _ ← authGMWEnvN (.sendOpen 1 2 0)
  let _ ← authGMWEnvN (.sendOpen 2 2 0)
  let _ ← authGMWEnvDelivPairOpen authGMWE01 1 (mpGMWPairLinOpen κ 2 0)
  let _ ← authGMWEnvDelivPairOpen authGMWE02 1 (mpGMWPairLinOpen κ 2 0)
  let _ ← authGMWEnvN (.finalizeOpen 2 0)
  pure ()

/-- All-honest (`C = ∅`) three-party environment for `authGMWProtocol 3 cap`: party `0` commits
input `a` on wire `0`, party `1` commits input `b` on wire `1`, and all parties evaluate wire
`2 = and 0 1`. The environment drives every network step of the protocol: zero-slot
initialization, input sharing through pairwise `fHComMul` `0 × 0` multiplications, all
cross-functionality sync checks (`κ + 1` rounds for every ordered pair, slot kind and wire),
pairwise AND cross-term multiplications, all `κ + 1` sacrificing multiplication-check rounds,
`finalizeWire` for every wire, and the padded opening of wire `2` to party `0`. It returns `true`
iff party `0`'s `queryOpen 2` reports `opened (a && b)`. -/
def authGMW3HonestEnv (a b : Bool) :
    Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3) :=
  fun κ _ => do
    let _ ← envHonestInit
    let _ ← envHonestInput κ 0 0 a
    let _ ← envHonestInput κ 1 1 b
    let _ ← envHonestAnd κ
    let _ ← (List.range (κ + 1)).foldlM (fun _ t => envHonestSacRound κ t) ()
    let _ ← authGMWEnvN (.finalizeWire 2 (.gate (.and 0 1)))
    let _ ← envHonestOpen κ
    let r ← authGMWEnvP 0 (.queryOpen 2)
    pure (decide (r = some (.opened (a && b))))

/-! ### Phase-boundary fact bundles -/

section Facts

variable {cap : ℕ → ℕ} {κ : ℕ}

/-- Facts holding at every phase boundary after initialization. -/
structure HonestBase (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- Subroutine well-formedness. -/
  wf : AuthGMWSubWF cap κ ∅ sub
  /-- No party has aborted. -/
  aborted : ∀ i, (st.party i).aborted = false
  /-- Every party has committed its pairwise zero slots. -/
  zeroCommitted : ∀ i, (st.party i).zeroCommitted = true
  /-- Every pairwise bank holds `false` at the zero slot. -/
  zeroSlot : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false

/-- Wire `w` untouched: every wire-`w` party flag, slot, session and sync key is initial. -/
structure WireFresh (w : ℕ) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) :
    Prop where
  /-- No wire command. -/
  wireCmd : ∀ i, (st.party i).wireCmd w = none
  /-- Not started. -/
  started : ∀ i, (st.party i).started w = false
  /-- No share committed. -/
  shareCommitted : ∀ i, (st.party i).shareCommitted w = false
  /-- Not ready. -/
  ready : ∀ i, (st.party i).ready w = false
  /-- Not opened. -/
  opened : ∀ i, (st.party i).opened w = none
  /-- No opening votes. -/
  openVote : ∀ i r, (st.party i).openVote (w, r) = false
  /-- No opening started. -/
  openStarted : ∀ i r, (st.party i).openStarted (w, r) = false
  /-- No opening sent. -/
  openSent : ∀ i r, (st.party i).openSent (w, r) = false
  /-- No sacrifice round started. -/
  sacStarted : ∀ i t, (st.party i).sacStarted (w, t) = false
  /-- No sacrifice product committed. -/
  sacProdCommitted : ∀ i t, (st.party i).sacProdCommitted (w, t) = false
  /-- No sacrifice coin committed. -/
  sacCoinCommitted : ∀ i t, (st.party i).sacCoinCommitted (w, t) = false
  /-- No sacrifice coin opened. -/
  sacCoinOpened : ∀ i t, (st.party i).sacCoinOpened (w, t) = false
  /-- No sacrifice `d` opened. -/
  sacDOpened : ∀ i t, (st.party i).sacDOpened (w, t) = false
  /-- No sacrifice `v` opened. -/
  sacVOpened : ∀ i t, (st.party i).sacVOpened (w, t) = false
  /-- No sacrifice round verified. -/
  sacVerified : ∀ i t, (st.party i).sacVerified (w, t) = false
  /-- No sync mask committed. -/
  syncMask : ∀ i sk, sk.wire = w → (st.party i).syncMaskCommitted sk = false
  /-- No sync round verified. -/
  syncVer : ∀ i sk, sk.wire = w → (st.party i).syncVerified sk = false
  /-- No sync challenge. -/
  pubCh : ∀ sk, sk.wire = w → st.pub.syncChallenge sk = none
  /-- No sync response. -/
  pubResp : ∀ sk, sk.wire = w → st.pub.syncResponse sk = none
  /-- No `fMultiHCom` slot of wire `w` committed. -/
  mhBits : ∀ i sl, sl.inBounds κ → ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w sl) = none
  /-- No pairwise slot of wire `w` committed. -/
  pBits : ∀ e r sl, sl.inBounds κ →
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) = none
  /-- No pairwise AND slot of wire `w` used. -/
  pAnd : ∀ e r sl, sl.inBounds κ → (pairSt sub e).hcomAnd.andSlots r (mpGMWPairSlot κ w sl) = .idle
  /-- No pairwise multiplication session of wire `w` used. -/
  pMul : ∀ e m, m.inBounds κ → (pairSt sub e).mulSlots (mpGMWMulId κ w m) = {}

/-- Wire `w` defined by `op` and additively shared as `s` (all parties have committed). -/
structure WireShared (w : ℕ) (op : AuthGMWWireOp 3) (s : Fin 3 → Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- Wire command recorded. -/
  wireCmd : ∀ i, (st.party i).wireCmd w = some op
  /-- Started. -/
  started : ∀ i, (st.party i).started w = true
  /-- Share committed. -/
  shareCommitted : ∀ i, (st.party i).shareCommitted w = true
  /-- Local shares. -/
  share : ∀ i, (st.party i).share w = s i
  /-- `fMultiHCom` share commitments. -/
  mhShare : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w .share) = some (s i)
  /-- Pairwise share commitments. -/
  pShare : ∀ i j, i ≠ j →
    ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits (mpGMWPairSlot κ w .share) =
      some (s i)

/-- Sacrifice rounds `≥ t` of AND wire `2` untouched. -/
structure SacFresh (t : ℕ) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) :
    Prop where
  /-- Not started. -/
  sacStarted : ∀ i t', t ≤ t' → (st.party i).sacStarted (2, t') = false
  /-- No product committed. -/
  sacProdCommitted : ∀ i t', t ≤ t' → (st.party i).sacProdCommitted (2, t') = false
  /-- No coin committed. -/
  sacCoinCommitted : ∀ i t', t ≤ t' → (st.party i).sacCoinCommitted (2, t') = false
  /-- No coin opened. -/
  sacCoinOpened : ∀ i t', t ≤ t' → (st.party i).sacCoinOpened (2, t') = false
  /-- No `d` opened. -/
  sacDOpened : ∀ i t', t ≤ t' → (st.party i).sacDOpened (2, t') = false
  /-- No `v` opened. -/
  sacVOpened : ∀ i t', t ≤ t' → (st.party i).sacVOpened (2, t') = false
  /-- Not verified. -/
  sacVerified : ∀ i t', t ≤ t' → (st.party i).sacVerified (2, t') = false
  /-- No sacrifice-mask sync mask committed. -/
  syncMask : ∀ i s v t' r, t ≤ t' →
    (st.party i).syncMaskCommitted ⟨s, v, .sacMask t', 2, r⟩ = false
  /-- No sacrifice-mask sync round verified. -/
  syncVer : ∀ i s v t' r, t ≤ t' → (st.party i).syncVerified ⟨s, v, .sacMask t', 2, r⟩ = false
  /-- No sacrifice-mask sync challenge. -/
  pubCh : ∀ s v t' r, t ≤ t' → st.pub.syncChallenge ⟨s, v, .sacMask t', 2, r⟩ = none
  /-- No sacrifice-mask sync response. -/
  pubResp : ∀ s v t' r, t ≤ t' → st.pub.syncResponse ⟨s, v, .sacMask t', 2, r⟩ = none
  /-- No sacrifice `fMultiHCom` slot committed. -/
  mhBits : ∀ i t', t ≤ t' → t' < κ + 1 →
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t')) = none ∧
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t')) = none ∧
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t')) = none
  /-- No sacrifice-mask sync mask slot committed in `fMultiHCom`. -/
  mhMask : ∀ i v t' r, t ≤ t' → t' < κ + 1 → r < κ + 1 →
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.mask v (.sacMask t') r)) = none
  /-- No sacrifice pairwise slot committed. -/
  pBits : ∀ e r t', t ≤ t' → t' < κ + 1 →
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMask t')) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t')) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t')) = none
  /-- No sacrifice-mask sync mask slot committed in pairwise banks. -/
  pMask : ∀ e r t' r', t ≤ t' → t' < κ + 1 → r' < κ + 1 →
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.mask (.sacMask t') r')) = none
  /-- No sacrifice multiplication session used. -/
  pMul : ∀ e t', t ≤ t' → t' < κ + 1 →
    (pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacAY t')) = {} ∧
    (pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacYA t')) = {}

/-- Opening of wire `2` not yet started. -/
structure OpenFresh (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- No opening votes. -/
  openVote : ∀ i r, (st.party i).openVote (2, r) = false
  /-- No opening started. -/
  openStarted : ∀ i r, (st.party i).openStarted (2, r) = false
  /-- No opening sent. -/
  openSent : ∀ i r, (st.party i).openSent (2, r) = false
  /-- Not opened. -/
  opened : ∀ i, (st.party i).opened 2 = none
  /-- No pad slot committed. -/
  pBits : ∀ e r rr, ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.pad rr)) = none
  /-- No pad multiplication session used. -/
  pMul : ∀ e rr, (pairSt sub e).mulSlots (mpGMWMulId κ 2 (.pad rr)) = {}

/-- Effect of running `envHonestSync6 κ k w` from `(st, sub)` to `(st', sub')`. -/
structure SyncEffect (k : AuthGMWSyncKind) (w : ℕ) (st st' : AuthGMWHybridState 3)
    (sub sub' : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- Final well-formedness. -/
  wf : AuthGMWSubWF cap κ ∅ sub'
  /-- Only sync bookkeeping fields of the party states change. -/
  party : ∃ M B V : Fin 3 → AuthGMWSyncKey 3 → Bool, ∀ i, st'.party i =
    { st.party i with syncMaskCommitted := M i, syncMaskBit := B i, syncVerified := V i }
  /-- Every verifier has verified every round of every ordered pair for `(k, w)`. -/
  verified : ∀ s v r, s ≠ v → r < κ + 1 → (st'.party v).syncVerified ⟨s, v, k, w, r⟩ = true
  /-- Mask-commitment flags outside `(k, w)` are unchanged. -/
  maskOther : ∀ i (sk : AuthGMWSyncKey 3), (sk.kind ≠ k ∨ sk.wire ≠ w) →
    (st'.party i).syncMaskCommitted sk = (st.party i).syncMaskCommitted sk
  /-- Verification flags outside `(k, w)` are unchanged. -/
  verOther : ∀ i (sk : AuthGMWSyncKey 3), (sk.kind ≠ k ∨ sk.wire ≠ w) →
    (st'.party i).syncVerified sk = (st.party i).syncVerified sk
  /-- Public challenges outside `(k, w)` are unchanged. -/
  chOther : ∀ sk : AuthGMWSyncKey 3, (sk.kind ≠ k ∨ sk.wire ≠ w) →
    st'.pub.syncChallenge sk = st.pub.syncChallenge sk
  /-- Public responses outside `(k, w)` are unchanged. -/
  respOther : ∀ sk : AuthGMWSyncKey 3, (sk.kind ≠ k ∨ sk.wire ≠ w) →
    st'.pub.syncResponse sk = st.pub.syncResponse sk
  /-- `fMultiHCom` bits change only at `(k, w)` mask slots. -/
  mhBits : ∀ i w' (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
    (w' ≠ w ∨ ∀ v r, sl ≠ .mask v k r) →
    ((mhSt sub').bank i).bits (mpGMWMultiSlot 3 κ w' sl) =
      ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w' sl)
  /-- `fMultiHCom` commitment deliveries are monotone. -/
  mhComDel : ∀ i x, ((mhSt sub).bank i).comDelivered x = true →
    ((mhSt sub').bank i).comDelivered x = true
  /-- `fMultiHCom` openings off the `(k, w)` check lists are preserved. -/
  mhOpened : ∀ i ids v, (∀ (v' : Fin 3) r ch, r < κ + 1 → ids ≠ mpGMWSyncCheckIds κ w v' k r ch) →
    ((mhSt sub).bank i).opened ids = some v → ((mhSt sub').bank i).opened ids = some v
  /-- `fMultiHCom` opening deliveries are monotone. -/
  mhOpenDel : ∀ i x, ((mhSt sub).bank i).openDelivered x = true →
    ((mhSt sub').bank i).openDelivered x = true
  /-- Pairwise bits change only at `(k, w)` mask slots. -/
  pBits : ∀ e r w' (sl : AuthGMWPairSlot), sl.inBounds κ → (w' ≠ w ∨ ∀ r', sl ≠ .mask k r') →
    ((pairSt sub' e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w' sl) =
      ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w' sl)
  /-- Pairwise zero slots are unchanged. -/
  pZero : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).bits mpGMWPairZero =
    ((pairSt sub e).hcomAnd.hcom.bank r).bits mpGMWPairZero
  /-- Pairwise commitment deliveries are monotone. -/
  pComDel : ∀ e r x, ((pairSt sub e).hcomAnd.hcom.bank r).comDelivered x = true →
    ((pairSt sub' e).hcomAnd.hcom.bank r).comDelivered x = true
  /-- Pairwise openings off the `(k, w)` check lists are preserved. -/
  pOpened : ∀ e r ids v, (∀ r' ch, r' < κ + 1 → ids ≠ mpGMWPairCheckIds κ w k r' ch) →
    ((pairSt sub e).hcomAnd.hcom.bank r).opened ids = some v →
    ((pairSt sub' e).hcomAnd.hcom.bank r).opened ids = some v
  /-- Pairwise opening deliveries are monotone. -/
  pOpenDel : ∀ e r x, ((pairSt sub e).hcomAnd.hcom.bank r).openDelivered x = true →
    ((pairSt sub' e).hcomAnd.hcom.bank r).openDelivered x = true
  /-- Pairwise AND slots are unchanged. -/
  pAnd : ∀ e, (pairSt sub' e).hcomAnd.andSlots = (pairSt sub e).hcomAnd.andSlots
  /-- Pairwise multiplication slots are unchanged. -/
  pMul : ∀ e, (pairSt sub' e).mulSlots = (pairSt sub e).mulSlots

end Facts

end Cslib.Crypto.Protocols.UC

end
