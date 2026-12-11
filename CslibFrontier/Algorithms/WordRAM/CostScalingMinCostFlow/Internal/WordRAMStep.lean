/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMSaturate
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM slot lookup, push, and relabel subroutine specifications

Proves the per-operation execution specs used inside `discharge`:
* `loadSlotCode_spec`: inspects slot `c < 2 * N` leaving vertex `u`, computing its residual
  capacity `f.resCap (slotArc u c hc)` and admissibility bit.
* `pushStepCode_spec`: executes a saturating or nonsaturating push of
  `pushDelta f u (slotArc u c hc)` units along an admissible slot, updating `flow`, `ex`, and
  `cur` while preserving `RefineMemRep`.
* `relabelStepCode_spec`: lowers `π u` by `ε` (`relabelPi π u ε`) and resets `cur u := 0` while
  preserving `RefineMemRep`.

## Implementation notes

* Helper definitions `slotArcIdx`, `pushDelta`, `pushSlotFlow`, and `pushNextCur` factor repeated
  expressions out of theorem statements so no theorem carries inline `let` bindings.
* `loadSlot_pos_post` and `loadSlot_pos_finish` share the common potential-subtraction tail across
  the forward (`c < N`) and backward (`N ≤ c < 2 * N`) slot-loading paths.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM
open Cslib.WordRAM.Signed

attribute [local wram_arith]
  inCostAddr inBalAddr capAddr scCostAddr flowAddr exAddr piAddr curAddr ordAddr outAddr

/-! ### Helper definitions for slot indexing and push updates -/

/-- Row-major flat index of the underlying directed arc for residual arc `a` leaving `u`. -/
@[expose] def slotArcIdx {N : ℕ} (u : Fin N) (a : ResArc (Fin N)) : ℕ :=
  if a.isFwd then u.val * N + a.dst.val else a.dst.val * N + u.val

/-- Push amount `min (f.excess u).toNat (f.resCap a)` along residual arc `a` out of `u`. -/
@[expose] def pushDelta {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u : Fin N) (a : ResArc (Fin N)) : ℕ :=
  min (f.excess u).toNat (f.resCap a)

/-- Pseudoflow obtained by pushing `pushDelta` units along `slotArc u c hc`. -/
@[expose] def pushSlotFlow {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u : Fin N) (c : ℕ) (hc : c < 2 * N) : Pseudoflow M :=
  pushArc f (slotArc u c hc) (pushDelta f u (slotArc u c hc)) (Nat.min_le_right _ _)

/-- Updated current-arc table after a push of `δ` units on an arc of residual capacity `rcCap`. -/
@[expose] def pushNextCur {N : ℕ} (cur : Fin N → ℕ) (u : Fin N) (c δ rcCap : ℕ) : Fin N → ℕ :=
  if δ = rcCap then Function.update cur u (c + 1) else cur

/-- Flow value stored at the underlying directed arc of `a` leaving `u`. -/
private def slotArcFlowVal {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u : Fin N) (a : ResArc (Fin N)) : ℕ :=
  if a.isFwd then f.toFun u a.dst else f.toFun a.dst u

/-! ### Slot inspection (`loadSlotCode`) -/

section LoadSlot

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem loadSlot_pos_post (hw : Fits w inst.wordBound)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {u v : Fin N} {c : ℕ} {a : ResArc (Fin N)}
    {x x₁ y₁ : Data 38} {r1 : ℤ} {v_val idx_val : ℕ}
    (hx₁_ctx : CtxInv inst x₁) (hx₁_mem : x₁.mem = x.mem)
    (hy₁_res : y₁.regs Signed.result = Signed.encode r1) (hy₁_fr : Signed.Frame x₁ y₁)
    (hrN : x₁.regs rN = N) (hr2N : x₁.regs rTwoN = x.regs rTwoN)
    (hrEps : x₁.regs rEps = x.regs rEps) (hrEE : x₁.regs rEpsEnc = x.regs rEpsEnc)
    (hrPos : x₁.regs rPos = x.regs rPos) (hrU : x₁.regs rU = u.val)
    (hrCur : x₁.regs rCur = c) (hrRel : x₁.regs rRel = x.regs rRel)
    (hrDel : x₁.regs rDelta = x.regs rDelta) (hrV : x₁.regs rV = v_val)
    (hrIdx : x₁.regs rIdx = idx_val) (hrRc : x₁.regs rRc = f.resCap a)
    (hv_eq : v_val = v.val) (hf_piv : Fits w (piAddr inst.n + v.val))
    (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1) (hpv_sf : GenericRAM.Signed.Fits (w - 2) (π v))
    (hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v))
    (hpos : 0 < f.resCap a) (hrc_eq : resReducedCost (scaledNetwork M) π a = r1 - π v) :
    ∃ y₂, ExecWithin w ram[
        left ← result; rAddr ← basePi + rV; right ← *rAddr;
        ⟪Signed.subtract⟫; rEx ← result % cTwo
      ] y₁ y₂ 21 ∧
      CtxInv inst y₂ ∧ y₂.mem = x.mem ∧ y₂.regs rN = N ∧ y₂.regs rTwoN = x.regs rTwoN ∧
      y₂.regs rEps = x.regs rEps ∧ y₂.regs rEpsEnc = x.regs rEpsEnc ∧
      y₂.regs rPos = x.regs rPos ∧ y₂.regs rU = u.val ∧ y₂.regs rCur = c ∧
      y₂.regs rRel = x.regs rRel ∧ y₂.regs rDelta = x.regs rDelta ∧
      y₂.regs rV = v_val ∧ y₂.regs rIdx = idx_val ∧ y₂.regs rRc = f.resCap a ∧
      y₂.regs rEx =
        if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  obtain ⟨hy₁_ctx, hy₁_m, hfr₁⟩ := signedOp_ctx_frame hx₁_ctx hy₁_fr
  have hy₁_mem : y₁.mem = x.mem := hy₁_m.trans hx₁_mem
  have hy₁_v : y₁.regs rV = v.val := by rw [hfr₁ rV (by decide), hrV, hv_eq]
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hfr₂, _, hy₂_exr⟩ :=
    exec_signedSub_pi_mod2 inst hw hy₁_ctx hy₁_v hf_piv hr1_sf hpv_sf hy₁_res (hy₁_mem ▸ hpv_m)
  have hkeep : ∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → r ≠ rEx → y₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => (hfr₂ r hr h1 h2).trans (hfr₁ r hr)
  refine ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem.trans hy₁_mem,
    (hkeep rN (by decide) (by decide) (by decide)).trans hrN,
    (hkeep rTwoN (by decide) (by decide) (by decide)).trans hr2N,
    (hkeep rEps (by decide) (by decide) (by decide)).trans hrEps,
    (hkeep rEpsEnc (by decide) (by decide) (by decide)).trans hrEE,
    (hkeep rPos (by decide) (by decide) (by decide)).trans hrPos,
    (hkeep rU (by decide) (by decide) (by decide)).trans hrU,
    (hkeep rCur (by decide) (by decide) (by decide)).trans hrCur,
    (hkeep rRel (by decide) (by decide) (by decide)).trans hrRel,
    (hkeep rDelta (by decide) (by decide) (by decide)).trans hrDel,
    (hkeep rV (by decide) (by decide) (by decide)).trans hrV,
    (hkeep rIdx (by decide) (by decide) (by decide)).trans hrIdx,
    (hkeep rRc (by decide) (by decide) (by decide)).trans hrRc, ?_⟩
  rw [hy₂_exr, hrc_eq]
  simp only [hpos, true_and]

private theorem loadSlot_pos_finish (hw : Fits w inst.wordBound)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {u v : Fin N} {c : ℕ} {a : ResArc (Fin N)}
    {x x₁ y₁ : Data 38} {r1 : ℤ} {v_val idx_val : ℕ}
    (hx : CtxInv inst x) (hx₁_mem : x₁.mem = x.mem)
    (hfr_x : ∀ r : Fin 38, r ≠ rV → r ≠ rIdx → r ≠ rAddr → r ≠ rRc → r ≠ rAddr2 →
      r ≠ Signed.left → r ≠ Signed.right → x₁.regs r = x.regs r)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hx₁_v : x₁.regs rV = v_val) (hx₁_idx : x₁.regs rIdx = idx_val)
    (hx₁_rc : x₁.regs rRc = f.resCap a)
    (hy₁_res : y₁.regs Signed.result = Signed.encode r1)
    (hy₁_fr : Signed.Frame x₁ y₁) (hv_eq : v_val = v.val) (hf_piv : Fits w (piAddr inst.n + v.val))
    (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1) (hpv_sf : GenericRAM.Signed.Fits (w - 2) (π v))
    (hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v))
    (hpos : 0 < f.resCap a) (hrc_eq : resReducedCost (scaledNetwork M) π a = r1 - π v) :
    ∃ y₂, ExecWithin w ram[
        left ← result; rAddr ← basePi + rV; right ← *rAddr;
        ⟪Signed.subtract⟫; rEx ← result % cTwo
      ] y₁ y₂ 21 ∧
      CtxInv inst y₂ ∧ y₂.mem = x.mem ∧ y₂.regs rN = N ∧ y₂.regs rTwoN = x.regs rTwoN ∧
      y₂.regs rEps = x.regs rEps ∧ y₂.regs rEpsEnc = x.regs rEpsEnc ∧
      y₂.regs rPos = x.regs rPos ∧ y₂.regs rU = u.val ∧ y₂.regs rCur = c ∧
      y₂.regs rRel = x.regs rRel ∧ y₂.regs rDelta = x.regs rDelta ∧
      y₂.regs rV = v_val ∧ y₂.regs rIdx = idx_val ∧ y₂.regs rRc = f.resCap a ∧
      y₂.regs rEx =
        if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  have hx₁_ctx : CtxInv inst x₁ := hx.of_regs_mem
    (fun i hi1 hi2 => hfr_x i
      (reg_ne_of_le_22 hi2 (by decide)) (reg_ne_of_le_22 hi2 (by decide))
      (reg_ne_of_le_22 hi2 (by decide)) (reg_ne_of_le_22 hi2 (by decide))
      (reg_ne_of_le_22 hi2 (by decide)) (reg_ne_of_ge_9 hi1 (by decide))
      (reg_ne_of_ge_9 hi1 (by decide)))
    (fun a _ => congrFun hx₁_mem a)
  exact loadSlot_pos_post inst M hw (u := u) (v := v) (c := c) (a := a)
    (v_val := v_val) (idx_val := idx_val) hx₁_ctx hx₁_mem hy₁_res hy₁_fr
    ((hfr_x rN (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrN)
    (hfr_x rTwoN (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rEps (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rEpsEnc (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rPos (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ((hfr_x rU (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrU)
    ((hfr_x rCur (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrCur)
    (hfr_x rRel (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rDelta (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    hx₁_v hx₁_idx hx₁_rc hv_eq hf_piv hr1_sf hpv_sf hpv_m hpos hrc_eq

private theorem loadSlotFwdCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = v.val) :
    ∃ y, ExecWithin w loadSlotFwdCode x y 49 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rCur = v.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rV = v.val ∧ y.regs rIdx = u.val * N + v.val ∧
      y.regs rRc = f.resCap ⟨u, v, true⟩ ∧
      y.regs rEx =
        if 0 < f.resCap ⟨u, v, true⟩ ∧ resReducedCost (scaledNetwork M) π ⟨u, v, true⟩ < 0
        then 1 else 0 := by
  let a : ResArc (Fin N) := ⟨u, v, true⟩
  obtain ⟨hf1, hf2, hf3, hf5, hf4, hf6, hf7⟩ := fits_arc_addrs inst hw hctx u v
  have hf_rc : Fits w (M.cap u v - f.toFun u v) :=
    fits_val_of_ex_bound hw ((Nat.sub_le _ _).trans (by linarith only [hctx.hcap_bound u v]))
  have hcap_m : x.mem (capAddr inst.n + (u.val * N + v.val)) = M.cap u v := hrep.hcap u v
  have hfl_m : x.mem (flowAddr inst.n + (u.val * N + v.val)) = f.toFun u v := hrep.hflow u v
  have hcost_m : x.mem (scCostAddr inst.n + (u.val * N + v.val)) =
      Signed.encode ((scaledNetwork M).cost u v) := hrep.hcost u v
  have hpu_m : x.mem (piAddr inst.n + u.val) = Signed.encode (π u) := hrep.hpi u
  have hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v) := hrep.hpi v
  have hrc_eq : f.resCap a = M.cap u v - f.toFun u v := rfl
  unfold loadSlotFwdCode
  by_cases hpos : 0 < M.cap u v - f.toFun u v
  · obtain ⟨hc_sf, hpu_sf, hsum_sf, -, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs u v u v
    wram_exec [hrCur, hrU, hrN, hx.hbaseCap, hcap_m, hx.hbaseFlow, hfl_m, hx.hcZero, hpos,
      hx.hbaseScCost, hcost_m, hx.hbasePi, hpu_m, hf1, hf2, hf3, hf4, hf_rc, hf5, hf6]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ :=
      exec_signedAdd_w hw hc_sf hpu_sf x₁
        (by
          rw [hx₁]
          wram_simp)
        (by
          rw [hx₁]
          wram_simp)
    obtain ⟨y₂, hy₂_ex, hy₂_post⟩ := loadSlot_pos_finish inst M hw (u := u) (v := v) (c := v.val)
      (a := a) (v_val := v.val) (idx_val := u.val * N + v.val) hx (by rw [hx₁]; rfl)
      (fun r h1 h2 h3 h4 h5 h6 h7 => by
        rw [hx₁]
        wram_simp [h1, h2, h3, h4, h5, h6, h7])
      hrN hrU hrCur
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp
        exact hrc_eq.symm)
      hy₁_res hy₁_fr rfl hf7 hsum_sf hpv_sf hpv_m (hrc_eq ▸ hpos) rfl
    exact WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨by omega, hy₂_post⟩)
  · wram_exec [hrCur, hrU, hrN, hx.hbaseCap, hcap_m, hx.hbaseFlow, hfl_m, hx.hcZero, hpos,
      hf1, hf2, hf3, hf4, hf_rc]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRc.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp [hrCur], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp,
      by
        wram_simp
        rfl,
      by
        wram_simp
        change 0 = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0
        simp only [hrc_eq, hpos, false_and, ↓reduceIte]⟩

private theorem loadSlotBwdCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = N + v.val) :
    ∃ y, ExecWithin w loadSlotBwdCode x y 49 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rCur = N + v.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rV = v.val ∧ y.regs rIdx = v.val * N + u.val ∧
      y.regs rRc = f.resCap ⟨u, v, false⟩ ∧
      y.regs rEx =
        if 0 < f.resCap ⟨u, v, false⟩ ∧ resReducedCost (scaledNetwork M) π ⟨u, v, false⟩ < 0
        then 1 else 0 := by
  have hN1 := hctx.hN_le
  let a : ResArc (Fin N) := ⟨u, v, false⟩
  have hv := v.isLt
  have hsub : N + v.val - N = v.val := Nat.add_sub_cancel_left N v.val
  have hf0 : Fits w v.val := fits_addr_of_le_2n hw (by omega)
  obtain ⟨hf1, hf2, -, hf5, hf3, hf6, hf4⟩ := fits_arc_addrs inst hw hctx v u
  have hfl_m : x.mem (flowAddr inst.n + (v.val * N + u.val)) = f.toFun v u := hrep.hflow v u
  have hcost_m : x.mem (scCostAddr inst.n + (v.val * N + u.val)) =
      Signed.encode ((scaledNetwork M).cost v u) := hrep.hcost v u
  have hpu_m : x.mem (piAddr inst.n + u.val) = Signed.encode (π u) := hrep.hpi u
  have hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v) := hrep.hpi v
  have hrc_eq : f.resCap a = f.toFun v u := rfl
  have hcost_eq : resReducedCost (scaledNetwork M) π a =
      π u - (scaledNetwork M).cost v u - π v := by
    simp only [resReducedCost, CostNetwork.resCost, a, Bool.false_eq_true, ↓reduceIte]
    omega
  unfold loadSlotBwdCode
  by_cases hpos : 0 < f.toFun v u
  · obtain ⟨hc_sf, hpu_sf, -, hdiff_sf, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs v u u v
    wram_exec [hrCur, hrN, hsub, hrU, hx.hbaseFlow, hfl_m, hx.hcZero, hpos, hx.hbasePi, hpu_m,
      hx.hbaseScCost, hcost_m, hf0, hf1, hf2, hf3, hf4, hf5]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ :=
      exec_signedSub_w hw hpu_sf hc_sf x₁
        (by
          rw [hx₁]
          wram_simp)
        (by
          rw [hx₁]
          wram_simp)
    obtain ⟨y₂, hy₂_ex, hy₂_post⟩ := loadSlot_pos_finish inst M hw (u := u) (v := v)
      (c := N + v.val) (a := a) (v_val := v.val) (idx_val := v.val * N + u.val) hx
      (by rw [hx₁]; rfl)
      (fun r h1 h2 h3 h4 _ h6 h7 => by
        rw [hx₁]
        wram_simp [h1, h2, h3, h4, h6, h7])
      hrN hrU hrCur
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp
        exact hrc_eq.symm)
      hy₁_res hy₁_fr rfl hf6 hdiff_sf hpv_sf hpv_m (hrc_eq ▸ hpos) hcost_eq
    exact WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨by omega, hy₂_post⟩)
  · wram_exec [hrCur, hrN, hsub, hrU, hx.hbaseFlow, hfl_m, hx.hcZero, hpos, hf0, hf1, hf2, hf3]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRc.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp [hrCur], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp,
      by
        wram_simp
        rfl,
      by
        wram_simp
        change 0 = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0
        simp only [hrc_eq, hpos, false_and, ↓reduceIte]⟩

theorem loadSlotCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    ∃ y, ExecWithin w loadSlotCode x y 51 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rCur = c ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rV = (slotArc u c hc).dst.val ∧
      y.regs rIdx = slotArcIdx u (slotArc u c hc) ∧
      y.regs rRc = f.resCap (slotArc u c hc) ∧
      y.regs rEx =
        if 0 < f.resCap (slotArc u c hc) ∧
            resReducedCost (scaledNetwork M) π (slotArc u c hc) < 0
        then 1 else 0 := by
  by_cases hlt : c < N
  · obtain ⟨y, hy_ex, hrest⟩ :=
      loadSlotFwdCode_spec inst M hw hctx hpi_abs u ⟨c, hlt⟩ hx hrep hrN hrU hrCur
    have hbr := ExecWithin.branch_pos (cond := .lt rCur rN) (neg := loadSlotBwdCode)
      (by
        simp only [Cond.holds_lt, hrCur, hrN]
        exact hlt) hy_ex
    refine ⟨y, hbr.mono (by omega), ?_⟩
    simpa only [slotArc, slotArcIdx, dite_eq_left hlt, ↓reduceIte] using hrest
  · let v : Fin N := ⟨c - N, by omega⟩
    have hc_eq : N + v.val = c := by
      dsimp only [v]
      omega
    obtain ⟨y, hy_ex, hrest⟩ :=
      loadSlotBwdCode_spec inst M hw hctx hpi_abs u v hx hrep hrN hrU (hrCur.trans hc_eq.symm)
    have hbr := ExecWithin.branch_neg (cond := .lt rCur rN) (pos := loadSlotFwdCode)
      (by
        simp only [Cond.holds_lt, hrCur, hrN]
        exact hlt) hy_ex
    refine ⟨y, hbr.mono (by omega), ?_⟩
    rw [hc_eq] at hrest
    simpa only [slotArc, slotArcIdx, dite_eq_right hlt, Bool.false_eq_true, ↓reduceIte] using hrest

end LoadSlot

/-! ### Push and relabel operations (`pushStepCode`, `relabelStepCode`) -/

section PushAndRelabel

private theorem pushMinCode_spec (inst : CostFlowInstance) {w exNat rcCap : ℕ}
    {x : Data 38} (hx : CtxInv inst x) (hrDel : x.regs rDelta = exNat) (hrRc : x.regs rRc = rcCap) :
    ∃ x₁, ExecWithin w pushMinCode x x₁ 3 ∧
      CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      (∀ r : Fin 38, r ≠ rAddr2 → x₁.regs r = x.regs r) ∧
      x₁.regs rAddr2 = min exNat rcCap := by
  by_cases hlt : exNat < rcCap
  · refine ⟨x.set rAddr2 (x.regs rDelta),
      (ExecWithin.branch_pos (x := x) (cond := .lt rDelta rRc)
        (by
          simp only [Cond.holds_lt, hrDel, hrRc]
          exact hlt)
        (ExecWithin.copy (d := rAddr2) (s := rDelta))).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _,
      by simp [hrDel, Nat.min_eq_left hlt.le]⟩
  · refine ⟨x.set rAddr2 (x.regs rRc),
      (ExecWithin.branch_neg (x := x) (cond := .lt rDelta rRc)
        (by
          simp only [Cond.holds_lt, hrDel, hrRc]
          exact hlt)
        (ExecWithin.copy (d := rAddr2) (s := rRc))).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _,
      by simp [hrRc, Nat.min_eq_right (not_lt.mp hlt)]⟩

private theorem pushFlowLoadCode_spec (inst : CostFlowInstance) {w idx flVal : ℕ}
    (hf_fl : Fits w (flowAddr inst.n + idx)) {x : Data 38} (hx : CtxInv inst x)
    (hrIdx : x.regs rIdx = idx) (hm : x.mem (flowAddr inst.n + idx) = flVal) :
    ∃ x₁, ExecWithin w pushFlowLoadCode x x₁ 2 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      (∀ r : Fin 38, r ≠ rAddr → r ≠ rEx → x₁.regs r = x.regs r) ∧
      x₁.regs rAddr = flowAddr inst.n + idx ∧ x₁.regs rEx = flVal := by
  wram_exec [pushFlowLoadCode, hx.hbaseFlow, hrIdx, hm, hf_fl]
  exact ⟨(hx.set (by decide) _).set (by decide) _, rfl,
    fun r h1 h2 => by rw [Data.set_regs_of_ne h2, Data.set_regs_of_ne h1],
    by wram_simp, by wram_simp⟩

private theorem pushFlowDeltaCode_spec (inst : CostFlowInstance) {w c N flVal δ : ℕ}
    (hf_new : Fits w (if c < N then flVal + δ else flVal - δ)) {x : Data 38} (hx : CtxInv inst x)
    (hrCur : x.regs rCur = c) (hrN : x.regs rN = N) (hrEx : x.regs rEx = flVal)
    (hrA2 : x.regs rAddr2 = δ) :
    ∃ x₁, ExecWithin w pushFlowDeltaCode x x₁ 3 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      (∀ r : Fin 38, r ≠ rEx → x₁.regs r = x.regs r) ∧
      x₁.regs rEx = if c < N then flVal + δ else flVal - δ := by
  by_cases hlt : c < N
  · simp only [hlt, ↓reduceIte] at hf_new ⊢
    have hbin : ExecWithin (B := .standard) w (ram[ rEx ← rEx + rAddr2 ]) x
        (x.set rEx (flVal + δ)) 1 := by
      have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rEx) (i := rEx) (j := rAddr2)
        (by simpa [BinOp.eval, hrEx, hrA2] using hf_new)
      simpa [BinOp.eval, hrEx, hrA2] using h
    exact ⟨x.set rEx (flVal + δ),
      (ExecWithin.branch_pos (cond := .lt rCur rN)
        (by
          simp only [Cond.holds_lt, hrCur, hrN]
          exact hlt) hbin).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _, by simp⟩
  · simp only [hlt, ↓reduceIte] at hf_new ⊢
    have hbin : ExecWithin (B := .standard) w (ram[ rEx ← rEx - rAddr2 ]) x
        (x.set rEx (flVal - δ)) 1 := by
      have h := ExecWithin.bin (w := w) (x := x) (f := .sub) (d := rEx) (i := rEx) (j := rAddr2)
        (by simpa [BinOp.eval, hrEx, hrA2] using hf_new)
      simpa [BinOp.eval, hrEx, hrA2] using h
    exact ⟨x.set rEx (flVal - δ),
      (ExecWithin.branch_neg (cond := .lt rCur rN)
        (by
          simp only [Cond.holds_lt, hrCur, hrN]
          exact hlt) hbin).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _, by simp⟩

private theorem pushFlowExUTail_spec (inst : CostFlowInstance) {w idx flNew exNat δ uVal : ℕ}
    (hge_fl : capAddr inst.n ≤ flowAddr inst.n + idx)
    (hge_exu : capAddr inst.n ≤ exAddr inst.n + uVal)
    (hf_sub : Fits w (exNat - δ)) (hf_2exu : Fits w ((exNat - δ) + (exNat - δ)))
    (hf_exu : Fits w (exAddr inst.n + uVal)) {x : Data 38} (hx : CtxInv inst x)
    (hrAddr : x.regs rAddr = flowAddr inst.n + idx) (hrEx : x.regs rEx = flNew)
    (hrDel : x.regs rDelta = exNat) (hrA2 : x.regs rAddr2 = δ) (hrU : x.regs rU = uVal) :
    ∃ x₁, ExecWithin w pushFlowExUTail x x₁ 5 ∧ CtxInv inst x₁ ∧
      (∀ r : Fin 38, r ≠ rAddr → r ≠ rEx → r ≠ rDelta → x₁.regs r = x.regs r) ∧
      x₁.regs rDelta = exNat - δ ∧
      x₁.mem = Function.update (Function.update x.mem (flowAddr inst.n + idx) flNew)
        (exAddr inst.n + uVal) ((exNat - δ) + (exNat - δ)) := by
  wram_exec [pushFlowExUTail, hrAddr, hrEx, hrDel, hrA2, hx.hbaseEx, hrU,
    hf_sub, hf_2exu, hf_exu]
  refine ⟨((((hx.write_ge hge_fl _).set (by decide) _).set (by decide) _).set
      (by decide) _).write_ge hge_exu _,
    fun r h1 h2 h3 => by
      rw [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
        Data.set_regs_of_ne h3, Data.write_regs],
    by wram_simp, rfl⟩

private theorem fits_val_of_two_ex_bound {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    Fits w k :=
  fits_val_of_ex_bound hw (hk.trans (by
    have h1 : 2 * (inst.n + 1) ^ 2 ≤ 4 * (inst.n + 1) ^ 2 := by omega
    exact (Nat.mul_le_mul_right inst.maxCap h1).trans (Nat.le_add_right _ 2)))

private theorem fits_val_of_two_ex_double {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    Fits w (k + k) :=
  fits_val_of_ex_bound hw (by
    have h1 : k + k ≤ 4 * (inst.n + 1) ^ 2 * inst.maxCap := by
      calc k + k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap + 2 * (inst.n + 1) ^ 2 * inst.maxCap :=
            Nat.add_le_add hk hk
        _ = 4 * (inst.n + 1) ^ 2 * inst.maxCap := by ring
    exact h1.trans (Nat.le_add_right _ 2))

private theorem slotArc_push_basic {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    (f : Pseudoflow M) (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc)) :
    (slotArc u c hc).src = u ∧ u ≠ (slotArc u c hc).dst ∧
    (pushArc f (slotArc u c hc) δ hδ).excess u = f.excess u - (δ : ℤ) ∧
    slotArcIdx u (slotArc u c hc) < N * N := by
  set a := slotArc u c hc
  have ha_src : a.src = u := by
    simp only [a, slotArc]
    split_ifs <;> rfl
  have huv : u ≠ a.dst := ha_src ▸ hne
  refine ⟨ha_src, huv, ?_, ?_⟩
  · have h := pseudoflow_excess_pushArc f hne δ hδ u
    simp only [ha_src, huv, ↓reduceIte, add_zero] at h
    exact h
  · unfold slotArcIdx
    split_ifs
    · exact List.mul_add_lt_sq u.isLt a.dst.isLt
    · exact List.mul_add_lt_sq a.dst.isLt u.isLt

private theorem slotArcFlowVal_pushArc {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    (f : Pseudoflow M) (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc)) :
    (if c < N then slotArcFlowVal f u (slotArc u c hc) + δ
      else slotArcFlowVal f u (slotArc u c hc) - δ) =
      slotArcFlowVal (pushArc f (slotArc u c hc) δ hδ) u (slotArc u c hc) := by
  unfold slotArcFlowVal pushArc
  dsimp only
  by_cases hlt : c < N
  · simp [slotArc, hlt]
  · simp [slotArc, hlt]

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem pushFlowExUBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (hact : 0 < f.excess u) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrDel : x.regs rDelta = (f.excess u).toNat)
    (hrV : x.regs rV = (slotArc u c hc).dst.val)
    (hrIdx : x.regs rIdx = slotArcIdx u (slotArc u c hc))
    (hrA2 : x.regs rAddr2 = pushDelta f u (slotArc u c hc)) :
    ∃ x₁, ExecWithin w pushFlowExUBody x x₁ 11 ∧
      CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = x.regs rTwoN ∧
      x₁.regs rEps = x.regs rEps ∧ x₁.regs rEpsEnc = x.regs rEpsEnc ∧
      x₁.regs rPos = x.regs rPos ∧ x₁.regs rU = u.val ∧
      x₁.regs rV = (slotArc u c hc).dst.val ∧
      x₁.regs rCur = c ∧ x₁.regs rRel = x.regs rRel ∧ x₁.regs rRc = x.regs rRc ∧
      x₁.regs rAddr2 = pushDelta f u (slotArc u c hc) ∧
      x₁.regs rDelta = (f.excess u).toNat - pushDelta f u (slotArc u c hc) ∧
      x₁.mem = Function.update
        (Function.update x.mem (flowAddr inst.n + slotArcIdx u (slotArc u c hc))
          (slotArcFlowVal (pushSlotFlow f u c hc) u (slotArc u c hc)))
        (exAddr inst.n + u.val) (Signed.encode ((pushSlotFlow f u c hc).excess u)) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  set a := slotArc u c hc
  set v := a.dst
  set rcCap := f.resCap a
  set exNat := (f.excess u).toNat
  set δ := pushDelta f u a
  set f' := pushSlotFlow f u c hc
  set idx := slotArcIdx u a
  obtain ⟨ha_src', huv', hex_u_eq', hidx_lt'⟩ :=
    slotArc_push_basic f u hc hne δ (Nat.min_le_right _ _)
  have ha_src : a.src = u := ha_src'
  have ha_dst : a.dst = v := rfl
  have huv : u ≠ v := huv'
  have hex_u_eq : f'.excess u = f.excess u - (δ : ℤ) := hex_u_eq'
  have hidx_lt : idx < N * N := hidx_lt'
  have hu := u.isLt
  have hv := v.isLt
  have hexNat_bound : exNat ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
    have h1 := hctx.hex_bound f u
    have h2 : exNat = (f.excess u).natAbs := by omega
    omega
  have hδ_le_ex : δ ≤ exNat := Nat.min_le_left _ _
  have hδ_le_rc : δ ≤ rcCap := Nat.min_le_right _ _
  have hnew_exu_enc : (exNat - δ) + (exNat - δ) = Signed.encode (f'.excess u) := by
    have hnn : 0 ≤ f'.excess u := by omega
    unfold Signed.encode
    rw [ite_eq_right (by omega)]
    omega
  set flVal := slotArcFlowVal f u a
  have hfl_val : x.mem (flowAddr inst.n + idx) = flVal := by
    dsimp only [idx, flVal, slotArcIdx, slotArcFlowVal]
    split_ifs
    · exact hrep.hflow u v
    · exact hrep.hflow v u
  have hfwd_iff : c < N ↔ a.isFwd = true := by
    simp only [a, slotArc]
    split_ifs with h <;> simp [h]
  have hfl_new_eq : (if c < N then flVal + δ else flVal - δ) = slotArcFlowVal f' u a :=
    slotArcFlowVal_pushArc f u hc δ (Nat.min_le_right _ _)
  have hf_fl : Fits w (flowAddr inst.n + idx) := fits_flowAddr_add hw (by omega)
  have hf_new : Fits w (if c < N then flVal + δ else flVal - δ) := by
    by_cases hlt : c < N
    · have hf_t : a.isFwd = true := hfwd_iff.mp hlt
      simp only [hlt, hf_t, flVal, slotArcFlowVal, ↓reduceIte, ha_dst]
      have hrc' : rcCap = M.cap u v - f.toFun u v := by
        simp only [rcCap, Pseudoflow.resCap, hf_t, ↓reduceIte, ha_src, ha_dst, scaledNetwork]
      have h2 := f.le_cap u v
      dsimp only [scaledNetwork] at h2
      have h3 := hctx.hcap_bound u v
      exact fits_val_of_two_ex_bound hw (by omega)
    · have hf_f : a.isFwd = false := Bool.eq_false_iff.mpr fun h => hlt (hfwd_iff.mpr h)
      simp only [hlt, hf_f, flVal, slotArcFlowVal, Bool.false_eq_true, ↓reduceIte]
      have h2 := f.le_cap v u
      dsimp only [scaledNetwork] at h2
      exact fits_val_of_two_ex_bound hw ((Nat.sub_le _ _).trans (h2.trans (hctx.hcap_bound v u)))
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_r, hx₁_addr, hx₁_exr⟩ :=
    pushFlowLoadCode_spec inst hf_fl hx hrIdx hfl_val
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_r, hx₂_exr⟩ :=
    pushFlowDeltaCode_spec inst hf_new hx₁_c
      ((hx₁_r rCur (by decide) (by decide)).trans hrCur)
      ((hx₁_r rN (by decide) (by decide)).trans hrN) hx₁_exr
      ((hx₁_r rAddr2 (by decide) (by decide)).trans hrA2)
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_r, hx₃_del, hx₃_mem⟩ :=
    pushFlowExUTail_spec inst ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _))
      ((capAddr_le_ex inst.n).trans (Nat.le_add_right _ _))
      (fits_val_of_two_ex_bound hw ((Nat.sub_le _ _).trans hexNat_bound))
      (fits_val_of_two_ex_double hw ((Nat.sub_le _ _).trans hexNat_bound))
      (fits_exAddr_add hw (by omega)) hx₂_c
      ((hx₂_r rAddr (by decide)).trans hx₁_addr) hx₂_exr
      ((hx₂_r rDelta (by decide)).trans ((hx₁_r rDelta (by decide) (by decide)).trans hrDel))
      ((hx₂_r rAddr2 (by decide)).trans ((hx₁_r rAddr2 (by decide) (by decide)).trans hrA2))
      ((hx₂_r rU (by decide)).trans ((hx₁_r rU (by decide) (by decide)).trans hrU))
  have hreg : ∀ r : Fin 38, r ≠ rAddr → r ≠ rEx → r ≠ rDelta → x₃.regs r = x.regs r :=
    fun r h1 h2 h3 => (hx₃_r r h1 h2 h3).trans ((hx₂_r r h2).trans (hx₁_r r h1 h2))
  refine ⟨x₃, (hx₁_ex.seq (hx₂_ex.seq hx₃_ex)).mono (by omega), hx₃_c,
    (hreg rN (by decide) (by decide) (by decide)).trans hrN,
    hreg rTwoN (by decide) (by decide) (by decide),
    hreg rEps (by decide) (by decide) (by decide),
    hreg rEpsEnc (by decide) (by decide) (by decide),
    hreg rPos (by decide) (by decide) (by decide),
    (hreg rU (by decide) (by decide) (by decide)).trans hrU,
    (hreg rV (by decide) (by decide) (by decide)).trans hrV,
    (hreg rCur (by decide) (by decide) (by decide)).trans hrCur,
    hreg rRel (by decide) (by decide) (by decide),
    hreg rRc (by decide) (by decide) (by decide),
    (hreg rAddr2 (by decide) (by decide) (by decide)).trans hrA2,
    hx₃_del, by rw [hx₃_mem, hx₂_mem, hx₁_mem, hfl_new_eq, hnew_exu_enc]⟩

private theorem refineMemRep_after_push (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc))
    {m0 : ℕ → ℕ} (hrep : RefineMemRep inst.n N M f π cur ord m0) :
    RefineMemRep inst.n N M (pushArc f (slotArc u c hc) δ hδ) π cur ord
      (Function.update
        (Function.update
          (Function.update m0 (flowAddr inst.n + slotArcIdx u (slotArc u c hc))
            (slotArcFlowVal (pushArc f (slotArc u c hc) δ hδ) u (slotArc u c hc)))
          (exAddr inst.n + u.val) (Signed.encode ((pushArc f (slotArc u c hc) δ hδ).excess u)))
        (exAddr inst.n + (slotArc u c hc).dst.val)
        (Signed.encode (f.excess (slotArc u c hc).dst + (δ : ℤ)))) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  set a := slotArc u c hc
  set v := a.dst
  set f' := pushArc f a δ hδ
  set idx := slotArcIdx u a
  obtain ⟨ha_src', huv', _, hidx_lt'⟩ := slotArc_push_basic f u hc hne δ hδ
  have ha_src : a.src = u := ha_src'
  have huv : u ≠ v := huv'
  have hidx_lt : idx < N * N := hidx_lt'
  have ha_dst : a.dst = v := rfl
  have hu := u.isLt
  have hv := v.isLt
  have hcap_fl : capAddr inst.n + N * N ≤ flowAddr inst.n := by wram_omega
  have hsc_fl : scCostAddr inst.n + N * N ≤ flowAddr inst.n := by wram_omega
  have hfl_ex : flowAddr inst.n + N * N ≤ exAddr inst.n := by wram_omega
  have hex_pi : exAddr inst.n + N ≤ piAddr inst.n := by wram_omega
  have hpi_cur : piAddr inst.n ≤ curAddr inst.n := by wram_omega
  have hpi_ord : piAddr inst.n ≤ ordAddr inst.n := by wram_omega
  have hex_v_eq : f'.excess v = f.excess v + (δ : ℤ) := by
    have h := pseudoflow_excess_pushArc f hne δ hδ v
    simpa only [ha_src, ha_dst, huv.symm, ↓reduceIte, sub_zero] using h
  have hother : ∀ addr, addr < flowAddr inst.n ∨ piAddr inst.n ≤ addr →
      Function.update (Function.update (Function.update m0 (flowAddr inst.n + idx)
        (slotArcFlowVal f' u a))
        (exAddr inst.n + u.val) (Signed.encode (f'.excess u)))
        (exAddr inst.n + v.val) (Signed.encode (f.excess v + (δ : ℤ))) addr = m0 addr := by
    intro addr h
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨fun p q => by
      have hlt_pq := List.mul_add_lt_sq p.isLt q.isLt
      rw [hother _ (Or.inl (by omega))]
      exact hrep.hcap p q,
    fun p q => by
      have hlt_pq := List.mul_add_lt_sq p.isLt q.isLt
      rw [hother _ (Or.inl (by omega))]
      exact hrep.hcost p q,
    fun p q => ?_, fun z => ?_,
    fun z => (hother _ (Or.inr (by omega))).trans (hrep.hpi z),
    fun z => (hother _ (Or.inr (by omega))).trans (hrep.hcur z),
    fun i hi z hget => (hother _ (Or.inr (by omega))).trans (hrep.hord i hi z hget)⟩
  · have hlt_pq := List.mul_add_lt_sq p.isLt q.isLt
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hpq : p.val * N + q.val = idx
    · rw [hpq, Function.update_self]
      dsimp only [idx, slotArcIdx] at hpq
      dsimp only [slotArcFlowVal]
      cases hf : a.isFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpq ⊢ <;>
        obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp hpq <;> rfl
    · rw [Function.update_of_ne (by omega), hrep.hflow p q]
      dsimp only [f', pushArc]
      cases hf : a.isFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [ha_src, ha_dst, ite_eq_right fun ⟨h1, h2⟩ => hpq (by
          rw [h1, h2]
          simp [idx, slotArcIdx, hf, ha_dst])]
  · by_cases hzv : z = v
    · subst hzv
      rw [Function.update_self, hex_v_eq]
    · rw [Function.update_of_ne (fun h => hzv (Fin.ext (by omega)))]
      by_cases hzu : z = u
      · subst hzu
        rw [Function.update_self]
      · have h := pseudoflow_excess_pushArc f hne δ hδ z
        simp only [ha_src, ha_dst, hzu, hzv, ↓reduceIte, sub_zero, add_zero] at h
        have hzu' := Fin.val_ne_of_ne hzu
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h]
        exact hrep.hex z

private theorem pushExVCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (v : Fin N) (exv : ℤ) (hexv_b : exv.natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    (δ : ℕ) (hδ_b : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    {x : Data 38} (hx : CtxInv inst x)
    (hrV : x.regs rV = v.val) (hrA2 : x.regs rAddr2 = δ)
    (hmv : x.mem (exAddr inst.n + v.val) = Signed.encode exv) :
    ∃ y, ExecWithin w pushExVCode x y 20 ∧
      CtxInv inst y ∧
      (∀ r : Fin 38, 23 ≤ r.val → r ≠ rAddr → y.regs r = x.regs r) ∧
      y.mem = Function.update x.mem (exAddr inst.n + v.val) (Signed.encode (exv + (δ : ℤ))) := by
  have hN1 := hctx.hN_le
  have hv := v.isLt
  have hf_exv : Fits w (exAddr inst.n + v.val) := fits_exAddr_add hw (by omega)
  have hf_2d : Fits w (δ + δ) := fits_val_of_ex_bound hw (by linarith only [hδ_b])
  have hge_exv : capAddr inst.n ≤ exAddr inst.n + v.val := by wram_omega
  have h2d_enc : δ + δ = Signed.encode (δ : ℤ) := by
    unfold Signed.encode
    rw [ite_eq_right (by omega : ¬ ((δ : ℤ) < 0)), Int.natAbs_natCast]
    omega
  have hexv_sf : GenericRAM.Signed.Fits (w - 2) exv := signed_fits_ex_bound hw hexv_b
  have hd_sf : GenericRAM.Signed.Fits (w - 2) (δ : ℤ) :=
    signed_fits_ex_bound hw (by simpa using hδ_b)
  wram_exec [pushExVCode, hx.hbaseEx, hrV, hmv, hrA2, hf_exv, hf_2d]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂_l : x₂.regs Signed.left = Signed.encode exv := by
    rw [hx₂]
    wram_simp
  have hx₂_r : x₂.regs Signed.right = Signed.encode (δ : ℤ) := by
    rw [hx₂]
    wram_simp [h2d_enc]
  obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ := exec_signedAdd_w hw hexv_sf hd_sf x₂ hx₂_l hx₂_r
  have hx₂_ctx : CtxInv inst x₂ :=
    hx₂ ▸ ((hx.set (by decide) _).set (by decide) _).set (by decide) _
  have hy₁_ctx : CtxInv inst y₁ := hx₂_ctx.of_delimit hy₁_fr
  have hy₁_mem : y₁.mem = x.mem := hy₁_fr.1.trans (by rw [hx₂]; rfl)
  have hy₁_addr : y₁.regs rAddr = exAddr inst.n + v.val := by
    rw [hy₁_fr.2 rAddr (Or.inr (by decide)), hx₂]
    wram_simp
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec [hy₁_addr, hy₁_res]
  refine ⟨hy₁_ctx.write_ge hge_exv _, fun r hr1 hr2 => ?_, by rw [Data.write_mem, hy₁_mem]⟩
  have hr_ge9 : 9 ≤ r.val := by omega
  have hr_l : r ≠ Signed.left := reg_ne_of_ge_9 hr_ge9 (by decide : Signed.left.val < 9)
  have hr_r : r ≠ Signed.right := reg_ne_of_ge_9 hr_ge9 (by decide : Signed.right.val < 9)
  rw [Data.write_regs, hy₁_fr.2 r (Or.inr hr_ge9), hx₂]
  simp only [Data.set_regs_of_ne hr_r, Data.set_regs_of_ne hr_l, Data.set_regs_of_ne hr2]

private theorem pushCurUpdateCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f' : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hcur_u : cur u = c) (δ rcCap : ℕ)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f' π cur ord x.mem)
    (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrA2 : x.regs rAddr2 = δ) (hrRc : x.regs rRc = rcCap) :
    ∃ y, ExecWithin w pushCurUpdateCode x y 5 ∧
      CtxInv inst y ∧
      (∀ r : Fin 38, r ≠ rCur → r ≠ rAddr → r ≠ rEx → y.regs r = x.regs r) ∧
      y.regs rCur = pushNextCur cur u c δ rcCap u ∧
      RefineMemRep inst.n N M f' π (pushNextCur cur u c δ rcCap) ord y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hu := u.isLt
  have hf_c1 : Fits w (c + 1) := fits_addr_of_le_2n hw (by omega)
  obtain ⟨hf_curu, hge_curu⟩ := curAddr_fits_ge inst hw hctx u
  by_cases hsat : δ = rcCap
  · have hbr_body : ∃ y, ExecWithin w
        (ram[ rCur ← rCur + cOne; rAddr ← baseCur + rU; *rAddr ← rCur ]) x y 3 ∧
        CtxInv inst y ∧
        (∀ r : Fin 38, r ≠ rCur → r ≠ rAddr → r ≠ rEx → y.regs r = x.regs r) ∧
        y.regs rCur = c + 1 ∧
        y.mem = Function.update x.mem (curAddr inst.n + u.val) (c + 1) := by
      wram_exec [hrCur, hx.hcOne, hx.hbaseCur, hrU, hf_c1, hf_curu]
      exact ⟨((hx.set (by decide) _).set (by decide) _).write_ge hge_curu _,
        fun r hr1 hr2 _ => by
          rw [Data.write_regs, Data.set_regs_of_ne hr2, Data.set_regs_of_ne hr1],
        by wram_simp, rfl⟩
    obtain ⟨y, hy_ex, hy_c, hy_r, hy_cur, hy_mem⟩ := hbr_body
    refine ⟨y, (ExecWithin.branch_pos (cond := .eq rAddr2 rRc)
        (by simp [Cond.holds_eq, hrA2, hrRc, hsat]) hy_ex).mono (by omega),
      hy_c, hy_r, by simp [pushNextCur, hsat, hy_cur], ?_⟩
    simp only [pushNextCur, hsat, ↓reduceIte, hy_mem]
    exact hrep.update_cur hN1 u (c + 1)
  · refine ⟨x.set rEx (x.regs rEx),
      (ExecWithin.branch_neg (x := x) (cond := .eq rAddr2 rRc)
        (by simp [Cond.holds_eq, hrA2, hrRc, hsat])
        (ExecWithin.copy (d := rEx) (s := rEx))).mono (by omega),
      hx.set (by decide) _, fun r _ _ hr3 => Data.set_regs_of_ne hr3 _,
      by simp [pushNextCur, hsat, hcur_u, hrCur],
      by simpa only [pushNextCur, ite_eq_right hsat, Data.set_mem] using hrep⟩

theorem pushStepCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hcur_u : cur u = c)
    (hact : 0 < f.excess u) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrDel : x.regs rDelta = (f.excess u).toNat)
    (hrV : x.regs rV = (slotArc u c hc).dst.val)
    (hrIdx : x.regs rIdx = slotArcIdx u (slotArc u c hc))
    (hrRc : x.regs rRc = f.resCap (slotArc u c hc)) :
    ∃ y, ExecWithin w pushStepCode x y 41 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧
      y.regs rCur =
        pushNextCur cur u c (pushDelta f u (slotArc u c hc)) (f.resCap (slotArc u c hc)) u ∧
      y.regs rDelta = ((pushSlotFlow f u c hc).excess u).toNat ∧
      RefineMemRep inst.n N M (pushSlotFlow f u c hc) π
        (pushNextCur cur u c (pushDelta f u (slotArc u c hc)) (f.resCap (slotArc u c hc)))
        ord y.mem := by
  set a := slotArc u c hc
  set v := a.dst
  set rcCap := f.resCap a
  set exNat := (f.excess u).toNat
  set δ := pushDelta f u a
  set f' := pushSlotFlow f u c hc
  obtain ⟨_, huv', hex_u_eq', hidx_lt'⟩ := slotArc_push_basic f u hc hne δ (Nat.min_le_right _ _)
  have huv : u ≠ v := huv'
  have hex_u_eq : f'.excess u = f.excess u - (δ : ℤ) := hex_u_eq'
  have hidx_lt : slotArcIdx u a < N * N := hidx_lt'
  have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hδ_b : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
    have h1 := hctx.hex_bound f u
    have h2 : exNat = (f.excess u).natAbs := by omega
    have h3 : δ ≤ exNat := Nat.min_le_left _ _
    omega
  have hnew_del : exNat - δ = (f'.excess u).toNat := by
    have hle := Nat.min_le_left exNat rcCap
    omega
  -- Phase 1: compute `δ := min (excess u) (resCap a)` and update `flow` and `excess u`.
  obtain ⟨x₀, hx₀_ex, hx₀_c, hx₀_mem, hx₀_r, hx₀_a2⟩ := pushMinCode_spec inst hx hrDel hrRc
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_v, hx₁_cur,
    hx₁_rel, hx₁_rc, hx₁_a2, hx₁_del, hx₁_mem⟩ :=
    pushFlowExUBody_spec inst M hw hctx u hc hact hne hx₀_c (hx₀_mem.symm ▸ hrep)
      ((hx₀_r rN (by decide)).trans hrN) ((hx₀_r rU (by decide)).trans hrU)
      ((hx₀_r rCur (by decide)).trans hrCur) ((hx₀_r rDelta (by decide)).trans hrDel)
      ((hx₀_r rV (by decide)).trans hrV) ((hx₀_r rIdx (by decide)).trans hrIdx) hx₀_a2
  -- Phase 2: add `δ` to `excess v` and advance `cur u` if the push saturated `a`.
  have hx₁_rc' : x₁.regs rRc = rcCap := hx₁_rc.trans ((hx₀_r rRc (by decide)).trans hrRc)
  have hmv : x₁.mem (exAddr inst.n + v.val) = Signed.encode (f.excess v) := by
    have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hctx.hN_le hctx.hN_le
    update_simp [hx₁_mem]
    exact hx₀_mem ▸ hrep.hex v
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_r, hx₂_mem⟩ :=
    pushExVCode_spec inst M hw hctx v (f.excess v) (hctx.hex_bound f v) δ hδ_b hx₁_c hx₁_v
      hx₁_a2 hmv
  have hx₂_rep : RefineMemRep inst.n N M f' π cur ord x₂.mem := by
    rw [hx₂_mem, hx₁_mem, hx₀_mem]
    exact refineMemRep_after_push inst M hctx u hc hne δ (Nat.min_le_right _ _) hrep
  obtain ⟨y, hy_ex, hy_c, hy_r, hy_cur, hy_rep⟩ :=
    pushCurUpdateCode_spec inst M hw hctx u hc hcur_u δ rcCap hx₂_c hx₂_rep
      ((hx₂_r rU (by decide) (by decide)).trans hx₁_u)
      ((hx₂_r rCur (by decide) (by decide)).trans hx₁_cur)
      ((hx₂_r rAddr2 (by decide) (by decide)).trans hx₁_a2)
      ((hx₂_r rRc (by decide) (by decide)).trans hx₁_rc')
  have hkeep : ∀ r : Fin 38, 23 ≤ r.val → r ≠ rCur → r ≠ rAddr → r ≠ rEx → y.regs r = x₁.regs r :=
    fun r h1 h2 h3 h4 => (hy_r r h2 h3 h4).trans (hx₂_r r h1 h3)
  exact ⟨y, ((hx₀_ex.seq hx₁_ex).seq (hx₂_ex.seq hy_ex)).mono (by omega), hy_c,
    (hkeep rN (by decide) (by decide) (by decide) (by decide)).trans hx₁_n,
    (hkeep rTwoN (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_2n.trans (hx₀_r rTwoN (by decide))),
    (hkeep rEps (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_e.trans (hx₀_r rEps (by decide))),
    (hkeep rEpsEnc (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_ee.trans (hx₀_r rEpsEnc (by decide))),
    (hkeep rPos (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_pos.trans (hx₀_r rPos (by decide))),
    (hkeep rU (by decide) (by decide) (by decide) (by decide)).trans hx₁_u,
    (hkeep rRel (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_rel.trans (hx₀_r rRel (by decide))),
    hy_cur,
    ((hkeep rDelta (by decide) (by decide) (by decide) (by decide)).trans hx₁_del).trans hnew_del,
    hy_rep⟩

theorem relabelStepCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    {ε : ℕ} (hε_le : ε ≤ maxScaledCost M)
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val)
    (hrEpsEnc : x.regs rEpsEnc = Signed.encode (ε : ℤ)) :
    ∃ y, ExecWithin w relabelStepCode x y 26 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rCur = 0 ∧ y.regs rRel = 1 ∧
      RefineMemRep inst.n N M f (relabelPi π u ε) (Function.update cur u 0) ord y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hu := u.isLt
  have hf_piu : Fits w (piAddr inst.n + u.val) := fits_piAddr_add hw (by omega)
  have hf_curu : Fits w (curAddr inst.n + u.val) := fits_curAddr_add hw (by omega)
  have hpu_sf : GenericRAM.Signed.Fits (w - 2) (π u) :=
    signed_fits_of_scaling_cost hw hctx ((hpi_abs u).trans (by omega))
  have hε_sf : GenericRAM.Signed.Fits (w - 2) (ε : ℤ) :=
    signed_fits_of_scaling_cost hw hctx (by simpa using hε_le.trans (by omega))
  wram_exec [relabelStepCode, hx.hbasePi, hrU, hrep.hpi u, hrEpsEnc, hf_piu]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedSub_ctx_3set hw hx
    (by decide) (by decide) (by decide) hpu_sf hε_sf x₁ hx₁
    (by
      rw [hx₁]
      wram_simp)
    (by
      rw [hx₁]
      wram_simp)
  have hy₁_addr : y₁.regs rAddr = piAddr inst.n + u.val := by
    rw [hf₁ rAddr (by decide), hx₁]
    wram_simp
  have hy₁_u : y₁.regs rU = u.val := by
    rw [hf₁ rU (by decide), hx₁]
    wram_simp [hrU]
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec [hy₁_addr, hy₁_res, hy₁_ctx.hcZero, hy₁_ctx.hbaseCur, hy₁_u, hy₁_ctx.hcOne, hf_curu]
  refine ⟨((((hy₁_ctx.write_ge ((capAddr_le_pi inst.n).trans (Nat.le_add_right _ _)) _).set
      (by decide) _).set (by decide) _).write_ge
      ((capAddr_le_cur inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
    by wram_simp [hf₁ rN (by decide), hx₁, hrN],
    by wram_simp [hf₁ rTwoN (by decide), hx₁],
    by wram_simp [hf₁ rEps (by decide), hx₁],
    by wram_simp [hf₁ rEpsEnc (by decide), hx₁, hrEpsEnc],
    by wram_simp [hf₁ rPos (by decide), hx₁],
    by wram_simp [hf₁ rU (by decide), hx₁, hrU],
    by wram_simp [hf₁ rDelta (by decide), hx₁],
    by wram_simp, by wram_simp, ?_⟩
  refine hrep.of_agree_lt_pi hN1 (fun a ha => by
      rw [Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega), Data.set_mem,
        Data.set_mem, Data.write_mem_of_ne (by omega), hy₁_mem])
    (fun z => by
      have hz := z.isLt
      rw [Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega), Data.set_mem, Data.set_mem]
      by_cases hzu : z = u
      · subst hzu
        simp [relabelPi, Data.write_mem_self]
      · rw [Data.write_mem_of_ne (fun h => hzu (Fin.ext (by omega))), hy₁_mem,
          relabelPi, Function.update_of_ne hzu]
        exact hrep.hpi z)
    (fun z => by
      by_cases hzu : z = u
      · subst hzu
        simp [Data.set_mem, Data.write_mem_self]
      · rw [Data.set_mem, Data.write_mem_of_ne (fun h => hzu (Fin.ext (by omega))), Data.set_mem,
          Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega), hy₁_mem,
          Function.update_of_ne hzu]
        exact hrep.hcur z)
    (fun i hi z hget => by
      update_simp
      exact hy₁_mem ▸ hrep.hord i hi z hget)

end PushAndRelabel

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
