/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMStep
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM discharge, topological shift, and `refine(ε)` phase specifications

Proves the full execution specification `refineCode_spec` showing that `refineCode` implements
one Goldberg–Tarjan relabel-to-front `refine(ε)` phase (`refineLoop` starting from
`initRefineState (scaledNetwork M) (ofFlow f₀) π₀`) within `1800 * N³ + 20` instructions:
* `dischargeCode_spec`: discharges active vertex `u` via `dischargeSlotCode` and `relabelStepCode`,
  bounded by the local potential drop `uWork u`.
* `shiftOrderCode_spec`: performs the `moveToFront` shift in `ord` after a relabel.
* `refineLoopCode_spec` and `refineCode_spec`: bound the outer relabel-to-front loop via the
  potential `outerPot st = 99 * totalWork st + 125 * refineRank st + (8 * N + 12) * remRel st`.

## Implementation notes

* `dischargeBody_spec` factors one iteration of the `discharge` loop out of `dischargeLoop_spec`,
  and `outerPot_initRefineState_le` factors the `O(N³)` initial potential bound out of
  `refineCode_spec`.
* `refineCode_spec` is phrased directly in terms of `refineLoop` and `initRefineState` so it aligns
  definitionally with `costScaleLoop` in `Internal.Scaling` and `refinePhase` in `Solver`.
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

/-! ### Discharge subroutine (`advanceCurCode`, `dischargeCode`) -/

section Discharge

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem advanceCurCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    ∃ y, ExecWithin w advanceCurCode x y 3 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧
      y.regs rDelta = x.regs rDelta ∧ y.regs rCur = c + 1 ∧
      RefineMemRep inst.n N M f π (Function.update cur u (c + 1)) ord y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hu := u.isLt
  have hf_c1 : Fits w (c + 1) := fits_addr_of_le_2n hw (by omega)
  obtain ⟨hf_curu, hge_curu⟩ := curAddr_fits_ge inst hw hctx u
  wram_exec [advanceCurCode, hrCur, hx.hcOne, hx.hbaseCur, hrU, hf_c1, hf_curu]
  refine ⟨((hx.set (by decide) _).set (by decide) _).write_ge hge_curu _,
    by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [hrU], by wram_simp, by wram_simp, by wram_simp, ?_⟩
  simpa only [Data.write_mem, Data.set_mem] using hrep.update_cur hN1 u (c + 1)

private theorem dischargeSlotCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} {ord : List (Fin N)} (u : Fin N) (r : DischargeResult (scaledNetwork M))
    (hc : r.cur u < 2 * N) (hact : 0 < r.flow.excess u)
    (hne_adm : r.flow.IsAdmissible r.pi (slotArc u (r.cur u) hc) →
      (slotArc u (r.cur u) hc).src ≠ (slotArc u (r.cur u) hc).dst)
    (hpi_abs : ∀ z, (r.pi z).natAbs ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M r.flow r.pi r.cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = r.cur u)
    (hrDel : x.regs rDelta = (r.flow.excess u).toNat) :
    ∃ y, ExecWithin w dischargeSlotCode x y 95 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧
      y.regs rCur = (discharge (scaledNetwork M) ε u 1 r).cur u ∧
      y.regs rDelta = ((discharge (scaledNetwork M) ε u 1 r).flow.excess u).toNat ∧
      RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u 1 r).flow
        (discharge (scaledNetwork M) ε u 1 r).pi (discharge (scaledNetwork M) ε u 1 r).cur
        ord y.mem := by
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_cur,
    hx₁_rel, hx₁_del, hx₁_v, hx₁_idx, hx₁_rc, hx₁_exr⟩ :=
    loadSlotCode_spec inst M hw hctx hpi_abs u hc hx hrep hrN hrU hrCur
  have hx₁_rep : RefineMemRep inst.n N M r.flow r.pi r.cur ord x₁.mem := hx₁_mem.symm ▸ hrep
  have hbr_spec : ∃ y, ExecWithin w
        (Code.branch (.eq rEx cOne) pushStepCode advanceCurCode) x₁ y 44 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rPos = x₁.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x₁.regs rRel ∧
      y.regs rCur = (discharge (scaledNetwork M) ε u 1 r).cur u ∧
      y.regs rDelta = ((discharge (scaledNetwork M) ε u 1 r).flow.excess u).toNat ∧
      RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u 1 r).flow
        (discharge (scaledNetwork M) ε u 1 r).pi (discharge (scaledNetwork M) ε u 1 r).cur
        ord y.mem := by
    by_cases hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hc) ∧
        resReducedCost (scaledNetwork M) r.pi (slotArc u (r.cur u) hc) < 0
    · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_cur, hy_del,
          hy_rep⟩ :=
        pushStepCode_spec inst M hw hctx u hc rfl hact (hne_adm hadm) hx₁_c hx₁_rep hx₁_n hx₁_u
          hx₁_cur (hx₁_del.trans hrDel) hx₁_v hx₁_idx hx₁_rc
      simp only [discharge, ite_eq_left hact, dite_eq_left hc, ite_eq_left hadm]
      exact ⟨y, (ExecWithin.branch_pos
        (by simp [Cond.holds_eq, hx₁_exr, ite_eq_left hadm, hx₁_c.hcOne]) hy_ex).mono (by omega),
        hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_cur, hy_del, hy_rep⟩
    · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_del, hy_cur,
          hy_rep⟩ :=
        advanceCurCode_spec inst M hw hctx u hc hx₁_c hx₁_rep hx₁_n hx₁_u hx₁_cur
      simp only [discharge, ite_eq_left hact, dite_eq_left hc, ite_eq_right hadm]
      exact ⟨y, (ExecWithin.branch_neg
        (by simp [Cond.holds_eq, hx₁_exr, ite_eq_right hadm, hx₁_c.hcOne]) hy_ex).mono (by omega),
        hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel,
        by simpa only [Function.update_self] using hy_cur,
        hy_del.trans (hx₁_del.trans hrDel), hy_rep⟩
  obtain ⟨y, hbr, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_cur, hy_del, hy_rep⟩ :=
    hbr_spec
  exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_n, hy_2n.trans hx₁_2n, hy_e.trans hx₁_e,
    hy_ee.trans hx₁_ee, hy_pos.trans hx₁_pos, hy_u, hy_rel.trans hx₁_rel, hy_cur, hy_del, hy_rep⟩

private theorem dischargeInitCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w dischargeInitCode x y 10 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rRel = 0 ∧ y.regs rCur = cur u ∧ y.regs rDelta = (f.excess u).toNat := by
  have hN1 := hctx.hN_le
  have hu := u.isLt
  have hf_curu : Fits w (curAddr inst.n + u.val) := fits_curAddr_add hw (by omega)
  have hf_exu : Fits w (exAddr inst.n + u.val) := fits_exAddr_add hw (by omega)
  have hf_mod : Fits w (if f.excess u < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw (by omega)
  have hf_div : Fits w (f.excess u).natAbs :=
    fits_val_of_ex_bound hw (by nlinarith only [hctx.hex_bound f u])
  unfold dischargeInitCode
  by_cases hneg : f.excess u < 0
  · wram_exec [hx.hcZero, hx.hbaseCur, hrU, hrep.hcur u, hx.hbaseEx, hrep.hex u, hx.hcTwo,
      Signed.encode_mod_two, hneg, hf_curu, hf_exu, hf_mod]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rDelta.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rCur.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRel.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp, by wram_simp, ?_⟩
    wram_simp
    omega
  · wram_exec [hx.hcZero, hx.hbaseCur, hrU, hrep.hcur u, hx.hbaseEx, hrep.hex u, hx.hcTwo,
      Signed.encode_mod_two, Signed.encode_div_two, hneg, hf_curu, hf_exu, hf_mod, hf_div]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rDelta.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rCur.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRel.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp, by wram_simp, ?_⟩
    wram_simp
    omega

private theorem dischargeBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {ord₀ : List (Fin N)} {pos₀ : ℕ} {u : Fin N} {rel₀ : Fin N → ℕ} {nsp₀ : ℕ}
    {r : DischargeResult (scaledNetwork M)}
    (hinv : DischargeInv (scaledNetwork M) ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hact : 0 < r.flow.excess u) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M r.flow r.pi r.cur ord₀ x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ))
    (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = r.cur u)
    (hrDel : x.regs rDelta = (r.flow.excess u).toNat)
    (hrRel : x.regs rRel = if r.didRelabel then 1 else 0) :
    ∃ x₁, ExecWithin w dischargeBody x x₁ 97 ∧
      CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
      x₁.regs rEps = x.regs rEps ∧ x₁.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      x₁.regs rPos = x.regs rPos ∧ x₁.regs rU = u.val ∧
      x₁.regs rCur = (discharge (scaledNetwork M) ε u 1 r).cur u ∧
      x₁.regs rDelta = ((discharge (scaledNetwork M) ε u 1 r).flow.excess u).toNat ∧
      x₁.regs rRel = (if (discharge (scaledNetwork M) ε u 1 r).didRelabel then 1 else 0) ∧
      RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u 1 r).flow
        (discharge (scaledNetwork M) ε u 1 r).pi (discharge (scaledNetwork M) ε u 1 r).cur
        ord₀ x₁.mem := by
  have hpi_abs : ∀ z, (r.pi z).natAbs ≤ 6 * N * maxScaledCost M := fun z => by
    rw [hinv.piTrack z]
    have h1 := Int.natAbs_sub_le (π₀ z) ((r.relCount z : ℤ) * (ε : ℤ))
    have h2 : ((r.relCount z : ℤ) * (ε : ℤ)).natAbs = r.relCount z * ε := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    stride_omega [hinv.relBound z, hpi0_bound z]
  by_cases hlt : r.cur u < 2 * N
  · obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_rel,
      hx₁_cur, hx₁_del, hx₁_rep⟩ :=
      dischargeSlotCode_spec inst M hw hctx (ε := ε) u r hlt hact
        (fun hadm => admissible_ne_endpoints hinv.ordOk hadm) hpi_abs hx hrep hrN hrU hrCur hrDel
    have hdid_eq : (discharge (scaledNetwork M) ε u 1 r).didRelabel = r.didRelabel := by
      simp only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> rfl
    have hbr := ExecWithin.branch_neg (cond := .eq rCur rTwoN) (pos := relabelStepCode)
      (by
        simp only [Cond.holds_eq, hrCur, hr2N]
        omega) hx₁_ex
    exact ⟨x₁, hbr.mono (by omega), hx₁_c, hx₁_n, hx₁_2n.trans hr2N, hx₁_e,
      hx₁_ee.trans hrEE, hx₁_pos, hx₁_u, hx₁_cur, hx₁_del,
      hx₁_rel.trans (by rw [hrRel, hdid_eq]), hx₁_rep⟩
  · have hcur_eq : r.cur u = 2 * N := le_antisymm (hinv.curLe u) (not_lt.mp hlt)
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_del,
      hx₁_cur, hx₁_rel, hx₁_rep⟩ :=
      relabelStepCode_spec inst M hw hctx hε_le hpi_abs u hx hrep hrN hrU hrEE
    have hbr := ExecWithin.branch_pos (cond := .eq rCur rTwoN) (neg := dischargeSlotCode)
      (by simp only [Cond.holds_eq, hrCur, hr2N, hcur_eq]) hx₁_ex
    refine ⟨x₁, hbr.mono (by omega), hx₁_c, hx₁_n, hx₁_2n.trans hr2N, hx₁_e, hx₁_ee,
      hx₁_pos, hx₁_u, ?_, ?_, ?_, ?_⟩
    · simpa only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte, Function.update_self]
        using hx₁_cur
    · simpa only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte] using hx₁_del.trans hrDel
    · simpa only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte] using hx₁_rel
    · simpa only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte, relabelPi] using hx₁_rep

private theorem dischargeLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {ord₀ : List (Fin N)} {pos₀ : ℕ} {u : Fin N} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin N → ℕ} {nsp₀ : ℕ} :
    ∀ (fuel : ℕ) (r : DischargeResult (scaledNetwork M)) (x : Data 38),
      DischargeInv (scaledNetwork M) ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      dischargeRank u r ≤ fuel →
      CtxInv inst x → RefineMemRep inst.n N M r.flow r.pi r.cur ord₀ x.mem →
      x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEpsEnc = Signed.encode (ε : ℤ) →
      x.regs rU = u.val → x.regs rCur = r.cur u → x.regs rDelta = (r.flow.excess u).toNat →
      x.regs rRel = (if r.didRelabel then 1 else 0) →
      ∃ y, ExecWithin w (Code.loop (.lt cZero rDelta) dischargeBody) x y
          (99 * (uWork u r - uWork u (discharge (scaledNetwork M) ε u fuel r)) + 101) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
        y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
        y.regs rRel = (if (discharge (scaledNetwork M) ε u fuel r).didRelabel then 1 else 0) ∧
        RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u fuel r).flow
          (discharge (scaledNetwork M) ε u fuel r).pi
          (discharge (scaledNetwork M) ε u fuel r).cur ord₀ y.mem
  | 0, r, x, _, hrank, hx, hrep, hrN, hr2N, hrEE, hrU, _, hrDel, hrRel => by
    unfold dischargeRank at hrank
    have hnot : ¬ 0 < r.flow.excess u := fun hpos => by simp [hpos] at hrank
    have hdel0 : x.regs rDelta = 0 := by
      rw [hrDel]
      omega
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hdel0])).mono (by omega),
      hx, hrN, hr2N, rfl, hrEE, rfl, hrU, hrRel, hrep⟩
  | fuel + 1, r, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrU, hrCur, hrDel, hrRel => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · have hcond : Cond.Holds (.lt cZero rDelta) x := by
        simp only [Cond.holds_lt, hx.hcZero, hrDel]
        omega
      obtain ⟨hinv₁, hrank₁, hdrop_or_done, huw₁, _⟩ :=
        discharge_step_inv hε hopt₀ hget r hinv hact
      obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_cur, hx₁_del,
        hx₁_rel, hx₁_rep⟩ :=
        dischargeBody_spec inst M hw hctx hε_le hpi0_bound hinv hact hx hrep hrN hr2N hrEE hrU
          hrCur hrDel hrRel
      set r₁ := discharge (scaledNetwork M) ε u 1 r
      rcases hdrop_or_done with hle0 | hdrop
      · have hnot₁ : ¬ 0 < r₁.flow.excess u := not_lt.mpr hle0
        rw [discharge_of_not_pos (scaledNetwork M) ε u r₁ hnot₁ fuel]
        have hdel0 : x₁.regs rDelta = 0 := by
          rw [hx₁_del]
          omega
        have hexit := ExecWithin.loop_exit (w := w) (x := x₁) (cond := .lt cZero rDelta)
          (body := dischargeBody) (by simp [Cond.holds_lt, hx₁_c.hcZero, hdel0])
        exact ⟨x₁, (ExecWithin.loop_iter hcond hx₁_ex hexit).mono (by omega),
          hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_rel, hx₁_rep⟩
      · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_rep⟩ :=
          dischargeLoop_spec hw hctx hε hε_le hopt₀ hpi0_bound hget fuel r₁ x₁ hinv₁
            (by omega) hx₁_c hx₁_rep hx₁_n hx₁_2n hx₁_ee hx₁_u hx₁_cur hx₁_del hx₁_rel
        have huw_end : uWork u (discharge (scaledNetwork M) ε u fuel r₁) ≤ uWork u r₁ :=
          (discharge_cur_other_and_uWork hε hopt₀ hget fuel r₁ hinv₁).1
        exact ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono (by omega),
          hy_c, hy_n, hy_2n, hy_e.trans hx₁_e, hy_ee, hy_pos.trans hx₁_pos, hy_u, hy_rel, hy_rep⟩
    · rw [discharge_of_not_pos (scaledNetwork M) ε u r hact 1,
        discharge_of_not_pos (scaledNetwork M) ε u r hact fuel]
      have hdel0 : x.regs rDelta = 0 := by
        rw [hrDel]
        omega
      exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hdel0])).mono (by omega),
        hx, hrN, hr2N, rfl, hrEE, rfl, hrU, hrRel, hrep⟩

private theorem dischargeCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {st : RefineState (scaledNetwork M)} (hinv : RefineInv (scaledNetwork M) ε f₀ π₀ st)
    {u : Fin N} (hget : st.ord[st.pos]? = some u) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ)) (hrPos : x.regs rPos = st.pos)
    (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w dischargeCode x y
        (99 * (uWork u (initDischarge st) -
            uWork u (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2)
              (initDischarge st))) + 112) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      y.regs rPos = st.pos ∧ y.regs rU = u.val ∧
      y.regs rRel =
        (if (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2)
            (initDischarge st)).didRelabel then 1 else 0) ∧
      RefineMemRep inst.n N M
        (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)).flow
        (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)).pi
        (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)).cur
        st.ord y.mem := by
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_rel,
    hx₁_cur, hx₁_del⟩ := dischargeInitCode_spec inst M hw hctx u hx hrep hrN hrU
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_rep⟩ :=
    dischargeLoop_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hget
      ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st) x₁ hr₀_inv hr₀_rank hx₁_c
      (hx₁_mem.symm ▸ hrep) hx₁_n (hx₁_2n.trans hr2N) (hx₁_ee.trans hrEE) hx₁_u hx₁_cur hx₁_del
      (by simpa using hx₁_rel)
  exact ⟨y, (hx₁_ex.seq hy_ex).mono (by omega), hy_c, hy_n, hy_2n,
    hy_e.trans hx₁_e, hy_ee, hy_pos.trans (hx₁_pos.trans hrPos), hy_u, hy_rel, hy_rep⟩

end Discharge

/-! ### Topological order shift (`shiftOrderCode`) and outer `refineCode` loop -/

section RefineOuter

private theorem moveToFront_getElem? {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) (i : ℕ) :
    (moveToFront ord pos)[i]? =
      if i = 0 then some u else if i ≤ pos then ord[i - 1]? else ord[i]? := by
  have hpos_lt : pos < ord.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [moveToFront_eq_cons hget]
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, List.getElem?_cons_succ, Nat.add_sub_cancel]
    have hlen_take : (ord.take pos).length = pos := List.length_take_of_le hpos_lt.le
    by_cases hj : j < pos
    · have hle : j + 1 ≤ pos := by omega
      rw [ite_eq_left hle, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj]
    · have hnot : ¬ j + 1 ≤ pos := by omega
      rw [ite_eq_right hnot, List.getElem?_append_right (by omega), hlen_take, List.getElem?_drop]
      congr 1
      omega

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem shiftOrderLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ord : List (Fin N)} (hlen : ord.length = N) {pos : ℕ} (hpos : pos < N)
    {m0 : ℕ → ℕ}
    (hord0 : ∀ (i : ℕ), i < N → ∀ z : Fin N, ord[i]? = some z →
      m0 (ordAddr inst.n + i) = z.val) :
    ∀ (k : ℕ), k ≤ pos → ∀ (x : Data 38),
      CtxInv inst x → x.regs rIdx = k →
      (∀ a, a < ordAddr inst.n ∨ ordAddr inst.n + N ≤ a → x.mem a = m0 a) →
      (∀ (i : ℕ), i < k → ∀ (z : Fin N), ord[i]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      (∀ (i : ℕ), k < i → i ≤ pos → ∀ (z : Fin N),
        ord[i - 1]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      (∀ (i : ℕ), pos < i → i < N → ∀ (z : Fin N),
        ord[i]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      ∃ y, ExecWithin w (Code.loop (.lt cZero rIdx) shiftOrderBody) x y (8 * k + 2) ∧
        CtxInv inst y ∧ y.regs rN = x.regs rN ∧ y.regs rTwoN = x.regs rTwoN ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
        y.regs rU = x.regs rU ∧
        (∀ a, a < ordAddr inst.n ∨ ordAddr inst.n + N ≤ a → y.mem a = m0 a) ∧
        (∀ (i : ℕ), 0 < i → i ≤ pos → ∀ (z : Fin N),
          ord[i - 1]? = some z → y.mem (ordAddr inst.n + i) = z.val) ∧
        (∀ (i : ℕ), pos < i → i < N → ∀ (z : Fin N),
          ord[i]? = some z → y.mem (ordAddr inst.n + i) = z.val)
  | 0, _, x, hx, hidx, hout, _, hmid, hhi =>
    ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hidx])).mono (by omega),
      hx, rfl, rfl, rfl, rfl, rfl, hout, hmid, hhi⟩
  | k + 1, hk, x, hx, hidx, hout, hlo, hmid, hhi => by
    have hN1 := hctx.hN_le
    have hlt_k : k < ord.length := by omega
    set z0 := ord[k]'hlt_k
    have hget_k : ord[k]? = some z0 := List.getElem?_eq_getElem hlt_k
    have hmk : x.mem (ordAddr inst.n + k) = z0.val := hlo k (by omega) z0 hget_k
    have hf_a1 : Fits w (ordAddr inst.n + k) := fits_ordAddr_add hw (by omega)
    have hf_a2 : Fits w (ordAddr inst.n + (k + 1)) := fits_ordAddr_add hw (by omega)
    have hf_k : Fits w k := fits_addr_of_le_2n hw (by omega)
    have hge_w : capAddr inst.n ≤ ordAddr inst.n + (k + 1) := by wram_omega
    have hstep : ∃ x₁, ExecWithin w shiftOrderBody x x₁ 6 ∧ CtxInv inst x₁ ∧
        x₁.regs rIdx = k ∧ x₁.regs rN = x.regs rN ∧ x₁.regs rTwoN = x.regs rTwoN ∧
        x₁.regs rEps = x.regs rEps ∧ x₁.regs rEpsEnc = x.regs rEpsEnc ∧ x₁.regs rU = x.regs rU ∧
        x₁.mem = Function.update x.mem (ordAddr inst.n + (k + 1)) z0.val := by
      wram_exec [shiftOrderBody, hidx, hx.hcOne, show k + 1 - 1 = k by omega, hx.hbaseOrd, hmk,
        hf_k, hf_a1, hf_a2]
      refine ⟨hx.of_regs_mem (fun i _ hi2 => by
          wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val),
            reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
            reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
            reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val)])
          (fun a ha => by
            rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
            rfl),
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_idx, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_u, hx₁_mem⟩ := hstep
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_out, hy_mid, hy_hi⟩ :=
      shiftOrderLoop_spec hw hctx hlen hpos hord0 k (by omega) x₁ hx₁_c hx₁_idx
        (fun a ha => by
          rw [hx₁_mem, Function.update_of_ne (by omega)]
          exact hout a ha)
        (fun i hi z hg => by
          rw [hx₁_mem, Function.update_of_ne (by omega)]
          exact hlo i (by omega) z hg)
        (fun i hi1 hi2 z hg => by
          rw [hx₁_mem]
          by_cases heq : i = k + 1
          · subst heq
            simp only [Nat.add_sub_cancel, hget_k, Option.some.injEq] at hg
            rw [Function.update_self, hg]
          · rw [Function.update_of_ne (by omega)]
            exact hmid i (by omega) hi2 z hg)
        (fun i hi1 hi2 z hg => by
          rw [hx₁_mem, Function.update_of_ne (by omega)]
          exact hhi i hi1 hi2 z hg)
    have hcond : Cond.Holds (.lt cZero rIdx) x := by simp [Cond.holds_lt, hx.hcZero, hidx]
    exact ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono (by omega),
      hy_c, hy_n.trans hx₁_n, hy_2n.trans hx₁_2n, hy_e.trans hx₁_e, hy_ee.trans hx₁_ee,
      hy_u.trans hx₁_u, hy_out, hy_mid, hy_hi⟩

private theorem shiftOrderCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hlen : ord.length = N) {pos : ℕ} (hpos : pos < N) (u : Fin N) (hget : ord[pos]? = some u)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrPos : x.regs rPos = pos) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w shiftOrderCode x y (8 * pos + 6) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = 1 ∧
      RefineMemRep inst.n N M f π cur (moveToFront ord pos) y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hcopy : ExecWithin (B := .standard) w (ram[ rIdx ← rPos ]) x (x.set rIdx pos) 1 := by
    simpa only [hrPos] using ExecWithin.copy (B := .standard) (w := w) (x := x) (d := rIdx)
      (s := rPos)
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_u, hx₁_out, hx₁_mid, hx₁_hi⟩ :=
    shiftOrderLoop_spec inst M hw hctx hlen hpos hrep.hord pos le_rfl (x.set rIdx pos)
      (hx.set (by decide) _) (by simp) (fun _ _ => rfl)
      (fun i hi z hg => hrep.hord i (by omega) z hg)
      (fun _ hi1 hi2 _ _ => by omega)
      (fun i _ hi2 z hg => hrep.hord i hi2 z hg)
  simp only [Data.set_regs_of_ne (by decide : rN ≠ rIdx),
    Data.set_regs_of_ne (by decide : rTwoN ≠ rIdx),
    Data.set_regs_of_ne (by decide : rEps ≠ rIdx),
    Data.set_regs_of_ne (by decide : rEpsEnc ≠ rIdx),
    Data.set_regs_of_ne (by decide : rU ≠ rIdx)] at hx₁_n hx₁_2n hx₁_e hx₁_ee hx₁_u
  have hge_ord : capAddr inst.n ≤ ordAddr inst.n := by wram_omega
  have hst : ExecWithin (B := .standard) w (ram[ *baseOrd ← rU ]) x₁
      (x₁.write (ordAddr inst.n) u.val) 1 := by
    simpa only [hx₁_c.hbaseOrd, hx₁_u, hrU] using
      ExecWithin.store (B := .standard) (w := w) (x := x₁) (a := baseOrd) (s := rU)
  let x₂ := x₁.write (ordAddr inst.n) u.val
  have hx₂_c : CtxInv inst x₂ := hx₁_c.write_ge hge_ord u.val
  have hp1 : ExecWithin (B := .standard) w (ram[ rPos ← cOne ]) x₂ (x₂.set rPos 1) 1 := by
    simpa only [hx₂_c.hcOne] using
      ExecWithin.copy (B := .standard) (w := w) (x := x₂) (d := rPos) (s := cOne)
  refine ⟨x₂.set rPos 1, (hcopy.seq (hx₁_ex.seq (hst.seq hp1))).mono (by omega),
    hx₂_c.set (by decide) _, by wram_simp [x₂, hx₁_n, hrN], by wram_simp [x₂, hx₁_2n, hr2N],
    by wram_simp [x₂, hx₁_e], by wram_simp [x₂, hx₁_ee], by wram_simp, ?_⟩
  have hmem_eq : ∀ a < ordAddr inst.n, (x₂.set rPos 1).mem a = x.mem a := fun a ha => by
    rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
    exact hx₁_out a (Or.inl ha)
  refine hrep.of_agree_lt_pi hN1
    (fun a ha => hmem_eq a (by wram_omega))
    (fun z => by
      have hz := z.isLt
      rw [hmem_eq _ (by wram_omega)]
      exact hrep.hpi z)
    (fun z => by
      have hz := z.isLt
      rw [hmem_eq _ (by wram_omega)]
      exact hrep.hcur z)
    (fun i hi z hg => ?_)
  rw [moveToFront_getElem? hget i] at hg
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Option.some.injEq] at hg
    rw [Nat.add_zero, Data.set_mem, Data.write_mem_self, hg]
  · rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
    by_cases hle : i ≤ pos
    · simp only [hi0, hle, ↓reduceIte] at hg
      exact hx₁_mid i (by omega) hle z hg
    · simp only [hi0, hle, ↓reduceIte] at hg
      exact hx₁_hi i (by omega) hi z hg

private def outerPot {N : ℕ} {M : CostNetwork (Fin N) ℤ} (st : RefineState M) : ℕ :=
  99 * totalWork st + 125 * refineRank st + (8 * N + 12) * remRel st

private theorem outerRefineBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {st : RefineState (scaledNetwork M)} (hinv : RefineInv (scaledNetwork M) ε f₀ π₀ st)
    (hpos : st.pos < N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ)) (hrPos : x.regs rPos = st.pos) :
    ∃ y T, ExecWithin w outerRefineBody x y T ∧
      T + 2 + outerPot (refineLoop (scaledNetwork M) ε 1 st) ≤ outerPot st ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      y.regs rPos = (refineLoop (scaledNetwork M) ε 1 st).pos ∧
      RefineMemRep inst.n N M (refineLoop (scaledNetwork M) ε 1 st).flow
        (refineLoop (scaledNetwork M) ε 1 st).pi (refineLoop (scaledNetwork M) ε 1 st).cur
        (refineLoop (scaledNetwork M) ε 1 st).ord y.mem := by
  have hN1 := hctx.hN_le
  have hlen : st.ord.length = N := admissibleOrdered_length_eq hinv.ordOk
  set u := st.ord[st.pos]'(hlen.symm ▸ hpos)
  have hget : st.ord[st.pos]? = some u := List.getElem?_eq_getElem _
  -- Phase 1: load `u := ord[pos]` and run `dischargeCode`.
  have hord_u : x.mem (ordAddr inst.n + st.pos) = u.val := hrep.hord st.pos hpos u hget
  have hf_ord : Fits w (ordAddr inst.n + st.pos) := fits_ordAddr_add hw (by omega)
  have h1 : ExecWithin (B := .standard) w (ram[ rAddr ← baseOrd + rPos ]) x
      (x.set rAddr (ordAddr inst.n + st.pos)) 1 := by
    have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rAddr) (i := baseOrd) (j := rPos)
      (by simpa [BinOp.eval, hx.hbaseOrd, hrPos] using hf_ord)
    simpa [BinOp.eval, hx.hbaseOrd, hrPos] using h
  let x₀ := x.set rAddr (ordAddr inst.n + st.pos)
  have h2 : ExecWithin (B := .standard) w (ram[ rU ← *rAddr ]) x₀ (x₀.set rU u.val) 1 := by
    have h := ExecWithin.load (B := .standard) (w := w) (x := x₀) (d := rU) (a := rAddr)
    simpa [x₀, hord_u] using h
  let x₁ := x₀.set rU u.val
  have hx₁_c : CtxInv inst x₁ := (hx.set (by decide) _).set (by decide) _
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, hx₂_ee, hx₂_pos, hx₂_u, hx₂_rel, hx₂_rep⟩ :=
    dischargeCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hinv hget hx₁_c
      (by simpa only [x₁, x₀, Data.set_mem] using hrep)
      (by wram_simp [x₁, x₀, hrN]) (by wram_simp [x₁, x₀, hr2N])
      (by wram_simp [x₁, x₀, hrEE]) (by wram_simp [x₁, x₀, hrPos]) (by simp [x₁])
  simp only [x₁, x₀, Data.set_regs_of_ne (by decide : rEps ≠ rU),
    Data.set_regs_of_ne (by decide : rEps ≠ rAddr)] at hx₂_e
  have hstep := refine_step_inv hε hopt₀ st hinv hpos hget
  have hrank_lt := hstep.rank_lt
  have htw_le := hstep.totalWork_le
  have htw_diff := hstep.totalWork_diff
  have hrem_step := hstep.remRel_step
  set res := discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)
  have hst1_eq : refineLoop (scaledNetwork M) ε 1 st = refineNext st res :=
    refineLoop_one_eq (M := scaledNetwork M) (ε := ε) hpos hget
  have htw99 : 99 * (uWork u (initDischarge st) - uWork u res) +
      99 * totalWork (refineLoop (scaledNetwork M) ε 1 st) = 99 * totalWork st := by
    rw [← htw_diff, ← Nat.mul_add, Nat.sub_add_cancel htw_le]
  -- Phase 2: either advance `pos` or shift `u` to the front of `ord` when `didRelabel`.
  cases hdid : res.didRelabel
  · have hx₂_rel0 : x₂.regs rRel = 0 := by
      simpa only [hdid, Bool.false_eq_true, ↓reduceIte] using hx₂_rel
    simp only [hdid, Bool.false_eq_true, ↓reduceIte, refineNext] at hrem_step hst1_eq
    have hf_p1 : Fits w (st.pos + 1) := fits_addr_of_le_2n hw (by omega)
    have hinc := exec_inc_reg hx₂_c rPos hx₂_pos hf_p1
    have hbr := ExecWithin.branch_neg (cond := .eq rRel cOne) (pos := shiftOrderCode)
      (by simp [Cond.holds_eq, hx₂_rel0, hx₂_c.hcOne]) hinc
    refine ⟨x₂.set rPos (st.pos + 1), 99 * (uWork u (initDischarge st) - uWork u res) + 117,
      (h1.seq (h2.seq (hx₂_ex.seq hbr))).mono (by omega), ?_,
      hx₂_c.set (by decide) _, by wram_simp [hx₂_n], by wram_simp [hx₂_2n], by wram_simp [hx₂_e],
      by wram_simp [hx₂_ee],
      by
        rw [hst1_eq]
        wram_simp,
      by
        rw [hst1_eq]
        simpa only [Data.set_mem] using hx₂_rep⟩
    unfold outerPot
    rw [hrem_step]
    omega
  · have hx₂_rel1 : x₂.regs rRel = 1 := by simpa only [hdid, ↓reduceIte] using hx₂_rel
    simp only [hdid, ↓reduceIte, refineNext] at hrem_step hst1_eq
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_rep⟩ :=
      shiftOrderCode_spec inst M hw hctx hlen hpos u hget hx₂_c hx₂_rep hx₂_n hx₂_2n hx₂_pos hx₂_u
    have hbr := ExecWithin.branch_pos (cond := .eq rRel cOne) (neg := ram[ rPos ← rPos + cOne ])
      (by simp [Cond.holds_eq, hx₂_rel1, hx₂_c.hcOne]) hy_ex
    refine ⟨y, 99 * (uWork u (initDischarge st) - uWork u res) + 8 * st.pos + 121,
      (h1.seq (h2.seq (hx₂_ex.seq hbr))).mono (by omega), ?_,
      hy_c, hy_n, hy_2n, hy_e.trans hx₂_e, hy_ee.trans hx₂_ee,
      hst1_eq ▸ hy_pos, hst1_eq ▸ hy_rep⟩
    unfold outerPot
    have hmul : (8 * N + 12) * remRel (refineLoop (scaledNetwork M) ε 1 st) + (8 * N + 12) ≤
        (8 * N + 12) * remRel st := by
      have hmul' := Nat.mul_le_mul_left (8 * N + 12) hrem_step
      rw [Nat.mul_add, mul_one] at hmul'
      exact hmul'
    omega

private theorem refineLoopCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M) :
    ∀ (fuel : ℕ) (st : RefineState (scaledNetwork M)) (x : Data 38),
      RefineInv (scaledNetwork M) ε f₀ π₀ st → refineRank st ≤ fuel →
      CtxInv inst x → RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem →
      x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEpsEnc = Signed.encode (ε : ℤ) →
      x.regs rPos = st.pos →
      ∃ y, ExecWithin w (Code.loop (.lt rPos rN) outerRefineBody) x y (outerPot st + 2) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
        RefineMemRep inst.n N M (refineLoop (scaledNetwork M) ε fuel st).flow
          (refineLoop (scaledNetwork M) ε fuel st).pi
          (refineLoop (scaledNetwork M) ε fuel st).cur
          (refineLoop (scaledNetwork M) ε fuel st).ord y.mem
  | 0, st, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrPos => by
    unfold refineRank at hrank
    have hle := hinv.posLe
    have hsub : N - st.pos ≤ 0 := Nat.le_of_add_left_le hrank
    exact ⟨x, (ExecWithin.loop_exit (by
        simp only [Cond.holds_lt, hrPos, hrN]
        omega)).mono (by omega),
      hx, hrN, hr2N, rfl, hrEE, hrep⟩
  | fuel + 1, st, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrPos => by
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < N
    · have hcond : Cond.Holds (.lt rPos rN) x := by
        simp only [Cond.holds_lt, hrPos, hrN]
        exact hpos
      have hlen := admissibleOrdered_length_eq hinv.ordOk
      have hget : st.ord[st.pos]? = some (st.ord[st.pos]'(hlen.symm ▸ hpos)) :=
        List.getElem?_eq_getElem _
      have hstep := refine_step_inv hε hopt₀ st hinv hpos hget
      have hinv₁ := hstep.inv
      have hrank₁ := hstep.rank_lt
      obtain ⟨x₁, T, hx₁_ex, hpot, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_rep⟩ :=
        outerRefineBody_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hinv hpos hx hrep hrN hr2N
          hrEE hrPos
      obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_rep⟩ :=
        refineLoopCode_spec hw hctx hε hε_le hopt₀ hpi0_bound fuel
          (refineLoop (scaledNetwork M) ε 1 st) x₁ hinv₁ (by omega) hx₁_c hx₁_rep hx₁_n hx₁_2n
          hx₁_ee hx₁_pos
      exact ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono (by omega),
        hy_c, hy_n, hy_2n, hy_e.trans hx₁_e, hy_ee, hy_rep⟩
    · rw [refineLoop_of_not_lt (scaledNetwork M) ε st hpos 1,
        refineLoop_of_not_lt (scaledNetwork M) ε st hpos fuel]
      exact ⟨x, (ExecWithin.loop_exit (by
          simp only [Cond.holds_lt, hrPos, hrN]
          exact hpos)).mono (by omega),
        hx, hrN, hr2N, rfl, hrEE, hrep⟩

private theorem outerPot_initRefineState_le {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    (f₀ : Pseudoflow M) (π₀ : Fin N → ℤ) :
    outerPot (initRefineState M f₀ π₀) ≤ 993 * N * N * N + 531 * N * N + 125 * N := by
  unfold outerPot totalWork refineRank remRel
  simp only [Finset.sum_const_zero, Nat.sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : 3 * (N - 1) ≤ 3 * N := by omega
  have h2 : 3 * (N - 1) * (2 * N + 1) ≤ 3 * N * (2 * N + 1) := Nat.mul_le_mul_right _ h1
  have h3 : N * (3 * (N - 1) * (2 * N + 1) + 2 * N) ≤ 6 * N * N * N + 5 * N * N := by
    calc N * (3 * (N - 1) * (2 * N + 1) + 2 * N)
        ≤ N * (3 * N * (2 * N + 1) + 2 * N) := Nat.mul_le_mul_left N (by omega)
      _ = 6 * N * N * N + 5 * N * N := by ring
  have h4 : 3 * N * (N - 1) ≤ 3 * N * N := Nat.mul_le_mul_left (3 * N) (Nat.sub_le N 1)
  have h5 : 3 * N * (N - 1) * N ≤ 3 * N * N * N := Nat.mul_le_mul_right N h4
  have h6 : (8 * N + 12) * (3 * N * (N - 1)) ≤ 24 * N * N * N + 36 * N * N := by
    calc (8 * N + 12) * (3 * N * (N - 1))
        ≤ (8 * N + 12) * (3 * N * N) := Nat.mul_le_mul_left _ h4
      _ = 24 * N * N * N + 36 * N * N := by ring
  have h7 : 99 * (N * (3 * (N - 1) * (2 * N + 1) + 2 * N)) ≤ 99 * (6 * N * N * N + 5 * N * N) :=
    Nat.mul_le_mul_left 99 h3
  have h8 : 125 * (3 * N * (N - 1) * N + N) ≤ 125 * (3 * N * N * N + N) :=
    Nat.mul_le_mul_left 125 (by omega)
  have h9 : 99 * (6 * N * N * N + 5 * N * N) + 125 * (3 * N * N * N + N) +
      (24 * N * N * N + 36 * N * N) = 993 * N * N * N + 531 * N * N + 125 * N := by ring
  omega

theorem refineCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ))
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w refineCode x y (1800 * N * N * N + 20) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      WorkRep inst.n N M
        ⟨(refineLoop (scaledNetwork M) ε (3 * N * N * N + N + 1)
            (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)).flow.toFun,
         (refineLoop (scaledNetwork M) ε (3 * N * N * N + N + 1)
            (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)).flow.le_cap⟩ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) =
        Signed.encode ((refineLoop (scaledNetwork M) ε (3 * N * N * N + N + 1)
          (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)).pi v)) := by
  have hN_pos := hctx.hN_pos
  have hpi_abs₀ : ∀ z, (π₀ z).natAbs ≤ 6 * N * maxScaledCost M := fun z => by
    have hz := hpi0_bound z
    omega
  -- Phase 1: saturate negative-reduced-cost arcs and reset `rPos := 0`.
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_rep⟩ :=
    saturateCode_spec inst M hw hctx hpi_abs₀ hx hrN hr2N hrep hpi
  have hpos0 := exec_zero_reg w hx₁_c rPos
  -- Phase 2: run the outer relabel-to-front loop from `initRefineState`.
  obtain ⟨hinv₀, hrank₀⟩ :=
    initRefineState_inv (M := scaledNetwork M) (ε := ε) (f₀ := f₀) (π₀ := π₀)
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_rep⟩ :=
    refineLoopCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound (3 * N * N * N + N + 1)
      (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)
      (x₁.set rPos 0) hinv₀ hrank₀ (hx₁_c.set (by decide) _)
      (by simpa only [Data.set_mem] using hx₁_rep) (by wram_simp [hx₁_n]) (by wram_simp [hx₁_2n])
      (by wram_simp [hx₁_ee, hrEE]) (by simp)
  have hpot_bound := outerPot_initRefineState_le (scaledNetwork M) (ofFlow f₀) π₀
  have hN2 : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hN_pos
  have hN1_le : N ≤ N * N * N := (Nat.le_mul_of_pos_right _ hN_pos).trans hN2
  refine ⟨y, (hx₁_ex.seq (hpos0.seq hy_ex)).mono (by linarith only [hpot_bound, hN2, hN1_le]),
    hy_c, hy_n, hy_2n,
    by simpa only [Data.set_regs_of_ne (by decide : rEps ≠ rPos)] using
      hy_e.trans (by wram_simp [hx₁_e]),
    hy_ee, ⟨hy_rep.hcap, hy_rep.hcost, hy_rep.hflow⟩, hy_rep.hpi⟩

end RefineOuter

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
