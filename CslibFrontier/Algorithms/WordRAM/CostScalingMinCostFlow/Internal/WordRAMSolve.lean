/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMPrep
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMRefine
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM cost-scaling loop and full two-phase solver specification

Proves the execution specs for the outer cost-scaling loops and two-phase non-empty solver:
* `initScaleCode_spec`: zeros the potential array and computes
  `initScale M = 2 ^ (maxScaledCost M).size`.
* `costScaleCode_spec`: proves `costScaleCode` executes `costScaleLoop` in
  `O(N³ * (maxScaledCost M).size)` instructions while preserving `WorkRep` and signed potentials.
* `scalingCtx_phase1` and `scalingCtx_phase2`: instantiate `ScalingCtx` for Phase I and Phase II.
* `solveNonZeroCode_spec`: assembles `balCheckCode`, Phase-I preparation/scaling/saturation check,
  and Phase-II compaction/scaling/output serialization, proving the `O(n³ log(n(C + 1) + 2))`
  instruction bound for `0 < inst.n`.

## Implementation notes

* `solveNonZeroOutput` captures the exact serialized word list produced by the two-phase solver
  for `0 < inst.n`; `Solver.lean` proves `inst.answerWords = solveNonZeroOutput inst` directly.
* `pi_abs_bound_step` factors the potential-magnitude step out of `costScaleLoopCode_spec`.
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

/-! ### Initial scale computation and outer `costScaleCode` loop -/

section CostScaleCode

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem pow_loop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) :
    ∀ (d j : ℕ), j + d = (maxScaledCost M).size → ∀ (x : Data 38),
      CtxInv inst x → x.regs rEps = 2 ^ j → x.regs rDelta = maxScaledCost M + 1 →
      ∃ y, ExecWithin w (Code.loop (.lt rEps rDelta) (ram[ rEps ← rEps + rEps ])) x y
          (3 * d + 2) ∧
        CtxInv inst y ∧ y.mem = x.mem ∧
        (∀ r : Fin 38, r ≠ rEps → y.regs r = x.regs r) ∧
        y.regs rEps = 2 ^ (maxScaledCost M).size
  | 0, j, hd, x, hx, hrE, hrD => by
    have hj : j = (maxScaledCost M).size := by omega
    have hlt : maxScaledCost M < 2 ^ j := hj ▸ Nat.lt_size_self (maxScaledCost M)
    exact ⟨x, (ExecWithin.loop_exit (by
        simp only [Cond.holds_lt, hrE, hrD]
        omega)).mono (by omega),
      hx, rfl, fun _ _ => rfl, by rw [hrE, hj]⟩
  | d + 1, j, hd, x, hx, hrE, hrD => by
    have hj_lt : j < (maxScaledCost M).size := by omega
    have h2j_le : 2 ^ j ≤ maxScaledCost M := by
      have hnot : ¬ (maxScaledCost M).size ≤ j := by omega
      have hnot_lt : ¬ maxScaledCost M < 2 ^ j := mt Nat.size_le.mpr hnot
      omega
    have hcond : Cond.Holds (.lt rEps rDelta) x := by
      simp only [Cond.holds_lt, hrE, hrD]
      omega
    have hf_2j1 : Fits w (2 ^ j + 2 ^ j) := by
      have h1 := hctx.hmaxSc_bound
      have h2 : 2 ^ j + 2 ^ j ≤ 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) := by omega
      have h3 : 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) ≤
          2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
        have h0 : 2 * (inst.n + 2) ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) := by nlinarith only []
        have hmul := Nat.mul_le_mul_right (inst.maxAbsCost + 1) h0
        linarith only [hmul]
      exact fits_val_of_cost_bound hw hctx.hn_pos (by omega)
    have hstep : ExecWithin (B := .standard) w (ram[ rEps ← rEps + rEps ]) x
        (x.set rEps (2 ^ (j + 1))) 1 := by
      have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rEps) (i := rEps) (j := rEps)
        (by simpa [BinOp.eval, hrE] using hf_2j1)
      have hpow : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by
        rw [pow_succ]
        omega
      simpa [BinOp.eval, hrE, hpow] using h
    obtain ⟨y, hy_ex, hy_c, hy_mem, hy_r, hy_e⟩ :=
      pow_loop_spec hw hctx d (j + 1) (by omega) (x.set rEps (2 ^ (j + 1)))
        (hx.set (by decide) _) (by simp) (by wram_simp [hrD])
    exact ⟨y, (ExecWithin.loop_iter hcond hstep hy_ex).mono (by omega), hy_c, hy_mem,
      fun r hr => (hy_r r hr).trans (Data.set_regs_of_ne hr _), hy_e⟩

private theorem zeroPiLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : Pseudoflow M} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N) (hrIdx : x.regs rIdx = 0)
    (hrep : WorkRep inst.n N M f₀ x.mem) :
    ∃ x₁, ExecWithin w (Code.loop (.lt rIdx rN) zeroPiBody) x x₁ (5 * N + 2) ∧
      CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
      WorkRep inst.n N M f₀ x₁.mem ∧ ∀ i < N, x₁.mem (piAddr inst.n + i) = 0 := by
  have hN1 := hctx.hN_le
  let PZ (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    WorkRep inst.n N M f₀ s.mem ∧ ∀ i < k, s.mem (piAddr inst.n + i) = 0
  obtain ⟨x₁, hx₁_ex, hx₁_P⟩ := exec_loop_count_zero w zeroPiBody rIdx 3 PZ
    (fun _ _ ⟨_, hn, _⟩ => hn)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsrep, hspi⟩ => by
      wram_exec [zeroPiBody, hsc.hbasePi, hk, hsc.hcZero, hsc.hcOne,
        fits_piAddr_add hw (by omega : k ≤ _), fits_addr_of_le_2n hw (by omega : k + 1 ≤ _)]
      refine ⟨⟨((hsc.set (by decide) _).write_ge
          ((capAddr_le_pi inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
        by wram_simp [hsn], by wram_simp [hs2n],
        hsrep.of_agree_lt_ex hN1 fun a ha => by
          rw [Data.set_mem, Data.write_mem_of_ne (by unfold piAddr; omega), Data.set_mem],
        fun i hi => by
          by_cases hik : i = k
          · subst hik
            rw [Data.set_mem, Data.write_mem_self]
          · rw [Data.set_mem, Data.write_mem_of_ne (by omega), Data.set_mem]
            exact hspi i (by omega)⟩,
        by wram_simp⟩)
    hrIdx ⟨hx, hrN, hr2N, hrep, fun _ h => by omega⟩
  exact ⟨x₁, hx₁_ex.mono (by omega), hx₁_P⟩

private theorem maxScCostBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrIdx : x.regs rIdx = u.val * N + v.val)
    (hcost : ∀ a b : Fin N,
      x.mem (scCostAddr inst.n + (a.val * N + b.val)) =
        Signed.encode ((scaledNetwork M).cost a b)) :
    ∃ y, ExecWithin w maxScCostBody x y 8 ∧ CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = x.regs rN ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rRc = x.regs rRc ∧
      y.regs rDelta = max (x.regs rDelta) ((scaledNetwork M).cost u v).natAbs ∧
      y.regs rIdx = u.val * N + v.val + 1 := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hlt : u.val * N + v.val < N * N := List.mul_add_lt_sq u.isLt v.isLt
  have hcost_m : x.mem (scCostAddr inst.n + (u.val * N + v.val)) =
      Signed.encode ((scaledNetwork M).cost u v) := hcost u v
  have hcost_b : ((scaledNetwork M).cost u v).natAbs ≤ maxScaledCost M :=
    scaledCost_natAbs_le_maxScaledCost M u v
  have hf1 : Fits w (scCostAddr inst.n + (u.val * N + v.val)) := fits_scCostAddr_add hw (by omega)
  have hf2 : Fits w ((scaledNetwork M).cost u v).natAbs :=
    fits_of_le_two_maxScaledCost hw hctx (by omega)
  have hf_k1 : Fits w (u.val * N + v.val + 1) := fits_addr_of_le_sq hw (by omega)
  have hload : ∃ x₁, ExecWithin w maxScCostLoad x x₁ 3 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      x₁.regs rN = x.regs rN ∧ x₁.regs rTwoN = x.regs rTwoN ∧ x₁.regs rRc = x.regs rRc ∧
      x₁.regs rDelta = x.regs rDelta ∧ x₁.regs rIdx = u.val * N + v.val ∧
      x₁.regs rEx = ((scaledNetwork M).cost u v).natAbs := by
    wram_exec [maxScCostLoad, hx.hbaseScCost, hrIdx, hcost_m, hx.hcTwo, Signed.encode_div_two,
      hf1, hf2]
    exact ⟨((hx.set (by decide) _).set (by decide) _).set (by decide) _, rfl,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hrIdx], by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_rc, hx₁_del, hx₁_idx, hx₁_exr⟩ := hload
  have hcmp : ∃ x₂, ExecWithin w maxScCostCmp x₁ x₂ 3 ∧ CtxInv inst x₂ ∧ x₂.mem = x.mem ∧
      x₂.regs rN = x.regs rN ∧ x₂.regs rTwoN = x.regs rTwoN ∧ x₂.regs rRc = x.regs rRc ∧
      x₂.regs rDelta = max (x.regs rDelta) ((scaledNetwork M).cost u v).natAbs ∧
      x₂.regs rIdx = u.val * N + v.val := by
    by_cases hlt_d : x.regs rDelta < ((scaledNetwork M).cost u v).natAbs
    · refine ⟨x₁.set rDelta (x₁.regs rEx),
        (ExecWithin.branch_pos (x := x₁) (cond := .lt rDelta rEx)
          (by
            simp only [Cond.holds_lt, hx₁_del, hx₁_exr]
            exact hlt_d)
          (ExecWithin.copy (d := rDelta) (s := rEx))).mono (by omega),
        hx₁_c.set (by decide) _, hx₁_mem, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
        by wram_simp [hx₁_rc], by simp [hx₁_exr, Nat.max_eq_right hlt_d.le],
        by wram_simp [hx₁_idx]⟩
    · refine ⟨x₁.set rEx (x₁.regs rEx),
        (ExecWithin.branch_neg (x := x₁) (cond := .lt rDelta rEx)
          (by
            simp only [Cond.holds_lt, hx₁_del, hx₁_exr]
            exact hlt_d)
          (ExecWithin.copy (d := rEx) (s := rEx))).mono (by omega),
        hx₁_c.set (by decide) _, hx₁_mem, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
        by wram_simp [hx₁_rc], by wram_simp [hx₁_del, Nat.max_eq_left (not_lt.mp hlt_d)],
        by wram_simp [hx₁_idx]⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, hx₂_del, hx₂_idx⟩ := hcmp
  have hinc := exec_inc_reg hx₂_c rIdx hx₂_idx hf_k1
  exact ⟨x₂.set rIdx (u.val * N + v.val + 1), (hx₁_ex.seq (hx₂_ex.seq hinc)).mono (by omega),
    hx₂_c.set (by decide) _, hx₂_mem, by wram_simp [hx₂_n], by wram_simp [hx₂_2n],
    by wram_simp [hx₂_rc], by wram_simp [hx₂_del], by simp⟩

private theorem initScaleCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : Pseudoflow M} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M f₀ x.mem) :
    ∃ y, ExecWithin w initScaleCode x y
        (10 * N * N + 5 * N + 3 * (maxScaledCost M).size + 14) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = 2 ^ (maxScaledCost M).size ∧
      WorkRep inst.n N M f₀ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) = Signed.encode 0) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  -- Phase 1: zero `pi[0 .. N - 1]`.
  have hidx0 := exec_zero_reg w hx rIdx
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rep, hx₁_pi⟩ :=
    zeroPiLoop_spec inst M hw hctx (x := x.set rIdx 0) (hx.set (by decide) _)
      (by wram_simp [hrN]) (by wram_simp [hr2N]) (by simp)
      (by simpa only [Data.set_mem] using hrep)
  -- Phase 2: scan `scCost` to find `maxScaledCost M`.
  have hf_nn : Fits w (N * N) := fits_addr_of_le_sq hw hsq
  have hmid : ∃ x₂, ExecWithin w initScaleMid x₁ x₂ 3 ∧ CtxInv inst x₂ ∧ x₂.mem = x₁.mem ∧
      x₂.regs rN = N ∧ x₂.regs rTwoN = 2 * N ∧ x₂.regs rRc = N * N ∧ x₂.regs rDelta = 0 ∧
      x₂.regs rIdx = 0 := by
    wram_exec [initScaleMid, hx₁_n, hx₁_c.hcZero, hf_nn]
    exact ⟨((hx₁_c.set (by decide) _).set (by decide) _).set (by decide) _, rfl,
      by wram_simp [hx₁_n], by wram_simp [hx₁_2n], by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, hx₂_del, hx₂_idx⟩ := hmid
  let PM (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x₁.mem ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    s.regs rRc = N * N ∧
    s.regs rDelta =
      (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k).sup
        fun p => ((scaledNetwork M).cost p.fst p.snd).natAbs
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_mem, hx₃_n, hx₃_2n, _, hx₃_del⟩ :=
    exec_loop_count_zero w maxScCostBody rIdx 8 PM (fun _ _ ⟨_, _, _, _, hrc, _⟩ => hrc)
    (fun k s hlt hk ⟨hsc, hsmem, hsn, hs2n, hsrc, hsdel⟩ => by
      let u : Fin N := ⟨k / N, Nat.div_lt_of_lt_mul hlt⟩
      let v : Fin N := ⟨k % N, Nat.mod_lt _ hctx.hN_pos⟩
      have hk_eq : u.val * N + v.val = k := by
        simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k N
      have hfilt : (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k + 1) =
          insert (u, v)
            (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
        exact ⟨fun h => if heq : a.val * N + b.val = k then
            Or.inl (List.fin_mul_add_inj.mp (heq.trans hk_eq.symm)) else Or.inr (by omega),
          by rintro (⟨rfl, rfl⟩ | h) <;> omega⟩
      obtain ⟨s', hs'_ex, hs'_c, hs'_mem, hs'_n, hs'_2n, hs'_rc, hs'_del, hs'_idx⟩ :=
        maxScCostBody_spec inst M hw hctx u v hsc (hk.trans hk_eq.symm)
          (fun a b => hsmem.symm ▸ hx₁_rep.hcost a b)
      refine ⟨s', hs'_ex, ⟨hs'_c, hs'_mem.trans hsmem, hs'_n.trans hsn, hs'_2n.trans hs2n,
        hs'_rc.trans hsrc, ?_⟩, hs'_idx.trans (by rw [hk_eq])⟩
      rw [hfilt, Finset.sup_insert, ← hsdel, max_comm]
      exact hs'_del)
    hx₂_idx ⟨hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, by
      rw [hx₂_del]
      simp⟩
  have hfilt_all :
      (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < N * N) =
        Finset.univ := by
    ext ⟨a, b⟩
    simp [List.mul_add_lt_sq a.isLt b.isLt]
  rw [hfilt_all] at hx₃_del
  -- Phase 3: double `rEps` from `1` until `maxScaledCost M < rEps`.
  have hx₃_del' : x₃.regs rDelta = maxScaledCost M := hx₃_del
  have hf_m1 : Fits w (maxScaledCost M + 1) :=
    fits_of_le_two_maxScaledCost hw hctx (by omega)
  have htail : ∃ x₄, ExecWithin w initScaleTail x₃ x₄ 2 ∧ CtxInv inst x₄ ∧ x₄.mem = x₁.mem ∧
      x₄.regs rN = N ∧ x₄.regs rTwoN = 2 * N ∧ x₄.regs rDelta = maxScaledCost M + 1 ∧
      x₄.regs rEps = 1 := by
    wram_exec [initScaleTail, hx₃_del', hx₃_c.hcOne, hf_m1]
    exact ⟨(hx₃_c.set (by decide) _).set (by decide) _, hx₃_mem, by wram_simp [hx₃_n],
      by wram_simp [hx₃_2n], by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_eps⟩ := htail
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_r, hy_e⟩ :=
    pow_loop_spec inst M hw hctx (maxScaledCost M).size 0 (by omega) x₄ hx₄_c
      (by simpa using hx₄_eps) hx₄_del
  have hymem : y.mem = x₁.mem := hy_mem.trans hx₄_mem
  refine ⟨y, (hidx0.seq (hx₁_ex.seq (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex))))).mono ?_,
    hy_c, (hy_r rN (by decide)).trans hx₄_n, (hy_r rTwoN (by decide)).trans hx₄_2n, hy_e,
    hymem.symm ▸ hx₁_rep, fun v => ?_⟩
  · have h1 : N * N * (8 + 2) = 10 * N * N := by ring
    omega
  · rw [hymem, hx₁_pi v.val v.isLt]
    rfl

private theorem pi_abs_bound_step {N k B : ℕ} {p0 p1 : ℤ}
    (hprev : p0.natAbs + 3 * (N - 1) * (2 ^ (k + 1) - 1) ≤ B)
    (hlo : 0 ≤ p0 - p1) (hhi : p0 - p1 ≤ (3 * (N - 1) : ℕ) * ((2 ^ k : ℕ) : ℤ)) :
    p1.natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤ B := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_sub : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
    rw [pow_succ]
    omega
  have hdiff_abs : (p0 - p1).natAbs ≤ 3 * (N - 1) * 2 ^ k := by
    have h1 : ((p0 - p1).natAbs : ℤ) = p0 - p1 := Int.natAbs_of_nonneg hlo
    have h2 : ((3 * (N - 1) * 2 ^ k : ℕ) : ℤ) = (3 * (N - 1) : ℕ) * ((2 ^ k : ℕ) : ℤ) := by
      push_cast
      ring
    exact Int.ofNat_le.mp (by omega)
  have htri : p1.natAbs ≤ p0.natAbs + (p0 - p1).natAbs := by
    have hsub : p1 = p0 - (p0 - p1) := by ring
    have hle := Int.natAbs_sub_le p0 (p0 - p1)
    rwa [← hsub] at hle
  rw [hpow_sub, Nat.mul_add] at hprev
  omega

private theorem costScaleLoopCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) :
    ∀ (k : ℕ), k ≤ (maxScaledCost M).size →
      ∀ (f₀ : (scaledNetwork M).Flow) (π₀ : Fin N → ℤ),
      IsEpsOptimal (scaledNetwork M) f₀ π₀ ((2 ^ k : ℕ) : ℤ) →
      (∀ z, (π₀ z).natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤ 6 * N * maxScaledCost M) →
      ∀ (x : Data 38),
      CtxInv inst x → x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEps = 2 ^ k →
      WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem →
      (∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) →
      ∃ y, ExecWithin w (Code.loop (.lt cOne rEps) costScaleBody) x y
          (k * (1800 * N * N * N + 26) + 2) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        WorkRep inst.n N M
          ⟨(costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀).fst.toFun,
           (costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀).fst.le_cap⟩ y.mem ∧
        (∀ v : Fin N, y.mem (piAddr inst.n + v.val) =
          Signed.encode ((costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀).snd v))
  | 0, _, f₀, π₀, _, _, x, hx, hrN, hr2N, hrEps, hrep, hpi =>
    ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcOne, hrEps])).mono (by omega),
      hx, hrN, hr2N, hrep, hpi⟩
  | k + 1, hk, f₀, π₀, hopt, hpi_inv, x, hx, hrN, hr2N, hrEps, hrep, hpi => by
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hgt1 : 1 < 2 ^ (k + 1) := by
      rw [pow_succ]
      omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hcond : Cond.Holds (.lt cOne rEps) x := by simp [Cond.holds_lt, hx.hcOne, hrEps, hgt1]
    have h2k_le : 2 ^ k ≤ maxScaledCost M := by
      have hnot : ¬ (maxScaledCost M).size ≤ k := by omega
      have hnot_lt : ¬ maxScaledCost M < 2 ^ k := mt Nat.size_le.mpr hnot
      omega
    have hf_2k : Fits w (2 ^ k) := fits_of_le_two_maxScaledCost hw hctx (by omega)
    have hf_2k2 : Fits w (2 ^ k + 2 ^ k) := fits_of_le_two_maxScaledCost hw hctx (by omega)
    have henc_2k : 2 ^ k + 2 ^ k = Signed.encode ((2 ^ k : ℕ) : ℤ) := by
      unfold Signed.encode
      rw [ite_eq_right (by omega : ¬ (((2 ^ k : ℕ) : ℤ) < 0)), Int.natAbs_natCast]
      omega
    have hpre : ∃ x₁, ExecWithin w (ram[ rEps ← rEps / cTwo; rEpsEnc ← rEps + rEps ]) x x₁ 2 ∧
        CtxInv inst x₁ ∧ x₁.mem = x.mem ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
        x₁.regs rEps = 2 ^ k ∧ x₁.regs rEpsEnc = Signed.encode ((2 ^ k : ℕ) : ℤ) := by
      wram_exec [hrEps, hx.hcTwo, hdiv, hf_2k, hf_2k2]
      exact ⟨(hx.set (by decide) _).set (by decide) _, rfl, by wram_simp [hrN], by wram_simp [hr2N],
        by wram_simp, by wram_simp [henc_2k]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee⟩ := hpre
    have hopt2 : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * ((2 ^ k : ℕ) : ℤ)) := by
      intro a ha
      have h := hopt a ha
      rw [pow_succ'] at h
      push_cast at h
      exact h
    have hpow_sub : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      rw [pow_succ]
      omega
    have hpi0_b : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * 2 ^ k ≤ 6 * N * maxScaledCost M := fun z => by
      have h := hpi_inv z
      rw [hpow_sub, Nat.mul_add] at h
      omega
    obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, _, hx₂_rep, hx₂_pi⟩ :=
      refineCode_spec inst M hw hctx hpow_pos h2k_le hopt2 hpi0_b hx₁_c hx₁_n hx₁_2n hx₁_ee
        (hx₁_mem.symm ▸ hrep) (fun v => hx₁_mem.symm ▸ hpi v)
    obtain ⟨hex1, hopt1, _, _, _, hpi1⟩ := refinePhase_core_bounds hpow_pos hopt2
    let st := refineLoop (scaledNetwork M) (2 ^ k) (3 * N * N * N + N + 1)
      (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)
    let f₁ : (scaledNetwork M).Flow := pseudoflowToFlow st.flow hex1
    have hf₁_opt : IsEpsOptimal (scaledNetwork M) f₁ st.pi ((2 ^ k : ℕ) : ℤ) :=
      fun a ha => hopt1 a ha
    have hpi_inv₁ : ∀ z, (st.pi z).natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤
        6 * N * maxScaledCost M := fun z => by
      obtain ⟨hlo, hhi⟩ := hpi1 z
      exact pi_abs_bound_step (hpi_inv z) hlo hhi
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩ :=
      costScaleLoopCode_spec hw hctx k (by omega) f₁ st.pi hf₁_opt hpi_inv₁ x₂ hx₂_c hx₂_n
        hx₂_2n (hx₂_e.trans hx₁_e) hx₂_rep hx₂_pi
    have hloop_eq : costScaleLoop (scaledNetwork M) (k + 1) (2 ^ (k + 1)) (ofFlow f₀) π₀ =
        costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₁) st.pi := by
      simp only [costScaleLoop, hgt1, ↓reduceIte, hdiv]
      rfl
    refine ⟨y, (ExecWithin.loop_iter hcond (hx₁_ex.seq hx₂_ex) hy_ex).mono ?_,
      hy_c, hy_n, hy_2n, by simpa only [hloop_eq] using hy_rep,
      by simpa only [hloop_eq] using hy_pi⟩
    have hmul : (k + 1) * (1800 * N * N * N + 26) =
        k * (1800 * N * N * N + 26) + (1800 * N * N * N + 26) := Nat.succ_mul k _
    omega

private theorem costScaleCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (f₀ : M.Flow) {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M (ofFlow f₀) x.mem) :
    ∃ y, ExecWithin w costScaleCode x y
        (1900 * N * N * N * (maxScaledCost M).size + 15 * N * N + 10 * N + 20) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      WorkRep inst.n N M
        ⟨(costScaleLoop (scaledNetwork M) (maxScaledCost M).size (initScale M)
            ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)).fst.toFun,
         (costScaleLoop (scaledNetwork M) (maxScaledCost M).size (initScale M)
            ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)).fst.le_cap⟩ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) =
        Signed.encode ((costScaleLoop (scaledNetwork M) (maxScaledCost M).size (initScale M)
          ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)).snd v)) := by
  have hN_pos := hctx.hN_pos
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_rep, hx₁_pi⟩ :=
    initScaleCode_spec inst M hw hctx hx hrN hr2N hrep
  let Msc := scaledNetwork M
  let f₀Sc : Msc.Flow := ⟨f₀.toFun, f₀.le_cap, f₀.balance_eq⟩
  have hpow_le : 2 ^ (maxScaledCost M).size - 1 ≤ 2 * maxScaledCost M :=
    two_pow_size_sub_one_le (maxScaledCost M)
  have hinit_opt := isEpsOptimal_init_zero_pi M f₀Sc
  have hpi_inv0 : ∀ z : Fin N, (0 : ℤ).natAbs + 3 * (N - 1) * (2 ^ (maxScaledCost M).size - 1) ≤
      6 * N * maxScaledCost M := fun _ => by
    simp only [Int.natAbs_zero, zero_add]
    have h1 : 3 * (N - 1) ≤ 3 * N := by omega
    calc 3 * (N - 1) * (2 ^ (maxScaledCost M).size - 1)
        ≤ 3 * N * (2 * maxScaledCost M) := Nat.mul_le_mul h1 hpow_le
      _ = 6 * N * maxScaledCost M := by ring
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩ :=
    costScaleLoopCode_spec inst M hw hctx (maxScaledCost M).size le_rfl f₀Sc (fun _ => 0)
      hinit_opt hpi_inv0 x₁ hx₁_c hx₁_n hx₁_2n hx₁_e hx₁_rep hx₁_pi
  have h1 : 1 ≤ N * N * N := Nat.mul_pos (Nat.mul_pos hctx.hN_pos hctx.hN_pos) hctx.hN_pos
  have h2 : (maxScaledCost M).size * (1800 * N * N * N + 26) + 3 * (maxScaledCost M).size ≤
      1900 * N * N * N * (maxScaledCost M).size := by
    have hcoeff : 1800 * N * N * N + 29 ≤ 1900 * N * N * N := by linarith only [h1]
    calc (maxScaledCost M).size * (1800 * N * N * N + 26) + 3 * (maxScaledCost M).size
        = (maxScaledCost M).size * (1800 * N * N * N + 29) := by ring
      _ ≤ (maxScaledCost M).size * (1900 * N * N * N) := Nat.mul_le_mul_left _ hcoeff
      _ = 1900 * N * N * N * (maxScaledCost M).size := by ring
  have h10 : 10 * N * N ≤ 15 * N * N :=
    Nat.mul_le_mul_right N (Nat.mul_le_mul_right N (by decide))
  exact ⟨y, (hx₁_ex.seq hy_ex).mono (by omega), hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩

end CostScaleCode

/-! ### Phase-I / Phase-II `ScalingCtx` instances and full two-phase non-empty solver -/

section TwoPhaseSolve

private theorem balance_natAbs_le_of_balanceCheck (inst : CostFlowInstance)
    (hbc : balanceCheck inst = true) (v : Fin inst.n) :
    (inst.balance v).natAbs ≤ inst.n * inst.maxCap := by
  have h := (decide_eq_true_eq.mp hbc).2 v
  by_cases hnn : 0 ≤ inst.balance v
  · have h1 := h.1 hnn
    have h2 := sum_fin_natCast_le_mul (fun w => inst.cap v w) inst.maxCap (inst.cap_le_maxCap v)
    have habs : ((inst.balance v).natAbs : ℤ) = inst.balance v := Int.natAbs_of_nonneg hnn
    exact Int.ofNat_le.mp (by omega)
  · have hlt : inst.balance v < 0 := not_le.mp hnn
    have h1 := h.2 hlt
    have h2 := sum_fin_natCast_le_mul (fun u => inst.cap u v) inst.maxCap
      (fun u => inst.cap_le_maxCap u v)
    have habs : ((inst.balance v).natAbs : ℤ) = -inst.balance v :=
      Int.ofNat_natAbs_of_nonpos hlt.le
    exact Int.ofNat_le.mp (by omega)

private theorem scalingCtx_phase1 (inst : CostFlowInstance) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true) :
    ScalingCtx inst (inst.n + 1) (phase1Network inst) := by
  have hmax : maxScaledCost (phase1Network inst) ≤ inst.n + 2 := by
    unfold maxScaledCost
    refine Finset.sup_le fun p _ => ?_
    simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := phase1_cost_le_one inst p.fst p.snd
    calc (inst.n + 1 + 1) * ((phase1Network inst).cost p.fst p.snd).natAbs
        ≤ (inst.n + 2) * 1 := Nat.mul_le_mul_left _ h1
      _ = inst.n + 2 := Nat.mul_one _
  have hcap_le : ∀ u v : Fin (inst.n + 1), (phase1Network inst).cap u v ≤ inst.n * inst.maxCap := by
    intro u v
    unfold phase1Network
    dsimp only
    by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simp only [hu, hv, ↓reduceDIte]
    · exact (inst.cap_le_maxCap ⟨u.val, hu⟩ ⟨v.val, hv⟩).trans (Nat.le_mul_of_pos_left _ hn)
    · split_ifs
      · have hb := balance_natAbs_le_of_balanceCheck inst hbc ⟨u.val, hu⟩
        have htoNat : (-inst.balance ⟨u.val, hu⟩).toNat = (inst.balance ⟨u.val, hu⟩).natAbs := by
          omega
        omega
      · exact Nat.zero_le _
    · split_ifs
      · have hb := balance_natAbs_le_of_balanceCheck inst hbc ⟨v.val, hv⟩
        have htoNat : (inst.balance ⟨v.val, hv⟩).toNat = (inst.balance ⟨v.val, hv⟩).natAbs := by
          omega
        omega
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine ⟨hn, Nat.succ_pos _, le_rfl, ?_, fun k hk => ?_, fun u v => ?_, fun f v => ?_⟩
  · calc maxScaledCost (phase1Network inst) ≤ inst.n + 2 := hmax
      _ = (inst.n + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (inst.n + 2) * (inst.maxAbsCost + 1) := Nat.mul_le_mul_left _ (by omega)
  · have hm : maxScaledCost (phase1Network inst) ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
      hmax.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h1 : k + maxScaledCost (phase1Network inst) ≤
        (6 * (inst.n + 1) + 1) * maxScaledCost (phase1Network inst) := by nlinarith only [hk]
    have h2 : (6 * (inst.n + 1) + 1) * maxScaledCost (phase1Network inst) ≤
        (12 * inst.n + 14) * ((inst.n + 2) * (inst.maxAbsCost + 1)) :=
      Nat.mul_le_mul (by omega) hm
    linarith only [h1, h2]
  · calc (phase1Network inst).cap u v ≤ inst.n * inst.maxCap := hcap_le u v
      _ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := Nat.mul_le_mul_right _ (by nlinarith only [])
  · unfold Pseudoflow.excess
    have hbal0 : (scaledNetwork (phase1Network inst)).balance v = 0 := rfl
    rw [hbal0, zero_add]
    have hin := sum_fin_natCast_le_mul (fun u => f.toFun u v) (inst.n * inst.maxCap)
      fun u => (f.le_cap u v).trans (hcap_le u v)
    have hout := sum_fin_natCast_le_mul (fun w => f.toFun v w) (inst.n * inst.maxCap)
      fun w => (f.le_cap v w).trans (hcap_le v w)
    have hnn1 : (0 : ℤ) ≤ ∑ u : Fin (inst.n + 1), (f.toFun u v : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ ∑ w : Fin (inst.n + 1), (f.toFun v w : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hsq : (inst.n + 1) * (inst.n * inst.maxCap) ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
      have hquad : (inst.n + 1) * inst.n ≤ 2 * (inst.n + 1) ^ 2 := by nlinarith only []
      calc (inst.n + 1) * (inst.n * inst.maxCap) = (inst.n + 1) * inst.n * inst.maxCap := by ring
        _ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := Nat.mul_le_mul_right _ hquad
    have hsub_abs : (∑ u : Fin (inst.n + 1), (f.toFun u v : ℤ) -
        ∑ w : Fin (inst.n + 1), (f.toFun v w : ℤ)).natAbs ≤
        (inst.n + 1) * (inst.n * inst.maxCap) := by omega
    exact hsub_abs.trans hsq

private theorem scalingCtx_phase2 (inst : CostFlowInstance) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true) :
    ScalingCtx inst inst.n inst.toCostNetwork := by
  have hmax : maxScaledCost inst.toCostNetwork ≤ (inst.n + 1) * inst.maxAbsCost := by
    unfold maxScaledCost
    refine Finset.sup_le fun p _ => ?_
    simp only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (inst.cost_natAbs_le_maxAbsCost p.fst p.snd)
  have hm_le : maxScaledCost inst.toCostNetwork ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
    hmax.trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨hn, hn, Nat.le_succ _, hm_le, fun k hk => ?_, fun u v => ?_, fun f v => ?_⟩
  · have h1 : k + maxScaledCost inst.toCostNetwork ≤
        (6 * inst.n + 1) * maxScaledCost inst.toCostNetwork := by nlinarith only [hk]
    have h2 : (6 * inst.n + 1) * maxScaledCost inst.toCostNetwork ≤
        (12 * inst.n + 14) * ((inst.n + 2) * (inst.maxAbsCost + 1)) :=
      Nat.mul_le_mul (by omega) hm_le
    linarith only [h1, h2]
  · exact (inst.cap_le_maxCap u v).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · unfold Pseudoflow.excess
    have hb := balance_natAbs_le_of_balanceCheck inst hbc v
    have hin := sum_fin_natCast_le_mul (fun u => f.toFun u v) inst.maxCap
      fun u => (f.le_cap u v).trans (inst.cap_le_maxCap u v)
    have hout := sum_fin_natCast_le_mul (fun w => f.toFun v w) inst.maxCap
      fun w => (f.le_cap v w).trans (inst.cap_le_maxCap v w)
    have hnn1 : (0 : ℤ) ≤ ∑ u : Fin inst.n, (f.toFun u v : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f.toFun v w : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hbal_eq : (scaledNetwork inst.toCostNetwork).balance v = inst.balance v := rfl
    rw [hbal_eq]
    have habs : (inst.balance v + ∑ u : Fin inst.n, (f.toFun u v : ℤ) -
        ∑ w : Fin inst.n, (f.toFun v w : ℤ)).natAbs ≤ 2 * (inst.n * inst.maxCap) := by
      rcases Int.natAbs_eq (inst.balance v) with h | h <;> omega
    calc (inst.balance v + ∑ u : Fin inst.n, (f.toFun u v : ℤ) -
            ∑ w : Fin inst.n, (f.toFun v w : ℤ)).natAbs
        ≤ 2 * (inst.n * inst.maxCap) := habs
      _ = 2 * inst.n * inst.maxCap := by ring
      _ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := Nat.mul_le_mul_right _ (by nlinarith only [])

private theorem nat_size_le_log_add_one (m : ℕ) : m.size ≤ Nat.log 2 (m + 1) + 1 :=
  Nat.size_le.mpr (lt_of_lt_of_le (Nat.lt_succ_self m)
    (Nat.lt_pow_succ_log_self (by decide) (m + 1)).le)

/-- Output word list produced by the two-phase solver for a positive-size instance `inst`. -/
@[expose] def solveNonZeroOutput (inst : CostFlowInstance) : List ℕ :=
  if balanceCheck inst = true then
    let res₁ := costScaleLoop (scaledNetwork (phase1Network inst))
      (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
      ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)
    if decide (Phase1Saturated inst res₁.fst.toFun) then
      let f₀ := restrictPhase1Pseudoflow inst ⟨res₁.fst.toFun, res₁.fst.le_cap⟩
      let res₂ := costScaleLoop (scaledNetwork inst.toCostNetwork)
        (maxScaledCost inst.toCostNetwork).size (initScale inst.toCostNetwork)
        ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)
      1 :: (((List.finRange inst.n).flatMap fun u =>
              (List.finRange inst.n).map fun v => res₂.fst.toFun u v) ++
            ((List.finRange inst.n).map fun v => Signed.encode (res₂.snd v)))
    else []
  else []

private theorem phase2SolveCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true)
    (hsat : Phase1Saturated inst
      (costScaleLoop (scaledNetwork (phase1Network inst))
        (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst)
      ⟨(costScaleLoop (scaledNetwork (phase1Network inst))
          (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun,
        (costScaleLoop (scaledNetwork (phase1Network inst))
          (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.le_cap⟩ x.mem) :
    ∃ y, ExecWithin w (phase2PrepCode.seq (costScaleCode.seq writeOutCode)) x y
        (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          50 * inst.n * inst.n + 30 * inst.n + 43) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = solveNonZeroOutput inst := by
  let fz1 : (scaledNetwork (phase1Network inst)).Flow := CostNetwork.Flow.zero _ fun _ => rfl
  let res₁ := costScaleLoop (scaledNetwork (phase1Network inst))
    (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
    (ofFlow fz1) (fun _ => 0)
  have hfz_eq : ofFlow fz1 = ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ := rfl
  obtain ⟨x₅, hx₅_ex, hx₅_c, hx₅_n, hx₅_2n, hx₅_rep⟩ := phase2PrepCode_spec inst hw hn hx hrN hrep
  obtain ⟨hex₁, _, _⟩ :=
    costScaleLoop_spec (maxScaledCost (phase1Network inst)).size fz1 (fun _ => 0)
      (isEpsOptimal_init_zero_pi (phase1Network inst) fz1)
  let g₁ : (phase1Network inst).Flow :=
    { toFun := res₁.fst.toFun
      le_cap := res₁.fst.le_cap
      balance_eq := fun v => by
        have hv := hex₁ v
        unfold Pseudoflow.excess at hv
        change (phase1Network inst).balance v +
          ∑ u : Fin (inst.n + 1), (res₁.fst.toFun u v : ℤ) -
          ∑ w : Fin (inst.n + 1), (res₁.fst.toFun v w : ℤ) = 0 at hv
        omega }
  let f₀Flow : inst.toCostNetwork.Flow := restrictPhase1Flow inst g₁ hsat
  have hf₀_eq : ofFlow f₀Flow =
      restrictPhase1Pseudoflow inst ⟨res₁.fst.toFun, res₁.fst.le_cap⟩ := rfl
  obtain ⟨x₆, hx₆_ex, hx₆_c, _, _, hx₆_rep, hx₆_pi⟩ :=
    costScaleCode_spec inst inst.toCostNetwork hw (scalingCtx_phase2 inst hn hbc) f₀Flow hx₅_c
      hx₅_n hx₅_2n (by simpa only [hf₀_eq, res₁, hfz_eq] using hx₅_rep)
  obtain ⟨y, hy_ex, hy_c, hy_out⟩ := writeOutCode_spec inst hw hx₆_c hx₆_rep.hflow hx₆_pi
  have hans : solveNonZeroOutput inst =
      1 :: (((List.finRange inst.n).flatMap fun u =>
              (List.finRange inst.n).map fun v =>
                (costScaleLoop (scaledNetwork inst.toCostNetwork)
                  (maxScaledCost inst.toCostNetwork).size (initScale inst.toCostNetwork)
                  ⟨f₀Flow.toFun, f₀Flow.le_cap⟩ (fun _ => 0)).fst.toFun u v) ++
            ((List.finRange inst.n).map fun v =>
              Signed.encode ((costScaleLoop (scaledNetwork inst.toCostNetwork)
                (maxScaledCost inst.toCostNetwork).size (initScale inst.toCostNetwork)
                ⟨f₀Flow.toFun, f₀Flow.le_cap⟩ (fun _ => 0)).snd v))) := by
    unfold solveNonZeroOutput
    simp only [hbc, ↓reduceIte]
    rw [decide_eq_true (by simpa only [res₁, hfz_eq] using hsat)]
    rfl
  have hm2 : maxScaledCost inst.toCostNetwork ≤ (inst.n + 1) * inst.maxAbsCost :=
    Finset.sup_le fun p _ => by
      simp only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
        Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (inst.cost_natAbs_le_maxAbsCost p.fst p.snd)
  have hK2 : (maxScaledCost inst.toCostNetwork).size ≤
      Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1 :=
    (nat_size_le_log_add_one _).trans
      (Nat.add_le_add_right (Nat.log_mono_right (by nlinarith only [hm2])) 1)
  have hmul2 : 1900 * inst.n * inst.n * inst.n * (maxScaledCost inst.toCostNetwork).size ≤
      1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
    have hn3 : inst.n * inst.n * inst.n ≤ (inst.n + 1) ^ 3 := by
      have hn2 : inst.n * inst.n ≤ (inst.n + 1) ^ 2 := by nlinarith only []
      rw [pow_succ]
      exact Nat.mul_le_mul hn2 (Nat.le_succ _)
    calc 1900 * inst.n * inst.n * inst.n * (maxScaledCost inst.toCostNetwork).size
        = 1900 * (inst.n * inst.n * inst.n) * (maxScaledCost inst.toCostNetwork).size := by ring
      _ ≤ 1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1900 hn3) hK2
  have hquad : 26 * inst.n * inst.n + 15 * inst.n * inst.n + 9 * inst.n * inst.n =
      50 * inst.n * inst.n := by ring
  exact ⟨y, (hx₅_ex.seq (hx₆_ex.seq hy_ex)).mono (by omega), hy_c, hy_out.trans hans.symm⟩

theorem solveNonZeroCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hin : InputFits w inst.encode) (hn : 0 < inst.n)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w solveNonZeroCode x y
        (4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          500 * (inst.n + 1) ^ 3) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = solveNonZeroOutput inst := by
  have hcub_exp : (inst.n + 1) ^ 3 =
      inst.n * (inst.n * inst.n) + 3 * (inst.n * inst.n) + 3 * inst.n + 1 := by ring
  -- Phase 1: run linear-time balance check; exit early if infeasible.
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_rel⟩ := balCheckCode_spec inst hw hin hx
  cases hbc : balanceCheck inst
  · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at hx₁_rel
    obtain ⟨y, hy_ex, hy_c, hy_out⟩ := infeasOutCode_spec inst hx₁_c
    have hbr := ExecWithin.branch_neg (cond := .eq rRel cOne) (pos :=
        phase1PrepCode.seq (costScaleCode.seq (phase1SatCheckCode.seq
          (Code.branch (.eq rRel cOne)
            (phase2PrepCode.seq (costScaleCode.seq writeOutCode)) infeasOutCode))))
      (by simp [Cond.holds_eq, hx₁_rel, hx₁_c.hcOne]) hy_ex
    have hans : solveNonZeroOutput inst = [] := by simp [solveNonZeroOutput, hbc]
    refine ⟨y, (hx₁_ex.seq hbr).mono ?_, hy_c, hy_out.trans hans.symm⟩
    have h10 : 10 * inst.n * inst.n = 10 * (inst.n * inst.n) := by ring
    omega
  · -- Phase 2: prepare and solve the `(n + 1)`-vertex Phase-I auxiliary circulation network.
    simp only [hbc, ↓reduceIte] at hx₁_rel
    have hK1 : (maxScaledCost (phase1Network inst)).size ≤
        Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1 := by
      have hm1 : maxScaledCost (phase1Network inst) ≤ inst.n + 2 := Finset.sup_le fun p _ => by
        simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul_left _ (phase1_cost_le_one inst p.fst p.snd)).trans (by omega)
      exact (nat_size_le_log_add_one _).trans
        (Nat.add_le_add_right (Nat.log_mono_right (by nlinarith only [hm1])) 1)
    obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_rep⟩ := phase1PrepCode_spec inst hw hin hbc hx₁_c
    let fz1 : (phase1Network inst).Flow := CostNetwork.Flow.zero _ fun _ => rfl
    have hfz_eq : ofFlow fz1 = ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ := rfl
    obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, _, hx₃_rep, _⟩ :=
      costScaleCode_spec inst (phase1Network inst) hw (scalingCtx_phase1 inst hn hbc) fz1 hx₂_c
        hx₂_n hx₂_2n hx₂_rep
    obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_rel⟩ :=
      phase1SatCheckCode_spec inst hw hx₃_c hx₃_n hx₃_rep
    set A := (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1)
    have hmul1 : 1900 * (inst.n + 1) * (inst.n + 1) * (inst.n + 1) *
        (maxScaledCost (phase1Network inst)).size ≤ 1900 * A := by
      calc 1900 * (inst.n + 1) * (inst.n + 1) * (inst.n + 1) *
              (maxScaledCost (phase1Network inst)).size
          = 1900 * (inst.n + 1) ^ 3 * (maxScaledCost (phase1Network inst)).size := by ring
        _ ≤ 1900 * (inst.n + 1) ^ 3 *
              (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) :=
            Nat.mul_le_mul_left _ hK1
        _ = 1900 * A := by
            dsimp only [A]
            ring
    have hmul2 : 1900 * (inst.n + 1) ^ 3 *
        (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) = 1900 * A := by
      dsimp only [A]
      ring
    have h4k : 4000 * (inst.n + 1) ^ 3 *
        (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) = 4000 * A := by
      dsimp only [A]
      ring
    have hrem_le : (10 * inst.n * inst.n + 24 * inst.n + 12) +
        (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) +
        (15 * (inst.n + 1) * (inst.n + 1) + 10 * (inst.n + 1) + 20) +
        (24 * inst.n + 6) + (50 * inst.n * inst.n + 30 * inst.n + 43) + 10 ≤
        500 * (inst.n + 1) ^ 3 := by
      have hlin : (10 * inst.n * inst.n + 24 * inst.n + 12) +
          (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) +
          (15 * (inst.n + 1) * (inst.n + 1) + 10 * (inst.n + 1) + 20) +
          (24 * inst.n + 6) + (50 * inst.n * inst.n + 30 * inst.n + 43) + 10 =
          100 * (inst.n * inst.n) + 198 * inst.n + 191 := by ring
      rw [hlin, hcub_exp]
      omega
    -- Phase 3: branch on Phase-I artificial-arc saturation (`Phase1Saturated`).
    set allSat : Prop := Phase1Saturated inst
      (costScaleLoop (scaledNetwork (phase1Network inst))
        (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun
    change x₄.regs rRel = if allSat then 1 else 0 at hx₄_rel
    have hbr2_spec : ∃ y, ExecWithin w
          (Code.branch (.eq rRel cOne) (phase2PrepCode.seq (costScaleCode.seq writeOutCode))
            infeasOutCode) x₄ y
          (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
            50 * inst.n * inst.n + 30 * inst.n + 45) ∧
        CtxInv inst y ∧ outputList y.mem (y.regs outBase) = solveNonZeroOutput inst := by
      by_cases hsat : allSat
      · rw [ite_eq_left hsat] at hx₄_rel
        obtain ⟨y, hy_ex, hy_c, hy_out⟩ :=
          phase2SolveCode_spec inst hw hn hbc hsat hx₄_c hx₄_n (hx₄_mem.symm ▸ hx₃_rep)
        exact ⟨y, (ExecWithin.branch_pos (by simp [Cond.holds_eq, hx₄_rel, hx₄_c.hcOne])
          hy_ex).mono (by omega), hy_c, hy_out⟩
      · rw [ite_eq_right hsat] at hx₄_rel
        obtain ⟨y, hy_ex, hy_c, hy_out⟩ := infeasOutCode_spec inst hx₄_c
        have hans : solveNonZeroOutput inst = [] := by
          unfold solveNonZeroOutput
          simp only [hbc, ↓reduceIte]
          rw [decide_eq_false hsat]
          rfl
        exact ⟨y, (ExecWithin.branch_neg (by simp [Cond.holds_eq, hx₄_rel, hx₄_c.hcOne])
          hy_ex).mono (by omega), hy_c, hy_out.trans hans.symm⟩
    obtain ⟨y, hbr2, hy_c, hy_out⟩ := hbr2_spec
    have hbr1 := ExecWithin.branch_pos (cond := .eq rRel cOne) (neg := infeasOutCode)
      (by simp [Cond.holds_eq, hx₁_rel, hx₁_c.hcOne])
      (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hbr2)))
    exact ⟨y, (hx₁_ex.seq hbr1).mono (by omega), hy_c, hy_out⟩

end TwoPhaseSolve

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
