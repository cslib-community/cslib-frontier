/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMCode
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM balance check, Phase-I/II workspace preparation, and output serialization

Proves execution specifications for the front-end and back-end Word-RAM subroutines:
* `balCheckCode_spec`: verifies `balanceCheck inst` in `O(n²)` instructions by summing row and
  column capacities and comparing total positive/negative demand.
* `phase1PrepCode_spec` and `phase1SatCheckCode_spec`: initialize the `(n + 1) × (n + 1)` Phase-I
  auxiliary network in workspace memory and check `Phase1Saturated` after Phase-I cost scaling.
* `phase2PrepCode_spec`: compacts a Phase-I feasible flow into the `n × n` Phase-II workspace and
  writes `(n + 1)`-scaled integer costs.
* `writeOutCode_spec`: serializes the final optimal flow matrix and potential vector to `outBase`.

## Implementation notes

* `phase1SatCheckCode_spec` and `phase2PrepCode_spec` are phrased directly in terms of
  `Phase1Saturated` and `restrictPhase1Pseudoflow` from `Internal.Scaling`.
* `writeOutCode_spec` factors the two output copy loops into `copyFlowOutLoop_spec` and
  `copyPiOutLoop_spec`.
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

/-! ### Balance check (`balCheckCode`) -/

section BalanceCheck

variable (inst : CostFlowInstance) {w : ℕ}

private theorem capSumLoop_spec (hw : Fits w inst.wordBound)
    (u : Fin inst.n) (body : Code .standard 38) (entry : Fin inst.n → ℕ)
    (hcap_le : ∀ v : Fin inst.n, entry v ≤ inst.maxCap)
    (hbody : ∀ (t : Data 38) (v : Fin inst.n),
      CtxInv inst t → t.regs rU = u.val → t.regs rV = v.val →
      Fits w (t.regs rPos + entry v) → Fits w (v.val + 1) →
      ∃ t', ExecWithin w body t t' 6 ∧ CtxInv inst t' ∧ t'.mem = t.mem ∧
        t'.regs rU = u.val ∧ t'.regs rRel = t.regs rRel ∧ t'.regs rDelta = t.regs rDelta ∧
        t'.regs rRc = t.regs rRc ∧ t'.regs rEx = t.regs rEx ∧
        t'.regs rPos = t.regs rPos + entry v ∧ t'.regs rV = v.val + 1)
    {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) body) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rRc = x.regs rRc ∧ y.regs rEx = x.regs rEx ∧
      y.regs rPos = ∑ v : Fin inst.n, entry v := by
  let P (j : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.mem = x.mem ∧ t.regs rU = u.val ∧ t.regs rRel = x.regs rRel ∧
    t.regs rDelta = x.regs rDelta ∧ t.regs rRc = x.regs rRc ∧ t.regs rEx = x.regs rEx ∧
    t.regs rPos = ∑ v ∈ Finset.univ.filter (fun v : Fin inst.n => v.val < j), entry v
  obtain ⟨y, hy_ex, hyc, hymem, hyu, hyrel, hydel, hyrc, hyex, hypos⟩ :=
    exec_loop_count_zero w body rV 6 P (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun j t hjlt hj ⟨htc, htmem, htu, htrel, htdel, htrc, htex, htpos⟩ => by
      let v : Fin inst.n := ⟨j, hjlt⟩
      have hnv : v ∉ Finset.univ.filter (fun y : Fin inst.n => y.val < j) := by simp [v]
      have hsum_le : t.regs rPos + entry v ≤ inst.n * inst.maxCap := by
        rw [htpos]
        exact fin_filter_insert_sum_le entry inst.maxCap hcap_le hjlt
      obtain ⟨t', ht'ex, ht'c, ht'm, ht'u, ht'rel, ht'del, ht'rc, ht'exr, ht'pos, ht'v⟩ :=
        hbody t v htc htu hj (fits_val_of_ex_bound hw (by nlinarith only [hsum_le]))
          (fits_addr_of_le_2n hw (by omega))
      refine ⟨t', ht'ex, ⟨ht'c, ht'm.trans htmem, ht'u, ht'rel.trans htrel, ht'del.trans htdel,
        ht'rc.trans htrc, ht'exr.trans htex, ?_⟩, ht'v⟩
      rw [ht'pos, Finset.filter_fin_lt_succ hjlt, Finset.sum_insert hnv, htpos]
      omega)
    hv ⟨hx, rfl, hu, rfl, rfl, rfl, rfl, by simp [hpos]⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hymem, hyu, hyrel, hydel, hyrc, hyex, ?_⟩
  rw [hypos]
  congr 1
  exact Finset.filter_true_of_mem fun v _ => v.isLt

private theorem rowCapLoop_spec (hw : Fits w inst.wordBound)
    (u : Fin inst.n) {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) rowCapBody) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rRc = x.regs rRc ∧ y.regs rEx = x.regs rEx ∧
      y.regs rPos = ∑ v : Fin inst.n, inst.cap u v :=
  capSumLoop_spec inst hw u rowCapBody (inst.cap u) (inst.cap_le_maxCap u)
    (fun t v htc htu htv hf_pos hf_j1 => by
      have _ := fits_addr hw le_rfl
      wram_exec [rowCapBody, htv, htc.hrNOrig, htu, htc.hcTwo, htc.mem_cap u v, htc.hcOne,
        hf_pos, hf_j1]
      exact ⟨(((((htc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _, rfl, by wram_simp [htu],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
    hx hu hpos hv

private theorem colCapLoop_spec (hw : Fits w inst.wordBound)
    (u : Fin inst.n) {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) colCapBody) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rRc = x.regs rRc ∧ y.regs rEx = x.regs rEx ∧
      y.regs rPos = ∑ v : Fin inst.n, inst.cap v u :=
  capSumLoop_spec inst hw u colCapBody (fun v => inst.cap v u) (fun v => inst.cap_le_maxCap v u)
    (fun t v htc htu htv hf_pos hf_j1 => by
      have _ := fits_addr hw le_rfl
      wram_exec [colCapBody, htv, htc.hrNOrig, htu, htc.hcTwo, htc.mem_cap v u, htc.hcOne,
        hf_pos, hf_j1]
      exact ⟨(((((htc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _, rfl, by wram_simp [htu],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
    hx hu hpos hv

private abbrev balOkVertex (u : Fin inst.n) : Prop :=
  (0 ≤ inst.balance u → inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap u v : ℤ)) ∧
  (inst.balance u < 0 → -inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap v u : ℤ))

private def posBalPart (u : Fin inst.n) : ℕ :=
  if 0 ≤ inst.balance u ∧ inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap u v : ℤ)
  then (inst.balance u).natAbs else 0

private def negBalPart (u : Fin inst.n) : ℕ :=
  if inst.balance u < 0 ∧ -inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap v u : ℤ)
  then (inst.balance u).natAbs else 0

private theorem posBalPart_le (z : Fin inst.n) : posBalPart inst z ≤ inst.n * inst.maxCap := by
  unfold posBalPart
  split_ifs with h
  · have hle : ((inst.balance z).natAbs : ℤ) ≤ ∑ v : Fin inst.n, (inst.cap z v : ℤ) := by
      have hnat := Int.natAbs_of_nonneg h.1
      omega
    exact Nat.cast_le (α := ℤ).mp
      (hle.trans (sum_fin_natCast_le_mul (inst.cap z) inst.maxCap (inst.cap_le_maxCap z)))
  · exact Nat.zero_le _

private theorem negBalPart_le (z : Fin inst.n) : negBalPart inst z ≤ inst.n * inst.maxCap := by
  unfold negBalPart
  split_ifs with h
  · have hle : ((inst.balance z).natAbs : ℤ) ≤ ∑ v : Fin inst.n, (inst.cap v z : ℤ) := by
      have hnat := Int.ofNat_natAbs_of_nonpos h.1.le
      omega
    exact Nat.cast_le (α := ℤ).mp (hle.trans
      (sum_fin_natCast_le_mul (fun v => inst.cap v z) inst.maxCap fun v => inst.cap_le_maxCap v z))
  · exact Nat.zero_le _

private theorem balCheckBranch_tail_spec (hw : Fits w inst.wordBound) {k : ℕ} (hlt : k < inst.n)
    {capCode : Code .standard 38} {s₁ : Data 38} {rAcc rOth : Fin 38} {capSum : ℕ}
    {accPart othPart : Fin inst.n → ℕ}
    (hloop : ∃ t₁, ExecWithin w capCode s₁ t₁ (8 * inst.n + 2) ∧ CtxInv inst t₁ ∧
      t₁.mem = s₁.mem ∧ t₁.regs rU = k ∧ t₁.regs rRel = s₁.regs rRel ∧
      t₁.regs rAcc = s₁.regs rAcc ∧ t₁.regs rOth = s₁.regs rOth ∧
      t₁.regs rEx = s₁.regs rEx ∧ t₁.regs rPos = capSum)
    (hs₁_rel : s₁.regs rRel = if ∀ z : Fin inst.n, z.val < k → balOkVertex inst z then 1 else 0)
    (hs₁_acc : s₁.regs rAcc =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), accPart z)
    (hs₁_oth : s₁.regs rOth =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), othPart z)
    (hs₁_exr : s₁.regs rEx = (inst.balance ⟨k, hlt⟩).natAbs)
    (hsum_le : s₁.regs rAcc + accPart ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap)
    (hoth_zero : othPart ⟨k, hlt⟩ = 0)
    (hok_iff : balOkVertex inst ⟨k, hlt⟩ ↔ (inst.balance ⟨k, hlt⟩).natAbs ≤ capSum)
    (hacc_eq : accPart ⟨k, hlt⟩ =
      if (inst.balance ⟨k, hlt⟩).natAbs ≤ capSum then (inst.balance ⟨k, hlt⟩).natAbs else 0)
    (hne_acc : rAcc ≠ rOth := by decide) (hrAcc_hi : 23 ≤ rAcc.val := by decide)
    (hrAcc_u : rU ≠ rAcc := by decide) (hrAcc_rel : rRel ≠ rAcc := by decide)
    (hrOth_rel : rRel ≠ rOth := by decide) :
    ∃ s₂, ExecWithin (B := .standard) w
        (Code.seq capCode
          (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rAcc ← rAcc + rEx ])))
        s₁ s₂ (8 * inst.n + 5) ∧
      CtxInv inst s₂ ∧ s₂.mem = s₁.mem ∧ s₂.regs rU = k ∧
      s₂.regs rRel = (if ∀ z : Fin inst.n, z.val < k + 1 → balOkVertex inst z then 1 else 0) ∧
      s₂.regs rAcc =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), accPart z ∧
      s₂.regs rOth =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), othPart z := by
  obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_mem, ht₁_u, ht₁_rel', ht₁_acc, ht₁_oth, ht₁_exr', ht₁_pos⟩ := hloop
  have ht₁_rel := ht₁_rel'.trans hs₁_rel
  have ht₁_exr := ht₁_exr'.trans hs₁_exr
  let u : Fin inst.n := ⟨k, hlt⟩
  have hfilt_succ := Finset.filter_fin_lt_succ hlt
  have hu_not_filt : u ∉ Finset.univ.filter (fun z : Fin inst.n => z.val < k) := by simp [u]
  by_cases hlt_cap : capSum < (inst.balance u).natAbs
  · have hbr_t : ExecWithin (B := .standard) w
        (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rAcc ← rAcc + rEx ]))
        t₁ (t₁.set rRel 0) 2 :=
      ExecWithin.branch_pos (by
        simp only [Cond.holds_lt, ht₁_pos, ht₁_exr]
        exact hlt_cap)
        (by ram_eval [ht₁_c.hcZero])
    have hnot_le : ¬ (inst.balance u).natAbs ≤ capSum := not_le.mpr hlt_cap
    refine ⟨t₁.set rRel 0, (ht₁_ex.seq hbr_t).mono (by omega),
      ht₁_c.set (by decide) _, ht₁_mem, by wram_simp [ht₁_u],
      by rw [Data.set_regs_self,
           ite_eq_right (fun hall => hnot_le (hok_iff.mp (hall u (by simp [u]))))],
      by rw [Data.set_regs_of_ne hrAcc_rel.symm, ht₁_acc, hs₁_acc, hfilt_succ,
           Finset.sum_insert hu_not_filt, hacc_eq, ite_eq_right hnot_le, zero_add],
      by rw [Data.set_regs_of_ne hrOth_rel.symm, ht₁_oth, hs₁_oth, hfilt_succ,
           Finset.sum_insert hu_not_filt, hoth_zero, zero_add]⟩
  · have hle_cap : (inst.balance u).natAbs ≤ capSum := not_lt.mp hlt_cap
    have hacc_u : accPart u = (inst.balance u).natAbs := by rw [hacc_eq, ite_eq_left hle_cap]
    have hf_add : Fits w (s₁.regs rAcc + (inst.balance u).natAbs) :=
      fits_val_of_ex_bound hw (by
        rw [← hacc_u]
        nlinarith only [hsum_le])
    have hadd_ex : ExecWithin (B := .standard) w (ram[ rAcc ← rAcc + rEx ]) t₁
        (t₁.set rAcc (s₁.regs rAcc + (inst.balance u).natAbs)) 1 := by
      have h := ExecWithin.bin (w := w) (x := t₁) (f := .add) (d := rAcc) (i := rAcc) (j := rEx)
        (by simpa [BinOp.eval, ht₁_acc, ht₁_exr] using hf_add)
      simpa [BinOp.eval, ht₁_acc, ht₁_exr] using h
    refine ⟨t₁.set rAcc (s₁.regs rAcc + (inst.balance u).natAbs),
      (ht₁_ex.seq (ExecWithin.branch_neg
        (by
          simp only [Cond.holds_lt, ht₁_pos, ht₁_exr]
          exact hlt_cap) hadd_ex)).mono (by omega),
      ht₁_c.set (Or.inr hrAcc_hi) _, ht₁_mem, by rw [Data.set_regs_of_ne hrAcc_u, ht₁_u],
      by rw [Data.set_regs_of_ne hrAcc_rel, ht₁_rel]
         simp only [forall_fin_lt_succ_iff hlt (hok_iff.mpr hle_cap)],
      by rw [Data.set_regs_self, hs₁_acc, hfilt_succ, Finset.sum_insert hu_not_filt, hacc_u,
           Nat.add_comm],
      by rw [Data.set_regs_of_ne hne_acc.symm, ht₁_oth, hs₁_oth, hfilt_succ,
           Finset.sum_insert hu_not_filt, hoth_zero, zero_add]⟩

private theorem balCheckBranch_arm_spec (hw : Fits w inst.wordBound) {k : ℕ} (hlt : k < inst.n)
    {s₁ : Data 38} (hs₁_ctx : CtxInv inst s₁) (hs₁_u : s₁.regs rU = k)
    (hs₁_rel : s₁.regs rRel = if ∀ z : Fin inst.n, z.val < k → balOkVertex inst z then 1 else 0)
    (hs₁_del : s₁.regs rDelta =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), posBalPart inst z)
    (hs₁_rc : s₁.regs rRc =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), negBalPart inst z)
    (hs₁_exr : s₁.regs rEx = (inst.balance ⟨k, hlt⟩).natAbs)
    (hs₁_cur : s₁.regs rCur = if inst.balance ⟨k, hlt⟩ < 0 then 1 else 0)
    (hs₁_pos : s₁.regs rPos = 0) (hs₁_v : s₁.regs rV = 0)
    (hsum_pos_le : s₁.regs rDelta + posBalPart inst ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap)
    (hsum_neg_le : s₁.regs rRc + negBalPart inst ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap) :
    ∃ s₂, ExecWithin w balCheckBranch s₁ s₂ (10 * inst.n + 10) ∧
      CtxInv inst s₂ ∧ s₂.mem = s₁.mem ∧ s₂.regs rU = k ∧
      s₂.regs rRel = (if ∀ z : Fin inst.n, z.val < k + 1 → balOkVertex inst z then 1 else 0) ∧
      s₂.regs rDelta =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), posBalPart inst z ∧
      s₂.regs rRc =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), negBalPart inst z := by
  by_cases hneg : inst.balance ⟨k, hlt⟩ < 0
  · have hcap : -inst.balance ⟨k, hlt⟩ ≤ ∑ w : Fin inst.n, (inst.cap w ⟨k, hlt⟩ : ℤ) ↔
        (inst.balance ⟨k, hlt⟩).natAbs ≤ ∑ w : Fin inst.n, inst.cap w ⟨k, hlt⟩ := by
      have hnat := Int.ofNat_natAbs_of_nonpos hneg.le
      rw [← Nat.cast_sum]
      omega
    obtain ⟨s₂, h1, h2, h3, h4, h5, h6, h7⟩ := balCheckBranch_tail_spec inst hw hlt
      (by obtain ⟨t, a, b, c, d, e, f, g, h, i⟩ :=
            colCapLoop_spec inst hw ⟨k, hlt⟩ hs₁_ctx hs₁_u hs₁_pos hs₁_v
          exact ⟨t, a, b, c, d, e, g, f, h, i⟩)
      hs₁_rel hs₁_rc hs₁_del hs₁_exr hsum_neg_le
      (ite_eq_right fun h => by omega)
      ⟨fun h => hcap.mp (h.2 hneg), fun h => ⟨fun _ => by omega, fun _ => hcap.mpr h⟩⟩
      (by simp only [negBalPart, hneg, true_and, hcap])
    exact ⟨s₂, (ExecWithin.branch_neg
      (by simp [Cond.holds_eq, hs₁_cur, hneg, hs₁_ctx.hcZero]) h1).mono (by omega),
      h2, h3, h4, h5, h7, h6⟩
  · have hnonneg : 0 ≤ inst.balance ⟨k, hlt⟩ := not_lt.mp hneg
    have hcap : inst.balance ⟨k, hlt⟩ ≤ ∑ w : Fin inst.n, (inst.cap ⟨k, hlt⟩ w : ℤ) ↔
        (inst.balance ⟨k, hlt⟩).natAbs ≤ ∑ w : Fin inst.n, inst.cap ⟨k, hlt⟩ w := by
      have hnat := Int.natAbs_of_nonneg hnonneg
      rw [← Nat.cast_sum]
      omega
    obtain ⟨s₂, h1, h2, h3, h4, h5, h6, h7⟩ := balCheckBranch_tail_spec inst hw hlt
      (rowCapLoop_spec inst hw ⟨k, hlt⟩ hs₁_ctx hs₁_u hs₁_pos hs₁_v)
      hs₁_rel hs₁_del hs₁_rc hs₁_exr hsum_pos_le
      (ite_eq_right fun h => by omega)
      ⟨fun h => hcap.mp (h.1 hnonneg), fun h => ⟨fun _ => hcap.mpr h, fun _ => by omega⟩⟩
      (by simp only [posBalPart, hnonneg, true_and, hcap])
    exact ⟨s₂, (ExecWithin.branch_pos
      (by simp [Cond.holds_eq, hs₁_cur, hneg, hs₁_ctx.hcZero]) h1).mono (by omega),
      h2, h3, h4, h5, h6, h7⟩

private theorem balCheckBody_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {s : Data 38} (hsc : CtxInv inst s) {k : ℕ} (hk : s.regs rU = k) (hlt : k < inst.n)
    (hsrel : s.regs rRel = if ∀ u : Fin inst.n, u.val < k → balOkVertex inst u then 1 else 0)
    (hsdel : s.regs rDelta =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), posBalPart inst u)
    (hsrc : s.regs rRc =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), negBalPart inst u) :
    ∃ s', ExecWithin w balCheckBody s s' (10 * inst.n + 20) ∧
      CtxInv inst s' ∧ s'.mem = s.mem ∧ s'.regs rU = k + 1 ∧
      s'.regs rRel = (if ∀ u : Fin inst.n, u.val < k + 1 → balOkVertex inst u then 1 else 0) ∧
      s'.regs rDelta =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k + 1), posBalPart inst u ∧
      s'.regs rRc =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k + 1), negBalPart inst u := by
  let u : Fin inst.n := ⟨k, hlt⟩
  have hbal_mem : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance u) := hsc.mem_bal u
  obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin u
  have hf_k1 : Fits w (k + 1) := fits_addr_of_le_2n hw (by omega)
  -- Decode `balance u` into magnitude `rEx` and sign bit `rCur`.
  have hpre : ∃ s₁, ExecWithin w balCheckPre s s₁ 6 ∧
      CtxInv inst s₁ ∧ s₁.mem = s.mem ∧ s₁.regs rU = k ∧
      s₁.regs rRel = s.regs rRel ∧ s₁.regs rDelta = s.regs rDelta ∧ s₁.regs rRc = s.regs rRc ∧
      s₁.regs rEx = (inst.balance u).natAbs ∧
      s₁.regs rCur = (if inst.balance u < 0 then 1 else 0) ∧
      s₁.regs rPos = 0 ∧ s₁.regs rV = 0 := by
    wram_exec [balCheckPre, hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero,
      Signed.encode_div_two, Signed.encode_mod_two, hf_ibk, hf_mag, hf_sgn]
    exact ⟨(((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _).set (by decide) _).set (by decide) _,
      rfl, by wram_simp [hk], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨s₁, hs₁_ex, hs₁_ctx, hs₁_mem, hs₁_u, hs₁_rel, hs₁_del, hs₁_rc, hs₁_exr, hs₁_cur,
    hs₁_pos, hs₁_v⟩ := hpre
  have hsum_pos_le : s₁.regs rDelta + posBalPart inst u ≤ inst.n * inst.n * inst.maxCap := by
    rw [hs₁_del, hsdel, Nat.mul_assoc]
    exact fin_filter_insert_sum_le (posBalPart inst) (inst.n * inst.maxCap) (posBalPart_le inst) hlt
  have hsum_neg_le : s₁.regs rRc + negBalPart inst u ≤ inst.n * inst.n * inst.maxCap := by
    rw [hs₁_rc, hsrc, Nat.mul_assoc]
    exact fin_filter_insert_sum_le (negBalPart inst) (inst.n * inst.maxCap) (negBalPart_le inst) hlt
  obtain ⟨s₂, hs₂_ex, hs₂_c, hs₂_mem, hs₂_u, hs₂_rel, hs₂_del, hs₂_rc⟩ :=
    balCheckBranch_arm_spec inst hw hlt hs₁_ctx hs₁_u (hs₁_rel.trans hsrel)
      (hs₁_del.trans hsdel) (hs₁_rc.trans hsrc) hs₁_exr hs₁_cur hs₁_pos hs₁_v
      hsum_pos_le hsum_neg_le
  have hs₂_mem' : s₂.mem = s.mem := hs₂_mem.trans hs₁_mem
  have hinc := exec_inc_reg hs₂_c rU hs₂_u hf_k1
  exact ⟨s₂.set rU (k + 1), (hs₁_ex.seq (hs₂_ex.seq hinc)).mono (by omega),
    hs₂_c.set (by decide) _, hs₂_mem', by wram_simp, by wram_simp [hs₂_rel],
    by wram_simp [hs₂_del], by wram_simp [hs₂_rc]⟩

private theorem sum_posBalPart_eq_negBalPart_iff (hall : ∀ u : Fin inst.n, balOkVertex inst u) :
    (∑ u : Fin inst.n, posBalPart inst u) = (∑ u : Fin inst.n, negBalPart inst u) ↔
      (∑ u : Fin inst.n, inst.balance u) = 0 := by
  have hdiff : ((∑ u : Fin inst.n, posBalPart inst u : ℕ) : ℤ) -
      ((∑ u : Fin inst.n, negBalPart inst u : ℕ) : ℤ) = ∑ u : Fin inst.n, inst.balance u := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨h1, h2⟩ := hall u
    unfold posBalPart negBalPart
    split_ifs <;> omega
  refine ⟨fun heq => ?_, fun h0 => Nat.cast_injective (R := ℤ) (by omega)⟩
  rw [heq, sub_self] at hdiff
  exact hdiff.symm

theorem balCheckCode_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w balCheckCode x y (10 * inst.n * inst.n + 24 * inst.n + 12) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rRel = (if balanceCheck inst = true then 1 else 0) := by
  let BInv (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧
    s.regs rRel = (if ∀ u : Fin inst.n, u.val < k → balOkVertex inst u then 1 else 0) ∧
    s.regs rDelta = ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), posBalPart inst u ∧
    s.regs rRc = ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), negBalPart inst u
  -- Phase 1: initialize flag `rRel := 1`, accumulators `rDelta := rRc := 0`, cursor `rU := 0`.
  have hinit : ∃ x₁, ExecWithin w balCheckInit x x₁ 4 ∧ BInv 0 x₁ ∧ x₁.regs rU = 0 := by
    wram_exec [balCheckInit, hx.hcOne, hx.hcZero]
    refine ⟨⟨(((hx.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _,
      rfl, by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self]⟩, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_B, hx₁_u⟩ := hinit
  -- Phase 2: scan every vertex `u < inst.n` and check its incident capacity bound.
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_rel, hx₂_del, hx₂_rc⟩ :=
    exec_loop_count_zero w balCheckBody rU (10 * inst.n + 20) BInv
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsmem, hsrel, hsdel, hsrc⟩ => by
      obtain ⟨s', hs'_ex, hs'_c, hs'_mem, hs'_u, hs'_rel, hs'_del, hs'_rc⟩ :=
        balCheckBody_spec inst hw hin hsc hk hlt hsrel hsdel hsrc
      exact ⟨s', hs'_ex, ⟨hs'_c, hs'_mem.trans hsmem, hs'_rel, hs'_del, hs'_rc⟩, hs'_u⟩)
    hx₁_u hx₁_B
  have hfilt_univ : Finset.univ.filter (fun u : Fin inst.n => u.val < inst.n) = Finset.univ :=
    Finset.filter_true_of_mem fun u _ => u.isLt
  rw [hfilt_univ] at hx₂_del hx₂_rc
  have hrel_iff : (∀ u : Fin inst.n, u.val < inst.n → balOkVertex inst u) ↔
      ∀ u : Fin inst.n, balOkVertex inst u := ⟨fun h u => h u u.isLt, fun h u _ => h u⟩
  -- Phase 3: compare total positive and negative balance sums.
  have hfin : ∃ y, ExecWithin w balCheckFin x₂ y 3 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rRel = if balanceCheck inst = true then 1 else 0 := by
    by_cases hdeq : x₂.regs rDelta = x₂.regs rRc
    · refine ⟨x₂.set rRel (x₂.regs rRel),
        (ExecWithin.branch_pos (by simp [Cond.holds_eq, hdeq])
          (ExecWithin.copy (d := rRel) (s := rRel))).mono (by omega),
        hx₂_c.set (by decide) _, hx₂_mem, ?_⟩
      rw [Data.set_regs_self, hx₂_rel]
      by_cases hall : ∀ u : Fin inst.n, balOkVertex inst u
      · have htot : (∑ u : Fin inst.n, inst.balance u) = 0 :=
          (sum_posBalPart_eq_negBalPart_iff inst hall).mp (hx₂_del.symm.trans (hdeq.trans hx₂_rc))
        have hbc : balanceCheck inst = true := by
          unfold balanceCheck
          exact decide_eq_true ⟨htot, hall⟩
        rw [ite_eq_left (hrel_iff.mpr hall), ite_eq_left hbc]
      · have hbc : balanceCheck inst = false := by
          unfold balanceCheck
          exact decide_eq_false fun h => hall h.2
        rw [ite_eq_right (mt hrel_iff.mp hall), ite_eq_right (by simp [hbc])]
    · refine ⟨x₂.set rRel 0,
        (ExecWithin.branch_neg (by simp [Cond.holds_eq, hdeq])
          (by simpa only [hx₂_c.hcZero] using
            ExecWithin.copy (B := .standard) (w := w) (x := x₂) (d := rRel) (s := cZero))).mono
          (by omega),
        hx₂_c.set (by decide) _, hx₂_mem, ?_⟩
      rw [Data.set_regs_self]
      have hbc : balanceCheck inst = false := by
        unfold balanceCheck
        refine decide_eq_false fun ⟨h0, hall⟩ =>
          hdeq (hx₂_del.trans
            (((sum_posBalPart_eq_negBalPart_iff inst hall).mpr h0).trans hx₂_rc.symm))
      simp [hbc]
  obtain ⟨y, hy_ex, hy_ctx, hy_mem, hy_rel⟩ := hfin
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq hy_ex)).mono ?_, hy_ctx, hy_mem, hy_rel⟩
  have h1 : inst.n * (10 * inst.n + 20 + 2) = 10 * inst.n * inst.n + 22 * inst.n := by ring
  omega

end BalanceCheck

/-! ### Phase-I workspace preparation and saturation check -/

section Phase1Prep

variable (inst : CostFlowInstance) {w : ℕ}

private theorem phase1ZeroLoop_spec (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = inst.n + 1) (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hrRc : x.regs rRc = (inst.n + 1) * (inst.n + 1)) (hrIdx : x.regs rIdx = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rRc) phase1ZeroBody) x y
        (9 * (inst.n + 1) * (inst.n + 1) + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ i < (inst.n + 1) * (inst.n + 1),
        y.mem (capAddr inst.n + i) = 0 ∧ y.mem (scCostAddr inst.n + i) = 0 ∧
        y.mem (flowAddr inst.n + i) = 0) := by
  set M := (inst.n + 1) * (inst.n + 1)
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧ s.regs rRc = M ∧
    ∀ i < k, s.mem (capAddr inst.n + i) = 0 ∧ s.mem (scCostAddr inst.n + i) = 0 ∧
      s.mem (flowAddr inst.n + i) = 0
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, _, hym⟩ := exec_loop_count_zero w phase1ZeroBody rIdx 7 P
    (fun _ _ ⟨_, _, _, hrc, _⟩ => hrc)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsrc, hsm⟩ => by
      have hkm : k < (inst.n + 1) * (inst.n + 1) := hlt
      wram_exec [phase1ZeroBody, hk, hsc.hbaseCap, hsc.hbaseScCost, hsc.hbaseFlow, hsc.hcZero,
        hsc.hcOne, fits_capAddr_add hw hkm.le, fits_scCostAddr_add hw hkm.le,
        fits_flowAddr_add hw hkm.le, fits_addr_of_le_sq hw hkm]
      refine ⟨⟨((((((hsc.set (by decide) _).write_ge (by omega) _).set (by decide) _).write_ge
          ((capAddr_le_scCost inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _).write_ge
          ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
        by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsrc], fun i hi => by
          simpa only [Data.set_mem, Data.write_mem] using
            triple_write_step hlt (fun _ _ ha _ => cap_ne_scCost ha)
              (fun _ _ ha _ => cap_ne_flow ha) (fun _ _ ha _ => scCost_ne_flow ha)
              hsm rfl rfl rfl i hi⟩, by wram_simp⟩)
    hrIdx ⟨hx, hrN, hrTwoN, hrRc, fun _ h => by omega⟩
  refine ⟨y, hy_ex.mono ?_, hyc, hyn, hy2n, hym⟩
  dsimp only [M]
  ring_nf
  omega

private theorem phase1CopyLoop_spec (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1)) (hrU : x.regs rU = 0)
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rU rNOrig) phase1CopyOuterBody) x y
        (11 * inst.n * inst.n + 6 * inst.n + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ a, scCostAddr inst.n ≤ a → y.mem a = x.mem a) ∧
      ∀ u v : Fin (inst.n + 1),
        y.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
          if hu : u.val < inst.n then
            if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
          else 0 := by
  let OuterP (ku : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧
    (∀ a, scCostAddr inst.n ≤ a → s.mem a = x.mem a) ∧
    ∀ u v : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : u.val < ku ∧ u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu.2⟩ ⟨v.val, hv⟩ else 0
        else 0
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hyge, hycap⟩ :=
    exec_loop_count_zero w phase1CopyOuterBody rU (11 * inst.n + 4) OuterP
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun ku s hult hku ⟨hsc, hsn, hs2n, hsge, hscap⟩ => by
      let InnerP (kv : ℕ) (t : Data 38) : Prop :=
        CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧ t.regs rTwoN = 2 * (inst.n + 1) ∧ t.regs rU = ku ∧
        (∀ a, scCostAddr inst.n ≤ a → t.mem a = x.mem a) ∧
        ∀ u v : Fin (inst.n + 1),
          t.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
            if hu : (u.val < ku ∨ (u.val = ku ∧ v.val < kv)) ∧ u.val < inst.n then
              if hv : v.val < inst.n then inst.cap ⟨u.val, hu.2⟩ ⟨v.val, hv⟩ else 0
            else 0
      have hv0 := exec_zero_reg w hsc rV
      obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_2n, ht₁_u, ht₁_ge, ht₁_cap⟩ :=
        exec_loop_count_zero w phase1CopyRowBody rV 9 InnerP
        (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
        (fun kv t hvlt hkv ⟨htc, htn, ht2n, htu, htge, htcap⟩ => by
          have _ := fits_addr hw le_rfl
          have hlt_sq : ku * (inst.n + 1) + kv < (inst.n + 1) * (inst.n + 1) :=
            List.mul_add_lt_sq (by omega : ku < inst.n + 1) (by omega : kv < inst.n + 1)
          have hf6 : Fits w (capAddr inst.n + (ku * (inst.n + 1) + kv)) :=
            fits_capAddr_add hw hlt_sq.le
          wram_exec [phase1CopyRowBody, htu, htc.hrNOrig, hkv, htc.hcTwo,
            htc.mem_cap ⟨ku, hult⟩ ⟨kv, hvlt⟩, htn, htc.hbaseCap, htc.hcOne, hf6]
          refine ⟨⟨((((((((htc.set (by decide) _).set (by decide) _).set (by decide) _).set
              (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).write_ge
              (by omega) _).set (by decide) _,
            by wram_simp [htn], by wram_simp [ht2n], by wram_simp [htu],
            fun a ha => by
              rw [Data.set_mem, Data.write_mem_of_ne (by unfold scCostAddr at ha; omega)]
              exact htge a ha,
            fun u v => by
              by_cases heq : u.val = ku ∧ v.val = kv
              · rcases heq with ⟨hu_eq, hv_eq⟩
                rw [Data.set_mem, hu_eq, hv_eq, Data.write_mem_self]
                simp [hult, hvlt]
              · have hne : u.val * (inst.n + 1) + v.val ≠ ku * (inst.n + 1) + kv := fun h =>
                  heq (by
                    have h1 : u = ⟨ku, by omega⟩ ∧ v = ⟨kv, by omega⟩ :=
                      List.fin_mul_add_inj.mp h
                    exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
                rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
                have hm := htcap u v
                simp only [Data.set_mem, hm]
                by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
                  split_ifs <;> first | rfl | omega⟩, by wram_simp⟩)
        (x := s.set rV 0) (by simp)
        ⟨hsc.set (by decide) _, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hku], hsge,
          fun u v => by
            have hm := hscap u v
            simp only [Data.set_mem, hm]
            split_ifs <;> first | rfl | omega⟩
      have hinc := exec_inc_reg ht₁_c rU ht₁_u (fits_addr_of_le_2n hw (by omega))
      refine ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono ?_,
        ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n], by wram_simp [ht₁_2n], ht₁_ge,
          fun u v => by
            have hm := ht₁_cap u v
            simp only [Data.set_mem, hm]
            by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
              split_ifs <;> first | rfl | omega⟩, by wram_simp⟩
      ring_nf
      omega)
    hrU ⟨hx, hrN, hrTwoN, fun _ _ => rfl, fun u v => by simp [hcap0 u v]⟩
  refine ⟨y, hy_ex.mono ?_, hyc, hyn, hy2n, hyge,
    fun u v => by simpa only [and_self] using hycap u v⟩
  ring_nf
  omega

private def phase1CapFn (m : ℕ) (u w' : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if hw' : w'.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨w'.val, hw'⟩
    else if u.val < m ∧ inst.balance ⟨u.val, hu⟩ < 0 then
      (-inst.balance ⟨u.val, hu⟩).toNat else 0
  else if hw' : w'.val < inst.n then
    if w'.val < m ∧ 0 < inst.balance ⟨w'.val, hw'⟩ then (inst.balance ⟨w'.val, hw'⟩).toNat
    else 0
  else 0

private def phase1CostFn (m : ℕ) (u w' : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if w'.val < inst.n then 0
    else if u.val < m ∧ inst.balance ⟨u.val, hu⟩ < 0 then 2 * (inst.n + 2) + 1 else 0
  else if hw' : w'.val < inst.n then
    if w'.val < m ∧ 0 < inst.balance ⟨w'.val, hw'⟩ then 2 * (inst.n + 2) + 1 else 0
  else 0

private def phase1ArtWriteMem (n r_w c_w vcap vcost : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (Function.update mem (capAddr n + (r_w * (n + 1) + c_w)) vcap)
    (scCostAddr n + (r_w * (n + 1) + c_w)) vcost

private def phase1ArtWriteState (n k r_w c_w balEnc sgnBit vcap vcost : ℕ) (s : Data 38) :
    Data 38 :=
  (((((((((((s.set rAddr (inBalAddr n + k)).set rAddr2 balEnc).set rEx vcap).set
    rCur sgnBit).set rIdx (r_w * (n + 1))).set rIdx (r_w * (n + 1) + c_w)).set rAddr
    (capAddr n + (r_w * (n + 1) + c_w))).write (capAddr n + (r_w * (n + 1) + c_w)) vcap).set
    rAddr (scCostAddr n + (r_w * (n + 1) + c_w))).write (scCostAddr n + (r_w * (n + 1) + c_w))
    vcost).set rV (k + 1))

private theorem phase1Art_cell_eq {k : ℕ} (hlt : k < inst.n) (u w' : Fin (inst.n + 1))
    (hnp : ¬ (u.val = inst.n ∧ w'.val = k ∧ 0 < inst.balance ⟨k, hlt⟩))
    (hnn : ¬ (u.val = k ∧ w'.val = inst.n ∧ inst.balance ⟨k, hlt⟩ < 0)) :
    phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
    phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w' := by
  dsimp only [phase1CapFn, phase1CostFn]
  by_cases hu : u.val < inst.n <;> by_cases hw' : w'.val < inst.n
  · simp [hu, hw']
  · simp only [hu, hw', ↓reduceDIte, ↓reduceIte]
    have hne : ¬ (u.val = k ∧ inst.balance ⟨u.val, hu⟩ < 0) := by
      rintro ⟨h1, h2⟩
      have hfin : (⟨k, hlt⟩ : Fin inst.n) = ⟨u.val, hu⟩ := Fin.ext h1.symm
      exact hnn ⟨h1, by omega, hfin ▸ h2⟩
    exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
  · simp only [hu, hw', ↓reduceDIte]
    have hne : ¬ (w'.val = k ∧ 0 < inst.balance ⟨w'.val, hw'⟩) := by
      rintro ⟨h1, h2⟩
      have hfin : (⟨k, hlt⟩ : Fin inst.n) = ⟨w'.val, hw'⟩ := Fin.ext h1.symm
      exact hnp ⟨by omega, h1, hfin ▸ h2⟩
    exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
  · simp [hu, hw']

private theorem phase1Art_write_mem {k r_w c_w : ℕ}
    (hr_w : r_w < inst.n + 1) (hc_w : c_w < inst.n + 1) (vcap vcost : ℕ) {mem : ℕ → ℕ}
    (hfl : ∀ u w' : Fin (inst.n + 1), mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hcap : ∀ u w' : Fin (inst.n + 1),
      mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hcost : ∀ u w' : Fin (inst.n + 1),
      mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w')
    (hcell : ∀ u w' : Fin (inst.n + 1),
      (u.val = r_w ∧ w'.val = c_w →
        vcap = phase1CapFn inst (k + 1) u w' ∧ vcost = phase1CostFn inst (k + 1) u w') ∧
      (¬ (u.val = r_w ∧ w'.val = c_w) →
        phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
        phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w')) :
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n r_w c_w vcap vcost mem
        (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n r_w c_w vcap vcost mem
        (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n r_w c_w vcap vcost mem
        (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
          phase1CostFn inst (k + 1) u w') := by
  have hlt_off := List.mul_add_lt_sq hr_w hc_w
  have hne_off : ∀ (u w' : Fin (inst.n + 1)), ¬ (u.val = r_w ∧ w'.val = c_w) →
      u.val * (inst.n + 1) + w'.val ≠ r_w * (inst.n + 1) + c_w := fun u w' heq h => heq (by
    have h1 : u = ⟨r_w, hr_w⟩ ∧ w' = ⟨c_w, hc_w⟩ := List.fin_mul_add_inj.mp h
    exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
  refine ⟨fun u w' => by
      dsimp only [phase1ArtWriteMem]
      rw [Function.update_of_ne (Ne.symm (scCost_ne_flow hlt_off)),
        Function.update_of_ne (Ne.symm (cap_ne_flow hlt_off))]
      exact hfl u w',
    fun u w' => by
      have hlt_uw := List.mul_add_lt_sq u.isLt w'.isLt
      obtain ⟨heq_case, hne_case⟩ := hcell u w'
      dsimp only [phase1ArtWriteMem]
      rw [Function.update_of_ne (cap_ne_scCost hlt_uw)]
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rcases heq with ⟨hu_eq, hw_eq⟩
        rw [hu_eq, hw_eq, Function.update_self]
        exact (heq_case ⟨hu_eq, hw_eq⟩).1
      · rw [Function.update_of_ne (by have := hne_off u w' heq; omega), hcap u w']
        exact (hne_case heq).1,
    fun u w' => by
      obtain ⟨heq_case, hne_case⟩ := hcell u w'
      dsimp only [phase1ArtWriteMem]
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rcases heq with ⟨hu_eq, hw_eq⟩
        rw [hu_eq, hw_eq, Function.update_self]
        exact (heq_case ⟨hu_eq, hw_eq⟩).2
      · update_simp [hne_off u w' heq, hlt_off]
        rw [hcost u w']
        exact (hne_case heq).2⟩

private theorem phase1Art_write_post {k r_w c_w : ℕ}
    (hr_w : r_w < inst.n + 1) (hc_w : c_w < inst.n + 1) (balEnc sgnBit vcap vcost : ℕ)
    {s : Data 38} (hsc : CtxInv inst s) (hsn : s.regs rN = inst.n + 1)
    (hs2n : s.regs rTwoN = 2 * (inst.n + 1)) (hsdel : s.regs rDelta = 2 * (inst.n + 2) + 1)
    (hsfl : ∀ u w' : Fin (inst.n + 1),
      s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hscap : ∀ u w' : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hscost : ∀ u w' : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w')
    (hcell : ∀ u w' : Fin (inst.n + 1),
      (u.val = r_w ∧ w'.val = c_w →
        vcap = phase1CapFn inst (k + 1) u w' ∧ vcost = phase1CostFn inst (k + 1) u w') ∧
      (¬ (u.val = r_w ∧ w'.val = c_w) →
        phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
        phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w')) :
    (CtxInv inst (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s) ∧
      (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).regs rN = inst.n + 1 ∧
      (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).regs rTwoN =
        2 * (inst.n + 1) ∧
      (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).regs rDelta =
        2 * (inst.n + 2) + 1 ∧
      (∀ u w' : Fin (inst.n + 1),
        (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).mem
          (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
      (∀ u w' : Fin (inst.n + 1),
        (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).mem
          (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
      (∀ u w' : Fin (inst.n + 1),
        (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).mem
          (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
            phase1CostFn inst (k + 1) u w')) ∧
    (phase1ArtWriteState inst.n k r_w c_w balEnc sgnBit vcap vcost s).regs rV = k + 1 := by
  obtain ⟨hfl', hcap', hcost'⟩ :=
    phase1Art_write_mem inst hr_w hc_w vcap vcost hsfl hscap hscost hcell
  dsimp only [phase1ArtWriteState]
  dsimp only [phase1ArtWriteMem] at hfl' hcap' hcost'
  exact ⟨⟨(((((((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).write_ge
      (by omega) _).set (by decide) _).write_ge
      ((capAddr_le_scCost inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _),
    by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
    by simpa only [Data.set_mem, Data.write_mem] using hfl',
    by simpa only [Data.set_mem, Data.write_mem] using hcap',
    by simpa only [Data.set_mem, Data.write_mem] using hcost'⟩, by wram_simp⟩

private theorem phase1CostFn_eq_scaledCost (u v : Fin (inst.n + 1)) :
    phase1CostFn inst inst.n u v =
      Signed.encode ((scaledNetwork (phase1Network inst)).cost u v) := by
  have henc : Signed.encode (((inst.n + 1 + 1 : ℕ) : ℤ) * (-1)) = 2 * (inst.n + 2) + 1 := by
    have hmul : ((inst.n + 1 + 1 : ℕ) : ℤ) * (-1) = -((inst.n + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    have hneg : -((inst.n + 2 : ℕ) : ℤ) < 0 := by omega
    rw [hmul]
    simp only [Signed.encode, hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  unfold phase1CostFn scaledNetwork phase1Network
  simp only [Fintype.card_fin]
  by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n
  · simp [hu, hv, Signed.encode]
  · simp only [hu, hv, ↓reduceDIte, ↓reduceIte, true_and]
    by_cases hneg : inst.balance ⟨u.val, hu⟩ < 0
    · simp only [hneg, ↓reduceIte, henc]
    · simp [hneg, Signed.encode]
  · simp only [hu, hv, ↓reduceDIte, true_and]
    by_cases hpos : 0 < inst.balance ⟨v.val, hv⟩
    · simp only [hpos, ↓reduceIte, henc]
    · simp [hpos, Signed.encode]
  · simp [hu, hv, Signed.encode]

private theorem phase1ArtLoop_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    (_hbc : balanceCheck inst = true)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hrDel : x.regs rDelta = 2 * (inst.n + 2) + 1) (hrV : x.regs rV = 0)
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0)
    (hcost0 : ∀ u v : Fin (inst.n + 1),
      x.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0)
    (hflow0 : ∀ u v : Fin (inst.n + 1),
      x.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) phase1ArtBody) x y (20 * inst.n + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧
    s.regs rDelta = 2 * (inst.n + 2) + 1 ∧
    (∀ u v : Fin (inst.n + 1), s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) ∧
    (∀ u v : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = phase1CapFn inst k u v) ∧
    (∀ u v : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + v.val)) = phase1CostFn inst k u v)
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, _, hyfl, hycap, hycost⟩ :=
    exec_loop_count_zero w phase1ArtBody rV 18 P
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsdel, hsfl, hscap, hscost⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      have hbal_mem : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance v) := hsc.mem_bal v
      obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin v
      have _ := fits_addr hw le_rfl
      unfold phase1ArtBody
      by_cases hpos : 0 < inst.balance v
      · -- Supply vertex `balance v > 0`: add artificial arc `(r, v)`.
        have hmag_pos : 0 < (inst.balance v).natAbs := by omega
        have hnot_neg : ¬ inst.balance v < 0 := by omega
        have hmag_toNat : (inst.balance v).natAbs = (inst.balance v).toNat := by omega
        wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn,
          hsc.hbaseCap, hsc.hbaseScCost, hsdel, hsc.hcOne,
          Signed.encode_div_two, Signed.encode_mod_two, hnot_neg, hmag_pos, hf_ibk, hf_mag, hf_sgn,
          fits_capAddr_add hw (by nlinarith only [hlt] : inst.n * (inst.n + 1) + k ≤ _),
          fits_scCostAddr_add hw (by nlinarith only [hlt] : inst.n * (inst.n + 1) + k ≤ _)]
        exact phase1Art_write_post inst (by omega) (by omega) _ _ _ _ hsc hsn hs2n hsdel
          hsfl hscap hscost fun u w' =>
          ⟨fun ⟨hu, hw'⟩ => ⟨by
              rw [hmag_toNat]
              simp [phase1CapFn, hu, hw', hlt, hpos, v],
            by simp [phase1CostFn, hu, hw', hlt, hpos, v]⟩,
           fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)
             (fun ⟨_, _, h3⟩ => hnot_neg h3)⟩
      · by_cases hneg : inst.balance v < 0
        · -- Demand vertex `balance v < 0`: add artificial arc `(v, r)`.
          have hmag_pos : 0 < (inst.balance v).natAbs := by omega
          have hmag_toNat : (inst.balance v).natAbs = (-inst.balance v).toNat := by omega
          wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn,
            hsc.hbaseCap, hsc.hbaseScCost, hsdel, hsc.hcOne,
            Signed.encode_div_two, Signed.encode_mod_two, hneg, hmag_pos, hf_ibk, hf_mag, hf_sgn,
            fits_capAddr_add hw (by nlinarith only [hlt] : k * (inst.n + 1) + inst.n ≤ _),
            fits_scCostAddr_add hw (by nlinarith only [hlt] : k * (inst.n + 1) + inst.n ≤ _)]
          exact phase1Art_write_post inst (by omega) (by omega) _ _ _ _ hsc hsn hs2n hsdel
            hsfl hscap hscost fun u w' =>
            ⟨fun ⟨hu, hw'⟩ => ⟨by
                rw [hmag_toNat]
                simp [phase1CapFn, hu, hw', hlt, hneg, v],
              by simp [phase1CostFn, hu, hw', hlt, hneg, v]⟩,
             fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h3⟩ => hpos h3)
               (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)⟩
        · -- Neutral vertex `balance v = 0`: no artificial arc needed.
          have hbal0 : inst.balance v = 0 := by omega
          have hmag0 : (inst.balance v).natAbs = 0 := by
            rw [hbal0]
            rfl
          wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hcOne,
            Signed.encode_div_two, Signed.encode_mod_two, hneg, hmag0, hf_ibk, hf_mag, hf_sgn]
          refine ⟨⟨((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
              (by decide) _).set (by decide) _).set (by decide) _),
            by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel], hsfl,
            fun u w' => by
              simp only [Data.set_mem, hscap u w']
              exact (phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h⟩ => hpos h)
                (fun ⟨_, _, h⟩ => hneg h)).1,
            fun u w' => by
              simp only [Data.set_mem, hscost u w']
              exact (phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h⟩ => hpos h)
                (fun ⟨_, _, h⟩ => hneg h)).2⟩, by wram_simp⟩)
    hrV ⟨hx, hrN, hrTwoN, hrDel, hflow0,
      fun u v => by simpa [phase1CapFn] using hcap0 u v,
      fun u v => by simpa [phase1CostFn] using hcost0 u v⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hyn, hy2n, ⟨fun u v => ?_, fun u v => ?_, hyfl⟩⟩
  · by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simpa only [phase1CapFn, phase1Network, hu, hv, ↓reduceDIte, true_and] using hycap u v
  · exact (hycost u v).trans (phase1CostFn_eq_scaledCost inst u v)

theorem phase1PrepCode_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    (hbc : balanceCheck inst = true) {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w phase1PrepCode x y
        (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  have _ := fits_addr hw le_rfl
  -- Phase 1: set `rN := n + 1`, `rTwoN := 2 * (n + 1)` and zero the three `(n + 1)²` arrays.
  have h1 : ∃ x₁, ExecWithin w phase1PrepInit x x₁ 4 ∧ CtxInv inst x₁ ∧
      x₁.regs rN = inst.n + 1 ∧ x₁.regs rTwoN = 2 * (inst.n + 1) ∧
      x₁.regs rRc = (inst.n + 1) * (inst.n + 1) ∧ x₁.regs rIdx = 0 := by
    wram_exec [phase1PrepInit, hx.hrNOrig, hx.hcOne, hx.hcZero,
      show inst.n + 1 + (inst.n + 1) = 2 * (inst.n + 1) by omega]
    exact ⟨(((hx.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rc, hx₁_idx⟩ := h1
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_z⟩ :=
    phase1ZeroLoop_spec inst hw hx₁_c hx₁_n hx₁_2n hx₁_rc hx₁_idx
  -- Phase 2: copy the original `n × n` input capacities into the top-left block.
  have hu0 := exec_zero_reg w hx₂_c rU
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, hx₃_2n, hx₃_ge, hx₃_cap⟩ :=
    phase1CopyLoop_spec inst hw (x := x₂.set rU 0) (hx₂_c.set (by decide) _)
      (by wram_simp [hx₂_n]) (by wram_simp [hx₂_2n]) (by simp)
      fun u v => (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).1
  -- Phase 3: write artificial supply/demand arcs and their scaled `-1` costs.
  have h4 : ∃ x₄, ExecWithin w phase1ArtInit x₃ x₄ 4 ∧ CtxInv inst x₄ ∧ x₄.mem = x₃.mem ∧
      x₄.regs rN = inst.n + 1 ∧ x₄.regs rTwoN = 2 * (inst.n + 1) ∧
      x₄.regs rDelta = 2 * (inst.n + 2) + 1 ∧ x₄.regs rV = 0 := by
    wram_exec [phase1ArtInit, hx₃_n, hx₃_c.hcOne, hx₃_c.hcZero,
      show inst.n + 1 + 1 = inst.n + 2 by omega,
      show inst.n + 2 + (inst.n + 2) = 2 * (inst.n + 2) by omega]
    exact ⟨(((hx₃_c.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _,
      rfl, by wram_simp [hx₃_n], by wram_simp [hx₃_2n], by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_v⟩ := h4
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep⟩ :=
    phase1ArtLoop_spec inst hw hin hbc hx₄_c hx₄_n hx₄_2n hx₄_del hx₄_v
      (fun u v => by
        rw [hx₄_mem]
        exact hx₃_cap u v)
      (fun u v => by
        rw [hx₄_mem, hx₃_ge _ (by omega)]
        obtain ⟨_, hsc, _⟩ := hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)
        exact hsc)
      (fun u v => by
        rw [hx₄_mem, hx₃_ge _ (by wram_omega)]
        obtain ⟨_, _, hfl⟩ := hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)
        exact hfl)
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hu0.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex))))).mono ?_,
    hy_c, hy_n, hy_2n, hy_rep⟩
  nlinarith only []

theorem phase1SatCheckCode_spec (hw : Fits w inst.wordBound)
    {f : Pseudoflow (phase1Network inst)} {x : Data 38}
    (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f x.mem) :
    ∃ y, ExecWithin w phase1SatCheckCode x y (24 * inst.n + 6) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ y.regs rN = inst.n + 1 ∧
      y.regs rRel = if Phase1Saturated inst f.toFun then 1 else 0 := by
  let satAt (v : Fin inst.n) : Prop :=
    f.toFun (Fin.last inst.n) v.castSucc = (phase1Network inst).cap (Fin.last inst.n) v.castSucc ∧
      f.toFun v.castSucc (Fin.last inst.n) = (phase1Network inst).cap v.castSucc (Fin.last inst.n)
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧ s.regs rN = inst.n + 1 ∧
    s.regs rRel = if ∀ v : Fin inst.n, v.val < k → satAt v then 1 else 0
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[ rRel ← cOne; rV ← cZero ]) x x₁ 2 ∧
      P 0 x₁ ∧ x₁.regs rV = 0 := by
    wram_exec [hx.hcOne, hx.hcZero]
    refine ⟨⟨(hx.set (by decide) _).set (by decide) _, rfl, by wram_simp [hrN], ?_⟩, by wram_simp⟩
    wram_simp
    simp
  obtain ⟨x₁, hx₁_ex, hx₁_P, hx₁_v⟩ := hinit
  obtain ⟨y, hy_ex, hyc, hymem, hyn, hyrel⟩ := exec_loop_count_zero w phase1SatCheckBody rV 20 P
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsmem, hsn, hsrel⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      let r : Fin (inst.n + 1) := Fin.last inst.n
      let v' : Fin (inst.n + 1) := v.castSucc
      have hm1 : s.mem (flowAddr inst.n + (inst.n * (inst.n + 1) + k)) = f.toFun r v' :=
        hsmem ▸ hrep.hflow r v'
      have hm2 : s.mem (capAddr inst.n + (inst.n * (inst.n + 1) + k)) =
          (phase1Network inst).cap r v' := hsmem ▸ hrep.hcap r v'
      have hm3 : s.mem (flowAddr inst.n + (k * (inst.n + 1) + inst.n)) = f.toFun v' r :=
        hsmem ▸ hrep.hflow v' r
      have hm4 : s.mem (capAddr inst.n + (k * (inst.n + 1) + inst.n)) =
          (phase1Network inst).cap v' r := hsmem ▸ hrep.hcap v' r
      have hf_cell : ∀ (a b : ℕ), a ≤ inst.n → b ≤ inst.n →
          Fits w (a * (inst.n + 1)) ∧ Fits w (a * (inst.n + 1) + b) ∧
          Fits w (flowAddr inst.n + (a * (inst.n + 1) + b)) ∧
          Fits w (capAddr inst.n + (a * (inst.n + 1) + b)) := fun a b ha hb => by
        have hle : a * (inst.n + 1) + b ≤ (inst.n + 1) * (inst.n + 1) := by nlinarith only [ha, hb]
        exact ⟨fits_addr_of_le_sq hw (by omega), fits_addr_of_le_sq hw hle,
          fits_flowAddr_add hw hle, fits_capAddr_add hw hle⟩
      obtain ⟨hf1, hf2, hf3, hf4⟩ := hf_cell inst.n k le_rfl (by omega)
      obtain ⟨hf5, hf6, hf7, hf8⟩ := hf_cell k inst.n (by omega) le_rfl
      unfold phase1SatCheckBody
      by_cases h1 : f.toFun r v' = (phase1Network inst).cap r v' <;>
        by_cases h2 : f.toFun v' r = (phase1Network inst).cap v' r <;>
        (wram_exec [hk, hsc.hrNOrig, hsn, hsc.hbaseFlow, hsc.hbaseCap, hsc.hcZero, hsc.hcOne,
          hm1, hm2, hm3, hm4, h1, h2, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
          fits_addr_of_le_2n hw (by omega : k + 1 ≤ _)]
         refine ⟨⟨hsc.of_regs_mem (fun i _ hi2 => by
             wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRel.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val)])
             (fun _ _ => rfl),
           hsmem, by wram_simp [hsn], ?_⟩, by wram_simp⟩)
      · wram_simp [hsrel]
        have hsat_v : satAt v := ⟨h1, h2⟩
        simp only [forall_fin_lt_succ_iff (P := satAt) hlt hsat_v]
      · wram_simp
        rw [ite_eq_right (fun hall => h2 (hall v (by simp [v])).2)]
      · wram_simp
        rw [ite_eq_right (fun hall => h1 (hall v (by simp [v])).1)]
      · wram_simp
        rw [ite_eq_right (fun hall => h1 (hall v (by simp [v])).1)])
    hx₁_v hx₁_P
  refine ⟨y, (hx₁_ex.seq hy_ex).mono (by omega), hyc, hymem, hyn, ?_⟩
  rw [hyrel]
  have hiff : (∀ v : Fin inst.n, v.val < inst.n → satAt v) ↔ Phase1Saturated inst f.toFun :=
    ⟨fun h v => h v v.isLt, fun h v _ => h v⟩
  simp only [hiff]

end Phase1Prep

/-! ### Phase-II compaction and cost scaling -/

section Phase2Prep

private theorem encode_scaled_cost (n : ℕ) (c : ℤ) :
    ((Signed.encode c / 2) * (n + 1) + (Signed.encode c / 2) * (n + 1)) + Signed.encode c % 2 =
      Signed.encode (((n + 1 : ℕ) : ℤ) * c) := by
  rw [Signed.encode_div_two, Signed.encode_mod_two]
  unfold Signed.encode
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  have hlt : ((n + 1 : ℕ) : ℤ) * c < 0 ↔ c < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  simp only [hlt]
  ring

private theorem mul_add_lt_succ_sq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    a * n + b < (n + 1) * (n + 1) := by
  have hlt := List.mul_add_lt_sq ha hb
  nlinarith

variable (inst : CostFlowInstance) {w : ℕ}

private theorem phase2CompactFlowPart_spec (hw : Fits w inst.wordBound)
    {f₀ : Pseudoflow inst.toCostNetwork} {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n)
    {t : Data 38} (htc : CtxInv inst t) (htn : t.regs rN = inst.n + 1)
    (htu : t.regs rU = ku) (htv : t.regs rV = kv)
    (ht_done : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t₁, ExecWithin w phase2CompactFlowPart t t₁ 12 ∧
      CtxInv inst t₁ ∧ t₁.regs rN = inst.n + 1 ∧ t₁.regs rU = ku ∧ t₁.regs rV = kv ∧
      t₁.regs rIdx = ku * inst.n + kv ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t₁.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v) ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
        t₁.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t₁.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  let u₀ : Fin inst.n := ⟨ku, hult⟩
  let v₀ : Fin inst.n := ⟨kv, hvlt⟩
  have hfl_src : t.mem (flowAddr inst.n + (ku * (inst.n + 1) + kv)) = f₀.toFun u₀ v₀ :=
    ht_todo u₀ v₀ (Or.inr ⟨rfl, le_rfl⟩)
  have hcap_in : t.mem (2 + (ku * inst.n + kv)) = inst.cap u₀ v₀ := htc.mem_cap u₀ v₀
  have hlt_dst := mul_add_lt_succ_sq hult hvlt
  have _ := fits_addr hw le_rfl
  wram_exec [phase2CompactFlowPart, htu, htn, htv, htc.hbaseFlow, hfl_src, htc.hrNOrig,
    htc.hcTwo, hcap_in, htc.hbaseCap,
    fits_flowAddr_add hw (List.mul_add_lt_sq (by omega : ku < inst.n + 1)
      (by omega : kv < inst.n + 1)).le,
    fits_flowAddr_add hw hlt_dst.le, fits_capAddr_add hw hlt_dst.le]
  refine ⟨htc.of_regs_mem (fun i _ hi2 => by
      wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val)])
      (fun a ha => by
        have hge1 := (capAddr_le_flow inst.n).trans (Nat.le_add_right _ (ku * inst.n + kv))
        rw [Data.write_mem_of_ne (by omega), Data.set_mem, Data.set_mem, Data.set_mem,
          Data.write_mem_of_ne (by omega)]
        rfl),
    by wram_simp [htn], by wram_simp [htu], by wram_simp [htv], by wram_simp,
    fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · by_cases heq : u.val = ku ∧ v.val = kv
    · obtain rfl : u = u₀ := Fin.ext heq.1
      obtain rfl : v = v₀ := Fin.ext heq.2
      refine ⟨by rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
          Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_self],
        by rw [Data.write_mem_self]⟩
    · have hne : u.val * inst.n + v.val ≠ ku * inst.n + kv := fun h => heq (by
        have h1 : u = u₀ ∧ v = v₀ := List.fin_mul_add_inj.mp h
        exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
      obtain ⟨hp1, hp2, _⟩ := ht_done u v (by omega)
      refine ⟨?_, ?_⟩
      · rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
          Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_of_ne (by omega)]
        simpa only [Data.set_mem] using hp1
      · rw [Data.write_mem_of_ne (by omega), Data.set_mem, Data.set_mem, Data.set_mem,
          Data.write_mem_of_ne (cap_ne_flow (mul_add_lt_succ_sq u.isLt v.isLt))]
        simpa only [Data.set_mem] using hp2
  · obtain ⟨_, _, hsc⟩ := ht_done u v huv
    rw [Data.write_mem_of_ne (Ne.symm (cap_ne_scCost hlt_dst)), Data.set_mem, Data.set_mem,
      Data.set_mem, Data.write_mem_of_ne (scCost_ne_flow (mul_add_lt_succ_sq u.isLt v.isLt))]
    simpa only [Data.set_mem] using hsc
  · have hgt_dst : ku * inst.n + kv < u.val * (inst.n + 1) + v.val := by
      rcases huv with hgt | ⟨hu_eq, hge⟩
      · stride_omega
      · rw [hu_eq]
        nlinarith only [hge]
    rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
      Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_of_ne (by omega)]
    simpa only [Data.set_mem] using ht_todo u v (by omega)

private theorem phase2ScaleCostPart_spec (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    {f₀ : Pseudoflow inst.toCostNetwork} {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n)
    {t₁ : Data 38} (ht₁_c : CtxInv inst t₁) (ht₁_n : t₁.regs rN = inst.n + 1)
    (ht₁_u : t₁.regs rU = ku) (ht₁_v : t₁.regs rV = kv)
    (ht₁_idx : t₁.regs rIdx = ku * inst.n + kv)
    (ht₁_fc : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
      t₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t₁.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v)
    (ht₁_sc : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t₁.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht₁_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
      t₁.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t', ExecWithin w phase2ScaleCostPart t₁ t' 12 ∧
      CtxInv inst t' ∧ t'.regs rN = inst.n + 1 ∧ t'.regs rU = ku ∧ t'.regs rV = kv + 1 ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t'.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t'.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
        t'.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  let u₀ : Fin inst.n := ⟨ku, hult⟩
  let v₀ : Fin inst.n := ⟨kv, hvlt⟩
  have hcost_in₁ : t₁.mem (inCostAddr inst.n + (ku * inst.n + kv)) =
      Signed.encode (inst.cost u₀ v₀) := ht₁_c.mem_cost u₀ v₀
  have hc_le := inst.cost_natAbs_le_maxAbsCost u₀ v₀
  have hprod_le : (inst.cost u₀ v₀).natAbs * (inst.n + 1) ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
    (Nat.mul_le_mul (by omega : (inst.cost u₀ v₀).natAbs ≤ inst.maxAbsCost + 1)
      (by omega : inst.n + 1 ≤ inst.n + 2)).trans (by rw [Nat.mul_comm])
  have hfac_ge : 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) ≤
      2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
    have h2 := Nat.mul_le_mul_right (inst.maxAbsCost + 1)
      (by nlinarith only [] : 2 * (inst.n + 2) ≤ 2 * (12 * inst.n + 14) * (inst.n + 2))
    linarith
  have hlt_dst := mul_add_lt_succ_sq hult hvlt
  have hf11 : Fits w (if inst.cost u₀ v₀ < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw (by omega)
  have hf13 : Fits w ((inst.cost u₀ v₀).natAbs * (inst.n + 1) +
      (inst.cost u₀ v₀).natAbs * (inst.n + 1)) := fits_val_of_cost_bound hw hn (by omega)
  wram_exec [phase2ScaleCostPart, ht₁_c.hrInCost, ht₁_idx, hcost_in₁, ht₁_c.hcTwo,
    ht₁_n, ht₁_c.hbaseScCost, ht₁_v, ht₁_c.hcOne, Signed.encode_div_two, Signed.encode_mod_two,
    fits_addr hw (by
      unfold inCostAddr
      nlinarith only [hlt_dst] : inCostAddr inst.n + (ku * inst.n + kv) ≤ _),
    fits_val_of_cost_bound hw hn ((Nat.le_mul_of_pos_right _ (Nat.succ_pos inst.n)).trans
      (by nlinarith only [hprod_le, hfac_ge]) : (inst.cost u₀ v₀).natAbs ≤ _), hf11,
    fits_val_of_cost_bound hw hn (by omega : (inst.cost u₀ v₀).natAbs * (inst.n + 1) ≤ _), hf13,
    fits_val_of_cost_bound hw hn (by split_ifs <;> omega :
      (inst.cost u₀ v₀).natAbs * (inst.n + 1) + (inst.cost u₀ v₀).natAbs * (inst.n + 1) +
        (if inst.cost u₀ v₀ < 0 then 1 else 0) ≤ _),
    fits_scCostAddr_add hw hlt_dst.le,
    fits_addr_of_le_2n hw (by omega : kv + 1 ≤ _)]
  refine ⟨ht₁_c.of_regs_mem (fun i _ hi2 => by
      wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rCur.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val)])
      (fun a ha => by
        have hge3 := (capAddr_le_scCost inst.n).trans (Nat.le_add_right _ (ku * inst.n + kv))
        rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
        rfl),
    by wram_simp [ht₁_n], by wram_simp [ht₁_u], by wram_simp,
    fun u v huv => ?_, fun u v huv => ?_⟩
  · obtain ⟨hfc1, hfc2⟩ := ht₁_fc u v huv
    refine ⟨?_, ?_, ?_⟩
    · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
      simpa only [Data.set_mem] using hfc1
    · rw [Data.set_mem, Data.write_mem_of_ne (cap_ne_scCost (mul_add_lt_succ_sq u.isLt v.isLt))]
      simpa only [Data.set_mem] using hfc2
    · by_cases heq : u.val = ku ∧ v.val = kv
      · obtain rfl : u = u₀ := Fin.ext heq.1
        obtain rfl : v = v₀ := Fin.ext heq.2
        rw [Data.set_mem, Data.write_mem_self]
        simpa only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
          Signed.encode_div_two, Signed.encode_mod_two] using
          encode_scaled_cost inst.n (inst.cost u₀ v₀)
      · have hne : u.val * inst.n + v.val ≠ ku * inst.n + kv := fun h => heq (by
          have h1 : u = u₀ ∧ v = v₀ := List.fin_mul_add_inj.mp h
          exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
        rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
        simpa only [Data.set_mem] using ht₁_sc u v (by omega)
  · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
    simpa only [Data.set_mem] using ht₁_todo u v huv

private theorem phase2CompactRowBody_spec (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    {f₀ : Pseudoflow inst.toCostNetwork} {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n)
    {t : Data 38} (htc : CtxInv inst t) (htn : t.regs rN = inst.n + 1)
    (htu : t.regs rU = ku) (htv : t.regs rV = kv)
    (ht_done : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t', ExecWithin w phase2CompactRowBody t t' 24 ∧
      CtxInv inst t' ∧ t'.regs rN = inst.n + 1 ∧ t'.regs rU = ku ∧ t'.regs rV = kv + 1 ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t'.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t'.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
        t'.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_u, ht₁_v, ht₁_idx, ht₁_fc, ht₁_sc, ht₁_todo⟩ :=
    phase2CompactFlowPart_spec inst hw hult hvlt htc htn htu htv ht_done ht_todo
  obtain ⟨t', ht'_ex, hrest⟩ :=
    phase2ScaleCostPart_spec inst hw hn hult hvlt ht₁_c ht₁_n ht₁_u ht₁_v ht₁_idx ht₁_fc ht₁_sc
      ht₁_todo
  exact ⟨t', (ht₁_ex.seq ht'_ex).mono (by omega), hrest⟩

theorem phase2PrepCode_spec (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    {f₁ : Pseudoflow (phase1Network inst)} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f₁ x.mem) :
    ∃ y, ExecWithin w phase2PrepCode x y (26 * inst.n * inst.n + 10 * inst.n + 8) ∧
      CtxInv inst y ∧ y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n ∧
      WorkRep inst.n inst.n inst.toCostNetwork (restrictPhase1Pseudoflow inst f₁) y.mem := by
  set f₀ : Pseudoflow inst.toCostNetwork := restrictPhase1Pseudoflow inst f₁
  let OuterP (ku : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧
    (∀ u v : Fin inst.n, u.val < ku →
      s.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      s.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      s.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
    (∀ u v : Fin inst.n, ku ≤ u.val →
      s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v)
  -- Phase 1: compact rows `0 .. n - 1` in-place and write scaled Phase-II costs.
  have hu0 := exec_zero_reg w hx rU
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_done, _⟩ :=
    exec_loop_count_zero w phase2CompactOuterBody rU (26 * inst.n + 4) OuterP
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun ku s hult hku ⟨hsc, hsn, hs_done, hs_todo⟩ => by
      let InnerP (kv : ℕ) (t : Data 38) : Prop :=
        CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧ t.regs rU = ku ∧
        (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
          t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
          t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
          t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
            Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
        (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
          t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v)
      have hv0 := exec_zero_reg w hsc rV
      obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_u, ht₁_done, ht₁_todo⟩ :=
        exec_loop_count_zero w phase2CompactRowBody rV 24 InnerP
        (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
        (fun kv t hvlt hkv ⟨htc, htn, htu, ht_done, ht_todo⟩ => by
          obtain ⟨t', ht'_ex, ht'_c, ht'_n, ht'_u, ht'_v, ht'_done, ht'_todo⟩ :=
            phase2CompactRowBody_spec inst hw hn hult hvlt htc htn htu hkv ht_done ht_todo
          exact ⟨t', ht'_ex, ⟨ht'_c, ht'_n, ht'_u, ht'_done, ht'_todo⟩, ht'_v⟩)
        (x := s.set rV 0) (by simp)
        ⟨hsc.set (by decide) _, by wram_simp [hsn], by wram_simp [hku],
          fun u v huv => hs_done u v (by omega), fun u v huv => hs_todo u v (by omega)⟩
      have hinc := exec_inc_reg ht₁_c rU ht₁_u (fits_addr_of_le_2n hw (by omega))
      refine ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono ?_,
        ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n],
          fun u v huv => ht₁_done u v (by have := v.isLt; omega),
          fun u v huv => ht₁_todo u v (Or.inl (by omega))⟩, by wram_simp⟩
      ring_nf
      omega)
    (x := x.set rU 0) (by simp)
    ⟨hx.set (by decide) _, by wram_simp [hrN], fun _ _ h => by omega,
      fun u v _ => hrep.hflow u.castSucc v.castSucc⟩
  -- Phase 2: switch active vertex count from `n + 1` to `n`.
  have hf_2n : Fits w (2 * inst.n) := fits_addr_of_le_2n hw (by omega)
  have htail : ∃ y, ExecWithin w phase2PrepTail x₁ y 2 ∧ CtxInv inst y ∧ y.mem = x₁.mem ∧
      y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n := by
    wram_exec [phase2PrepTail, hx₁_c.hrNOrig, show inst.n + inst.n = 2 * inst.n by omega, hf_2n]
    exact ⟨(hx₁_c.set (by decide) _).set (by decide) _, rfl, by wram_simp, by wram_simp⟩
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_n, hy_2n⟩ := htail
  refine ⟨y, (hu0.seq (hx₁_ex.seq hy_ex)).mono ?_, hy_c, hy_n, hy_2n,
    ⟨fun u v => by
      obtain ⟨_, hcap, _⟩ := hx₁_done u v u.isLt
      exact hy_mem ▸ hcap,
     fun u v => by
      obtain ⟨_, _, hsc⟩ := hx₁_done u v u.isLt
      exact hy_mem ▸ hsc,
     fun u v => by
      obtain ⟨hfl, _, _⟩ := hx₁_done u v u.isLt
      exact hy_mem ▸ hfl⟩⟩
  have hmul : inst.n * (26 * inst.n + 4 + 2) = 26 * inst.n * inst.n + 6 * inst.n := by ring
  omega

end Phase2Prep

/-! ### Output buffer serialization (`writeOutCode`) -/

section WriteOutput

private theorem outputList_eq_flowPi (n base : ℕ) (f : Fin n → Fin n → ℕ) (π : Fin n → ℤ)
    (mem : ℕ → ℕ) (hlen : mem base = 1 + n * n + n) (hflag : mem (base + 1) = 1)
    (hflow : ∀ u v : Fin n, mem (base + 2 + (u.val * n + v.val)) = f u v)
    (hpi : ∀ v : Fin n, mem (base + 2 + n * n + v.val) = Signed.encode (π v)) :
    outputList mem base =
      1 :: (((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v) ++
        ((List.finRange n).map fun v => Signed.encode (π v))) := by
  set L := 1 :: (((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v) ++
    ((List.finRange n).map fun v => Signed.encode (π v)))
  have hL_len : L.length = 1 + n * n + n := by
    simp only [L, List.length_cons, List.length_append, flatMap_finRange_length,
      List.length_map, List.length_finRange]
    omega
  rw [outputList_eq_iff]
  refine ⟨hlen.trans hL_len.symm, fun i => ?_⟩
  change mem (base + 1 + i.val) = L[i.val]'i.isLt
  rcases Nat.eq_zero_or_pos i.val with hz | hpos
  · rw [getElem_congr_idx hz]
    have ha : base + 1 + i.val = base + 1 := by omega
    rw [ha, hflag]
    rfl
  · have hil : i.val < 1 + n * n + n := hL_len ▸ i.isLt
    have hj : i.val = (i.val - 1) + 1 := by omega
    by_cases hlt_fl : i.val - 1 < n * n
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with hn0 | h
        · rw [hn0] at hlt_fl
          simp at hlt_fl
        · exact h
      let u : Fin n := ⟨(i.val - 1) / n, Nat.div_lt_of_lt_mul hlt_fl⟩
      let v : Fin n := ⟨(i.val - 1) % n, Nat.mod_lt _ hn⟩
      have hk_eq : u.val * n + v.val = i.val - 1 := by
        simpa [u, v, Nat.mul_comm] using Nat.div_add_mod (i.val - 1) n
      have haddr : base + 1 + i.val = base + 2 + (u.val * n + v.val) := by
        rw [hk_eq]
        omega
      rw [haddr, hflow u v, getElem_congr_idx hj]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [hlt_fl])]
      have hlen_fl : u.val * n + v.val <
          ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => f a b).length := by
        rw [flatMap_finRange_length, hk_eq]
        exact hlt_fl
      have hget := List.getElem_flatMap_finRange f u v hlen_fl
      simpa only [← hk_eq] using hget.symm
    · have hv_lt : i.val - 1 - n * n < n := by omega
      let v : Fin n := ⟨i.val - 1 - n * n, hv_lt⟩
      have haddr : base + 1 + i.val = base + 2 + n * n + v.val := by
        simp only [v]
        omega
      rw [haddr, hpi v, getElem_congr_idx hj]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [flatMap_finRange_length]; omega)]
      simp only [flatMap_finRange_length, List.getElem_map, List.getElem_finRange]
      rfl

variable (inst : CostFlowInstance) {w : ℕ}

private theorem copyFlowOutLoop_spec (hw : Fits w inst.wordBound)
    {f : Fin inst.n → Fin inst.n → ℕ} {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hx₁_rc : x₁.regs rRc = inst.n * inst.n) (hx₁_idx : x₁.regs rIdx = 0)
    (hflow : ∀ u v : Fin inst.n, x₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f u v) :
    ∃ x₂, ExecWithin w (Code.loop (.lt rIdx rRc) copyFlowOutBody) x₁ x₂
        (inst.n * inst.n * 9 + 2) ∧
      CtxInv inst x₂ ∧ x₂.regs rRc = inst.n * inst.n ∧
      (∀ a < outAddr inst.n + 2, x₂.mem a = x₁.mem a) ∧
      ∀ u v : Fin inst.n, x₂.mem (outAddr inst.n + 2 + (u.val * inst.n + v.val)) = f u v := by
  have hge_out := capAddr_le_outAddr inst.n
  have hfl_lt : flowAddr inst.n + inst.n * inst.n ≤ outAddr inst.n := by
    unfold outAddr ordAddr curAddr piAddr exAddr
    nlinarith only []
  have hf_out : ∀ a b, a + b ≤ inst.n * inst.n + inst.n + 4 → Fits w (outAddr inst.n + a + b) :=
    fun a b h => by
      rw [Nat.add_assoc]
      exact fits_outAddr_add hw h
  let PF (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rRc = inst.n * inst.n ∧
    (∀ a < outAddr inst.n + 2, s.mem a = x₁.mem a) ∧
    ∀ u v : Fin inst.n, u.val * inst.n + v.val < k →
      s.mem (outAddr inst.n + 2 + (u.val * inst.n + v.val)) = f u v
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_rc, hx₂_low, hx₂_fl⟩ :=
    exec_loop_count_zero w copyFlowOutBody rIdx 7 PF (fun _ _ ⟨_, hrc, _⟩ => hrc)
    (fun k s hlt hk ⟨hsc, hsrc, hslow, hsfl⟩ => by
      have hn : 0 < inst.n := Nat.pos_of_ne_zero fun hn0 => by simp [hn0] at hlt
      let u : Fin inst.n := ⟨k / inst.n, Nat.div_lt_of_lt_mul hlt⟩
      let v : Fin inst.n := ⟨k % inst.n, Nat.mod_lt _ hn⟩
      have hk_eq : u.val * inst.n + v.val = k := by
        simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k inst.n
      have hfl_val : s.mem (flowAddr inst.n + k) = f u v := by
        rw [hslow _ (by omega), ← hk_eq, hflow]
      wram_exec [copyFlowOutBody, hk, hsc.hbaseFlow, hfl_val, hsc.houtBase, hsc.hcTwo, hsc.hcOne,
        fits_flowAddr_add hw (by nlinarith only [hlt] : k ≤ _),
        fits_outAddr_add hw (by omega : 2 ≤ _),
        hf_out 2 k (by omega), fits_addr_of_le_sq hw (by nlinarith only [hlt] : k + 1 ≤ _)]
      refine ⟨⟨((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).write_ge (by omega) _).set (by decide) _),
        by wram_simp [hsrc],
        fun a ha => (Data.write_mem_of_ne (by omega) _).trans (hslow a ha),
        fun a b hab => by
          by_cases hkeq : a.val * inst.n + b.val = k
          · obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp (hkeq.trans hk_eq.symm)
            rw [hk_eq, Data.set_mem, Data.write_mem_self]
          · exact (Data.write_mem_of_ne (by omega) _).trans (hsfl a b (by omega))⟩, by wram_simp⟩)
    hx₁_idx ⟨hx₁_c, hx₁_rc, fun _ _ => rfl, fun _ _ h => by omega⟩
  exact ⟨x₂, hx₂_ex, hx₂_c, hx₂_rc, hx₂_low,
    fun u v => hx₂_fl u v (List.mul_add_lt_sq u.isLt v.isLt)⟩

private theorem copyPiOutLoop_spec (hw : Fits w inst.wordBound)
    {π : Fin inst.n → ℤ} {x₂ : Data 38} (hx₂_c : CtxInv inst x₂)
    (hx₂_rc : x₂.regs rRc = inst.n * inst.n) (hx₂_idx : x₂.regs rIdx = 0)
    (hpi : ∀ v : Fin inst.n, x₂.mem (piAddr inst.n + v.val) = Signed.encode (π v)) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rNOrig) copyPiOutBody) x₂ y (inst.n * 10 + 2) ∧
      CtxInv inst y ∧
      (∀ a < outAddr inst.n + 2 + inst.n * inst.n, y.mem a = x₂.mem a) ∧
      ∀ v : Fin inst.n,
        y.mem (outAddr inst.n + 2 + inst.n * inst.n + v.val) = Signed.encode (π v) := by
  have hge_out := capAddr_le_outAddr inst.n
  have hpi_lt : piAddr inst.n + inst.n ≤ outAddr inst.n := by
    unfold outAddr ordAddr curAddr piAddr
    omega
  have hf_out : ∀ a b, a + b ≤ inst.n * inst.n + inst.n + 4 → Fits w (outAddr inst.n + a + b) :=
    fun a b h => by
      rw [Nat.add_assoc]
      exact fits_outAddr_add hw h
  let PP (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rRc = inst.n * inst.n ∧
    (∀ a < outAddr inst.n + 2 + inst.n * inst.n, s.mem a = x₂.mem a) ∧
    ∀ v : Fin inst.n, v.val < k →
      s.mem (outAddr inst.n + 2 + inst.n * inst.n + v.val) = Signed.encode (π v)
  obtain ⟨y, hy_ex, hyc, _, hylow, hypi⟩ := exec_loop_count_zero w copyPiOutBody rIdx 8 PP
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsrc, hslow, hspi⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      have hpi_val : s.mem (piAddr inst.n + k) = Signed.encode (π v) := by
        rw [hslow _ (by omega), hpi v]
      have hf4 : Fits w (outAddr inst.n + 2 + inst.n * inst.n + k) := by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact fits_outAddr_add hw (by omega)
      wram_exec [copyPiOutBody, hk, hsc.hbasePi, hpi_val, hsc.houtBase, hsc.hcTwo, hsrc, hsc.hcOne,
        fits_piAddr_add hw (by omega : k ≤ _), fits_outAddr_add hw (by omega : 2 ≤ _),
        hf_out 2 (inst.n * inst.n) (by omega), hf4, fits_addr_of_le_2n hw (by omega : k + 1 ≤ _)]
      refine ⟨⟨(((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).write_ge (by omega) _).set (by decide) _),
        by wram_simp [hsrc],
        fun a ha => (Data.write_mem_of_ne (by omega) _).trans (hslow a ha),
        fun w' hw' => by
          by_cases heq : w'.val = k
          · obtain rfl : w' = v := Fin.ext heq
            have hv_val : v.val = k := rfl
            rw [Data.set_mem, hv_val, Data.write_mem_self]
          · exact (Data.write_mem_of_ne (by omega) _).trans (hspi w' (by omega))⟩, by wram_simp⟩)
    hx₂_idx ⟨hx₂_c, hx₂_rc, fun _ _ => rfl, fun _ h => by omega⟩
  exact ⟨y, hy_ex, hyc, hylow, fun v => hypi v v.isLt⟩

theorem writeOutCode_spec (hw : Fits w inst.wordBound)
    {f : Fin inst.n → Fin inst.n → ℕ} {π : Fin inst.n → ℤ}
    {x : Data 38} (hx : CtxInv inst x)
    (hflow : ∀ u v : Fin inst.n, x.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f u v)
    (hpi : ∀ v : Fin inst.n, x.mem (piAddr inst.n + v.val) = Signed.encode (π v)) :
    ∃ y, ExecWithin w writeOutCode x y (9 * inst.n * inst.n + 10 * inst.n + 15) ∧
      CtxInv inst y ∧
      outputList y.mem (y.regs outBase) =
        1 :: (((List.finRange inst.n).flatMap fun u => (List.finRange inst.n).map fun v => f u v) ++
          ((List.finRange inst.n).map fun v => Signed.encode (π v))) := by
  have hge_out := capAddr_le_outAddr inst.n
  have hbase_lt : flowAddr inst.n + inst.n * inst.n ≤ outAddr inst.n ∧
      piAddr inst.n + inst.n ≤ outAddr inst.n := by
    unfold outAddr ordAddr curAddr piAddr exAddr
    exact ⟨by nlinarith only [], by omega⟩
  -- Phase 1: write output header `(1 + n² + n, 1)`.
  have hhdr : ∃ x₁, ExecWithin w writeOutHdr x x₁ 7 ∧ CtxInv inst x₁ ∧
      x₁.regs rRc = inst.n * inst.n ∧ x₁.regs rIdx = 0 ∧
      x₁.mem (outAddr inst.n) = 1 + inst.n * inst.n + inst.n ∧
      x₁.mem (outAddr inst.n + 1) = 1 ∧ (∀ a < outAddr inst.n, x₁.mem a = x.mem a) := by
    have _ := fits_addr hw le_rfl
    wram_exec [writeOutHdr, hx.hrNOrig, hx.hcOne, hx.houtBase, hx.hcZero,
      fits_outAddr_add hw (by omega : 1 ≤ _)]
    refine ⟨((((((hx.set (by decide) _).set (by decide) _).set (by decide) _).write_ge
        hge_out _).set (by decide) _).write_ge (by omega) _).set (by decide) _,
      by wram_simp, by wram_simp,
      by simp [Data.set_mem, Data.write_mem_of_ne (by omega : outAddr inst.n ≠ outAddr inst.n + 1),
          Data.write_mem_self]
         omega,
      by simp [Data.set_mem, Data.write_mem_self],
      fun a ha => by
        simp [Data.set_mem, Data.write_mem_of_ne (by omega : a ≠ outAddr inst.n + 1),
          Data.write_mem_of_ne (by omega : a ≠ outAddr inst.n)]⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_rc, hx₁_idx, hx₁_m0, hx₁_m1, hx₁_low⟩ := hhdr
  -- Phase 2: copy the `n × n` optimal flow array.
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_rc, hx₂_low, hx₂_fl⟩ :=
    copyFlowOutLoop_spec inst hw hx₁_c hx₁_rc hx₁_idx fun u v => by
      have hlt := List.mul_add_lt_sq u.isLt v.isLt
      rw [hx₁_low _ (by omega), hflow u v]
  -- Phase 3: reset `rIdx` and copy the `n` signed-encoded potentials.
  have hidx0 := exec_zero_reg w hx₂_c rIdx
  obtain ⟨y, hy_ex, hyc, hylow, hypi⟩ :=
    copyPiOutLoop_spec inst hw (x₂ := x₂.set rIdx 0) (hx₂_c.set (by decide) _)
      (by wram_simp [hx₂_rc]) (by simp) fun v => by
        rw [Data.set_mem, hx₂_low _ (by omega), hx₁_low _ (by omega), hpi v]
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hidx0.seq hy_ex))).mono (by nlinarith only []), hyc, ?_⟩
  rw [hyc.houtBase]
  exact outputList_eq_flowPi inst.n (outAddr inst.n) f π y.mem
    (by rw [hylow _ (by omega), Data.set_mem, hx₂_low _ (by omega), hx₁_m0])
    (by rw [hylow _ (by omega), Data.set_mem, hx₂_low _ (by omega), hx₁_m1])
    (fun u v => (hylow _ (by have := List.mul_add_lt_sq u.isLt v.isLt; omega)).trans (hx₂_fl u v))
    hypi

end WriteOutput

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
