/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMLayout
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM balance check and Phase-I/II workspace preparation

Proves execution specifications for the front-end Word-RAM preparation subroutines:
* `balCheckCode_spec`: verifies `balanceCheck inst` in `O(n²)` instructions via parameterized
  `capSumLoop_spec` and `balCheckFin_spec`.
* `phase1PrepCode_spec` and `phase1SatCheckCode_spec`: initialize the `(n + 1) × (n + 1)` Phase-I
  auxiliary network in workspace memory (using `exec_loop_2d` and `phase1ArtBody_spec`) and verify
  `Phase1Saturated` via parameterized `checkArcSatCode_spec`.
* `phase2PrepCode_spec`: compacts a Phase-I feasible flow into the `n × n` Phase-II workspace and
  writes `(n + 1)`-scaled integer costs via `exec_loop_2d`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM
open Cslib.WordRAM.Signed

private theorem rowMajor_ne_of_ne {N ku kv : ℕ} (hku : ku < N) (hkv : kv < N)
    {u v : Fin N} (hne : ¬ (u.val = ku ∧ v.val = kv)) :
    u.val * N + v.val ≠ ku * N + kv := fun h => hne (by
  have h1 : u = ⟨ku, hku⟩ ∧ v = ⟨kv, hkv⟩ := List.fin_mul_add_inj.mp h
  exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)

private theorem fin_filter_insert_sum_le {m : ℕ} (f : Fin m → ℕ) (B : ℕ)
    (hf : ∀ z, f z ≤ B) {k : ℕ} (hlt : k < m) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin m => z.val < k), f z) + f ⟨k, hlt⟩ ≤ m * B := by
  have hu : (⟨k, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun z : Fin m => z.val < k) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hu]
  calc (∑ z ∈ insert ⟨k, hlt⟩ (Finset.univ.filter (fun z : Fin m => z.val < k)), f z)
      ≤ ∑ z : Fin m, f z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun z _ => hf z
    _ = m * B := by simp

private theorem forall_fin_lt_succ_iff {n k : ℕ} (hlt : k < n) {P : Fin n → Prop}
    (hP : P ⟨k, hlt⟩) :
    (∀ z : Fin n, z.val < k → P z) ↔ (∀ z : Fin n, z.val < k + 1 → P z) := by
  refine ⟨fun h z hz => ?_, fun h z hz => h z (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with hz' | hze
  · exact h z hz'
  · exact (Fin.ext hze : z = ⟨k, hlt⟩) ▸ hP

private theorem fits_balance_parts (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (u : Fin inst.n) :
    Fits w (inBalAddr inst.n + u.val) ∧ Fits w (inst.balance u).natAbs ∧
      Fits w (if inst.balance u < 0 then 1 else 0) := by
  have hbal_fit : Fits w (Signed.encode (inst.balance u)) :=
    hin.2 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨u, List.mem_finRange u, rfl⟩)))
  have hmag : Fits w (inst.balance u).natAbs := by
    rw [← Signed.encode_div_two]
    exact hbal_fit.of_le (Nat.div_le_self _ 2)
  exact ⟨(fits_capAddr_add hw (Nat.zero_le _)).of_le (by wram_omega [u.isLt]),
    hmag, by split_ifs <;> exact fits_addr hw (by omega)⟩

/-! ### Balance check (`balCheckCode`) -/

section BalanceCheck

variable (inst : CostFlowInstance) {w : ℕ}

private theorem capSumLoop_spec (hw : Fits w inst.wordBound) (u : Fin inst.n) (isRow : Bool)
    {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig)
        (if isRow then capSumBody rU rV else capSumBody rV rU)) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] x y ∧
      y.regs rPos = ∑ v : Fin inst.n, if isRow then inst.cap u v else inst.cap v u := by
  let entry : Fin inst.n → ℕ := fun v => if isRow then inst.cap u v else inst.cap v u
  have hcap_le : ∀ v : Fin inst.n, entry v ≤ inst.maxCap := fun v => by
    dsimp only [entry]
    split_ifs <;> exact inst.cap_le_maxCap _ _
  let P (j : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.mem = x.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] x t ∧
    t.regs rPos = ∑ v ∈ Finset.univ.filter (fun v : Fin inst.n => v.val < j), entry v
  obtain ⟨y, hy_ex, hyc, hymem, hyfr, hypos⟩ :=
    exec_loop_count_zero w (if isRow then capSumBody rU rV else capSumBody rV rU) rV 6 P
      (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
      (fun j t hjlt hj ⟨htc, htmem, htfr, htpos⟩ => by
        let v : Fin inst.n := ⟨j, hjlt⟩
        have hnv : v ∉ Finset.univ.filter (fun z : Fin inst.n => z.val < j) := by simp [v]
        have hsum_le : t.regs rPos + entry v ≤ inst.n * inst.maxCap := by
          rw [htpos]
          exact fin_filter_insert_sum_le entry inst.maxCap hcap_le hjlt
        have htu : t.regs rU = u.val := (htfr.apply rU).trans hu
        have hf_pos : Fits w (t.regs rPos + entry v) :=
          fits_val_of_ex_bound hw (by nlinarith only [hsum_le])
        have hf_j1 : Fits w (j + 1) := fits_addr_of_le_2n hw (by omega)
        have _ := fits_addr hw le_rfl
        have hstep :
            ∃ t', ExecWithin w (if isRow then capSumBody rU rV else capSumBody rV rU) t t' 6 ∧
            CtxInv inst t' ∧ t'.mem = t.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] t t' ∧
            t'.regs rPos = t.regs rPos + entry v ∧ t'.regs rV = j + 1 := by
          cases isRow
          · dsimp only [entry] at hf_pos ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hf_pos ⊢
            have hcap_m : t.mem (2 + (j * inst.n + u.val)) = inst.cap v u := htc.mem_cap v u
            wram_exec [capSumBody, hj, htc.hrNOrig, htu, htc.hcTwo, hcap_m, htc.hcOne,
              hf_pos, hf_j1]
            exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp⟩
          · dsimp only [entry] at hf_pos ⊢
            simp only [↓reduceIte] at hf_pos ⊢
            have hcap_m : t.mem (2 + (u.val * inst.n + j)) = inst.cap u v := htc.mem_cap u v
            wram_exec [capSumBody, hj, htc.hrNOrig, htu, htc.hcTwo, hcap_m, htc.hcOne,
              hf_pos, hf_j1]
            exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp⟩
        obtain ⟨t', ht'ex, ht'c, ht'm, ht'fr, ht'pos, ht'v⟩ := hstep
        refine ⟨t', ht'ex, ⟨ht'c, ht'm.trans htmem, htfr.trans ht'fr, ?_⟩, ht'v⟩
        rw [ht'pos, Finset.filter_fin_lt_succ hjlt, Finset.sum_insert hnv, htpos]
        omega)
      hv ⟨hx, rfl, fun _ _ => rfl, by simp [hpos]⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hymem, hyfr, ?_⟩
  rw [hypos]
  congr 1
  exact Finset.filter_true_of_mem fun v _ => v.isLt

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
      t₁.mem = s₁.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] s₁ t₁ ∧ t₁.regs rPos = capSum)
    (hs₁_u : s₁.regs rU = k)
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
    (hrAcc_fr : rAcc ∉ ([rAddr, rAddr2, rPos, rV] : List (Fin 38)) := by decide)
    (hrOth_fr : rOth ∉ ([rAddr, rAddr2, rPos, rV] : List (Fin 38)) := by decide)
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
  obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_mem, ht₁_fr, ht₁_pos⟩ := hloop
  have ht₁_u : t₁.regs rU = k := (ht₁_fr.apply rU).trans hs₁_u
  have ht₁_rel := (ht₁_fr.apply rRel).trans hs₁_rel
  have ht₁_acc := ht₁_fr.apply rAcc hrAcc_fr
  have ht₁_oth := ht₁_fr.apply rOth hrOth_fr
  have ht₁_exr := (ht₁_fr.apply rEx).trans hs₁_exr
  let u : Fin inst.n := ⟨k, hlt⟩
  have hfilt_succ := Finset.filter_fin_lt_succ hlt
  have hu_not_filt : u ∉ Finset.univ.filter (fun z : Fin inst.n => z.val < k) := by simp [u]
  by_cases hlt_cap : capSum < (inst.balance u).natAbs
  · have hbr_t := ExecWithin.branch_pos (cond := .lt rPos rEx)
      (neg := ram[ rAcc ← rAcc + rEx ])
      (by
        simp only [Cond.holds_lt, ht₁_pos, ht₁_exr]
        exact hlt_cap)
      (exec_zero_reg w ht₁_c rRel)
    have hnot_le : ¬ (inst.balance u).natAbs ≤ capSum := not_le.mpr hlt_cap
    refine ⟨t₁.set rRel 0, (ht₁_ex.seq hbr_t).mono (by omega),
      by ctxPreserve, ht₁_mem, by wram_simp [ht₁_u],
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
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using
            capSumLoop_spec inst hw ⟨k, hlt⟩ false hs₁_ctx hs₁_u hs₁_pos hs₁_v)
      hs₁_u hs₁_rel hs₁_rc hs₁_del hs₁_exr hsum_neg_le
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
      (by simpa only [↓reduceIte] using
            capSumLoop_spec inst hw ⟨k, hlt⟩ true hs₁_ctx hs₁_u hs₁_pos hs₁_v)
      hs₁_u hs₁_rel hs₁_del hs₁_rc hs₁_exr hsum_pos_le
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
  have hpre : ∃ s₁, ExecWithin w balCheckPre s s₁ 6 ∧
      CtxInv inst s₁ ∧ s₁.mem = s.mem ∧ s₁.regs rU = k ∧
      s₁.regs rRel = s.regs rRel ∧ s₁.regs rDelta = s.regs rDelta ∧ s₁.regs rRc = s.regs rRc ∧
      s₁.regs rEx = (inst.balance u).natAbs ∧
      s₁.regs rCur = (if inst.balance u < 0 then 1 else 0) ∧
      s₁.regs rPos = 0 ∧ s₁.regs rV = 0 := by
    wram_exec [balCheckPre, hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero,
      Signed.encode_div_two, Signed.encode_mod_two, hf_ibk, hf_mag, hf_sgn]
    exact ⟨by ctxPreserve, rfl, by wram_simp [hk], by wram_simp, by wram_simp, by wram_simp,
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
  have hinc := exec_inc_reg hs₂_c rU hs₂_u hf_k1
  exact ⟨s₂.set rU (k + 1), (hs₁_ex.seq (hs₂_ex.seq hinc)).mono (by omega),
    by ctxPreserve, hs₂_mem.trans hs₁_mem, by wram_simp, by wram_simp [hs₂_rel],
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

private theorem balCheckFin_spec {x₂ : Data 38} (hx₂_c : CtxInv inst x₂)
    (hx₂_rel : x₂.regs rRel = if ∀ u : Fin inst.n, balOkVertex inst u then 1 else 0)
    (hx₂_del : x₂.regs rDelta = ∑ u : Fin inst.n, posBalPart inst u)
    (hx₂_rc : x₂.regs rRc = ∑ u : Fin inst.n, negBalPart inst u) :
    ∃ y, ExecWithin w balCheckFin x₂ y 3 ∧ CtxInv inst y ∧ y.mem = x₂.mem ∧
      y.regs rRel = if balanceCheck inst = true then 1 else 0 := by
  by_cases hdeq : x₂.regs rDelta = x₂.regs rRc
  · refine ⟨x₂.set rRel (x₂.regs rRel),
      (ExecWithin.branch_pos (by simp [Cond.holds_eq, hdeq])
        (ExecWithin.copy (d := rRel) (s := rRel))).mono (by omega),
      by ctxPreserve, rfl, ?_⟩
    rw [Data.set_regs_self, hx₂_rel]
    by_cases hall : ∀ u : Fin inst.n, balOkVertex inst u
    · have htot : (∑ u : Fin inst.n, inst.balance u) = 0 :=
        (sum_posBalPart_eq_negBalPart_iff inst hall).mp (hx₂_del.symm.trans (hdeq.trans hx₂_rc))
      have hbc : balanceCheck inst = true := decide_eq_true ⟨htot, hall⟩
      rw [ite_eq_left hall, ite_eq_left hbc]
    · have hbc : balanceCheck inst = false := decide_eq_false fun h => hall h.2
      rw [ite_eq_right hall, ite_eq_right (by simp [hbc])]
  · refine ⟨x₂.set rRel 0,
      (ExecWithin.branch_neg (by simp [Cond.holds_eq, hdeq])
        (exec_zero_reg w hx₂_c rRel)).mono (by omega),
      by ctxPreserve, rfl, ?_⟩
    rw [Data.set_regs_self]
    have hbc : balanceCheck inst = false := decide_eq_false fun ⟨h0, hall⟩ =>
      hdeq (hx₂_del.trans (((sum_posBalPart_eq_negBalPart_iff inst hall).mpr h0).trans hx₂_rc.symm))
    simp [hbc]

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
  have hinit : ∃ x₁, ExecWithin w balCheckInit x x₁ 4 ∧ BInv 0 x₁ ∧ x₁.regs rU = 0 := by
    wram_exec [balCheckInit, hx.hcOne, hx.hcZero]
    refine ⟨⟨by ctxPreserve, rfl, by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self]⟩, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_B, hx₁_u⟩ := hinit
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
  rw [show (if ∀ u : Fin inst.n, u.val < inst.n → balOkVertex inst u then 1 else 0) =
      if ∀ u : Fin inst.n, balOkVertex inst u then 1 else 0 by simp only [hrel_iff]] at hx₂_rel
  obtain ⟨y, hy_ex, hy_ctx, hy_mem, hy_rel⟩ := balCheckFin_spec inst hx₂_c hx₂_rel hx₂_del hx₂_rc
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq hy_ex)).mono ?_, hy_ctx, hy_mem.trans hx₂_mem, hy_rel⟩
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
      refine ⟨⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsrc],
        fun i hi => by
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
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (loop2DCode rNOrig phase1CopyRowBody) x y
        (11 * inst.n * inst.n + 6 * inst.n + 3) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ a, scCostAddr inst.n ≤ a → y.mem a = x.mem a) ∧
      ∀ u v : Fin (inst.n + 1),
        y.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
          if hu : u.val < inst.n then
            if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
          else 0 := by
  let P (ku kv : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧ t.regs rTwoN = 2 * (inst.n + 1) ∧
    (∀ a, scCostAddr inst.n ≤ a → t.mem a = x.mem a) ∧
    ∀ u v : Fin (inst.n + 1),
      t.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : (u.val < ku ∨ (u.val = ku ∧ v.val < kv)) ∧ u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu.2⟩ ⟨v.val, hv⟩ else 0
        else 0
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hyge, hycap⟩ :=
    exec_loop_2d w hw (rLim := rNOrig) (bound := inst.n) (Nat.le_succ _) phase1CopyRowBody 9 P
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.1.hrNOrig)
      (fun s ⟨hsc, hsn, hs2n, hsge, hscap⟩ =>
        ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], hsge, hscap⟩)
      (fun _ s _ _ ⟨hsc, hsn, hs2n, hsge, hscap⟩ =>
        ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], hsge, hscap⟩)
      (fun ku kv t hult hvlt htu hkv ⟨htc, htn, ht2n, htge, htcap⟩ => by
        have _ := fits_addr hw le_rfl
        have hlt_sq : ku * (inst.n + 1) + kv < (inst.n + 1) * (inst.n + 1) :=
          List.mul_add_lt_sq (by omega : ku < inst.n + 1) (by omega : kv < inst.n + 1)
        have hf6 : Fits w (capAddr inst.n + (ku * (inst.n + 1) + kv)) :=
          fits_capAddr_add hw hlt_sq.le
        wram_exec [phase1CopyRowBody, htu, htc.hrNOrig, hkv, htc.hcTwo,
          htc.mem_cap ⟨ku, hult⟩ ⟨kv, hvlt⟩, htn, htc.hbaseCap, htc.hcOne, hf6]
        refine ⟨⟨by ctxPreserve, by wram_simp [htn], by wram_simp [ht2n],
          fun a ha => by
            have hne : a ≠ capAddr inst.n + (ku * (inst.n + 1) + kv) := by wram_omega
            rw [Data.set_mem, Data.write_mem_of_ne hne]
            exact htge a ha,
          fun u v => by
            by_cases heq : u.val = ku ∧ v.val = kv
            · rcases heq with ⟨hu_eq, hv_eq⟩
              rw [Data.set_mem, hu_eq, hv_eq, Data.write_mem_self]
              simp [hult, hvlt]
            · have hne := rowMajor_ne_of_ne (by omega : ku < inst.n + 1)
                (by omega : kv < inst.n + 1) heq
              rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
              have hm := htcap u v
              simp only [Data.set_mem, hm]
              by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
                split_ifs <;> first | rfl | omega⟩, by wram_simp [htu], by wram_simp⟩)
      (fun ku t hult _ ⟨htc, htn, ht2n, htge, htcap⟩ =>
        ⟨by ctxPreserve, by wram_simp [htn], by wram_simp [ht2n], htge, fun u v => by
          have hm := htcap u v
          simp only [Data.set_mem, hm]
          by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
            split_ifs <;> first | rfl | omega⟩)
      ⟨hx, hrN, hrTwoN, fun _ _ => rfl, fun u v => by simp [hcap0 u v]⟩
  refine ⟨y, hy_ex.mono ?_, hyc, hyn, hy2n, hyge, fun u v => ?_⟩
  · ring_nf
    omega
  · simpa only [Nat.not_lt_zero, and_false, or_false, and_self] using hycap u v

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

private theorem phase1Art_write_mem {k : ℕ} (hlt : k < inst.n) (isPos : Bool)
    (hbal : if isPos then 0 < inst.balance ⟨k, hlt⟩ else inst.balance ⟨k, hlt⟩ < 0)
    {mem : ℕ → ℕ}
    (hfl : ∀ u w' : Fin (inst.n + 1), mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hcap : ∀ u w' : Fin (inst.n + 1),
      mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hcost : ∀ u w' : Fin (inst.n + 1),
      mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w') :
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n (cond isPos inst.n k) (cond isPos k inst.n)
          (inst.balance ⟨k, hlt⟩).natAbs (2 * (inst.n + 2) + 1) mem
        (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n (cond isPos inst.n k) (cond isPos k inst.n)
          (inst.balance ⟨k, hlt⟩).natAbs (2 * (inst.n + 2) + 1) mem
        (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n (cond isPos inst.n k) (cond isPos k inst.n)
          (inst.balance ⟨k, hlt⟩).natAbs (2 * (inst.n + 2) + 1) mem
        (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
          phase1CostFn inst (k + 1) u w') := by
  set r_w := cond isPos inst.n k
  set c_w := cond isPos k inst.n
  have hr_w : r_w < inst.n + 1 := by
    cases isPos
    · exact Nat.lt_succ_of_lt hlt
    · exact Nat.lt_succ_self _
  have hc_w : c_w < inst.n + 1 := by
    cases isPos
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt hlt
  have hcell : ∀ u w' : Fin (inst.n + 1),
      (u.val = r_w ∧ w'.val = c_w →
        (inst.balance ⟨k, hlt⟩).natAbs = phase1CapFn inst (k + 1) u w' ∧
        2 * (inst.n + 2) + 1 = phase1CostFn inst (k + 1) u w') ∧
      (¬ (u.val = r_w ∧ w'.val = c_w) →
        phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
        phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w') := fun u w' => by
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte, r_w, c_w, Bool.cond_false] at hbal ⊢
      exact ⟨fun ⟨hu, hw'⟩ => ⟨by
          rw [show (inst.balance ⟨k, hlt⟩).natAbs = (-inst.balance ⟨k, hlt⟩).toNat by omega]
          simp [phase1CapFn, hu, hw', hlt, hbal], by simp [phase1CostFn, hu, hw', hlt, hbal]⟩,
        fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h3⟩ => by omega)
          (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)⟩
    · simp only [↓reduceIte, r_w, c_w, Bool.cond_true] at hbal ⊢
      exact ⟨fun ⟨hu, hw'⟩ => ⟨by
          rw [show (inst.balance ⟨k, hlt⟩).natAbs = (inst.balance ⟨k, hlt⟩).toNat by omega]
          simp [phase1CapFn, hu, hw', hlt, hbal], by simp [phase1CostFn, hu, hw', hlt, hbal]⟩,
        fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)
          (fun ⟨_, _, h3⟩ => by omega)⟩
  have hlt_off := List.mul_add_lt_sq hr_w hc_w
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
      · rw [heq.1, heq.2, Function.update_self]
        exact (heq_case heq).1
      · have hne := rowMajor_ne_of_ne hr_w hc_w heq
        rw [Function.update_of_ne (by omega), hcap u w']
        exact (hne_case heq).1,
    fun u w' => by
      obtain ⟨heq_case, hne_case⟩ := hcell u w'
      dsimp only [phase1ArtWriteMem]
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rw [heq.1, heq.2, Function.update_self]
        exact (heq_case heq).2
      · update_simp [rowMajor_ne_of_ne hr_w hc_w heq, hlt_off]
        rw [hcost u w']
        exact (hne_case heq).2⟩

private theorem phase1CapCost_eq_phase1Network (u v : Fin (inst.n + 1)) :
    phase1CapFn inst inst.n u v = (phase1Network inst).cap u v ∧
    phase1CostFn inst inst.n u v =
      Signed.encode ((scaledNetwork (phase1Network inst)).cost u v) := by
  have henc : Signed.encode (((inst.n + 1 + 1 : ℕ) : ℤ) * (-1)) = 2 * (inst.n + 2) + 1 := by
    have hmul : ((inst.n + 1 + 1 : ℕ) : ℤ) * (-1) = -((inst.n + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    have hneg : -((inst.n + 2 : ℕ) : ℤ) < 0 := by omega
    rw [hmul]
    simp only [Signed.encode, hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨by by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simp [phase1CapFn, phase1Network, hu, hv], ?_⟩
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

private theorem phase1ArtBody_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {k : ℕ} (hlt : k < inst.n) {s : Data 38} (hsc : CtxInv inst s)
    (hsn : s.regs rN = inst.n + 1) (hs2n : s.regs rTwoN = 2 * (inst.n + 1))
    (hsdel : s.regs rDelta = 2 * (inst.n + 2) + 1) (hk : s.regs rV = k)
    (hsfl : ∀ u w' : Fin (inst.n + 1),
      s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hscap : ∀ u w' : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hscost : ∀ u w' : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w') :
    ∃ s', ExecWithin w phase1ArtBody s s' 18 ∧
      CtxInv inst s' ∧ s'.regs rN = inst.n + 1 ∧ s'.regs rTwoN = 2 * (inst.n + 1) ∧
      s'.regs rDelta = 2 * (inst.n + 2) + 1 ∧ s'.regs rV = k + 1 ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
          phase1CostFn inst (k + 1) u w') := by
  let v : Fin inst.n := ⟨k, hlt⟩
  have hbal_mem : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance v) := hsc.mem_bal v
  obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin v
  have _ := fits_addr hw le_rfl
  unfold phase1ArtBody
  rcases lt_trichotomy (inst.balance v) 0 with hneg | hbal0 | hpos
  · have hmag_pos : 0 < (inst.balance v).natAbs := by omega
    wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn,
      hsc.hbaseCap, hsc.hbaseScCost, hsdel, hsc.hcOne,
      Signed.encode_div_two, Signed.encode_mod_two, hneg, hmag_pos, hf_ibk, hf_mag, hf_sgn,
      fits_capAddr_add hw (by nlinarith only [hlt] : k * (inst.n + 1) + inst.n ≤ _),
      fits_scCostAddr_add hw (by nlinarith only [hlt] : k * (inst.n + 1) + inst.n ≤ _)]
    obtain ⟨hfl', hcap', hcost'⟩ := phase1Art_write_mem inst hlt false hneg hsfl hscap hscost
    exact ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
      by wram_simp,
      by simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_false] using hfl',
      by simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_false] using hcap',
      by simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_false] using hcost'⟩
  · have hnot_neg : ¬ inst.balance v < 0 := by omega
    have hmag0 : (inst.balance v).natAbs = 0 := by simp [hbal0]
    wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hcOne,
      Signed.encode_div_two, Signed.encode_mod_two, hnot_neg, hmag0, hf_ibk, hf_mag, hf_sgn]
    have hcell0 (u w' : Fin (inst.n + 1)) :=
      phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h⟩ => by simp [v, hbal0] at h)
        (fun ⟨_, _, h⟩ => by simp [v, hbal0] at h)
    refine ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
      by wram_simp, hsfl,
      fun u w' => by simpa only [Data.set_mem, hscap u w'] using (hcell0 u w').1,
      fun u w' => by simpa only [Data.set_mem, hscost u w'] using (hcell0 u w').2⟩
  · have hmag_pos : 0 < (inst.balance v).natAbs := by omega
    have hnot_neg : ¬ inst.balance v < 0 := by omega
    wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn,
      hsc.hbaseCap, hsc.hbaseScCost, hsdel, hsc.hcOne,
      Signed.encode_div_two, Signed.encode_mod_two, hnot_neg, hmag_pos, hf_ibk, hf_mag, hf_sgn,
      fits_capAddr_add hw (by nlinarith only [hlt] : inst.n * (inst.n + 1) + k ≤ _),
      fits_scCostAddr_add hw (by nlinarith only [hlt] : inst.n * (inst.n + 1) + k ≤ _)]
    obtain ⟨hfl', hcap', hcost'⟩ := phase1Art_write_mem inst hlt true hpos hsfl hscap hscost
    exact ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
      by wram_simp,
      by simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_true] using hfl',
      by simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_true] using hcap',
      by simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_true] using hcost'⟩

private theorem phase1ArtLoop_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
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
    exec_loop_count_zero w phase1ArtBody rV 18 P (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsdel, hsfl, hscap, hscost⟩ => by
      obtain ⟨s', hs'_ex, hs'_c, hs'_n, hs'_2n, hs'_del, hs'_v, hs'_fl, hs'_cap, hs'_cost⟩ :=
        phase1ArtBody_spec inst hw hin hlt hsc hsn hs2n hsdel hk hsfl hscap hscost
      exact ⟨s', hs'_ex, ⟨hs'_c, hs'_n, hs'_2n, hs'_del, hs'_fl, hs'_cap, hs'_cost⟩, hs'_v⟩)
    hrV ⟨hx, hrN, hrTwoN, hrDel, hflow0,
      fun u v => by simpa [phase1CapFn] using hcap0 u v,
      fun u v => by simpa [phase1CostFn] using hcost0 u v⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hyn, hy2n, ⟨fun u v => ?_, fun u v => ?_, hyfl⟩⟩
  · exact (hycap u v).trans (phase1CapCost_eq_phase1Network inst u v).1
  · exact (hycost u v).trans (phase1CapCost_eq_phase1Network inst u v).2

theorem phase1PrepCode_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w phase1PrepCode x y
        (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  have _ := fits_addr hw le_rfl
  have h1 : ∃ x₁, ExecWithin w phase1PrepInit x x₁ 4 ∧ CtxInv inst x₁ ∧
      x₁.regs rN = inst.n + 1 ∧ x₁.regs rTwoN = 2 * (inst.n + 1) ∧
      x₁.regs rRc = (inst.n + 1) * (inst.n + 1) ∧ x₁.regs rIdx = 0 := by
    wram_exec [phase1PrepInit, hx.hrNOrig, hx.hcOne, hx.hcZero,
      show inst.n + 1 + (inst.n + 1) = 2 * (inst.n + 1) by omega]
    exact ⟨by ctxPreserve, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rc, hx₁_idx⟩ := h1
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_z⟩ :=
    phase1ZeroLoop_spec inst hw hx₁_c hx₁_n hx₁_2n hx₁_rc hx₁_idx
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, hx₃_2n, hx₃_ge, hx₃_cap⟩ :=
    phase1CopyLoop_spec inst hw hx₂_c hx₂_n hx₂_2n
      fun u v => (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).1
  have h4 : ∃ x₄, ExecWithin w phase1ArtInit x₃ x₄ 4 ∧ CtxInv inst x₄ ∧ x₄.mem = x₃.mem ∧
      x₄.regs rN = inst.n + 1 ∧ x₄.regs rTwoN = 2 * (inst.n + 1) ∧
      x₄.regs rDelta = 2 * (inst.n + 2) + 1 ∧ x₄.regs rV = 0 := by
    wram_exec [phase1ArtInit, hx₃_n, hx₃_c.hcOne, hx₃_c.hcZero,
      show inst.n + 1 + 1 = inst.n + 2 by omega,
      show inst.n + 2 + (inst.n + 2) = 2 * (inst.n + 2) by omega]
    exact ⟨by ctxPreserve, rfl, by wram_simp [hx₃_n], by wram_simp [hx₃_2n],
      by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_v⟩ := h4
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep⟩ :=
    phase1ArtLoop_spec inst hw hin hx₄_c hx₄_n hx₄_2n hx₄_del hx₄_v
      (fun u v => by
        rw [hx₄_mem]
        exact hx₃_cap u v)
      (fun u v => by
        rw [hx₄_mem, hx₃_ge _ (by omega)]
        exact (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).2.1)
      (fun u v => by
        rw [hx₄_mem, hx₃_ge _ (by wram_omega)]
        exact (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).2.2)
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex)))).mono ?_,
    hy_c, hy_n, hy_2n, hy_rep⟩
  nlinarith only []

private theorem checkArcSatCode_spec (hw : Fits w inst.wordBound)
    {f : Pseudoflow (phase1Network inst)} {rRow rCol : Fin 38}
    (a b : Fin (inst.n + 1)) (P : Prop) [Decidable P]
    {s : Data 38} (hsc : CtxInv inst s)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f s.mem)
    (hsn : s.regs rN = inst.n + 1) (hrow : s.regs rRow = a.val) (hcol : s.regs rCol = b.val)
    (hrel : s.regs rRel = if P then 1 else 0) (hcol_ne : rCol ≠ rIdx := by decide) :
    ∃ s', ExecWithin w (checkArcSatCode rRow rCol) s s' 9 ∧
      CtxInv inst s' ∧ s'.mem = s.mem ∧ RegFrame [rIdx, rAddr, rAddr2, rEx, rRel] s s' ∧
      s'.regs rRel = if P ∧ f.toFun a b = (phase1Network inst).cap a b then 1 else 0 := by
  have hlt := List.mul_add_lt_sq a.isLt b.isLt
  have hf1 : Fits w (a.val * (inst.n + 1)) := fits_addr_of_le_sq hw (by omega)
  have hf2 : Fits w (a.val * (inst.n + 1) + b.val) := fits_addr_of_le_sq hw hlt.le
  have hf3 : Fits w (flowAddr inst.n + (a.val * (inst.n + 1) + b.val)) :=
    fits_flowAddr_add hw hlt.le
  have hf4 : Fits w (capAddr inst.n + (a.val * (inst.n + 1) + b.val)) := fits_capAddr_add hw hlt.le
  unfold checkArcSatCode
  by_cases hsat : f.toFun a b = (phase1Network inst).cap a b
  · wram_exec [hrow, hsn, hcol, hcol_ne, hsc.hbaseFlow, hrep.hflow a b, hsc.hbaseCap,
      hrep.hcap a b, hsat, hf1, hf2, hf3, hf4]
    refine ⟨by ctxPreserve, rfl, by regFrame, ?_⟩
    wram_simp [hrel, hsat]
  · wram_exec [hrow, hsn, hcol, hcol_ne, hsc.hbaseFlow, hrep.hflow a b, hsc.hbaseCap,
      hrep.hcap a b, hsc.hcZero, hsat, hf1, hf2, hf3, hf4]
    refine ⟨by ctxPreserve, rfl, by regFrame, ?_⟩
    simp [hsat]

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
    refine ⟨⟨by ctxPreserve, rfl, by wram_simp [hrN], ?_⟩, by wram_simp⟩
    wram_simp
    simp
  obtain ⟨x₁, hx₁_ex, hx₁_P, hx₁_v⟩ := hinit
  obtain ⟨y, hy_ex, hyc, hymem, hyn, hyrel⟩ := exec_loop_count_zero w phase1SatCheckBody rV 20 P
    (fun _ _ ⟨hc, _⟩ => hc.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsmem, hsn, hsrel⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      obtain ⟨s₁, hs₁_ex, hs₁_c, hs₁_mem, hs₁_fr, hs₁_rel⟩ :=
        checkArcSatCode_spec inst hw (rRow := rNOrig) (rCol := rV) (Fin.last inst.n) v.castSucc
          (∀ z : Fin inst.n, z.val < k → satAt z) hsc (hsmem.symm ▸ hrep) hsn hsc.hrNOrig hk hsrel
      obtain ⟨s₂, hs₂_ex, hs₂_c, hs₂_mem, hs₂_fr, hs₂_rel⟩ :=
        checkArcSatCode_spec inst hw (rRow := rV) (rCol := rNOrig) v.castSucc (Fin.last inst.n)
          ((∀ z : Fin inst.n, z.val < k → satAt z) ∧
            f.toFun (Fin.last inst.n) v.castSucc =
              (phase1Network inst).cap (Fin.last inst.n) v.castSucc)
          hs₁_c ((hs₁_mem.trans hsmem).symm ▸ hrep) ((hs₁_fr.apply rN).trans hsn)
          ((hs₁_fr.apply rV).trans hk) hs₁_c.hrNOrig hs₁_rel
      have hs₂_v : s₂.regs rV = k := (hs₂_fr.apply rV).trans ((hs₁_fr.apply rV).trans hk)
      have hinc := exec_inc_reg hs₂_c rV hs₂_v (fits_addr_of_le_2n hw (by omega))
      have hiff : ((∀ z : Fin inst.n, z.val < k → satAt z) ∧
            f.toFun (Fin.last inst.n) v.castSucc =
              (phase1Network inst).cap (Fin.last inst.n) v.castSucc) ∧
          f.toFun v.castSucc (Fin.last inst.n) =
            (phase1Network inst).cap v.castSucc (Fin.last inst.n) ↔
          ∀ z : Fin inst.n, z.val < k + 1 → satAt z := by
        constructor
        · rintro ⟨⟨hp, h1⟩, h2⟩
          exact (forall_fin_lt_succ_iff (P := satAt) hlt ⟨h1, h2⟩).mp hp
        · intro hall
          exact ⟨⟨fun z hz => hall z (by omega), (hall v (by simp [v])).1⟩,
            (hall v (by simp [v])).2⟩
      refine ⟨s₂.set rV (k + 1), (hs₁_ex.seq (hs₂_ex.seq hinc)).mono (by omega),
        ⟨by ctxPreserve, hs₂_mem.trans (hs₁_mem.trans hsmem),
          by wram_simp [(hs₂_fr.apply rN).trans ((hs₁_fr.apply rN).trans hsn)], ?_⟩,
        by wram_simp⟩
      rw [Data.set_regs_of_ne (by decide), hs₂_rel]
      simp only [hiff])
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
  refine ⟨by ctxPreserve, by wram_simp [htn], by wram_simp [htu], by wram_simp [htv], by wram_simp,
    fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · by_cases heq : u.val = ku ∧ v.val = kv
    · obtain rfl : u = u₀ := Fin.ext heq.1
      obtain rfl : v = v₀ := Fin.ext heq.2
      refine ⟨by rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
          Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_self],
        by rw [Data.write_mem_self]⟩
    · have hne := rowMajor_ne_of_ne hult hvlt heq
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
  refine ⟨by ctxPreserve, by wram_simp [ht₁_n], by wram_simp [ht₁_u], by wram_simp,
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
      · have hne := rowMajor_ne_of_ne hult hvlt heq
        rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
        simpa only [Data.set_mem] using ht₁_sc u v (by omega)
  · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
    simpa only [Data.set_mem] using ht₁_todo u v huv

theorem phase2PrepCode_spec (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    {f₁ : Pseudoflow (phase1Network inst)} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f₁ x.mem) :
    ∃ y, ExecWithin w phase2PrepCode x y (26 * inst.n * inst.n + 10 * inst.n + 8) ∧
      CtxInv inst y ∧ y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n ∧
      WorkRep inst.n inst.n inst.toCostNetwork (restrictPhase1Pseudoflow inst f₁) y.mem := by
  set f₀ : Pseudoflow inst.toCostNetwork := restrictPhase1Pseudoflow inst f₁
  let P (ku kv : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧
    (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
    (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v)
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_done, _⟩ :=
    exec_loop_2d w hw (rLim := rNOrig) (bound := inst.n) (Nat.le_succ _) phase2CompactRowBody 24 P
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.1.hrNOrig)
      (fun s ⟨hsc, hsn, hs_d, hs_t⟩ => ⟨by ctxPreserve, by wram_simp [hsn], hs_d, hs_t⟩)
      (fun _ s _ _ ⟨hsc, hsn, hs_d, hs_t⟩ => ⟨by ctxPreserve, by wram_simp [hsn], hs_d, hs_t⟩)
      (fun ku kv t hult hvlt htu hkv ⟨htc, htn, ht_done, ht_todo⟩ => by
        obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_u, ht₁_v, ht₁_idx, ht₁_fc, ht₁_sc, ht₁_todo⟩ :=
          phase2CompactFlowPart_spec inst hw hult hvlt htc htn htu hkv ht_done ht_todo
        obtain ⟨t', ht'_ex, ht'_c, ht'_n, ht'_u, ht'_v, ht'_done, ht'_todo⟩ :=
          phase2ScaleCostPart_spec inst hw hn hult hvlt ht₁_c ht₁_n ht₁_u ht₁_v ht₁_idx
            ht₁_fc ht₁_sc ht₁_todo
        exact ⟨t', (ht₁_ex.seq ht'_ex).mono (by omega),
          ⟨ht'_c, ht'_n, ht'_done, ht'_todo⟩, ht'_u, ht'_v⟩)
      (fun ku t _ _ ⟨htc, htn, ht_done, ht_todo⟩ =>
        ⟨by ctxPreserve, by wram_simp [htn],
          fun u v huv => ht_done u v (by
            have hv := v.isLt
            omega),
          fun u v huv => ht_todo u v (Or.inl (by omega))⟩)
      ⟨hx, hrN, fun _ _ h => by omega, fun u v _ => hrep.hflow u.castSucc v.castSucc⟩
  have hf_2n : Fits w (2 * inst.n) := fits_addr_of_le_2n hw (by omega)
  have htail : ∃ y, ExecWithin w phase2PrepTail x₁ y 2 ∧ CtxInv inst y ∧ y.mem = x₁.mem ∧
      y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n := by
    wram_exec [phase2PrepTail, hx₁_c.hrNOrig, show inst.n + inst.n = 2 * inst.n by omega, hf_2n]
    exact ⟨by ctxPreserve, rfl, by wram_simp, by wram_simp⟩
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_n, hy_2n⟩ := htail
  refine ⟨y, (hx₁_ex.seq hy_ex).mono ?_, hy_c, hy_n, hy_2n,
    ⟨fun u v => hy_mem ▸ (hx₁_done u v (Or.inl u.isLt)).2.1,
     fun u v => hy_mem ▸ (hx₁_done u v (Or.inl u.isLt)).2.2,
     fun u v => hy_mem ▸ (hx₁_done u v (Or.inl u.isLt)).1⟩⟩
  have hmul : inst.n * (inst.n * (24 + 2) + 6) = 26 * inst.n * inst.n + 6 * inst.n := by ring
  omega

end Phase2Prep

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
