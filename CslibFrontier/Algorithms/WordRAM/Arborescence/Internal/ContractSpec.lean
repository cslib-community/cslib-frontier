/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.CoreProg
public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.ReducedCost
public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.BasicSpec
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Specification for `contractTablesProg` (internal)

Proves cell-by-cell equivalence, admissibility, `O(n²)` memory cost, and table correspondence
between `contractTablesProg` and `(contractAdjTable, contractReducedCostTable)`.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

attribute [local wram_arith] curAdjBase curCostBase nextAdjBase nextCostBase
  frameBase frameParentBase frameMaskBase frameBEntryBase frameBExitBase wsSize WsFits

@[local region_simps]
private abbrev nextRowRegion (ws n u : ℕ) : Set ℕ :=
  Set.Ico (nextAdjBase ws n + u * n) (nextAdjBase ws n + u * n + n) ∪
    Set.Ico (nextCostBase ws n + u * n) (nextCostBase ws n + u * n + n)

@[local region_simps]
private abbrev nextTablesRegion (ws n : ℕ) : Set ℕ :=
  Set.Ico (nextAdjBase ws n) (nextCostBase ws n + n * n)

private structure ContractInputs {n : ℕ} (ws k : ℕ) (a : AdjTable n) (c : CostTable ℤ n)
    (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (s : Memory.State) : Prop where
  adj : ∀ x y : Fin n,
    s.mem (curAdjBase ws n + x.val * n + y.val) = if a[x.val][y.val] then 1 else 0
  cost : ∀ x y : Fin n,
    s.mem (curCostBase ws n + x.val * n + y.val) = Signed.encode c[x.val][y.val]
  mask : ∀ y : Fin n,
    s.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0
  parent : ∀ x : Fin n,
    s.mem (frameParentBase ws n k + x.val) = (f[x.val]).val
  bEntry : ∀ x : Fin n,
    s.mem (frameBEntryBase ws n k + x.val) = optFinIdx bEntry[x.val]
  bExit : ∀ y : Fin n,
    s.mem (frameBExitBase ws n k + y.val) = optFinIdx bExit[y.val]

private theorem ContractInputs.of_modifies {n ws k : ℕ} {a : AdjTable n} {c : CostTable ℤ n}
    {f : ParentTable n} {inCycle : Vector Bool n} {bEntry bExit : Vector (Option (Fin n)) n}
    {s₀ s : Memory.State} {S : Set ℕ}
    (h : ContractInputs ws k a c f inCycle bEntry bExit s₀)
    (hk : k < n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hmod : Memory.Modifies S s₀ s)
    (hS : S ⊆ nextTablesRegion ws n := by region_omega) :
    ContractInputs ws k a c f inCycle bEntry bExit s := by
  have hfr := frame_le_frames hk
  have hmem := (hmod.mono hS).2
  refine ⟨fun x y => (hmem _ ?_ ?_).trans (h.adj x y),
    fun x y => (hmem _ ?_ ?_).trans (h.cost x y),
    fun y => (hmem _ ?_ ?_).trans (h.mask y),
    fun x => (hmem _ ?_ ?_).trans (h.parent x),
    fun x => (hmem _ ?_ ?_).trans (h.bEntry x),
    fun y => (hmem _ ?_ ?_).trans (h.bExit y)⟩
  all_goals
    try have := List.mul_add_lt_sq x.isLt y.isLt
    region_omega

private theorem fits_contractReducedCost {w n B_k : ℕ} (a : AdjTable n) (c : CostTable ℤ n)
    (f : ParentTable n) (inCycle : Vector Bool n) (bEntry bExit : Vector (Option (Fin n)) n)
    (x0 : Fin n) (hfit_diff : Fits w (4 * B_k + 2))
    (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) (u col : Fin n) :
    Fits w (Signed.encode
      (contractReducedCostTable a c f inCycle bEntry bExit x0)[u.val][col.val]) := by
  have habs := contractReducedCostTable_natAbs_le a c f inCycle bEntry bExit x0 hB u col
  unfold Signed.encode
  exact hfit_diff.of_le (by split_ifs <;> linarith only [habs])

private theorem contractCostCellProg_eval {w n ws k B_k : ℕ} (r x0 u col : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (s : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s.frontier)
    (hfit_diff : Fits w (4 * B_k + 2))
    (hin : ContractInputs ws k a c f inCycle bEntry bExit s)
    (hB : ∀ x y : Fin n, (c[x.val][y.val]).natAbs ≤ B_k) :
    let q : ContractRowArgs × ℕ := (⟨n, r.val, x0.val, u.val, ws, k⟩, col.val)
    let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
    ContractRowStepSafe w q s ∧
      Memory.FramedTriple w s (contractCostCellProg q) 10 {nextCostBase ws n + u.val * n + col.val}
        fun res t => res = () ∧
          t = ⟨Function.update s.mem (nextCostBase ws n + u.val * n + col.val)
            (Signed.encode c'[u.val][col.val]), s.frontier⟩ := by
  have hcell_uc := List.mul_add_lt_sq u.isLt col.isLt
  have hfr_le := frame_le_frames hk
  refine ⟨⟨u.isLt, col.isLt, hk, hws, fun _ _ _ hbx_lt => ?_⟩, ?_⟩
  · rw [hin.bExit col] at hbx_lt ⊢
    cases hb_case : bExit[col.val] with
    | none => simp [hb_case, optFinIdx] at hbx_lt
    | some xs =>
      simp only [optFinIdx]
      rw [hin.parent xs, hin.cost xs col, hin.cost xs f[xs.val],
        Signed.encode_div_two, Signed.encode_div_two]
      have h1b := hB xs col
      have h2b := hB xs f[xs.val]
      refine ⟨(f[xs.val]).isLt, ?_, hfit_diff.of_le (by linarith only [h1b, h2b])⟩
      unfold Signed.encode
      exact hfit_diff.of_le (by split_ifs <;> linarith only [h2b])
  · unfold contractCostCellProg
    dsimp only
    have hfit_c' := fits_contractReducedCost a c f inCycle bEntry bExit x0 hfit_diff hB u col
    let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
    let Q : Unit → Memory.State → Prop := fun res t => res = () ∧
      t = ⟨Function.update s.mem (nextCostBase ws n + u.val * n + col.val)
        (Signed.encode c'[u.val][col.val]), s.frontier⟩
    change Memory.FramedTriple w s _ 10 _ Q
    have hwrite {cost v : ℕ} (hv : v = Signed.encode c'[u.val][col.val]) :
        Memory.FramedTriple w s (Memory.write (nextCostBase ws n + u.val * n + col.val) v)
          (cost + 1) {nextCostBase ws n + u.val * n + col.val} Q := by
      subst hv
      exact (Memory.FramedTriple.write (by region_omega) hfit_c' rfl ⟨rfl, rfl⟩).mono
        (Nat.le_add_left 1 cost) fun _ _ => id
    have hzero (h0 : c'[u.val][col.val] = 0) :
        Memory.FramedTriple w s
          (pure 0 >>= Memory.write (nextCostBase ws n + u.val * n + col.val))
          4 {nextCostBase ws n + u.val * n + col.val} Q :=
      hwrite (cost := 3) (by simp [h0, Signed.encode])
    repeat' refine Memory.FramedTriple.read_bind (by region_omega) ?_
    rw [hin.mask u, hin.mask col, hin.adj u col, hin.cost u col, hin.bEntry u, hin.bExit col]
    cases huC : inCycle[u.val]
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
      cases hwC : inCycle[col.val]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
        cases ha_b : a[u.val][col.val]
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
          exact hzero (by simp [c', getElem_contractReducedCostTable, huC, hwC, ha_b])
        · simp only [↓reduceIte]
          apply hwrite
          simp [c', getElem_contractReducedCostTable, huC, hwC, ha_b]
      · simp only [↓reduceIte]
        by_cases hcx : col = x0
        · subst hcx
          simp only [true_and]
          cases hbe_case : bEntry[u.val] with
          | none =>
            simp only [optFinIdx, lt_irrefl, ↓reduceIte]
            exact hzero (by simp [c', getElem_contractReducedCostTable, huC, hwC, hbe_case])
          | some ys =>
            have hcell_uy := List.mul_add_lt_sq u.isLt ys.isLt
            simp only [optFinIdx, ys.isLt, ↓reduceIte]
            refine Memory.FramedTriple.read_bind (by region_omega) ?_
            apply hwrite
            simp [c', getElem_contractReducedCostTable, huC, hwC, hbe_case, hin.cost u ys]
        · simp only [Fin.val_ne_of_ne hcx, false_and, ↓reduceIte]
          exact hzero (by simp [c', getElem_contractReducedCostTable, huC, hwC,
            beq_false_of_ne hcx])
    · simp only [↓reduceIte]
      by_cases hux : u = x0
      · subst hux
        simp only [↓reduceIte]
        cases hwC : inCycle[col.val]
        · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
          cases hb_case : bExit[col.val] with
          | none =>
            simp only [optFinIdx, lt_irrefl, ↓reduceIte]
            exact hzero (by simp [c', getElem_contractReducedCostTable, huC, hwC, hb_case])
          | some xs =>
            have hcell_xc := List.mul_add_lt_sq xs.isLt col.isLt
            have hcell_xf := List.mul_add_lt_sq xs.isLt (f[xs.val]).isLt
            simp only [optFinIdx, xs.isLt, ↓reduceIte]
            have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w s _)
              (clientState_signedSubProg s _)
              (clientResult_signedSubProg s c[xs.val][col.val] c[xs.val][f[xs.val].val])
              (memoryCost_signedSubProg _ s).le
            framed_triple [hin.cost xs col, hin.parent xs, hin.cost xs f[xs.val]]
            · simpa [c', getElem_contractReducedCostTable, huC, hwC, hb_case] using hfit_c'
            · simp [Q, c', getElem_contractReducedCostTable, huC, hwC, hb_case]
        · simp only [↓reduceIte, Nat.one_ne_zero, false_and]
          exact hzero (by simp [c', getElem_contractReducedCostTable, huC, hwC])
      · simp only [Fin.val_ne_of_ne hux, ↓reduceIte]
        exact hzero (by simp [c', getElem_contractReducedCostTable, huC, beq_false_of_ne hux])

private theorem contractAdjCellProg_eval {w n ws k : ℕ} (r x0 u col : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (s : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s.frontier)
    (hin : ContractInputs ws k a c f inCycle bEntry bExit s) :
    let q : ContractRowArgs × ℕ := (⟨n, r.val, x0.val, u.val, ws, k⟩, col.val)
    let a' := contractAdjTable a inCycle bEntry bExit x0 r
    Memory.FramedTriple w s (contractAdjCellProg q) 6 {nextAdjBase ws n + u.val * n + col.val}
      fun res t => res = () ∧
        t = ⟨Function.update s.mem (nextAdjBase ws n + u.val * n + col.val)
          (if a'[u.val][col.val] then 1 else 0), s.frontier⟩ := by
  have hcell_uc := List.mul_add_lt_sq u.isLt col.isLt
  have hfr_le := frame_le_frames hk
  unfold contractAdjCellProg
  framed_triple [hin.mask u, hin.mask col, hin.adj u col, hin.bEntry u, hin.bExit col]
  · split_ifs <;> wram_omega
  · refine ⟨rfl, ?_⟩
    congr 2
    rw [getElem_contractAdjTable]
    cases inCycle[u.val]
    · cases inCycle[col.val]
      · cases a[u.val][col.val] <;> simp
      · by_cases hcx : col = x0
        · subst hcx; cases bEntry[u.val] <;> simp [optFinIdx, Fin.is_lt]
        · simp [hcx, Fin.val_ne_of_ne hcx]
    · by_cases hux : u = x0
      · subst hux
        cases inCycle[col.val]
        · cases bExit[col.val] <;> simp [optFinIdx, Fin.is_lt]
        · simp
      · by_cases hcr : col = r
        · subst hcr; simp [hux, Fin.val_ne_of_ne hux]
        · simp [hux, Fin.val_ne_of_ne hux, hcr, Fin.val_ne_of_ne hcr]

private theorem fillContractRowProg_spec {w n ws k B_k : ℕ} (r x0 uFin : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (s : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s.frontier)
    (hfit_diff : Fits w (4 * B_k + 2))
    (hin : ContractInputs ws k a c f inCycle bEntry bExit s)
    (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) :
    let ra : ContractRowArgs := ⟨n, r.val, x0.val, uFin.val, ws, k⟩
    iterationSafe contractRowStep ContractRowStepSafe w ra n 0 s ∧
      Memory.FramedTriple w s (fillContractRowProg ra) (16 * n) (nextRowRegion ws n uFin.val)
        fun _ t => t.frontier = s.frontier ∧
          ∀ col : Fin n,
            t.mem (nextAdjBase ws n + uFin.val * n + col.val) =
              (if (contractAdjTable a inCycle bEntry bExit x0 r)[uFin.val][col.val] then 1 else 0) ∧
            t.mem (nextCostBase ws n + uFin.val * n + col.val) =
              Signed.encode
                (contractReducedCostTable a c f inCycle bEntry bExit x0)[uFin.val][col.val] := by
  let a' := contractAdjTable a inCycle bEntry bExit x0 r
  let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
  have hrow_le : uFin.val * n + n ≤ n * n := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right n uFin.isLt
  refine Memory.FramedTriple.iterate
    (fun col idx t => idx = col ∧ t.frontier = s.frontier ∧
      ∀ c0 : Fin n, c0.val < col →
        t.mem (nextAdjBase ws n + uFin.val * n + c0.val) = (if a'[uFin.val][c0.val] then 1 else 0) ∧
        t.mem (nextCostBase ws n + uFin.val * n + c0.val) = Signed.encode c'[uFin.val][c0.val])
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun col hcol idx t ⟨hidx, hfr, hcur⟩ hmod => by
      subst idx
      set colFin : Fin n := ⟨col, hcol⟩
      have hcell_uc := List.mul_add_lt_sq uFin.isLt hcol
      have hin_t := hin.of_modifies hk hf hmod
      obtain ⟨hsafe, hcost⟩ := contractCostCellProg_eval r x0 uFin colFin a c f inCycle bEntry bExit
        t hk hws (hfr ▸ hf) hfit_diff hin_t hB
      have hin_t1 := hin_t.of_modifies hk (hfr ▸ hf)
        (Memory.Modifies.write t (nextCostBase ws n + uFin.val * n + col)
          (Signed.encode c'[uFin.val][col]))
      have hadj := contractAdjCellProg_eval r x0 uFin colFin a c f inCycle bEntry bExit _
        hk hws (hfr ▸ hf) hin_t1
      refine ⟨hsafe, ?_⟩
      unfold contractRowStep
      framed_triple
      refine ⟨rfl, hfr, fun c0 hc0 => ?_⟩
      dsimp only [colFin]
      by_cases heq : c0.val = col
      · obtain rfl : c0 = colFin := Fin.ext heq
        simp only [Function.update_self, colFin]
        rw [Function.update_of_ne (by region_omega), Function.update_self]
        exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by region_omega),
          Function.update_of_ne (by region_omega), Function.update_of_ne (by omega)]
        exact hcur c0 (by omega))
    fun _ _ ⟨_, hfr, hdone⟩ _ => ⟨hfr, fun col => hdone col col.isLt⟩

public theorem contractTablesProg_spec {w n ws k B_k : ℕ} (r x0 : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (s₀ : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hfit_diff : Fits w (4 * B_k + 2))
    (ha : ∀ u col : Fin n,
      s₀.mem (curAdjBase ws n + u.val * n + col.val) = if a[u.val][col.val] then 1 else 0)
    (hc : ∀ u col : Fin n,
      s₀.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c[u.val][col.val])
    (hm : ∀ y : Fin n, s₀.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0)
    (hfp : ∀ x : Fin n, s₀.mem (frameParentBase ws n k + x.val) = (f[x.val]).val)
    (hbe : ∀ u : Fin n, s₀.mem (frameBEntryBase ws n k + u.val) = optFinIdx bEntry[u.val])
    (hbx : ∀ col : Fin n, s₀.mem (frameBExitBase ws n k + col.val) = optFinIdx bExit[col.val])
    (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) :
    let ca : ContractArgs := ⟨n, r.val, x0.val, ws, k⟩
    let s1 := (Memory.spec 0).clientState s₀ (contractLoopProg ca)
    let cp : CopyArgs := ⟨nextAdjBase ws n, curAdjBase ws n, 2 * (n * n)⟩
    let s' := (Memory.spec 0).clientState s₀ (contractTablesProg ca)
    let a' := contractAdjTable a inCycle bEntry bExit x0 r
    let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
    (iterationSafe contractOuterStep ContractOuterStepSafe w ca n 0 s₀ ∧
      iterationSafe copyStep CopyStepSafe w cp (2 * (n * n)) 0 s1) ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (contractTablesProg ca)) ∧
      memoryCost (contractTablesProg ca) s₀ ≤ (16 * n + 1) * n + 4 * (n * n) ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(ws ≤ addr ∧ addr < ws + 4 * (n * n)) → s'.mem addr = s₀.mem addr) ∧
      (∀ u col : Fin n,
        s'.mem (curAdjBase ws n + u.val * n + col.val) = if a'[u.val][col.val] then 1 else 0) ∧
      (∀ u col : Fin n,
        s'.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c'[u.val][col.val]) := by
  let ca : ContractArgs := ⟨n, r.val, x0.val, ws, k⟩
  let cp : CopyArgs := ⟨nextAdjBase ws n, curAdjBase ws n, 2 * (n * n)⟩
  let a' := contractAdjTable a inCycle bEntry bExit x0 r
  let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
  let cellsDone (m : ℕ) (t : Memory.State) : Prop :=
    ∀ u col : Fin n, u.val < m →
      t.mem (nextAdjBase ws n + u.val * n + col.val) = (if a'[u.val][col.val] then 1 else 0) ∧
      t.mem (nextCostBase ws n + u.val * n + col.val) = Signed.encode c'[u.val][col.val]
  have hin₀ : ContractInputs ws k a c f inCycle bEntry bExit s₀ := ⟨ha, hc, hm, hfp, hbe, hbx⟩
  have hf_pos : 0 < s₀.frontier := by have := r.pos; dsimp only [wsSize] at hf; nlinarith
  obtain ⟨hsafe_l, hloop_ft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀)
    (S := nextTablesRegion ws n) (c := 16 * n + 1)
    (body := contractOuterStep) (safe := ContractOuterStepSafe) (d := ca) (n := n) (a₀ := 0)
    (Q := fun _ t => t.frontier = s₀.frontier ∧ cellsDone n t)
    (fun m idx t => idx = m ∧ t.frontier = s₀.frontier ∧ cellsDone m t)
    ⟨rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun m hm_lt idx t ⟨hidx, hfr, hdone⟩ hmod => by
      subst idx
      have hm_mul : m * n + n ≤ n * n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right n hm_lt
      obtain ⟨hrow_safe, hrow_ft⟩ := fillContractRowProg_spec r x0 ⟨m, hm_lt⟩ a c f inCycle
        bEntry bExit t hk hws (hfr ▸ hf) hfit_diff (hin₀.of_modifies hk hf hmod subset_rfl) hB
      refine ⟨⟨by wram_omega, hrow_safe⟩, ?_⟩
      unfold contractOuterStep
      refine Memory.FramedTriple.read_bind (by omega) ?_
      refine Memory.FramedTriple.call (c₂ := 0) (S := nextTablesRegion ws n) hrow_ft
        (by dsimp only; region_omega) fun _ t1 ⟨ht1_fr, ht1_row⟩ hrow_mod => ?_
      refine Memory.FramedTriple.pure ⟨rfl, ht1_fr.trans hfr, fun u0 c0 hu0 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu0) with hlt | heq
      · have hlt_mul : u0.val * n + c0.val < m * n := by
          have := c0.isLt
          have : (u0.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hlt
          linarith [Nat.succ_mul u0.val n]
        rw [hrow_mod.mem_eq_of_not_mem (by region_omega) (by region_omega),
          hrow_mod.mem_eq_of_not_mem (by region_omega) (by region_omega)]
        exact hdone u0 c0 hlt
      · obtain rfl : u0 = ⟨m, hm_lt⟩ := Fin.ext heq
        exact ht1_row c0)
    fun _ _ h _ => h.2
  change Memory.FramedTriple w s₀ (contractLoopProg ca) ((16 * n + 1) * n) (nextTablesRegion ws n)
    _ at hloop_ft
  set s1 := (Memory.spec 0).clientState s₀ (contractLoopProg ca)
  obtain ⟨-, -, -, hs1_fr, hs1_cells⟩ := framedTriple_iff_realization.mp hloop_ft
  change s1.frontier = s₀.frontier at hs1_fr
  obtain ⟨hcp_safe, hcp_vh, hcp_mc, hcp_fr, hcp_mod, hcp_val⟩ := copyWordsProg_spec (w := w) cp s1
    (by region_omega) (by region_omega) (Or.inr (by region_omega))
    (by wram_omega) (by wram_omega) (by wram_omega)
    (fun i hi => by
      dsimp only [cp] at hi ⊢
      by_cases hlt : i < n * n
      · rw [show nextAdjBase ws n + i = nextAdjBase ws n + (i / n) * n + i % n by
            have := Nat.div_add_mod' i n; omega,
          show s1.mem _ = _ from (hs1_cells ⟨i / n, Nat.div_lt_of_lt_mul hlt⟩
            ⟨i % n, Nat.mod_lt i r.pos⟩ (Nat.div_lt_of_lt_mul hlt)).1]
        split_ifs <;> wram_omega
      · set j := i - n * n
        have hj : j < n * n := by omega
        rw [show nextAdjBase ws n + i = nextCostBase ws n + (j / n) * n + j % n by
            have := Nat.div_add_mod' j n; wram_omega,
          show s1.mem _ = _ from (hs1_cells ⟨j / n, Nat.div_lt_of_lt_mul hj⟩
            ⟨j % n, Nat.mod_lt j r.pos⟩ (Nat.div_lt_of_lt_mul hj)).2]
        exact fits_contractReducedCost a c f inCycle bEntry bExit x0 hfit_diff hB _ _)
  have hft : Memory.FramedTriple w s₀ (contractTablesProg ca) ((16 * n + 1) * n + 4 * (n * n))
      (Set.Ico ws (ws + 4 * (n * n))) fun _ t =>
        t.frontier = s₀.frontier ∧
        (∀ u col : Fin n, t.mem (curAdjBase ws n + u.val * n + col.val) =
          if a'[u.val][col.val] then 1 else 0) ∧
        (∀ u col : Fin n, t.mem (curCostBase ws n + u.val * n + col.val) =
          Signed.encode c'[u.val][col.val]) := by
    unfold contractTablesProg
    refine hloop_ft.seq (by region_omega) (framedTriple_iff_realization.mpr
      ⟨hcp_vh, hcp_mc.trans (by dsimp only [cp]; omega),
        ⟨hcp_fr.ge, fun addr _ hnot => hcp_mod addr (by region_omega)⟩, hcp_fr.trans hs1_fr,
        fun u col => ?_, fun u col => ?_⟩)
    · have := List.mul_add_lt_sq u.isLt col.isLt
      rw [show curAdjBase ws n + u.val * n + col.val = cp.dst + (u.val * n + col.val) by
          wram_omega, hcp_val _ (by dsimp only [cp]; omega),
        show cp.src + (u.val * n + col.val) = nextAdjBase ws n + u.val * n + col.val by wram_omega]
      exact (hs1_cells u col u.isLt).1
    · have := List.mul_add_lt_sq u.isLt col.isLt
      rw [show curCostBase ws n + u.val * n + col.val = cp.dst + (n * n + (u.val * n + col.val)) by
          wram_omega, hcp_val _ (by dsimp only [cp]; omega),
        show cp.src + (n * n + (u.val * n + col.val)) = nextCostBase ws n + u.val * n + col.val by
          wram_omega]
      exact (hs1_cells u col u.isLt).2
  obtain ⟨hvh, hmc, hfr_e, hS, ha_e, hc_e⟩ := Memory.FramedTriple.realization_of_frontier_eq hft
  exact ⟨⟨hsafe_l, hcp_safe⟩, hvh, hmc, hfr_e,
    fun addr haddr => by_contra fun hne => haddr (hS addr hne), ha_e, hc_e⟩

end Cslib.Algorithms.WordRAM.Arborescence.Internal
