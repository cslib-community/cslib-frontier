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
import CslibFrontier.Tactic.Fits

/-!
# Specifications for `bestEntryProg` and `bestExitProg` (internal)

Proves admissibility, `O(n²)` memory cost, and exact table correspondence with `bestEntryTable`
and `reducedBestExitTable`.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

attribute [local wram_arith] curAdjBase curCostBase candPredBase candCostBase
  frameBase frameParentBase frameMaskBase frameBEntryBase frameBExitBase wsSize WsFits

attribute [local region_simps] candidateRegion

private theorem bestTableProg_spec {w n ws k rowBudget : ℕ}
    {outerStep : LevelArgs × ℕ → Memory.Prog ℕ}
    {outerSafe : ℕ → LevelArgs × ℕ → Memory.State → Prop}
    {fillRow : Fin n → Memory.Prog ℕ}
    (outBase : ℕ) (pred : Fin n → Fin n → Bool) (val : Fin n → Fin n → ℤ)
    (table : Vector (Option (Fin n)) n) (s₀ : Memory.State)
    (hpos : 0 < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hout_fr : outBase + n ≤ s₀.frontier)
    (hout_disj : ∀ j : Fin n, outBase + j.val ∉ candidateRegion ws n)
    (hstep_eq : ∀ m : Fin n, outerStep (⟨n, ws, k⟩, m.val) = do
      let _ ← Memory.read 0
      let _ ← fillRow m
      let best ← argMinArrayProg ⟨n, candPredBase ws n, candCostBase ws n⟩
      Memory.write (outBase + m.val) best
      pure (m.val + 1))
    (hrow : ∀ (m : Fin n) (t : Memory.State), t.frontier = s₀.frontier →
      Memory.Modifies (candidateRegion ws n ∪ Set.Ico outBase (outBase + n)) s₀ t →
      (let s1 := (Memory.spec 0).clientState t (fillRow m)
       iterationSafe argMinStep ArgMinStepSafe w
         ⟨n, candPredBase ws n, candCostBase ws n⟩ n ⟨0, n, 0⟩ s1 →
       outerSafe w (⟨n, ws, k⟩, m.val) t) ∧
      Memory.FramedTriple w t (fillRow m) rowBudget (candidateRegion ws n) fun _ t' =>
        t'.frontier = t.frontier ∧ ∀ y : Fin n,
          t'.mem (candPredBase ws n + y.val) = (if pred m y then 1 else 0) ∧
          t'.mem (candCostBase ws n + y.val) = Signed.encode (val m y))
    (htable : ∀ m : Fin n, argMinFin n (pred m) (val m) = table[m.val]) :
    let la : LevelArgs := ⟨n, ws, k⟩
    let s' := (Memory.spec 0).clientState s₀ (iterate outerStep la n 0)
    iterationSafe outerStep outerSafe w la n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (iterate outerStep la n 0)) ∧
      memoryCost (iterate outerStep la n 0) s₀ ≤ (rowBudget + 2 * n + 2) * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬((candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
          (outBase ≤ addr ∧ addr < outBase + n)) →
        s'.mem addr = s₀.mem addr) ∧
      (∀ m : Fin n, s'.mem (outBase + m.val) = optFinIdx table[m.val]) := by
  have h0_fr : 0 < s₀.frontier := by omega
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (body := outerStep)
    (safe := outerSafe) (d := (⟨n, ws, k⟩ : LevelArgs)) (c := rowBudget + 2 * n + 2)
    (n := n) (a₀ := 0) (s := s₀)
    (S := candidateRegion ws n ∪ Set.Ico outBase (outBase + n))
    (Q := fun _ t => t.frontier = s₀.frontier ∧
      ∀ m : Fin n, t.mem (outBase + m.val) = optFinIdx table[m.val])
    (fun m idx t => idx = m ∧ t.frontier = s₀.frontier ∧
      ∀ j : Fin n, j.val < m → t.mem (outBase + j.val) = optFinIdx table[j.val])
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun m hm idx t ⟨hidx, hfr, hdone⟩ hmod => by
      subst idx
      set mFin : Fin n := ⟨m, hm⟩
      obtain ⟨hmk_safe, hrow_ft⟩ := hrow mFin t hfr hmod
      obtain ⟨_, s1, _, hs1_eq, hrow_eq, hrow_mod, hs1_fr, hvals⟩ := hrow_ft.exists_eq
      have harg := argMinArrayProg_spec (w := w) (candPredBase ws n) (candCostBase ws n)
        (pred mFin) (val mFin) s1
        (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
        (by wram_omega [hs1_fr]) (by wram_omega [hs1_fr])
        (fun y => (hvals y).1) (fun y => (hvals y).2)
      have harg_ft := Memory.FramedTriple.of_readOnly harg.2.1 harg.2.2.2.1 harg.2.2.2.2 harg.2.2.1
      have hfit_best : Fits w (optFinIdx (argMinFin n (pred mFin) (val mFin))) := by
        cases argMinFin n (pred mFin) (val mFin) with
        | none =>
          dsimp only [optFinIdx]
          wram_omega
        | some j =>
          dsimp only [optFinIdx]
          wram_omega [j.isLt]
      refine ⟨hmk_safe (hs1_eq ▸ harg.1), ?_⟩
      rw [hstep_eq mFin]
      framed_triple
      refine ⟨rfl, hs1_fr.trans hfr, fun j hj => ?_⟩
      dsimp only
      by_cases hjm : j.val = m
      · obtain rfl : j = mFin := Fin.ext hjm
        simp [htable]
      · dsimp only [mFin]
        rw [Function.update_of_ne (by omega), hrow_mod.mem_eq_of_not_mem (by omega) (hout_disj j)]
        exact hdone j (by omega))
    fun _ _ ⟨_, hfr, hdone⟩ _ => ⟨hfr, fun m => hdone m m.isLt⟩
  obtain ⟨hvh, hmc, hfr, hchanged, hdone⟩ := hft.realization_of_frontier_eq
  refine ⟨hsafe, hvh, hmc, hfr, fun addr hnot => by_contra fun hne => hnot ?_, hdone⟩
  simpa only [candidateRegion, Set.mem_union, Set.mem_Ico] using hchanged addr hne

private theorem fillBestEntryRowProg_spec {w n ws k : ℕ} (uFin : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (inCycle : Vector Bool n) (s : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s.frontier)
    (ha_s : ∀ u col : Fin n, s.mem (curAdjBase ws n + u.val * n + col.val) =
      if a[u.val][col.val] then 1 else 0)
    (hc_s : ∀ u col : Fin n, s.mem (curCostBase ws n + u.val * n + col.val) =
      Signed.encode c[u.val][col.val])
    (hm_s : ∀ y : Fin n, s.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0)
    (hfit_c : ∀ u col : Fin n, Fits w (Signed.encode c[u.val][col.val])) :
    let rowArgs : BestEntryRowArgs :=
      ⟨n, uFin.val, curAdjBase ws n, curCostBase ws n, frameMaskBase ws n k,
        candPredBase ws n, candCostBase ws n⟩
    iterationSafe bestEntryRowStep BestEntryRowStepSafe w rowArgs n 0 s ∧
      Memory.FramedTriple w s (fillBestEntryRowProg rowArgs) (5 * n)
        (candidateRegion ws n) fun _ t => t.frontier = s.frontier ∧ ∀ y : Fin n,
          t.mem (candPredBase ws n + y.val) =
            (if inCycle[y.val] && a[uFin.val][y.val] then 1 else 0) ∧
          t.mem (candCostBase ws n + y.val) = Signed.encode c[uFin.val][y.val] := by
  intro rowArgs
  apply fillCandidateRow_spec
  intro y t hfr hmod
  have hcell := List.mul_add_lt_sq uFin.isLt y.isLt
  have hframe := frame_le_frames hk
  have hm := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hm_s y)
  have ha := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (ha_s uFin y)
  have hc := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hc_s uFin y)
  refine ⟨?_, ?_⟩
  · dsimp only [BestEntryRowStepSafe, rowArgs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_omega
  · unfold bestEntryRowStep
    dsimp only [rowArgs]
    have hguard : ((if inCycle[y.val] then 1 else 0 : ℕ) = 1 ∧
        (if a[uFin.val][y.val] then 1 else 0 : ℕ) = 1) ↔
        (inCycle[y.val] && a[uFin.val][y.val]) := by
      simp
    repeat' refine Memory.FramedTriple.read_bind (by region_omega) ?_
    rw [hm, ha, hc]
    simp only [hguard]
    exact writeCandidate_spec y (hfr ▸ hf)
      (by split_ifs <;> wram_omega) (hfit_c uFin y)

public theorem bestEntryProg_spec {w n ws k : ℕ} (hpos : 0 < n)
    (a : AdjTable n) (c : CostTable ℤ n) (inCycle : Vector Bool n) (s₀ : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (ha : ∀ u col : Fin n, s₀.mem (curAdjBase ws n + u.val * n + col.val) =
      if a[u.val][col.val] then 1 else 0)
    (hc : ∀ u col : Fin n, s₀.mem (curCostBase ws n + u.val * n + col.val) =
      Signed.encode c[u.val][col.val])
    (hm : ∀ y : Fin n, s₀.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0)
    (hfit_c : ∀ u col : Fin n, Fits w (Signed.encode c[u.val][col.val])) :
    let la : LevelArgs := ⟨n, ws, k⟩
    let s' := (Memory.spec 0).clientState s₀ (bestEntryProg la)
    let bEntry := bestEntryTable a c inCycle
    iterationSafe bestEntryOuterStep BestEntryOuterStepSafe w la n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bestEntryProg la)) ∧
      memoryCost (bestEntryProg la) s₀ ≤ (7 * n + 2) * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬((candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
          (frameBEntryBase ws n k ≤ addr ∧ addr < frameBEntryBase ws n k + n)) →
        s'.mem addr = s₀.mem addr) ∧
      (∀ u : Fin n, s'.mem (frameBEntryBase ws n k + u.val) = optFinIdx bEntry[u.val]) := by
  have hframe := frame_le_frames hk
  unfold bestEntryProg
  simpa only [show 5 * n + 2 * n + 2 = 7 * n + 2 by omega] using
    bestTableProg_spec (outerStep := bestEntryOuterStep) (outerSafe := BestEntryOuterStepSafe)
      (fillRow := fun u => fillBestEntryRowProg
        ⟨n, u.val, curAdjBase ws n, curCostBase ws n, frameMaskBase ws n k,
          candPredBase ws n, candCostBase ws n⟩)
      (rowBudget := 5 * n) (frameBEntryBase ws n k)
      (fun u y => inCycle[y.val] && a[u.val][y.val]) (fun u y => c[u.val][y.val])
      (bestEntryTable a c inCycle) s₀ hpos hws hf (by wram_omega)
      (fun j => by
        have := j.isLt
        region_omega)
      (fun _ => rfl)
      (fun u t hfr hmod => by
        obtain ⟨hrow_safe, hrow_ft⟩ := fillBestEntryRowProg_spec u a c inCycle t hk hws (hfr ▸ hf)
          (fun u' col =>
            have hcell := List.mul_add_lt_sq u'.isLt col.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (ha u' col))
          (fun u' col =>
            have hcell := List.mul_add_lt_sq u'.isLt col.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (hc u' col))
          (fun y =>
            have hy := y.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (hm y))
          hfit_c
        exact ⟨fun harg => ⟨u.isLt, hk, hws, hrow_safe, harg⟩, hrow_ft⟩)
      (fun u => by simp [bestEntryTable])

private theorem fillBestExitRowProg_spec {w n ws k B_k : ℕ} (colFin : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (inCycle : Vector Bool n)
    (s : Memory.State) (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s.frontier)
    (hfit_diff : Fits w (4 * B_k + 2))
    (ha_s : ∀ u col : Fin n, s.mem (curAdjBase ws n + u.val * n + col.val) =
      if a[u.val][col.val] then 1 else 0)
    (hc_s : ∀ u col : Fin n, s.mem (curCostBase ws n + u.val * n + col.val) =
      Signed.encode c[u.val][col.val])
    (hm_s : ∀ y : Fin n, s.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0)
    (hf_s : ∀ x : Fin n, s.mem (frameParentBase ws n k + x.val) = (f[x.val]).val)
    (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) :
    let rowArgs : BestExitRowArgs :=
      ⟨n, colFin.val, curAdjBase ws n, curCostBase ws n, frameMaskBase ws n k,
        frameParentBase ws n k, candPredBase ws n, candCostBase ws n⟩
    let exitVal : Fin n → ℤ := fun x =>
      if inCycle[x.val] && a[x.val][colFin.val] then
        c[x.val][colFin.val] - c[x.val][f[x.val].val]
      else 0
    iterationSafe bestExitRowStep BestExitRowStepSafe w rowArgs n 0 s ∧
      Memory.FramedTriple w s (fillBestExitRowProg rowArgs) (7 * n)
        (candidateRegion ws n) fun _ t => t.frontier = s.frontier ∧ ∀ x : Fin n,
          t.mem (candPredBase ws n + x.val) =
            (if inCycle[x.val] && a[x.val][colFin.val] then 1 else 0) ∧
          t.mem (candCostBase ws n + x.val) = Signed.encode (exitVal x) := by
  intro rowArgs exitVal
  apply fillCandidateRow_spec
  intro x t hfr hmod
  have hcell := List.mul_add_lt_sq x.isLt colFin.isLt
  have hparent := List.mul_add_lt_sq x.isLt (f[x.val]).isLt
  have hframe := frame_le_frames hk
  have hm := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hm_s x)
  have ha := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (ha_s x colFin)
  have hc := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hc_s x colFin)
  have hp := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hf_s x)
  have hcp := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hc_s x f[x.val])
  have hb := hB x colFin
  have hb' := hB x f[x.val]
  refine ⟨?_, ?_⟩
  · dsimp only [BestExitRowStepSafe, rowArgs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
    all_goals try wram_omega
    rw [hp, hc, hcp, Signed.encode_div_two, Signed.encode_div_two]
    exact ⟨by wram_omega, by fits [Signed.encode_le_two_mul_add_one hb'],
      by fits [Signed.encode_le_two_mul_add_one hb']⟩
  · unfold bestExitRowStep
    dsimp only [rowArgs]
    repeat' refine Memory.FramedTriple.read_bind (by region_omega) ?_
    rw [hm, ha, hc, hp]
    have hguard : ((if inCycle[x.val] then 1 else 0 : ℕ) = 1 ∧
        (if a[x.val][colFin.val] then 1 else 0 : ℕ) = 1) ↔
        (inCycle[x.val] && a[x.val][colFin.val]) := by
      simp
    simp only [hguard]
    split_ifs with h
    · have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w t _)
        (clientState_signedSubProg t _)
        (clientResult_signedSubProg t c[x.val][colFin.val] c[x.val][f[x.val].val])
        (memoryCost_signedSubProg _ t).le
      have habs := (Int.natAbs_sub_le c[x.val][colFin.val] c[x.val][f[x.val].val]).trans
        (Nat.add_le_add hb hb')
      apply Memory.FramedTriple.read_bind (by region_omega)
      rw [hcp]
      apply hsub.call_eq (c₂ := 2) (Set.empty_subset _)
      simpa only [exitVal, ite_eq_left h] using writeCandidate_spec x (hfr ▸ hf)
        (by wram_omega) (by fits [Signed.encode_le_two_mul_add_one habs])
    · simpa only [exitVal, ite_eq_right h, show Signed.encode 0 = 0 from rfl] using
        (writeCandidate_spec x (hfr ▸ hf) (fits_zero w) (fits_zero w)).mono
          (by decide : 2 ≤ 3) fun _ _ => id

public theorem bestExitProg_spec {w n ws k B_k : ℕ} (hpos : 0 < n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (inCycle : Vector Bool n)
    (s₀ : Memory.State) (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hfit_diff : Fits w (4 * B_k + 2))
    (ha : ∀ u col : Fin n, s₀.mem (curAdjBase ws n + u.val * n + col.val) =
      if a[u.val][col.val] then 1 else 0)
    (hc : ∀ u col : Fin n, s₀.mem (curCostBase ws n + u.val * n + col.val) =
      Signed.encode c[u.val][col.val])
    (hm : ∀ y : Fin n, s₀.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0)
    (hfp : ∀ x : Fin n, s₀.mem (frameParentBase ws n k + x.val) = (f[x.val]).val)
    (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) :
    let la : LevelArgs := ⟨n, ws, k⟩
    let s' := (Memory.spec 0).clientState s₀ (bestExitProg la)
    let bExit := reducedBestExitTable a c f inCycle
    iterationSafe bestExitOuterStep BestExitOuterStepSafe w la n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bestExitProg la)) ∧
      memoryCost (bestExitProg la) s₀ ≤ (9 * n + 2) * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬((candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
          (frameBExitBase ws n k ≤ addr ∧ addr < frameBExitBase ws n k + n)) →
        s'.mem addr = s₀.mem addr) ∧
      (∀ col : Fin n, s'.mem (frameBExitBase ws n k + col.val) = optFinIdx bExit[col.val]) := by
  have hframe := frame_le_frames hk
  unfold bestExitProg
  simpa only [show 7 * n + 2 * n + 2 = 9 * n + 2 by omega] using
    bestTableProg_spec (outerStep := bestExitOuterStep) (outerSafe := BestExitOuterStepSafe)
      (fillRow := fun col => fillBestExitRowProg
        ⟨n, col.val, curAdjBase ws n, curCostBase ws n, frameMaskBase ws n k,
          frameParentBase ws n k, candPredBase ws n, candCostBase ws n⟩)
      (rowBudget := 7 * n) (frameBExitBase ws n k)
      (fun col x => inCycle[x.val] && a[x.val][col.val])
      (fun col x => if inCycle[x.val] && a[x.val][col.val] then
        c[x.val][col.val] - c[x.val][f[x.val].val] else 0)
      (reducedBestExitTable a c f inCycle) s₀ hpos hws hf (by wram_omega)
      (fun j => by
        have := j.isLt
        region_omega)
      (fun _ => rfl)
      (fun col t hfr hmod => by
        obtain ⟨hrow_safe, hrow_ft⟩ := fillBestExitRowProg_spec col a c f inCycle t hk hws
          (hfr ▸ hf) hfit_diff
          (fun u col' =>
            have hcell := List.mul_add_lt_sq u.isLt col'.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (ha u col'))
          (fun u col' =>
            have hcell := List.mul_add_lt_sq u.isLt col'.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (hc u col'))
          (fun y =>
            have hy := y.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (hm y))
          (fun x =>
            have hx := x.isLt
            (hmod.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans (hfp x))
          hB
        exact ⟨fun harg => ⟨col.isLt, hk, hws, hrow_safe, harg⟩, hrow_ft⟩)
      (fun col => by
        simp only [reducedBestExitTable, Vector.getElem_ofFn]
        exact argMinFin_of_lt_iff _ _ _ fun x y hx hy => by
          simp only [Bool.and_eq_true] at hx hy
          simp [hx.1, hx.2, hy.1, hy.2])

end Cslib.Algorithms.WordRAM.Arborescence.Internal
