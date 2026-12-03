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

attribute [local client_simps] StateTransitionSpec.clientState
  StateTransitionSpec.runClient_pure'
  runClient_read runClient_write runClient_allocDirty runClient_ite
  prog_clientState_ite

attribute [local wram_arith] curAdjBase curCostBase candPredBase candCostBase
  frameBase frameParentBase frameMaskBase frameBEntryBase frameBExitBase wsSize WsFits

@[local region_simps] private abbrev candidateRegion (ws n : ℕ) : Set ℕ :=
  Set.Ico (candPredBase ws n) (candCostBase ws n + n)

private theorem candidateRegion_read {ws n addr v : ℕ} {s t : Memory.State}
    (hm : Memory.Modifies (candidateRegion ws n) s t) (hv : s.mem addr = v)
    (ha : addr < s.frontier := by region_omega)
    (hout : addr ∉ candidateRegion ws n := by region_omega) :
    t.mem addr = v :=
  (hm.mem_eq_of_not_mem ha hout).trans hv

/-- The common final two writes of an entry or exit step. -/
private theorem writeCandidate_spec {w ws n pred cost extra : ℕ} {t : Memory.State} (x : Fin n)
    (hf : ws + wsSize n ≤ t.frontier) (hp : Fits w pred) (hc : Fits w cost) :
    Memory.FramedTriple w t (do
      Memory.write (candPredBase ws n + x.val) pred
      Memory.write (candCostBase ws n + x.val) cost
      pure (x.val + 1)) (extra + 2) (candidateRegion ws n) fun r t' =>
        r = x.val + 1 ∧ t' = ⟨Function.update
          (Function.update t.mem (candPredBase ws n + x.val) pred)
          (candCostBase ws n + x.val) cost, t.frontier⟩ := by
  apply Memory.FramedTriple.write_bind_of_mem (by region_omega) hp (by region_omega)
  apply Memory.FramedTriple.write_bind_of_mem (by region_omega) hc (by region_omega)
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Both scans write one feasibility word and one encoded cost per candidate. -/
private theorem fillCandidateRow_spec {δ : Type} {body : δ × ℕ → Memory.Prog ℕ}
    {safe : ℕ → δ × ℕ → Memory.State → Prop} {d : δ} {ws w n budget : ℕ} {s : Memory.State}
    (pred cost : Fin n → ℕ)
    (step : ∀ (x : Fin n) (t : Memory.State), t.frontier = s.frontier →
      Memory.Modifies (candidateRegion ws n) s t → safe w (d, x.val) t ∧
      Memory.FramedTriple w t (body (d, x.val)) budget (candidateRegion ws n) fun r t' =>
        r = x.val + 1 ∧ t' = ⟨Function.update
          (Function.update t.mem (candPredBase ws n + x.val) (pred x))
          (candCostBase ws n + x.val) (cost x), t.frontier⟩) :
    iterationSafe body safe w d n 0 s ∧
      Memory.FramedTriple w s (iterate body d n 0) (budget * n) (candidateRegion ws n) fun _ t =>
        t.frontier = s.frontier ∧ ∀ x : Fin n,
          t.mem (candPredBase ws n + x.val) = pred x ∧
          t.mem (candCostBase ws n + x.val) = cost x := by
  refine Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧ t.frontier = s.frontier ∧ ∀ z : Fin n, z.val < k →
      t.mem (candPredBase ws n + z.val) = pred z ∧ t.mem (candCostBase ws n + z.val) = cost z)
    ⟨rfl, rfl, by simp⟩ (fun k hk idx t ⟨hi, hfr, hprev⟩ hm => ?_)
    fun _ _ ⟨_, hfr, hdone⟩ _ => ⟨hfr, fun z => hdone z z.isLt⟩
  subst idx
  obtain ⟨hs, ht⟩ := step ⟨k, hk⟩ t hfr hm
  refine ⟨hs, ht.mono le_rfl ?_⟩
  rintro r t' ⟨hr, ht'⟩
  subst r
  subst t'
  refine ⟨rfl, hfr, fun z hz => ?_⟩
  dsimp only
  by_cases heq : z.val = k
  · obtain rfl : z = ⟨k, hk⟩ := Fin.ext heq
    rw [Function.update_of_ne (by region_omega), Function.update_self, Function.update_self]
    exact ⟨rfl, rfl⟩
  · rw [Function.update_of_ne (by region_omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by region_omega)]
    exact hprev z (by omega)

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
  have hm := candidateRegion_read hmod (hm_s y)
  have ha := candidateRegion_read hmod (ha_s uFin y)
  have hc := candidateRegion_read hmod (hc_s uFin y)
  refine ⟨?_, ?_⟩
  · dsimp only [BestEntryRowStepSafe, rowArgs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hws.of_le <;> region_omega
  · unfold bestEntryRowStep
    dsimp only [rowArgs]
    have hguard : ((if inCycle[y.val] then 1 else 0 : ℕ) = 1 ∧
        (if a[uFin.val][y.val] then 1 else 0 : ℕ) = 1) ↔
        (inCycle[y.val] && a[uFin.val][y.val]) := by
      simp
    repeat' refine Memory.FramedTriple.read_bind (by region_omega) ?_
    rw [hm, ha, hc]
    simp only [hguard]
    exact writeCandidate_spec (extra := 0) y (hfr ▸ hf)
      (by split_ifs <;> apply hws.of_le <;> region_omega) (hfit_c uFin y)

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
  let la : LevelArgs := ⟨n, ws, k⟩
  have h2 : Fits w 2 := hws.of_le (by dsimp only [wsSize]; omega)
  have hf_pos : 0 < s₀.frontier := by dsimp only [wsSize] at hf; nlinarith
  have h := iterate_spec bestEntryOuterStep BestEntryOuterStepSafe w la (7 * n + 2) n
    (fun m idx s =>
      idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ u col : Fin n, s.mem (curAdjBase ws n + u.val * n + col.val) =
          if a[u.val][col.val] then 1 else 0) ∧
        (∀ u col : Fin n, s.mem (curCostBase ws n + u.val * n + col.val) =
          Signed.encode c[u.val][col.val]) ∧
        (∀ y : Fin n, s.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0) ∧
        (∀ j : Fin n, j.val < m →
          s.mem (frameBEntryBase ws n k + j.val) = optFinIdx (bestEntryTable a c inCycle)[j.val]))
    (fun addr => (candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
      (frameBEntryBase ws n k ≤ addr ∧ addr < frameBEntryBase ws n k + n))
    (fun m hm idx s ⟨hidx, hfr, ha_s, hc_s, hm_s, hdone_o⟩ => by
      subst idx
      set uFin : Fin n := ⟨m, hm⟩
      let rowArgs : BestEntryRowArgs :=
        ⟨n, m, curAdjBase ws n, curCostBase ws n, frameMaskBase ws n k,
          candPredBase ws n, candCostBase ws n⟩
      obtain ⟨hrow_safe, hrow⟩ := fillBestEntryRowProg_spec uFin a c inCycle s hk hws
        (hfr ▸ hf) ha_s hc_s hm_s hfit_c
      set s1 := (Memory.spec 0).clientState s (fillBestEntryRowProg rowArgs)
      obtain ⟨hrow_vh, hrow_mc, hrow_fr, hchanged, hvalues⟩ := hrow.realization_of_frontier_eq
      have hrow_mod (addr : ℕ) (hout : addr ∉ candidateRegion ws n) : s1.mem addr = s.mem addr :=
        by_contra fun hne => hout (hchanged addr hne)
      have harg := argMinArrayProg_spec (candPredBase ws n) (candCostBase ws n)
        (fun y => inCycle[y.val] && a[m][y.val]) (fun y => c[m][y.val]) s1
        h2
        (hws.of_le (by dsimp only [wsSize, candPredBase]; omega))
        (hws.of_le (by dsimp only [wsSize, candCostBase]; omega))
        (hws.of_le (by dsimp only [wsSize]; omega))
        (by dsimp only [wsSize, candPredBase] at hf hfr ⊢; rw [hrow_fr]; omega)
        (by dsimp only [wsSize, candCostBase] at hf hfr ⊢; rw [hrow_fr]; omega)
        (fun y => (hvalues y).1)
        (fun y => (hvalues y).2)
      have harg_s := harg.2.2.2.1
      have harg_r := harg.2.2.2.2
      dsimp only [s1, rowArgs, uFin] at harg_s harg_r
      have hfr_step :
          ((Memory.spec 0).clientState s (bestEntryOuterStep (la, m))).frontier = s.frontier := by
        unfold bestEntryOuterStep
        dsimp only [la]
        dsimp only [s1, rowArgs, uFin] at hrow_fr
        simp [client_simps, harg_s, hrow_fr]
      have hout : ∀ addr, ¬((candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
          (frameBEntryBase ws n k ≤ addr ∧ addr < frameBEntryBase ws n k + n)) →
          ((Memory.spec 0).clientState s (bestEntryOuterStep (la, m))).mem addr = s.mem addr := by
        intro addr haddr
        have hne_be : addr ≠ frameBEntryBase ws n k + m :=
          fun heq => haddr (Or.inr ⟨by omega, by omega⟩)
        unfold bestEntryOuterStep
        dsimp only [la]
        dsimp only [s1, rowArgs, uFin] at hrow_mod
        simp only [client_simps, harg_s, Function.update_of_ne hne_be]
        exact hrow_mod addr (fun hc => haddr (Or.inl hc))
      have hfr_le := frame_le_frames hk
      refine ⟨by dsimp only [BestEntryOuterStepSafe, la]; exact ⟨hm, hk, hws, hrow_safe, harg.1⟩,
        ?_, ?_, hfr_step, hout, by simp [bestEntryOuterStep, client_simps], hfr_step.trans hfr,
        fun u col => (hout _ (by
          have := List.mul_add_lt_sq u.isLt col.isLt
          dsimp only [curAdjBase, candPredBase, candCostBase, frameBEntryBase, frameBase]
          omega)).trans (ha_s u col),
        fun u col => (hout _ (by
          have := List.mul_add_lt_sq u.isLt col.isLt
          dsimp only [curCostBase, candPredBase, candCostBase, frameBEntryBase, frameBase]
          omega)).trans (hc_s u col),
        fun y => (hout _ (by
          have := y.isLt
          dsimp only [frameMaskBase, candPredBase, candCostBase, frameBEntryBase, frameBase]
          omega)).trans (hm_s y),
        fun j hj => ?_⟩
      · unfold bestEntryOuterStep
        dsimp only [la]
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step hrow_vh ?_
        refine validHistory_bind_step harg.2.1 ?_
        rw [harg.2.2.2.1]
        refine validHistory_write_bind
          (by dsimp only [wsSize, frameBEntryBase, frameBase] at hf hfr ⊢;
              rw [hrow_fr]; omega)
          ?_ (validHistory_pure w _ _)
        rw [harg.2.2.2.2]
        cases argMinFin n (fun y => inCycle[y.val] && a[m][y.val]) (fun y => c[m][y.val]) with
        | none => exact hws.of_le (by dsimp only [optFinIdx, wsSize]; omega)
        | some j => exact hws.of_le (by have := j.isLt; dsimp only [optFinIdx, wsSize]; omega)
      · unfold bestEntryOuterStep
        dsimp only [la]
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', memoryCost_bind', harg.2.2.2.1, memoryCost_bind', memoryCost_write]
        have hc_r : memoryCost (fillBestEntryRowProg rowArgs) s ≤ 5 * n := hrow_mc
        have hc_a : memoryCost (argMinArrayProg ⟨n, candPredBase ws n, candCostBase ws n⟩) s1 ≤
            2 * n := harg.2.2.1
        dsimp only [rowArgs, s1] at hc_r hc_a ⊢
        simp only [memoryCost_pure]
        omega
      · unfold bestEntryOuterStep
        dsimp only [la]
        simp only [client_simps, harg_s, harg_r]
        by_cases hjm : j.val = m
        · obtain rfl : j = uFin := Fin.ext hjm
          simp [bestEntryTable, uFin]
        · dsimp only [s1, rowArgs, uFin] at hrow_mod
          rw [Function.update_of_ne (by omega), hrow_mod _ (by region_omega)]
          exact hdone_o j (by omega))
    0 s₀ ⟨rfl, rfl, ha, hc, hm, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe, hvh, hmc, hfr_end, hmod_end, _, _, _, _, _, hdone_end⟩ := h
  unfold bestEntryProg
  exact ⟨hsafe, hvh, hmc, hfr_end, hmod_end, fun u => hdone_end u u.isLt⟩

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
  have hm := candidateRegion_read hmod (hm_s x)
  have ha := candidateRegion_read hmod (ha_s x colFin)
  have hc := candidateRegion_read hmod (hc_s x colFin)
  have hp := candidateRegion_read hmod (hf_s x)
  have hcp := candidateRegion_read hmod (hc_s x f[x.val])
  have hb := hB x colFin
  have hb' := hB x f[x.val]
  refine ⟨?_, ?_⟩
  · dsimp only [BestExitRowStepSafe, rowArgs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
    all_goals try (apply hws.of_le; dsimp only [wsSize, frameMaskBase, frameParentBase, frameBase,
      curCostBase, curAdjBase, candPredBase, candCostBase]; omega)
    rw [hp, hc, hcp, Signed.encode_div_two, Signed.encode_div_two]
    have := Signed.encode_le_two_mul_add_one hb'
    exact ⟨hws.of_le (by region_omega), hfit_diff.of_le (by omega), hfit_diff.of_le (by omega)⟩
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
      have hfit : Fits w (Signed.encode (c[x.val][colFin.val] - c[x.val][f[x.val].val])) :=
        hfit_diff.of_le (by have := Signed.encode_le_two_mul_add_one habs; omega)
      apply Memory.FramedTriple.read_bind (by region_omega)
      rw [hcp]
      apply hsub.call_eq (c₂ := 2) (Set.empty_subset _)
      simpa only [exitVal, ite_eq_left h] using
        writeCandidate_spec (extra := 0) x (hfr ▸ hf) (hws.of_le (by region_omega)) hfit
    · simpa only [exitVal, ite_eq_right h, show Signed.encode 0 = 0 from rfl] using
        writeCandidate_spec (extra := 1) x (hfr ▸ hf) (fits_zero w) (fits_zero w)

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
  let la : LevelArgs := ⟨n, ws, k⟩
  have h2 : Fits w 2 := hws.of_le (by dsimp only [wsSize]; omega)
  have hf_pos : 0 < s₀.frontier := by dsimp only [wsSize] at hf; nlinarith
  have h := iterate_spec bestExitOuterStep BestExitOuterStepSafe w la (9 * n + 2) n
    (fun m idx s =>
      idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ u col : Fin n, s.mem (curAdjBase ws n + u.val * n + col.val) =
          if a[u.val][col.val] then 1 else 0) ∧
        (∀ u col : Fin n, s.mem (curCostBase ws n + u.val * n + col.val) =
          Signed.encode c[u.val][col.val]) ∧
        (∀ y : Fin n, s.mem (frameMaskBase ws n k + y.val) = if inCycle[y.val] then 1 else 0) ∧
        (∀ x : Fin n, s.mem (frameParentBase ws n k + x.val) = (f[x.val]).val) ∧
        (∀ j : Fin n, j.val < m →
          s.mem (frameBExitBase ws n k + j.val) =
            optFinIdx (reducedBestExitTable a c f inCycle)[j.val]))
    (fun addr => (candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
      (frameBExitBase ws n k ≤ addr ∧ addr < frameBExitBase ws n k + n))
    (fun m hm idx s ⟨hidx, hfr, ha_s, hc_s, hm_s, hfp_s, hdone_o⟩ => by
      subst idx
      set colFin : Fin n := ⟨m, hm⟩
      let rowArgs : BestExitRowArgs :=
        ⟨n, m, curAdjBase ws n, curCostBase ws n, frameMaskBase ws n k,
          frameParentBase ws n k, candPredBase ws n, candCostBase ws n⟩
      let exitVal : Fin n → ℤ := fun x =>
        if inCycle[x.val] && a[x.val][m] then c[x.val][m] - c[x.val][f[x.val].val] else 0
      obtain ⟨hrow_safe, hrow⟩ := fillBestExitRowProg_spec colFin a c f inCycle s hk hws
        (by rw [hfr]; exact hf) hfit_diff ha_s hc_s hm_s hfp_s hB
      set s1 := (Memory.spec 0).clientState s (fillBestExitRowProg rowArgs)
      obtain ⟨hrow_vh, hrow_mc, hrow_fr, hchanged, hvalues⟩ := hrow.realization_of_frontier_eq
      have hrow_mod (addr : ℕ) (hout : addr ∉ candidateRegion ws n) : s1.mem addr = s.mem addr :=
        by_contra fun hne => hout (hchanged addr hne)
      have harg := argMinArrayProg_spec (candPredBase ws n) (candCostBase ws n)
        (fun x => inCycle[x.val] && a[x.val][m]) exitVal s1
        h2
        (hws.of_le (by dsimp only [wsSize, candPredBase]; omega))
        (hws.of_le (by dsimp only [wsSize, candCostBase]; omega))
        (hws.of_le (by dsimp only [wsSize]; omega))
        (by dsimp only [wsSize, candPredBase] at hf hfr ⊢; rw [hrow_fr]; omega)
        (by dsimp only [wsSize, candCostBase] at hf hfr ⊢; rw [hrow_fr]; omega)
        (fun x => (hvalues x).1)
        (fun x => (hvalues x).2)
      have hargmin_eq : argMinFin n (fun x => inCycle[x.val] && a[x.val][m]) exitVal =
          (reducedBestExitTable a c f inCycle)[m] := by
        simp only [reducedBestExitTable, Vector.getElem_ofFn]
        exact argMinFin_of_lt_iff _ _ _ fun x y hx hy => by
          simp only [Bool.and_eq_true] at hx hy
          simp [exitVal, hx.1, hx.2, hy.1, hy.2]
      have harg_s := harg.2.2.2.1
      have harg_r := harg.2.2.2.2
      dsimp only [s1, rowArgs, colFin] at harg_s harg_r
      have hfr_step :
          ((Memory.spec 0).clientState s (bestExitOuterStep (la, m))).frontier = s.frontier := by
        unfold bestExitOuterStep
        dsimp only [la]
        dsimp only [s1, rowArgs, colFin] at hrow_fr
        simp [client_simps, harg_s, hrow_fr]
      have hout : ∀ addr, ¬((candPredBase ws n ≤ addr ∧ addr < candCostBase ws n + n) ∨
          (frameBExitBase ws n k ≤ addr ∧ addr < frameBExitBase ws n k + n)) →
          ((Memory.spec 0).clientState s (bestExitOuterStep (la, m))).mem addr = s.mem addr := by
        intro addr haddr
        have hne_bx : addr ≠ frameBExitBase ws n k + m :=
          fun heq => haddr (Or.inr ⟨by omega, by omega⟩)
        unfold bestExitOuterStep
        dsimp only [la]
        dsimp only [s1, rowArgs, colFin] at hrow_mod
        simp only [client_simps, harg_s, Function.update_of_ne hne_bx]
        exact hrow_mod addr (fun hc => haddr (Or.inl hc))
      have hfr_le := frame_le_frames hk
      refine ⟨by dsimp only [BestExitOuterStepSafe, la]; exact ⟨hm, hk, hws, hrow_safe, harg.1⟩,
        ?_, ?_, hfr_step, hout, by simp [bestExitOuterStep, client_simps], hfr_step.trans hfr,
        fun u col => (hout _ (by
          have := List.mul_add_lt_sq u.isLt col.isLt
          dsimp only [curAdjBase, candPredBase, candCostBase, frameBExitBase, frameBase]
          omega)).trans (ha_s u col),
        fun u col => (hout _ (by
          have := List.mul_add_lt_sq u.isLt col.isLt
          dsimp only [curCostBase, candPredBase, candCostBase, frameBExitBase, frameBase]
          omega)).trans (hc_s u col),
        fun y => (hout _ (by
          have := y.isLt
          dsimp only [frameMaskBase, candPredBase, candCostBase, frameBExitBase, frameBase]
          omega)).trans (hm_s y),
        fun x => (hout _ (by
          have := x.isLt
          dsimp only [frameParentBase, candPredBase, candCostBase, frameBExitBase, frameBase]
          omega)).trans (hfp_s x),
        fun j hj => ?_⟩
      · unfold bestExitOuterStep
        dsimp only [la]
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step hrow_vh ?_
        refine validHistory_bind_step harg.2.1 ?_
        rw [harg.2.2.2.1]
        refine validHistory_write_bind
          (by dsimp only [wsSize, frameBExitBase, frameBase] at hf hfr ⊢;
              rw [hrow_fr]; omega)
          ?_ (validHistory_pure w _ _)
        rw [harg.2.2.2.2]
        cases argMinFin n (fun x => inCycle[x.val] && a[x.val][m]) exitVal with
        | none => exact hws.of_le (by dsimp only [optFinIdx, wsSize]; omega)
        | some j => exact hws.of_le (by have := j.isLt; dsimp only [optFinIdx, wsSize]; omega)
      · unfold bestExitOuterStep
        dsimp only [la]
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', memoryCost_bind', harg.2.2.2.1, memoryCost_bind', memoryCost_write]
        have hc_r : memoryCost (fillBestExitRowProg rowArgs) s ≤ 7 * n := hrow_mc
        have hc_a : memoryCost (argMinArrayProg ⟨n, candPredBase ws n, candCostBase ws n⟩) s1 ≤
            2 * n := harg.2.2.1
        dsimp only [rowArgs, s1] at hc_r hc_a ⊢
        simp only [memoryCost_pure]
        omega
      · unfold bestExitOuterStep
        dsimp only [la]
        simp only [client_simps, harg_s, harg_r, hargmin_eq]
        by_cases hjm : j.val = m
        · simp [hjm]
        · dsimp only [s1, rowArgs, colFin] at hrow_mod
          rw [Function.update_of_ne (by omega), hrow_mod _ (by region_omega)]
          exact hdone_o j (by omega))
    0 s₀ ⟨rfl, rfl, ha, hc, hm, hfp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe, hvh, hmc, hfr_end, hmod_end, _, _, _, _, _, _, hdone_end⟩ := h
  unfold bestExitProg
  exact ⟨hsafe, hvh, hmc, hfr_end, hmod_end, fun col => hdone_end col col.isLt⟩

end Cslib.Algorithms.WordRAM.Arborescence.Internal
