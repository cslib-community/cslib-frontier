/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Successor
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Model
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Native van Emde Boas strict-successor certification

This module certifies the native strict-successor operation (`successorDescent` followed by
`successorUnwind`) in `CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Program`.

During descent, each recursive cluster or summary call pushes a four-word continuation frame
(`kind`, `payload`, `q`, `t`) into the scratch stack `[stackBase₀, stackBase₀ + 4 * d)`.
Because `Tree.successor` checks the cached maximum before recursing, every recursive descent is
guaranteed to find a key (`found = 1`), and `successorUnwind` pops the pushed frames to
reconstruct the universe key in `out` while restoring `sp = stackBase₀`.

## Main definitions

* `UnwindState`: register and memory invariant during `successorUnwind`.

## Main results

* `successor_loop_spec`: `successorDescent; successorUnwind` executes in at most
  `65 * (d + 1) + 4` instructions, computes `tree.successor query`, restores `sp = stackBase₀`,
  preserves `Rep tree base z.mem`, and leaves all memory outside `[stackBase₀, stackBase₀ + 4 * d)`
  unchanged.

## References

* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
-/

@[expose] public section

namespace Cslib.DataStructure.VanEmdeBoas.WordRAM

open Cslib.WordRAM
open Cslib.DataStructure.VanEmdeBoas

/-- Register and memory invariant at the start of an unwind stage at stack pointer `sp₀`. -/
structure UnwindState (stackBase₀ sp₀ ans : ℕ) (mem : ℕ → ℕ) (s : Data 32) : Prop where
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  five_eq : s.regs five = 5
  stackBase_eq : s.regs stackBase = stackBase₀
  sp_eq : s.regs sp = sp₀
  found_eq : s.regs found = 1
  out_eq : s.regs out = ans
  mem_eq : s.mem = mem

/-- One cluster-return unwind step (`kind = 0`) executes in at most 19 instructions and reconstructs
`pay + childAns` in `out` at stack pointer `sp₀`. -/
private theorem successorUnwindBody_cluster_spec {w stackBase₀ sp₀ pay childAns : ℕ}
    {mem : ℕ → ℕ} {s : Data 32}
    (hs : UnwindState stackBase₀ (sp₀ + 4) childAns mem s)
    (hk : mem sp₀ = 0) (hpay : mem (sp₀ + 1) = pay)
    (hsp : Fits w (sp₀ + 4)) (hout : Fits w (pay + childAns)) :
    ∃ s', ExecWithin w successorUnwindBody s s' 19 ∧
      UnwindState stackBase₀ sp₀ (pay + childAns) mem s' := by
  have ⟨hz, ho, hfive, _, hsp_eq, _, hout_eq, hmem⟩ := hs
  apply WP.exists_execWithin
  wram_exec [successorUnwindBody, popFrame,
    hz, ho, hfive, hsp_eq, hout_eq, hmem, hk, hpay, Nat.add_sub_assoc, Nat.add_zero]
  struct_frame hs

/-- One summary-return unwind step (`kind = 1`) executes in at most 19 instructions and reconstructs
`j * universeSize d + cm` in `out` at stack pointer `sp₀`. -/
private theorem successorUnwindBody_summary_spec {d w stackBase₀ sp₀ base j cm : ℕ}
    {mem : ℕ → ℕ} {s : Data 32}
    (hs : UnwindState stackBase₀ (sp₀ + 4) j mem s)
    (hk : mem sp₀ = 1) (hpay : mem (sp₀ + 1) = base)
    (hqv : mem (sp₀ + 2) = universeSize d) (htv : mem (sp₀ + 3) = span d)
    (hj : j < universeSize d)
    (hcm : mem (base + 5 + (j + 1) * span d + 1) = cm) (hcm_lt : cm < universeSize d)
    (ha : Fits w (base + span (d + 1))) (hsp : Fits w (sp₀ + 4)) :
    ∃ s', ExecWithin w successorUnwindBody s s' 19 ∧
      UnwindState stackBase₀ sp₀ (j * universeSize d + cm) mem s' := by
  have ⟨hz, ho, hfive, _, hsp_eq, _, hout_eq, hmem⟩ := hs
  have hend := cluster_end_le_span d hj
  dsimp only [clusterOffset] at hend
  have hj1 : Fits w (j + 1) :=
    ha.of_le (by have := (universeSize_le_span d).trans (span_le_succ d); omega)
  have hch1 : Fits w (base + 5 + (j + 1) * span d + 1) :=
    ha.of_le (by have := five_le_span d; omega)
  have hans : Fits w (j * universeSize d + cm) :=
    ha.of_le (by have := index_lt_span hj hcm_lt; omega)
  apply WP.exists_execWithin
  wram_exec [successorUnwindBody, popFrame, readAt,
    hz, ho, hfive, hsp_eq, hout_eq, hmem, hk, hpay, hqv, htv, hcm,
    Nat.add_sub_assoc, Nat.add_zero]
  struct_frame hs

/-- Combined inductive certification of `successorDescent` and CPS `successorUnwind` whenever
`tree.successor query = some ans`. -/
private theorem successor_some_spec {d w stackBase₀ sp₀ base query ans : ℕ} {tree : Tree d}
    {s : Data 32} (hs : StackEntry stackBase₀ sp₀ base query s) (ht : tree.Valid)
    (hr : Rep tree base s.mem) (hans : tree.successor query = some ans)
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span d ≤ sp₀) (hfit : Fits w (sp₀ + 4 * d)) :
    ∃ s₁ s₃, ExecWithin w successorDescent s s₁ (44 * (d + 1) + 2) ∧
      (∀ a, a < sp₀ ∨ sp₀ + 4 * d ≤ a → s₁.mem a = s.mem a) ∧
      UnwindState stackBase₀ sp₀ ans s₁.mem s₃ ∧
      ∀ z T, ExecWithin w successorUnwind s₃ z T →
        ExecWithin w successorUnwind s₁ z (21 * d + T) := by
  have ha : Fits w (base + span d) := hfit.of_le (by omega)
  have hbase4 : Fits w (base + 4) := ha.of_le (by have := five_le_span d; omega)
  have hheader := hr.header
  rcases hb : tree.bounds with _ | ⟨m, M⟩ <;> rw [hb] at hheader
  · cases tree <;> simp_all [Tree.bounds, Tree.successor]
  obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, hq, hspan⟩ := hheader
  by_cases hlt_m : query < m
  · have hans_eq : ans = m := by
      cases tree <;> simp_all [Tree.bounds, Tree.successor]
    apply stack4_finish hs
    apply WP.exists_execWithin
    wram_exec* [successorDescentBody, readAt, finishMin, hpres, hm, hlt_m]
    exact ⟨by wram_simp *, by wram_simp, by wram_simp, by constructor <;> wram_simp * [hans_eq]⟩
  cases tree with
  | leaf b =>
    obtain rfl : b = some (m, M) := hb
    have hlt_M : query < M :=
      Decidable.byContradiction fun hge => by simp [Tree.successor, hlt_m, hge] at hans
    have hans_eq : ans = M := by
      simpa [Tree.successor, hlt_m, hlt_M] using hans.symm
    apply stack4_finish hs
    apply WP.exists_execWithin
    wram_exec* [successorDescentBody, readAt, finishMax, hpres, hm, hM, hq, splitSize, hlt_m, hlt_M]
    exact ⟨by wram_simp *, by wram_simp, by wram_simp, by constructor <;> wram_simp * [hans_eq]⟩
  | @node d b summary cluster =>
    obtain rfl : b = some (m, M) := hb
    have hlt_M : query < M :=
      not_le.mp fun hge => by simp [Tree.successor, hlt_m, hge] at hans
    have hnot_le : ¬M ≤ query := not_le.mpr hlt_M
    obtain ⟨hi, hlo, hend⟩ := member_descent_safe ht hr (by simpa only [hM] using hlt_M)
    have hu_le : universeSize d ≤ span (d + 1) :=
      (universeSize_le_span d).trans (span_le_succ d)
    have hqne : universeSize d ≠ 0 := Nat.ne_of_gt (universeSize_pos d)
    have hw_lo : Fits w (query % universeSize d) := ha.of_le (by omega)
    have hw_hi1 : Fits w (query / universeSize d + 1) := ha.of_le (by omega)
    have hw_ch2 : Fits w (base + 5 + (query / universeSize d + 1) * span d + 2) :=
      ha.of_le (by have := five_le_span d; dsimp only [clusterOffset] at hend; omega)
    let i : Fin (universeSize d) := ⟨query / universeSize d, hi⟩
    let lo := query % universeSize d
    let ch := base + clusterOffset d i.val
    have hch_eq : base + 5 + (query / universeSize d + 1) * span d = ch := Nat.add_assoc base 5 _
    have summary_branch
        (hc_max : (cluster i).maximum.any (lo < ·) = false)
        (hstep : ∃ next, ExecWithin w successorDescentBody s next 42 ∧
          StackEntry stackBase₀ (sp₀ + 4) (base + 5) i.val next ∧
          (next.mem sp₀ = 1 ∧ next.mem (sp₀ + 1) = base ∧
            next.mem (sp₀ + 2) = universeSize d ∧ next.mem (sp₀ + 3) = span d) ∧
          (∀ a, a < sp₀ ∨ sp₀ + 4 ≤ a → next.mem a = s.mem a)) :
        ∃ s₁ s₃, ExecWithin w successorDescent s s₁ (44 * (d + 1 + 1) + 2) ∧
          (∀ a, a < sp₀ ∨ sp₀ + 4 * (d + 1) ≤ a → s₁.mem a = s.mem a) ∧
          UnwindState stackBase₀ sp₀ ans s₁.mem s₃ ∧
          ∀ z T, ExecWithin w successorUnwind s₃ z T →
            ExecWithin w successorUnwind s₁ z (21 * (d + 1) + T) := by
      have hans' :
          (summary.successor i.val).bind (fun j =>
            if hj : j < universeSize d then
              (cluster ⟨j, hj⟩).minimum.map (j * universeSize d + ·)
            else none) = some ans := by
        simpa only [Tree.successor, hlt_m, hnot_le, hi, ↓reduceDIte, ↓reduceIte,
          i, lo, hc_max, Bool.false_eq_true, bind] using hans
      obtain ⟨j, hsuc, hans'⟩ := Option.bind_eq_some_iff.mp hans'
      have hj : j < universeSize d := Decidable.byContradiction fun h => by simp [h] at hans'
      simp only [hj, ↓reduceDIte] at hans'
      set k : Fin (universeSize d) := ⟨j, hj⟩
      rcases hck : (cluster k).bounds with _ | ⟨cm, cM⟩
      · simp [Tree.minimum, hck] at hans'
      · have hans_eq : j * universeSize d + cm = ans := by simpa [Tree.minimum, hck] using hans'
        have hce := (ht.2.2.1 k).extrema_of_bounds hck
        have hcm_lt : cm < universeSize d := hce.1.trans_lt hce.2.1
        have hcm_mem : s.mem (base + 5 + (j + 1) * span d + 1) = cm := by
          have hh := (hr.2.2 k).header
          simp only [Header, hck] at hh
          simpa only [clusterOffset, k, Nat.add_assoc] using hh.2.1.1
        have hsum_end := summary_end_le_span d
        dsimp only [summaryOffset] at hsum_end
        refine stack4_push_step hs hsp_le hfit hstep
          (fun hentry' haway hfit' => by
            have hrc' : Rep summary (base + 5) _ :=
              rep_frame hr.2.1 fun a _ _ => haway a (Or.inl (by omega))
            obtain ⟨s₁, s₂, hs₁, hfr₁, hs₂, hu₁⟩ :=
              successor_some_spec hentry' ht.2.1 hrc' hsuc (by omega) (by omega) hfit'
            exact ⟨s₁, s₂, hs₁, hfr₁, hs₂, hs₂.stackBase_eq, hs₂.sp_eq, hu₁⟩) ?_
        intro s₁ s₂ hs₂ hk_mem hpay_mem hqv_mem htv_mem hlow
        have hcm_s₁ : s₁.mem (base + 5 + (j + 1) * span d + 1) = cm := by
          have hend_j := cluster_end_le_span d hj
          have := five_le_span d
          dsimp only [clusterOffset] at hend_j
          mem_frame
        exact hans_eq ▸ successorUnwindBody_summary_spec hs₂ hk_mem hpay_mem hqv_mem htv_mem
          hj hcm_s₁ hcm_lt ha (hfit.of_le (by omega))
    rcases hcb : (cluster i).bounds with _ | ⟨cm, cM⟩
    · have hch0 : s.mem (base + 5 + (query / universeSize d + 1) * span d) = 0 := by
        rw [hch_eq]
        simpa only [ch, hcb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
          (hr.2.2 i).header.1
      have hc_max : (cluster i).maximum.any (lo < ·) = false := by simp [Tree.maximum, hcb]
      apply summary_branch hc_max
      apply WP.exists_execWithin
      wram_exec* [successorDescentBody, readAt, coordinates, descendSummary, pushFrame,
        hpres, hm, hM, hq, hspan, splitSize, childSpan, hlt_m, hlt_M, hqne, hch0]
      exact ⟨by struct_frame hs, ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
        by mem_frame⟩
    · have hch1 : s.mem ch = 1 := by
        simpa only [ch, hcb, Option.isSome_some, ↓reduceIte] using (hr.2.2 i).header.1
      have hch_ne0 : s.mem (base + 5 + (query / universeSize d + 1) * span d) ≠ 0 := by
        simp [hch_eq, hch1]
      have hcM : s.mem (base + 5 + (query / universeSize d + 1) * span d + 2) = cM := by
        have hh := (hr.2.2 i).header
        simp only [Header, hcb] at hh
        simpa only [hch_eq] using hh.2.1.2
      by_cases hlo_cM : lo < cM
      · have hlo_mx : query % universeSize d < cM := hlo_cM
        have hc_max : (cluster i).maximum.any (lo < ·) = true := by
          simp [Tree.maximum, hcb, hlo_cM]
        have hans' : ((cluster i).successor lo).map (i.val * universeSize d + ·) = some ans := by
          simpa only [Tree.successor, hlt_m, hnot_le, hi, ↓reduceDIte, ↓reduceIte,
            i, lo, hc_max] using hans
        obtain ⟨y, hy_lt, hy_suc⟩ := Tree.successor_isSome_of_lt_max (ht.2.2.1 i) hcb hlo_cM
        have hans_eq : i.val * universeSize d + y = ans := by
          simpa only [hy_suc, Option.map_some, Option.some.injEq] using hans'
        have hw_pay : Fits w (query / universeSize d * universeSize d) :=
          ha.of_le (by have := index_lt_span hi (universeSize_pos d); omega)
        have hstep : ∃ next, ExecWithin w successorDescentBody s next 42 ∧
            StackEntry stackBase₀ (sp₀ + 4) ch lo next ∧
            (next.mem sp₀ = 0 ∧ next.mem (sp₀ + 1) = i.val * universeSize d ∧
              next.mem (sp₀ + 2) = universeSize d ∧ next.mem (sp₀ + 3) = span d) ∧
            (∀ a, a < sp₀ ∨ sp₀ + 4 ≤ a → next.mem a = s.mem a) := by
          apply WP.exists_execWithin
          wram_exec* [successorDescentBody, readAt, coordinates, descendCluster, pushFrame,
            hpres, hm, hM, hq, hspan, splitSize, childSpan, hlt_m, hlt_M, hqne,
            hch_ne0, hcM, hlo_mx]
          exact ⟨by struct_frame hs,
            ⟨by wram_simp, by wram_simp [i], by wram_simp, by wram_simp⟩, by mem_frame⟩
        have hch_end : ch + span d ≤ base + span (d + 1) := hend
        refine stack4_push_step hs hsp_le hfit hstep
          (fun hentry' haway hfit' => by
            have hrc' : Rep (cluster i) ch _ :=
              rep_frame (hr.2.2 i) fun a _ _ => haway a (Or.inl (by omega))
            obtain ⟨s₁, s₂, hs₁, hfr₁, hs₂, hu₁⟩ :=
              successor_some_spec hentry' (ht.2.2.1 i) hrc' hy_suc (by omega) (by omega) hfit'
            exact ⟨s₁, s₂, hs₁, hfr₁, hs₂, hs₂.stackBase_eq, hs₂.sp_eq, hu₁⟩) ?_
        intro s₁ s₂ hs₂ hk_mem hpay_mem _ _ _
        exact hans_eq ▸ successorUnwindBody_cluster_spec hs₂ hk_mem hpay_mem
          (hfit.of_le (by omega)) (ha.of_le (by have := index_lt_span i.isLt hy_lt; omega))
      · have hlo_mx : ¬query % universeSize d < cM := hlo_cM
        have hc_max : (cluster i).maximum.any (lo < ·) = false := by
          simp [Tree.maximum, hcb, hlo_cM]
        apply summary_branch hc_max
        apply WP.exists_execWithin
        wram_exec* [successorDescentBody, readAt, coordinates, descendSummary, pushFrame,
          hpres, hm, hM, hq, hspan, splitSize, childSpan, hlt_m, hlt_M, hqne,
          hch_ne0, hcM, hlo_mx]
        exact ⟨by struct_frame hs, ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
          by mem_frame⟩

/-- When `tree.successor query = none`, `successorDescent` terminates in one iteration (46
instructions) with `found = 0`, `out = 0`, `sp = sp₀`, and unchanged memory. -/
private theorem successor_none_spec {d w stackBase₀ sp₀ base query : ℕ} {tree : Tree d}
    {s : Data 32} (hs : StackEntry stackBase₀ sp₀ base query s) (ht : tree.Valid)
    (hr : Rep tree base s.mem) (hnone : tree.successor query = none)
    (hdisj : base + span d ≤ sp₀) (hfit : Fits w (sp₀ + 4 * d)) :
    ∃ s₁, ExecWithin w successorDescent s s₁ 46 ∧
      s₁.regs stackBase = stackBase₀ ∧ s₁.regs sp = sp₀ ∧
      s₁.regs found = 0 ∧ s₁.regs out = 0 ∧ s₁.mem = s.mem := by
  have ha : Fits w (base + span d) := hfit.of_le (by omega)
  have hbase4 : Fits w (base + 4) := ha.of_le (by have := five_le_span d; omega)
  have hheader := hr.header
  have hstep : ∃ s₁, ExecWithin w successorDescentBody s s₁ 42 ∧
      s₁.regs zero = 0 ∧ s₁.regs runFlag = 0 ∧ s₁.regs stackBase = stackBase₀ ∧
      s₁.regs sp = sp₀ ∧ s₁.regs found = 0 ∧ s₁.regs out = 0 ∧ s₁.mem = s.mem := by
    apply WP.exists_execWithin
    unfold successorDescentBody readAt finishNone
    rcases hb : tree.bounds with _ | ⟨m, M⟩ <;> rw [hb] at hheader
    · have hempty : s.mem base = 0 := hheader.1
      wram_exec* [hempty]
      and_intros <;> wram_simp *
    · obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, _⟩ := hheader
      have hnot_M : ¬query < M := fun hlt => by
        obtain ⟨ans, _, hans⟩ := Tree.successor_isSome_of_lt_max ht hb hlt
        simp [hans] at hnone
      have hnot_m : ¬query < m := not_lt.mpr ((ht.extrema_of_bounds hb).1.trans (not_lt.mp hnot_M))
      wram_exec* [hpres, hm, hM, hnot_m, hnot_M]
      and_intros <;> wram_simp *
  obtain ⟨s₁, he, hz₁, hk₁, hsb₁, hsp₁, hfound₁, hout₁, hmem₁⟩ := hstep
  refine ⟨s₁, he.loop_once (cond := .lt zero runFlag) ?_ ?_, hsb₁, hsp₁, hfound₁, hout₁, hmem₁⟩
  · simp [Cond.holds_lt, hs.zero_eq, hs.runFlag_eq]
  · simp [Cond.holds_lt, hz₁, hk₁]

/-- Complete certification of `successorDescent; successorUnwind` from `sp = stackBase₀`:
executes in at most `65 * (d + 1) + 4` instructions, computes `tree.successor query` with
canonical flag `found ∈ {0, 1}`, restores `sp = stackBase₀`, preserves `Rep tree base z.mem`, and
frames memory outside `[stackBase₀, stackBase₀ + 4 * d)`. -/
theorem successor_loop_spec {d w stackBase₀ base query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ stackBase₀ base query s)
    (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hdisj : base + span d ≤ stackBase₀) (hfit : Fits w (stackBase₀ + 4 * d)) :
    ∃ z, ExecWithin w (ram[ ⟪successorDescent⟫; ⟪successorUnwind⟫ ]) s z (65 * (d + 1) + 4) ∧
      z.regs found = (if (tree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.successor query ∧
      z.regs sp = stackBase₀ ∧
      Rep tree base z.mem ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  cases hsuc : tree.successor query with
  | none =>
    obtain ⟨s₁, hs₁, hsb₁, hsp₁, hfound₁, _, hmem₁⟩ :=
      successor_none_spec hs ht hr hsuc hdisj hfit
    have hexit : ExecWithin w successorUnwind s₁ s₁ 2 :=
      ExecWithin.loop_exit (by simp [Cond.holds_lt, hsb₁, hsp₁])
    exact ⟨s₁, (hs₁.seq hexit).mono (by omega), by simp [hfound₁], by simp [hfound₁], hsp₁,
      hmem₁ ▸ hr, fun a _ => by rw [hmem₁]⟩
  | some ans =>
    obtain ⟨s₁, z, hs₁, hframe₁, hz, hunwind₁⟩ :=
      successor_some_spec hs ht hr hsuc le_rfl hdisj hfit
    have hunwind := hunwind₁ z 2
      (ExecWithin.loop_exit (by simp [Cond.holds_lt, hz.stackBase_eq, hz.sp_eq]))
    exact ⟨z, (hs₁.seq hunwind).mono (by omega), by simp [hz.found_eq],
      by simp [hz.found_eq, hz.out_eq], hz.sp_eq,
      rep_frame hr fun a _ _ => by mem_frame, by mem_frame⟩

end Cslib.DataStructure.VanEmdeBoas.WordRAM
