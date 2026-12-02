/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Erase
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Model
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native single-recursion van Emde Boas deletion certification

This module certifies the native single-recursion deletion routine (`erasePhase`, i.e.,
`eraseDescent` followed by `eraseUnwind`) in
`CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Program` ([Demaine2015VanEmdeBoas], p. 5;
[CLRS2009], Section 20.3, p. 554).

At each internal depth level, `eraseDescentBody` checks cached bounds, clears singleton nodes in
`O(1)`, promotes `(summary.minimum, cluster[sm].minimum)` into `mem[p + 1]` when deleting the
excluded local minimum, and makes **at most one** recursive step:
* When the target cluster is a singleton `{low}`, its presence word is cleared in `O(1)`, `p` is
  pushed as a one-word unwind frame onto `[stackBase₀, stackBase₀ + d)`, and descent recurses only
  into `summary`.
* When the target cluster has distinct extrema (`cm ≠ cM`), `p` is pushed onto the unwind stack
  and descent recurses only into `cluster[i]`.

During `eraseUnwind`, each popped parent `p` recomputes its cached maximum `Tree.clusterMax` at
`mem[p + 2]` in `O(1)` from `mem[p + 5]` (`summary`), `mem[p + 1]` (`newMin`), and the maximal
nonempty cluster's cached maximum.

## Main results

* `erase_loop_spec`: `erasePhase` executes in at most `76 * (d + 1) + 4` instructions, establishes
  `Rep (tree.erase key) base z.mem`, restores `sp = stackBase₀`, and leaves all memory outside
  `[base, base + span d) ∪ [stackBase₀, stackBase₀ + d)` unchanged.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 20.3][CLRS2009]
* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
-/

@[expose] public section

namespace Cslib.DataStructure.VanEmdeBoas.WordRAM

open Cslib.WordRAM
open Cslib.DataStructure.VanEmdeBoas

/-- Register invariant at the start of an `eraseUnwind` iteration at stack pointer `sp₀`. -/
private structure EraseUnwindState (stackBase₀ sp₀ : ℕ) (s : Data 32) : Prop where
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  two_eq : s.regs two = 2
  three_eq : s.regs three = 3
  four_eq : s.regs four = 4
  five_eq : s.regs five = 5
  stackBase_eq : s.regs stackBase = stackBase₀
  sp_eq : s.regs sp = sp₀

/-- Every valid internal node with `m < M` and `m ≤ key ≤ M` has a concrete `Tree.eraseTarget`
matching either minimum promotion (`key = m`) or coordinate splitting (`key ≠ m`). -/
private theorem eraseTarget_spec {d m M key : ℕ} {summary : Tree d}
    {cluster : Fin (universeSize d) → Tree d}
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hm_lt : m < M) (hle : key ≤ M) :
    ∃ newMin i lo, Tree.eraseTarget m key summary cluster = some ⟨newMin, i, lo⟩ ∧
      (key = m → ∃ sM cM, summary.bounds = some (i.val, sM) ∧
        (cluster i).bounds = some (lo, cM) ∧ newMin = i.val * universeSize d + lo) ∧
      (key ≠ m → newMin = m ∧ i.val = key / universeSize d ∧ lo = key % universeSize d) := by
  have he := ht.extrema_of_bounds rfl
  obtain ⟨_, hs, hc, ho, _⟩ := ht
  by_cases hxm : key = m
  · obtain ⟨⟨sm, sM⟩, hbs⟩ : ∃ sb, summary.bounds = some sb := by
      rcases (Tree.contains_node_some m M summary cluster M).mp he.2.2.2.1 with hMm | ⟨k, y, hy, _⟩
      · omega
      · exact Option.isSome_iff_exists.mp
          (Tree.bounds_isSome_of_contains ((ho k).mpr (Tree.bounds_isSome_of_contains hy)))
    have hse := hs.extrema_of_bounds hbs
    have hsm_lt : sm < universeSize d := hs.contains_lt hse.2.2.1
    let i : Fin (universeSize d) := ⟨sm, hsm_lt⟩
    obtain ⟨⟨cm, cM⟩, hbi⟩ := Option.isSome_iff_exists.mp ((ho i).mp hse.2.2.1)
    refine ⟨sm * universeSize d + cm, i, cm, ?_, fun _ => ⟨sM, cM, hbs, hbi, rfl⟩,
      fun h => (h hxm).elim⟩
    simp [Tree.eraseTarget, hxm, Tree.minimum, hbs, hsm_lt, i, hbi]
  · have hdiv : key / universeSize d < universeSize d :=
      (Nat.div_lt_iff_lt_mul (universeSize_pos d)).mpr (hle.trans_lt he.2.1)
    refine ⟨m, ⟨key / universeSize d, hdiv⟩, key % universeSize d, ?_,
      fun h => (hxm h).elim, fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp [Tree.eraseTarget, hxm, hdiv]

/-- One `eraseUnwindBody` iteration executes in at most 22 instructions, pops `base` from `sp₀`,
updates only `mem (base + 2)` to `Tree.clusterMax newMin s' c'`, and establishes `Rep` for the
parent node. -/
private theorem eraseUnwindBody_spec {d w stackBase₀ sp₀ base newMin : ℕ}
    {s' : Tree d} {c' : Fin (universeSize d) → Tree d} {s : Data 32}
    (hs : EraseUnwindState stackBase₀ (sp₀ + 1) s)
    (hsp_val : s.mem sp₀ = base)
    (hpres : s.mem base = 1) (hm : s.mem (base + 1) = newMin)
    (hq : s.mem (base + 3) = universeSize d) (hspan : s.mem (base + 4) = span d)
    (hs'_val : s'.Valid) (hc'_val : ∀ k, (c' k).Valid)
    (ho' : ∀ k, s'.Contains k.val ↔ (c' k).bounds.isSome = true)
    (hrs' : Rep s' (base + summaryOffset) s.mem)
    (hrc' : ∀ k, Rep (c' k) (base + clusterOffset d k.val) s.mem)
    (hdisj : base + span (d + 1) ≤ sp₀) (hfit : Fits w (sp₀ + 1)) :
    ∃ z, ExecWithin w eraseUnwindBody s z 22 ∧
      EraseUnwindState stackBase₀ sp₀ z ∧
      Rep (.node (some (newMin, Tree.clusterMax newMin s' c')) s' c') base z.mem ∧
      (∀ a, a ≠ base + 2 → z.mem a = s.mem a) := by
  have ⟨h0, h1, h2, h3, h4, h5, _, hsp_eq⟩ := hs
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  have h5_d := five_le_span d
  have h5_d1 := five_le_span (d + 1)
  have hsum_end := summary_end_le_span d
  dsimp only [summaryOffset] at hsum_end
  have hf_b5 : Fits w (base + 5) := ha.of_le (by omega)
  have finish (M' : ℕ) (hstep : ∃ z, ExecWithin w eraseUnwindBody s z 22 ∧
      EraseUnwindState stackBase₀ sp₀ z ∧ z.mem = Function.update s.mem (base + 2) M')
      (hM'_eq : M' = Tree.clusterMax newMin s' c') :
      ∃ z, ExecWithin w eraseUnwindBody s z 22 ∧
        EraseUnwindState stackBase₀ sp₀ z ∧
        Rep (.node (some (newMin, Tree.clusterMax newMin s' c')) s' c') base z.mem ∧
        (∀ a, a ≠ base + 2 → z.mem a = s.mem a) := by
    obtain ⟨z, he, hz_u, hz_mem⟩ := hstep
    refine ⟨z, he, hz_u, ⟨?_, ?_, fun k => ?_⟩, fun a ha2 => ?_⟩
    · subst hM'_eq
      simp only [Header, Option.isSome_some, ↓reduceIte, splitSize, childSpan, hz_mem]
      refine ⟨by update_simp; exact hpres, ⟨by update_simp; exact hm, by update_simp⟩,
        by update_simp; exact hq, by update_simp; exact hspan⟩
    · exact rep_frame hrs' fun a ha_lo _ => by
        rw [hz_mem, Function.update_of_ne]; dsimp only [summaryOffset] at ha_lo; omega
    · exact rep_frame (hrc' k) fun a ha_lo _ => by
        rw [hz_mem, Function.update_of_ne]; dsimp only [clusterOffset] at ha_lo; omega
    · rw [hz_mem, Function.update_of_ne ha2]
  have hsum_hdr := hrs'.header
  rcases hbs : s'.bounds with _ | ⟨sm', sM'⟩ <;> rw [hbs] at hsum_hdr
  · have hsum0 : s.mem (base + 5) = 0 := hsum_hdr.1
    refine finish newMin ?_ (by simp [Tree.clusterMax, Tree.maximum, hbs])
    apply WP.exists_execWithin
    wram_exec [eraseUnwindBody, readAt, writeAt,
      h0, h1, h2, h5, hsp_eq, hsp_val, hsum0, hm, Nat.add_sub_cancel]
    exact ⟨by struct_frame hs, by wram_simp⟩
  · obtain ⟨hsum1 : s.mem (base + 5) = 1, ⟨_, hsM_mem⟩, _⟩ := hsum_hdr
    dsimp only [summaryOffset] at hsM_mem
    have hsM_lt : sM' < universeSize d := (hs'_val.extrema_of_bounds hbs).2.1
    let k : Fin (universeSize d) := ⟨sM', hsM_lt⟩
    obtain ⟨⟨cm', cM'⟩, hck⟩ :=
      Option.isSome_iff_exists.mp ((ho' k).mp (hs'_val.contains_maximum hbs))
    have hcM_lt : cM' < universeSize d := ((hc'_val k).extrema_of_bounds hck).2.1
    have hcM_mem : s.mem (base + 5 + (sM' + 1) * span d + 2) = cM' := by
      have hh := (hrc' k).header
      simp only [Header, hck, clusterOffset, k] at hh
      simpa only [Nat.add_assoc] using hh.2.1.2
    have hend_k := cluster_end_le_span d hsM_lt
    dsimp only [clusterOffset] at hend_k
    have hf_sM1 : Fits w (sM' + 1) :=
      ha.of_le (by have := (universeSize_le_span d).trans (span_le_succ d); omega)
    have hf_ch2 : Fits w (base + 5 + (sM' + 1) * span d + 2) := ha.of_le (by omega)
    have hf_mx : Fits w (sM' * universeSize d + cM') :=
      ha.of_le (by have := index_lt_span hsM_lt hcM_lt; omega)
    have hf_sum2 : Fits w (base + 5 + 2) := ha.of_le (by omega)
    refine finish (sM' * universeSize d + cM') ?_
      (by simp [Tree.clusterMax, Tree.maximum, hbs, hsM_lt, k, hck])
    apply WP.exists_execWithin
    wram_exec [eraseUnwindBody, readAt, writeAt,
      h0, h1, h2, h3, h4, h5, hsp_eq, hsp_val, hsum1, hsM_mem, hq, hspan, hcM_mem,
      Nat.add_sub_cancel]
    exact ⟨by struct_frame hs, by wram_simp⟩

/-- Terminate `eraseDescent` in one body pass when `eraseDescentBody` clears `runFlag` without
pushing a stack frame. -/
private theorem erase_finish {d w stackBase₀ sp₀ base key : ℕ} {tree' : Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s)
    (hstep : ∃ s₁, ExecWithin w eraseDescentBody s s₁ 50 ∧
      s₁.regs runFlag = 0 ∧ EraseUnwindState stackBase₀ sp₀ s₁ ∧
      Rep tree' base s₁.mem ∧
      (∀ a, a < base ∨ base + span d ≤ a → s₁.mem a = s.mem a)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep tree' base s₃.mem ∧
      (∀ a, (a < base ∨ base + span d ≤ a) → (a < sp₀ ∨ sp₀ + d ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * d + T) := by
  obtain ⟨s₁, he, hk, hu, hrep, hframe⟩ := hstep
  refine ⟨s₁, s₁, (he.loop_once (cond := .lt zero runFlag) ?_ ?_).mono (by omega),
    hu, hrep, fun a ha _ => hframe a ha, fun _ _ hcont => hcont.mono (by omega)⟩
  · simp [Cond.holds_lt, hs.zero_eq, hs.runFlag_eq]
  · simp [Cond.holds_lt, hu.zero_eq, hk]

/-- Combine one frame-pushing `eraseDescentBody` step with the recursive child certificate and
one `eraseUnwindBody` step into the CPS certificate at depth `d + 1`. -/
private theorem erase_push_step
    {d w stackBase₀ sp₀ base key P X : ℕ} {tree' : Tree (d + 1)} {child : Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s)
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span (d + 1) ≤ sp₀)
    (hfit : Fits w (sp₀ + (d + 1)))
    (hstep : ∃ next, ExecWithin w eraseDescentBody s next 50 ∧
      StackEntry stackBase₀ (sp₀ + 1) P X next ∧
      next.mem sp₀ = base ∧ Rep child P next.mem ∧
      (∀ a, (a < base ∨ base + span (d + 1) ≤ a) → a ≠ sp₀ → next.mem a = s.mem a) ∧
      (∀ s₂ : Data 32, EraseUnwindState stackBase₀ (sp₀ + 1) s₂ →
        Rep (child.erase X) P s₂.mem →
        (∀ a, (a < P ∨ P + span d ≤ a) → (a < sp₀ + 1 ∨ sp₀ + 1 + d ≤ a) →
          s₂.mem a = next.mem a) →
        ∃ s₃, ExecWithin w eraseUnwindBody s₂ s₃ 22 ∧
          EraseUnwindState stackBase₀ sp₀ s₃ ∧
          Rep tree' base s₃.mem ∧
          (∀ a, a ≠ base + 2 → s₃.mem a = s₂.mem a)))
    (hP_lo : base + 5 ≤ P) (hP_hi : P + span d ≤ base + span (d + 1))
    (hrec : ∀ {next : Data 32},
      StackEntry stackBase₀ (sp₀ + 1) P X next →
      Rep child P next.mem → stackBase₀ ≤ sp₀ + 1 →
      P + span d ≤ sp₀ + 1 → Fits w (sp₀ + 1 + d) →
      ∃ s₁ s₂, ExecWithin w eraseDescent next s₁ (52 * (d + 1) + 2) ∧
        EraseUnwindState stackBase₀ (sp₀ + 1) s₂ ∧
        Rep (child.erase X) P s₂.mem ∧
        (∀ a, (a < P ∨ P + span d ≤ a) → (a < sp₀ + 1 ∨ sp₀ + 1 + d ≤ a) →
          s₂.mem a = next.mem a) ∧
        ∀ z T, ExecWithin w eraseUnwind s₂ z T →
          ExecWithin w eraseUnwind s₁ z (24 * d + T)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1 + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep tree' base s₃.mem ∧
      (∀ a, (a < base ∨ base + span (d + 1) ≤ a) →
        (a < sp₀ ∨ sp₀ + (d + 1) ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * (d + 1) + T) := by
  obtain ⟨next, he, hentry, _, hrc_next, hnext_away, hclose⟩ := hstep
  have hfit' : Fits w (sp₀ + 1 + d) := hfit.of_le (by omega)
  obtain ⟨s₁, s₂, hs₁, hs₂, hrc_s₂, hframe_s₂, hunwind₁⟩ :=
    hrec hentry hrc_next (by omega) (by omega) hfit'
  obtain ⟨s₃, hbody, hs₃, hrep_s₃, hframe_s₃⟩ := hclose s₂ hs₂ hrc_s₂ hframe_s₂
  have h5_d1 := five_le_span (d + 1)
  refine ⟨s₁, s₃, (he.loop_iter (cond := .lt zero runFlag) ?_ hs₁).mono (by omega),
    hs₃, hrep_s₃, fun a ha_t ha_s => ?_, ?_⟩
  · simp [Cond.holds_lt, hs.zero_eq, hs.runFlag_eq]
  · rw [hframe_s₃ a (by omega), hframe_s₂ a (by omega) (by omega), hnext_away a ha_t (by omega)]
  · intro z T hcont
    have hiter : ExecWithin w eraseUnwind s₂ z (24 + T) := by
      refine (hbody.loop_iter (cond := .lt stackBase sp) ?_ hcont).mono (by omega)
      simp only [Cond.holds_lt, hs₂.stackBase_eq, hs₂.sp_eq]
      omega
    exact (hunwind₁ z (24 + T) hiter).mono (by omega)

/-- Execute the prefix of `eraseDescentBody` on an internal node with `m < M` and `m ≤ key ≤ M`,
joining the `key = m` (minimum promotion) and `key ≠ m` (coordinate splitting) paths via `WP.cut`
into a unified state before running `eraseTail`. -/
private theorem exists_execWithin_eraseBody_internal
    {d w stackBase₀ sp₀ base m M key newMin lo : ℕ} {i : Fin (universeSize d)}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d} {s : Data 32}
    {P : Data 32 → Prop}
    (hs : StackEntry stackBase₀ sp₀ base key s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hm_lt : m < M) (hge : m ≤ key) (hle : key ≤ M)
    (hdisj : base + span (d + 1) ≤ sp₀) (hfit : Fits w (sp₀ + (d + 1)))
    (hcase_eq : key = m → ∃ sM cM, summary.bounds = some (i.val, sM) ∧
      (cluster i).bounds = some (lo, cM) ∧ newMin = i.val * universeSize d + lo)
    (hcase_ne : key ≠ m → newMin = m ∧ i.val = key / universeSize d ∧ lo = key % universeSize d)
    (hrest : ∀ y, StackEntry stackBase₀ sp₀ base key y →
      y.regs high = i.val → y.regs low = lo →
      y.regs child = base + clusterOffset d i.val →
      y.regs q = universeSize d → y.regs t = span d →
      y.mem = Function.update s.mem (base + 1) newMin →
      WP w eraseTail y fun z T' => T' ≤ 16 ∧ P z) :
    ∃ z, ExecWithin w eraseDescentBody s z 50 ∧ P z := by
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  have h5_d := five_le_span d
  have h5_d1 := five_le_span (d + 1)
  have hsum_end := summary_end_le_span d
  dsimp only [summaryOffset] at hsum_end
  have hu_le : universeSize d ≤ span (d + 1) := (universeSize_le_span d).trans (span_le_succ d)
  have hqne : universeSize d ≠ 0 := Nat.ne_of_gt (universeSize_pos d)
  obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, hq, hspan⟩ := hr.1
  have hnot_lt_m : ¬key < m := not_lt.mpr hge
  have hnot_gt_M : ¬M < key := not_lt.mpr hle
  have hm_ne_M : m ≠ M := Nat.ne_of_lt hm_lt
  have hbase5 : Fits w (base + 5) := ha.of_le (by omega)
  apply WP.exists_execWithin
  unfold eraseDescentBody readAt writeAt
  wram_exec* -split [hpres, hm, hM, hq, hspan, splitSize, childSpan,
    hnot_lt_m, hnot_gt_M, hm_ne_M, hqne]
  refine WP.cut (fun y T₁ => T₁ ≤ 15 ∧ StackEntry stackBase₀ sp₀ base key y ∧
    y.regs high = i.val ∧ y.regs low = lo ∧
    y.regs child = base + clusterOffset d i.val ∧
    y.regs q = universeSize d ∧ y.regs t = span d ∧
    y.mem = Function.update s.mem (base + 1) newMin) ?_ ?_
  · by_cases hxm : key = m
    · obtain ⟨sM, cM, hbs, hbi, hnew⟩ := hcase_eq hxm
      have hsm_mem : s.mem (base + 5 + 1) = i.val := by
        have hh := hr.2.1.header
        simp only [Header, hbs, summaryOffset] at hh
        exact hh.2.1.1
      have hcm_mem : s.mem (base + 5 + (i.val + 1) * span d + 1) = lo := by
        have hh := (hr.2.2 i).header
        simp only [Header, hbi, clusterOffset] at hh
        simpa only [Nat.add_assoc] using hh.2.1.1
      have hend_i := cluster_end_le_span d i.isLt
      dsimp only [clusterOffset] at hend_i
      have hce := (ht.2.2.1 i).extrema_of_bounds hbi
      have hlow_lt : lo < universeSize d := hce.1.trans_lt hce.2.1
      have hf_sum1 : Fits w (base + 5 + 1) := ha.of_le (by omega)
      have hf_hi1 : Fits w (i.val + 1) := ha.of_le (by omega)
      have hf_ch1 : Fits w (base + 5 + (i.val + 1) * span d + 1) := ha.of_le (by omega)
      have hf_new : Fits w (i.val * universeSize d + lo) :=
        ha.of_le (by have := index_lt_span i.isLt hlow_lt; omega)
      wram_exec* [hxm, hsm_mem, hcm_mem]
      exact ⟨by struct_frame hs, by wram_simp, by wram_simp,
        by wram_simp [clusterOffset, Nat.add_assoc], by wram_simp, by wram_simp,
        by wram_simp [hnew]⟩
    · obtain ⟨hnew, hi_eq, hlo_eq⟩ := hcase_ne hxm
      obtain ⟨hdiv, hmod, hend_i⟩ := le_max_descent_safe (x := key) ht hr (by rw [hM]; omega)
      dsimp only [clusterOffset] at hend_i
      have hf_lo : Fits w (key % universeSize d) := ha.of_le (by omega)
      have hf_hi1 : Fits w (key / universeSize d + 1) := ha.of_le (by omega)
      have hf_ch : Fits w (base + 5 + (key / universeSize d + 1) * span d) := ha.of_le (by omega)
      wram_exec* [coordinates, hxm, hqne]
      exact ⟨by struct_frame hs, by wram_simp [hi_eq], by wram_simp [hlo_eq],
        by wram_simp [clusterOffset, hi_eq, Nat.add_assoc], by wram_simp, by wram_simp,
        by rw [hnew, ← hm]; wram_simp [Function.update_eq_self]⟩
  · rintro y T₁ ⟨hT₁, hy, hhi, hlo, hch, hyq, hyt, hymem⟩
    exact (hrest y hy hhi hlo hch hyq hyt hymem).mono fun z T' ⟨hT', hPz⟩ => ⟨by omega, hPz⟩

/-- Leaf deletion for a two-element leaf `m < M` with `m ≤ key ≤ M`. -/
private theorem erase_leaf_spec {w stackBase₀ sp₀ base key m M : ℕ} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s) (ht : (Tree.leaf (some (m, M))).Valid)
    (hr : Rep (Tree.leaf (some (m, M))) base s.mem) (hm_lt : m < M)
    (hlt_m : ¬key < m) (hgt_M : ¬M < key) (ha : Fits w (base + span 0)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (0 + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep ((Tree.leaf (some (m, M))).erase key) base s₃.mem ∧
      (∀ a, (a < base ∨ base + span 0 ≤ a) → (a < sp₀ ∨ sp₀ + 0 ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * 0 + T) := by
  have heq_mM : m ≠ M := Nat.ne_of_lt hm_lt
  have hMlt : M < 2 := (ht.extrema_of_bounds rfl).2.1
  have h5_le := five_le_span 0
  have hbase4 : Fits w (base + 4) := ha.of_le (by omega)
  obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, hq, hspan⟩ := hr.header
  apply erase_finish hs
  by_cases hxm : key = m
  · have her : (Tree.leaf (some (m, M))).erase key = Tree.leaf (some (M, M)) := by
      simp [Tree.erase, hxm, heq_mM]
    rw [her]; apply WP.exists_execWithin
    wram_exec* [eraseDescentBody, readAt, writeAt, hpres, hm, hM, hq, splitSize,
      hlt_m, hgt_M, heq_mM, hxm]
    refine ⟨by wram_simp, by constructor <;> wram_simp *, ?_, fun a ha' => by wram_simp⟩
    change Header 0 (some (M, M)) base _
    simp only [Header, Option.isSome_some, ↓reduceIte, splitSize, childSpan]
    exact ⟨by wram_simp [hpres], ⟨by wram_simp, by wram_simp [hM]⟩,
      by wram_simp [hq, splitSize], by wram_simp [hspan, childSpan]⟩
  · have hxM : key = M := by omega
    have her : (Tree.leaf (some (m, M))).erase key = Tree.leaf (some (m, m)) := by
      simp [Tree.erase, hxM, Ne.symm heq_mM]
    rw [her]; apply WP.exists_execWithin
    wram_exec* [eraseDescentBody, readAt, writeAt, hpres, hm, hM, hq, splitSize,
      hlt_m, hgt_M, heq_mM, hxm]
    refine ⟨by wram_simp, by constructor <;> wram_simp *, ?_, fun a ha' => by wram_simp⟩
    change Header 0 (some (m, m)) base _
    simp only [Header, Option.isSome_some, ↓reduceIte, splitSize, childSpan]
    exact ⟨by wram_simp [hpres], ⟨by wram_simp [hm], by wram_simp⟩,
      by wram_simp [hq, splitSize], by wram_simp [hspan, childSpan]⟩

/-- Shared post-recursion unwind step for both single-recursion branches on an internal node:
reads the updated parent header `[base, base + 5)` preserved across the child recursion and runs
`eraseUnwindBody_spec` to recompute `Tree.clusterMax`. -/
private theorem erase_unwind_node {d w stackBase₀ sp₀ base m M newMin : ℕ}
    {summary s' : Tree d} {cluster c' : Fin (universeSize d) → Tree d}
    {s s₂ : Data 32} (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hs₂ : EraseUnwindState stackBase₀ (sp₀ + 1) s₂)
    (hs₂_sp : s₂.mem sp₀ = base)
    (hs₂_h : ∀ k < 5, s₂.mem (base + k) = (Function.update s.mem (base + 1) newMin) (base + k))
    (hs'_val : s'.Valid) (hc'_val : ∀ k, (c' k).Valid)
    (ho' : ∀ k, s'.Contains k.val ↔ (c' k).bounds.isSome)
    (hrs₂ : Rep s' (base + summaryOffset) s₂.mem)
    (hrc₂ : ∀ k, Rep (c' k) (base + clusterOffset d k.val) s₂.mem)
    (hdisj : base + span (d + 1) ≤ sp₀) (hfit : Fits w (sp₀ + (d + 1))) :
    ∃ s₃, ExecWithin w eraseUnwindBody s₂ s₃ 22 ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep (Tree.node (some (newMin, Tree.clusterMax newMin s' c')) s' c') base s₃.mem ∧
      (∀ a, a ≠ base + 2 → s₃.mem a = s₂.mem a) := by
  obtain ⟨hpres : s.mem base = 1, ⟨_, _⟩, hq, hspan⟩ := hr.header
  exact eraseUnwindBody_spec hs₂ hs₂_sp
    (by simpa [hpres] using hs₂_h 0 (by decide))
    (by simpa using hs₂_h 1 (by decide))
    (by simpa [hq, splitSize] using hs₂_h 3 (by decide))
    (by simpa [hspan, childSpan] using hs₂_h 4 (by decide))
    hs'_val hc'_val ho' hrs₂ hrc₂ hdisj (hfit.of_le (by omega))

/-- Single-recursion case 1 on an internal node: when `cluster i` is a singleton containing `lo`,
clear `cluster i`'s `present` flag in `O(1)`, push the parent address, and recurse only on
`summary` with `i.val`. -/
private theorem erase_node_summary_spec {d w stackBase₀ sp₀ base key m M newMin lo : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d}
    {i : Fin (universeSize d)} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hm_lt : m < M) (hlt_m : ¬key < m) (hgt_M : ¬M < key)
    (htarget : Tree.eraseTarget m key summary cluster = some ⟨newMin, i, lo⟩)
    (hcase_eq : key = m → ∃ sM cM, summary.bounds = some (i.val, sM) ∧
      (cluster i).bounds = some (lo, cM) ∧ newMin = i.val * universeSize d + lo)
    (hcase_ne : key ≠ m →
      newMin = m ∧ i.val = key / universeSize d ∧ lo = key % universeSize d)
    (hcb : (cluster i).bounds = some (lo, lo))
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span (d + 1) ≤ sp₀)
    (hfit : Fits w (sp₀ + (d + 1)))
    (hrec : ∀ {s' : Data 32},
      StackEntry stackBase₀ (sp₀ + 1) (base + summaryOffset) i.val s' →
      Rep summary (base + summaryOffset) s'.mem →
      stackBase₀ ≤ sp₀ + 1 → base + summaryOffset + span d ≤ sp₀ + 1 →
      Fits w (sp₀ + 1 + d) →
      ∃ s₁ s₂, ExecWithin w eraseDescent s' s₁ (52 * (d + 1) + 2) ∧
        EraseUnwindState stackBase₀ (sp₀ + 1) s₂ ∧
        Rep (summary.erase i.val) (base + summaryOffset) s₂.mem ∧
        (∀ a, (a < base + summaryOffset ∨ base + summaryOffset + span d ≤ a) →
          (a < sp₀ + 1 ∨ sp₀ + 1 + d ≤ a) → s₂.mem a = s'.mem a) ∧
        ∀ z T, ExecWithin w eraseUnwind s₂ z T → ExecWithin w eraseUnwind s₁ z (24 * d + T)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1 + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep ((Tree.node (some (m, M)) summary cluster).erase key) base s₃.mem ∧
      (∀ a, (a < base ∨ base + span (d + 1) ≤ a) →
        (a < sp₀ ∨ sp₀ + (d + 1) ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * (d + 1) + T) := by
  have heq_mM : m ≠ M := Nat.ne_of_lt hm_lt
  have h5_d := five_le_span d
  have hend_i := cluster_end_le_span d i.isLt
  have hsum_end := summary_end_le_span d
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  have hf_ch2 : Fits w (base + clusterOffset d i.val + 2) := ha.of_le (by omega)
  let c' := Function.update cluster i ((cluster i).withBounds none)
  let s' := summary.erase i.val
  have her : (Tree.node (some (m, M)) summary cluster).erase key =
      Tree.node (some (newMin, Tree.clusterMax newMin s' c')) s' c' := by
    simp [Tree.erase, hlt_m, hgt_M, heq_mM, htarget, hcb, c', s']
  have hve := Tree.valid_erase ht key
  rw [her] at hve ⊢
  obtain ⟨-, hs'_val, hc'_val, ho', -⟩ := hve
  refine erase_push_step (P := base + summaryOffset) (X := i.val) hs hsp_le hdisj hfit ?_
    (by dsimp only [summaryOffset]; omega)
    (by dsimp only [summaryOffset] at hsum_end ⊢; omega) hrec
  refine exists_execWithin_eraseBody_internal hs ht hr hm_lt (not_lt.mp hlt_m)
    (not_lt.mp hgt_M) hdisj hfit hcase_eq hcase_ne fun y hy hhi hlo hch _ _ hym => ?_
  have hci_y : Rep (cluster i) (base + clusterOffset d i.val) y.mem :=
    rep_frame (hr.2.2 i) fun a ha_lo _ => by
      rw [hym, Function.update_of_ne]; dsimp only [clusterOffset] at ha_lo; omega
  have hhdr_i := hci_y.header
  simp only [Header, hcb] at hhdr_i
  obtain ⟨hy_ch1 : y.mem (base + clusterOffset d i.val) = 1, ⟨hy_cm, hy_cM⟩, _⟩ := hhdr_i
  wram_exec* [eraseTail, readAt, hhi, hlo, hch, hy_ch1, hy_cm, hy_cM]
  refine ⟨by struct_frame hy, by wram_simp, ?_, ?_, ?_⟩
  · exact rep_frame hr.2.1 fun a ha_lo ha_hi => by
      have hsc := summary_end_le_clusterOffset d i.val
      dsimp only [summaryOffset, clusterOffset] at ha_lo ha_hi hsc ⊢
      wram_simp [hym]; exact Function.update_of_ne (by omega) _ _
  · intro a ha_t ha_sp; wram_simp [hym]; exact Function.update_of_ne (by omega) _ _
  · intro s₂ hs₂ hrs₂ hframe₂
    have h1_lt : base + 1 < base + summaryOffset := by dsimp only [summaryOffset]; omega
    let m₁ := Function.update s.mem (base + clusterOffset d i.val) 0
    have hr₁ : Rep (.node (some (m, M)) summary c') base m₁ :=
      rep_replace_cluster hr i (by simpa only [writeBounds] using rep_writeBounds (hr.2.2 i) none)
        fun a ha => Function.update_of_ne (by omega) _ _
    let m₂ := fun a => if a < sp₀ ∧ a ≠ base + 1 then s₂.mem a else m₁ a
    have hr₂ : Rep (.node (some (m, M)) s' c') base m₂ := by
      refine rep_replace_summary hr₁ (rep_frame hrs₂ fun a ha_lo ha_hi => ?_) fun a ha => ?_
      · dsimp only [m₂, summaryOffset] at ha_lo ha_hi hsum_end ⊢; split_ifs <;> [rfl; omega]
      · dsimp only [m₂]
        split_ifs with hlt
        · rw [hframe₂ a ha (Or.inl (by omega))]
          have ha_sp : a ≠ sp₀ := by omega
          simp only [m₁, Data.set_mem, Data.write_mem, hym, Function.update_of_ne ha_sp]
          by_cases hach : a = base + clusterOffset d i.val <;>
            simp [hach, Function.update_of_ne hlt.2]
        · rfl
    refine erase_unwind_node (newMin := newMin) hr hs₂
      (by rw [hframe₂ sp₀ (by dsimp only [summaryOffset] at hsum_end ⊢; omega) (by omega)];
          wram_simp)
      (fun k hk => by
        rw [hframe₂ (base + k) (by dsimp only [summaryOffset]; omega) (by omega)]
        wram_simp [hym])
      hs'_val hc'_val ho' hrs₂ (fun k => rep_frame (hr₂.2.2 k) fun a ha_lo ha_hi => ?_) hdisj hfit
    have hend_k := cluster_end_le_span d k.isLt
    dsimp only [m₂, clusterOffset] at ha_lo ⊢; split_ifs <;> [rfl; omega]

/-- Single-recursion case 2 on an internal node: when `cluster i` has at least two elements
(`cm ≠ cM`), push the parent address and recurse only on `cluster i` with `lo`, leaving `summary`
untouched. -/
private theorem erase_node_cluster_spec {d w stackBase₀ sp₀ base key m M newMin lo cm cM : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d}
    {i : Fin (universeSize d)} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hm_lt : m < M) (hlt_m : ¬key < m) (hgt_M : ¬M < key)
    (htarget : Tree.eraseTarget m key summary cluster = some ⟨newMin, i, lo⟩)
    (hcase_eq : key = m → ∃ sM cM, summary.bounds = some (i.val, sM) ∧
      (cluster i).bounds = some (lo, cM) ∧ newMin = i.val * universeSize d + lo)
    (hcase_ne : key ≠ m →
      newMin = m ∧ i.val = key / universeSize d ∧ lo = key % universeSize d)
    (hcb : (cluster i).bounds = some (cm, cM)) (hcm : cm ≠ cM)
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span (d + 1) ≤ sp₀)
    (hfit : Fits w (sp₀ + (d + 1)))
    (hrec : ∀ {s' : Data 32},
      StackEntry stackBase₀ (sp₀ + 1) (base + clusterOffset d i.val) lo s' →
      Rep (cluster i) (base + clusterOffset d i.val) s'.mem →
      stackBase₀ ≤ sp₀ + 1 → base + clusterOffset d i.val + span d ≤ sp₀ + 1 →
      Fits w (sp₀ + 1 + d) →
      ∃ s₁ s₂, ExecWithin w eraseDescent s' s₁ (52 * (d + 1) + 2) ∧
        EraseUnwindState stackBase₀ (sp₀ + 1) s₂ ∧
        Rep ((cluster i).erase lo) (base + clusterOffset d i.val) s₂.mem ∧
        (∀ a, (a < base + clusterOffset d i.val ∨ base + clusterOffset d i.val + span d ≤ a) →
          (a < sp₀ + 1 ∨ sp₀ + 1 + d ≤ a) → s₂.mem a = s'.mem a) ∧
        ∀ z T, ExecWithin w eraseUnwind s₂ z T → ExecWithin w eraseUnwind s₁ z (24 * d + T)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1 + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep ((Tree.node (some (m, M)) summary cluster).erase key) base s₃.mem ∧
      (∀ a, (a < base ∨ base + span (d + 1) ≤ a) →
        (a < sp₀ ∨ sp₀ + (d + 1) ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * (d + 1) + T) := by
  have heq_mM : m ≠ M := Nat.ne_of_lt hm_lt
  have h5_d := five_le_span d
  have hend_i := cluster_end_le_span d i.isLt
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  let ch := base + clusterOffset d i.val
  have hch_lo : base + 5 ≤ ch := by dsimp only [ch, clusterOffset]; omega
  have hch_hi : ch + span d ≤ base + span (d + 1) := by dsimp only [ch]; omega
  have hf_ch2 : Fits w (ch + 2) := ha.of_le (by omega)
  let c' := Function.update cluster i ((cluster i).erase lo)
  have her : (Tree.node (some (m, M)) summary cluster).erase key =
      Tree.node (some (newMin, Tree.clusterMax newMin summary c')) summary c' := by
    simp [Tree.erase, hlt_m, hgt_M, heq_mM, htarget, hcb, hcm, c']
  have hve := Tree.valid_erase ht key
  rw [her] at hve ⊢
  obtain ⟨-, hs'_val, hc'_val, ho', -⟩ := hve
  refine erase_push_step (P := ch) (X := lo) hs hsp_le hdisj hfit ?_ hch_lo hch_hi hrec
  refine exists_execWithin_eraseBody_internal hs ht hr hm_lt (not_lt.mp hlt_m)
    (not_lt.mp hgt_M) hdisj hfit hcase_eq hcase_ne fun y hy _ hlo hch _ _ hym => ?_
  have hci_y : Rep (cluster i) (base + clusterOffset d i.val) y.mem :=
    rep_frame (hr.2.2 i) fun a ha_lo _ => by
      rw [hym, Function.update_of_ne]; dsimp only [clusterOffset] at ha_lo; omega
  have hhdr_i := hci_y.header
  simp only [Header, hcb] at hhdr_i
  obtain ⟨hy_ch1 : y.mem (base + clusterOffset d i.val) = 1, ⟨hy_cm, hy_cM⟩, _⟩ := hhdr_i
  wram_exec* [eraseTail, readAt, hlo, hch, hy_ch1, hy_cm, hy_cM, hcm]
  refine ⟨by struct_frame hy, by wram_simp, ?_, ?_, ?_⟩
  · exact rep_frame (hr.2.2 i) fun a ha_lo ha_hi => by
      dsimp only [ch, clusterOffset] at ha_lo ha_hi ⊢
      wram_simp [hym]; exact Function.update_of_ne (by omega) _ _
  · intro a ha_t ha_sp; wram_simp [hym]; exact Function.update_of_ne (by omega) _ _
  · intro s₂ hs₂ hrc_i₂ hframe₂
    let m₂ := fun a => if a < sp₀ ∧ a ≠ base + 1 then s₂.mem a else s.mem a
    have hr₂ : Rep (.node (some (m, M)) summary c') base m₂ := by
      refine rep_replace_cluster hr i (rep_frame hrc_i₂ fun a ha_lo ha_hi => ?_) fun a ha => ?_
      · dsimp only [m₂, ch, clusterOffset] at ha_lo ha_hi hch_hi ⊢; split_ifs <;> [rfl; omega]
      · dsimp only [m₂]
        split_ifs with hlt
        · rw [hframe₂ a ha (Or.inl (by omega))]
          have ha_sp : a ≠ sp₀ := by omega
          simp only [Data.set_mem, Data.write_mem, hym, Function.update_of_ne ha_sp,
            Function.update_of_ne hlt.2]
        · rfl
    refine erase_unwind_node (newMin := newMin) hr hs₂
      (by rw [hframe₂ sp₀ (by omega) (by omega)]; wram_simp)
      (fun k hk => by rw [hframe₂ (base + k) (by omega) (by omega)]; wram_simp [hym])
      hs'_val hc'_val ho'
      (rep_frame hr₂.2.1 fun a ha_lo ha_hi => by
        have := summary_end_le_span d
        dsimp only [m₂, summaryOffset] at this ha_lo ha_hi ⊢; split_ifs <;> [rfl; omega])
      (fun k => rep_frame (hr₂.2.2 k) fun a ha_lo ha_hi => by
        have hend_k := cluster_end_le_span d k.isLt
        dsimp only [m₂, clusterOffset] at ha_lo ⊢; split_ifs <;> [rfl; omega])
      hdisj hfit

/-- Shared absent-key no-op finish on an internal node when `eraseTail` exits in one pass without
modifying memory (`key ≠ m` so `newMin = m`). -/
private theorem erase_node_noop {d w stackBase₀ sp₀ base key m M newMin lo : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d} {i : Fin (universeSize d)}
    {s : Data 32} (hs : StackEntry stackBase₀ sp₀ base key s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hm_lt : m < M) (hlt_m : ¬key < m) (hgt_M : ¬M < key)
    (hcase_eq : key = m → ∃ sM cM, summary.bounds = some (i.val, sM) ∧
      (cluster i).bounds = some (lo, cM) ∧ newMin = i.val * universeSize d + lo)
    (hcase_ne : key ≠ m →
      newMin = m ∧ i.val = key / universeSize d ∧ lo = key % universeSize d)
    (hnew_m : newMin = m)
    (her : (Tree.node (some (m, M)) summary cluster).erase key =
      Tree.node (some (m, M)) summary cluster)
    (hdisj : base + span (d + 1) ≤ sp₀) (hfit : Fits w (sp₀ + (d + 1)))
    (htail : ∀ y : Data 32, StackEntry stackBase₀ sp₀ base key y →
      y.regs low = lo → y.regs child = base + clusterOffset d i.val → y.mem = s.mem →
      WP w eraseTail y fun z T' =>
        T' ≤ 16 ∧ z.regs runFlag = 0 ∧ EraseUnwindState stackBase₀ sp₀ z ∧
          Rep (Tree.node (some (m, M)) summary cluster) base z.mem ∧
          (∀ a, a < base ∨ base + span (d + 1) ≤ a → z.mem a = s.mem a)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1 + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep ((Tree.node (some (m, M)) summary cluster).erase key) base s₃.mem ∧
      (∀ a, (a < base ∨ base + span (d + 1) ≤ a) →
        (a < sp₀ ∨ sp₀ + (d + 1) ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * (d + 1) + T) := by
  have hm : s.mem (base + 1) = m := hr.1.2.1.1
  rw [her]; apply erase_finish hs
  refine exists_execWithin_eraseBody_internal hs ht hr hm_lt (not_lt.mp hlt_m) (not_lt.mp hgt_M)
    hdisj hfit hcase_eq hcase_ne fun y hy _ hlo hch _ _ hym =>
      htail y hy hlo hch (by rw [hym, hnew_m, ← hm, Function.update_eq_self])

/-- Internal-node certification for `eraseDescent` and `eraseUnwind` when `m < M` and
`m ≤ key ≤ M`, dispatching to absent-key exit, summary recursion, or cluster recursion. -/
private theorem erase_node_spec {d w stackBase₀ sp₀ base key m M : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hm_lt : m < M) (hlt_m : ¬key < m) (hgt_M : ¬M < key)
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span (d + 1) ≤ sp₀)
    (hfit : Fits w (sp₀ + (d + 1)))
    (hrec : ∀ {child : Tree d} {P X : ℕ} {s' : Data 32},
      StackEntry stackBase₀ (sp₀ + 1) P X s' → child.Valid → Rep child P s'.mem →
      stackBase₀ ≤ sp₀ + 1 → P + span d ≤ sp₀ + 1 → Fits w (sp₀ + 1 + d) →
      ∃ s₁ s₂, ExecWithin w eraseDescent s' s₁ (52 * (d + 1) + 2) ∧
        EraseUnwindState stackBase₀ (sp₀ + 1) s₂ ∧
        Rep (child.erase X) P s₂.mem ∧
        (∀ a, (a < P ∨ P + span d ≤ a) → (a < sp₀ + 1 ∨ sp₀ + 1 + d ≤ a) → s₂.mem a = s'.mem a) ∧
        ∀ z T, ExecWithin w eraseUnwind s₂ z T → ExecWithin w eraseUnwind s₁ z (24 * d + T)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1 + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep ((Tree.node (some (m, M)) summary cluster).erase key) base s₃.mem ∧
      (∀ a, (a < base ∨ base + span (d + 1) ≤ a) →
        (a < sp₀ ∨ sp₀ + (d + 1) ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * (d + 1) + T) := by
  have heq_mM : m ≠ M := Nat.ne_of_lt hm_lt
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  obtain ⟨newMin, i, lo, htarget, hcase_eq, hcase_ne⟩ :=
    eraseTarget_spec ht hm_lt (not_lt.mp hgt_M)
  have h5_d := five_le_span d
  have hend_i := cluster_end_le_span d i.isLt
  have hf_ch2 : Fits w (base + clusterOffset d i.val + 2) := ha.of_le (by omega)
  rcases hcb : (cluster i).bounds with _ | ⟨cm, cM⟩
  · refine erase_node_noop hs ht hr hm_lt hlt_m hgt_M hcase_eq hcase_ne
      (hcase_ne fun h => by obtain ⟨_, _, _, hbi, _⟩ := hcase_eq h; simp [hcb] at hbi).1
      (by simp [Tree.erase, hlt_m, hgt_M, heq_mM, htarget, hcb]) hdisj hfit
      fun y hy _ hch hym => ?_
    have hy_ch0 : y.mem (base + clusterOffset d i.val) = 0 := by
      rw [hym]; simpa only [hcb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
        (hr.2.2 i).header.1
    wram_exec* [eraseTail, hch, hy_ch0]
    exact ⟨by wram_simp, by constructor <;> wram_simp *, by wram_simp [hym, hr],
      fun _ _ => by wram_simp [hym]⟩
  · by_cases hcm : cm = cM
    · subst hcm
      by_cases hlow : lo = cm
      · subst hlow
        exact erase_node_summary_spec hs ht hr hm_lt hlt_m hgt_M htarget hcase_eq hcase_ne
          hcb hsp_le hdisj hfit fun he' => hrec he' ht.2.1
      · refine erase_node_noop hs ht hr hm_lt hlt_m hgt_M hcase_eq hcase_ne
          (hcase_ne fun h => by
            obtain ⟨_, _, _, hbi, _⟩ := hcase_eq h; rw [hcb] at hbi; cases hbi; exact hlow rfl).1
          (by simp [Tree.erase, hlt_m, hgt_M, heq_mM, htarget, hcb, hlow]) hdisj hfit
          fun y hy hlo hch hym => ?_
        have hhdr_i := (hr.2.2 i).header
        simp only [Header, hcb, Option.isSome_some, ↓reduceIte] at hhdr_i
        obtain ⟨hy_ch1, ⟨hy_cm, hy_cM⟩, _⟩ := hhdr_i
        rw [← hym] at hy_ch1 hy_cm hy_cM
        wram_exec* [eraseTail, readAt, hlo, hch, hy_ch1, hy_cm, hy_cM, hlow]
        exact ⟨by wram_simp, by constructor <;> wram_simp *, by wram_simp [hym, hr],
          fun _ _ => by wram_simp [hym]⟩
    · exact erase_node_cluster_spec hs ht hr hm_lt hlt_m hgt_M htarget hcase_eq hcase_ne
        hcb hcm hsp_le hdisj hfit fun he' => hrec he' (ht.2.2.1 i)

/-- Combined inductive certification of `eraseDescent` and CPS `eraseUnwind` at any depth. -/
private theorem erase_spec {d w stackBase₀ sp₀ base key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base key s) (ht : tree.Valid)
    (hr : Rep tree base s.mem) (hsp_le : stackBase₀ ≤ sp₀)
    (hdisj : base + span d ≤ sp₀) (hfit : Fits w (sp₀ + d)) :
    ∃ s₁ s₃, ExecWithin w eraseDescent s s₁ (52 * (d + 1) + 2) ∧
      EraseUnwindState stackBase₀ sp₀ s₃ ∧
      Rep (tree.erase key) base s₃.mem ∧
      (∀ a, (a < base ∨ base + span d ≤ a) → (a < sp₀ ∨ sp₀ + d ≤ a) → s₃.mem a = s.mem a) ∧
      ∀ z T, ExecWithin w eraseUnwind s₃ z T →
        ExecWithin w eraseUnwind s₁ z (24 * d + T) := by
  have ha : Fits w (base + span d) := hfit.of_le (by omega)
  have h5_le := five_le_span d
  have hbase4 : Fits w (base + 4) := ha.of_le (by omega)
  have hheader := hr.header
  rcases hb : tree.bounds with _ | ⟨m, M⟩ <;> rw [hb] at hheader
  · have h0 : s.mem base = 0 := hheader.1
    rw [Tree.erase_eq_of_not_contains ht (Tree.not_contains_of_bounds_none hb key)]
    apply erase_finish hs; apply WP.exists_execWithin
    wram_exec* [eraseDescentBody, h0]
    exact ⟨by wram_simp, by constructor <;> wram_simp *, by wram_simp [hr], fun _ _ => by wram_simp⟩
  obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, hq, hspan⟩ := hheader
  have he := ht.extrema_of_bounds hb
  by_cases hlt_m : key < m
  · rw [Tree.erase_eq_of_not_contains ht fun hc => by have := he.2.2.2.2 key hc; omega]
    apply erase_finish hs; apply WP.exists_execWithin
    wram_exec* [eraseDescentBody, readAt, hpres, hm, hlt_m]
    exact ⟨by wram_simp, by constructor <;> wram_simp *, by wram_simp [hr], fun _ _ => by wram_simp⟩
  by_cases hgt_M : M < key
  · rw [Tree.erase_eq_of_not_contains ht fun hc => by have := he.2.2.2.2 key hc; omega]
    apply erase_finish hs; apply WP.exists_execWithin
    wram_exec* [eraseDescentBody, readAt, hpres, hm, hM, hlt_m, hgt_M]
    exact ⟨by wram_simp, by constructor <;> wram_simp *, by wram_simp [hr], fun _ _ => by wram_simp⟩
  by_cases heq_mM : m = M
  · have her : tree.erase key = tree.withBounds none := by
      have hxm : key = m := by omega
      cases tree <;> (obtain rfl := hb; simp [Tree.erase, Tree.withBounds, heq_mM, hxm])
    rw [her]; apply erase_finish hs; apply WP.exists_execWithin
    wram_exec* [eraseDescentBody, readAt, hpres, hm, hM, hlt_m, hgt_M, heq_mM]
    refine ⟨by wram_simp, by constructor <;> wram_simp *, ?_, fun a ha' => by wram_simp⟩
    simpa only [writeBounds, Data.set_mem, Data.write_mem] using rep_writeBounds hr none
  have hm_lt : m < M := lt_of_le_of_ne he.1 heq_mM
  cases tree with
  | leaf b =>
    obtain rfl : b = some (m, M) := hb
    exact erase_leaf_spec hs ht hr hm_lt hlt_m hgt_M ha
  | @node d b summary cluster =>
    obtain rfl : b = some (m, M) := hb
    exact erase_node_spec hs ht hr hm_lt hlt_m hgt_M hsp_le hdisj hfit
      fun he' ht' hr' hsp' hd' hf' => erase_spec he' ht' hr' hsp' hd' hf'

/-- Complete certification of `erasePhase` (`eraseDescent; eraseUnwind`) from `sp = stackBase₀`:
executes in at most `76 * (d + 1) + 4` instructions, establishes `Rep (tree.erase key) base z.mem`,
restores `sp = stackBase₀`, and leaves all memory outside
`[base, base + span d) ∪ [stackBase₀, stackBase₀ + d)` unchanged. -/
theorem erase_loop_spec {d w stackBase₀ base key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ stackBase₀ base key s)
    (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hdisj : base + span d ≤ stackBase₀) (hfit : Fits w (stackBase₀ + d)) :
    ∃ z, ExecWithin w erasePhase s z (76 * (d + 1) + 4) ∧
      Rep (tree.erase key) base z.mem ∧
      z.regs sp = stackBase₀ ∧
      (∀ a, (a < base ∨ base + span d ≤ a) →
        (a < stackBase₀ ∨ stackBase₀ + d ≤ a) → z.mem a = s.mem a) := by
  obtain ⟨s₁, z, hs₁, hz, hrep, hframe, hunwind₁⟩ :=
    erase_spec hs ht hr le_rfl hdisj hfit
  have hunwind := hunwind₁ z 2
    (ExecWithin.loop_exit (by simp [Cond.holds_lt, hz.stackBase_eq, hz.sp_eq]))
  exact ⟨z, (hs₁.seq hunwind).mono (by omega), hrep, hz.sp_eq, hframe⟩

end Cslib.DataStructure.VanEmdeBoas.WordRAM
