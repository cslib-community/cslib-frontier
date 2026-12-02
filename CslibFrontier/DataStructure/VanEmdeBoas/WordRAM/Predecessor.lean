/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Predecessor
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Model
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Native van Emde Boas strict-predecessor certification

This module certifies the native strict-predecessor operation (`predecessorPhase`, i.e.,
`predecessorDescent` followed by `predecessorUnwind`) in
`CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Program` ([CLRS2009], Section 20.3, p. 552;
mirroring `Successor` in [Demaine2015VanEmdeBoas], p. 4).

During descent, each recursive cluster or summary call pushes a four-word continuation frame
(`kind`, `payload`, `q`, `t`) into the scratch stack `[stackBase₀, stackBase₀ + 4 * d)`.
Because each internal node stores its minimum `m` outside its clusters, a recursive summary call
may return absence (`found = 0`); when `predecessorUnwind` pops a summary frame (`kind = 1`) with
`found = 0`, it loads the parent's excluded minimum from `payload + 1` and sets `found = 1`.
Otherwise, summary unwind reads the maximal key of the predecessor cluster (`child + 2`), and
cluster unwind (`kind = 0`) adds `payload + out`.

## Main results

* `predecessor_loop_spec`: `predecessorPhase` executes in at most `67 * (d + 1) + 4` instructions,
  computes `tree.predecessor query` with canonical flag `found ∈ {0, 1}`, restores
  `sp = stackBase₀`, preserves `Rep tree base z.mem`, and leaves all memory outside
  `[stackBase₀, stackBase₀ + 4 * d)` unchanged.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 20.3][CLRS2009]
* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
-/

@[expose] public section

namespace Cslib.DataStructure.VanEmdeBoas.WordRAM

open Cslib.WordRAM
open Cslib.DataStructure.VanEmdeBoas

/-- Register and memory invariant at the start of a predecessor-unwind stage at stack pointer `sp₀`,
recording the optional result `ans` in `(found, out)`. -/
private structure PredUnwindState (stackBase₀ sp₀ : ℕ) (ans : Option ℕ) (mem : ℕ → ℕ)
    (s : Data 32) : Prop where
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  two_eq : s.regs two = 2
  five_eq : s.regs five = 5
  stackBase_eq : s.regs stackBase = stackBase₀
  sp_eq : s.regs sp = sp₀
  found_eq : s.regs found = if ans.isSome then 1 else 0
  out_eq : match ans with
    | none => s.regs out = 0
    | some v => s.regs out = v
  mem_eq : s.mem = mem

/-- One cluster-return unwind step (`kind = 0`) executes in at most 21 instructions and reconstructs
`some (pay + childAns)` in `(found, out)` at stack pointer `sp₀`. -/
private theorem predecessorUnwindBody_cluster_spec {w stackBase₀ sp₀ pay childAns : ℕ}
    {mem : ℕ → ℕ} {s : Data 32}
    (hs : PredUnwindState stackBase₀ (sp₀ + 4) (some childAns) mem s)
    (hk : mem sp₀ = 0) (hpay : mem (sp₀ + 1) = pay)
    (hsp : Fits w (sp₀ + 4)) (hout : Fits w (pay + childAns)) :
    ∃ s', ExecWithin w predecessorUnwindBody s s' 21 ∧
      PredUnwindState stackBase₀ sp₀ (some (pay + childAns)) mem s' := by
  have ⟨hz, ho, htwo, hfive, _, hsp_eq, hfound, hout_eq, hmem⟩ := hs
  dsimp only [Option.isSome_some, ↓reduceIte] at hfound
  apply WP.exists_execWithin
  wram_exec [predecessorUnwindBody, popFrame,
    hz, ho, htwo, hfive, hsp_eq, hfound, hout_eq, hmem, hk, hpay, Nat.add_sub_assoc, Nat.add_zero]
  struct_frame hs

/-- One summary-return unwind step when the summary returned absence (`kind = 1`, `found = 0`):
executes in at most 21 instructions and falls back to the parent minimum `mem (base + 1)`. -/
private theorem predecessorUnwindBody_summary_none_spec {w stackBase₀ sp₀ base m : ℕ}
    {mem : ℕ → ℕ} {s : Data 32}
    (hs : PredUnwindState stackBase₀ (sp₀ + 4) none mem s)
    (hk : mem sp₀ = 1) (hpay : mem (sp₀ + 1) = base) (hm : mem (base + 1) = m)
    (hbase1 : Fits w (base + 1)) (hsp : Fits w (sp₀ + 4)) :
    ∃ s', ExecWithin w predecessorUnwindBody s s' 21 ∧
      PredUnwindState stackBase₀ sp₀ (some m) mem s' := by
  have ⟨hz, ho, htwo, hfive, _, hsp_eq, hfound, hout_eq, hmem⟩ := hs
  dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfound
  apply WP.exists_execWithin
  wram_exec [predecessorUnwindBody, popFrame, readAt,
    hz, ho, htwo, hfive, hsp_eq, hfound, hout_eq, hmem, hk, hpay, hm,
    Nat.add_sub_assoc, Nat.add_zero]
  struct_frame hs

/-- One summary-return unwind step when the summary returned cluster `j` (`kind = 1`, `found = 1`):
executes in at most 21 instructions and reconstructs `some (j * universeSize d + cM)` from the
cached maximum at `cluster[j] + 2`. -/
private theorem predecessorUnwindBody_summary_some_spec {d w stackBase₀ sp₀ base j cM : ℕ}
    {mem : ℕ → ℕ} {s : Data 32}
    (hs : PredUnwindState stackBase₀ (sp₀ + 4) (some j) mem s)
    (hk : mem sp₀ = 1) (hpay : mem (sp₀ + 1) = base)
    (hqv : mem (sp₀ + 2) = universeSize d) (htv : mem (sp₀ + 3) = span d)
    (hj : j < universeSize d)
    (hcM : mem (base + 5 + (j + 1) * span d + 2) = cM) (hcM_lt : cM < universeSize d)
    (ha : Fits w (base + span (d + 1))) (hsp : Fits w (sp₀ + 4)) :
    ∃ s', ExecWithin w predecessorUnwindBody s s' 21 ∧
      PredUnwindState stackBase₀ sp₀ (some (j * universeSize d + cM)) mem s' := by
  have ⟨hz, ho, htwo, hfive, _, hsp_eq, hfound, hout_eq, hmem⟩ := hs
  dsimp only [Option.isSome_some, ↓reduceIte] at hfound
  have hend := cluster_end_le_span d hj
  dsimp only [clusterOffset] at hend
  have hj1 : Fits w (j + 1) :=
    ha.of_le (by have := (universeSize_le_span d).trans (span_le_succ d); omega)
  have hch2 : Fits w (base + 5 + (j + 1) * span d + 2) :=
    ha.of_le (by have := five_le_span d; omega)
  have hans : Fits w (j * universeSize d + cM) :=
    ha.of_le (by have := index_lt_span hj hcM_lt; omega)
  apply WP.exists_execWithin
  wram_exec [predecessorUnwindBody, popFrame, readAt,
    hz, ho, htwo, hfive, hsp_eq, hfound, hout_eq, hmem, hk, hpay, hqv, htv, hcM,
    Nat.add_sub_assoc, Nat.add_zero]
  struct_frame hs

/-- Unwind a summary-return frame (`kind = 1`) for `Tree.predecessor` on an internal node: handles
both summary absence (falling back to the parent minimum `m`) and summary success (reading the
maximal key of cluster `j`). -/
private theorem predecessor_summary_unwind {d w stackBase₀ sp₀ base m M : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d} {i : Fin (universeSize d)}
    {mem s₁mem : ℕ → ℕ} {s₂ : Data 32}
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base mem)
    (hdisj : base + span (d + 1) ≤ sp₀) (hfit : Fits w (sp₀ + 4 * (d + 1)))
    (hs₂ : PredUnwindState stackBase₀ (sp₀ + 4) (summary.predecessor i.val) s₁mem s₂)
    (hk : s₁mem sp₀ = 1) (hpay : s₁mem (sp₀ + 1) = base)
    (hqv : s₁mem (sp₀ + 2) = universeSize d) (htv : s₁mem (sp₀ + 3) = span d)
    (hlow : ∀ a < sp₀, s₁mem a = mem a) :
    ∃ s₃, ExecWithin w predecessorUnwindBody s₂ s₃ 21 ∧
      PredUnwindState stackBase₀ sp₀
        (match summary.predecessor i.val with
        | some j =>
          if hj : j < universeSize d then (cluster ⟨j, hj⟩).maximum.map (j * universeSize d + ·)
          else none
        | none => some m) s₁mem s₃ := by
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  have h5_d1 := five_le_span (d + 1)
  cases hsum : summary.predecessor i.val with
  | none =>
    rw [hsum] at hs₂
    have hm_s₁ : s₁mem (base + 1) = m := (hlow (base + 1) (by omega)).trans hr.1.2.1.1
    exact predecessorUnwindBody_summary_none_spec hs₂ hk hpay hm_s₁
      (ha.of_le (by omega)) (hfit.of_le (by omega))
  | some j =>
    rw [hsum] at hs₂
    have hjspec := (Tree.predecessor_eq_some_iff ht.2.1 i.val j).mp hsum
    have hj : j < universeSize d := ht.2.1.contains_lt hjspec.1
    let k : Fin (universeSize d) := ⟨j, hj⟩
    obtain ⟨⟨cm, cM⟩, hck⟩ := Option.isSome_iff_exists.mp ((ht.2.2.2.1 k).mp hjspec.1)
    have hcM_lt : cM < universeSize d := ((ht.2.2.1 k).extrema_of_bounds hck).2.1
    have hend_j := cluster_end_le_span d hj
    have h5_d := five_le_span d
    dsimp only [clusterOffset] at hend_j
    have hcM_s₁ : s₁mem (base + 5 + (j + 1) * span d + 2) = cM := by
      have hh := (hr.2.2 k).header
      simp only [Header, hck, clusterOffset, k] at hh
      exact (hlow _ (by omega)).trans (by simpa only [Nat.add_assoc] using hh.2.1.2)
    simpa only [dite_eq_left hj, Tree.maximum, k, hck, Option.map_some] using
      predecessorUnwindBody_summary_some_spec hs₂ hk hpay hqv htv hj hcM_s₁ hcM_lt
        ha (hfit.of_le (by omega))

/-- Unwind a cluster-return frame (`kind = 0`) when `(cluster i).minimum.any (· < lo) = true`. -/
private theorem predecessor_cluster_unwind {d w stackBase₀ sp₀ base lo cm cM : ℕ}
    {cluster : Fin (universeSize d) → Tree d} {i : Fin (universeSize d)}
    {s₁mem : ℕ → ℕ} {s₂ : Data 32}
    (hci : (cluster i).Valid) (hcb : (cluster i).bounds = some (cm, cM)) (hcm_lo : cm < lo)
    (hdisj : base + span (d + 1) ≤ sp₀) (hfit : Fits w (sp₀ + 4 * (d + 1)))
    (hs₂ : PredUnwindState stackBase₀ (sp₀ + 4) ((cluster i).predecessor lo) s₁mem s₂)
    (hk : s₁mem sp₀ = 0) (hpay : s₁mem (sp₀ + 1) = i.val * universeSize d) :
    ∃ s₃, ExecWithin w predecessorUnwindBody s₂ s₃ 21 ∧
      PredUnwindState stackBase₀ sp₀
        (((cluster i).predecessor lo).map (i.val * universeSize d + ·)) s₁mem s₃ := by
  obtain ⟨y, hy_lt, hy_pred⟩ := Tree.predecessor_isSome_of_gt_min hci hcb hcm_lo
  rw [hy_pred] at hs₂ ⊢
  exact predecessorUnwindBody_cluster_spec hs₂ hk hpay (hfit.of_le (by omega))
    (hfit.of_le (by have := index_lt_span i.isLt hy_lt; omega))

/-- Summary-recursion step on an internal node when `cluster i` has no element strictly below
`query % universeSize d`. -/
private theorem predecessor_node_summary_step {d w stackBase₀ sp₀ base query m M : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d} {i : Fin (universeSize d)}
    {s : Data 32} (hs : StackEntry stackBase₀ sp₀ base query s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hgt_M : ¬M < query) (hgt_m : m < query) (hi_eq : i.val = query / universeSize d)
    (hc_min : (cluster i).minimum.any (· < query % universeSize d) = false)
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span (d + 1) ≤ sp₀)
    (hfit : Fits w (sp₀ + 4 * (d + 1)))
    (hstep : ∃ next, ExecWithin w predecessorDescentBody s next 42 ∧
      StackEntry stackBase₀ (sp₀ + 4) (base + 5) i.val next ∧
      (next.mem sp₀ = 1 ∧ next.mem (sp₀ + 1) = base ∧
        next.mem (sp₀ + 2) = universeSize d ∧ next.mem (sp₀ + 3) = span d) ∧
      (∀ a, a < sp₀ ∨ sp₀ + 4 ≤ a → next.mem a = s.mem a))
    (hrec : ∀ {next : Data 32},
      StackEntry stackBase₀ (sp₀ + 4) (base + 5) i.val next →
      Rep summary (base + 5) next.mem → stackBase₀ ≤ sp₀ + 4 →
      base + 5 + span d ≤ sp₀ + 4 → Fits w (sp₀ + 4 + 4 * d) →
      ∃ s₁ s₂, ExecWithin w predecessorDescent next s₁ (44 * (d + 1) + 2) ∧
        (∀ a, a < sp₀ + 4 ∨ sp₀ + 4 + 4 * d ≤ a → s₁.mem a = next.mem a) ∧
        PredUnwindState stackBase₀ (sp₀ + 4) (summary.predecessor i.val) s₁.mem s₂ ∧
        ∀ z T, ExecWithin w predecessorUnwind s₂ z T →
          ExecWithin w predecessorUnwind s₁ z (23 * d + T)) :
    ∃ s₁ s₃, ExecWithin w predecessorDescent s s₁ (44 * (d + 1 + 1) + 2) ∧
      (∀ a, a < sp₀ ∨ sp₀ + 4 * (d + 1) ≤ a → s₁.mem a = s.mem a) ∧
      PredUnwindState stackBase₀ sp₀
        ((Tree.node (some (m, M)) summary cluster).predecessor query) s₁.mem s₃ ∧
      ∀ z T, ExecWithin w predecessorUnwind s₃ z T →
        ExecWithin w predecessorUnwind s₁ z (23 * (d + 1) + T) := by
  have hsum_end : base + 5 + span d ≤ base + span (d + 1) := by
    have := summary_end_le_span d; dsimp only [summaryOffset] at this; omega
  have hpred_eq : (Tree.node (some (m, M)) summary cluster).predecessor query =
      match summary.predecessor i.val with
      | some j =>
        if hj : j < universeSize d then (cluster ⟨j, hj⟩).maximum.map (j * universeSize d + ·)
        else none
      | none => some m := by
    simp only [Tree.predecessor, hgt_M, not_le.mpr hgt_m, ← hi_eq, i.isLt, ↓reduceIte, ↓reduceDIte,
      Fin.eta, hc_min, Bool.false_eq_true]
    rfl
  rw [hpred_eq]
  refine stack4_push_step hs hsp_le hfit hstep
    (fun hentry' haway hfit' => by
      have hrc' : Rep summary (base + 5) _ :=
        rep_frame hr.2.1 fun a _ _ => haway a (Or.inl (by omega))
      obtain ⟨s₁, s₂, hs₁, hfr₁, hs₂, hu₁⟩ := hrec hentry' hrc' (by omega) (by omega) hfit'
      exact ⟨s₁, s₂, hs₁, hfr₁, hs₂, hs₂.stackBase_eq, hs₂.sp_eq, hu₁⟩)
    fun _ _ hs₂ hk hpay hqv htv hlow =>
      predecessor_summary_unwind ht hr hdisj hfit hs₂ hk hpay hqv htv hlow

/-- Internal-node certification for `predecessorDescent` and `predecessorUnwind` when
`m < query ≤ M`. -/
private theorem predecessor_node_spec {d w stackBase₀ sp₀ base query m M : ℕ}
    {summary : Tree d} {cluster : Fin (universeSize d) → Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base query s)
    (ht : (Tree.node (some (m, M)) summary cluster).Valid)
    (hr : Rep (Tree.node (some (m, M)) summary cluster) base s.mem)
    (hgt_M : ¬M < query) (hgt_m : m < query)
    (hsp_le : stackBase₀ ≤ sp₀) (hdisj : base + span (d + 1) ≤ sp₀)
    (hfit : Fits w (sp₀ + 4 * (d + 1)))
    (hrec : ∀ {child : Tree d} {P X : ℕ} {next : Data 32},
      StackEntry stackBase₀ (sp₀ + 4) P X next → child.Valid → Rep child P next.mem →
      stackBase₀ ≤ sp₀ + 4 → P + span d ≤ sp₀ + 4 → Fits w (sp₀ + 4 + 4 * d) →
      ∃ s₁ s₂, ExecWithin w predecessorDescent next s₁ (44 * (d + 1) + 2) ∧
        (∀ a, a < sp₀ + 4 ∨ sp₀ + 4 + 4 * d ≤ a → s₁.mem a = next.mem a) ∧
        PredUnwindState stackBase₀ (sp₀ + 4) (child.predecessor X) s₁.mem s₂ ∧
        ∀ z T, ExecWithin w predecessorUnwind s₂ z T →
          ExecWithin w predecessorUnwind s₁ z (23 * d + T)) :
    ∃ s₁ s₃, ExecWithin w predecessorDescent s s₁ (44 * (d + 1 + 1) + 2) ∧
      (∀ a, a < sp₀ ∨ sp₀ + 4 * (d + 1) ≤ a → s₁.mem a = s.mem a) ∧
      PredUnwindState stackBase₀ sp₀
        ((Tree.node (some (m, M)) summary cluster).predecessor query) s₁.mem s₃ ∧
      ∀ z T, ExecWithin w predecessorUnwind s₃ z T →
        ExecWithin w predecessorUnwind s₁ z (23 * (d + 1) + T) := by
  have ha : Fits w (base + span (d + 1)) := hfit.of_le (by omega)
  have hbase4 : Fits w (base + 4) := ha.of_le (by have := five_le_span (d + 1); omega)
  obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, hq, hspan⟩ := hr.header
  obtain ⟨hi, hlo, hend⟩ := le_max_descent_safe (x := query) ht hr (by rw [hM]; omega)
  have hu_le : universeSize d ≤ span (d + 1) := (universeSize_le_span d).trans (span_le_succ d)
  have hqne : universeSize d ≠ 0 := Nat.ne_of_gt (universeSize_pos d)
  have hw_lo : Fits w (query % universeSize d) := ha.of_le (by omega)
  have hw_hi1 : Fits w (query / universeSize d + 1) := ha.of_le (by omega)
  have hw_ch1 : Fits w (base + 5 + (query / universeSize d + 1) * span d + 1) :=
    ha.of_le (by have := five_le_span d; dsimp only [clusterOffset] at hend; omega)
  let i : Fin (universeSize d) := ⟨query / universeSize d, hi⟩
  let ch := base + clusterOffset d i.val
  have hch_eq : base + 5 + (query / universeSize d + 1) * span d = ch := Nat.add_assoc base 5 _
  have hhdr_i := (hr.2.2 i).header
  rcases hcb : (cluster i).bounds with _ | ⟨cm, cM⟩ <;> rw [hcb] at hhdr_i
  · have hch0 : s.mem (base + 5 + (query / universeSize d + 1) * span d) = 0 := by
      rw [hch_eq]
      simpa only [ch, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hhdr_i.1
    refine predecessor_node_summary_step (i := i) hs ht hr hgt_M hgt_m rfl
      (by simp [Tree.minimum, hcb]) hsp_le hdisj hfit ?_ (fun he' => hrec he' ht.2.1)
    apply WP.exists_execWithin
    wram_exec* [predecessorDescentBody, readAt, coordinates, descendSummary, pushFrame,
      hpres, hm, hM, hq, hspan, splitSize, childSpan, hgt_M, hgt_m, hqne, hch0]
    exact ⟨by struct_frame hs, ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
      by mem_frame⟩
  · obtain ⟨hch1 : s.mem ch = 1, ⟨hcm_ch, _⟩, _⟩ := hhdr_i
    have hch_ne0 : s.mem (base + 5 + (query / universeSize d + 1) * span d) ≠ 0 := by
      rw [hch_eq, hch1]; decide
    have hcm : s.mem (base + 5 + (query / universeSize d + 1) * span d + 1) = cm := hch_eq ▸ hcm_ch
    by_cases hcm_lo : cm < query % universeSize d
    · have hw_pay : Fits w (query / universeSize d * universeSize d) :=
        ha.of_le (by have := index_lt_span hi (universeSize_pos d); omega)
      have hch_end : ch + span d ≤ base + span (d + 1) := hend
      rw [show (Tree.node (some (m, M)) summary cluster).predecessor query =
          ((cluster i).predecessor (query % universeSize d)).map (i.val * universeSize d + ·) by
        simp only [Tree.predecessor, hgt_M, not_le.mpr hgt_m, hi, ↓reduceIte, ↓reduceDIte,
          i, Tree.minimum, hcb, Option.map_some, Option.any_some, hcm_lo, decide_true]]
      refine stack4_push_step (P := ch) (qv := universeSize d) (tv := span d) hs hsp_le hfit ?_
        (fun hentry' haway hfit' => by
          obtain ⟨s₁, s₂, hs₁, hfr₁, hs₂, hu₁⟩ := hrec hentry' (ht.2.2.1 i)
            (rep_frame (hr.2.2 i) fun a _ _ => haway a (Or.inl (by omega)))
            (by omega) (by omega) hfit'
          exact ⟨s₁, s₂, hs₁, hfr₁, hs₂, hs₂.stackBase_eq, hs₂.sp_eq, hu₁⟩)
        fun _ _ hs₂ hk hpay _ _ _ =>
          predecessor_cluster_unwind (ht.2.2.1 i) hcb hcm_lo hdisj hfit hs₂ hk hpay
      apply WP.exists_execWithin
      wram_exec* [predecessorDescentBody, readAt, coordinates, descendCluster, pushFrame,
        hpres, hm, hM, hq, hspan, splitSize, childSpan, hgt_M, hgt_m, hqne, hch_ne0, hcm, hcm_lo]
      exact ⟨by struct_frame hs, ⟨by wram_simp, by wram_simp [i], by wram_simp, by wram_simp⟩,
        by mem_frame⟩
    · refine predecessor_node_summary_step (i := i) hs ht hr hgt_M hgt_m rfl
        (by simp [Tree.minimum, hcb, hcm_lo]) hsp_le hdisj hfit ?_ (fun he' => hrec he' ht.2.1)
      apply WP.exists_execWithin
      wram_exec* [predecessorDescentBody, readAt, coordinates, descendSummary, pushFrame,
        hpres, hm, hM, hq, hspan, splitSize, childSpan, hgt_M, hgt_m, hqne, hch_ne0, hcm, hcm_lo]
      exact ⟨by struct_frame hs, ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
        by mem_frame⟩

/-- Combined inductive certification of `predecessorDescent` and CPS `predecessorUnwind` for both
present and absent predecessors at any depth. -/
private theorem predecessor_spec {d w stackBase₀ sp₀ base query : ℕ} {tree : Tree d}
    {s : Data 32} (hs : StackEntry stackBase₀ sp₀ base query s) (ht : tree.Valid)
    (hr : Rep tree base s.mem) (hsp_le : stackBase₀ ≤ sp₀)
    (hdisj : base + span d ≤ sp₀) (hfit : Fits w (sp₀ + 4 * d)) :
    ∃ s₁ s₃, ExecWithin w predecessorDescent s s₁ (44 * (d + 1) + 2) ∧
      (∀ a, a < sp₀ ∨ sp₀ + 4 * d ≤ a → s₁.mem a = s.mem a) ∧
      PredUnwindState stackBase₀ sp₀ (tree.predecessor query) s₁.mem s₃ ∧
      ∀ z T, ExecWithin w predecessorUnwind s₃ z T →
        ExecWithin w predecessorUnwind s₁ z (23 * d + T) := by
  have ha : Fits w (base + span d) := hfit.of_le (by omega)
  have hbase4 : Fits w (base + 4) := ha.of_le (by have := five_le_span d; omega)
  have hheader := hr.header
  rcases hb : tree.bounds with _ | ⟨m, M⟩ <;> rw [hb] at hheader
  · have hnone : tree.predecessor query = none := by
      cases tree <;> simp_all [Tree.bounds, Tree.predecessor]
    have h0 : s.mem base = 0 := hheader.1
    rw [hnone]; apply stack4_finish hs; apply WP.exists_execWithin
    wram_exec* [predecessorDescentBody, finishNone, h0]
    exact ⟨by wram_simp *, by wram_simp, by wram_simp,
      by constructor <;> wram_simp * [Option.isSome, Bool.false_eq_true]⟩
  obtain ⟨hpres : s.mem base = 1, ⟨hm, hM⟩, hq, hspan⟩ := hheader
  by_cases hgt_M : M < query
  · have hsome : tree.predecessor query = some M := by
      cases tree <;> simp_all [Tree.bounds, Tree.predecessor]
    rw [hsome]; apply stack4_finish hs; apply WP.exists_execWithin
    wram_exec* [predecessorDescentBody, readAt, finishMax, hpres, hM, hgt_M]
    exact ⟨by wram_simp *, by wram_simp, by wram_simp,
      by constructor <;> wram_simp * [Option.isSome]⟩
  by_cases hgt_m : m < query
  · cases tree with
    | leaf b =>
      obtain rfl : b = some (m, M) := hb
      have hsome : (Tree.leaf (some (m, M))).predecessor query = some m := by
        simp [Tree.predecessor, hgt_M, hgt_m]
      rw [hsome]; apply stack4_finish hs; apply WP.exists_execWithin
      wram_exec* [predecessorDescentBody, readAt, finishMin,
        hpres, hm, hM, hq, splitSize, hgt_M, hgt_m]
      exact ⟨by wram_simp *, by wram_simp, by wram_simp,
        by constructor <;> wram_simp * [Option.isSome]⟩
    | @node d b summary cluster =>
      obtain rfl : b = some (m, M) := hb
      exact predecessor_node_spec hs ht hr hgt_M hgt_m hsp_le hdisj hfit
        fun he' ht' hr' hsp' hd' hf' => predecessor_spec he' ht' hr' hsp' hd' hf'
  · have hnone : tree.predecessor query = none := by
      cases tree with
      | leaf b => obtain rfl : b = some (m, M) := hb; simp [Tree.predecessor, hgt_M, hgt_m]
      | node b _ _ =>
        obtain rfl : b = some (m, M) := hb; simp [Tree.predecessor, hgt_M, not_lt.mp hgt_m]
    rw [hnone]; apply stack4_finish hs; apply WP.exists_execWithin
    wram_exec* [predecessorDescentBody, readAt, finishNone, hpres, hm, hM, hgt_M, hgt_m]
    exact ⟨by wram_simp *, by wram_simp, by wram_simp,
      by constructor <;> wram_simp * [Option.isSome, Bool.false_eq_true]⟩

/-- Complete certification of `predecessorPhase` (`predecessorDescent; predecessorUnwind`) from
`sp = stackBase₀`: executes in at most `67 * (d + 1) + 4` instructions, computes
`tree.predecessor query` with canonical `found ∈ {0, 1}`, restores `sp = stackBase₀`, preserves
`Rep tree base z.mem`, and leaves all memory outside `[stackBase₀, stackBase₀ + 4 * d)` unchanged.
-/
theorem predecessor_loop_spec {d w stackBase₀ base query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : StackEntry stackBase₀ stackBase₀ base query s)
    (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hdisj : base + span d ≤ stackBase₀) (hfit : Fits w (stackBase₀ + 4 * d)) :
    ∃ z, ExecWithin w predecessorPhase s z (67 * (d + 1) + 4) ∧
      z.regs found = (if (tree.predecessor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.predecessor query ∧
      z.regs sp = stackBase₀ ∧
      Rep tree base z.mem ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨s₁, z, hs₁, hframe, hz, hunwind₁⟩ :=
    predecessor_spec hs ht hr le_rfl hdisj hfit
  have hunwind := hunwind₁ z 2
    (ExecWithin.loop_exit (by simp [Cond.holds_lt, hz.stackBase_eq, hz.sp_eq]))
  have hrep : Rep tree base z.mem := by
    rw [hz.mem_eq]
    exact rep_frame hr fun a _ ha_hi => hframe a (Or.inl (by omega))
  have hans : (if z.regs found = 0 then none else some (z.regs out)) = tree.predecessor query := by
    rcases hp : tree.predecessor query with _ | v
    · have hf := hz.found_eq
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
      simp [hf]
    · have hz' := hz
      rw [hp] at hz'
      have hf := hz'.found_eq
      have ho := hz'.out_eq
      simp only [Option.isSome_some, ↓reduceIte] at hf
      simp [hf, ho]
  exact ⟨z, (hs₁.seq hunwind).mono (by omega), hz.found_eq, hans, hz.sp_eq, hrep,
    fun a ha => by rw [hz.mem_eq]; exact hframe a ha⟩

end Cslib.DataStructure.VanEmdeBoas.WordRAM
