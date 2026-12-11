/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1MicroTable
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree

import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Linear-Time Word-RAM Euler Tour on CSR Rooted Trees

This module implements and verifies the iterative stack-based DFS Word-RAM routine
`eulerTourCode` over `Cslib.WordRAM.Basis.standard` (`Fin 28`). Given a rooted tree `T` on
`Fin n` (`n ≥ 1`) stored in Compressed Sparse Row (CSR) format `(childOffset, flatChildren)`,
`eulerTourCode` writes `T.eulerTour`, `T.eulerDepth`, and `T.firstOcc` in `64 * n + 24`
instructions and `7 * n - 2` workspace words.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.eulerTourCode`: iterative linear-time
  Word-RAM Euler tour builder on CSR rooted trees.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.eulerTourCode_spec`: exact correctness
  and `64 * n + 24` instruction bound matching `T.eulerTour`, `T.eulerDepth`, and `T.firstOcc`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.eulerTourCode_not_readsWidth`,
  `eulerTourCode_isRandFree`: width-blindness and determinism of `eulerTourCode`.

## Implementation notes

* The loop invariant `EulerDFSInv` tracks an explicit logical DFS stack of `(vertex, childIdx)`
  frames linked to `T.eulerRem`, using named `Prop`-valued structures `EulerFrameWF` and
  `EulerFrameLink` so every stack-frame field is accessed by name rather than unnamed chains.
* Termination and the exact `64 * n + 24` instruction bound follow from the strictly decreasing
  potential `(2 * n - 1 - t) + (if sp = 0 then 0 else 1)`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Reg

/-! ### Iterative Euler Tour Subprograms -/

/-- Descend branch of `eulerTourStepCode`: advance child cursor and push next child onto stack. -/
private def eulerTourDescendCode : Code .standard 28 := ram[
  w8 ← w6 + one;
  *w5 ← w8;
  w8 ← logBase + w6;
  w8 ← *w8;
  w9 ← blkSize + w0;
  *w9 ← w8;
  w9 ← padBase + w8;
  w9 ← *w9;
  w7 ← blkSq + w0;
  *w7 ← w9;
  w0 ← w0 + one;
  w2 ← w2 + one;
  w9 ← tourBase + w1;
  *w9 ← w8;
  w9 ← numBlk + w1;
  *w9 ← w2;
  w9 ← firstBase + w8;
  *w9 ← w1;
  w1 ← w1 + one ]

/-- Ascend branch of `eulerTourStepCode`: pop top vertex and emit parent revisit if stack nonempty.
-/
private def eulerTourAscendCode : Code .standard 28 := ram[
  w0 ← w3;
  if zero < w0 then [
    w2 ← w2 - one;
    w8 ← w0 - one;
    w8 ← blkSize + w8;
    w8 ← *w8;
    w9 ← tourBase + w1;
    *w9 ← w8;
    w9 ← numBlk + w1;
    *w9 ← w2;
    w1 ← w1 + one
  ] else [
    w2 ← w2
  ] ]

/-- One iteration of the iterative stack DFS in `eulerTourCode`: either descends to the next child
of the top stack vertex (pushing it and recording its first occurrence), or pops the finished
vertex and emits its parent if the stack remains nonempty. -/
private def eulerTourStepCode : Code .standard 28 := ram[
  w3 ← w0 - one;
  w4 ← blkSize + w3;
  w4 ← *w4;
  w5 ← blkSq + w3;
  w6 ← *w5;
  w7 ← padBase + w4;
  w7 ← w7 + one;
  w7 ← *w7;
  if w6 < w7 then [
    ⟪eulerTourDescendCode⟫
  ] else [
    ⟪eulerTourAscendCode⟫
  ] ]

/-- Linear-time iterative Word-RAM Euler tour builder on a CSR rooted tree:
takes `n` in `nVerts`, `root` in `w0`, `offBase` in `w1`, `childBase` in `w2`, and workspace
`etBase` in `w3`, writing `tour[0..2n-2]` at `tourBase = etBase + 2n`, `depth[0..2n-2]` at
`etBase + 4n - 1`, and `firstOcc[0..n-1]` at `firstBase = etBase + 6n - 2`, while leaving
`mLen = 2n - 1` and preserving registers `0..2` and `12, 15..17`. -/
def eulerTourCode : Code .standard 28 := ram[
  mLen ← two * nVerts;
  mLen ← mLen - one;
  padBase ← w1;
  logBase ← w2;
  blkSize ← w3;
  blkSq ← w3 + nVerts;
  tourBase ← blkSq + nVerts;
  numBlk ← tourBase + mLen;
  firstBase ← numBlk + mLen;
  *blkSize ← w0;
  w4 ← padBase + w0;
  w4 ← *w4;
  *blkSq ← w4;
  *tourBase ← w0;
  *numBlk ← zero;
  w4 ← firstBase + w0;
  *w4 ← zero;
  w0 ← one;
  w1 ← one;
  w2 ← zero;
  while zero < w0 do [
    ⟪eulerTourStepCode⟫
  ] ]

/-- `eulerTourCode` never reads physical word width. -/
theorem eulerTourCode_not_readsWidth : ¬eulerTourCode.ReadsWidth := by decide

/-- `eulerTourCode` is deterministic (`rand`-free). -/
theorem eulerTourCode_isRandFree : eulerTourCode.IsRandFree := by decide

/-! ### DFS Stack Invariants and Step Lemmas -/

/-- Pure lemma: if `c` occurs at index `t` of `l` and at no earlier index, then `l.idxOf c = t`. -/
private theorem idxOf_eq_of_first {α : Type*} [DecidableEq α] {l : List α} {t : ℕ} {c : α}
    (ht : t < l.length) (hget : l[t] = c) (hprev : ∀ i (hi : i < t), l[i]'(lt_trans hi ht) ≠ c) :
    l.idxOf c = t := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a tl ih =>
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      subst hget
      simp
    | succ t =>
      simp only [List.getElem_cons_succ] at hget
      have hne : a ≠ c := hprev 0 (Nat.zero_lt_succ t)
      rw [List.idxOf_cons_ne tl hne]
      congr 1
      exact ih (by simpa using ht) hget fun i hi => hprev (i + 1) (Nat.succ_lt_succ hi)

/-- Well-formedness of a single DFS stack frame `(u, idx)` at depth `d` in memory. -/
private structure EulerFrameWF {n : ℕ} (T : RootedTree n) (etBase d : ℕ) (f : Fin n × ℕ)
    (mem : ℕ → ℕ) : Prop where
  idx_le : f.2 ≤ (T.children f.1).length
  depth_eq : T.depth f.1 = d
  node_mem : mem (etBase + d) = f.1.val
  edge_mem : mem (etBase + n + d) = T.childOffset f.1.val + f.2

/-- Parent-child linkage between adjacent DFS stack frames `child` and `par`. -/
private structure EulerFrameLink {n : ℕ} (T : RootedTree n) (child par : Fin n × ℕ) : Prop where
  mem_take : child.1 ∈ (T.children par.1).take par.2
  parent_eq : T.parent child.1 = par.1
  ne_root : child.1 ≠ T.root

/-- Logical invariant for the iterative Euler tour DFS on `T : RootedTree n` with stack `stk`
(head = top of stack). -/
private structure EulerDFSInv {n : ℕ} (T : RootedTree n) (offBase childBase etBase : ℕ)
    (m0 : ℕ → ℕ) (stk : List (Fin n × ℕ)) (z : Data 28) : Prop where
  h0 : z.regs zero = 0
  h1 : z.regs one = 1
  h2 : z.regs two = 2
  hn : z.regs nVerts = n
  hm : z.regs mLen = 2 * n - 1
  hoff : z.regs padBase = offBase
  hch : z.regs logBase = childBase
  hsn : z.regs blkSize = etBase
  hse : z.regs blkSq = etBase + n
  htb : z.regs tourBase = etBase + 2 * n
  hdb : z.regs numBlk = etBase + 4 * n - 1
  hfb : z.regs firstBase = etBase + 6 * n - 2
  hsp : z.regs w0 = stk.length
  ht_pos : 1 ≤ z.regs w1
  ht_le : z.regs w1 ≤ 2 * n - 1
  hcurD : ∀ hne : stk ≠ [], z.regs w2 = T.depth (stk.head hne).1 ∧ z.regs w2 = stk.length - 1
  hstk_wf : ∀ j (hj : j < stk.length),
    EulerFrameWF T etBase (stk.length - 1 - j) (stk[j]'hj) z.mem
  hstk_link : ∀ j (hj : j + 1 < stk.length),
    EulerFrameLink T (stk[j]'(by omega)) (stk[j + 1]'hj)
  htour_eq : T.eulerTour.take (z.regs w1) ++
      T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = T.eulerTour
  htour_mem : ∀ i (hi : i < z.regs w1),
    z.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega)).val ∧
    z.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i
  hfirst_mem : ∀ v : Fin n, v ∈ T.eulerTour.take (z.regs w1) →
    z.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v
  hunvis : ∀ j (hj : j < stk.length), ∀ c ∈ (T.children (stk[j]'hj).1).drop (stk[j]'hj).2,
    ∀ i (hi : i < z.regs w1), ¬T.IsAncestor c (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega))
  hstk_seen : ∀ f ∈ stk, f.1 ∈ T.eulerTour.take (z.regs w1)
  hframe : ∀ a, ¬(etBase ≤ a ∧ a < etBase + 7 * n - 2) → z.mem a = m0 a

/-- Every deeper frame on a linked DFS stack is a descendant of every shallower frame. -/
private theorem eulerDFS_isAncestor_of_link {n : ℕ} (T : RootedTree n) {stk : List (Fin n × ℕ)}
    (hstk_link : ∀ j (hj : j + 1 < stk.length),
      EulerFrameLink T (stk[j]'(by omega)) (stk[j + 1]'hj)) :
    ∀ {a b : ℕ} (ha : a < stk.length) (hb : b < stk.length), a ≤ b →
      T.IsAncestor (stk[b]'hb).1 (stk[a]'ha).1 := by
  suffices ∀ d {a b : ℕ} (ha : a < stk.length) (hb : b < stk.length), b - a ≤ d → a ≤ b →
      T.IsAncestor (stk[b]'hb).1 (stk[a]'ha).1 from
    fun {a b} ha hb hab => this (b - a) ha hb le_rfl hab
  intro d
  induction d with
  | zero =>
    intro a b ha hb hdiff hab
    have hba : b = a := by omega
    subst hba
    exact T.isAncestor_refl _
  | succ d ih =>
    intro a b ha hb hdiff hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact T.isAncestor_refl _
    · have hb1 : b - 1 < stk.length := by omega
      have hprev := ih ha hb1 (by omega) (by omega)
      have hlink := hstk_link (b - 1) (by omega)
      have hstep : T.IsAncestor (stk[b]'hb).1 (stk[b - 1]'hb1).1 := by
        have hbeq : b - 1 + 1 = b := by omega
        have hpar := hlink.parent_eq
        simp only [hbeq] at hpar
        exact (T.isAncestor_iff_eq_or_parent _ _).mpr
          (Or.inr ⟨hlink.ne_root, hpar ▸ T.isAncestor_refl _⟩)
      exact T.isAncestor_trans hstep hprev

/-- Pure execution lemma for `eulerTourDescendCode`: executes the 19 straight-line instructions
and returns the exact updated registers and memory. -/
private theorem eulerTourDescendCode_exec {w offBase childBase etBase n sp t edgeVal cVal
    offCVal : ℕ}
    {z1 : Data 28}
    (hz1_1 : z1.regs one = 1) (hz1_off : z1.regs padBase = offBase)
    (hz1_ch : z1.regs logBase = childBase) (hz1_sn : z1.regs blkSize = etBase)
    (hz1_se : z1.regs blkSq = etBase + n) (hz1_tb : z1.regs tourBase = etBase + 2 * n)
    (hz1_db : z1.regs numBlk = etBase + 4 * n - 1)
    (hz1_fb : z1.regs firstBase = etBase + 6 * n - 2)
    (hw0 : z1.regs w0 = sp) (hw1 : z1.regs w1 = t) (hw2 : z1.regs w2 = sp - 1)
    (hw5 : z1.regs w5 = etBase + n + (sp - 1)) (hw6 : z1.regs w6 = edgeVal)
    (hmem_ch : z1.mem (childBase + edgeVal) = cVal)
    (hmem_offc : z1.mem (offBase + cVal) = offCVal)
    (hne_ch : childBase + edgeVal ≠ etBase + n + (sp - 1))
    (hne_oc1 : offBase + cVal ≠ etBase + sp)
    (hne_oc2 : offBase + cVal ≠ etBase + n + (sp - 1))
    (hf_e1 : Fits w (edgeVal + 1)) (hf_ch : Fits w (childBase + edgeVal))
    (hf_sn2 : Fits w (etBase + sp)) (hf_oc : Fits w (offBase + cVal))
    (hf_se2 : Fits w (etBase + n + sp)) (hf_sp1' : Fits w (sp + 1))
    (hf_d1 : Fits w (sp - 1 + 1)) (hf_tb : Fits w (etBase + 2 * n + t))
    (hf_db : Fits w (etBase + 4 * n - 1 + t)) (hf_fb : Fits w (etBase + 6 * n - 2 + cVal))
    (hf_t1 : Fits w (t + 1)) :
    ∃ z', ExecWithin w eulerTourDescendCode z1 z' 19 ∧
      (∀ r : Fin 28, r.val < 18 → z'.regs r = z1.regs r) ∧
      z'.regs w0 = sp + 1 ∧ z'.regs w1 = t + 1 ∧ z'.regs w2 = sp - 1 + 1 ∧
      z'.mem =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
                  (etBase + sp) cVal)
                (etBase + n + sp) offCVal)
              (etBase + 2 * n + t) cVal)
            (etBase + 4 * n - 1 + t) (sp - 1 + 1))
          (etBase + 6 * n - 2 + cVal) t := by
  have h1 : Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1)
      (childBase + edgeVal) = cVal := by rw [Function.update_of_ne hne_ch, hmem_ch]
  have h2 : Function.update (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
      (etBase + sp) cVal (offBase + cVal) = offCVal := by
    rw [Function.update_of_ne hne_oc1, Function.update_of_ne hne_oc2, hmem_offc]
  refine (fun h : WP w eulerTourDescendCode z1 fun z' T_s =>
      T_s ≤ 19 ∧ (∀ r : Fin 28, r.val < 18 → z'.regs r = z1.regs r) ∧
      z'.regs w0 = sp + 1 ∧ z'.regs w1 = t + 1 ∧ z'.regs w2 = sp - 1 + 1 ∧
      z'.mem =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
                  (etBase + sp) cVal)
                (etBase + n + sp) offCVal)
              (etBase + 2 * n + t) cVal)
            (etBase + 4 * n - 1 + t) (sp - 1 + 1))
          (etBase + 6 * n - 2 + cVal) t =>
    let ⟨z', _, he, ht, hr, hw0', hw1', hw2', hm⟩ := h
    ⟨z', he.mono ht, hr, hw0', hw1', hw2', hm⟩) ?_
  wram_exec [eulerTourDescendCode, hz1_1, hz1_off, hz1_ch, hz1_sn, hz1_se, hz1_tb, hz1_db, hz1_fb,
    hw0, hw1, hw2, hw5, hw6, h1, h2, hf_e1, hf_ch, hf_sn2, hf_oc, hf_se2, hf_sp1',
    hf_d1, hf_tb, hf_db, hf_fb, hf_t1]
  refine ⟨fun r hr18 => by
      simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18],
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hmem_ch, hmem_offc]⟩

/-- Pure invariant preservation lemma for `hunvis` across one DFS descend step. -/
private theorem eulerDFS_hunvis_descend {n : ℕ} (T : RootedTree n)
    {u : Fin n} {idx t : ℕ} {rest : List (Fin n × ℕ)}
    (hidx_lt : idx < (T.children u).length)
    (ht_lt : t < 2 * n - 1)
    (htour_t : T.eulerTour[t]'(by rw [T.length_eulerTour]; exact ht_lt) =
      (T.children u)[idx]'hidx_lt)
    (hstk_link : ∀ j (hj : j + 1 < ((u, idx) :: rest).length),
      EulerFrameLink T (((u, idx) :: rest)[j]'(by omega)) (((u, idx) :: rest)[j + 1]'hj))
    (hunvis : ∀ j (hj : j < ((u, idx) :: rest).length),
      ∀ c ∈ (T.children (((u, idx) :: rest)[j]'hj).1).drop (((u, idx) :: rest)[j]'hj).2,
      ∀ i (hi : i < t),
        ¬T.IsAncestor c (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega))) :
    ∀ j (hj : j < (((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest).length),
      ∀ c' ∈ (T.children ((((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest)[j]'hj).1).drop
          ((((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest)[j]'hj).2,
      ∀ i (hi : i < t + 1),
        ¬T.IsAncestor c' (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega)) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set c := (T.children u)[idx]'hidx_lt
  set stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
  have hc_mem : c ∈ T.children u := List.getElem_mem hidx_lt
  have huc : T.IsAncestor u c := T.isAncestor_of_mem_children hc_mem
  have hdrop_eq : (T.children u).drop idx = c :: (T.children u).drop (idx + 1) :=
    List.drop_eq_getElem_cons hidx_lt
  intro j hj c' hc' i hi'
  by_cases hit : i = t
  · -- At the newly emitted position `t`, the emitted vertex is `c`.
    subst hit
    rw [htour_t]
    rcases j with _ | _ | j
    · simp only [stk', List.getElem_cons_zero, List.drop_zero] at hc'
      have hdc' := T.depth_of_mem_children hc'
      intro hanc
      have := hanc.depth_le
      omega
    · simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero] at hc'
      have hnod_drop : (c :: (T.children u).drop (idx + 1)).Nodup := by
        rw [← hdrop_eq]
        exact (List.drop_sublist idx (T.children u)).nodup (T.children_nodup u)
      have hne_cc' : c' ≠ c := fun he => (List.nodup_cons.mp hnod_drop).1 (he ▸ hc')
      intro hanc
      exact T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hc') hc_mem hne_cc'
        hanc (T.isAncestor_refl c)
    · have hj_old : j + 1 < stk.length := by
        simp only [stk', List.length_cons] at hj
        simp only [stk, List.length_cons]
        omega
      have hlink := hstk_link j hj_old
      have hmem_prev := hlink.mem_take
      have hmem_c' : c' ∈
          (T.children (stk[j + 1]'hj_old).1).drop (stk[j + 1]'hj_old).2 := by
        simpa [stk', stk] using hc'
      have hnod := T.children_nodup (stk[j + 1]'hj_old).1
      rw [← List.take_append_drop (stk[j + 1]'hj_old).2 (T.children _),
        List.nodup_append] at hnod
      obtain ⟨_, _, hnod_disj⟩ := hnod
      have hne_ch : c' ≠ (stk[j]'(by omega)).1 := fun he =>
        hnod_disj _ hmem_prev _ (he ▸ hmem_c') rfl
      have hanc_u : T.IsAncestor (stk[j]'(by omega)).1 u := by
        have h1 := eulerDFS_isAncestor_of_link T hstk_link (a := 0) (b := j)
          (by simp) (by simp only [stk] at hj_old; omega) (Nat.zero_le _)
        simpa [stk] using h1
      have hanc_prev : T.IsAncestor (stk[j]'(by omega)).1 c := T.isAncestor_trans hanc_u huc
      intro hanc
      exact T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hmem_c')
        (List.mem_of_mem_take hmem_prev) hne_ch hanc hanc_prev
  · -- At strictly earlier positions `i < t`, defer to `hunvis` on `stk`.
    have hilt : i < t := by omega
    rcases j with _ | _ | j
    · simp only [stk', List.getElem_cons_zero, List.drop_zero] at hc'
      have hcc' : T.IsAncestor c c' := T.isAncestor_of_mem_children hc'
      intro hanc
      exact hunvis 0 (by simp [stk]) c (by
        simp only [stk, List.getElem_cons_zero, hdrop_eq]
        exact List.mem_cons_self ..)
        i hilt (T.isAncestor_trans hcc' hanc)
    · simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero] at hc'
      exact hunvis 0 (by simp [stk]) c' (by
        simp only [stk, List.getElem_cons_zero, hdrop_eq]
        exact List.mem_cons_of_mem c hc') i hilt
    · have hj_old : j + 1 < stk.length := by
        simp only [stk', List.length_cons] at hj
        simp only [stk, List.length_cons]
        omega
      exact hunvis (j + 1) hj_old c' (by simpa [stk', stk] using hc') i hilt

/-- Helper: evaluating the 6-fold memory update of `eulerTourDescendCode` at any address
`a ≥ etBase + 6 * n - 2` distinct from `etBase + 6 * n - 2 + cVal` returns `m a`. -/
private theorem eulerDescend_mem_first_ne {etBase n sp t edgeVal cVal offCVal a : ℕ} {m : ℕ → ℕ}
    (hsp_lt : sp < n) (ht_lt : t < 2 * n - 1)
    (ha_ge : etBase + 6 * n - 2 ≤ a) (ha_ne : a ≠ etBase + 6 * n - 2 + cVal) :
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update m (etBase + n + (sp - 1)) (edgeVal + 1))
              (etBase + sp) cVal)
            (etBase + n + sp) offCVal)
          (etBase + 2 * n + t) cVal)
        (etBase + 4 * n - 1 + t) (sp - 1 + 1))
      (etBase + 6 * n - 2 + cVal) t a = m a := by
  update_simp

private theorem eulerTourDescendCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n))
    {m0 : ℕ → ℕ}
    (hoff_mem : ∀ u ≤ n, m0 (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      m0 (childBase + e) = (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val)
    {u : Fin n} {idx : ℕ} {rest : List (Fin n × ℕ)} {z z1 : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 ((u, idx) :: rest) z)
    (hidx_lt : idx < (T.children u).length)
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw0 : z1.regs w0 = ((u, idx) :: rest).length)
    (hw1 : z1.regs w1 = z.regs w1)
    (hw2 : z1.regs w2 = ((u, idx) :: rest).length - 1)
    (hw5 : z1.regs w5 = etBase + n + (((u, idx) :: rest).length - 1))
    (hw6 : z1.regs w6 = T.childOffset u.val + idx) :
    ∃ z', ExecWithin w eulerTourDescendCode z1 z' 19 ∧
      EulerDFSInv T offBase childBase etBase m0
        (((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest) z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  -- Phase 1: relate the next child `c` to `T.eulerTour[t]` and `T.firstOcc c`.
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set sp := stk.length
  set t := z.regs w1
  set c := (T.children u)[idx]'hidx_lt
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have hsp_pos : 1 ≤ sp := by simp [sp, stk]
  have htop_wf := hinv.hstk_wf 0 (by simp [stk])
  simp only [stk, List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  have hdu_sp : T.depth u = sp - 1 := htop_wf.depth_eq
  have hmem_sn := htop_wf.node_mem
  have hc_mem : c ∈ T.children u := List.getElem_mem hidx_lt
  obtain ⟨hc_ne, hc_par⟩ := (T.mem_children_iff u c).mp hc_mem
  have hdc : T.depth c = T.depth u + 1 := T.depth_of_mem_children hc_mem
  have hsp_lt_n : sp < n := by
    have := T.depth_lt c
    omega
  have hdrop_eq : (T.children u).drop idx = c :: (T.children u).drop (idx + 1) :=
    List.drop_eq_getElem_cons hidx_lt
  have hrem_push : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) =
      c :: T.eulerRem (((c, 0) :: (u, idx + 1) :: rest).map fun f =>
        (f.1, (T.children f.1).drop f.2)) := by
    simp only [stk, List.map_cons, hdrop_eq, List.drop_zero]
    exact T.eulerRem_push u c ((T.children u).drop (idx + 1)) _
  have hrem_len : T.eulerTour.length = 2 * n - 1 := T.length_eulerTour
  have htake_len : (T.eulerTour.take t).length = t := by
    rw [List.length_take]
    have := hinv.ht_le
    omega
  have ht_lt : t < 2 * n - 1 := by
    have hlen_eq := congrArg List.length hinv.htour_eq
    rw [List.length_append, htake_len, hrem_push, List.length_cons, hrem_len] at hlen_eq
    omega
  have htour_t : T.eulerTour[t]'(by omega) = c := by
    have h1 := congrArg (fun l => l[t]?) hinv.htour_eq
    rw [List.getElem?_append_right (by rw [htake_len]), htake_len, Nat.sub_self, hrem_push,
      List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  have hfirst_c : T.firstOcc c = t := by
    refine idxOf_eq_of_first (by omega) htour_t fun i hi => ?_
    have hnot := hinv.hunvis 0 (by simp [stk]) c (by
      simp only [stk, List.getElem_cons_zero, hdrop_eq]
      exact List.mem_cons_self ..) i hi
    intro heq
    exact hnot (heq ▸ T.isAncestor_refl c)
  have hflat_e := T.flatChildren_getElem u hidx_lt
  have he_lt : T.childOffset u.val + idx < n - 1 := by
    have := hflat_e.1
    rwa [T.length_flatChildren] at this
  have hmem_ch : z1.mem (childBase + (T.childOffset u.val + idx)) = c.val := by
    rw [hmem_eq, hinv.hframe _ (by omega), hch_mem _ he_lt]
    exact congrArg Fin.val hflat_e.2
  have hmem_offc : z1.mem (offBase + c.val) = T.childOffset c.val := by
    rw [hmem_eq, hinv.hframe _ (by omega), hoff_mem c.val (le_of_lt c.isLt)]
  have hoff_c_le : T.childOffset c.val ≤ n - 1 := by
    rw [← T.childOffset_n]
    exact T.childOffset_mono (le_of_lt c.isLt)
  -- Phase 2: execute the 19 straight-line descend instructions via `eulerTourDescendCode_exec`.
  obtain ⟨z', hexec, hregs', hw0', hw1', hw2', hmem'⟩ :=
    eulerTourDescendCode_exec
      ((hregs_lt one (by decide)).trans hinv.h1)
      ((hregs_lt padBase (by decide)).trans hinv.hoff)
      ((hregs_lt logBase (by decide)).trans hinv.hch)
      ((hregs_lt blkSize (by decide)).trans hinv.hsn)
      ((hregs_lt blkSq (by decide)).trans hinv.hse)
      ((hregs_lt tourBase (by decide)).trans hinv.htb)
      ((hregs_lt numBlk (by decide)).trans hinv.hdb)
      ((hregs_lt firstBase (by decide)).trans hinv.hfb)
      hw0 hw1 hw2 hw5 hw6 hmem_ch hmem_offc (by omega) (by omega) (by omega)
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega))
  rw [hmem_eq] at hmem'
  set stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
  have hlen_stk' : stk'.length = sp + 1 := by simp [stk', sp, stk]
  have htake_succ : T.eulerTour.take (t + 1) = T.eulerTour.take t ++ [c] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), htour_t]
    rfl
  have hr_eq : ∀ r : Fin 28, r.val < 18 → z'.regs r = z.regs r := fun r hr =>
    (hregs' r hr).trans (hregs_lt r hr)
  refine ⟨z', hexec, ?_, fun r _ hr18 => hr_eq r hr18, by
    rw [hw0', hw1', hsp_eq]
    have ht_lt' : z.regs w1 < 2 * n - 1 := ht_lt
    simp only [show sp + 1 ≠ 0 by omega, show sp ≠ 0 by omega, ↓reduceIte]
    dsimp only [t]
    omega⟩
  -- Phase 3: re-establish `EulerDFSInv` on the pushed stack `stk'`.
  refine
    { h0 := (hr_eq zero (by decide)).trans hinv.h0
      h1 := (hr_eq one (by decide)).trans hinv.h1
      h2 := (hr_eq two (by decide)).trans hinv.h2
      hn := (hr_eq nVerts (by decide)).trans hinv.hn
      hm := (hr_eq mLen (by decide)).trans hinv.hm
      hoff := (hr_eq padBase (by decide)).trans hinv.hoff
      hch := (hr_eq logBase (by decide)).trans hinv.hch
      hsn := (hr_eq blkSize (by decide)).trans hinv.hsn
      hse := (hr_eq blkSq (by decide)).trans hinv.hse
      htb := (hr_eq tourBase (by decide)).trans hinv.htb
      hdb := (hr_eq numBlk (by decide)).trans hinv.hdb
      hfb := (hr_eq firstBase (by decide)).trans hinv.hfb
      hsp := by rw [hw0', hlen_stk']
      ht_pos := by
        rw [hw1']
        omega
      ht_le := by
        rw [hw1']
        omega
      hcurD := fun _ => ⟨by rw [hw2']; simp only [stk', List.head_cons]; omega,
        by rw [hw2', hlen_stk']; omega⟩
      hstk_wf := fun j hj => ?_
      hstk_link := fun j hj => ?_
      htour_eq := by
        rw [hw1', htake_succ, List.append_assoc, List.singleton_append, ← hrem_push]
        exact hinv.htour_eq
      htour_mem := fun i hi => ?_
      hfirst_mem := fun v hv => ?_
      hunvis := fun j hj c' hc' i hi => ?_
      hstk_seen := fun f hf => by
        rw [hw1', htake_succ, List.mem_append, List.mem_singleton]
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact Or.inr rfl
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · exact Or.inl (hinv.hstk_seen (u, idx) (by simp [stk]))
          · exact Or.inl (hinv.hstk_seen f (by simp [stk, hf2]))
      hframe := fun a ha => by
        rw [hmem']
        update_simp
        exact hinv.hframe a ha }
  · -- `hstk_wf`: verify stack frames `0` (new child `c`), `1` (updated `u`), and `≥ 2` (unchanged).
    rcases j with _ | _ | j
    · simp only [stk', List.getElem_cons_zero, hlen_stk']
      refine ⟨Nat.zero_le _, by dsimp only; omega, ?_, ?_⟩
      · rw [hmem']
        simp only [Nat.add_sub_cancel, Nat.sub_zero]
        update_simp
      · rw [hmem']
        simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero]
        update_simp
    · simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero, hlen_stk']
      have hidx1 : sp + 1 - 1 - 1 = sp - 1 := by omega
      refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
      · rw [hmem', hidx1]
        update_simp
        exact hmem_sn
      · rw [hmem', hidx1]
        update_simp
    · have hj_old : j + 1 < stk.length := by
        simp only [stk', List.length_cons] at hj
        simp only [stk, List.length_cons]
        omega
      have hwf := hinv.hstk_wf (j + 1) hj_old
      have hidx_eq : sp + 1 - 1 - (j + 2) = sp - 1 - (j + 1) := by omega
      simp only [stk', List.getElem_cons_succ, hlen_stk', hidx_eq]
      simp only [stk, List.getElem_cons_succ] at hwf
      have hdep := hwf.depth_eq
      refine ⟨hwf.idx_le, by omega, ?_, ?_⟩
      · rw [hmem']
        update_simp
        exact hwf.node_mem
      · rw [hmem']
        update_simp
        exact hwf.edge_mem
  · -- `hstk_link`
    rcases j with _ | j
    · simp only [stk', List.getElem_cons_zero, List.getElem_cons_succ]
      refine ⟨?_, hc_par, hc_ne⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hj_old : j + 1 < stk.length := by
        simp only [stk', List.length_cons] at hj
        simp only [stk, List.length_cons]
        omega
      have hl := hinv.hstk_link j hj_old
      cases j with
      | zero =>
        simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [stk, List.getElem_cons_zero, List.getElem_cons_succ] at hl
        exact ⟨hl.mem_take, hl.parent_eq, hl.ne_root⟩
      | succ j =>
        simp only [stk', List.getElem_cons_succ]
        simp only [stk, List.getElem_cons_succ] at hl
        exact hl
  · -- `htour_mem`
    have hi' : i < t + 1 := by
      rw [hw1'] at hi
      exact hi
    by_cases hit : i = t
    · subst hit
      constructor
      · rw [hmem']
        update_simp
        rw [htour_t]
      · rw [hmem']
        update_simp
        have hdt : T.eulerDepth t = sp := by
          unfold RootedTree.eulerDepth
          rw [List.getElem?_eq_getElem (by omega), htour_t]
          dsimp only
          omega
        omega
    · have hilt : i < t := by omega
      constructor
      · rw [hmem']
        update_simp
        exact (hinv.htour_mem i hilt).1
      · rw [hmem']
        update_simp
        exact (hinv.htour_mem i hilt).2
  · -- `hfirst_mem`
    have hv' : v ∈ T.eulerTour.take (t + 1) := by
      rw [hw1'] at hv
      exact hv
    rw [htake_succ, List.mem_append, List.mem_singleton] at hv'
    rcases hv' with hv_old | rfl
    · have hne_vc : v ≠ c := fun he => by
        subst he
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv_old
        rw [List.length_take] at hi
        have hilt : i < t := by omega
        have hget' : T.eulerTour[i]'(by omega) = c := by simpa [List.getElem_take] using hget
        exact hinv.hunvis 0 (by simp [stk]) c (by
          simp only [stk, List.getElem_cons_zero, hdrop_eq]
          exact List.mem_cons_self ..)
          i hilt (hget' ▸ T.isAncestor_refl c)
      rw [hmem']
      rw [eulerDescend_mem_first_ne hsp_lt_n ht_lt (by omega)
        (fun he => hne_vc (Fin.ext (by omega)))]
      exact hinv.hfirst_mem v hv_old
    · rw [hmem', Function.update_self]
      exact hfirst_c.symm
  · -- `hunvis`
    exact eulerDFS_hunvis_descend T hidx_lt ht_lt htour_t hinv.hstk_link hinv.hunvis j hj c' hc' i
      (by rw [hw1'] at hi; exact hi)

private theorem eulerTourAscendCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hfit : Fits w (etBase + 7 * n)) {m0 : ℕ → ℕ}
    {u : Fin n} {idx : ℕ} {rest : List (Fin n × ℕ)} {z z1 : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 ((u, idx) :: rest) z)
    (hidx_eq : idx = (T.children u).length)
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw1 : z1.regs w1 = z.regs w1)
    (hw2 : z1.regs w2 = ((u, idx) :: rest).length - 1)
    (hw3 : z1.regs w3 = ((u, idx) :: rest).length - 1) :
    ∃ z', ExecWithin w eulerTourAscendCode z1 z' 14 ∧
      EulerDFSInv T offBase childBase etBase m0 rest z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set sp := stk.length
  set t := z.regs w1
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have htop_wf := hinv.hstk_wf 0 (by simp [stk])
  simp only [stk, List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  have hsp_le_n : sp ≤ n := by
    have hlt := T.depth_lt u
    have hdu := htop_wf.depth_eq
    simp [sp, stk] at hdu ⊢
    omega
  have hrem_len : T.eulerTour.length = 2 * n - 1 := T.length_eulerTour
  have htake_len : (T.eulerTour.take t).length = t := by
    rw [List.length_take]
    have := hinv.ht_le
    omega
  have hdrop_nil : (T.children u).drop idx = [] := by rw [hidx_eq, List.drop_length]
  have hz1_0 : z1.regs zero = 0 := (hregs_lt zero (by decide)).trans hinv.h0
  have hz1_1 : z1.regs one = 1 := (hregs_lt one (by decide)).trans hinv.h1
  have hz1_2 : z1.regs two = 2 := (hregs_lt two (by decide)).trans hinv.h2
  have hz1_n : z1.regs nVerts = n := (hregs_lt nVerts (by decide)).trans hinv.hn
  have hz1_m : z1.regs mLen = 2 * n - 1 := (hregs_lt mLen (by decide)).trans hinv.hm
  have hz1_off : z1.regs padBase = offBase := (hregs_lt padBase (by decide)).trans hinv.hoff
  have hz1_ch : z1.regs logBase = childBase := (hregs_lt logBase (by decide)).trans hinv.hch
  have hz1_sn : z1.regs blkSize = etBase := (hregs_lt blkSize (by decide)).trans hinv.hsn
  have hz1_se : z1.regs blkSq = etBase + n := (hregs_lt blkSq (by decide)).trans hinv.hse
  have hz1_tb : z1.regs tourBase = etBase + 2 * n := (hregs_lt tourBase (by decide)).trans hinv.htb
  have hz1_db : z1.regs numBlk = etBase + 4 * n - 1 := (hregs_lt numBlk (by decide)).trans hinv.hdb
  have hz1_fb : z1.regs firstBase = etBase + 6 * n - 2 :=
    (hregs_lt firstBase (by decide)).trans hinv.hfb
  refine (fun h : WP w eulerTourAscendCode z1 fun z' T_s =>
      T_s ≤ 14 ∧ EulerDFSInv T offBase childBase etBase m0 rest z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
          (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) =>
    let ⟨z', _, he, ht, hi, hfr, hd⟩ := h
    ⟨z', he.mono ht, hi, hfr, hd⟩) ?_
  cases hrest : rest with
  | nil =>
    -- Case 1: popping the root (`rest = []`), emptying the stack and finishing the tour.
    have hsp1 : sp = 1 := by simp [sp, stk, hrest]
    have hrem_nil : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = [] := by
      simp only [stk, hrest, List.map_cons, List.map_nil, hdrop_nil]
      exact T.eulerRem_done u
    wram_exec [eulerTourAscendCode, hz1_0, hw2, hw3, hsp1]
    refine ⟨?_, fun r hr15 hr18 => by
        simp (discharger := decide) only [regs_set_of_lt18 hr18]
        exact hregs_lt r hr18,
      by
        wram_simp [hsp_eq, hsp1, hw1]
        dsimp only [t]
        omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        hm := by wram_simp [hz1_m]
        hoff := by wram_simp [hz1_off]
        hch := by wram_simp [hz1_ch]
        hsn := by wram_simp [hz1_sn]
        hse := by wram_simp [hz1_se]
        htb := by wram_simp [hz1_tb]
        hdb := by wram_simp [hz1_db]
        hfb := by wram_simp [hz1_fb]
        hsp := by
          wram_simp [hsp1]
          rfl
        ht_pos := by
          wram_simp [hw1]
          exact hinv.ht_pos
        ht_le := by
          wram_simp [hw1]
          exact hinv.ht_le
        hcurD := fun hne => absurd rfl hne
        hstk_wf := fun _ hj => by simp at hj
        hstk_link := fun _ hj => by simp at hj
        htour_eq := by
          wram_simp [hw1]
          have hteq := hinv.htour_eq
          rw [hrem_nil, List.append_nil] at hteq
          simpa [RootedTree.eulerRem] using hteq
        htour_mem := by
          wram_simp [hw1, hmem_eq]
          exact hinv.htour_mem
        hfirst_mem := by
          wram_simp [hw1, hmem_eq]
          exact hinv.hfirst_mem
        hunvis := fun _ hj => by simp at hj
        hstk_seen := fun _ hf => by simp at hf
        hframe := by
          wram_simp [hmem_eq]
          exact hinv.hframe }
  | cons pf rest' =>
    -- Case 2: returning to parent `p`, emitting `p` and `depth p` into `tour`/`depth`.
    rcases pf with ⟨p, pidx⟩
    have hsp_ge2 : 2 ≤ sp := by simp [sp, stk, hrest]
    have hpar_wf := hinv.hstk_wf 1 (by simp [stk, hrest])
    simp only [stk, hrest, List.getElem_cons_succ, List.getElem_cons_zero] at hpar_wf
    have hdp : T.depth p = sp - 2 := by
      have hdep := hpar_wf.depth_eq
      simp [sp, stk, hrest] at hdep ⊢
      omega
    have hmem_p : z1.mem (etBase + (sp - 1 - 1)) = p.val := by
      rw [hmem_eq]
      have hnm := hpar_wf.node_mem
      have hsub : sp - 1 - 1 = sp - 2 := by omega
      simpa [sp, stk, hrest, hsub] using hnm
    have hrem_pop : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) =
        p :: T.eulerRem (((p, pidx) :: rest').map fun f => (f.1, (T.children f.1).drop f.2)) := by
      simp only [stk, hrest, List.map_cons, hdrop_nil]
      exact T.eulerRem_pop u p ((T.children p).drop pidx) _
    have ht_lt : t < 2 * n - 1 := by
      have hlen_eq := congrArg List.length hinv.htour_eq
      rw [List.length_append, htake_len, hrem_pop, List.length_cons, hrem_len] at hlen_eq
      omega
    have htour_t : T.eulerTour[t]'(by omega) = p := by
      have h1 := congrArg (fun l => l[t]?) hinv.htour_eq
      rw [List.getElem?_append_right (by rw [htake_len]), htake_len, Nat.sub_self, hrem_pop,
        List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h1
      exact (Option.some.inj h1).symm
    have hp_seen : p ∈ T.eulerTour.take t :=
      hinv.hstk_seen (p, pidx) (by simp [stk, hrest])
    have hf_sp2 : Fits w (sp - 1 - 1) := hfit.of_le (by omega)
    have hf_snp : Fits w (etBase + (sp - 1 - 1)) := hfit.of_le (by omega)
    have hf_tb : Fits w (etBase + 2 * n + t) := hfit.of_le (by omega)
    have hf_db : Fits w (etBase + 4 * n - 1 + t) := hfit.of_le (by omega)
    have hf_t1 : Fits w (t + 1) := hfit.of_le (by omega)
    wram_exec [eulerTourAscendCode, hz1_0, hz1_1, hz1_sn, hz1_tb, hz1_db, hw1, hw2, hw3,
      show 0 < sp - 1 by omega, hmem_p, hf_sp2, hf_snp, hf_tb, hf_db, hf_t1]
    set stk' : List (Fin n × ℕ) := (p, pidx) :: rest'
    have hlen_stk' : stk'.length = sp - 1 := by simp [stk', sp, stk, hrest]
    have htake_succ : T.eulerTour.take (t + 1) = T.eulerTour.take t ++ [p] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), htour_t]
      rfl
    refine ⟨?_, fun r hr15 hr18 => by
        simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18]
        exact hregs_lt r hr18,
      by
        have hsp_ne : sp ≠ 0 := by omega
        have hsp1_ne : sp - 1 ≠ 0 := by omega
        wram_simp [hsp_eq, hsp_ne, hsp1_ne]
        have ht_lt' : z.regs w1 < 2 * n - 1 := ht_lt
        dsimp only [t]
        omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        hm := by wram_simp [hz1_m]
        hoff := by wram_simp [hz1_off]
        hch := by wram_simp [hz1_ch]
        hsn := by wram_simp [hz1_sn]
        hse := by wram_simp [hz1_se]
        htb := by wram_simp [hz1_tb]
        hdb := by wram_simp [hz1_db]
        hfb := by wram_simp [hz1_fb]
        hsp := by wram_simp [hlen_stk']
        ht_pos := by wram_simp
        ht_le := by
          wram_simp
          omega
        hcurD := fun _ => ⟨by wram_simp [stk', List.head_cons]; omega,
          by wram_simp [hlen_stk']⟩
        hstk_wf := fun j hj => ?_
        hstk_link := fun j hj => ?_
        htour_eq := by
          wram_simp
          rw [htake_succ, List.append_assoc, List.singleton_append, ← hrem_pop]
          exact hinv.htour_eq
        htour_mem := fun i hi => ?_
        hfirst_mem := fun v hv => ?_
        hunvis := fun j hj c' hc' i hi => ?_
        hstk_seen := fun f hf => by
          wram_simp
          rw [htake_succ, List.mem_append]
          exact Or.inl (hinv.hstk_seen f (by
            dsimp only [stk]
            rw [hrest]
            exact List.mem_cons_of_mem (u, idx) hf))
        hframe := fun a ha => by
          update_simp
          rw [hmem_eq]
          exact hinv.hframe a ha }
    · -- `hstk_wf`
      have hj_old : j + 1 < stk.length := by
        simp only [stk', stk, hrest, List.length_cons] at hj ⊢
        omega
      have hwf := hinv.hstk_wf (j + 1) hj_old
      have hidx_eq : sp - 1 - 1 - j = sp - 1 - (j + 1) := by omega
      simp only [stk', hlen_stk', hidx_eq]
      simp only [stk, hrest, List.getElem_cons_succ] at hwf
      have hdep := hwf.depth_eq
      refine ⟨hwf.idx_le, by simp [sp, stk, hrest] at hdep ⊢; omega, ?_, ?_⟩
      · update_simp
        rw [hmem_eq]
        simpa [stk', sp, stk, hrest] using hwf.node_mem
      · update_simp
        rw [hmem_eq]
        simpa [stk', sp, stk, hrest] using hwf.edge_mem
    · -- `hstk_link`
      have hj_old : j + 1 + 1 < stk.length := by
        simp only [stk', stk, hrest, List.length_cons] at hj ⊢
        omega
      have hl := hinv.hstk_link (j + 1) hj_old
      simpa [stk', stk, hrest] using hl
    · -- `htour_mem`
      have hi' : i < t + 1 := by
        wram_simp at hi
        exact hi
      by_cases hit : i = t
      · subst hit
        constructor
        · update_simp
          rw [htour_t]
        · update_simp
          have hdt : T.eulerDepth t = sp - 2 := by
            unfold RootedTree.eulerDepth
            rw [List.getElem?_eq_getElem (by omega), htour_t]
            exact hdp
          omega
      · have hilt : i < t := by omega
        constructor
        · update_simp
          rw [hmem_eq]
          exact (hinv.htour_mem i hilt).1
        · update_simp
          rw [hmem_eq]
          exact (hinv.htour_mem i hilt).2
    · -- `hfirst_mem`
      have hv' : v ∈ T.eulerTour.take (t + 1) := by
        wram_simp at hv
        exact hv
      rw [htake_succ, List.mem_append, List.mem_singleton] at hv'
      have hv_old : v ∈ T.eulerTour.take t := hv'.elim id (fun he => he ▸ hp_seen)
      update_simp
      rw [hmem_eq]
      exact hinv.hfirst_mem v hv_old
    · -- `hunvis`
      have hi' : i < t + 1 := by
        wram_simp at hi
        exact hi
      by_cases hit : i = t
      · subst hit
        rw [htour_t]
        have hj_old : j + 1 < stk.length := by
          simp only [stk', stk, hrest, List.length_cons] at hj ⊢
          omega
        have hwf := hinv.hstk_wf (j + 1) hj_old
        have hc_ch : c' ∈ T.children (stk'[j]'hj).1 := List.mem_of_mem_drop hc'
        have hdc' := T.depth_of_mem_children hc_ch
        have hd_j : T.depth (stk'[j]'hj).1 = sp - 2 - j := by
          have hdep := hwf.depth_eq
          simp [stk', sp, stk, hrest] at hdep ⊢
          omega
        intro hanc
        cases j with
        | zero =>
          have := hanc.depth_le
          omega
        | succ j =>
          have hlink := hinv.hstk_link (j + 1) hj_old
          have hmem_vis := hlink.mem_take
          have hmem_c' : c' ∈
              (T.children (stk[j + 2]'hj_old).1).drop (stk[j + 2]'hj_old).2 := by
            simpa [stk', stk, hrest] using hc'
          have hnod := T.children_nodup (stk[j + 2]'hj_old).1
          rw [← List.take_append_drop (stk[j + 2]'hj_old).2 (T.children _),
            List.nodup_append] at hnod
          obtain ⟨_, _, hnod_disj⟩ := hnod
          have hne_ch : c' ≠ (stk[j + 1]'(by omega)).1 := fun he =>
            hnod_disj _ hmem_vis _ (he ▸ hmem_c') rfl
          have hanc_p : T.IsAncestor (stk[j + 1]'(by omega)).1 p := by
            have h1 := eulerDFS_isAncestor_of_link T hinv.hstk_link (a := 1) (b := j + 1)
              (by simp [stk, hrest, stk']) (by omega) (by omega)
            simpa [stk, hrest, stk'] using h1
          exact T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hmem_c')
            (List.mem_of_mem_take hmem_vis) hne_ch hanc hanc_p
      · have hj_old : j + 1 < stk.length := by
          simp only [stk', stk, hrest, List.length_cons] at hj ⊢
          omega
        exact hinv.hunvis (j + 1) hj_old c' (by simpa [stk', stk, hrest] using hc') i (by omega)

private theorem eulerTourStepCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n))
    {m0 : ℕ → ℕ}
    (hoff_mem : ∀ u ≤ n, m0 (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      m0 (childBase + e) = (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val)
    {stk : List (Fin n × ℕ)} {z : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 stk z) (hpos : 0 < z.regs w0) :
    ∃ z' stk', ExecWithin w eulerTourStepCode z z' 30 ∧
      EulerDFSInv T offBase childBase etBase m0 stk' z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  rcases hstk : stk with _ | ⟨⟨u, idx⟩, rest⟩
  · have hsp := hinv.hsp
    rw [hstk] at hsp
    simp at hsp
    omega
  subst hstk
  set sp := ((u, idx) :: rest).length
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have hsp_pos : 1 ≤ sp := by simp [sp]
  have hne_stk : ((u, idx) :: rest) ≠ [] := List.cons_ne_nil _ _
  have htop_wf := hinv.hstk_wf 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  have hidx_le : idx ≤ (T.children u).length := htop_wf.idx_le
  have hdu_eq : T.depth u = sp - 1 := htop_wf.depth_eq
  have hmem_sn' : z.mem (etBase + (sp - 1)) = u.val := htop_wf.node_mem
  have hmem_se' : z.mem (etBase + n + (sp - 1)) = T.childOffset u.val + idx := htop_wf.edge_mem
  have hsp_le_n : sp ≤ n := by
    have := T.depth_lt u
    omega
  have hcurD_sp : z.regs w2 = sp - 1 := (hinv.hcurD hne_stk).2
  have hoff_u1 : z.mem (offBase + u.val + 1) = T.childOffset u.val + (T.children u).length := by
    rw [Nat.add_assoc offBase u.val 1, hinv.hframe _ (by omega),
      hoff_mem (u.val + 1) (by omega), T.childOffset_succ u.isLt]
  have hf_sp1 : Fits w (sp - 1) := hfit.of_le (by omega)
  have hf_sn : Fits w (etBase + (sp - 1)) := hfit.of_le (by omega)
  have hf_se : Fits w (etBase + n + (sp - 1)) := hfit.of_le (by omega)
  have hf_ou : Fits w (offBase + u.val) := hfit.of_le (by omega)
  have hf_ou1 : Fits w (offBase + u.val + 1) := hfit.of_le (by omega)
  refine (fun h : WP w eulerTourStepCode z fun z' T_s =>
      T_s ≤ 30 ∧ ∃ stk', EulerDFSInv T offBase childBase etBase m0 stk' z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
          (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) =>
    let ⟨z', _, he, ht, stk', hi, hfr, hd⟩ := h
    ⟨z', stk', he.mono ht, hi, hfr, hd⟩) ?_
  wram_exec [eulerTourStepCode, hinv.h1, hinv.hoff, hinv.hsn, hinv.hse, hsp_eq, hmem_sn', hmem_se',
    hoff_u1, hf_sp1, hf_sn, hf_se, hf_ou, hf_ou1]
  · -- Branch 1: descend to the next child of `u`.
    have hidx_lt : idx < (T.children u).length := by omega
    refine WP.of_spec (eulerTourDescendCode_spec T hn hoff_disj hch_disj hfit hoff_mem hch_mem
      hinv hidx_lt rfl
      (fun r hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18])
      (by wram_simp [hsp_eq]; rfl) (by wram_simp) (by wram_simp [hcurD_sp]; rfl)
      (by wram_simp; rfl) (by wram_simp)) ?_
    rintro z' ⟨hi, hfr, hd⟩
    exact ⟨by omega, _, hi, hfr, hd⟩
  · -- Branch 2: ascend from `u` after all its children are visited.
    have hidx_eq : idx = (T.children u).length := by omega
    refine WP.of_spec (eulerTourAscendCode_spec T hn hfit hinv hidx_eq rfl
      (fun r hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18])
      (by wram_simp) (by wram_simp [hcurD_sp]; rfl) (by wram_simp; rfl)) ?_
    rintro z' ⟨hi, hfr, hd⟩
    exact ⟨by omega, _, hi, hfr, hd⟩

/-- **Linear-time Word-RAM Euler tour theorem:** on any CSR-encoded rooted tree `T : RootedTree n`
(`n ≥ 1`), `eulerTourCode` executes in `64 * n + 24` instructions, writing `T.eulerTour`,
`T.eulerDepth`, and `T.firstOcc` into `[etBase, etBase + 7 * n - 2)` while leaving `mLen = 2n - 1`,
`tourBase = etBase + 2n`, `firstBase = etBase + 6n - 2`, and preserving `0..2`, `12`, `15..17` and
memory outside `[etBase, etBase + 7 * n - 2)`. -/
theorem eulerTourCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n))
    {x : Data 28}
    (hoff_mem : ∀ u ≤ n, x.mem (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      x.mem (childBase + e) = (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = T.root.val)
    (hw1 : x.regs w1 = offBase) (hw2 : x.regs w2 = childBase) (hw3 : x.regs w3 = etBase) :
    ∃ y, ExecWithin w eulerTourCode x y (64 * n + 24) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs nVerts = n ∧ y.regs mLen = 2 * n - 1 ∧
      y.regs tourBase = etBase + 2 * n ∧ y.regs firstBase = etBase + 6 * n - 2 ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ i (hi : i < 2 * n - 1),
        y.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val ∧
        y.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i) ∧
      (∀ v : Fin n, y.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v) ∧
      (∀ a, ¬(etBase ≤ a ∧ a < etBase + 7 * n - 2) → y.mem a = x.mem a) := by
  have hmem_offr : x.mem (offBase + T.root.val) = T.childOffset T.root.val :=
    hoff_mem T.root.val (le_of_lt T.root.isLt)
  have hf_2n : Fits w (2 * n) := hfit.of_le (by omega)
  have hf_2n1 : Fits w (2 * n - 1) := hfit.of_le (by omega)
  have hf_se : Fits w (etBase + n) := hfit.of_le (by omega)
  have hf_tb : Fits w (etBase + n + n) := hfit.of_le (by omega)
  have hf_db : Fits w (etBase + n + n + (2 * n - 1)) := hfit.of_le (by omega)
  have hf_fb : Fits w (etBase + n + n + (2 * n - 1) + (2 * n - 1)) := hfit.of_le (by omega)
  have hf_or : Fits w (offBase + T.root.val) := hfit.of_le (by omega)
  have hf_fr : Fits w (etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val) :=
    hfit.of_le (by omega)
  have htk1 : T.eulerTour.take 1 = [T.root] := by
    rw [← T.eulerRem_init]
    rfl
  have hrt_0 : T.eulerTour[0]'(by rw [T.length_eulerTour]; omega) = T.root := by
    have h1 := congrArg (fun l => l[0]?) T.eulerRem_init
    rw [List.getElem?_cons_zero, List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega)] at h1
    exact (Option.some.inj h1).symm
  have hfirst_rt : T.firstOcc T.root = 0 :=
    idxOf_eq_of_first (by rw [T.length_eulerTour]; omega) hrt_0 (fun _ hi => by omega)
  -- Phase 1: initialize stack with `[(T.root, 0)]` and emit `tour[0] = T.root`, `depth[0] = 0`.
  wram_exec [eulerTourCode, h0, h1, h2, hn_reg, hw0, hw1, hw2, hw3, hmem_offr,
    hf_2n, hf_2n1, hf_se, hf_tb, hf_db, hf_fb, hf_or, hf_fr]
  let I (z : Data 28) : Prop :=
    (∃ stk, EulerDFSInv T offBase childBase etBase x.mem stk z) ∧
    ∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z.regs r = x.regs r
  let meas (z : Data 28) : ℕ :=
    (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1)
  let z0 : Data 28 :=
    ((((((((((((((((((((x.set mLen (2 * n)).set mLen (2 * n - 1)).set padBase offBase).set
      logBase childBase).set blkSize etBase).set blkSq (etBase + n)).set
      tourBase (etBase + n + n)).set numBlk (etBase + n + n + (2 * n - 1))).set
      firstBase (etBase + n + n + (2 * n - 1) + (2 * n - 1))).write etBase T.root.val).set
      w4 (offBase + T.root.val)).set w4 (T.childOffset T.root.val)).write
      (etBase + n) (T.childOffset T.root.val)).write (etBase + n + n) T.root.val).write
      (etBase + n + n + (2 * n - 1)) 0).set
      w4 (etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val)).write
      (etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val) 0).set w0 1).set w1 1).set w2 0)
  have hinit : I z0 := by
    refine ⟨⟨[(T.root, 0)], ?_⟩, fun r hr15 hr18 => by
      dsimp only [z0]
      simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18,
        regs_set_of_ge15 hr15]⟩
    dsimp only [z0]
    refine
      { h0 := by wram_simp [h0]
        h1 := by wram_simp [h1]
        h2 := by wram_simp [h2]
        hn := by wram_simp [hn_reg]
        hm := by wram_simp
        hoff := by wram_simp
        hch := by wram_simp
        hsn := by wram_simp
        hse := by wram_simp
        htb := by
          wram_simp
          omega
        hdb := by
          wram_simp
          omega
        hfb := by
          wram_simp
          omega
        hsp := by
          wram_simp
          rfl
        ht_pos := by wram_simp
        ht_le := by
          wram_simp
          omega
        hcurD := fun _ => ⟨by wram_simp [List.head_cons, T.depth_root], by wram_simp; rfl⟩
        hstk_wf := fun j hj => by
          have hj0 : j = 0 := by
            simp at hj
            omega
          subst hj0
          simp only [List.length_singleton, List.getElem_cons_zero, Nat.sub_self]
          refine ⟨Nat.zero_le _, T.depth_root, by update_simp, by update_simp⟩
        hstk_link := fun _ hj => by simp at hj
        htour_eq := by
          wram_simp
          rw [htk1]
          simpa [List.drop_zero] using T.eulerRem_init
        htour_mem := fun i hi => by
          have hi0 : i = 0 := by
            wram_simp at hi
            omega
          subst hi0
          constructor
          · update_simp
            rw [hrt_0]
          · update_simp
            have hd0 : T.eulerDepth 0 = 0 := by
              unfold RootedTree.eulerDepth
              rw [List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega), hrt_0]
              exact T.depth_root
            exact hd0.symm
        hfirst_mem := fun v hv => by
          have hv1 : v = T.root := by
            wram_simp at hv
            rw [htk1, List.mem_singleton] at hv
            exact hv
          subst hv1
          update_simp
          exact hfirst_rt.symm
        hunvis := fun j hj c hc i hi => by
          have hj0 : j = 0 := by
            simp at hj
            omega
          have hi0 : i = 0 := by
            wram_simp at hi
            omega
          subst hj0
          subst hi0
          simp only [List.getElem_cons_zero, List.drop_zero] at hc
          have hdc := T.depth_of_mem_children hc
          rw [hrt_0]
          intro hanc
          have := hanc.depth_le
          omega
        hstk_seen := fun f hf => by
          have hfeq : f = (T.root, 0) := List.mem_singleton.mp hf
          subst hfeq
          wram_simp
          rw [htk1]
          exact List.mem_singleton_self _
        hframe := fun a ha => by update_simp }
  -- Phase 2: iterate `eulerTourStepCode` until the stack empties (`w0 = 0`).
  refine WP.of_spec (ExecWithin.loop_invariant (T := 30) I meas
    (fun s ⟨⟨stk, hinv⟩, hfr⟩ hc => by
      have hpos : 0 < s.regs w0 := by simpa only [Cond.holds_lt, hinv.h0] using hc
      obtain ⟨s', stk', he, hinv', hfr', hdec⟩ :=
        eulerTourStepCode_spec T hn hoff_disj hch_disj hfit hoff_mem hch_mem hinv hpos
      exact ⟨s', he, ⟨⟨stk', hinv'⟩, fun r hr15 hr18 => (hfr' r hr15 hr18).trans (hfr r hr15 hr18)⟩,
        hdec⟩)
    hinit) ?_
  rintro y ⟨⟨⟨stk, hinv⟩, hfr⟩, hstop⟩
  have hw0_zero : y.regs w0 = 0 := by
    simp only [Cond.holds_lt, hinv.h0, not_lt] at hstop
    omega
  have hstk_nil : stk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.hsp, hw0_zero])
  have hrem_nil : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = [] := by
    rw [hstk_nil]
    rfl
  have htake_full : T.eulerTour.take (y.regs w1) = T.eulerTour := by
    have hteq := hinv.htour_eq
    rwa [hrem_nil, List.append_nil] at hteq
  have hw1_full : y.regs w1 = 2 * n - 1 := by
    have hlen := congrArg List.length htake_full
    rw [List.length_take, T.length_eulerTour] at hlen
    have := hinv.ht_le
    omega
  have hmeas_init : meas z0 = 2 * n - 1 := by
    dsimp only [meas, z0]
    wram_simp
    omega
  refine ⟨by
      change meas z0 * (30 + 2) + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 64 * n + 24
      rw [hmeas_init]
      omega,
    hinv.h0, hinv.h1, hinv.h2, hinv.hn, hinv.hm, hinv.htb,
    hinv.hfb, hfr, fun i hi => hinv.htour_mem i (by omega),
    fun v => hinv.hfirst_mem v (by rw [htake_full]; exact T.mem_eulerTour v), hinv.hframe⟩

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
