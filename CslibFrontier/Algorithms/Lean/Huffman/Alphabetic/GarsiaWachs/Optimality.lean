/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.Phase1
import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.Reduction

/-!
# Exact Alphabetic Optimality of the Pure-List Garsia–Wachs Algorithm

This module combines the Phase 1 step invariant (`GarsiaWachs.Phase1`) with the algebraic
reduction and lifting theorems (`GarsiaWachs.Reduction`, Theorems A and B) by strong induction on
forest length (`gwPhase1_optimal_weights`) to establish exact alphabetic optimality of the
pure-list two-phase Garsia–Wachs algorithm (`garsiaWachs_spec`,
`isAlphabeticOptimal_garsiaWachs`) and exact agreement with `OptimalBST.optCost`
(`weightedPathLength_garsiaWachs_eq_optCost`) as an unregistered milestone step toward `#9320`
(after [GarsiaWachs1977], [Kingston1988], and [Filliatre2008]).

## Main results

* `Cslib.Algorithms.Lean.Huffman.garsiaWachs_spec`: Phase 2 always succeeds on Phase 1's depths
  for any nonempty `xs` with nonnegative weights, preserving exact leaves `t.leaves = xs`, exact
  per-leaf depths `t.leafDepths = ds`, and achieving `IsAlphabeticOptimal w xs t`.
* `Cslib.Algorithms.Lean.Huffman.isAlphabeticOptimal_garsiaWachs`: optimality corollary for
  `garsiaWachs w xs = some t`.
* `Cslib.Algorithms.Lean.Huffman.weightedPathLength_garsiaWachs_eq_optCost`: exact agreement with
  `OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`.

## Implementation notes

`GarsiaWachs.Reduction` (which publicly re-exports `GarsiaWachs.TreeSurgery`) is imported
privately so downstream clients of `GarsiaWachs` see only the user-facing algorithm and optimality
theorems. Constructing the `GWSplit β` context from a Phase 1 `StepSpec` is factored into the
private helper `gwSplitOfStep` so the strong induction in `gwPhase1_optimal_weights` focuses
directly on combining Theorem A, Theorem B, and the permutation of expanded leaf depths.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
* [Filliatre2008] Jean-Christophe Filliâtre, *A Functional Implementation of the Garsia–Wachs
  Algorithm (Functional Pearl)*, ACM SIGPLAN Workshop on ML, pp. 91–96, 2008.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

open Cslib.Algorithms.Lean.OptimalBST
open Cslib.Algorithms.Lean.Huffman.GarsiaWachs

/-! ## Forest leaf-depth expansion and strong optimality induction -/

/-- Expand a forest of trees `ts` placed at root depths `ds` into `(leaf, totalDepth)` pairs. -/
private def treeListLeafDepths {γ : Type*} (ts : List (CodeTree γ)) (ds : List ℕ) :
    List (γ × ℕ) :=
  (ts.zip ds).flatMap fun p => p.1.leafDepths.map fun q => (q.1, q.2 + p.2)

private theorem treeListLeafDepths_append {γ : Type*} {ts₁ ts₂ : List (CodeTree γ)}
    {ds₁ ds₂ : List ℕ} (h : ts₁.length = ds₁.length) :
    treeListLeafDepths (ts₁ ++ ts₂) (ds₁ ++ ds₂) =
      treeListLeafDepths ts₁ ds₁ ++ treeListLeafDepths ts₂ ds₂ := by
  simp [treeListLeafDepths, List.zip_append h]

private theorem treeListLeafDepths_branch_singleton {γ : Type*} (l r : CodeTree γ) (dz : ℕ) :
    treeListLeafDepths [.branch l r] [dz] = treeListLeafDepths [l, r] [dz + 1, dz + 1] := by
  simp [treeListLeafDepths, CodeTree.leafDepths, List.map_map, Function.comp_def, Nat.add_assoc,
    Nat.add_comm 1 dz]

private theorem treeListLeafDepths_map_leaf {γ : Type*} (xs : List γ) (ds : List ℕ) :
    treeListLeafDepths (xs.map CodeTree.leaf) ds = xs.zip ds := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      change (x, 0 + d) :: treeListLeafDepths (xs.map CodeTree.leaf) ds = (x, d) :: xs.zip ds
      rw [Nat.zero_add, ih]

/-- Build a weight-level `GWSplit β` from a Phase 1 `StepSpec` on a nonnegative weighted forest. -/
private def gwSplitOfStep {γ β : Type*} [AddCommMonoid β] [LinearOrder β]
    {F FA FB FC : List (WeightedTree γ β)} {fx fy : WeightedTree γ β}
    (hstep : StepSpec F FA FB FC fx fy) (hnn : ∀ e ∈ F, 0 ≤ e.wt) : GWSplit β where
  A := FA.map WeightedTree.wt
  B := FB.map WeightedTree.wt
  C := FC.map WeightedTree.wt
  x := fx.wt
  y := fy.wt
  hnn := fun a ha => by
    have hws_eq : F.map WeightedTree.wt =
        FA.map WeightedTree.wt ++ FB.map WeightedTree.wt ++ [fx.wt, fy.wt] ++
          FC.map WeightedTree.wt := by
      rw [hstep.eq_append]
      simp [List.map_append]
    rw [← hws_eq] at ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hnn e he
  h2dec := fun i hi => by
    have hmap : (FA ++ FB ++ [fx, fy]).map WeightedTree.wt =
        FA.map WeightedTree.wt ++ FB.map WeightedTree.wt ++ [fx.wt, fy.wt] := by
      simp [List.map_append]
    simpa only [← hmap, List.getElem_map] using
      hstep.twoDec i (by rwa [← List.length_map (f := WeightedTree.wt), hmap])
  hC := fun c cs hC_eq => by
    cases hFC : FC with
    | nil => simp [hFC] at hC_eq
    | cons fc fcs =>
      simp only [hFC, List.map_cons, List.cons.injEq] at hC_eq
      exact hC_eq.1 ▸ hstep.le_suffix fc fcs hFC
  hA := fun ha => by
    have hFA_ne : FA ≠ [] := fun h => ha (by simp [h])
    exact (List.getLast_map (f := WeightedTree.wt) (by simpa using ha)) ▸ hstep.le_last_left hFA_ne
  hB := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact hstep.right_lt u hu

/-- Strong induction on forest length: for any nonempty weighted forest `F` with nonnegative
weights, Phase 1 produces a tree `t₁` whose `leafDepths` permutes `F`'s subtrees placed at the
leaf depths of an optimal alphabetic tree `T` for `F.map WeightedTree.wt`. -/
private theorem gwPhase1_optimal_weights {γ β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β] :
    ∀ (n : ℕ) (F : List (WeightedTree γ β)), F.length = n → F ≠ [] → (∀ e ∈ F, 0 ≤ e.wt) →
      ∃ (t₁ : CodeTree γ) (T : CodeTree β),
        gwPhase1 F = some t₁ ∧
        IsAlphabeticOptimal id (F.map WeightedTree.wt) T ∧
        t₁.leafDepths.Perm (treeListLeafDepths (F.map WeightedTree.tree) (depths T)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hlen hne hnn
    rcases F with _ | ⟨e₀, _ | ⟨e₁, rest⟩⟩
    · exact absurd rfl hne
    · -- Base case: singleton forest.
      refine ⟨e₀.tree, .leaf e₀.wt, gwPhase1_singleton e₀, ⟨rfl, fun t' ht' => ?_⟩,
        by simp [treeListLeafDepths]⟩
      cases t' with
      | leaf _ => simp
      | branch l r =>
        have h2 := CodeTree.two_le_length_leaves_of_branch l r
        have h1 : (CodeTree.branch l r).leaves.length = 1 := by
          rw [ht']
          rfl
        omega
    · -- Inductive step: perform one Phase 1 combine-and-reinsert step on `F = e₀ :: e₁ :: rest`.
      set F := e₀ :: e₁ :: rest
      obtain ⟨FA, FB, FC, fx, fy, hstep⟩ := gwPhase1_step_spec (F := F) (by simp [F])
      let s : GWSplit β := gwSplitOfStep hstep hnn
      have hws_eq : F.map WeightedTree.wt = s.W := by
        rw [hstep.eq_append]
        simp [s, gwSplitOfStep, GWSplit.W, List.map_append]
      set m : WeightedTree γ β := ⟨.branch fx.tree fy.tree, fx.wt + fy.wt⟩
      set F' : List (WeightedTree γ β) := FA ++ [m] ++ FB ++ FC
      have hF'_len : F'.length + 1 = F.length := by
        rw [hstep.eq_append]
        simp [F']
        omega
      have hF'_wt : F'.map WeightedTree.wt = s.W' := by
        simp [F', s, gwSplitOfStep, GWSplit.W', m, List.map_append]
      have hF'_nn : ∀ e ∈ F', 0 ≤ e.wt := fun e he =>
        s.hnn' e.wt (hF'_wt ▸ List.mem_map_of_mem he)
      -- Apply induction hypothesis to the shorter forest `F'` and lift via Theorem B.
      have hF'_ne : F' ≠ [] := by
        refine List.ne_nil_of_length_pos ?_
        simp only [F, List.length_cons] at hF'_len
        omega
      obtain ⟨t₁, T', ht₁_p1, hT'_opt, hperm'⟩ := ih F'.length (by omega) F' rfl hF'_ne hF'_nn
      obtain ⟨T, dA, dB, dC, dz, hlift⟩ := exists_lift_of_optimal s (hF'_wt ▸ hT'_opt)
      -- Combine Theorem A and Theorem B to certify optimality of `T` on `F.map WeightedTree.wt`.
      have hT_opt : IsAlphabeticOptimal id (F.map WeightedTree.wt) T := by
        refine ⟨hws_eq.symm ▸ hlift.leaves_eq, fun t_any ht_any => ?_⟩
        obtain ⟨T_opt, hopt_opt⟩ :=
          exists_isAlphabeticOptimal id (xs := F.map WeightedTree.wt) (by simp [F])
        obtain ⟨T'_cand, hT'_cand_leaves, hT'_cand_le⟩ :=
          exists_reduced_add_le s (hws_eq ▸ hopt_opt)
        calc T.weightedPathLength id = T'.weightedPathLength id + s.z := hlift.wpl_eq
          _ ≤ T'_cand.weightedPathLength id + s.z :=
              add_le_add ((hF'_wt ▸ hT'_opt).2 T'_cand hT'_cand_leaves) le_rfl
          _ ≤ T_opt.weightedPathLength id := hT'_cand_le
          _ ≤ t_any.weightedPathLength id := hopt_opt.2 t_any ht_any
      -- Relate the expanded leaf depths of `F'` under `T'` and `F` under `T` by a block swap.
      have hFA_dA : (FA.map WeightedTree.tree).length = dA.length := by
        simpa [s, gwSplitOfStep] using hlift.length_dA.symm
      have hFB_dB : (FB.map WeightedTree.tree).length = dB.length := by
        simpa [s, gwSplitOfStep] using hlift.length_dB.symm
      have hexp' : treeListLeafDepths (F'.map WeightedTree.tree) (depths T') =
          treeListLeafDepths (FA.map WeightedTree.tree) dA ++
          (treeListLeafDepths [fx.tree, fy.tree] [dz + 1, dz + 1] ++
            treeListLeafDepths (FB.map WeightedTree.tree) dB) ++
          treeListLeafDepths (FC.map WeightedTree.tree) dC := by
        rw [hlift.depths_reduced]
        simp only [F', m, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        rw [treeListLeafDepths_append hFA_dA, treeListLeafDepths_append (by simp),
          treeListLeafDepths_append hFB_dB, treeListLeafDepths_branch_singleton]
      have hexp : treeListLeafDepths (F.map WeightedTree.tree) (depths T) =
          treeListLeafDepths (FA.map WeightedTree.tree) dA ++
          (treeListLeafDepths (FB.map WeightedTree.tree) dB ++
            treeListLeafDepths [fx.tree, fy.tree] [dz + 1, dz + 1]) ++
          treeListLeafDepths (FC.map WeightedTree.tree) dC := by
        rw [hstep.eq_append, hlift.depths_lifted]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        rw [treeListLeafDepths_append hFA_dA, treeListLeafDepths_append hFB_dB,
          treeListLeafDepths_append (by simp)]
      have hp1_F : gwPhase1 F = some t₁ := by
        have hp1_eq : gwPhase1 F = gwPhase1 F' := by
          simpa [F', m, List.append_assoc] using hstep.phase1_eq
        exact hp1_eq.trans ht₁_p1
      refine ⟨t₁, T, hp1_F, hT_opt, hperm'.trans ?_⟩
      rw [hexp', hexp]
      exact (List.perm_append_comm.append_left _).append_right _

/-! ## Public optimality headlines -/

section Headlines

variable {α β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]

/-- Unregistered milestone step toward `#9320` (after [GarsiaWachs1977], [Kingston1988], and
[Filliatre2008]; primary-source verification/registration and an `O(n log n)` Phase 1 bound remain
open on `#9320`): for every nonempty symbol list `xs` and nonnegative weight function `w`, pure-list
Phase 1 produces a realizable depth assignment `ds = gwDepths w xs`, Phase 2 (`buildFromDepths`)
succeeds and reconstructs an alphabetic tree `t = garsiaWachs w xs` preserving exact left-to-right
leaf order (`t.leaves = xs`) and exact per-leaf depths (`t.leafDepths = ds`), and `t` is optimal
among all alphabetic binary trees on `xs`. -/
theorem garsiaWachs_spec (w : α → β) {xs : List α} (hne : xs ≠ []) (hw : ∀ a ∈ xs, 0 ≤ w a) :
    ∃ ds t,
      gwDepths w xs = some ds ∧
      garsiaWachs w xs = some t ∧
      t.leaves = xs ∧
      t.leafDepths = ds ∧
      IsAlphabeticOptimal w xs t := by
  set F : List (WeightedTree ℕ β) := xs.mapIdx fun i a => ⟨.leaf i, w a⟩
  have hF_ne : F ≠ [] := List.ne_nil_of_length_pos (by simp [F, List.length_pos_iff.mpr hne])
  have hF_nn : ∀ e ∈ F, 0 ≤ e.wt := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hxi : i < xs.length := by simpa [F] using hi
    simpa [F] using hw xs[i] (List.getElem_mem hxi)
  have hF_wt : F.map WeightedTree.wt = xs.map w :=
    List.ext_getElem (by simp [F]) fun _ _ _ => by simp [F]
  have hF_tr : F.map WeightedTree.tree = (List.range xs.length).map CodeTree.leaf :=
    List.ext_getElem (by simp [F]) fun _ _ _ => by simp [F]
  -- Phase 1: run strong induction on indexed leaves to get Phase 1 tree `t₁` and optimal `T`.
  obtain ⟨t₁, T, ht₁_p1, hT_opt, hperm⟩ := gwPhase1_optimal_weights F.length F rfl hF_ne hF_nn
  rw [hF_wt] at hT_opt
  rw [hF_tr, treeListLeafDepths_map_leaf] at hperm
  have hT_dlen : (depths T).length = xs.length := by rw [length_depths, hT_opt.1, List.length_map]
  have hgwD : gwDepths w xs = some (xs.zip (depths T)) :=
    gwDepths_eq_some_of_perm ht₁_p1 hT_dlen hperm
  -- Phase 2: relabel `T` with `xs` and match the unique Phase 2 reconstruction `buildFromDepths`.
  have hlen_T : xs.length = T.leaves.length := by rw [hT_opt.1, List.length_map]
  let t : CodeTree α := replaceLeaves T xs hlen_T
  have ht_leaves : t.leaves = xs := leaves_replaceLeaves T xs hlen_T
  have ht_ld : t.leafDepths = xs.zip (depths T) := leafDepths_replaceLeaves T xs hlen_T
  have hgw : garsiaWachs w xs = some t := by
    rw [garsiaWachs_eq_bind, hgwD, Option.bind_some, buildFromDepths_eq_some_iff.mpr ht_ld]
  have ht_wpl : t.weightedPathLength w = T.weightedPathLength id := by
    have hT_ld : T.leafDepths = (xs.map w).zip (depths T) := by
      rw [leafDepths_eq_zip_depths, hT_opt.1]
    rw [CodeTree.weightedPathLength_eq_sum_leafDepths,
      CodeTree.weightedPathLength_eq_sum_leafDepths, ht_ld, hT_ld,
      List.zip_map_left, List.map_map]
    rfl
  have ht_opt : IsAlphabeticOptimal w xs t := by
    refine ⟨ht_leaves, fun t' ht' => ?_⟩
    rw [ht_wpl, ← CodeTree.weightedPathLength_map (w₁ := w) (w₂ := id) (f := w) t' (fun _ => rfl)]
    exact hT_opt.2 (t'.map w) (by rw [CodeTree.leaves_map, ht'])
  exact ⟨xs.zip (depths T), t, hgwD, hgw, ht_leaves, ht_ld, ht_opt⟩

/-- Unregistered milestone step toward `#9320` (optimality corollary of `garsiaWachs_spec`, after
[GarsiaWachs1977], [Kingston1988], and [Filliatre2008]): whenever `garsiaWachs w xs = some t` for
nonnegative weights `w`, `t` is an optimal alphabetic binary tree for `(w, xs)`. -/
theorem isAlphabeticOptimal_garsiaWachs {w : α → β} {xs : List α} {t : CodeTree α}
    (h : garsiaWachs w xs = some t) (hw : ∀ a ∈ xs, 0 ≤ w a) :
    IsAlphabeticOptimal w xs t := by
  cases xs with
  | nil => simp at h
  | cons a as =>
    obtain ⟨_, t', _, hgw, _, _, hopt⟩ := garsiaWachs_spec w (List.cons_ne_nil a as) hw
    rw [hgw, Option.some.injEq] at h
    exact h ▸ hopt

/-- Bridge corollary of `garsiaWachs_spec` to `OptimalBST.optCost` (step toward `#9320`): for every
nonnegative leaf-weight sequence `q : ℕ → β`, `garsiaWachs q (List.range (n + 1))` succeeds and
attains exact minimum cost `OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`. -/
theorem weightedPathLength_garsiaWachs_eq_optCost
    (q : ℕ → β) (n : ℕ) (hq : ∀ i ≤ n, 0 ≤ q i) :
    ∃ t : CodeTree ℕ,
      garsiaWachs q (List.range (n + 1)) = some t ∧
      t.weightedPathLength q =
        OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n := by
  have hne : List.range (n + 1) ≠ [] := List.ne_nil_of_length_pos (by simp)
  have hnn : ∀ i ∈ List.range (n + 1), 0 ≤ q i := by
    intro i hi
    rw [List.mem_range] at hi
    exact hq i (by omega)
  obtain ⟨_, t, _, hgw, _, _, hopt⟩ := garsiaWachs_spec q hne hnn
  exact ⟨t, hgw, weightedPathLength_eq_optCost_of_isAlphabeticOptimal q n hopt⟩

end Headlines

end Cslib.Algorithms.Lean.Huffman
