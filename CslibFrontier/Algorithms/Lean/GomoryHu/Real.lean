/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.GomoryHu.WeightedCut
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
import CslibFrontier.Algorithms.Lean.GomoryHu.OddCut

/-!
# Gomory–Hu trees of weighted undirected graphs with real capacities

This module specializes the abstract Gomory-Hu theory to graphs with capacities in a linearly
ordered field, proving cut-equivalence and flow-equivalence. The odd-cut result works with
linearly ordered cancellative additive commutative monoids with one. On a nonempty even vertex
set, a minimum odd fundamental cut tests the odd-cut inequalities for perfect matching.

## Main results

* `Cslib.WeightedCut.isMinCutBetween_cutWeight_iff_minRealCutBetween`: minimum cuts are the sets
  attaining `minRealCutBetween`.
* `Cslib.Algorithms.Lean.GomoryHu.exists_isGomoryHuTree_cutWeight_of_symm`: the Gomory–Hu theorem
  for symmetric non-negative weights in a linearly ordered field.
* `Cslib.Algorithms.Lean.GomoryHu.exists_min_odd_cutWeight_edgeSide`: a minimum odd
  fundamental side detects whether any odd cut has weight below one.
* `Cslib.Algorithms.Lean.GomoryHu.IsGomoryHuTree.isLeast_minRealCutBetween`: flow-equivalence.
* `Cslib.Algorithms.Lean.GomoryHu.card_image_minRealCutBetween_le`: at most
  `|V| - 1` distinct values.
-/

public section

namespace Cslib.WeightedCut

open Cslib.Algorithms.Lean.Submodular Cslib.Algorithms.Lean.GomoryHu

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- The minimum `s`–`t` cuts of the cut function are the sets containing `s` and missing `t`
whose weight is `λ(s, t)`. -/
theorem isMinCutBetween_cutWeight_iff_minRealCutBetween (W : V → V → K) {s t : V} {X : Finset V} :
    IsMinCutBetween (cutWeight W) s t X ↔
      s ∈ X ∧ t ∉ X ∧ ↑(cutWeight W X) = minRealCutBetween W s t := by
  refine ⟨fun h => ⟨h.left_mem, h.right_notMem, le_antisymm
    ((le_minRealCutBetween_iff W _).2 fun _ hs ht => WithTop.coe_le_coe.2 (h.le hs ht))
    (minRealCutBetween_le_cutWeight W h.left_mem h.right_notMem)⟩,
    fun ⟨hs, ht, hX⟩ => ⟨hs, ht, fun Y hsY htY =>
      WithTop.coe_le_coe.mp (hX ▸ minRealCutBetween_le_cutWeight W hsY htY)⟩⟩

end Cslib.WeightedCut

namespace Cslib.Algorithms.Lean.GomoryHu

open Cslib.WeightedCut

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

/-- **Gomory–Hu theorem** ([GomoryHu1961]; [Schrijver2003], Section 15.4): every weighted
multigraph `W` on a nonempty finite vertex set has a cut-equivalent tree, a spanning tree `T` on
the vertices in which for every edge `uv`, the side of `T - uv` containing `u` is a minimum `u`–`v`
cut of `W`. The edges of `T` need not be edges of `W`. -/
theorem exists_isGomoryHuTree_cutWeight_of_symm [Nonempty V] {W : V → V → K}
    (hWs : ∀ u v, W u v = W v u)
    (hWn : ∀ u v, 0 ≤ W u v) :
    ∃ T : SimpleGraph V, IsGomoryHuTree (cutWeight W) T :=
  exists_isGomoryHuTree (cutWeight_compl_of_symm hWs) (isSubmodular_cutWeight_of_nonneg W hWn)

open Cslib.ForMathlib.SimpleGraph (edgeSide)

/-- On a nonempty even vertex set with symmetric weights nonnegative off the diagonal, there
is a Gomory–Hu tree with an odd fundamental side of minimum weight among all odd cuts.
The odd-cut inequality for perfect matching fails on this side exactly when it fails on some
odd cut. -/
theorem exists_min_odd_cutWeight_edgeSide [Nonempty V] {M : Type*} [AddCommMonoid M]
    [LinearOrder M] [IsOrderedCancelAddMonoid M] [One M] {W : V → V → M}
    (hWs : ∀ u v, W u v = W v u) (hWn : ∀ u v, u ≠ v → 0 ≤ W u v)
    (hV : Even (Fintype.card V)) :
    ∃ (T : SimpleGraph V) (d : T.Dart), IsGomoryHuTree (cutWeight W) T ∧
      Odd (edgeSide T d.fst d.snd).card ∧
      (∀ X : Finset V, Odd X.card → cutWeight W (edgeSide T d.fst d.snd) ≤ cutWeight W X) ∧
      (cutWeight W (edgeSide T d.fst d.snd) < 1 ↔
        ∃ X : Finset V, Odd X.card ∧ cutWeight W X < 1) := by
  let W₀ (u v : V) : M := if u = v then 0 else W u v
  have hnonneg (u v : V) : 0 ≤ W₀ u v := by
    by_cases h : u = v
    · simp [W₀, h]
    · simpa only [W₀, ite_eq_right h] using hWn u v h
  have hcut : cutWeight W₀ = cutWeight W := by
    funext X
    unfold cutWeight
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
    simp [W₀, huv]
  have hsub : Submodular.IsSubmodular (cutWeight W) :=
    hcut ▸ isSubmodular_cutWeight_of_nonneg W₀ hnonneg
  obtain ⟨T, hT⟩ := exists_isGomoryHuTree (cutWeight_compl_of_symm hWs) hsub
  obtain ⟨d, hodd, hmin⟩ := hT.exists_min_odd_edgeSide (U := Finset.univ) hV Finset.univ_nonempty
  simp only [Finset.inter_univ] at hodd hmin
  exact ⟨T, d, hT, hodd, hmin, fun h => ⟨_, hodd, h⟩,
    fun ⟨X, hX, hlt⟩ => (hmin X hX).trans_lt hlt⟩

omit [IsStrictOrderedRing K] in
/-- **Flow-equivalence of a Gomory–Hu tree** ([GomoryHu1961]): with each tree edge `uv` weighted
by `λ(u, v)`, the minimum `s`–`t` cut weight `λ(s, t)` is the least weight of an edge on the
`s`–`t` path of the tree. -/
theorem IsGomoryHuTree.isLeast_minRealCutBetween {W : V → V → K} {T : SimpleGraph V}
    (hT : IsGomoryHuTree (cutWeight W) T) {s t : V} (hst : s ≠ t) {p : T.Walk s t}
    (hp : p.IsPath) :
    IsLeast ((fun d : T.Dart => minRealCutBetween W d.fst d.snd) '' {d | d ∈ p.darts})
      (minRealCutBetween W s t) :=
  hT.isLeast_of_isMinCutBetween WithTop.coe_mono
    (fun h => ((isMinCutBetween_cutWeight_iff_minRealCutBetween W).mp h).2.2) hst hp

/-- An undirected weighted graph on `n` vertices has at most `n - 1` distinct minimum cut values
`λ(s, t)` over pairs of distinct vertices ([GomoryHu1961]). -/
theorem card_image_minRealCutBetween_le {W : V → V → K} (hWs : ∀ u v, W u v = W v u)
    (hWn : ∀ u v, 0 ≤ W u v) :
    ((Finset.univ.offDiag : Finset (V × V)).image fun p => minRealCutBetween W p.1 p.2).card ≤
      Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨T, hT⟩ := exists_isGomoryHuTree_cutWeight_of_symm hWs hWn
  exact hT.card_image_le (g := ((↑) : K → WithTop K))
    (fun h => ((isMinCutBetween_cutWeight_iff_minRealCutBetween W).mp h).2.2)
    (minRealCutBetween_comm hWs)

end Cslib.Algorithms.Lean.GomoryHu
