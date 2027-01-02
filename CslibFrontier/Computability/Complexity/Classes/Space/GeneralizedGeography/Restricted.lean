/-
Copyright (c) 2027 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.GeneralizedGeography.Restricted
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.LastQuantifier
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

/-!
# Restricted Generalized Geography is `PSPACE`-hard

An independent formulation and proof, with the following sources as background; neither source
endpoint is claimed. [Lichtenstein and Sipser][LichtensteinSipser1980], Corollary, p. 396,
sketch in two sentences how to make the graph of their reduction from true quantified Boolean
formulas (`Cslib.Complexity.GeneralizedGeography.formulaGraph`) planar, bipartite and of maximum
degree 3; planarity is not formalized here. [Galliot][Galliot2025], Theorem 2.6, states
`PSPACE`-completeness on bipartite graphs of girth at least 6 with the degrees of the restricted
instances (`Cslib.Complexity.GeneralizedGeographyInstance.IsRestricted`); the girth condition is
not formalized here, and only hardness is proved. The restricted graph of a formula
`∃ x₀, ∀ x₁, ⋯, ∀ x_{n-1}, ψ` with `N` literal occurrences
(`Cslib.Complexity.RestrictedGeography.restrictedGraph`) is a construction along the lines of that
sketch:

* Diamond `j` has two spines of `2 * N + j % 2 + 1` nodes, one for each value: an arc from its
  top to the first node of each spine, arcs along each spine, an arc from the last node of each
  spine to its bottom, and an arc from the bottom to the top of the next diamond, through a pad
  node when `j` is odd. An odd number of moves cross each diamond, so the first player chooses the
  values of the existential quantifiers and the second player those of the universal ones.
* After the last diamond comes the chain of chooser nodes: chooser node `i` has an arc to the
  first node of the chain of clause `i` and, through a step node, an arc to chooser node `i + 1`.
  The second player, moving at the chooser nodes, picks a clause.
* Node `r` of the chain of clause `i` has an arc to the literal node of its literal `r` and,
  through a step node, an arc to node `r + 1`. The literal node of the occurrence `t` of `(x, b)`
  (`Cslib.Complexity.RestrictedGeography.litNode`) is the node `2 * t` nodes before the end of the
  spine of `¬b` in the diamond of the last quantifier over `x`. It is unvisited exactly when the
  literal is true, and from it the second player can only run along the rest of the spine, of
  even length, to the bottom, already visited, and loses. Distinct occurrences land on distinct
  spine nodes, and the extra node of the spines of odd diamonds makes every literal arc join the
  two classes of the colouring.
* A lead-in of two nodes, or of one if `second`, leads to the top of the first diamond. The first
  player wins exactly when the formula is true, or false if `second`
  (`Cslib.Complexity.RestrictedGeography.geographyWins_restrictedGraph`).

A formula that is not closed, has no clause or has an empty clause is mapped to a fixed
restricted instance won by the right player (`Cslib.Complexity.RestrictedGeography.reduce`): the
restricted graph of a formula without clauses, or with an empty clause, has a vertex without
arcs out.

## Main definitions

* `Cslib.Complexity.RestrictedGeography.restrictedGraph`,
  `Cslib.Complexity.RestrictedGeography.restrictedInstance`: the restricted graph of a formula,
  from the first node of the lead-in.
* `Cslib.Complexity.RestrictedGeography.visOf`: the vertices visited after some diamonds.
* `Cslib.Complexity.RestrictedGeography.reduce`: the reduction from `TQBFCNF`.

## Main results

* `Cslib.Complexity.RestrictedGeography.mem_restrictedArcs`: the arcs of the restricted graph, and
  the arcs out of and into each kind of vertex
  (`Cslib.Complexity.RestrictedGeography.mk_topNode_mem_restrictedArcs_iff`, …).
* `Cslib.Complexity.RestrictedGeography.geographyWins_topNode_lt`,
  `Cslib.Complexity.RestrictedGeography.geographyWins_topNode_length`: crossing a diamond, and the
  end of a play.
* `Cslib.Complexity.RestrictedGeography.geographyWins_restrictedGraph`: the first player wins on the
  restricted graph exactly when the formula is true, or false if `second`.
* `Cslib.Complexity.RestrictedGeography.isRestricted_restrictedInstance`: the restricted instance
  of a formula with clauses, none empty, is restricted.
* `Cslib.Complexity.RestrictedGeography.reduce_mem_iff`,
  `Cslib.Complexity.RestrictedGeography.computableInPolyTime_reduce`: the reduction is correct and
  polynomial-time.
* `Cslib.Complexity.RestrictedGeography_pspaceHard`,
  `Cslib.Complexity.RestrictedGeographySecond_pspaceHard`: Restricted Generalized Geography is
  `PSPACE`-hard, for either player.

## References

* [D. Lichtenstein, M. Sipser, *GO is polynomial-space hard*][LichtensteinSipser1980]
* [F. Galliot, *4-uniform Maker-Breaker and Maker-Maker games are PSPACE-complete*][Galliot2025]
-/

public section

namespace Cslib.Complexity

namespace RestrictedGeography

open Cslib.Logic.PL Turing.MultiTapeTM
open TQBF (lastIdx lastIdx_lt)

/-! ### The graph of a formula -/

/-- Node `k` of the lead-in. -/
def leadNode (k : ℕ) : ℕ := Nat.pair 0 k

/-- The top of diamond `j`. -/
def topNode (j : ℕ) : ℕ := Nat.pair 1 j

/-- Node `k` of the spine of the value `b` in diamond `j`. -/
def spineNode (j : ℕ) (b : Bool) (k : ℕ) : ℕ := Nat.pair 2 (Nat.pair (Nat.pair j b.toNat) k)

/-- The bottom of diamond `j`. -/
def bottomNode (j : ℕ) : ℕ := Nat.pair 3 j

/-- The node between the bottom of diamond `j` and the next top, for odd `j`. -/
def padNode (j : ℕ) : ℕ := Nat.pair 4 j

/-- The node from which the second player picks clause `i` or moves on. -/
def chooserNode (i : ℕ) : ℕ := Nat.pair 5 i

/-- The node between the chooser nodes `i` and `i + 1`. -/
def chooserStepNode (i : ℕ) : ℕ := Nat.pair 6 i

/-- The node from which the first player picks literal `r` of clause `i` or moves on. -/
def clauseNode (i r : ℕ) : ℕ := Nat.pair 7 (Nat.pair i r)

/-- The node between the clause nodes `(i, r)` and `(i, r + 1)`. -/
def clauseStepNode (i r : ℕ) : ℕ := Nat.pair 8 (Nat.pair i r)

/-- The number of literal occurrences of a formula. -/
def numOcc (ψ : CNF ℕ) : ℕ := (ψ.map List.length).sum

/-- The number of the occurrence of literal `r` of clause `i`, counting the clauses in order. -/
def occ (ψ : CNF ℕ) (i r : ℕ) : ℕ := ((ψ.take i).map List.length).sum + r

/-- The last node of the spines of diamond `j`: even for the diamonds of the existential
quantifiers and odd for those of the universal ones, and more than twice the number of literal
occurrences. -/
def spineLen (ψ : CNF ℕ) (j : ℕ) : ℕ := 2 * numOcc ψ + j % 2

/-- The node to which the first player may move for the literal `l`, occurrence `(i, r)`: on the
spine of `¬b` in the diamond of the last quantifier over `x`, where `l = (x, b)`, `2 * occ ψ i r`
nodes before its end. -/
def litNode (xs : List ℕ) (ψ : CNF ℕ) (i r : ℕ) (l : Literal ℕ) : ℕ :=
  spineNode (lastIdx xs l.1) (!l.2) (spineLen ψ (lastIdx xs l.1) - 2 * occ ψ i r)

/-- The arcs of the lead-in: one node for `second`, two otherwise. -/
def leadArcs (second : Bool) : List (ℕ × ℕ) :=
  if second then [(leadNode 0, topNode 0)]
  else [(leadNode 0, leadNode 1), (leadNode 1, topNode 0)]

/-- The arcs of the spine of the value `b` in diamond `j`. -/
private def spineArcs (ψ : CNF ℕ) (j : ℕ) (b : Bool) : List (ℕ × ℕ) :=
  (topNode j, spineNode j b 0) :: (spineNode j b (spineLen ψ j), bottomNode j) ::
    (List.range (spineLen ψ j)).map fun k => (spineNode j b k, spineNode j b (k + 1))

/-- The arcs of diamond `j`: its two spines, and the arcs from its bottom to the next top. -/
private def diamondArcs (ψ : CNF ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  spineArcs ψ j false ++ spineArcs ψ j true ++
    if j % 2 = 0 then [(bottomNode j, topNode (j + 1))]
    else [(bottomNode j, padNode j), (padNode j, topNode (j + 1))]

/-- The arcs of the chain of chooser nodes, for `m` clauses. -/
private def chooserArcs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (chooserNode i, clauseNode i 0) ::
    if i + 1 < m then [(chooserNode i, chooserStepNode i), (chooserStepNode i, chooserNode (i + 1))]
    else []

/-- The arcs of the chain of clause `i`, whose literals are `c`. -/
private def clauseArcs (xs : List ℕ) (ψ : CNF ℕ) (i : ℕ) (c : Clause ℕ) : List (ℕ × ℕ) :=
  c.zipIdx.flatMap fun p => (clauseNode i p.2, litNode xs ψ i p.2 p.1) ::
    if p.2 + 1 < c.length then
      [(clauseNode i p.2, clauseStepNode i p.2), (clauseStepNode i p.2, clauseNode i (p.2 + 1))]
    else []

/-- The arcs of the restricted graph of a formula `ψ` with quantified variables `xs`. -/
def restrictedArcs (second : Bool) (xs : List ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  leadArcs second ++ (List.range xs.length).flatMap (diamondArcs ψ) ++
    (topNode xs.length, chooserNode 0) :: chooserArcs ψ.length ++
      ψ.zipIdx.flatMap fun p => clauseArcs xs ψ p.2 p.1

/-- **The restricted graph of a formula**: its arcs, and as vertices the first node of the lead-in
and the targets of the arcs. -/
def restrictedGraph (second : Bool) (xs : List ℕ) (ψ : CNF ℕ) : Graph :=
  ⟨leadNode 0 :: (restrictedArcs second xs ψ).map Prod.snd, restrictedArcs second xs ψ⟩

/-- Every occurrence number is less than the number of occurrences. -/
theorem occ_lt_numOcc {ψ : CNF ℕ} {i r : ℕ} (hi : i < ψ.length) (hr : r < ψ[i].length) :
    occ ψ i r < numOcc ψ := by
  have h := congrArg (fun l : CNF ℕ => (l.map List.length).sum) (List.take_append_drop i ψ)
  rw [List.drop_eq_getElem_cons hi] at h
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h
  rw [occ, numOcc, ← h]
  omega

/-- The occurrence numbers of distinct occurrences are distinct. -/
theorem occ_injective {ψ : CNF ℕ} {i r i' r' : ℕ} (hi : i < ψ.length) (hr : r < ψ[i].length)
    (hi' : i' < ψ.length) (hr' : r' < ψ[i'].length) (h : occ ψ i r = occ ψ i' r') :
    i = i' ∧ r = r' := by
  have hpre {a b : ℕ} (hab : a < b) (ha : a < ψ.length) (s : ℕ) (hs : s < ψ[a].length) (t : ℕ) :
      occ ψ a s < occ ψ b t := by
    have hsplit := congrArg (fun l : CNF ℕ => (l.map List.length).sum)
      (List.take_add (l := ψ) (i := a + 1) (j := b - (a + 1)))
    rw [Nat.add_sub_cancel' hab] at hsplit
    have hsucc : ((ψ.take (a + 1)).map List.length).sum =
        ((ψ.take a).map List.length).sum + ψ[a].length := by
      rw [List.take_add_one, List.getElem?_eq_getElem ha]
      simp only [List.map_append, List.sum_append, Option.toList_some, List.map_singleton,
        List.sum_singleton]
    simp only [List.map_append, List.sum_append] at hsplit
    simp only [occ]
    omega
  rcases Nat.lt_trichotomy i i' with hlt | rfl | hlt
  · exact absurd h (hpre hlt hi r hr r').ne
  · exact ⟨rfl, by simpa [occ] using h⟩
  · exact absurd h (hpre hlt hi' r' hr' r).ne'

/-- The restricted instance of a formula: its restricted graph, from the first node of the
lead-in. -/
def restrictedInstance (second : Bool) (xs : List ℕ) (ψ : CNF ℕ) : GeneralizedGeographyInstance :=
  ⟨restrictedGraph second xs ψ, leadNode 0⟩

/-! ### The arcs -/

section Arcs

variable {second : Bool} {xs : List ℕ} {ψ : CNF ℕ} {u w : ℕ}

private theorem mem_spineArcs {j : ℕ} {b : Bool} :
    (u, w) ∈ spineArcs ψ j b ↔ (u = topNode j ∧ w = spineNode j b 0) ∨
      (u = spineNode j b (spineLen ψ j) ∧ w = bottomNode j) ∨
      ∃ k < spineLen ψ j, u = spineNode j b k ∧ w = spineNode j b (k + 1) := by
  simp only [spineArcs, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_range]
  exact or_congr_right (or_congr_right ⟨fun ⟨k, hk, hu, hw⟩ => ⟨k, hk, hu.symm, hw.symm⟩,
    fun ⟨k, hk, hu, hw⟩ => ⟨k, hk, hu.symm, hw.symm⟩⟩)

private theorem mem_chooserArcs {m : ℕ} :
    (u, w) ∈ chooserArcs m ↔ (∃ i < m, u = chooserNode i ∧ w = clauseNode i 0) ∨
      ∃ i, i + 1 < m ∧ ((u = chooserNode i ∧ w = chooserStepNode i) ∨
        (u = chooserStepNode i ∧ w = chooserNode (i + 1))) := by
  simp only [chooserArcs, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · split_ifs at h with hi'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        exact Or.inr ⟨i, hi', h⟩
      · simp at h
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h⟩
    · refine ⟨i, by omega, Or.inr ?_⟩
      simpa [hi] using h

private theorem mem_clauseArcs {i : ℕ} {c : Clause ℕ} :
    (u, w) ∈ clauseArcs xs ψ i c ↔
      (∃ r, ∃ h : r < c.length, u = clauseNode i r ∧ w = litNode xs ψ i r c[r]) ∨
      ∃ r, r + 1 < c.length ∧ ((u = clauseNode i r ∧ w = clauseStepNode i r) ∨
        (u = clauseStepNode i r ∧ w = clauseNode i (r + 1))) := by
  simp only [clauseArcs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨l, r⟩, ⟨hr, hl⟩, h | h⟩
    · exact Or.inl ⟨r, hr, h.1, hl ▸ h.2⟩
    · split_ifs at h with hr'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        exact Or.inr ⟨r, hr', h⟩
      · simp at h
  · rintro (⟨r, hr, hu, hw⟩ | ⟨r, hr, h⟩)
    · exact ⟨(c[r], r), ⟨hr, rfl⟩, Or.inl ⟨hu, hw⟩⟩
    · refine ⟨(c[r], r), ⟨by omega, rfl⟩, Or.inr ?_⟩
      simpa [hr] using h

/-- **The arcs of the restricted graph of a formula.** -/
theorem mem_restrictedArcs :
    (u, w) ∈ restrictedArcs second xs ψ ↔ (u, w) ∈ leadArcs second ∨
      (∃ j < xs.length, ∃ b, (u = topNode j ∧ w = spineNode j b 0) ∨
        (u = spineNode j b (spineLen ψ j) ∧ w = bottomNode j) ∨
        ∃ k < spineLen ψ j, u = spineNode j b k ∧ w = spineNode j b (k + 1)) ∨
      (∃ j < xs.length, j % 2 = 0 ∧ u = bottomNode j ∧ w = topNode (j + 1)) ∨
      (∃ j < xs.length, j % 2 = 1 ∧ ((u = bottomNode j ∧ w = padNode j) ∨
        (u = padNode j ∧ w = topNode (j + 1)))) ∨
      (u = topNode xs.length ∧ w = chooserNode 0) ∨
      (∃ i < ψ.length, u = chooserNode i ∧ w = clauseNode i 0) ∨
      (∃ i, i + 1 < ψ.length ∧ ((u = chooserNode i ∧ w = chooserStepNode i) ∨
        (u = chooserStepNode i ∧ w = chooserNode (i + 1)))) ∨
      (∃ i, ∃ hi : i < ψ.length, ∃ r, ∃ hr : r < ψ[i].length,
        u = clauseNode i r ∧ w = litNode xs ψ i r ψ[i][r]) ∨
      (∃ i, ∃ hi : i < ψ.length, ∃ r, r + 1 < ψ[i].length ∧
        ((u = clauseNode i r ∧ w = clauseStepNode i r) ∨
          (u = clauseStepNode i r ∧ w = clauseNode i (r + 1)))) := by
  have hd (j : ℕ) : (u, w) ∈ diamondArcs ψ j ↔ (∃ b, (u = topNode j ∧ w = spineNode j b 0) ∨
      (u = spineNode j b (spineLen ψ j) ∧ w = bottomNode j) ∨
      ∃ k < spineLen ψ j, u = spineNode j b k ∧ w = spineNode j b (k + 1)) ∨
      (j % 2 = 0 ∧ u = bottomNode j ∧ w = topNode (j + 1)) ∨
      (j % 2 = 1 ∧ ((u = bottomNode j ∧ w = padNode j) ∨
        (u = padNode j ∧ w = topNode (j + 1)))) := by
    rw [diamondArcs, List.mem_append, List.mem_append, mem_spineArcs, mem_spineArcs,
      Bool.exists_bool]
    split_ifs with hj <;> simp [hj, Nat.mod_two_ne_zero.1, or_assoc]
  have hc : (∃ p ∈ ψ.zipIdx, (u, w) ∈ clauseArcs xs ψ p.2 p.1) ↔
      (∃ i, ∃ hi : i < ψ.length, ∃ r, ∃ hr : r < ψ[i].length,
        u = clauseNode i r ∧ w = litNode xs ψ i r ψ[i][r]) ∨
      (∃ i, ∃ hi : i < ψ.length, ∃ r, r + 1 < ψ[i].length ∧
        ((u = clauseNode i r ∧ w = clauseStepNode i r) ∨
          (u = clauseStepNode i r ∧ w = clauseNode i (r + 1)))) := by
    simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, mem_clauseArcs]
    constructor
    · rintro ⟨⟨c, i⟩, ⟨hi, hci⟩, h⟩
      dsimp only at hi hci h
      rw [← hci] at h
      exact h.imp (fun h => ⟨i, hi, h⟩) fun h => ⟨i, hi, h⟩
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨(ψ[i], i), ⟨hi, rfl⟩, Or.inl h⟩
      · exact ⟨(ψ[i], i), ⟨hi, rfl⟩, Or.inr h⟩
  simp only [restrictedArcs, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    Prod.mk.injEq, hd, mem_chooserArcs, hc, and_or_left, exists_or, or_assoc]

theorem mk_leadNode_zero_mem_restrictedArcs_iff :
    (leadNode 0, w) ∈ restrictedArcs second xs ψ ↔
      w = if second then topNode 0 else leadNode 1 := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair]

theorem mk_leadNode_one_mem_restrictedArcs_iff :
    (leadNode 1, w) ∈ restrictedArcs false xs ψ ↔ w = topNode 0 := by
  simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode, padNode,
    chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair]

theorem mk_topNode_mem_restrictedArcs_iff {j : ℕ} :
    (topNode j, w) ∈ restrictedArcs second xs ψ ↔
      (j < xs.length ∧ ∃ b, w = spineNode j b 0) ∨ (j = xs.length ∧ w = chooserNode 0) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair]

theorem mk_spineNode_mem_restrictedArcs_iff {j k : ℕ} {b : Bool} (hj : j < xs.length) :
    (spineNode j b k, w) ∈ restrictedArcs second xs ψ ↔
      (k < spineLen ψ j ∧ w = spineNode j b (k + 1)) ∨ (k = spineLen ψ j ∧ w = bottomNode j) := by
  cases second <;> cases b <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair, @eq_comm _ j] <;> grind

theorem mk_bottomNode_mem_restrictedArcs_iff {j : ℕ} (hj : j < xs.length) :
    (bottomNode j, w) ∈ restrictedArcs second xs ψ ↔
      w = if j % 2 = 0 then topNode (j + 1) else padNode j := by
  cases second <;> split_ifs with h <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode,
    spineNode, bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair, hj, h, Nat.mod_two_ne_zero.1]

theorem mk_padNode_mem_restrictedArcs_iff {j : ℕ} (hj : j < xs.length) (hodd : j % 2 = 1) :
    (padNode j, w) ∈ restrictedArcs second xs ψ ↔ w = topNode (j + 1) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair, hj, hodd]

theorem mk_chooserNode_mem_restrictedArcs_iff {i : ℕ} :
    (chooserNode i, w) ∈ restrictedArcs second xs ψ ↔
      (i < ψ.length ∧ w = clauseNode i 0) ∨ (i + 1 < ψ.length ∧ w = chooserStepNode i) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair]

theorem mk_chooserStepNode_mem_restrictedArcs_iff {i : ℕ} (hi : i + 1 < ψ.length) :
    (chooserStepNode i, w) ∈ restrictedArcs second xs ψ ↔ w = chooserNode (i + 1) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair, hi]

theorem mk_clauseNode_mem_restrictedArcs_iff {i r : ℕ} (hi : i < ψ.length) :
    (clauseNode i r, w) ∈ restrictedArcs second xs ψ ↔
      (∃ hr : r < ψ[i].length, w = litNode xs ψ i r ψ[i][r]) ∨
        (r + 1 < ψ[i].length ∧ w = clauseStepNode i r) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair, hi]

theorem mk_clauseStepNode_mem_restrictedArcs_iff {i r : ℕ} (hi : i < ψ.length)
    (hr : r + 1 < ψ[i].length) :
    (clauseStepNode i r, w) ∈ restrictedArcs second xs ψ ↔ w = clauseNode i (r + 1) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode, bottomNode,
    padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair, hi, hr]

/-! #### Arcs into each kind of vertex -/

theorem mk_mem_restrictedArcs_leadNode_zero_iff : (u, leadNode 0) ∉ restrictedArcs second xs ψ := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair]

theorem mk_mem_restrictedArcs_leadNode_one_iff :
    (u, leadNode 1) ∈ restrictedArcs second xs ψ ↔ second = false ∧ u = leadNode 0 := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode, Nat.pair_eq_pair]

theorem mk_mem_restrictedArcs_topNode_iff {j : ℕ} :
    (u, topNode j) ∈ restrictedArcs second xs ψ ↔
      (j = 0 ∧ u = leadNode (if second then 0 else 1)) ∨ ∃ j' < xs.length, j = j' + 1 ∧
        ((j' % 2 = 0 ∧ u = bottomNode j') ∨ (j' % 2 = 1 ∧ u = padNode j')) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair] <;> grind

theorem mk_mem_restrictedArcs_spineNode_iff {j k : ℕ} {b : Bool} :
    (u, spineNode j b k) ∈ restrictedArcs second xs ψ ↔
      (j < xs.length ∧ k = 0 ∧ u = topNode j) ∨
      (j < xs.length ∧ ∃ k' < spineLen ψ j, k = k' + 1 ∧ u = spineNode j b k') ∨
      ∃ i, ∃ hi : i < ψ.length, ∃ r, ∃ hr : r < ψ[i].length,
        u = clauseNode i r ∧ spineNode j b k = litNode xs ψ i r ψ[i][r] := by
  cases second <;> cases b <;> simp [mem_restrictedArcs, leadArcs, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair] <;> grind

theorem mk_mem_restrictedArcs_bottomNode_iff {j : ℕ} :
    (u, bottomNode j) ∈ restrictedArcs second xs ψ ↔
      j < xs.length ∧ ∃ b, u = spineNode j b (spineLen ψ j) := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair]

theorem mk_mem_restrictedArcs_padNode_iff {j : ℕ} :
    (u, padNode j) ∈ restrictedArcs second xs ψ ↔
      j < xs.length ∧ j % 2 = 1 ∧ u = bottomNode j := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair]

theorem mk_mem_restrictedArcs_chooserNode_iff {i : ℕ} :
    (u, chooserNode i) ∈ restrictedArcs second xs ψ ↔
      (i = 0 ∧ u = topNode xs.length) ∨
        ∃ i', i = i' + 1 ∧ i' + 1 < ψ.length ∧ u = chooserStepNode i' := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair] <;> grind

theorem mk_mem_restrictedArcs_chooserStepNode_iff {i : ℕ} :
    (u, chooserStepNode i) ∈ restrictedArcs second xs ψ ↔
      i + 1 < ψ.length ∧ u = chooserNode i := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair]

theorem mk_mem_restrictedArcs_clauseNode_iff {i r : ℕ} :
    (u, clauseNode i r) ∈ restrictedArcs second xs ψ ↔
      (r = 0 ∧ i < ψ.length ∧ u = chooserNode i) ∨
        ∃ hi : i < ψ.length, ∃ r', r = r' + 1 ∧ r' + 1 < ψ[i].length ∧ u = clauseStepNode i r' := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair] <;> grind

theorem mk_mem_restrictedArcs_clauseStepNode_iff {i r : ℕ} :
    (u, clauseStepNode i r) ∈ restrictedArcs second xs ψ ↔
      ∃ hi : i < ψ.length, r + 1 < ψ[i].length ∧ u = clauseNode i r := by
  cases second <;> simp [mem_restrictedArcs, leadArcs, litNode, leadNode, topNode, spineNode,
    bottomNode, padNode, chooserNode, chooserStepNode, clauseNode, clauseStepNode,
    Nat.pair_eq_pair]

end Arcs

/-! ### Degrees -/

section Degrees

open GeneralizedGeographyInstance

variable {x : GeneralizedGeographyInstance} {v : ℕ}

/-- The out-degree is the length of a list without duplicates of the targets of the arcs. -/
private theorem outDeg_eq_length {L : List ℕ} (hL : L.Nodup)
    (h : ∀ w, (v, w) ∈ x.graph.edges ↔ w ∈ L) : x.outDeg v = L.length := by
  rw [outDeg, ← List.toFinset_card_of_nodup hL]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, ← h]
  exact ⟨fun ⟨⟨a, b⟩, ⟨he, ha⟩, hb⟩ => ha ▸ hb ▸ he, fun h => ⟨(v, w), ⟨h, rfl⟩, rfl⟩⟩

/-- The in-degree is the length of a list without duplicates of the sources of the arcs. -/
private theorem inDeg_eq_length {L : List ℕ} (hL : L.Nodup)
    (h : ∀ u, (u, v) ∈ x.graph.edges ↔ u ∈ L) : x.inDeg v = L.length := by
  rw [inDeg, ← List.toFinset_card_of_nodup hL]
  congr 1
  ext u
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, ← h]
  exact ⟨fun ⟨⟨a, b⟩, ⟨he, hb⟩, ha⟩ => ha ▸ hb ▸ he, fun h => ⟨(u, v), ⟨h, rfl⟩, rfl⟩⟩

/-- The in-degree is at most the length of a list of all sources of the arcs. -/
private theorem inDeg_le_length {L : List ℕ} (h : ∀ u, (u, v) ∈ x.graph.edges → u ∈ L) :
    x.inDeg v ≤ L.length := by
  refine (Finset.card_le_card fun u hu => ?_).trans (List.toFinset_card_le L)
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu ⊢
  obtain ⟨⟨a, b⟩, ⟨he, hb⟩, ha⟩ := hu
  exact h u (ha ▸ hb ▸ he)

/-- A vertex with an arc in has positive in-degree. -/
private theorem inDeg_pos {u : ℕ} (h : (u, v) ∈ x.graph.edges) : 0 < x.inDeg v :=
  Finset.card_pos.2 ⟨u, List.mem_toFinset.2 (List.mem_map.2 ⟨(u, v), by simpa using h, rfl⟩)⟩

private theorem inDeg_eq_one {u₀ : ℕ} (h : ∀ u, (u, v) ∈ x.graph.edges ↔ u = u₀) :
    x.inDeg v = 1 :=
  inDeg_eq_length (L := [u₀]) (List.nodup_singleton _) (by simpa using h)

private theorem outDeg_eq_one {w₀ : ℕ} (h : ∀ w, (v, w) ∈ x.graph.edges ↔ w = w₀) :
    x.outDeg v = 1 :=
  outDeg_eq_length (L := [w₀]) (List.nodup_singleton _) (by simpa using h)

private theorem outDeg_eq_two {w₀ w₁ : ℕ} (hne : w₀ ≠ w₁)
    (h : ∀ w, (v, w) ∈ x.graph.edges ↔ w = w₀ ∨ w = w₁) : x.outDeg v = 2 :=
  outDeg_eq_length (L := [w₀, w₁]) (by simp [hne]) (by simpa using h)

/-- A vertex of positive in-degree has an arc in. -/
private theorem exists_of_inDeg_pos (h : 0 < x.inDeg v) : ∃ u, (u, v) ∈ x.graph.edges := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
  obtain ⟨⟨a, b⟩, ⟨he, hb⟩, ha⟩ := hu
  exact ⟨u, ha ▸ hb ▸ he⟩

/-- The degrees allowed away from the start. -/
private theorem deg_mem {hin : x.inDeg v = 1 ∨ x.inDeg v = 2} {hout : x.outDeg v = 1 ∨
    x.inDeg v = 1 ∧ x.outDeg v = 2} : (x.inDeg v, x.outDeg v) ∈ [(1, 1), (2, 1), (1, 2)] := by
  rcases hout with h | ⟨h₁, h₂⟩ <;> [rcases hin with h' | h'; skip] <;> simp [*]

end Degrees

section RestrictedDegrees

variable {second : Bool} {xs : List ℕ} {ψ : CNF ℕ}

private theorem spineNode_inj {j j' k k' : ℕ} {b b' : Bool} :
    spineNode j b k = spineNode j' b' k' ↔ j = j' ∧ b = b' ∧ k = k' := by
  cases b <;> cases b' <;> simp [spineNode, Nat.pair_eq_pair]

/-- Literal arcs land at least two nodes after the start of a spine. -/
private theorem two_le_litNode {i r : ℕ} (hi : i < ψ.length) (hr : r < ψ[i].length) {j k : ℕ}
    {b : Bool} (h : spineNode j b k = litNode xs ψ i r ψ[i][r]) : 2 ≤ k ∧ j = lastIdx xs ψ[i][r].1 ∧
      k = spineLen ψ j - 2 * occ ψ i r := by
  have ht := occ_lt_numOcc hi hr
  rw [litNode, spineNode_inj] at h
  obtain ⟨rfl, -, rfl⟩ := h
  exact ⟨by unfold spineLen; omega, rfl, rfl⟩

/-- At most one literal arc lands on each spine node. -/
private theorem clauseNode_eq_of_litNode {i r i' r' : ℕ} (hi : i < ψ.length)
    (hr : r < ψ[i].length) (hi' : i' < ψ.length) (hr' : r' < ψ[i'].length) {j k : ℕ} {b : Bool}
    (h : spineNode j b k = litNode xs ψ i r ψ[i][r])
    (h' : spineNode j b k = litNode xs ψ i' r' ψ[i'][r']) : clauseNode i r = clauseNode i' r' := by
  obtain ⟨-, rfl, hk⟩ := two_le_litNode hi hr h
  obtain ⟨-, -, hk'⟩ := two_le_litNode hi' hr' h'
  have ht := occ_lt_numOcc hi hr
  have ht' := occ_lt_numOcc hi' hr'
  have hK : 2 * numOcc ψ ≤ spineLen ψ (lastIdx xs ψ[i][r].1) := by unfold spineLen; omega
  obtain ⟨rfl, rfl⟩ := occ_injective hi hr hi' hr' (by omega)
  rfl

private theorem edges_restrictedInstance :
    (restrictedInstance second xs ψ).graph.edges = restrictedArcs second xs ψ := rfl

private theorem deg_leadNode_one :
    ((restrictedInstance false xs ψ).inDeg (leadNode 1),
      (restrictedInstance false xs ψ).outDeg (leadNode 1)) ∈ [(1, 1), (2, 1), (1, 2)] :=
  deg_mem (hin := .inl <| inDeg_eq_one (u₀ := leadNode 0) fun u => by
      rw [edges_restrictedInstance, mk_mem_restrictedArcs_leadNode_one_iff]; simp)
    (hout := .inl <| outDeg_eq_one fun w => mk_leadNode_one_mem_restrictedArcs_iff)

private theorem deg_topNode {j : ℕ} (hj : j ≤ xs.length) :
    ((restrictedInstance second xs ψ).inDeg (topNode j),
      (restrictedInstance second xs ψ).outDeg (topNode j)) ∈ [(1, 1), (2, 1), (1, 2)] := by
  have hin : (restrictedInstance second xs ψ).inDeg (topNode j) = 1 := by
    rcases j with _ | j
    · exact inDeg_eq_one (u₀ := leadNode (if second then 0 else 1)) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_topNode_iff]; simp
    · exact inDeg_eq_one (u₀ := if j % 2 = 0 then bottomNode j else padNode j) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_topNode_iff]
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega
  refine deg_mem (hin := .inl hin) (hout := ?_)
  rcases hj.lt_or_eq with hj | rfl
  · refine .inr ⟨hin, outDeg_eq_two (w₀ := spineNode j false 0) (w₁ := spineNode j true 0)
      (by simp [spineNode_inj]) fun w => ?_⟩
    rw [edges_restrictedInstance, mk_topNode_mem_restrictedArcs_iff]
    simp [hj, hj.ne, or_comm]
  · exact .inl <| outDeg_eq_one (w₀ := chooserNode 0) fun w => by
      rw [edges_restrictedInstance, mk_topNode_mem_restrictedArcs_iff]; simp

private theorem deg_spineNode {j k : ℕ} {b : Bool} (hj : j < xs.length) (hk : k ≤ spineLen ψ j) :
    ((restrictedInstance second xs ψ).inDeg (spineNode j b k),
      (restrictedInstance second xs ψ).outDeg (spineNode j b k)) ∈ [(1, 1), (2, 1), (1, 2)] := by
  have hout : (restrictedInstance second xs ψ).outDeg (spineNode j b k) = 1 := by
    rcases hk.lt_or_eq with hk | rfl
    · exact outDeg_eq_one (w₀ := spineNode j b (k + 1)) fun w => by
        rw [edges_restrictedInstance, mk_spineNode_mem_restrictedArcs_iff hj]; simp [hk, hk.ne]
    · exact outDeg_eq_one (w₀ := bottomNode j) fun w => by
        rw [edges_restrictedInstance, mk_spineNode_mem_restrictedArcs_iff hj]; simp
  refine deg_mem (hin := ?_) (hout := .inl hout)
  rcases k with _ | k
  · refine .inl <| inDeg_eq_one (u₀ := topNode j) fun u => ?_
    rw [edges_restrictedInstance, mk_mem_restrictedArcs_spineNode_iff]
    have := fun i (hi : i < ψ.length) r (hr : r < ψ[i].length) h =>
      (two_le_litNode (xs := xs) hi hr (b := b) (k := 0) (j := j) h).1
    constructor
    · rintro (⟨-, -, h⟩ | ⟨-, k', -, hk', -⟩ | ⟨i, hi, r, hr, -, h⟩)
      · exact h
      · omega
      · exact absurd (this i hi r hr h) (by omega)
    · exact fun h => .inl ⟨hj, rfl, h⟩
  have hpos : 0 < (restrictedInstance second xs ψ).inDeg (spineNode j b (k + 1)) :=
    inDeg_pos (u := spineNode j b k) (by
      rw [edges_restrictedInstance, mk_mem_restrictedArcs_spineNode_iff]
      exact .inr (.inl ⟨hj, k, by omega, rfl, rfl⟩))
  by_cases hc : ∃ i, ∃ hi : i < ψ.length, ∃ r, ∃ hr : r < ψ[i].length,
      spineNode j b (k + 1) = litNode xs ψ i r ψ[i][r]
  · obtain ⟨i, hi, r, hr, hl⟩ := hc
    have hle : (restrictedInstance second xs ψ).inDeg (spineNode j b (k + 1)) ≤
        [spineNode j b k, clauseNode i r].length :=
      inDeg_le_length fun u hu => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_spineNode_iff] at hu
        rcases hu with ⟨-, h, -⟩ | ⟨-, k', -, hk', rfl⟩ | ⟨i', hi', r', hr', rfl, h⟩
        · omega
        · simp [show k' = k by omega]
        · simp [clauseNode_eq_of_litNode hi' hr' hi hr h hl]
    simp only [List.length_cons, List.length_nil] at hle
    omega
  · refine .inl <| inDeg_eq_one (u₀ := spineNode j b k) fun u => ?_
    rw [edges_restrictedInstance, mk_mem_restrictedArcs_spineNode_iff]
    constructor
    · rintro (⟨-, h, -⟩ | ⟨-, k', -, hk', rfl⟩ | ⟨i, hi, r, hr, -, h⟩)
      · omega
      · rw [show k' = k by omega]
      · exact absurd ⟨i, hi, r, hr, h⟩ hc
    · rintro rfl
      exact .inr (.inl ⟨hj, k, by omega, rfl, rfl⟩)

private theorem deg_bottomNode {j : ℕ} (hj : j < xs.length) :
    ((restrictedInstance second xs ψ).inDeg (bottomNode j),
      (restrictedInstance second xs ψ).outDeg (bottomNode j)) ∈ [(1, 1), (2, 1), (1, 2)] := by
  have hin : (restrictedInstance second xs ψ).inDeg (bottomNode j) = 2 :=
    inDeg_eq_length (L := [spineNode j false (spineLen ψ j), spineNode j true (spineLen ψ j)])
      (by simp [spineNode_inj]) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_bottomNode_iff]; simp [hj, or_comm]
  refine deg_mem (hin := .inr hin) (hout := .inl ?_)
  exact outDeg_eq_one (w₀ := if j % 2 = 0 then topNode (j + 1) else padNode j) fun w => by
    rw [edges_restrictedInstance, mk_bottomNode_mem_restrictedArcs_iff hj]

private theorem deg_padNode {j : ℕ} (hj : j < xs.length) (hodd : j % 2 = 1) :
    ((restrictedInstance second xs ψ).inDeg (padNode j),
      (restrictedInstance second xs ψ).outDeg (padNode j)) ∈ [(1, 1), (2, 1), (1, 2)] :=
  deg_mem (hin := .inl <| inDeg_eq_one (u₀ := bottomNode j) fun u => by
      rw [edges_restrictedInstance, mk_mem_restrictedArcs_padNode_iff]; simp [hj, hodd])
    (hout := .inl <| outDeg_eq_one fun w => mk_padNode_mem_restrictedArcs_iff hj hodd)

private theorem deg_chooserNode {i : ℕ} (hi : i < ψ.length) :
    ((restrictedInstance second xs ψ).inDeg (chooserNode i),
      (restrictedInstance second xs ψ).outDeg (chooserNode i)) ∈ [(1, 1), (2, 1), (1, 2)] := by
  have hin : (restrictedInstance second xs ψ).inDeg (chooserNode i) = 1 := by
    rcases i with _ | i
    · exact inDeg_eq_one (u₀ := topNode xs.length) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_chooserNode_iff]; simp
    · exact inDeg_eq_one (u₀ := chooserStepNode i) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_chooserNode_iff]; simp [hi]
  refine deg_mem (hin := .inl hin) (hout := ?_)
  by_cases hi' : i + 1 < ψ.length
  · refine .inr ⟨hin, outDeg_eq_two (w₀ := clauseNode i 0) (w₁ := chooserStepNode i)
      (by simp [clauseNode, chooserStepNode, Nat.pair_eq_pair]) fun w => ?_⟩
    rw [edges_restrictedInstance, mk_chooserNode_mem_restrictedArcs_iff]
    simp [hi, hi']
  · exact .inl <| outDeg_eq_one (w₀ := clauseNode i 0) fun w => by
      rw [edges_restrictedInstance, mk_chooserNode_mem_restrictedArcs_iff]; simp [hi, hi']

private theorem deg_chooserStepNode {i : ℕ} (hi : i + 1 < ψ.length) :
    ((restrictedInstance second xs ψ).inDeg (chooserStepNode i),
      (restrictedInstance second xs ψ).outDeg (chooserStepNode i)) ∈ [(1, 1), (2, 1), (1, 2)] :=
  deg_mem (hin := .inl <| inDeg_eq_one (u₀ := chooserNode i) fun u => by
      rw [edges_restrictedInstance, mk_mem_restrictedArcs_chooserStepNode_iff]; simp [hi])
    (hout := .inl <| outDeg_eq_one fun w => mk_chooserStepNode_mem_restrictedArcs_iff hi)

private theorem deg_clauseNode {i r : ℕ} (hi : i < ψ.length) (hr : r < ψ[i].length) :
    ((restrictedInstance second xs ψ).inDeg (clauseNode i r),
      (restrictedInstance second xs ψ).outDeg (clauseNode i r)) ∈ [(1, 1), (2, 1), (1, 2)] := by
  have hin : (restrictedInstance second xs ψ).inDeg (clauseNode i r) = 1 := by
    rcases r with _ | r
    · exact inDeg_eq_one (u₀ := chooserNode i) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_clauseNode_iff]; simp [hi]
    · exact inDeg_eq_one (u₀ := clauseStepNode i r) fun u => by
        rw [edges_restrictedInstance, mk_mem_restrictedArcs_clauseNode_iff]; simp [hi, hr]
  refine deg_mem (hin := .inl hin) (hout := ?_)
  by_cases hr' : r + 1 < ψ[i].length
  · refine .inr ⟨hin, outDeg_eq_two (w₀ := litNode xs ψ i r ψ[i][r]) (w₁ := clauseStepNode i r)
      (by simp [litNode, spineNode, clauseStepNode, Nat.pair_eq_pair]) fun w => ?_⟩
    rw [edges_restrictedInstance, mk_clauseNode_mem_restrictedArcs_iff hi]
    simp [hr, hr']
  · exact .inl <| outDeg_eq_one (w₀ := litNode xs ψ i r ψ[i][r]) fun w => by
      rw [edges_restrictedInstance, mk_clauseNode_mem_restrictedArcs_iff hi]; simp [hr, hr']

private theorem deg_clauseStepNode {i r : ℕ} (hi : i < ψ.length) (hr : r + 1 < ψ[i].length) :
    ((restrictedInstance second xs ψ).inDeg (clauseStepNode i r),
      (restrictedInstance second xs ψ).outDeg (clauseStepNode i r)) ∈ [(1, 1), (2, 1), (1, 2)] :=
  deg_mem (hin := .inl <| inDeg_eq_one (u₀ := clauseNode i r) fun u => by
      rw [edges_restrictedInstance, mk_mem_restrictedArcs_clauseStepNode_iff]; simp [hi, hr])
    (hout := .inl <| outDeg_eq_one fun w => mk_clauseStepNode_mem_restrictedArcs_iff hi hr)

/-- Both ends of every arc, but the start, have allowed degrees. -/
private theorem deg_of_mem_restrictedArcs (hxs : xs ≠ []) (hψ : ψ ≠ [])
    (hc : ∀ c ∈ ψ, c ≠ []) {u w : ℕ} (h : (u, w) ∈ restrictedArcs second xs ψ) :
    (u ≠ leadNode 0 → ((restrictedInstance second xs ψ).inDeg u,
      (restrictedInstance second xs ψ).outDeg u) ∈ [(1, 1), (2, 1), (1, 2)]) ∧
    ((restrictedInstance second xs ψ).inDeg w,
      (restrictedInstance second xs ψ).outDeg w) ∈ [(1, 1), (2, 1), (1, 2)] := by
  rw [mem_restrictedArcs] at h
  rcases h with h | ⟨j, hj, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ |
      ⟨j, hj, -, rfl, rfl⟩ | ⟨j, hj, hodd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ |
      ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, hi, r, hr, rfl, rfl⟩ |
      ⟨i, hi, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases second <;> simp only [leadArcs, Bool.false_eq_true, ite_true, ite_false,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => absurd rfl h, deg_leadNode_one⟩
      · exact ⟨fun _ => deg_leadNode_one, deg_topNode (Nat.zero_le _)⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun h => absurd rfl h, deg_topNode (Nat.zero_le _)⟩
  · exact ⟨fun _ => deg_topNode hj.le, deg_spineNode hj (Nat.zero_le _)⟩
  · exact ⟨fun _ => deg_spineNode hj le_rfl, deg_bottomNode hj⟩
  · exact ⟨fun _ => deg_spineNode hj hk.le, deg_spineNode hj hk⟩
  · exact ⟨fun _ => deg_bottomNode hj, deg_topNode hj⟩
  · exact ⟨fun _ => deg_bottomNode hj, deg_padNode hj hodd⟩
  · exact ⟨fun _ => deg_padNode hj hodd, deg_topNode hj⟩
  · exact ⟨fun _ => deg_topNode le_rfl, deg_chooserNode (List.length_pos_iff.2 hψ)⟩
  · exact ⟨fun _ => deg_chooserNode hi,
      deg_clauseNode hi (List.length_pos_iff.2 (hc _ (List.getElem_mem hi)))⟩
  · exact ⟨fun _ => deg_chooserNode (by omega), deg_chooserStepNode hi⟩
  · exact ⟨fun _ => deg_chooserStepNode hi, deg_chooserNode hi⟩
  · exact ⟨fun _ => deg_clauseNode hi hr, deg_spineNode (lastIdx_lt hxs) (Nat.sub_le _ _)⟩
  · exact ⟨fun _ => deg_clauseNode hi (by omega), deg_clauseStepNode hi hr⟩
  · exact ⟨fun _ => deg_clauseStepNode hi hr, deg_clauseNode hi hr⟩

/-- The colouring of the restricted graph: the lead-in alternates from `true`, and the rest
alternates along the arcs, flipped when the lead-in has one node. -/
private def colour (second : Bool) (v : ℕ) : Bool :=
  if v.unpair.1 = 0 then v.unpair.2 == 0 else second != match v.unpair.1 with
    | 1 => v.unpair.2 % 2 == 0
    | 2 => (v.unpair.2.unpair.1.unpair.1 + v.unpair.2.unpair.2) % 2 == 1
    | 3 | 6 | 7 => true
    | _ => false

private theorem colour_ne (heven : Even xs.length) {u w : ℕ}
    (h : (u, w) ∈ restrictedArcs second xs ψ) : colour second u ≠ colour second w := by
  rw [mem_restrictedArcs] at h
  rcases h with h | ⟨j, hj, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ |
      ⟨j, hj, he, rfl, rfl⟩ | ⟨j, hj, hodd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ |
      ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, hi, r, hr, rfl, rfl⟩ |
      ⟨i, hi, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases second <;> simp only [leadArcs, Bool.false_eq_true, ite_true, ite_false,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [colour, leadNode, topNode]
    · obtain ⟨rfl, rfl⟩ := h
      simp [colour, leadNode, topNode]
  all_goals
    simp only [colour, litNode, topNode, spineNode, bottomNode, padNode, chooserNode,
      chooserStepNode, clauseNode, clauseStepNode, Nat.unpair_pair]
  · cases second <;> simp <;> omega
  · have := Nat.even_iff.1 heven
    cases second <;> simp [spineLen] <;> omega
  · cases second <;> simp <;> omega
  · cases second <;> simp <;> omega
  · cases second <;> simp
  · cases second <;> simp <;> omega
  · simp [Nat.even_iff.1 heven]
  · simp
  · simp
  · simp
  · have := occ_lt_numOcc hi hr
    cases second <;> simp [spineLen] <;> omega
  · simp
  · simp

/-- **The restricted instance of a formula is restricted**, when the formula has a clause and no
empty clause, its variables are quantified, and it has an even number of quantifiers. -/
theorem isRestricted_restrictedInstance (heven : Even xs.length) (hψ : ψ ≠ [])
    (hc : ∀ c ∈ ψ, c ≠ []) (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    (restrictedInstance second xs ψ).IsRestricted := by
  have hxs : xs ≠ [] := by
    obtain ⟨c, hcψ⟩ := List.exists_mem_of_ne_nil ψ hψ
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c (hc c hcψ)
    exact List.ne_nil_of_mem (hvars c hcψ l hl)
  have hmem {u w : ℕ} (h : (u, w) ∈ restrictedArcs second xs ψ) :
      w ∈ (restrictedInstance second xs ψ).graph.vertices :=
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h, rfl⟩)
  refine ⟨fun ⟨u, w⟩ h => ⟨?_, hmem h⟩, ⟨colour second, fun ⟨u, w⟩ h => colour_ne heven h⟩,
    List.mem_cons_self .., ⟨?_, ?_⟩, fun v hv hne => ?_⟩
  · by_cases hu : u = leadNode 0
    · exact hu ▸ List.mem_cons_self ..
    · have hd := (deg_of_mem_restrictedArcs hxs hψ hc h).1 hu
      obtain ⟨u', hu'⟩ := exists_of_inDeg_pos (x := restrictedInstance second xs ψ) (v := u)
        ((by decide : ∀ p ∈ [(1, 1), (2, 1), (1, 2)], 0 < p.1) _ hd)
      exact hmem hu'
  · exact inDeg_eq_length (L := []) List.nodup_nil fun u =>
      iff_of_false mk_mem_restrictedArcs_leadNode_zero_iff List.not_mem_nil
  · exact outDeg_eq_one fun w => mk_leadNode_zero_mem_restrictedArcs_iff
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact absurd rfl hne
    · obtain ⟨⟨u, w⟩, h, rfl⟩ := List.mem_map.1 hv
      exact (deg_of_mem_restrictedArcs hxs hψ hc h).2

end RestrictedDegrees

/-! ### Visited vertices -/

section Visited

variable {second : Bool} {ψ : CNF ℕ} {z : List Bool} {j : ℕ}

/-- The vertices visited once the values `z` have been chosen in the first `z.length` diamonds,
with the token on the top of the next one: the lead-in, the tops and bottoms of these diamonds and
the pads between them, and the whole spine of each chosen value. -/
def visOf (second : Bool) (ψ : CNF ℕ) (z : List Bool) : List ℕ :=
  (if second then [leadNode 0] else [leadNode 1, leadNode 0]) ++
    (List.range (z.length + 1)).map topNode ++ (List.range z.length).map bottomNode ++
    ((List.range z.length).filter fun j => j % 2 == 1).map padNode ++
    (List.range z.length).flatMap fun j =>
      (List.range (spineLen ψ j + 1)).map (spineNode j (z.getD j false))

private theorem topNode_mem_visOf : topNode j ∈ visOf second ψ z ↔ j ≤ z.length := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode,
    Nat.pair_eq_pair]

private theorem bottomNode_mem_visOf : bottomNode j ∈ visOf second ψ z ↔ j < z.length := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode,
    Nat.pair_eq_pair]

private theorem padNode_mem_visOf : padNode j ∈ visOf second ψ z ↔ j < z.length ∧ j % 2 = 1 := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode,
    Nat.pair_eq_pair]

private theorem spineNode_mem_visOf {b : Bool} {k : ℕ} :
    spineNode j b k ∈ visOf second ψ z ↔
      j < z.length ∧ b = z.getD j false ∧ k ≤ spineLen ψ j := by
  cases second <;> cases b <;> cases h : z[j]?.getD false <;>
    simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode, Nat.pair_eq_pair, h]

private theorem chooserNode_notMem_visOf {i : ℕ} : chooserNode i ∉ visOf second ψ z := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode, chooserNode,
    Nat.pair_eq_pair]

private theorem chooserStepNode_notMem_visOf {i : ℕ} : chooserStepNode i ∉ visOf second ψ z := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode,
    chooserStepNode, Nat.pair_eq_pair]

private theorem clauseNode_notMem_visOf {i r : ℕ} : clauseNode i r ∉ visOf second ψ z := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode, clauseNode,
    Nat.pair_eq_pair]

private theorem clauseStepNode_notMem_visOf {i r : ℕ} : clauseStepNode i r ∉ visOf second ψ z := by
  cases second <;> simp [visOf, leadNode, topNode, bottomNode, padNode, spineNode,
    clauseStepNode, Nat.pair_eq_pair]

/-- Crossing a diamond visits the whole spine of the chosen value, the bottom, the pad for odd
diamonds, and the next top. -/
private theorem mem_visOf_append {b : Bool} {u : ℕ} :
    u ∈ visOf second ψ (z ++ [b]) ↔ u ∈ topNode (z.length + 1) :: bottomNode z.length ::
      (([z.length].filter fun j => j % 2 == 1).map padNode ++
        (List.range (spineLen ψ z.length + 1)).map (spineNode z.length b) ++ visOf second ψ z) := by
  have hval : ((List.range z.length).flatMap fun j =>
        (List.range (spineLen ψ j + 1)).map (spineNode j ((z ++ [b]).getD j false))) =
      (List.range z.length).flatMap fun j =>
        (List.range (spineLen ψ j + 1)).map (spineNode j (z.getD j false)) :=
    List.flatMap_congr fun j hj => by rw [List.getD_append _ _ _ _ (List.mem_range.1 hj)]
  have hlast : (z ++ [b]).getD z.length false = b := by simp
  simp only [visOf, List.length_append, List.length_singleton]
  rw [List.range_succ (n := z.length + 1), List.range_succ (n := z.length)]
  simp only [List.map_append, List.filter_append, List.flatMap_append, hval,
    List.flatMap_singleton, hlast, List.map_singleton, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  exact iff_of_eq (by ac_rfl)

/-- A spine is its first node and the rest. -/
private theorem mem_map_spineNode_range {j : ℕ} {b : Bool} {K u : ℕ} :
    u ∈ (List.range (K + 1)).map (spineNode j b) ↔
      u = spineNode j b 0 ∨ u ∈ (List.range' 1 K).map (spineNode j b) := by
  simp only [List.mem_map, List.mem_range, List.mem_range'_1]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k + 1, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩

end Visited

/-! ### The game on the restricted graph of a formula -/

section Game

variable {second : Bool} {xs : List ℕ} {ψ : CNF ℕ}

/-- On the restricted graph of a formula every arc leads to a vertex. -/
theorem geographyWins_restrictedGraph_iff {vis : List ℕ} {v : ℕ} :
    (restrictedGraph second xs ψ).GeographyWins vis v ↔ ∃ w, (v, w) ∈ restrictedArcs second xs ψ ∧
      w ∉ vis ∧ ¬(restrictedGraph second xs ψ).GeographyWins (w :: vis) w := by
  rw [Graph.geographyWins_iff]
  dsimp only [restrictedGraph]
  refine exists_congr fun w => ⟨fun ⟨h, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, ?_, h'⟩⟩
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) h)

/-- From a vertex with one arc out, the player to move wins exactly when its target is unvisited
and the other player does not win from there. -/
private theorem geographyWins_of_forced {vis : List ℕ} {v w' : ℕ}
    (h : ∀ w, (v, w) ∈ restrictedArcs second xs ψ ↔ w = w') :
    (restrictedGraph second xs ψ).GeographyWins vis v ↔
      w' ∉ vis ∧ ¬(restrictedGraph second xs ψ).GeographyWins (w' :: vis) w' := by
  rw [geographyWins_restrictedGraph_iff]
  simp only [h, exists_eq_left]

/-- **Along a spine** the moves are forced: from node `k` of a spine whose later nodes are
unvisited, the player to move wins exactly when the parity of the distance to the end says whether
the player who moves into the bottom of the diamond is the player to move or the other one. -/
private theorem geographyWins_spineNode {j : ℕ} {b : Bool} (hj : j < xs.length) :
    ∀ (d k : ℕ) (vis : List ℕ), k + d = spineLen ψ j →
      (∀ i, k < i → i ≤ spineLen ψ j → spineNode j b i ∉ vis) →
      ((restrictedGraph second xs ψ).GeographyWins vis (spineNode j b k) ↔
        (Even d ↔ bottomNode j ∉ vis ∧ ¬(restrictedGraph second xs ψ).GeographyWins
          (bottomNode j :: (List.range' (k + 1) d).map (spineNode j b) ++ vis) (bottomNode j)))
  | 0, k, vis, hk, _ => by
    rw [Nat.add_zero] at hk
    rw [geographyWins_of_forced (w' := bottomNode j) fun w => by
      rw [mk_spineNode_mem_restrictedArcs_iff hj]; simp [hk]]
    simp
  | d + 1, k, vis, hk, hvis => by
    have hnext : spineNode j b (k + 1) ∉ vis := hvis _ (by omega) (by omega)
    have ih := geographyWins_spineNode hj d (k + 1) (spineNode j b (k + 1) :: vis) (by omega)
      fun i hi hi' h => (List.mem_cons.1 h).elim
        (fun h => by simp [spineNode, Nat.pair_eq_pair] at h; omega) (hvis i (by omega) hi')
    have hbot : bottomNode j ∉ spineNode j b (k + 1) :: vis ↔ bottomNode j ∉ vis := by
      simp [bottomNode, spineNode, Nat.pair_eq_pair]
    have hlt : k < spineLen ψ j := by omega
    rw [geographyWins_of_forced (w' := spineNode j b (k + 1)) fun w => by
        rw [mk_spineNode_mem_restrictedArcs_iff hj]; simp [hlt, hlt.ne],
      ih, hbot, Graph.geographyWins_congr (vis' := bottomNode j ::
        (List.range' (k + 1) (d + 1)).map (spineNode j b) ++ vis) fun u => by
          rw [List.range'_succ]
          simp only [List.mem_cons, List.mem_append, List.map_cons]
          tauto]
    simp only [hnext, not_false_eq_true, true_and, Nat.even_add_one, not_iff]

/-- **A literal**: from a clause node, with every bottom visited and the chosen spines visited, the
first player may move for the literal `l` of occurrence `(i, r)` exactly when it is true, and then
the second player loses: the spine is unvisited and its end is an even number of moves away. -/
private theorem geographyWins_litNode {z : List Bool} {vis : List ℕ} {i r : ℕ} {l : Literal ℕ}
    (ht : occ ψ i r < numOcc ψ) (hx : l.1 ∈ xs) (hbot : ∀ j < xs.length, bottomNode j ∈ vis)
    (hsp : ∀ j < xs.length, ∀ b k, k ≤ spineLen ψ j →
      (spineNode j b k ∈ vis ↔ b = z.getD j false)) :
    (litNode xs ψ i r l ∉ vis ∧ ¬(restrictedGraph second xs ψ).GeographyWins
        (litNode xs ψ i r l :: vis) (litNode xs ψ i r l)) ↔
      z.getD (lastIdx xs l.1) false = l.2 := by
  obtain ⟨x, c⟩ := l
  dsimp only at hx ⊢
  have hj : lastIdx xs x < xs.length := lastIdx_lt (List.ne_nil_of_mem hx)
  have h2t : 2 * occ ψ i r < spineLen ψ (lastIdx xs x) := by unfold spineLen; omega
  rw [litNode]
  dsimp only
  rw [hsp _ hj _ _ (Nat.sub_le _ _)]
  by_cases hzc : z.getD (lastIdx xs x) false = c
  · refine iff_of_true ⟨by cases c <;> simp_all, ?_⟩ hzc
    rw [geographyWins_spineNode hj (2 * occ ψ i r) _ _ (by omega) fun k hk _ h => ?_]
    · simp [hbot _ hj]
    · rcases List.mem_cons.1 h with h | h
      · simp [spineNode, Nat.pair_eq_pair] at h
        omega
      · rw [hsp _ hj _ _ (by omega)] at h
        cases c <;> simp_all
  · exact iff_of_false (fun h => h.1 (by cases c <;> simp_all)) hzc

/-- A step node with a forced move to `w'`, not yet visited: the player moving there loses
exactly when the other player wins from `w'`. -/
private theorem not_geographyWins_step {vis : List ℕ} {v w' : ℕ}
    (h : ∀ w, (v, w) ∈ restrictedArcs second xs ψ ↔ w = w') (hw : w' ∉ v :: vis) :
    ¬(restrictedGraph second xs ψ).GeographyWins (v :: vis) v ↔
      (restrictedGraph second xs ψ).GeographyWins (w' :: v :: vis) w' := by
  rw [geographyWins_of_forced h]
  simp [hw]

/-- A vertex outside `vis`, and other than `a` and `b`, is outside `a :: b :: vis`. -/
private theorem notMem_cons_cons {a b u : ℕ} {vis : List ℕ} (ha : u ≠ a) (hb : u ≠ b)
    (h : u ∉ vis) : u ∉ a :: b :: vis := by
  simp [ha, hb, h]

/-- **A clause chain**: from node `r` of the chain of clause `i`, with every bottom visited, the
chosen spines visited and the rest of the chain unvisited, the first player wins exactly when one
of the literals `r' ≥ r` of the clause is true. -/
private theorem geographyWins_clauseNode {z : List Bool} (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs)
    {i : ℕ} (hi : i < ψ.length) :
    ∀ (d r : ℕ) (vis : List ℕ), r + d = ψ[i].length →
      (∀ j < xs.length, bottomNode j ∈ vis) →
      (∀ j < xs.length, ∀ b k, k ≤ spineLen ψ j →
        (spineNode j b k ∈ vis ↔ b = z.getD j false)) →
      (∀ r', r < r' → clauseNode i r' ∉ vis) → (∀ r', r ≤ r' → clauseStepNode i r' ∉ vis) →
      ((restrictedGraph second xs ψ).GeographyWins vis (clauseNode i r) ↔
        ∃ r', ∃ h : r' < ψ[i].length, r ≤ r' ∧ z.getD (lastIdx xs ψ[i][r'].1) false = ψ[i][r'].2)
  | 0, r, vis, hr, _, _, _, _ => by
    rw [geographyWins_restrictedGraph_iff]
    simp only [mk_clauseNode_mem_restrictedArcs_iff hi]
    exact ⟨fun ⟨_, h, _⟩ => by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega, fun ⟨_, h, _⟩ => by omega⟩
  | d + 1, r, vis, hr, hbot, hsp, hcl, hcld => by
    have hr' : r < ψ[i].length := by omega
    have hlit := geographyWins_litNode (second := second) (occ_lt_numOcc hi hr')
      (hvars _ (List.getElem_mem hi) _ (List.getElem_mem hr')) hbot hsp
    have hstep : clauseNode i (r + 1) ∉ clauseStepNode i r :: vis :=
      fun h => (List.mem_cons.1 h).elim (by simp [clauseNode, clauseStepNode, Nat.pair_eq_pair])
        (hcl _ (by omega))
    have ih := geographyWins_clauseNode (z := z) hvars hi d (r + 1)
      (clauseNode i (r + 1) :: clauseStepNode i r :: vis) (by omega)
      (fun j hj => by simp [hbot j hj])
      (fun j hj b k hk => by
        rw [← hsp j hj b k hk]
        simp [spineNode, clauseNode, clauseStepNode, Nat.pair_eq_pair])
      (fun r' hr' => notMem_cons_cons (by simp [clauseNode, Nat.pair_eq_pair]; omega)
        (by simp [clauseNode, clauseStepNode, Nat.pair_eq_pair]) (hcl r' (by omega)))
      (fun r' hr' => notMem_cons_cons (by simp [clauseNode, clauseStepNode, Nat.pair_eq_pair])
        (by simp [clauseStepNode, Nat.pair_eq_pair]; omega) (hcld r' (by omega)))
    have hforced (hlt : r + 1 < ψ[i].length) :=
      not_geographyWins_step (second := second) (xs := xs)
      (fun w => mk_clauseStepNode_mem_restrictedArcs_iff hi hlt) hstep
    rw [geographyWins_restrictedGraph_iff]
    simp only [mk_clauseNode_mem_restrictedArcs_iff hi]
    constructor
    · rintro ⟨w, harc, hw, hl⟩
      rcases harc with ⟨_, rfl⟩ | ⟨hlt, rfl⟩
      · exact ⟨r, hr', le_rfl, hlit.1 ⟨hw, hl⟩⟩
      · obtain ⟨r', h, hle, hv⟩ := ih.1 ((hforced hlt).1 hl)
        exact ⟨r', h, by omega, hv⟩
    · rintro ⟨r', h, hle, hv⟩
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨_, Or.inl ⟨h, rfl⟩, (hlit.2 hv).1, (hlit.2 hv).2⟩
      · have hlt' : r + 1 < ψ[i].length := by omega
        exact ⟨_, Or.inr ⟨hlt', rfl⟩, hcld r le_rfl, (hforced hlt').2 (ih.2 ⟨r', h, hlt, hv⟩)⟩

/-- A clause holds when one of its literals, by position, does. -/
private theorem clause_eval_eq_true_iff {σ : ℕ → Bool} {c : Clause ℕ} :
    c.eval σ = true ↔ ∃ r, ∃ h : r < c.length, 0 ≤ r ∧ σ c[r].1 = c[r].2 := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hv⟩
    obtain ⟨r, h, rfl⟩ := List.getElem_of_mem hl
    exact ⟨r, h, Nat.zero_le _, hv⟩
  · rintro ⟨r, h, -, hv⟩
    exact ⟨_, List.getElem_mem h, hv⟩

/-- **The chooser chain**: from chooser node `i`, with every bottom visited, the chosen spines
visited and the rest of the chains unvisited, the second player wins exactly when one of the
clauses `i' ≥ i` is false. -/
private theorem geographyWins_chooserNode {z : List Bool} (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    ∀ (d i : ℕ) (vis : List ℕ), i + d = ψ.length →
      (∀ j < xs.length, bottomNode j ∈ vis) →
      (∀ j < xs.length, ∀ b k, k ≤ spineLen ψ j →
        (spineNode j b k ∈ vis ↔ b = z.getD j false)) →
      (∀ i', i < i' → chooserNode i' ∉ vis) → (∀ i', i ≤ i' → chooserStepNode i' ∉ vis) →
      (∀ i' r, i ≤ i' → clauseNode i' r ∉ vis) → (∀ i' r, i ≤ i' → clauseStepNode i' r ∉ vis) →
      ((restrictedGraph second xs ψ).GeographyWins vis (chooserNode i) ↔
        ∃ i', ∃ h : i' < ψ.length, i ≤ i' ∧
          ψ[i'].eval (fun x => z.getD (lastIdx xs x) false) = false)
  | 0, i, vis, hi, _, _, _, _, _, _ => by
    rw [geographyWins_restrictedGraph_iff]
    simp only [mk_chooserNode_mem_restrictedArcs_iff]
    exact ⟨fun ⟨_, h, _⟩ => by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega, fun ⟨_, h, _⟩ => by omega⟩
  | d + 1, i, vis, hi, hbot, hsp, hch, hchd, hcl, hcld => by
    have hi' : i < ψ.length := by omega
    have hclause : (restrictedGraph second xs ψ).GeographyWins (clauseNode i 0 :: vis)
        (clauseNode i 0) ↔ ψ[i].eval (fun x => z.getD (lastIdx xs x) false) = true := by
      rw [clause_eval_eq_true_iff]
      refine geographyWins_clauseNode hvars hi' _ 0 _ (Nat.zero_add _)
        (fun j hj => List.mem_cons_of_mem _ (hbot j hj)) (fun j hj b k hk => ?_)
        (fun r' hr' => ?_) (fun r' _ => ?_)
      · rw [← hsp j hj b k hk]
        simp [spineNode, clauseNode, Nat.pair_eq_pair]
      · simp only [List.mem_cons, not_or]
        exact ⟨by simp [clauseNode, Nat.pair_eq_pair]; omega, hcl i r' le_rfl⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨by simp [clauseNode, clauseStepNode, Nat.pair_eq_pair], hcld i r' le_rfl⟩
    have hstep : chooserNode (i + 1) ∉ chooserStepNode i :: vis :=
      fun h => (List.mem_cons.1 h).elim (by simp [chooserNode, chooserStepNode, Nat.pair_eq_pair])
        (hch _ (by omega))
    have ih := geographyWins_chooserNode (z := z) hvars d (i + 1)
      (chooserNode (i + 1) :: chooserStepNode i :: vis) (by omega)
      (fun j hj => by simp [hbot j hj])
      (fun j hj b k hk => by
        rw [← hsp j hj b k hk]
        simp [spineNode, chooserNode, chooserStepNode, Nat.pair_eq_pair])
      (fun i' hi' => notMem_cons_cons (by simp [chooserNode, Nat.pair_eq_pair]; omega)
        (by simp [chooserNode, chooserStepNode, Nat.pair_eq_pair]) (hch i' (by omega)))
      (fun i' hi' => notMem_cons_cons (by simp [chooserNode, chooserStepNode, Nat.pair_eq_pair])
        (by simp [chooserStepNode, Nat.pair_eq_pair]; omega) (hchd i' (by omega)))
      (fun i' r hi' => notMem_cons_cons (by simp [chooserNode, clauseNode, Nat.pair_eq_pair])
        (by simp [chooserStepNode, clauseNode, Nat.pair_eq_pair]) (hcl i' r (by omega)))
      (fun i' r hi' => notMem_cons_cons (by simp [chooserNode, clauseStepNode, Nat.pair_eq_pair])
        (by simp [chooserStepNode, clauseStepNode, Nat.pair_eq_pair]) (hcld i' r (by omega)))
    have hforced (hlt : i + 1 < ψ.length) :=
      not_geographyWins_step (second := second) (xs := xs)
      (fun w => mk_chooserStepNode_mem_restrictedArcs_iff hlt) hstep
    rw [geographyWins_restrictedGraph_iff]
    simp only [mk_chooserNode_mem_restrictedArcs_iff]
    constructor
    · rintro ⟨w, harc, hw, hl⟩
      rcases harc with ⟨_, rfl⟩ | ⟨hlt, rfl⟩
      · exact ⟨i, hi', le_rfl, by simpa [hclause] using hl⟩
      · obtain ⟨i', h, hle, hv⟩ := ih.1 ((hforced hlt).1 hl)
        exact ⟨i', h, by omega, hv⟩
    · rintro ⟨i', h, hle, hv⟩
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨_, Or.inl ⟨h, rfl⟩, hcl i 0 le_rfl,
          hclause.not.2 (by rw [Bool.not_eq_true]; exact hv)⟩
      · have hlt' : i + 1 < ψ.length := by omega
        exact ⟨_, Or.inr ⟨hlt', rfl⟩, hchd i le_rfl, (hforced hlt').2 (ih.2 ⟨i', h, hlt, hv⟩)⟩

/-- **The end of a play**: after the last diamond, the first player wins exactly when the chosen
values satisfy the formula. -/
theorem geographyWins_topNode_length {z : List Bool} (hz : z.length = xs.length)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    (restrictedGraph second xs ψ).GeographyWins (visOf second ψ z) (topNode xs.length) ↔
      ψ.eval (fun x => z.getD (lastIdx xs x) false) = true := by
  rw [geographyWins_of_forced (w' := chooserNode 0) fun w => by
      rw [mk_topNode_mem_restrictedArcs_iff]; simp,
    geographyWins_chooserNode hvars ψ.length 0 _ (Nat.zero_add _)
      (fun j hj => List.mem_cons_of_mem _ (bottomNode_mem_visOf.2 (hz ▸ hj)))
      (fun j hj b k hk => ?_) (fun i' hi' => ?_) (fun i' _ => ?_) (fun i' r _ => ?_)
      (fun i' r _ => ?_), CNF.eval_eq_true_iff]
  · simp only [chooserNode_notMem_visOf, not_false_eq_true, true_and, not_exists, not_and,
      Bool.not_eq_false]
    exact ⟨fun h c hc => let ⟨i, hi, hci⟩ := List.getElem_of_mem hc; hci ▸ h i hi (Nat.zero_le _),
      fun h i hi _ => h _ (List.getElem_mem hi)⟩
  · rw [List.mem_cons, spineNode_mem_visOf]
    simp [spineNode, chooserNode, Nat.pair_eq_pair, hz, hj, hk]
  · simp only [List.mem_cons, not_or]
    exact ⟨by simp [chooserNode, Nat.pair_eq_pair]; omega, chooserNode_notMem_visOf⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨by simp [chooserNode, chooserStepNode, Nat.pair_eq_pair], chooserStepNode_notMem_visOf⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨by simp [chooserNode, clauseNode, Nat.pair_eq_pair], clauseNode_notMem_visOf⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨by simp [chooserNode, clauseStepNode, Nat.pair_eq_pair], clauseStepNode_notMem_visOf⟩

/-- From the first node of a spine of the diamond after the chosen values `z`, the player to move
loses exactly when the other player, to move on the next top, loses: the spine and the pad, for
odd diamonds, take an odd number of moves in all. -/
private theorem not_geographyWins_spineNode_zero {z : List Bool} {b : Bool}
    (hj : z.length < xs.length) :
    ¬(restrictedGraph second xs ψ).GeographyWins (spineNode z.length b 0 :: visOf second ψ z)
        (spineNode z.length b 0) ↔
      ¬(restrictedGraph second xs ψ).GeographyWins (visOf second ψ (z ++ [b]))
        (topNode (z.length + 1)) := by
  have hb : bottomNode z.length ∉ spineNode z.length b 0 :: visOf second ψ z := by
    rw [List.mem_cons, bottomNode_mem_visOf]
    simp [bottomNode, spineNode, Nat.pair_eq_pair]
  have htop : topNode (z.length + 1) ∉ bottomNode z.length ::
      (List.range' 1 (spineLen ψ z.length)).map (spineNode z.length b) ++
        spineNode z.length b 0 :: visOf second ψ z := by
    simp only [List.mem_cons, List.mem_append, topNode_mem_visOf]
    simp [topNode, bottomNode, spineNode, Nat.pair_eq_pair]
  rw [geographyWins_spineNode hj (spineLen ψ z.length) 0 _ (Nat.zero_add _) fun i hi _ h => by
    rcases List.mem_cons.1 h with h | h
    · simp [spineNode, Nat.pair_eq_pair] at h
      omega
    · simp [spineNode_mem_visOf] at h]
  rcases Nat.mod_two_eq_zero_or_one z.length with he | ho
  · have hK : Even (spineLen ψ z.length) := by simp [spineLen, he]
    rw [geographyWins_of_forced (w' := topNode (z.length + 1)) fun w => by
        rw [mk_bottomNode_mem_restrictedArcs_iff hj]; simp [he],
      Graph.geographyWins_congr (vis' := visOf second ψ (z ++ [b])) fun u => by
        simp only [mem_visOf_append, List.mem_cons, List.mem_append, mem_map_spineNode_range,
          List.filter_cons, he, List.filter_nil]
        simp only [Nat.zero_ne_one, beq_iff_eq, ite_false, List.map_nil, List.not_mem_nil,
          false_or]
        tauto]
    simp only [hK, hb, htop, not_false_eq_true, true_and, true_iff, not_not]
  · have hK : ¬Even (spineLen ψ z.length) := by simp [spineLen, ho]
    have hpad : padNode z.length ∉ bottomNode z.length ::
        (List.range' 1 (spineLen ψ z.length)).map (spineNode z.length b) ++
          spineNode z.length b 0 :: visOf second ψ z := by
      simp only [List.mem_cons, List.mem_append, padNode_mem_visOf]
      simp [padNode, bottomNode, spineNode, Nat.pair_eq_pair]
    rw [geographyWins_of_forced (w' := padNode z.length) fun w => by
        rw [mk_bottomNode_mem_restrictedArcs_iff hj]; simp [ho],
      geographyWins_of_forced (w' := topNode (z.length + 1))
        fun w => mk_padNode_mem_restrictedArcs_iff hj ho,
      Graph.geographyWins_congr (vis' := visOf second ψ (z ++ [b])) fun u => by
        simp only [mem_visOf_append, List.mem_cons, List.mem_append, mem_map_spineNode_range,
          List.filter_cons, ho, List.filter_nil]
        simp only [beq_self_eq_true, ite_true, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        tauto]
    have htop' : topNode (z.length + 1) ∉ padNode z.length :: (bottomNode z.length ::
        (List.range' 1 (spineLen ψ z.length)).map (spineNode z.length b) ++
          spineNode z.length b 0 :: visOf second ψ z) := by
      simp only [List.mem_cons, List.mem_append, topNode_mem_visOf]
      simp [topNode, padNode, bottomNode, spineNode, Nat.pair_eq_pair]
    simp only [hK, hb, hpad, htop', not_false_eq_true, true_and, false_iff, not_not]

/-- **Crossing a diamond**: from its top, the player to move wins exactly when some value leaves
the other player to move on the top of the next diamond in a losing position. -/
theorem geographyWins_topNode_lt {z : List Bool} (hj : z.length < xs.length) :
    (restrictedGraph second xs ψ).GeographyWins (visOf second ψ z) (topNode z.length) ↔
      ∃ b, ¬(restrictedGraph second xs ψ).GeographyWins (visOf second ψ (z ++ [b]))
        (topNode (z.length + 1)) := by
  rw [geographyWins_restrictedGraph_iff]
  simp only [mk_topNode_mem_restrictedArcs_iff, hj, hj.ne, true_and, false_and, or_false]
  exact ⟨fun ⟨_, ⟨b, rfl⟩, _, h⟩ => ⟨b, not_geographyWins_spineNode_zero hj |>.1 h⟩,
    fun ⟨b, h⟩ => ⟨_, ⟨b, rfl⟩, by simp [spineNode_mem_visOf],
      not_geographyWins_spineNode_zero hj |>.2 h⟩⟩

/-- **The game from the top of diamond `j`**, after the values `z` have been chosen: the player to
move, the first player when `j` is even, wins exactly when the quantifiers over the remaining `k`
variables, starting with `∃` when `j` is even, hold. -/
private theorem geographyWins_topNode (heven : Even xs.length)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    ∀ (k : ℕ) (z : List Bool), z.length + k = xs.length →
      ((restrictedGraph second xs ψ).GeographyWins (visOf second ψ z) (topNode z.length) ↔
        ((z.length % 2 == 0) = true ↔ Alternation (z.length % 2 == 0) (List.replicate k 1)
          fun z' => ψ.eval (fun x => (z ++ z').getD (lastIdx xs x) false) = true))
  | 0, z, hz => by
    have hz' : z.length = xs.length := by omega
    simpa [hz', Nat.even_iff.1 heven] using
      geographyWins_topNode_length (second := second) hz' hvars
  | k + 1, z, hz => by
    have ih (b : Bool) := geographyWins_topNode heven hvars k (z ++ [b])
      (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at ih
    rw [geographyWins_topNode_lt (by omega), List.replicate_succ]
    rcases Nat.mod_two_eq_zero_or_one z.length with h | h <;>
      simp only [Nat.add_mod, h, Nat.reduceAdd, Nat.reduceMod, Nat.reduceBEq, beq_self_eq_true,
        Bool.false_eq_true, true_iff, false_iff, alternation_true_one_cons,
        alternation_false_one_cons, ih, not_forall, not_not]

/-- **The game on the restricted graph of a formula**: the first player wins exactly when the
existential player wins the game of the formula if the lead-in has two nodes (`second = false`),
and exactly when the universal player wins it if the lead-in has one node (`second = true`). -/
theorem geographyWins_restrictedGraph (heven : Even xs.length)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    (restrictedGraph second xs ψ).GeographyWins [leadNode 0] (leadNode 0) ↔
      (Alternation true (List.replicate xs.length 1)
        (fun z => ψ.eval (fun x => z.getD (lastIdx xs x) false) = true) ↔ second = false) := by
  have h := geographyWins_topNode (second := second) heven hvars xs.length [] (by simp)
  simp only [List.length_nil, Nat.zero_mod, beq_self_eq_true, true_iff, List.nil_append] at h
  have hne : topNode 0 ≠ leadNode 0 ∧ topNode 0 ≠ leadNode 1 ∧ leadNode 1 ≠ leadNode 0 := by
    simp [topNode, leadNode, Nat.pair_eq_pair]
  cases second
  · rw [geographyWins_of_forced (w' := leadNode 1) fun w => by
        rw [mk_leadNode_zero_mem_restrictedArcs_iff]; rfl,
      geographyWins_of_forced (w' := topNode 0) fun w => mk_leadNode_one_mem_restrictedArcs_iff,
      Graph.geographyWins_congr (vis' := visOf false ψ []) fun u => by simp [visOf]; tauto, h]
    simp [hne]
  · rw [geographyWins_of_forced (w' := topNode 0) fun w => by
        rw [mk_leadNode_zero_mem_restrictedArcs_iff]; rfl,
      Graph.geographyWins_congr (vis' := visOf true ψ []) fun u => by simp [visOf]; tauto, h]
    simp [hne]

end Game

/-! ### The reduction -/

open GeneralizedGeographyInstance

/-- A fixed restricted instance won by the first player exactly when not `second`. -/
def trueInstance (second : Bool) : GeneralizedGeographyInstance :=
  if second then secondWinsInstance else firstWinsInstance

/-- A fixed restricted instance won by the first player exactly when `second`. -/
def falseInstance (second : Bool) : GeneralizedGeographyInstance := trueInstance !second

/-- **The reduction from `TQBFCNF`**: the restricted instance of a closed formula with a clause and
no empty clause; otherwise a fixed restricted instance, won by the player who should win. The first
player should win exactly when the formula is true, or false if `second`. -/
def reduce (second : Bool) (x : PrenexCNF) : GeneralizedGeographyInstance :=
  if x.matrix.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.rounds)) then
    if x.matrix.isEmpty then trueInstance second
    else if x.matrix.all fun c => !c.isEmpty then
      restrictedInstance second (QBF.roundVars x.rounds) x.matrix
    else falseInstance second
  else falseInstance second

private theorem trueInstance_mem (second : Bool) :
    (trueInstance second ∈ GeneralizedGeography ↔ second = false) ∧
      (trueInstance second).IsRestricted := by
  cases second
  · exact ⟨iff_of_true firstWinsInstance_mem.1 rfl, firstWinsInstance_mem.2⟩
  · exact ⟨iff_of_false secondWinsInstance_mem.1 Bool.true_eq_false.mp, secondWinsInstance_mem.2⟩

private theorem falseInstance_mem (second : Bool) :
    (falseInstance second ∈ GeneralizedGeography ↔ ¬second = false) ∧
      (falseInstance second).IsRestricted := by
  simpa [falseInstance] using trueInstance_mem !second

/-- An alternation of a constant holds exactly when the constant does. -/
private theorem alternation_const {p : Prop} :
    ∀ (q : Bool) (ns : List ℕ), Alternation q ns (fun _ => p) ↔ p
  | _, [] => alternation_nil
  | true, n :: ns => by
    rw [alternation_true_cons]
    exact ⟨fun ⟨_, _, h⟩ => (alternation_const false ns).1 h,
      fun h => ⟨List.replicate n false, List.length_replicate .., (alternation_const false ns).2 h⟩⟩
  | false, n :: ns => by
    rw [alternation_false_cons]
    exact ⟨fun h => (alternation_const true ns).1 (h _ (List.length_replicate (a := false) ..)),
      fun h _ _ => (alternation_const true ns).2 h⟩

/-- **The reduction is correct**: it gives a restricted instance, won by the first player exactly
when the formula is a true closed formula, or not one if `second`. -/
theorem reduce_mem_iff (second : Bool) (x : PrenexCNF) :
    (reduce second x ∈ GeneralizedGeography ↔ (x ∈ TQBFCNF ↔ second = false)) ∧
      (reduce second x).IsRestricted := by
  obtain ⟨ps, ψ⟩ := x
  rw [mk_mem_TQBFCNF_iff_alternation]
  dsimp only [reduce]
  split_ifs with hall hnil hne
  · rw [List.isEmpty_iff] at hnil
    subst hnil
    simpa [alternation_const, CNF.eval] using trueInstance_mem second
  · simp only [List.all_eq_true, decide_eq_true_eq] at hall
    simp only [List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
    have heven : Even (QBF.roundVars ps).length :=
      ⟨ps.length, (QBF.length_roundVars ps).trans (two_mul _)⟩
    refine ⟨?_, isRestricted_restrictedInstance heven (List.isEmpty_eq_false_iff.1
      (Bool.eq_false_iff.2 hnil)) hne hall⟩
    rw [mem_GeneralizedGeography]
    refine (geographyWins_restrictedGraph (second := second) heven hall).trans ?_
    rw [QBF.length_roundVars, and_iff_right hall]
  · simp only [List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_forall,
      not_not] at hne
    obtain ⟨c, hc, hce⟩ := hne
    have hf : ∀ σ : ℕ → Bool, ψ.eval σ ≠ true := fun σ h => by
      rw [CNF.eval_eq_true_iff] at h
      have h := h c hc
      rw [hce, Clause.eval_eq_true_iff] at h
      simp at h
    rw [alternation_congr (q := true) fun z => iff_false_intro (hf _), alternation_const]
    simpa using falseInstance_mem second
  · simp only [List.all_eq_true, decide_eq_true_eq] at hall
    simp only [hall, false_and]
    simpa using falseInstance_mem second

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_numOcc {ψ : γ → CNF ℕ}
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => numOcc (ψ x)) encIn encUnary := by
  polytime [numOcc]

attribute [local fun_prop] computableInPolyTime_numOcc

private theorem computableInPolyTime_occ {ψ : γ → CNF ℕ} {i r : γ → ℕ}
    (hψ : ComputableInPolyTime ψ encIn encCNF) (hi : ComputableInPolyTime i encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => occ (ψ x) (i x) (r x)) encIn encUnary := by
  polytime [occ]

attribute [local fun_prop] computableInPolyTime_occ

private theorem computableInPolyTime_spineLen {ψ : γ → CNF ℕ} {j : γ → ℕ}
    (hψ : ComputableInPolyTime ψ encIn encCNF) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => spineLen (ψ x) (j x)) encIn encUnary := by
  polytime [spineLen]

attribute [local fun_prop] computableInPolyTime_spineLen

private theorem computableInPolyTime_restrictedArcs {second : γ → Bool} {xs : γ → List ℕ}
    {ψ : γ → CNF ℕ} (hs : ComputableInPolyTime second encIn encBool)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => restrictedArcs (second x) (xs x) (ψ x)) encIn
      (encList (encProd encNat encNat)) := by
  polytime [restrictedArcs, leadArcs, diamondArcs, spineArcs, chooserArcs, clauseArcs, litNode,
    leadNode, topNode, spineNode, bottomNode, padNode, chooserNode, chooserStepNode, clauseNode,
    clauseStepNode]

attribute [local fun_prop] computableInPolyTime_restrictedArcs

/-- **The reduction is polynomial-time.** -/
theorem computableInPolyTime_reduce (second : Bool) :
    ComputableInPolyTime (reduce second) encPrenexCNF encGeneralizedGeography := by
  unfold reduce falseInstance trueInstance restrictedInstance restrictedGraph QBF.roundVars
  simp only [List.decide_mem_eq_any]
  polytime

end PolyTime

end RestrictedGeography

open RestrictedGeography GeneralizedGeographyInstance Turing.MultiTapeTM

/-- The reduction for the first player is correct. -/
theorem RestrictedGeography.reduce_false_mem_RestrictedGeography_iff (x : PrenexCNF) :
    reduce false x ∈ RestrictedGeography ↔ x ∈ TQBFCNF := by
  simp [RestrictedGeography, reduce_mem_iff]

/-- The reduction for the second player is correct. -/
theorem RestrictedGeography.reduce_true_mem_RestrictedGeographySecond_iff (x : PrenexCNF) :
    reduce true x ∈ RestrictedGeographySecond ↔ x ∈ TQBFCNF := by
  simp [RestrictedGeographySecond, reduce_mem_iff]

/-- **`TQBFCNF` reduces to Restricted Generalized Geography**; compare
[LichtensteinSipser1980], Corollary, p. 396, which also has planarity. -/
theorem polyTimeReducible_TQBFCNF_RestrictedGeography :
    PolyTimeReducible encPrenexCNF encGeneralizedGeography TQBFCNF RestrictedGeography :=
  ⟨reduce false, computableInPolyTime_reduce false, fun x =>
    (reduce_false_mem_RestrictedGeography_iff x).symm⟩

/-- **`TQBFCNF` reduces to Restricted Generalized Geography, second player**; compare
[Galliot2025], Theorem 2.6, which also has girth at least 6. -/
theorem polyTimeReducible_TQBFCNF_RestrictedGeographySecond :
    PolyTimeReducible encPrenexCNF encGeneralizedGeography TQBFCNF RestrictedGeographySecond :=
  ⟨reduce true, computableInPolyTime_reduce true, fun x =>
    (reduce_true_mem_RestrictedGeographySecond_iff x).symm⟩

/-- **Restricted Generalized Geography is `PSPACE`-hard**: on bipartite graphs where the start has
no arc in and one arc out, and every other vertex has (in, out) degrees `(1, 1)`, `(2, 1)` or
`(1, 2)`. An independent formulation; compare [LichtensteinSipser1980], Corollary, p. 396, which
also has planarity. -/
theorem RestrictedGeography_pspaceHard :
    PSPACEHard encGeneralizedGeography RestrictedGeography :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_RestrictedGeography

/-- **Restricted Generalized Geography is `PSPACE`-hard for the second player**, who places the
token. An independent formulation; compare [Galliot2025], Theorem 2.6, whose conditions (a), (c)
and (d) are the restrictions, and which also has (b), girth at least 6, and states
`PSPACE`-completeness. -/
theorem RestrictedGeographySecond_pspaceHard :
    PSPACEHard encGeneralizedGeography RestrictedGeographySecond :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_RestrictedGeographySecond

end Cslib.Complexity
