/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Local
import CslibFrontier.Computability.Complexity.Problems.MaxCut.Reference
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Positive weighted not-all-equal clauses to local Max-Cut

The source problem asks for an assignment whose weight of satisfied clauses cannot be increased
by flipping one variable. Clauses have two or three positive literals, with labels `0` and `1`
reserved for the fixed constants. A binary clause gives one edge of twice the clause weight; a
ternary clause gives a triangle. Repeated labels are allowed, so the construction uses both
parallel edges and loops. A heavier reference edge forces the constants onto opposite sides.

## Main definitions

* `Cslib.Complexity.PositiveNAE.LocalMaxNAE`: local optimality under one variable flip.
* `Cslib.Complexity.PositiveNAE.toMaxCut`, `Cslib.Complexity.PositiveNAE.decodeCut`: the weighted
  edge-list map and the decoder relative to the false reference.

## Main results

* `Cslib.Complexity.PositiveNAE.localMaxNAE_searchReducible_localMaxCut`: the uniform
  polynomial-time search reduction, correct for every target solution.

## References

* [Fabrikant, Papadimitriou, and Talwar, *The Complexity of Pure Nash Equilibria*]
  [FabrikantPapadimitriouTalwar2004], Appendix A, Figure 2 (p. 611), for the positive
  binary/ternary syntax with constants. The reduction here is an independent formalization in
  the natural-weight edge-list model, not a claim about the preceding CircuitFlip reduction.
-/

public section

namespace Cslib.Complexity.PositiveNAE

open MaxCut
open Turing.MultiTapeTM ComputableInPolyTime

/-- A weighted positive not-all-equal clause. Labels `0` and `1` stand for the fixed
constants; all other labels are variables. Labels may repeat. -/
structure Clause where
  /-- The first literal's label. -/
  first : ℕ
  /-- The second literal's label. -/
  second : ℕ
  /-- The third literal's label, absent in a binary clause. -/
  third : Option ℕ
  /-- Weight earned when not all literals have the same value. -/
  weight : ℕ

/-- The clause fields are framed in order: two binary labels, a tagged optional binary
label, and the binary weight. -/
enc_structure encClause : Clause where
  first : encNat, second : encNat, third : (encSilentOption encNat), weight : encNat

attribute [local fun_prop] encClause_first_polyTime encClause_second_polyTime
  encClause_third_polyTime encClause_weight_polyTime

/-- Framed list of positive clauses with binary labels and weights. -/
abbrev encClauses : List Clause ↪ List Bool := encList encClause

/-- The positive literal occurrences, in the order of their fields. -/
private def Clause.labels (c : Clause) : List ℕ :=
  c.third.elim [c.first, c.second] fun v => [c.first, c.second, v]

/-- All literal occurrences, without deduplication or a range over their numeric labels. -/
def occurrences (C : List Clause) : List ℕ :=
  C.flatMap Clause.labels

/-- Read a variable at its first occurrence. Missing bits default to false, and the
constant labels ignore their bit positions. -/
@[expose] def assignment (C : List Clause) (u : List Bool) (v : ℕ) : Bool :=
  if v = 0 then false else if v = 1 then true else u.getD ((occurrences C).idxOf v) false

/-- A positive clause is satisfied when some literal differs from the first literal. -/
private def Clause.satisfied (c : Clause) (side : ℕ → Bool) : Bool :=
  (side c.first != side c.second) || c.third.elim false (fun v => side c.first != side v)

/-- Sum the weights of the satisfied clauses, counting every clause occurrence. -/
def score (C : List Clause) (side : ℕ → Bool) : ℕ :=
  (C.map fun c => if c.satisfied side then c.weight else 0).sum

/-- A word with one bit per literal occurrence is a solution if flipping any occurring
variable (not either constant) does not increase the weighted score. -/
@[expose] def LocalMaxNAE (C : List Clause) (u : List Bool) : Prop :=
  u.length = (occurrences C).length ∧
    ∀ v ∈ occurrences C, 2 ≤ v →
      score C (Function.update (assignment C u) v (!(assignment C u v))) ≤
        score C (assignment C u)

private def clauseEdges (c : Clause) : List WeightedEdge :=
  c.third.elim [⟨c.first, c.second, c.weight + c.weight⟩] fun v =>
    [⟨c.first, c.second, c.weight⟩, ⟨c.second, v, c.weight⟩, ⟨v, c.first, c.weight⟩]

private def ordinaryEdges (C : List Clause) : List WeightedEdge :=
  C.flatMap clauseEdges

private def anchor (C : List Clause) : WeightedEdge :=
  ⟨0, 1, ((ordinaryEdges C).map WeightedEdge.weight).sum + 1⟩

/-- Build the clause edges and prepend a reference edge heavier than all ordinary edges
combined. No new label is needed, because the two constant labels are reserved. -/
def toMaxCut (C : List Clause) : List WeightedEdge :=
  anchor C :: ordinaryEdges C

private def relative (side : ℕ → Bool) (v : ℕ) : Bool :=
  side v != side 0

/-- Read each source occurrence's cut side relative to the side of the false constant. -/
def decodeCut (C : List Clause) (u : List Bool) : List Bool :=
  (occurrences C).map (relative (cutSide (toMaxCut C) u))

private theorem relative_bne (side : ℕ → Bool) (x y : ℕ) :
    (relative side x != relative side y) = (side x != side y) := by
  unfold relative
  cases side x <;> cases side y <;> cases side 0 <;> rfl

private theorem relative_flip (side : ℕ → Bool) {v : ℕ} (hv : v ≠ 0) :
    relative (Function.update side v (!side v)) =
      Function.update (relative side) v (!(relative side v)) := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [relative, Function.update_self, Function.update_of_ne hv.symm]
    cases side v <;> cases side 0 <;> rfl
  · simp only [relative, Function.update_of_ne hw, Function.update_of_ne hv.symm]

private theorem labels_subset_endpoints (c : Clause) :
    ∀ v ∈ c.labels, v ∈ endpoints (clauseEdges c) := by
  cases h : c.third <;>
    simp [Clause.labels, clauseEdges, endpoints, h]

private theorem mem_endpoints_of_mem_occurrences {C : List Clause} {v : ℕ}
    (hv : v ∈ occurrences C) : v ∈ endpoints (toMaxCut C) := by
  obtain ⟨c, hc, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp (labels_subset_endpoints c v hv)
  exact List.mem_flatMap.mpr
    ⟨e, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, he⟩), hv⟩

private theorem score_congr {C : List Clause} {side side' : ℕ → Bool}
    (h : ∀ v ∈ occurrences C, side v = side' v) : score C side = score C side' := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro c hc
  have hlabel v hv := h v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
  cases ht : c.third <;>
    simp_all [Clause.satisfied, Clause.labels]

private theorem cutWeight_clauseEdges (c : Clause) (side : ℕ → Bool) :
    cutWeight (clauseEdges c) side = 2 * (if c.satisfied (relative side) then c.weight else 0) := by
  cases hc : c.third with
  | none =>
    cases h₁ : side c.first <;> cases h₂ : side c.second <;>
      simp [clauseEdges, hc, Clause.satisfied, relative_bne, cutWeight, crosses, h₁, h₂] <;> omega
  | some v =>
    cases h₁ : side c.first <;> cases h₂ : side c.second <;> cases h₃ : side v <;>
      simp [clauseEdges, hc, Clause.satisfied, relative_bne, cutWeight, crosses, h₁, h₂, h₃] <;>
      omega

private theorem cutWeight_ordinaryEdges (C : List Clause) (side : ℕ → Bool) :
    cutWeight (ordinaryEdges C) side = 2 * score C (relative side) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    change cutWeight (clauseEdges c ++ ordinaryEdges C) side =
      2 * ((if c.satisfied (relative side) then c.weight else 0) + score C (relative side))
    rw [cutWeight_append, cutWeight_clauseEdges, ih, Nat.mul_add]

private theorem cutWeight_toMaxCut (C : List Clause) (side : ℕ → Bool) :
    cutWeight (toMaxCut C) side = cutWeight [anchor C] side + 2 * score C (relative side) := by
  change cutWeight ([anchor C] ++ ordinaryEdges C) side = _
  rw [cutWeight_append, cutWeight_ordinaryEdges]

private theorem anchor_separates {C : List Clause} {u : List Bool}
    (h : LocalMaxCut (toMaxCut C) u) :
    cutSide (toMaxCut C) u 0 ≠ cutSide (toMaxCut C) u 1 := by
  refine side_ne_of_heavy_edge (E := ordinaryEdges C) (a := 0) (b := 1) (w := (anchor C).weight)
    (by decide) ?_ (h.2 0 ?_)
  · exact Nat.lt_succ_of_le
      ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _)
  · exact List.mem_flatMap.mpr ⟨anchor C, List.mem_cons_self, List.mem_cons_self⟩

private theorem assignment_decode {C : List Clause} {u : List Bool}
    (h : cutSide (toMaxCut C) u 0 ≠ cutSide (toMaxCut C) u 1) {v : ℕ}
    (hv : v ∈ occurrences C) :
    assignment C (decodeCut C u) v = relative (cutSide (toMaxCut C) u) v := by
  by_cases h0 : v = 0
  · subst v
    simp [assignment, relative]
  by_cases h1 : v = 1
  · subst v
    simp [assignment, relative, h.symm]
  simp only [assignment, ite_eq_right h0, ite_eq_right h1, decodeCut, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_idxOf hv, Option.map_some, Option.getD_some]

private theorem cutWeight_flip_gain (C : List Clause) (side : ℕ → Bool) {v : ℕ} (hv : 2 ≤ v) :
    let flipped := Function.update side v (!side v)
    let relativeSide := relative side
    (cutWeight (toMaxCut C) flipped : ℤ) - cutWeight (toMaxCut C) side =
      2 * ((score C (Function.update relativeSide v (!relativeSide v)) : ℤ) -
        score C relativeSide) := by
  dsimp only
  have hv0 : v ≠ 0 := by omega
  have hv1 : v ≠ 1 := by omega
  have href : cutWeight [anchor C] (Function.update side v (!side v)) =
      cutWeight [anchor C] side := by
    apply cutWeight_congr
    intro w hw
    change w ∈ [0, 1] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Function.update_of_ne hv0.symm _ _
    · exact Function.update_of_ne hv1.symm _ _
  rw [cutWeight_toMaxCut, cutWeight_toMaxCut, href, relative_flip side hv0]
  omega

private theorem localMaxNAE_decodeCut_of_no_improvement {C : List Clause} {u : List Bool}
    (href : cutSide (toMaxCut C) u 0 ≠ cutSide (toMaxCut C) u 1)
    (hflip : let s := cutSide (toMaxCut C) u
      ∀ v ∈ occurrences C, 2 ≤ v →
        cutWeight (toMaxCut C) (Function.update s v (!s v)) ≤ cutWeight (toMaxCut C) s) :
    LocalMaxNAE C (decodeCut C u) := by
  let s := cutSide (toMaxCut C) u
  let t := assignment C (decodeCut C u)
  have ht : ∀ v ∈ occurrences C, t v = relative s v := fun _ => assignment_decode href
  refine ⟨List.length_map _, fun v hv hvar => ?_⟩
  change score C (Function.update t v (!t v)) ≤ score C t
  have hafter : score C (Function.update t v (!t v)) =
      score C (Function.update (relative s) v (!(relative s v))) := by
    apply score_congr
    intro w hw
    by_cases h : w = v
    · subst w
      simp only [Function.update_self, ht v hv]
    · simp only [Function.update_of_ne h, ht w hw]
  have hcut : cutWeight (toMaxCut C) (Function.update s v (!s v)) ≤ cutWeight (toMaxCut C) s :=
    hflip v hv hvar
  have hgain := cutWeight_flip_gain C s hvar
  rw [hafter, score_congr ht]
  omega

/-- Decoding any one-flip optimum of the constructed cut gives a one-variable local
optimum of the positive NAE instance. The target relation ensures that the references
separate and supplies the flip inequalities for the occurring variables. -/
theorem localMaxNAE_decodeCut {C : List Clause} {u : List Bool}
    (h : LocalMaxCut (toMaxCut C) u) : LocalMaxNAE C (decodeCut C u) :=
  localMaxNAE_decodeCut_of_no_improvement (anchor_separates h) fun v hv _ =>
    h.2 v (mem_endpoints_of_mem_occurrences hv)

@[local fun_prop]
private theorem labels_polyTime :
    ComputableInPolyTime Clause.labels encClause (encList encNat) := by
  polytime [Clause.labels]

@[local fun_prop]
private theorem clauseEdges_polyTime :
    ComputableInPolyTime clauseEdges encClause encWeightedEdges := by
  polytime [clauseEdges]

@[local fun_prop]
private theorem occurrences_polyTime :
    ComputableInPolyTime occurrences encClauses (encList encNat) := by
  polytime [occurrences]

@[local fun_prop]
private theorem toMaxCut_polyTime :
    ComputableInPolyTime toMaxCut encClauses encWeightedEdges := by
  polytime [toMaxCut, anchor, ordinaryEdges]

private abbrev encDecoderInput : List Clause × List Bool ↪ List Bool :=
  encProd encClauses encBits

private theorem decodeCut_polyTime :
    ComputableInPolyTime (Function.uncurry decodeCut) encDecoderInput encBits := by
  unfold Function.uncurry decodeCut
  apply mapToBitsWithInput (list := fun p : List Clause × List Bool => occurrences p.1)
  · polytime
  · polytime [relative, cutSide, endpoints]

/-- Independent formalization: positive weighted binary/ternary NAE local search with
fixed constants reduces in polynomial time to weighted one-flip Max-Cut. -/
theorem localMaxNAE_searchReducible_localMaxCut :
    SearchReducible encClauses encWeightedEdges LocalMaxNAE LocalMaxCut :=
  SearchReducible.of_isTotalSearch (PLS_subset_TFNP localMaxCut_mem_PLS).2
    toMaxCut_polyTime decodeCut_polyTime fun _ _ => localMaxNAE_decodeCut

-- Both clause arities can use only constants; the occurrence bits cannot change their values.
private example :
    let C : List Clause := [⟨0, 1, none, 2⟩, ⟨1, 1, some 0, 4⟩]
    let u := [true, false, false, false, true]
    LocalMaxNAE C u ∧ score C (assignment C u) = 6 := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  intro v hv hvar
  change v ∈ ([0, 1, 1, 1, 0] : List ℕ) at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

-- Later bits can disagree with first occurrences, including at both reference vertices.
private example :
    let C : List Clause := [⟨1000000000, 1000000000, some 1, 7⟩, ⟨0, 1000000000, none, 2⟩]
    let u := [true, false, true, false, false, true, true, false, false, false]
    let decoded := decodeCut C u
    LocalMaxNAE C decoded ∧ decoded = [false, false, true, false, false] ∧
      score C (assignment C decoded) = 7 := by
  dsimp only
  refine ⟨localMaxNAE_decodeCut ⟨by decide, ?_⟩, by decide, by decide⟩
  intro v hv
  have hv' : v = 0 ∨ v = 1 ∨ v = 1000000000 := by
    change v ∈ ([0, 1, 1000000000, 1000000000, 1000000000, 1, 1, 1000000000, 0, 1000000000] :
      List ℕ) at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  rcases hv' with rfl | rfl | rfl <;> decide

end Cslib.Complexity.PositiveNAE
