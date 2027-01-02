/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gate
public import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder

/-!
# Score comparison paths for weighted local Max-Cut

Each path in Figure 6 of Elsässer and Tscheuschner (arXiv:1004.5329v3,
p. 9) has two relays between a score gate and a selector, and an additional
reference edge at the gate. The reference is false for an ordinary score
gate and true for its complement.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The score, selector, reference, and two relay ports of a comparison path. -/
inductive CompareVertex
  | score | nearScore | nearSelector | selector | reference
  deriving DecidableEq

/-- The three links and extra reference edge of one comparison path. -/
def compareEdges (label : CompareVertex → ℕ) (weight : ℕ) : List WeightedEdge :=
  let e (u v : CompareVertex) : WeightedEdge := ⟨label u, label v, weight⟩
  [e .score .nearScore, e .nearScore .nearSelector, e .nearSelector .selector,
    e .score .reference]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The score path can be emitted from its binary labels and weight. -/
theorem compareEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {label : α → CompareVertex → ℕ} {weight : α → ℕ}
    (hl : ∀ v, ComputableInPolyTime (fun x => label x v) enc encNat)
    (hw : ComputableInPolyTime weight enc encNat) :
    ComputableInPolyTime (fun x => compareEdges (label x) (weight x))
      enc (encList encWeightedEdge) := by
  have e (u v : CompareVertex) := encWeightedEdge_mk_polyTime (hl u) (hl v) hw
  exact (e .score .nearScore).cons' ((e .nearScore .nearSelector).cons'
    ((e .nearSelector .selector).cons' ((e .score .reference).cons' (const []))))

/-- Every endpoint of a comparison path is one of its supplied ports. -/
theorem exists_label_of_mem_compareEndpoints {label : CompareVertex → ℕ} {w v : ℕ}
    (hv : v ∈ endpoints (compareEdges label w)) : ∃ a, label a = v := by
  change v ∈ ([.score, .nearScore, .nearScore, .nearSelector, .nearSelector, .selector,
    .score, .reference] : List CompareVertex).map label at hv
  obtain ⟨a, _, he⟩ := List.mem_map.mp hv
  exact ⟨a, he⟩

/-- Only the link from the near-selector relay contributes at the selector. -/
theorem compareEdges_selector_gain (label : CompareVertex ↪ ℕ) (side : ℕ → Bool)
    (weight : ℕ) :
    vertexGain (compareEdges label weight) side (label .selector) =
      vote (side (label .selector)) (side (label .nearSelector)) weight := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  simp [compareEdges, edgeVote, label.injective.eq_iff]

/-- If the score matches the bias at the second relay, or the selector has the
opposite color, the relay colors are forced. The selector then sees the bias
color. In reset, the two votes at the score gate cancel when that bias color
is the reference color. -/
theorem compareEdges_spec (label : CompareVertex ↪ ℕ) (side : ℕ → Bool)
    (weight : ℕ) (pref : Bool)
    (hl : StableWithBias (vertexGain (compareEdges label weight) side (label .nearScore))
      (side (label .nearScore)) (!pref))
    (hr : StableWithBias (vertexGain (compareEdges label weight) side (label .nearSelector))
      (side (label .nearSelector)) pref)
    (halign : side (label .score) = pref ∨ side (label .selector) = !pref) :
    side (label .nearScore) = !pref ∧ side (label .nearSelector) = pref ∧
    vertexGain (compareEdges label weight) side (label .selector) =
      vote (side (label .selector)) pref weight ∧
    (side (label .reference) = pref →
      vertexGain (compareEdges label weight) side (label .score) = 0) := by
  have gain (v : CompareVertex) :
      vertexGain (compareEdges label weight) side (label v) =
        ((compareEdges label weight).map (edgeVote side (label v))).sum := by
    unfold vertexGain
    rw [cutWeight_flip_sub_eq_edgeVotes]
  have gl : vertexGain (compareEdges label weight) side (label .nearScore) =
      vote (side (label .nearScore)) (side (label .score)) weight +
      vote (side (label .nearScore)) (side (label .nearSelector)) weight := by
    rw [gain]
    simp [compareEdges, edgeVote, label.injective.eq_iff]
  have gr : vertexGain (compareEdges label weight) side (label .nearSelector) =
      vote (side (label .nearSelector)) (side (label .nearScore)) weight +
      vote (side (label .nearSelector)) (side (label .selector)) weight := by
    rw [gain]
    simp [compareEdges, edgeVote, label.injective.eq_iff]
  rw [gl] at hl
  rw [gr] at hr
  have hpath : side (label .score) ≠ !pref ∨ side (label .selector) ≠ !(!pref) := by
    rcases halign with hs | hd
    · left
      rw [hs]
      cases pref <;> decide
    · right
      rw [hd]
      cases pref <;> decide
  obtain ⟨hl', hr'⟩ := stableWithBias_pathColors (!pref) (side (label .score))
    (side (label .selector)) (side (label .nearScore)) (side (label .nearSelector))
    (Int.natCast_nonneg _) hpath hl (by simpa only [Bool.not_not] using hr)
  rw [Bool.not_not] at hr'
  refine ⟨hl', hr', ?_, ?_⟩
  · rw [compareEdges_selector_gain, hr']
  · intro href
    rw [gain]
    cases hs : side (label .score) <;> cases pref <;>
      simp [compareEdges, edgeVote, label.injective.eq_iff, hl', href, hs, vote]

/-- The score-link gain for a false selector, in most-significant-bit-first
order. The last score bit has weight `4`, leaving room for the tie votes. -/
def scoreVotes : List Bool → ℤ
  | [] => 0
  | b :: bs => vote false b (4 ^ (bs.length + 1)) + scoreVotes bs

/-- A reversed list of low-to-high relay colors gives the same vote sum
as assigning weight `4^(i+1)` directly at each low-to-high index `i`. -/
theorem scoreVotes_reverse_range (color : ℕ → Bool) (n : ℕ) :
    scoreVotes ((List.range n).map color).reverse =
      ((List.range n).map fun i => vote false (color i) (4 ^ (i + 1))).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, scoreVotes, List.length_reverse,
      List.length_map, List.length_range, List.sum_append, List.sum_singleton, ih]
    exact add_comm _ _

/-- Complementing every score bit negates its comparator gain. -/
theorem scoreVotes_map_not (word : List Bool) :
    scoreVotes (word.map Bool.not) = -scoreVotes word := by
  induction word with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [scoreVotes, vote, ih] <;> omega

private theorem scoreVotes_mod_four (word : List Bool) : scoreVotes word % 4 = 0 := by
  induction word with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [scoreVotes, vote, Bool.false_eq_true, ↓reduceIte, pow_succ] <;>
      omega

private theorem scoreVotes_bounds (word : List Bool) :
    -(2 * 4 ^ word.length - 2) ≤ scoreVotes word ∧
      scoreVotes word ≤ 2 * 4 ^ word.length - 2 := by
  induction word with
  | nil => decide
  | cons b bs ih =>
    cases b <;>
      simp only [scoreVotes, vote, List.length_cons, Bool.false_eq_true, ↓reduceIte] <;>
      rw [pow_succ] <;> omega

/-- A false selector with ordinary score links from `x`, complementary
score links from `y`, and two unit tie votes favoring false has negative gain
exactly when `x` wins the binary comparison (including ties). -/
theorem scoreVotes_sub_tie_neg_iff {x y : List Bool} (hlen : x.length = y.length) :
    scoreVotes x - scoreVotes y - 2 < 0 ↔
      BitString.binaryValue y ≤ BitString.binaryValue x := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    decide
  | cons b x ih =>
    cases y with
    | nil => simp at hlen
    | cons c y =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hi := ih hlen
      have hx := scoreVotes_bounds x
      have hy := scoreVotes_bounds y
      have bx := BitString.binaryValue_lt_two_pow x
      have by' := BitString.binaryValue_lt_two_pow y
      have hp : 0 < (4 : ℤ) ^ y.length := by positivity
      rw [hlen] at hx bx
      cases b <;> cases c <;>
        simp only [scoreVotes, BitString.binaryValue_cons, hlen, Bool.toNat_false,
          Bool.toNat_true, zero_mul, one_mul, zero_add, vote, Bool.false_eq_true,
          ↓reduceIte, pow_succ] <;> omega

/-- An ordinary score strictly below the opposing score gives strict positive
gain, even after the tie vote in its favor. -/
theorem scoreVotes_sub_tie_pos_iff {x y : List Bool} (hlen : x.length = y.length) :
    0 < scoreVotes x - scoreVotes y - 2 ↔
      BitString.binaryValue x < BitString.binaryValue y := by
  have hn := scoreVotes_sub_tie_neg_iff hlen
  have hx := scoreVotes_mod_four x
  have hy := scoreVotes_mod_four y
  omega

end Cslib.Complexity.MaxCut
