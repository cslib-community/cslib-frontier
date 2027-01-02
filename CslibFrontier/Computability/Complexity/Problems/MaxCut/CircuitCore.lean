/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Compare
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.GateLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Two-copy gate, monitor, and score tiers

The two copies emit their gate and monitor edges over the same predecessor rows.
A flip at a monitor has no gain from the other copy's edges.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The widths and forward predecessor rows of the fixed-port circuit. -/
structure CircuitCore where
  /-- Number of candidate input bits, not counting the two pinned ports. -/
  inputWidth : ℕ
  /-- Number of score bits, excluding their complements. -/
  scoreWidth : ℕ
  /-- Forward-order predecessor rows for the main circuit. -/
  rows : List (ℕ × ℕ)

/-- The gate and monitor edges of both copies at their shared weight scale. -/
def CircuitCore.gateEdges (c : CircuitCore) : List WeightedEdge :=
  cutGateMonitorEdges false (c.inputWidth + 2) c.rows ++
    cutGateMonitorEdges true (c.inputWidth + 2) c.rows

/-- At a valid slot, the gate-tier gain comes entirely from its own copy. -/
theorem CircuitCore.gateGain_own_copy (c : CircuitCore) (side : ℕ → Bool)
    (copy : Bool) (i slot : ℕ) (hs : slot < 64) :
    let v := gateSlot copy i slot
    vertexGain c.gateEdges side v =
      vertexGain (cutGateMonitorEdges copy (c.inputWidth + 2) c.rows) side v := by
  dsimp only
  rw [gateEdges, vertexGain_append]
  cases copy
  · rw [vertexGain_eq_zero_of_not_mem_endpoints
      (slot_not_mem_cutGateMonitorEdges_other false true _ _ i slot hs (by decide)) side,
      add_zero]
  · rw [vertexGain_eq_zero_of_not_mem_endpoints
      (slot_not_mem_cutGateMonitorEdges_other true false _ _ i slot hs (by decide)) side,
      zero_add]

/-- The two-copy gate tier gives each detector exactly its own block gain. -/
theorem CircuitCore.gateGain_at_detector (c : CircuitCore) (side : ℕ → Bool)
    (g : GateLayout) (hg : g ∈ gateLayouts g.copy (c.inputWidth + 2) c.rows) {i slot : ℕ}
    (hi : (slot = 2 ∧ i = 2 * g.level + 3) ∨
      ((slot = 1 ∨ slot = 2) ∧ i = 2 * g.level + 2)) :
    let v := gateSlot g.copy i slot
    vertexGain c.gateEdges side v = vertexGain (g.armEdges ++ g.chainEdges) side v := by
  dsimp only
  have hs : slot < 64 := by omega
  rw [c.gateGain_own_copy side g.copy i slot hs,
    cutGateMonitorEdges_gain_at_detector g g.copy _ _ side hg hi, ite_eq_left rfl]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Emit both gate and monitor copies from the binary input width and explicit rows. -/
theorem CircuitCore.gateEdges_polyTime {α : Type} {enc : α ↪ List Bool} {c : α → CircuitCore}
    (hn : ComputableInPolyTime (fun x => (c x).inputWidth) enc encNat)
    (hr : ComputableInPolyTime (fun x => (c x).rows) enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => (c x).gateEdges) enc (encList encWeightedEdge) := by
  have hfirst := binary_add' hn (const 2)
  exact (listAppend encWeightedEdge).comp
    ((cutGateMonitorEdges_polyTime false hfirst hr).prod
      (cutGateMonitorEdges_polyTime true hfirst hr))

/-- The wire address of a designated sink, numbered backwards from the
last row by truncated subtraction. This does not check that a gate is present. -/
def CircuitCore.sink (c : CircuitCore) (i : ℕ) : ℕ :=
  c.inputWidth + 2 + c.rows.length - (i + 1)

/-- Ports of a score comparison path. Ordinary score bits feed their own
selector; the complemented bits feed the other selector. -/
def CircuitCore.compareLabel (c : CircuitCore) (copy complement : Bool) (i : ℕ) :
    CompareVertex → ℕ :=
  let adr := c.sink (i + if complement then c.scoreWidth else 0)
  fun
    | .score => cutWire copy adr
    | .nearScore => gateSlot copy adr 29
    | .nearSelector => gateSlot copy adr 30
    | .selector => cutSelector (if complement then !copy else copy)
    | .reference => if complement then 1 else 0

/-- The near-selector relay occupies slot 30 at the corresponding sink. -/
private theorem CircuitCore.compareLabel_nearSelector
    (c : CircuitCore) (copy comp : Bool) (i : ℕ) :
    c.compareLabel copy comp i .nearSelector =
      gateSlot copy (c.sink (i + if comp then c.scoreWidth else 0)) 30 := by
  rfl

/-- Each comparison path uses distinct labels even when its sink address
is outside the intended row range. -/
private theorem CircuitCore.compareLabel_injective
    (c : CircuitCore) (copy complement : Bool) (i : ℕ) :
    Function.Injective (c.compareLabel copy complement i) := by
  have hlow (b : Bool) (j s : ℕ) {a : ℕ} (ha : a < 128) : a ≠ gateSlot b j s :=
    (gateSlot_ne_of_lt b j s ha).symm
  intro u v he
  cases copy <;> cases complement <;> cases u <;> cases v <;>
    first
    | rfl
    | simp (disch := decide) [compareLabel, cutWire_eq_gateSlot, cutSelector_eq,
        gateSlot_eq_iff, gateSlot_ne_of_lt, hlow] at he

private def CircuitCore.scoreBlock (c : CircuitCore) (i : ℕ) : List WeightedEdge :=
  let w := 4 ^ (i + 1)
  compareEdges (c.compareLabel false false i) w ++
    compareEdges (c.compareLabel false true i) w ++
    compareEdges (c.compareLabel true false i) w ++
    compareEdges (c.compareLabel true true i) w

private def scoreTieEdges : List WeightedEdge :=
  [⟨1, cutSelector false, 1⟩, ⟨1, cutSelector false, 1⟩,
    ⟨0, cutSelector true, 1⟩, ⟨0, cutSelector true, 1⟩]

/-- Figure 6 score paths with shared reference vertices, plus the two unit votes per selector
that break ties in favor of the first circuit. The designated addresses are distinct gate
outputs when `2 * c.scoreWidth ≤ c.rows.length`. -/
def CircuitCore.scoreEdges (c : CircuitCore) : List WeightedEdge :=
  (List.range c.scoreWidth).flatMap c.scoreBlock ++ scoreTieEdges

private theorem CircuitCore.comparisonGain_at_selector (c : CircuitCore)
    (side : ℕ → Bool) (copy comp b : Bool) (i : ℕ) :
    vertexGain (compareEdges (c.compareLabel copy comp i) (4 ^ (i + 1)))
      side (cutSelector b) =
      if (if comp then !copy else copy) = b then
        vote (side (cutSelector b)) (side (c.compareLabel copy comp i .nearSelector))
          (4 ^ (i + 1) : ℕ)
      else 0 := by
  by_cases h : (if comp then !copy else copy) = b
  · rw [ite_eq_left h]
    subst b
    exact compareEdges_selector_gain ⟨_, c.compareLabel_injective copy comp i⟩ side _
  · rw [ite_eq_right h]
    apply vertexGain_eq_zero_of_not_mem_endpoints _ side
    intro hm
    obtain ⟨v, hv⟩ := exists_label_of_mem_compareEndpoints hm
    have hb : cutSelector b < 128 := by
      rw [cutSelector_eq]
      cases b <;> decide
    cases v with
    | score =>
      simp only [compareLabel, cutWire_eq_gateSlot] at hv
      exact (Nat.not_lt_of_ge (gateSlot_ge _ _ _)) (hv ▸ hb)
    | nearScore => exact (Nat.not_lt_of_ge (gateSlot_ge _ _ _)) (hv ▸ hb)
    | nearSelector => exact (Nat.not_lt_of_ge (gateSlot_ge _ _ _)) (hv ▸ hb)
    | selector =>
      apply h
      simp only [compareLabel, cutSelector_eq, Nat.add_left_cancel_iff] at hv
      cases copy <;> cases comp <;> cases b <;> first | rfl | cases hv
    | reference => cases comp <;> cases b <;> simp [compareLabel, cutSelector_eq] at hv

/-- A selector receives the ordinary score relays of its own copy, the
complemented score relays of the other copy, and two unit tie votes. -/
private theorem CircuitCore.scoreGain_at_selector
    (c : CircuitCore) (side : ℕ → Bool) (copy : Bool) :
    let v := cutSelector copy
    vertexGain c.scoreEdges side v =
      ((List.range c.scoreWidth).map fun i =>
        vote (side v) (side (c.compareLabel copy false i .nearSelector)) (4 ^ (i + 1) : ℕ) +
        vote (side v) (side (c.compareLabel (!copy) true i .nearSelector)) (4 ^ (i + 1) : ℕ)).sum +
      2 * vote (side v) (side (if copy then 0 else 1)) 1 := by
  dsimp only
  rw [scoreEdges, vertexGain_append, vertexGain_flatMap]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro i _
    cases copy <;>
      simp [scoreBlock, vertexGain_append, comparisonGain_at_selector, add_comm]
  · unfold vertexGain
    rw [cutWeight_flip_sub_eq_edgeVotes]
    cases copy <;> simp [scoreTieEdges, edgeVote, cutSelector_eq] <;> omega

/-- The relay colors of one score family, in most-significant-bit-first order.
These are read from the cut, without assuming the circuit evaluates correctly. -/
def CircuitCore.comparisonWord (c : CircuitCore) (side : ℕ → Bool) (copy comp : Bool) :
    List Bool :=
  ((List.range c.scoreWidth).map fun i => side (c.compareLabel copy comp i .nearSelector)).reverse

/-- A relay word contains one bit for every comparison path in its family. -/
private theorem CircuitCore.comparisonWord_length
    (c : CircuitCore) (side : ℕ → Bool) (copy comp : Bool) :
    (c.comparisonWord side copy comp).length = c.scoreWidth := by
  simp only [comparisonWord, List.length_reverse, List.length_map, List.length_range]

/-- The score tier compares the two relay words incident to each selector.
Flipping the selector's current color reverses all of these votes. -/
private theorem CircuitCore.scoreGain_eq_word_votes
    (c : CircuitCore) (side : ℕ → Bool) (copy : Bool) :
    let v := cutSelector copy
    vertexGain c.scoreEdges side v =
      (if side v then -1 else 1) *
        (scoreVotes (c.comparisonWord side copy false) +
          scoreVotes (c.comparisonWord side (!copy) true) +
          2 * vote false (side (if copy then 0 else 1)) 1) := by
  dsimp only
  rw [c.scoreGain_at_selector]
  let k : ℤ := if side (cutSelector copy) then -1 else 1
  have hv (b : Bool) (w : ℤ) : vote (side (cutSelector copy)) b w = k * vote false b w := by
    cases hs : side (cutSelector copy) <;> cases b <;> simp [vote, k, hs]
  simp only [comparisonWord, scoreVotes_reverse_range, Nat.cast_pow, Nat.cast_ofNat]
  change _ = k * _
  simp only [hv, ← mul_add, List.sum_map_mul_left, List.sum_map_add]
  ring

/-- If the opposite copy's complemented relay word is correct and this selector's
tie reference is oriented, score-tier stability is equivalent to the selector being
false for the larger ordinary word and true for the smaller one. The left copy wins ties. -/
theorem CircuitCore.scoreGain_nonpos_iff_of_complement (c : CircuitCore) (side : ℕ → Bool)
    (copy : Bool) (htie : side (if copy then 0 else 1) = !copy)
    (hcomp : c.comparisonWord side (!copy) true =
      (c.comparisonWord side (!copy) false).map Bool.not) :
    let left := BitString.binaryValue (c.comparisonWord side false false)
    let right := BitString.binaryValue (c.comparisonWord side true false)
    vertexGain c.scoreEdges side (cutSelector copy) ≤ 0 ↔
      side (cutSelector copy) = (copy == decide (right ≤ left)) := by
  dsimp only
  let x := c.comparisonWord side false false
  let y := c.comparisonWord side true false
  let g := scoreVotes x - scoreVotes y - 2
  have hlen : x.length = y.length := by simp only [x, y, comparisonWord_length]
  have he : vertexGain c.scoreEdges side (cutSelector copy) =
      (if side (cutSelector copy) then -1 else 1) * (if copy then -g else g) := by
    rw [c.scoreGain_eq_word_votes]
    cases copy <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htie hcomp <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcomp,
        scoreVotes_map_not, htie, vote, x, y, g] <;> ring
  rw [he]
  change _ ↔ side (cutSelector copy) = (copy == decide (BitString.binaryValue y ≤
    BitString.binaryValue x))
  by_cases h : BitString.binaryValue y ≤ BitString.binaryValue x
  · have hn : g < 0 := (scoreVotes_sub_tie_neg_iff hlen).mpr h
    cases side (cutSelector copy) <;> cases copy <;> simp [h] <;> omega
  · have hp : 0 < g := (scoreVotes_sub_tie_pos_iff hlen).mpr (Nat.lt_of_not_ge h)
    cases side (cutSelector copy) <;> cases copy <;> simp [h] <;> omega

private example :
    let c : CircuitCore := ⟨0, 1, [(0, 1), (0, 1)]⟩
    let side : ℕ → Bool := fun v => decide (v = 1)
    c.comparisonWord side false false = [false] ∧
      c.comparisonWord side true false = [false] ∧
      c.comparisonWord side true true = [false] ∧
      side (cutSelector false) = false ∧
      vertexGain c.scoreEdges side (cutSelector false) = 6 := by
  intro c side
  have hrelay (copy comp : Bool) :
      side (c.compareLabel copy comp 0 .nearSelector) = false := by
    rw [c.compareLabel_nearSelector]
    change decide (_ = 1) = false
    exact decide_eq_false (gateSlot_ne_of_lt _ _ _ (by decide))
  have hword (copy comp : Bool) : c.comparisonWord side copy comp = [false] := by
    change ((List.range 1).map
      (fun i => side (c.compareLabel copy comp i .nearSelector))).reverse = [false]
    simp [hrelay]
  have hselector : side (cutSelector false) = false := by
    rw [cutSelector_eq]
    decide
  refine ⟨hword _ _, hword _ _, hword _ _, hselector, ?_⟩
  rw [c.scoreGain_at_selector]
  have hwidth : c.scoreWidth = 1 := rfl
  have href : side 1 = true := rfl
  norm_num [hwidth, hselector, hrelay, href, vote]

private example :
    let c : CircuitCore := ⟨0, 0, []⟩
    vertexGain c.scoreEdges (fun _ => false) (cutSelector false) = 2 ∧
      vertexGain c.scoreEdges (fun v => decide (v = 0 ∨ v = 1)) (cutSelector true) = -2 := by
  intro c
  have hwidth : c.scoreWidth = 0 := rfl
  constructor <;> rw [c.scoreGain_at_selector] <;>
    norm_num [hwidth, cutSelector_eq, vote]

section

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {c : α → CircuitCore}

private theorem sink_polyTime {i : α → ℕ}
    (hn : ComputableInPolyTime (fun x => (c x).inputWidth) enc encNat)
    (hl : ComputableInPolyTime (fun x => (c x).rows.length) enc encNat)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => (c x).sink (i x)) enc encNat :=
  binary_sub' (binary_add' (binary_add' hn (const 2)) hl) (binary_add' hi (const 1))

private theorem scoreBlock_polyTime {i : α → ℕ}
    (hn : ComputableInPolyTime (fun x => (c x).inputWidth) enc encNat)
    (hs : ComputableInPolyTime (fun x => (c x).scoreWidth) enc encNat)
    (hl : ComputableInPolyTime (fun x => (c x).rows.length) enc encNat)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (c x).scoreBlock (i x)) enc (encList encWeightedEdge) := by
  have hib := unary_to_binary.comp hi
  have hblock (copy comp : Bool) :
      ComputableInPolyTime
        (fun x => compareEdges ((c x).compareLabel copy comp (i x)) (4 ^ (i x + 1)))
        enc (encList encWeightedEdge) := by
    apply compareEdges_polyTime
    · intro v
      have ha (b : Bool) :
          ComputableInPolyTime (fun x => (c x).sink (i x + if b then (c x).scoreWidth else 0))
            enc encNat := by
        cases b
        · simpa only [Bool.false_eq_true, ite_false, Nat.add_zero, Function.comp_apply] using
            sink_polyTime hn hl hib
        · exact sink_polyTime hn hl (binary_add' hib hs)
      cases v <;> simp only [CircuitCore.compareLabel, cutWire_eq_gateSlot]
      · exact gateSlot_polyTime copy 0 (ha comp)
      · exact gateSlot_polyTime copy 29 (ha comp)
      · exact gateSlot_polyTime copy 30 (ha comp)
      · exact const _
      · exact const _
    · exact binary_pow' (const 4) (unary_add' hi (const 1))
  let append := listAppend encWeightedEdge
  exact append.comp
    ((append.comp ((append.comp ((hblock false false).prod (hblock false true))).prod
      (hblock true false))).prod (hblock true true))

/-- Emit the score paths and tie edges in polynomial time from the unary score width,
binary input width, and binary row count. The predecessor addresses are not inspected. -/
theorem CircuitCore.scoreEdges_polyTime
    (hn : ComputableInPolyTime (fun x => (c x).inputWidth) enc encNat)
    (hs : ComputableInPolyTime (fun x => (c x).scoreWidth) enc encUnary)
    (hl : ComputableInPolyTime (fun x => (c x).rows.length) enc encNat) :
    ComputableInPolyTime (fun x => (c x).scoreEdges) enc (encList encWeightedEdge) :=
  let hx := fst enc encUnary
  let hi := snd enc encUnary
  let hsb := unary_to_binary.comp hs
  (listAppend encWeightedEdge).comp
    ((flatMapWithInput (f := fun x => (c x).scoreBlock) (range.comp hs)
      (scoreBlock_polyTime (hn.comp hx) (hsb.comp hx) (hl.comp hx) hi)).prod
        (const scoreTieEdges))

end

end Cslib.Complexity.MaxCut
