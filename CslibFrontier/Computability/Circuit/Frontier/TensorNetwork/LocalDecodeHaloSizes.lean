/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeQuantities
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords

/-!
# Sizes of the halo of a placement history, uniformly in `n`

A local head of a selected iteration of `k` blocks lists the quantities of the halo of one
terminal position (`BlockTables.VertexIteration.quantities`) and reads the guess tape restricted
to the union halo (`BlockTables.unionLength`). The head must have a size fixed by the tables, the
number of blocks and the public width. This module bounds both sizes independently of the number
`n` of positions, of the history and of the terminal position.

The halo reads at most `k * blockRowFactor * iterationFactor ^ k` rows and regions per terminal
arc and position, each in at most `8 + 2 ^ port * |D|` words, and its width halo lists at most
`(k + 1) * (T.degrees.length + 1) * iterationFactor ^ k` widths per terminal arc and position. The
union halo is a union of `2 ^ (k * T.degrees.length)` halo guess bit sets, one per choice of
layout bits, each bounded by `BlockTables.VertexIteration.card_haloGuessBits_le`.

## Main definitions

* `BlockTables.qtyListLenBound`: the bound per terminal arc and position on the length of the
  quantity list.
* `BlockTables.unionLengthBound`: the bound on the length of the union halo.

## Main results

* `BlockTables.VertexIteration.length_quantities_le`: the quantity list of `W` and `X` has length
  at most `qtyListLenBound T k * (|W| + |X|)`.
* `BlockTables.unionLength_le`: the union halo of a terminal position has at most
  `unionLengthBound T growth k Wd` bits.

## References

* [OpenAI2026EuclideanSpectrum], proof of Theorem “Iterated compression”,
  `build/compressor.tex` lines 541–545, and “Computing the local contraction records”,
  lines 594–597. The paper bounds the preimages, maps and fields read per position by a constant
  per substep and iterates this down the tree of local contractions; the bounds here count the
  quantities and guess bits that the local head of one terminal position reads.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry PlacementTable.NativeBlock

/-- A set of arcs has one number per arc. -/
private theorem length_arcNums {n d r : ℕ} (W : Set (Arc n d r)) :
    (arcNums W).length = W.ncard := by
  classical
  rw [arcNums, List.length_map, Finset.length_toList, Set.filter_mem_univ_eq_toFinset,
    Set.ncard_eq_toFinset_card']

/-- The width halo of a shrinking history lists at most `js.length + 1` stages of
`shrinkFactor js * (|W| + |X|)` widths. -/
private theorem ShrinkVertexHistory.length_widthList_le {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (hist : ShrinkVertexHistory port suffix js A C)
      (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
      (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
      (hist.widthList W X).length ≤ (js.length + 1) * shrinkFactor js * (W.ncard + X.ncard)
  | [], _, _, _, .nil _, W, X => by
    simp only [widthList, List.length_map, length_arcNums, List.length_nil, shrinkFactor,
      Nat.zero_add, one_mul]
    exact Nat.le_add_right _ _
  | j :: js, _, _, _, .cons step rest, W, X => by
    simp only [widthList, List.length_append, List.length_map, length_arcNums, List.length_cons]
    have hsf : shrinkFactor js ≤ shrinkFactor (j :: js) := by
      rw [shrinkFactor]
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
    have htail := (rest.length_widthList_le W X).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (js.length + 1) hsf))
    rw [Nat.succ_mul (js.length + 1), Nat.add_mul _ (shrinkFactor (j :: js)), Nat.add_comm]
    exact Nat.add_le_add htail ((ShrinkVertexHistory.cons step rest).ncard_need W X)

namespace BlockTables

variable {K D : Type} [Fintype D] {T : BlockTables K D}

/-- **The quantity list bound** of `k` blocks, per terminal arc and position: `8 + 2 ^ port * |D|`
words for each of the `k * blockRowFactor * iterationFactor ^ k` rows and regions read, and
`(k + 1) * (T.degrees.length + 1) * iterationFactor ^ k` widths. It is the bound that
`VertexIteration.length_quantities_le` proves, not a sharp one. -/
@[expose] def qtyListLenBound (T : BlockTables K D) (k : ℕ) : ℕ :=
  (8 + 2 ^ T.port * Fintype.card D) *
      (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k) +
    (k + 1) * (T.degrees.length + 1) * T.iterationFactor ^ k

/-- **The union halo bound** of `k` blocks at field growth `growth` and public width `Wd`: one
`card_haloGuessBits_le` bound for each of the `2 ^ (k * T.degrees.length)` choices of layout bits.
It is the bound that `unionLength_le` proves, not a sharp one; it does not depend on `n`. -/
@[expose] def unionLengthBound (T : BlockTables K D) (growth k Wd : ℕ) : ℕ :=
  2 ^ (k * T.degrees.length) *
    (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
      (8 + 2 ^ T.port * Fintype.card D) * (stageBits growth Wd + k * Nat.clog 2 (growth + 1)))

namespace VertexIteration

/-- The halo words of `k` blocks number at most `8 + 2 ^ port * |D|` per row and region read. -/
private theorem length_wordList_le (e : D ≃ Fin (Fintype.card D)) {r : ℕ} :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      (history : VertexIteration T r k L F)
      (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
      (X : Set (Fin (T.outputBases k n) × BitString r)),
      (history.wordList e W X).length ≤
        (8 + 2 ^ T.port * Fintype.card D) * history.readCount W X
  | 0, _, _, _, .nil _, _, _ => Nat.zero_le _
  | k + 1, _, _, _, .cons block rest, W, X => by
    classical
    change (((Finset.univ.filter (· ∈ blockWords e block (rest.need W X)
        {y | rest.place y ∈ X})).toList.map Sum.inl : List (Fin _ ⊕ _)) ++
        (rest.wordList e W X).map Sum.inr).length ≤
      (8 + 2 ^ T.port * Fintype.card D) *
        (block.readCount (rest.need W X) {y | rest.place y ∈ X} + rest.readCount W X)
    rw [List.length_append, List.length_map, List.length_map, Finset.length_toList, Nat.mul_add,
      Set.filter_mem_univ_eq_toFinset, ← Set.ncard_eq_toFinset_card']
    exact Nat.add_le_add (ncard_blockWords_le e block _ _) (rest.length_wordList_le e W X)

/-- The width halo of `k` blocks lists at most `(k + 1) * (T.degrees.length + 1)` stages of
`iterationFactor ^ k * (|W| + |X|)` widths. -/
private theorem length_widthList_le {r : ℕ} :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      (history : VertexIteration T r k L F)
      (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
      (X : Set (Fin (T.outputBases k n) × BitString r)),
      (history.widthList W X).length ≤
        (k + 1) * (T.degrees.length + 1) * T.iterationFactor ^ k * (W.ncard + X.ncard)
  | 0, _, _, _, .nil _, W, X => by
    simp only [widthList, List.length_map, length_arcNums, Nat.zero_add, pow_zero, one_mul,
      Nat.mul_one]
    exact (Nat.le_add_right W.ncard X.ncard).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | k + 1, _, _, _, .cons block rest, W, X => by
    simp only [widthList, List.length_append, List.length_map]
    let needed := rest.need W X
    let positions := {y | rest.place y ∈ X}
    have hsh := block.shrinking.length_widthList_le
      (block.midArcs needed positions) (RefreshNumbering.vertices _ _ _ ⁻¹' positions)
    have hmid := block.ncard_midArcs_add_le needed positions
    have hin : needed.ncard + positions.ncard ≤ 2 * (T.iterationFactor ^ k * (W.ncard + X.ncard)) :=
      rest.ncard_need_add_le W X
    have hsh' : (block.shrinking.widthList (block.midArcs needed positions)
        (RefreshNumbering.vertices _ _ _ ⁻¹' positions)).length ≤
        (T.degrees.length + 1) * T.iterationFactor ^ (k + 1) * (W.ncard + X.ncard) :=
      ((hsh.trans (Nat.mul_le_mul_left _ (hmid.trans (Nat.mul_le_mul_left _ hin)))).trans_eq
        (show _ = (T.degrees.length + 1) * (2 * blockFactor T.port T.degrees) *
            T.iterationFactor ^ k * (W.ncard + X.ncard) by unfold blockFactor; ring)).trans <|
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        T.two_mul_blockFactor_le))).trans_eq (by ring)
    have htail := (rest.length_widthList_le W X).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        ((Nat.le_succ 1).trans T.two_le_iterationFactor) (Nat.le_succ k))))
    rw [Nat.succ_mul (k + 1), Nat.add_mul _ (T.degrees.length + 1),
      Nat.add_mul _ ((T.degrees.length + 1) * _), Nat.add_comm]
    exact Nat.add_le_add htail hsh'

/-- **The length of the quantity list.** The quantities of the halo of terminal arcs `W` and
terminal positions `X` through `k` blocks number at most `qtyListLenBound T k * (|W| + |X|)`. -/
theorem length_quantities_le (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) :
    (history.quantities e W X).length ≤ qtyListLenBound T k * (W.ncard + X.ncard) := by
  rw [quantities, List.length_mergeSort, List.length_append, List.length_map, qtyListLenBound,
    Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add ((history.length_wordList_le e W X).trans
    (Nat.mul_le_mul_left _ (history.readCount_le W X))) (history.length_widthList_le W X)

end VertexIteration

/-- **The length of the union halo.** The union halo of a terminal position of `k` blocks at field
growth `growth` and public width `Wd` has at most `unionLengthBound T growth k Wd` bits. -/
theorem unionLength_le (e : D ≃ Fin (Fintype.card D)) {growth r k n Wd : ℕ}
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k))
    (x : Fin (T.outputBases k n) × BitString r) :
    unionLength e growth L Wd x ≤ unionLengthBound T growth k Wd := by
  unfold unionLength unionHalo unionLengthBound
  refine Finset.card_biUnion_le.trans <|
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun f _ => by
      classical
      rw [haloOfLayouts, Function.extend_def]
      split
      exacts [VertexIteration.card_haloGuessBits_le e growth _ Wd x, Nat.zero_le _]).trans_eq ?_
  simp only [Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
