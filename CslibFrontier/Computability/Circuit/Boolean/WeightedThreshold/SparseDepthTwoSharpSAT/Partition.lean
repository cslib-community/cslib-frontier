/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.Extraction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Variable Partition for Sparse Depth-Two Threshold Normal Form

Implements the multi-scale degree bucketing and deterministic two-sort `(L, R, F)` variable
partition (`computePartition`) with structural specification (`partition_spec`) and
`ComputableInPolyTime` certificate (`computableInPolyTime_computePartition`) on top of
`SparseCircuitForm` from `Extraction.lean`.

The geometric degree buckets (`scaleBase`, `scaleCount`, `scaleQ`) adapt the bucketing idea of
[ImpagliazzoPaturiSchneider2013] (FOCS 2013, Lemma V.1). The two-sort `(L, R, F)` variable
partition and crossing-gate split (`computePartition`) is an original intermediate construction
producing disjoint equal-size blocks `L, R` with `36 * crossing.length ≤ s` (distinct from the
random restrictions of Lemmas V.2–V.3). `partition_spec` establishes `64 ≤ P.scaleS`,
`4 * P.scaleS ≤ F.n`, and `P.freeVars.length = F.n - 2 * P.scaleS` (so when all buckets tie, e.g.
`F.bottomGates = []` at `F.n = sparseThresholdN0 0`, `j = 0`, `s = F.n / 4`, and
`freeVars.length = 2 * s`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.SparsePartition`: `(L, R, F)`
  variable partition and `(crossing, leftOnly, rightOnly)` bottom-gate split record, encoded with
  binary variable indices (`encNat`), bottom-gate lists (`encBottomGate`), and unary output
  scale (`scaleS : encUnary`).
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.scaleBase`, `scaleCount`, `scaleQ`,
  `sparseThresholdN0`: multi-scale bucket parameters.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computePartition`: multi-scale
  bucketing and two-sort `(L, R)` variable partition.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.partition_spec`: crossing-gate bound
  `36 * P.crossing.length ≤ P.scaleS` and structural partition guarantees.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computableInPolyTime_computePartition`:
  polynomial-time multi-tape TM certificate for `computePartition c`.

## References

* [R. Impagliazzo, R. Paturi, S. Schneider, *A Satisfiability Algorithm for Sparse Depth Two
  Threshold Circuits*][ImpagliazzoPaturiSchneider2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

open Turing.MultiTapeTM Cslib.Circuits

/-- Deterministic `(L, R, F)` variable partition and `(crossing, leftOnly, rightOnly)` bottom-gate
decomposition produced by the multi-scale degree reduction. -/
structure SparsePartition where
  /-- Normal form of the circuit. -/
  form : SparseCircuitForm
  /-- Left-side variable indices (`< form.n`). -/
  leftVars : List ℕ
  /-- Right-side variable indices (`< form.n`), disjoint from `leftVars`. -/
  rightVars : List ℕ
  /-- Remaining variable indices (`< form.n`), disjoint from `leftVars` and `rightVars`. -/
  freeVars : List ℕ
  /-- Bottom gates touching both `leftVars` and `rightVars`. -/
  crossing : List BottomGate
  /-- Bottom gates touching `leftVars` and no variable in `rightVars`. -/
  leftOnly : List BottomGate
  /-- Bottom gates touching no variable in `leftVars`. -/
  rightOnly : List BottomGate
  /-- Partition block size `s = |L| = |R|`. -/
  scaleS : ℕ
  deriving DecidableEq, Inhabited

/-- Multi-tape encoding of `SparsePartition` (`form`, binary variable lists `encList encNat`, gate
lists `encList encBottomGate`, and unary output scale `scaleS : encUnary`). -/
enc_structure encSparsePartition : SparsePartition where
  form : encSparseCircuitForm,
  leftVars : (encList encNat),
  rightVars : (encList encNat),
  freeVars : (encList encNat),
  crossing : (encList encBottomGate),
  leftOnly : (encList encBottomGate),
  rightOnly : (encList encBottomGate),
  scaleS : encUnary

/-! ### 2. Multi-Scale Pigeonhole and Two-Sort Variable Partition -/

/-- Base constant `B = 192 * max c 1`. -/
@[expose] def scaleBase (c : ℕ) : ℕ := 192 * max c 1

/-- Number of scale buckets `M = B ^ 2`. -/
@[expose] def scaleCount (c : ℕ) : ℕ := (scaleBase c) ^ 2

/-- Scale chunk size `Q j = 4 * M ^ j`. -/
@[expose] def scaleQ (c j : ℕ) : ℕ := 4 * (scaleCount c) ^ j

/-- Minimum variable count `N₀ = 64 * Q (M - 1)` required by the partition bounds. -/
@[expose] def sparseThresholdN0 (c : ℕ) : ℕ := 64 * scaleQ c (scaleCount c - 1)

/-- Medium-degree gates at scale `j`: `Q j ≤ B * deg g` and `deg g < B * Q j`. -/
private def mediumGates (c j : ℕ) (gs : List BottomGate) : List BottomGate :=
  gs.filter fun g => decide (scaleQ c j ≤ scaleBase c * gateDeg g ∧
    gateDeg g < scaleBase c * scaleQ c j)

/-- Heavy-degree gates at scale `j`: `B * Q j ≤ deg g`. -/
private def heavyGates (c j : ℕ) (gs : List BottomGate) : List BottomGate :=
  gs.filter fun g => decide (scaleBase c * scaleQ c j ≤ gateDeg g)

/-- Light-degree gates at scale `j`: `B * deg g < Q j`. -/
private def lightGates (c j : ℕ) (gs : List BottomGate) : List BottomGate :=
  gs.filter fun g => decide (scaleBase c * gateDeg g < scaleQ c j)

/-- Total nonzero degree of medium gates at scale `j`. -/
private def mediumWeight (c j : ℕ) (gs : List BottomGate) : ℕ :=
  ((mediumGates c j gs).map gateDeg).sum

/-- Scale index `j < scaleCount c` minimizing `mediumWeight c j gs`.
Precomputes `(j, mediumWeight c j gs)` pairs starting from `0` so the TM proof can apply
`foldl_inv` directly rather than recomputing `mediumWeight` inside a `minOn?` comparator. -/
private def bestScale (c : ℕ) (gs : List BottomGate) : ℕ :=
  let weights := (List.range (scaleCount c)).map fun j => (j, mediumWeight c j gs)
  (weights.foldl (fun best p => if p.2 < best.2 then p else best) (0, mediumWeight c 0 gs)).1

/-- Deterministic two-sort `(L, R, F)` variable partition and crossing-gate split. -/
def computePartition (c : ℕ) (F : SparseCircuitForm) : SparsePartition :=
  let j := bestScale c F.bottomGates
  let s := F.n / scaleQ c j
  let light := lightGates c j F.bottomGates
  let costL (v : ℕ) : ℕ :=
    ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
  let sortedL := (List.range F.n).mergeSort fun a b => decide (costL a ≤ costL b)
  let leftVars := sortedL.take s
  let restVars := (List.range F.n).filter fun v => !(leftVars.contains v)
  let touchedL := light.filter fun g => leftVars.any fun v => g.weights.getD v 0 != 0
  let costR (v : ℕ) : ℕ := (touchedL.filter fun g => g.weights.getD v 0 != 0).length
  let sortedR := restVars.mergeSort fun a b => decide (costR a ≤ costR b)
  let rightVars := sortedR.take s
  let freeVars := (List.range F.n).filter fun v =>
    !(leftVars.contains v) && !(rightVars.contains v)
  let touchesL (g : BottomGate) : Bool := leftVars.any fun v => g.weights.getD v 0 != 0
  let touchesR (g : BottomGate) : Bool := rightVars.any fun v => g.weights.getD v 0 != 0
  let crossing := F.bottomGates.filter fun g => touchesL g && touchesR g
  let leftOnly := F.bottomGates.filter fun g => touchesL g && !touchesR g
  let rightOnly := F.bottomGates.filter fun g => !touchesL g
  ⟨F, leftVars, rightVars, freeVars, crossing, leftOnly, rightOnly, s⟩

private theorem one_le_scaleCount (c : ℕ) : 1 ≤ scaleCount c := by
  have hb : 192 ≤ scaleBase c := by dsimp only [scaleBase]; have := le_max_right c 1; omega
  dsimp only [scaleCount]; nlinarith

private theorem four_le_scaleQ (c j : ℕ) : 4 ≤ scaleQ c j := by
  have hm := one_le_scaleCount c
  have hp := Nat.one_le_pow j (scaleCount c) (by omega)
  dsimp only [scaleQ]; omega

private theorem scaleQ_mono {c j k : ℕ} (hjk : j ≤ k) : scaleQ c j ≤ scaleQ c k := by
  dsimp only [scaleQ]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (one_le_scaleCount c) hjk)

private theorem sum_filter_swap {α : Type*} (js : List ℕ) (gs : List α)
    (P : ℕ → α → Bool) (w : α → ℕ) :
    (js.map fun j => ((gs.filter (P j)).map w).sum).sum =
      (gs.map fun g => w g * js.countP fun j => P j g).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.mul_add]
    rw [add_comm ((gs.filter (P j)).map w).sum, List.sum_map_add]
    congr 1; clear ih
    induction gs with
    | nil => simp
    | cons g gs ihg =>
      cases h : P j g
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, mul_zero,
          List.map_cons, List.sum_cons, zero_add, ihg]
      · simp only [List.filter_cons, h, ↓reduceIte, mul_one, List.map_cons, List.sum_cons, ihg]

private theorem medium_pred_disjoint (c : ℕ) (g : BottomGate) {j₁ j₂ : ℕ} (hlt : j₁ < j₂)
    (h1 : scaleQ c j₁ ≤ scaleBase c * gateDeg g ∧ gateDeg g < scaleBase c * scaleQ c j₁) :
    ¬ (scaleQ c j₂ ≤ scaleBase c * gateDeg g ∧ gateDeg g < scaleBase c * scaleQ c j₂) := by
  intro h2
  have hq : scaleBase c * scaleBase c * scaleQ c j₁ = scaleQ c (j₁ + 1) := by
    dsimp only [scaleQ, scaleCount]; rw [pow_succ]; ring
  have hlt' : scaleBase c * gateDeg g < scaleQ c (j₁ + 1) := by
    rw [← hq, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h1.2 (by dsimp only [scaleBase]; omega)
  have hle : scaleQ c (j₁ + 1) ≤ scaleQ c j₂ := scaleQ_mono hlt
  omega

private theorem countP_pairwise_disjoint {α : Type*} (l : List α) (P : α → Bool)
    (hnd : l.Pairwise fun a b => P a = true → P b = false) :
    l.countP P ≤ 1 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at hnd
    cases ha : P a
    · simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih hnd.2
    · have hzero : xs.countP P = 0 := List.countP_eq_zero.mpr fun b hb => by
        simp only [hnd.1 b hb ha, Bool.false_eq_true, not_false_eq_true]
      simp only [List.countP_cons, ha, ↓reduceIte, hzero, zero_add, le_refl]

private theorem foldl_argmin_inv (w : ℕ → ℕ) (limit : ℕ) :
    ∀ (l : List ℕ) (init : ℕ × ℕ),
      (init.1 < limit ∧ init.2 = w init.1) →
      (∀ j ∈ l, j < limit) →
      let res := (l.map fun j => (j, w j)).foldl
        (fun best p => if p.2 < best.2 then p else best) init
      res.1 < limit ∧ res.2 = w res.1 ∧ res.2 ≤ init.2 ∧ ∀ j ∈ l, res.2 ≤ w j := by
  intro l
  induction l with
  | nil => intro init hi _; exact ⟨hi.1, hi.2, le_rfl, fun _ hp => by simp at hp⟩
  | cons q qs ih =>
    intro init hi hmem
    have hq : q < limit := hmem q (List.mem_cons_self ..)
    have hqs : ∀ j ∈ qs, j < limit := fun j hj => hmem j (List.mem_cons_of_mem _ hj)
    by_cases hlt : w q < init.2
    · have ih' := ih (q, w q) ⟨hq, rfl⟩ hqs
      simp only [List.map_cons, List.foldl_cons, hlt, ↓reduceIte]
      refine ⟨ih'.1, ih'.2.1, ih'.2.2.1.trans hlt.le, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact ih'.2.2.1
      · exact ih'.2.2.2 j hj'
    · have ih' := ih init hi hqs
      simp only [List.map_cons, List.foldl_cons, hlt, ↓reduceIte]
      refine ⟨ih'.1, ih'.2.1, ih'.2.2.1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact ih'.2.2.1.trans (by omega)
      · exact ih'.2.2.2 j hj'

private theorem bestScale_spec (c : ℕ) (gs : List BottomGate) :
    bestScale c gs < scaleCount c ∧
    scaleCount c * mediumWeight c (bestScale c gs) gs ≤ (gs.map gateDeg).sum := by
  have hres := foldl_argmin_inv (fun j => mediumWeight c j gs) (scaleCount c)
    (List.range (scaleCount c)) (0, mediumWeight c 0 gs) ⟨one_le_scaleCount c, rfl⟩
    fun _ hj => List.mem_range.mp hj
  have hsum_le : scaleCount c * mediumWeight c (bestScale c gs) gs ≤
      ((List.range (scaleCount c)).map fun j => mediumWeight c j gs).sum := by
    have hconst : scaleCount c * mediumWeight c (bestScale c gs) gs =
        ((List.range (scaleCount c)).map fun _ => mediumWeight c (bestScale c gs) gs).sum := by
      simp [List.length_range]
    rw [hconst]
    refine List.sum_le_sum fun j hj => ?_
    dsimp only [bestScale]
    rw [← hres.2.1]
    exact hres.2.2.2 j hj
  have hswap : ((List.range (scaleCount c)).map fun j => mediumWeight c j gs).sum ≤
      (gs.map gateDeg).sum := by
    simp only [mediumWeight, mediumGates]
    rw [sum_filter_swap]
    refine List.sum_le_sum fun g _ => ?_
    have hpw : (List.range (scaleCount c)).Pairwise fun j₁ j₂ =>
        decide (scaleQ c j₁ ≤ scaleBase c * gateDeg g ∧
          gateDeg g < scaleBase c * scaleQ c j₁) = true →
        decide (scaleQ c j₂ ≤ scaleBase c * gateDeg g ∧
          gateDeg g < scaleBase c * scaleQ c j₂) = false :=
      List.pairwise_lt_range.imp fun hab ha =>
        decide_eq_false (medium_pred_disjoint c g hab (of_decide_eq_true ha))
    have hle := countP_pairwise_disjoint _ _ hpw
    exact (Nat.mul_le_mul_left (gateDeg g) hle).trans_eq (mul_one _)
  exact ⟨hres.1, hsum_le.trans hswap⟩

private theorem sum_take_mul_length_aux {α : Type*} (f : α → ℕ) (l₁ l₂ : List α)
    (hle : ∀ a ∈ l₁, ∀ b ∈ l₂, f a ≤ f b) :
    (l₁.map f).sum * l₂.length ≤ l₁.length * (l₂.map f).sum := by
  induction l₁ with
  | nil => simp
  | cons a xs ih =>
    have hxs := ih fun x hx b hb => hle x (List.mem_cons_of_mem _ hx) b hb
    have ha : f a * l₂.length ≤ (l₂.map f).sum :=
      (by simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm] :
        f a * l₂.length = (l₂.map fun _ => f a).sum).trans_le
        (List.sum_le_sum fun b hb => hle a (List.mem_cons_self ..) b hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem sum_take_mul_length_le {α : Type*} (f : α → ℕ) {xs : List α}
    (hpw : xs.Pairwise fun a b => f a ≤ f b) (s : ℕ) (hs : s ≤ xs.length) :
    ((xs.take s).map f).sum * xs.length ≤ s * (xs.map f).sum := by
  have hsplit : xs.take s ++ xs.drop s = xs := List.take_append_drop s xs
  have hpw' := hpw
  rw [← hsplit, List.pairwise_append] at hpw'
  have haux := sum_take_mul_length_aux f (xs.take s) (xs.drop s) hpw'.2.2
  have hlen_t : (xs.take s).length = s := List.length_take_of_le hs
  have hlen_sum : xs.length = s + (xs.drop s).length := by
    conv_lhs => rw [← hsplit]
    rw [List.length_append, hlen_t]
  have hsum_xs : (xs.map f).sum = ((xs.take s).map f).sum + ((xs.drop s).map f).sum := by
    conv_lhs => rw [← hsplit]
    rw [List.map_append, List.sum_append]
  rw [hlen_t] at haux
  rw [hlen_sum, hsum_xs]
  nlinarith

private theorem countP_range_mono (p : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (List.range a).countP p ≤ (List.range b).countP p := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [List.range_succ, List.countP_append]
    exact ih.trans (Nat.le_add_right _ _)

private theorem countP_range_eq_of_false (p : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n)
    (hfalse : ∀ v, m ≤ v → p v = false) :
    (List.range n).countP p = (List.range m).countP p := by
  induction hmn with
  | refl => rfl
  | @step k hk ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_cons, hfalse k hk]
    simp

private theorem countP_range_getD_ne_le (n : ℕ) (g : BottomGate) :
    (List.range n).countP (fun v => g.weights.getD v 0 != 0) ≤ gateDeg g := by
  have heq : (List.range g.weights.length).countP (fun v => g.weights.getD v 0 != 0) =
      gateDeg g := by
    change (List.range g.weights.length).countP ((· != 0) ∘ fun v => g.weights.getD v 0) =
      gateDeg g
    rw [gateDeg, ← List.countP_map]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ hi
  rcases le_or_gt n g.weights.length with hle | hlt
  · exact (countP_range_mono _ hle).trans_eq heq
  · rw [countP_range_eq_of_false _ hlt.le]
    · exact heq.le
    · intro v hv
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hv]

private theorem sum_costL_all (n : ℕ) (gs : List BottomGate) :
    ((List.range n).map fun v =>
      ((gs.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum).sum ≤
      (gs.map fun g => gateDeg g * gateDeg g).sum := by
  rw [sum_filter_swap]
  exact List.sum_le_sum fun g _ => Nat.mul_le_mul_left _ (countP_range_getD_ne_le n g)

private theorem sum_costR_all (n : ℕ) (gs : List BottomGate) :
    ((List.range n).map fun v => (gs.filter fun g => g.weights.getD v 0 != 0).length).sum ≤
      (gs.map gateDeg).sum := by
  have h := sum_filter_swap (List.range n) gs (fun v g => g.weights.getD v 0 != 0) (fun _ => 1)
  have h1 : ∀ l : List BottomGate, (l.map fun _ => 1).sum = l.length := fun l => by simp
  simp only [h1] at h
  rw [h]
  refine List.sum_le_sum fun g _ => ?_
  rw [one_mul]
  exact countP_range_getD_ne_le n g

private theorem pairwise_mergeSort_le {α : Type*} (f : α → ℕ) (xs : List α) :
    (xs.mergeSort fun a b => decide (f a ≤ f b)).Pairwise fun a b => f a ≤ f b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _) xs
  simpa only [decide_eq_true_eq] using h

private theorem scale_s_bounds (c : ℕ) (F : SparseCircuitForm) (hn0 : sparseThresholdN0 c ≤ F.n) :
    let j := bestScale c F.bottomGates
    let s := F.n / scaleQ c j
    64 ≤ s ∧ 4 * s ≤ F.n ∧ scaleQ c j * s ≤ F.n ∧ F.n < scaleQ c j * (s + 1) := by
  intro j s
  have hj_lt := (bestScale_spec c F.bottomGates).1
  have hqj_le : scaleQ c j ≤ scaleQ c (scaleCount c - 1) := scaleQ_mono (by omega)
  have hq_pos : 0 < scaleQ c j := by have := four_le_scaleQ c j; omega
  have hns_le : scaleQ c j * s ≤ F.n := Nat.mul_div_le F.n (scaleQ c j)
  have hns_lt : F.n < scaleQ c j * (s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv : scaleQ c j * s + F.n % scaleQ c j = F.n := Nat.div_add_mod F.n (scaleQ c j)
    have hmod := Nat.mod_lt F.n hq_pos
    omega
  have hs64 : 64 ≤ s := by
    have h1 : 64 * scaleQ c j ≤ F.n :=
      (Nat.mul_le_mul_left 64 hqj_le).trans (by dsimp only [sparseThresholdN0] at hn0; exact hn0)
    exact (Nat.le_div_iff_mul_le hq_pos).mpr h1
  have h4s : 4 * s ≤ F.n := (Nat.mul_le_mul_right s (four_le_scaleQ c j)).trans hns_le
  exact ⟨hs64, h4s, hns_le, hns_lt⟩

private theorem gate_count_le_scaleS (c k : ℕ) (F : SparseCircuitForm)
    (hn0 : sparseThresholdN0 c ≤ F.n)
    (hbound : scaleBase c * scaleQ c (bestScale c F.bottomGates) * k ≤ max c 1 * F.n) :
    96 * k ≤ F.n / scaleQ c (bestScale c F.bottomGates) := by
  set j := bestScale c F.bottomGates
  set s := F.n / scaleQ c j
  obtain ⟨hs64, _, _, hns_lt⟩ := scale_s_bounds c F hn0
  have hs64' : 64 ≤ s := hs64
  have hns_lt' : F.n < scaleQ c j * (s + 1) := hns_lt
  have hmaxPos : 0 < max c 1 := lt_of_lt_of_le (by decide) (le_max_right c 1)
  have hq_pos : 0 < scaleQ c j :=
    lt_of_lt_of_le (by decide) (four_le_scaleQ c j)
  have h1' : max c 1 * (192 * scaleQ c j * k) = scaleBase c * scaleQ c j * k := by
    dsimp only [scaleBase]
    ring
  have h2 : 192 * scaleQ c j * k ≤ F.n :=
    Nat.le_of_mul_le_mul_left (h1'.trans_le hbound) hmaxPos
  have h96 : 96 * k * (2 * scaleQ c j) < s * (2 * scaleQ c j) := by
    have : s + 1 ≤ 2 * s := by omega
    nlinarith
  exact (Nat.lt_of_mul_lt_mul_right h96).le

private theorem heavy_gates_bound (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    96 * (heavyGates c (bestScale c F.bottomGates) F.bottomGates).length ≤
      F.n / scaleQ c (bestScale c F.bottomGates) := by
  set j := bestScale c F.bottomGates
  refine gate_count_le_scaleS c _ F hn0 ?_
  have hmul : scaleBase c * scaleQ c j * (heavyGates c j F.bottomGates).length ≤
      ((heavyGates c j F.bottomGates).map gateDeg).sum := by
    have : scaleBase c * scaleQ c j * (heavyGates c j F.bottomGates).length =
        ((heavyGates c j F.bottomGates).map fun _ => scaleBase c * scaleQ c j).sum := by
      simp [mul_comm]
    rw [this]
    exact List.sum_le_sum fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2
  have hsub : ((heavyGates c j F.bottomGates).map gateDeg).sum ≤ (F.bottomGates.map gateDeg).sum :=
    List.Sublist.sum_le_sum (List.filter_sublist.map gateDeg) fun _ _ => Nat.zero_le _
  exact hmul.trans (hsub.trans (htot.trans (Nat.mul_le_mul_right F.n (le_max_left c 1))))

private theorem medium_gates_bound (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    96 * (mediumGates c (bestScale c F.bottomGates) F.bottomGates).length ≤
      F.n / scaleQ c (bestScale c F.bottomGates) := by
  set j := bestScale c F.bottomGates
  refine gate_count_le_scaleS c _ F hn0 ?_
  have hmul : scaleQ c j * (mediumGates c j F.bottomGates).length ≤
      scaleBase c * mediumWeight c j F.bottomGates := by
    have : scaleQ c j * (mediumGates c j F.bottomGates).length =
        ((mediumGates c j F.bottomGates).map fun _ => scaleQ c j).sum := by
      simp [mul_comm]
    rw [this, mediumWeight, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun g hg => (of_decide_eq_true (List.mem_filter.mp hg).2).1
  have hsq : scaleBase c * scaleQ c j * (mediumGates c j F.bottomGates).length ≤
      scaleCount c * mediumWeight c j F.bottomGates := by
    dsimp only [scaleCount]
    rw [sq, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ hmul
  exact hsq.trans ((bestScale_spec c F.bottomGates).2.trans
    (htot.trans (Nat.mul_le_mul_right F.n (le_max_left c 1))))

private theorem filter_any_sum_le (vars : List ℕ) (gs : List BottomGate) (w : BottomGate → ℕ) :
    ((gs.filter fun g => vars.any fun v => g.weights.getD v 0 != 0).map w).sum ≤
      (gs.map fun g => w g * vars.countP fun v => g.weights.getD v 0 != 0).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    by_cases ha : vars.any fun v => g.weights.getD v 0 != 0
    · have hpos : 1 ≤ vars.countP fun v => g.weights.getD v 0 != 0 :=
        Nat.pos_of_ne_zero fun hz => by
          have hcp := List.countP_eq_zero.mp hz
          obtain ⟨v, hv, hnz⟩ := List.any_eq_true.mp ha
          exact absurd hnz (hcp v hv)
      simp only [List.filter_cons, ha, ↓reduceIte, List.map_cons, List.sum_cons]
      nlinarith
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega

private theorem sum_take_mergeSort_le {α : Type*} (cost : α → ℕ) (xs : List α) (s : ℕ)
    (hs : s ≤ xs.length) :
    (((xs.mergeSort fun a b => decide (cost a ≤ cost b)).take s).map cost).sum * xs.length ≤
      s * (xs.map cost).sum := by
  have hperm : (xs.mergeSort fun a b => decide (cost a ≤ cost b)).Perm xs :=
    List.mergeSort_perm xs _
  have havg := sum_take_mul_length_le cost (pairwise_mergeSort_le cost xs) s
    (hperm.length_eq.symm ▸ hs)
  rwa [hperm.length_eq, (hperm.map cost).sum_eq] at havg

private theorem light_costL_all (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n) :
    let j := bestScale c F.bottomGates
    let light := lightGates c j F.bottomGates
    let costL (v : ℕ) := ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
    192 * ((List.range F.n).map costL).sum ≤ scaleQ c j * F.n := by
  intro j light costL
  have hcost := Nat.mul_le_mul_left 192 (sum_costL_all F.n light)
  have hmul : scaleBase c * (light.map fun g => gateDeg g * gateDeg g).sum ≤
      scaleQ c j * (light.map gateDeg).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun g hg => ?_
    have hlt : scaleBase c * gateDeg g < scaleQ c j :=
      of_decide_eq_true (List.mem_filter.mp hg).2
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right (gateDeg g) hlt.le
  have hsub : (light.map gateDeg).sum ≤ (F.bottomGates.map gateDeg).sum :=
    List.Sublist.sum_le_sum (List.filter_sublist.map gateDeg) fun _ _ => Nat.zero_le _
  have htot' : (F.bottomGates.map gateDeg).sum ≤ max c 1 * F.n :=
    htot.trans (Nat.mul_le_mul_right F.n (le_max_left c 1))
  have hmax : max c 1 * (192 * (light.map fun g => gateDeg g * gateDeg g).sum) ≤
      max c 1 * (scaleQ c j * F.n) := by
    have hmul' : 192 * max c 1 * (light.map fun g => gateDeg g * gateDeg g).sum ≤
        scaleQ c j * (light.map gateDeg).sum := hmul
    have h1 := hmul'.trans (Nat.mul_le_mul_left _ (hsub.trans htot'))
    nlinarith
  exact hcost.trans (Nat.le_of_mul_le_mul_left hmax (lt_of_lt_of_le (by decide) (le_max_right c 1)))

private theorem light_left_bound (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    let light := lightGates c (bestScale c F.bottomGates) F.bottomGates
    let touchedL := light.filter fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
    192 * (touchedL.map gateDeg).sum ≤ F.n := by
  intro P light touchedL
  set j := bestScale c F.bottomGates
  set s := F.n / scaleQ c j
  obtain ⟨hs64, h4s, hns_le, _⟩ := scale_s_bounds c F hn0
  have hns_le' : scaleQ c j * s ≤ F.n := hns_le
  have hn_pos : 0 < F.n := by omega
  have hs_le_n : s ≤ F.n := Nat.div_le_self F.n _
  let costL (v : ℕ) : ℕ :=
    ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
  have hcostL_all := light_costL_all c F htot
  let sortedL := (List.range F.n).mergeSort fun a b => decide (costL a ≤ costL b)
  have havgL := sum_take_mergeSort_le costL (List.range F.n) s (List.length_range.symm ▸ hs_le_n)
  rw [List.length_range] at havgL
  have hL_sum : 192 * ((sortedL.take s).map costL).sum ≤ F.n := by
    have hmul : 192 * ((sortedL.take s).map costL).sum * F.n ≤ F.n * F.n := by
      calc 192 * ((sortedL.take s).map costL).sum * F.n
          = 192 * (((sortedL.take s).map costL).sum * F.n) := by ring
        _ ≤ 192 * (s * ((List.range F.n).map costL).sum) := Nat.mul_le_mul_left 192 havgL
        _ = s * (192 * ((List.range F.n).map costL).sum) := by ring
        _ ≤ s * (scaleQ c j * F.n) := Nat.mul_le_mul_left s hcostL_all
        _ = (scaleQ c j * s) * F.n := by ring
        _ ≤ F.n * F.n := Nat.mul_le_mul_right F.n hns_le'
    exact Nat.le_of_mul_le_mul_right hmul hn_pos
  have hle : (touchedL.map gateDeg).sum ≤ (P.leftVars.map costL).sum := by
    have hswap := sum_filter_swap P.leftVars light (fun v g => g.weights.getD v 0 != 0) gateDeg
    dsimp only [costL]; rw [hswap]
    exact filter_any_sum_le P.leftVars light gateDeg
  exact (Nat.mul_le_mul_left 192 hle).trans hL_sum

private theorem perm_left_rest (n : ℕ) (L : List ℕ) (hndL : L.Nodup)
    (hsubL : ∀ v ∈ L, v ∈ List.range n) :
    (L ++ (List.range n).filter fun v => !(L.contains v)).Perm (List.range n) := by
  have hpart := List.filter_append_perm (fun v => L.contains v) (List.range n)
  have hlf : ((List.range n).filter fun v => L.contains v).Perm L := by
    refine List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.filter _ List.nodup_range) hndL ?_
    ext v; simp only [List.mem_toFinset, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsubL v h, h⟩⟩
  exact (hlf.symm.append_right _).trans hpart

private theorem partition_vars_perm (c : ℕ) (F : SparseCircuitForm)
    (h4s : 4 * (F.n / scaleQ c (bestScale c F.bottomGates)) ≤ F.n) :
    let P := computePartition c F
    P.leftVars.Nodup ∧ P.rightVars.Nodup ∧ P.freeVars.Nodup ∧
    P.leftVars.length = P.scaleS ∧ P.rightVars.length = P.scaleS ∧
    P.freeVars.length = F.n - 2 * P.scaleS ∧
    (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range F.n) := by
  intro P
  set s := F.n / scaleQ c (bestScale c F.bottomGates)
  have hs_le : s ≤ F.n := by omega
  let light := lightGates c (bestScale c F.bottomGates) F.bottomGates
  let costL (v : ℕ) := ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
  have hpermL : ((List.range F.n).mergeSort fun a b => decide (costL a ≤ costL b)).Perm
      (List.range F.n) := List.mergeSort_perm (List.range F.n) _
  have hndL : P.leftVars.Nodup := (hpermL.nodup_iff.mpr List.nodup_range).take
  have hlenL : P.leftVars.length = s :=
    List.length_take_of_le (by rw [hpermL.length_eq, List.length_range]; exact hs_le)
  have hsubL : ∀ v ∈ P.leftVars, v ∈ List.range F.n := fun v hv =>
    hpermL.subset (List.take_subset s _ hv)
  let restVars := (List.range F.n).filter fun v => !(P.leftVars.contains v)
  have hrest_perm := perm_left_rest F.n P.leftVars hndL hsubL
  let touchedL := light.filter fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
  let costR (v : ℕ) := (touchedL.filter fun g => g.weights.getD v 0 != 0).length
  have hpermR : (restVars.mergeSort fun a b => decide (costR a ≤ costR b)).Perm restVars :=
    List.mergeSort_perm restVars _
  have hndR : P.rightVars.Nodup :=
    (hpermR.nodup_iff.mpr (List.Nodup.filter _ List.nodup_range)).take
  have hlen_rest : restVars.length = F.n - s := Nat.eq_sub_of_add_eq'
    (by rw [← hlenL, ← List.length_append, hrest_perm.length_eq, List.length_range])
  have hlenR : P.rightVars.length = s := by
    change ((restVars.mergeSort fun a b => decide (costR a ≤ costR b)).take s).length = s
    exact List.length_take_of_le (by rw [hpermR.length_eq, hlen_rest]; omega)
  have hsubR : ∀ v ∈ P.rightVars, v ∈ restVars := fun v hv =>
    hpermR.subset (List.take_subset s _ hv)
  have hdisjLR : ∀ v ∈ P.leftVars, v ∉ P.rightVars := fun v hvL hvR => by
    have hmem := (List.mem_filter.mp (hsubR v hvR)).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hmem
    exact hmem hvL
  have hpermF : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range F.n) := by
    have hpart := List.filter_append_perm
      (fun v => P.leftVars.contains v || P.rightVars.contains v) (List.range F.n)
    have hlr : ((List.range F.n).filter
        fun v => P.leftVars.contains v || P.rightVars.contains v).Perm
        (P.leftVars ++ P.rightVars) := by
      refine List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.filter _ List.nodup_range)
        (List.nodup_append.mpr ⟨hndL, hndR, fun a ha b hb hab => hdisjLR a ha (hab ▸ hb)⟩) ?_
      ext v; simp only [List.mem_toFinset, List.mem_filter, List.mem_append, Bool.or_eq_true,
        List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => h.elim (fun hL => ⟨hsubL v hL, Or.inl hL⟩)
        fun hR => ⟨(List.mem_filter.mp (hsubR v hR)).1, Or.inr hR⟩⟩
    have hfilt_eq : (List.range F.n).filter
        (fun v => !(P.leftVars.contains v || P.rightVars.contains v)) = P.freeVars :=
      List.filter_congr fun v _ => Bool.not_or _ _
    exact hfilt_eq ▸ (hlr.symm.append_right _).trans hpart
  have hlenF : P.freeVars.length = F.n - 2 * s := by
    have := hpermF.length_eq
    rw [List.length_append, List.length_append, hlenL, hlenR, List.length_range] at this; omega
  exact ⟨hndL, hndR, List.Nodup.filter _ List.nodup_range, hlenL, hlenR, hlenF, hpermF⟩

private theorem light_cross_sum_le_R (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    let touchedL := (lightGates c (bestScale c F.bottomGates) F.bottomGates).filter
      fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
    144 * (P.rightVars.map fun v => (touchedL.filter fun g => g.weights.getD v 0 != 0).length).sum ≤
      P.scaleS := by
  intro P touchedL
  set s := F.n / scaleQ c (bestScale c F.bottomGates)
  obtain ⟨hs64, h4s, _, _⟩ := scale_s_bounds c F hn0
  have htouched_sum := light_left_bound c F htot hn0
  have hvp := partition_vars_perm c F h4s
  have hn_pos : 0 < F.n := by omega
  let restVars := (List.range F.n).filter fun v => !(P.leftVars.contains v)
  have hsubL : ∀ v ∈ P.leftVars, v ∈ List.range F.n := fun v hv =>
    hvp.2.2.2.2.2.2.subset (List.mem_append_left _ (List.mem_append_left _ hv))
  have hrest_perm := perm_left_rest F.n P.leftVars hvp.1 hsubL
  have hlenL : P.leftVars.length = s := hvp.2.2.2.1
  have hrest_len : restVars.length = F.n - s := Nat.eq_sub_of_add_eq'
    (by rw [← hlenL, ← List.length_append, hrest_perm.length_eq, List.length_range])
  let costR (v : ℕ) : ℕ := (touchedL.filter fun g => g.weights.getD v 0 != 0).length
  have hcostR_all : 192 * (restVars.map costR).sum ≤ F.n := by
    have hsub : (restVars.map costR).sum ≤ ((List.range F.n).map costR).sum := by
      have h1 : (restVars.map costR).sum ≤
          (P.leftVars.map costR).sum + (restVars.map costR).sum := Nat.le_add_left _ _
      rw [← List.sum_append, ← List.map_append] at h1
      exact h1.trans_eq (hrest_perm.map costR).sum_eq
    exact (Nat.mul_le_mul_left 192 (hsub.trans (sum_costR_all F.n touchedL))).trans htouched_sum
  let sortedR := restVars.mergeSort fun a b => decide (costR a ≤ costR b)
  have havgR := sum_take_mergeSort_le costR restVars s (hrest_len ▸ (by omega : s ≤ F.n - s))
  have hR_sum : 144 * ((sortedR.take s).map costR).sum ≤ s := by
    have h4s' : 4 * s ≤ F.n := h4s
    have h3n : 3 * F.n ≤ 4 * restVars.length := by rw [hrest_len]; omega
    have h1 : 4 * (144 * ((sortedR.take s).map costR).sum) * F.n ≤ 4 * s * F.n := by
      calc 4 * (144 * ((sortedR.take s).map costR).sum) * F.n
          = 192 * (3 * F.n) * ((sortedR.take s).map costR).sum := by ring
        _ ≤ 192 * (4 * restVars.length) * ((sortedR.take s).map costR).sum :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 192 h3n)
        _ = 4 * 192 * (((sortedR.take s).map costR).sum * restVars.length) := by ring
        _ ≤ 4 * 192 * (s * (restVars.map costR).sum) := Nat.mul_le_mul_left _ havgR
        _ = s * (4 * (192 * (restVars.map costR).sum)) := by ring
        _ ≤ s * (4 * F.n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hcostR_all)
        _ = 4 * s * F.n := by ring
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (by omega : 0 < 4 * F.n)
  exact hR_sum

private theorem light_crossing_bound (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    144 * (lightGates c (bestScale c F.bottomGates) F.bottomGates |>.filter fun g =>
      (P.leftVars.any fun v => g.weights.getD v 0 != 0) &&
      (P.rightVars.any fun v => g.weights.getD v 0 != 0)).length ≤ P.scaleS := by
  intro P
  set light := lightGates c (bestScale c F.bottomGates) F.bottomGates
  set touchedL := light.filter fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
  have hflt : (light.filter fun g =>
      (P.leftVars.any fun v => g.weights.getD v 0 != 0) &&
      (P.rightVars.any fun v => g.weights.getD v 0 != 0)) =
      touchedL.filter fun g => P.rightVars.any fun v => g.weights.getD v 0 != 0 := by
    dsimp only [touchedL]; rw [List.filter_filter]
    exact List.filter_congr fun g _ => Bool.and_comm _ _
  have h1 : ∀ l : List BottomGate, l.length = (l.map fun _ => 1).sum := fun l => by simp
  have hswap := sum_filter_swap P.rightVars touchedL
    (fun v g => g.weights.getD v 0 != 0) (fun _ => 1)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hswap
  have hcross_le : (light.filter fun g =>
      (P.leftVars.any fun v => g.weights.getD v 0 != 0) &&
      (P.rightVars.any fun v => g.weights.getD v 0 != 0)).length ≤
      (P.rightVars.map fun v => (touchedL.filter fun g => g.weights.getD v 0 != 0).length).sum := by
    rw [hflt, h1 _, hswap]
    simpa only [one_mul] using filter_any_sum_le P.rightVars touchedL (fun _ => 1)
  exact (Nat.mul_le_mul_left 144 hcross_le).trans (light_cross_sum_le_R c F htot hn0)

private theorem length_filter_le_sum_three {α : Type*} (gs : List α) (p q₁ q₂ q₃ : α → Bool)
    (hcover : ∀ g ∈ gs, p g = true → q₁ g = true ∨ q₂ g = true ∨ q₃ g = true) :
    (gs.filter p).length ≤
      (gs.filter q₁).length + (gs.filter q₂).length + (gs.filter q₃).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have ih' := ih fun x hx => hcover x (List.mem_cons_of_mem _ hx)
    by_cases hp : p g
    · rcases hcover g (List.mem_cons_self ..) hp with h1 | h2 | h3
      · simp only [List.filter_cons, hp, h1, ↓reduceIte, List.length_cons]
        cases q₂ g <;> cases q₃ g <;> simp <;> omega
      · simp only [List.filter_cons, hp, h2, ↓reduceIte, List.length_cons]
        cases q₁ g <;> cases q₃ g <;> simp <;> omega
      · simp only [List.filter_cons, hp, h3, ↓reduceIte, List.length_cons]
        cases q₁ g <;> cases q₂ g <;> simp <;> omega
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases q₁ g <;> cases q₂ g <;> cases q₃ g <;> simp <;> omega

private theorem partition_gates_perm (c : ℕ) (F : SparseCircuitForm) :
    let P := computePartition c F
    (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates ∧
    (∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0) ∧
    (∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0) := by
  intro P
  let tL (g : BottomGate) := P.leftVars.any fun v => g.weights.getD v 0 != 0
  let tR (g : BottomGate) := P.rightVars.any fun v => g.weights.getD v 0 != 0
  have hperm_g : (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates := by
    have hp1 := List.filter_append_perm tL F.bottomGates
    have hp2 := List.filter_append_perm tR (F.bottomGates.filter tL)
    have heq1 : (F.bottomGates.filter tL).filter tR = P.crossing := by
      dsimp only [P, computePartition]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => Bool.and_comm (tR g) (tL g)
    have heq2 : (F.bottomGates.filter tL).filter (fun g => !tR g) = P.leftOnly := by
      dsimp only [P, computePartition]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => Bool.and_comm (!tR g) (tL g)
    rw [heq1, heq2] at hp2
    exact (hp2.append_right _).trans hp1
  refine ⟨hperm_g, fun g hg v hv => ?_, fun g hg v hv => ?_⟩
  · have hnotR := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hg).2).2
    have hnotR' : tR g = false := by rw [← Bool.not_eq_true']; exact hnotR
    by_contra hnz
    have hmemR : tR g = true := List.any_eq_true.mpr ⟨v, hv, bne_iff_ne.mpr hnz⟩
    exact Bool.false_ne_true (hnotR'.symm.trans hmemR)
  · have hnotL := (List.mem_filter.mp hg).2
    have hnotL' : tL g = false := by rw [← Bool.not_eq_true']; exact hnotL
    by_contra hnz
    have hmemL : tL g = true := List.any_eq_true.mpr ⟨v, hv, bne_iff_ne.mpr hnz⟩
    exact Bool.false_ne_true (hnotL'.symm.trans hmemL)

private theorem partition_gates_spec (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates ∧
    (∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0) ∧
    (∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0) ∧
    36 * P.crossing.length ≤ P.scaleS := by
  intro P
  set j := bestScale c F.bottomGates
  have hheavy := heavy_gates_bound c F htot hn0
  have hmed := medium_gates_bound c F htot hn0
  have hlight := light_crossing_bound c F htot hn0
  let tL (g : BottomGate) := P.leftVars.any fun v => g.weights.getD v 0 != 0
  let tR (g : BottomGate) := P.rightVars.any fun v => g.weights.getD v 0 != 0
  have hcross_split : P.crossing.length ≤
      (heavyGates c j F.bottomGates).length + (mediumGates c j F.bottomGates).length +
      (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g).length := by
    have hflt : (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g) =
        F.bottomGates.filter fun g =>
          decide (scaleBase c * gateDeg g < scaleQ c j) && (tL g && tR g) := by
      dsimp only [lightGates]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => Bool.and_comm _ _
    rw [hflt]
    refine length_filter_le_sum_three F.bottomGates _ _ _ _ fun g _ hg => ?_
    by_cases h1 : scaleBase c * scaleQ c j ≤ gateDeg g
    · exact Or.inl (decide_eq_true h1)
    · by_cases h2 : scaleQ c j ≤ scaleBase c * gateDeg g
      · exact Or.inr (Or.inl (decide_eq_true ⟨h2, by omega⟩))
      · exact Or.inr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), hg⟩))
  have hheavy' : 96 * (heavyGates c j F.bottomGates).length ≤ P.scaleS := hheavy
  have hmed' : 96 * (mediumGates c j F.bottomGates).length ≤ P.scaleS := hmed
  have hlight' : 144 * (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g).length ≤
      P.scaleS := hlight
  obtain ⟨hp, hl, hr⟩ := partition_gates_perm c F
  exact ⟨hp, hl, hr, by omega⟩

/-- Complete structural and quantitative specification of `computePartition c F`. -/
theorem partition_spec (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    P.form = F ∧
    P.leftVars.Nodup ∧ P.rightVars.Nodup ∧ P.freeVars.Nodup ∧
    P.leftVars.length = P.scaleS ∧ P.rightVars.length = P.scaleS ∧
    P.freeVars.length = F.n - 2 * P.scaleS ∧
    (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range F.n) ∧
    64 ≤ P.scaleS ∧ 4 * P.scaleS ≤ F.n ∧
    F.n < scaleQ c (scaleCount c - 1) * (P.scaleS + 1) ∧
    (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates ∧
    (∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0) ∧
    (∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0) ∧
    36 * P.crossing.length ≤ P.scaleS := by
  intro P
  obtain ⟨hs64, h4s, _, hns_lt⟩ := scale_s_bounds c F hn0
  have hvp := partition_vars_perm c F h4s
  have hgp := partition_gates_spec c F htot hn0
  have hqj_le : scaleQ c (bestScale c F.bottomGates) ≤ scaleQ c (scaleCount c - 1) :=
    scaleQ_mono (by have := (bestScale_spec c F.bottomGates).1; omega)
  have hbound_n : F.n < scaleQ c (scaleCount c - 1) * (P.scaleS + 1) :=
    hns_lt.trans_le (Nat.mul_le_mul_right _ hqj_le)
  exact ⟨rfl, hvp.1, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1,
    hvp.2.2.2.2.2.2, hs64, h4s, hbound_n, hgp.1, hgp.2.1, hgp.2.2.1, hgp.2.2.2⟩


@[local fun_prop]
private theorem computableInPolyTime_gateDeg :
    ComputableInPolyTime gateDeg encBottomGate encNat := by
  polytime [gateDeg]

private theorem computableInPolyTime_mediumWeight (c j : ℕ) :
    ComputableInPolyTime (mediumWeight c j) (encList encBottomGate) encNat := by
  polytime [mediumWeight, mediumGates]

private theorem computableInPolyTime_bestScale (c : ℕ) :
    ComputableInPolyTime (bestScale c) (encList encBottomGate) encNat := by
  open ComputableInPolyTime in
  let step : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) := fun best p => if p.2 < best.2 then p else best
  have hweights : ComputableInPolyTime
      (fun gs : List BottomGate =>
        (List.range (scaleCount c)).map fun j => (j, mediumWeight c j gs))
      (encList encBottomGate) (encList (encProd encNat encNat)) :=
    mapConst (List.range (scaleCount c)) fun j _ => by
      have _ := computableInPolyTime_mediumWeight c j
      polytime
  have hinit : ComputableInPolyTime (fun gs : List BottomGate => (0, mediumWeight c 0 gs))
      (encList encBottomGate) (encProd encNat encNat) := by
    have _ := computableInPolyTime_mediumWeight c 0
    polytime
  let encNN := encProd encNat encNat
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => step q.1 q.2)
      (encProd encNN encNN) encNN := by
    polytime [step]
  have hbound : ComputableInPolyTime
      (fun gs : List BottomGate => scaleCount c + (gs.map gateDeg).sum)
      (encList encBottomGate) encNat := by
    polytime
  have hinv_init : ∀ gs : List BottomGate,
      (0 ≤ scaleCount c + (gs.map gateDeg).sum ∧
        mediumWeight c 0 gs ≤ scaleCount c + (gs.map gateDeg).sum) := fun gs =>
    ⟨Nat.zero_le _,
      (List.Sublist.sum_le_sum (List.filter_sublist.map gateDeg) fun _ _ => Nat.zero_le _ :
        mediumWeight c 0 gs ≤ (gs.map gateDeg).sum).trans (Nat.le_add_left _ _)⟩
  have hinv_step : ∀ gs acc a,
      a ∈ (List.range (scaleCount c)).map (fun j => (j, mediumWeight c j gs)) →
      (acc.1 ≤ scaleCount c + (gs.map gateDeg).sum ∧
        acc.2 ≤ scaleCount c + (gs.map gateDeg).sum) →
      (step acc a).1 ≤ scaleCount c + (gs.map gateDeg).sum ∧
        (step acc a).2 ≤ scaleCount c + (gs.map gateDeg).sum := by
    intro gs acc a ha hacc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hj_lt : j < scaleCount c := List.mem_range.mp hj
    have hw : mediumWeight c j gs ≤ (gs.map gateDeg).sum :=
      List.Sublist.sum_le_sum (List.filter_sublist.map gateDeg) fun _ _ => Nat.zero_le _
    dsimp only [step]
    split_ifs <;> omega
  have hfold := foldl_inv hweights hinit hstep
    (fun gs acc => acc.1 ≤ scaleCount c + (gs.map gateDeg).sum ∧
      acc.2 ≤ scaleCount c + (gs.map gateDeg).sum)
    hinv_init hinv_step
    (size := fun gs => 3 * (encNat (scaleCount c + (gs.map gateDeg).sum)).length + 10)
    (hsize := by growth_poly)
    fun gs acc hacc => by
      have h1 : (encNat acc.1).length ≤ (encNat (scaleCount c + (gs.map gateDeg).sum)).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size hacc.1
      have h2 : (encNat acc.2).length ≤ (encNat (scaleCount c + (gs.map gateDeg).sum)).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size hacc.2
      enc_len
  exact hfold.fst'

private theorem scaleQ_eq_getD (c j : ℕ) (hj : j < scaleCount c) :
    scaleQ c j = ((List.range (scaleCount c)).map (scaleQ c)).getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- Polynomial-time certificate for `scaleQ c (bestScale c F.bottomGates)` in unary (`encUnary`),
compiling a finite `scaleQ c` lookup table for fixed `c` so `unary_div'` applies directly. -/
@[local fun_prop]
private theorem computableInPolyTime_bestScaleQ_unary (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => scaleQ c (bestScale c F.bottomGates))
      encSparseCircuitForm encUnary := by
  open ComputableInPolyTime in
  have hbest :=
    (computableInPolyTime_bestScale c).comp (encSparseCircuitForm_bottomGates_polyTime id')
  have htable := const (encIn := encSparseCircuitForm) (encOut := encList encUnary)
    ((List.range (scaleCount c)).map (scaleQ c))
  exact (listGetD_binary (encA := encUnary) (0 : ℕ) htable hbest).of_enc_eq fun F =>
    congrArg encUnary (scaleQ_eq_getD c _ (bestScale_spec c F.bottomGates).1)

@[local fun_prop]
private theorem computableInPolyTime_scaleS (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => F.n / scaleQ c (bestScale c F.bottomGates))
      encSparseCircuitForm encUnary :=
  ComputableInPolyTime.unary_div' (encSparseCircuitForm_n_polyTime .id')
    (computableInPolyTime_bestScaleQ_unary c)

private theorem computableInPolyTime_gateWeightNeZero :
    ComputableInPolyTime (fun p : BottomGate × ℕ => p.1.weights.getD p.2 0 != 0)
      (encProd encBottomGate encNat) encBool := by
  open ComputableInPolyTime in
  exact bne (listGetD_binary (encA := encIntBin) (0 : ℤ)
    (encBottomGate_weights_polyTime (fst encBottomGate encNat))
    (snd encBottomGate encNat)) (const (0 : ℤ))

private theorem computableInPolyTime_gateWeightNeZero_snd :
    ComputableInPolyTime
      (fun q : (SparseCircuitForm × ℕ) × BottomGate => q.2.weights.getD q.1.2 0 != 0)
      (encProd (encProd encSparseCircuitForm encNat) encBottomGate) encBool := by
  open ComputableInPolyTime in
  exact computableInPolyTime_gateWeightNeZero.comp
    ((snd _ _).pair ((snd _ _).comp (fst _ _)))

private theorem computableInPolyTime_gateWeightNeZero_fst :
    ComputableInPolyTime
      (fun q : (SparseCircuitForm × BottomGate) × ℕ => q.1.2.weights.getD q.2 0 != 0)
      (encProd (encProd encSparseCircuitForm encBottomGate) encNat) encBool := by
  open ComputableInPolyTime in
  exact computableInPolyTime_gateWeightNeZero.comp
    (((snd _ _).comp (fst _ _)).pair (snd _ _))

private theorem computableInPolyTime_lightGates (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm =>
        lightGates c (bestScale c F.bottomGates) F.bottomGates)
      encSparseCircuitForm (encList encBottomGate) := by
  open ComputableInPolyTime in
  have hq := unary_to_binary.comp (computableInPolyTime_bestScaleQ_unary c)
  have htest : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate =>
        decide (scaleBase c * gateDeg p.2 < scaleQ c (bestScale c p.1.bottomGates)))
      (encProd encSparseCircuitForm encBottomGate) encBool :=
    (binary_lt'
      (binary_mul' (const (scaleBase c))
        (computableInPolyTime_gateDeg.comp (snd encSparseCircuitForm encBottomGate)))
      (hq.comp (fst encSparseCircuitForm encBottomGate))).of_enc_eq fun _ => by
        simp only [Function.comp_apply]
  have hbg : ComputableInPolyTime (fun F : SparseCircuitForm => F.bottomGates)
      encSparseCircuitForm (encList encBottomGate) :=
    (encSparseCircuitForm_bottomGates_polyTime (id' (encIn := encSparseCircuitForm))).of_enc_eq
      fun _ => rfl
  have hfilt : ComputableInPolyTime
      (fun F : SparseCircuitForm => F.bottomGates.filter fun g =>
        decide (scaleBase c * gateDeg g < scaleQ c (bestScale c F.bottomGates)))
      encSparseCircuitForm (encList encBottomGate) :=
    filterWithInput (γ := SparseCircuitForm) (α := BottomGate)
      (encIn := encSparseCircuitForm) (encA := encBottomGate)
      (test := fun F g => decide (scaleBase c * gateDeg g < scaleQ c (bestScale c F.bottomGates)))
      (list := fun F => F.bottomGates) hbg htest
  exact hfilt.of_enc_eq fun _ => congrArg (encList encBottomGate) (by
    dsimp only [lightGates])

private theorem computableInPolyTime_mergeSortCost
    {listFn : SparseCircuitForm → List ℕ} {costFn : SparseCircuitForm → ℕ → ℕ}
    (hlist : ComputableInPolyTime listFn encSparseCircuitForm (encList encNat))
    (hcost : ComputableInPolyTime (fun p : SparseCircuitForm × ℕ => costFn p.1 p.2)
      (encProd encSparseCircuitForm encNat) encNat) :
    ComputableInPolyTime
      (fun F : SparseCircuitForm =>
        (listFn F).mergeSort fun a b => decide (costFn F a ≤ costFn F b))
      encSparseCircuitForm (encList encNat) := by
  have _ := hcost
  exact ComputableInPolyTime.mergeSortWithInput (r := fun F a b => costFn F a ≤ costFn F b) hlist
    (by polytime) (fun _ _ _ _ => Nat.le_trans) (fun _ _ _ => Nat.le_total _ _)

private theorem computableInPolyTime_leftVars (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => (computePartition c F).leftVars)
      encSparseCircuitForm (encList encNat) := by
  open ComputableInPolyTime in
  have hrange := range_binary' (encSparseCircuitForm_n_polyTime id')
  have hlight := computableInPolyTime_lightGates c
  have hcostL : ComputableInPolyTime
      (fun p : SparseCircuitForm × ℕ =>
        ((lightGates c (bestScale c p.1.bottomGates) p.1.bottomGates |>.filter
          fun g => g.weights.getD p.2 0 != 0).map gateDeg).sum)
      (encProd encSparseCircuitForm encNat) encNat :=
    binary_sum.comp ((map computableInPolyTime_gateDeg).comp (filterWithInput
      (test := fun p (g : BottomGate) => g.weights.getD p.2 0 != 0)
      (hlight.comp (fst encSparseCircuitForm encNat))
      computableInPolyTime_gateWeightNeZero_snd))
  exact (listTakeWithInput (computableInPolyTime_mergeSortCost hrange hcostL)
    (computableInPolyTime_scaleS c)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by dsimp only [computePartition])

private theorem computableInPolyTime_touchedL (c : ℕ) :
    ComputableInPolyTime
      (fun F : SparseCircuitForm =>
        (lightGates c (bestScale c F.bottomGates) F.bottomGates).filter fun g =>
          (computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0)
      encSparseCircuitForm (encList encBottomGate) :=
  ComputableInPolyTime.filterWithInput (computableInPolyTime_lightGates c)
    (ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_leftVars c).comp (ComputableInPolyTime.fst _ _))
      computableInPolyTime_gateWeightNeZero_fst)

private theorem computableInPolyTime_rightVars (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => (computePartition c F).rightVars)
      encSparseCircuitForm (encList encNat) := by
  open ComputableInPolyTime in
  have hrange := range_binary' (encSparseCircuitForm_n_polyTime id')
  have hL := computableInPolyTime_leftVars c
  have hrest := filterWithInput
    (test := fun F (v : ℕ) => !((computePartition c F).leftVars.contains v))
    hrange
    (bool_not.comp (contains (hL.comp (fst encSparseCircuitForm encNat))
      (snd encSparseCircuitForm encNat)))
  have hcostR : ComputableInPolyTime
      (fun p : SparseCircuitForm × ℕ =>
        ((lightGates c (bestScale c p.1.bottomGates) p.1.bottomGates |>.filter fun g =>
          (computePartition c p.1).leftVars.any fun v => g.weights.getD v 0 != 0) |>.filter
          fun g => g.weights.getD p.2 0 != 0).length)
      (encProd encSparseCircuitForm encNat) encNat :=
    (length_list_binary encBottomGate).comp (filterWithInput
      (test := fun p (g : BottomGate) => g.weights.getD p.2 0 != 0)
      ((computableInPolyTime_touchedL c).comp (fst encSparseCircuitForm encNat))
      computableInPolyTime_gateWeightNeZero_snd)
  exact (listTakeWithInput (computableInPolyTime_mergeSortCost hrest hcostR)
    (computableInPolyTime_scaleS c)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by dsimp only [computePartition])

/-- Polynomial-time computability of `computePartition c` from `encSparseCircuitForm` to
`encSparsePartition` (`scaleS` in unary `encUnary`, variable lists in binary `encNat`), with the
scale table compiled for fixed `c`. -/
theorem computableInPolyTime_computePartition (c : ℕ) :
    ComputableInPolyTime (computePartition c) encSparseCircuitForm encSparsePartition := by
  open ComputableInPolyTime in
  have hL := computableInPolyTime_leftVars c
  have hR := computableInPolyTime_rightVars c
  have hrange := range_binary' (encSparseCircuitForm_n_polyTime id')
  have hF := filterWithInput
    (test := fun F (v : ℕ) =>
      !((computePartition c F).leftVars.contains v) &&
      !((computePartition c F).rightVars.contains v))
    hrange (bool_and'
      (bool_not.comp (contains (hL.comp (fst encSparseCircuitForm encNat))
        (snd encSparseCircuitForm encNat)))
      (bool_not.comp (contains (hR.comp (fst encSparseCircuitForm encNat))
        (snd encSparseCircuitForm encNat))))
  have hL' : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate => (computePartition c p.1).leftVars)
      (encProd encSparseCircuitForm encBottomGate) (encList encNat) :=
    hL.comp (fst encSparseCircuitForm encBottomGate)
  have hR' : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate => (computePartition c p.1).rightVars)
      (encProd encSparseCircuitForm encBottomGate) (encList encNat) :=
    hR.comp (fst encSparseCircuitForm encBottomGate)
  have htL : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate =>
        (computePartition c p.1).leftVars.any fun v => p.2.weights.getD v 0 != 0)
      (encProd encSparseCircuitForm encBottomGate) encBool :=
    anyWithInput hL' computableInPolyTime_gateWeightNeZero_fst
  have htR : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate =>
        (computePartition c p.1).rightVars.any fun v => p.2.weights.getD v 0 != 0)
      (encProd encSparseCircuitForm encBottomGate) encBool :=
    anyWithInput hR' computableInPolyTime_gateWeightNeZero_fst
  have hbg := encSparseCircuitForm_bottomGates_polyTime id'
  have hcross := filterWithInput
    (test := fun F (g : BottomGate) =>
      ((computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0) &&
      ((computePartition c F).rightVars.any fun v => g.weights.getD v 0 != 0))
    hbg (bool_and' htL htR)
  have hleft := filterWithInput
    (test := fun F (g : BottomGate) =>
      ((computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0) &&
      !((computePartition c F).rightVars.any fun v => g.weights.getD v 0 != 0))
    hbg (bool_and' htL (bool_not.comp htR))
  have hright := filterWithInput
    (test := fun F (g : BottomGate) =>
      !((computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0))
    hbg (bool_not.comp htL)
  let P := computePartition c
  have hform : ∀ F : SparseCircuitForm, (P F).form = F := fun _ => by
    dsimp only [P, computePartition]
  have heta : ∀ q : SparsePartition,
      SparsePartition.mk q.form q.leftVars q.rightVars q.freeVars q.crossing q.leftOnly
        q.rightOnly q.scaleS = q := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
  exact (encSparsePartition_mk_polyTime (id' (encIn := encSparseCircuitForm))
    hL hR hF hcross hleft hright (computableInPolyTime_scaleS c)).of_enc_eq fun F =>
      congrArg encSparsePartition
        ((congrArg (fun x => SparsePartition.mk x (P F).leftVars (P F).rightVars (P F).freeVars
          (P F).crossing (P F).leftOnly (P F).rightOnly (P F).scaleS) (hform F).symm).trans
          (heta (P F)))

private theorem bestScale_nil (c : ℕ) : bestScale c [] = 0 := by
  have hfold : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.2 = 0) →
      l.foldl (fun best p => if p.2 < best.2 then p else best) (0, 0) = (0, 0) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p ps ih =>
      have hp : p.2 = 0 := hl p (List.mem_cons_self ..)
      rw [List.foldl_cons, ite_eq_right (by omega)]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  dsimp only [bestScale]
  change (((List.range (scaleCount c)).map fun j => (j, 0)).foldl
    (fun best p => if p.2 < best.2 then p else best) (0, 0)).1 = 0
  rw [hfold _ fun p hp => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    rfl]

-- Boundary check for empty-bucket tie: `j = 0`, `s = F.n / 4`, `freeVars.length = 2 * s`.
private example :
    let fEmpty : SparseCircuitForm := ⟨sparseThresholdN0 0, [], 0, []⟩
    (computePartition 0 fEmpty).scaleS = fEmpty.n / 4 ∧
    (computePartition 0 fEmpty).freeVars.length = 2 * (computePartition 0 fEmpty).scaleS := by
  intro fEmpty
  rcases partition_spec 0 fEmpty (by simp [fEmpty]) le_rfl with
    ⟨_, _, _, _, _, _, hfree, _⟩
  have hs_eq : (computePartition 0 fEmpty).scaleS = fEmpty.n / 4 := by
    dsimp only [computePartition]
    rw [bestScale_nil]
    rfl
  have h4s : 4 * (computePartition 0 fEmpty).scaleS = fEmpty.n := by
    rw [hs_eq]
    dsimp only [fEmpty, sparseThresholdN0, scaleQ]
    rw [Nat.mul_left_comm 64 4, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨hs_eq, ?_⟩
  rw [hfree, ← h4s]
  omega

end Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo
