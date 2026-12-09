/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Pruned
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Meaning
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.PrunedCounts

/-!
# Numerical query codes, scan-set invariants and trace weight

The output variables use the existing term numbering through their private terms: the nine
outer outputs have digits zero through eight and the inner output has digit nine. The first
coordinate is the least significant digit, exactly as for the encoded leaf arrays. This module
also collects the pure finite-set scan invariant and the finite call-trace weight bounding the
native controller's steps and timestamp generations.

## Main definitions

* `PrunedQuery.queryIndex`: the flat code of an output string.
* `PrunedQuery.childCodes`: the child request set, computed by digit tests and division.
* `PrunedQuery.scanSet`: the selected, shortened codes among a processed input prefix.
* `PrunedQuery.traceWeight`: a weight on the already defined finite mathematical call trace.

## Main results

* `PrunedQuery.queryIndex_privateLeaf`: agreement with the existing leaf-array indexing.
* `PrunedQuery.queryIndex_cons`: the numerical first-digit decomposition.
* `PrunedQuery.scanSet_succ`: the exact insertion made by one scan step.
* `PrunedQuery.scanSet_child`: agreement of the child scan with `childCodes`.
* `PrunedQuery.traceWeight_le`: a bound from contributing leaves and recursion depth.

## References

The child-set definition is adapted from [AlmanWilliams2026, Section 2.4.2] and Anthropic's
formal source at revision `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`,
[pinned source](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec2/Lemma10.lean).
These are finite coding, set and potential identities, not native run claims.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.Algorithms.MatrixMultiplication.Schonhage Finset

/-! ### Numerical query codes -/

/-- Output digits follow their private terms in the existing encoder's numbering. -/
def outputDigits : Fin 10 ≃ OutVar where
  toFun t := match Encoding.termAt t with
    | .P i j => .z i j
    | .P0 => .z0
  invFun z := Encoding.termDigits.symm z.privateTerm
  left_inv := by decide
  right_inv := by decide

/-- The least-significant-first flat code of an output string. -/
def queryIndex {L : ℕ} (w : OutStr L) : Fin (10 ^ L) :=
  Encoding.leafIndex (privateLeaf w)

/-- Decode a supplied finite query code with the existing executable digit enumeration. -/
def queryAt {L : ℕ} (q : Fin (10 ^ L)) : OutStr L :=
  fun i => outputDigits ((finFunctionFinEquiv.symm q) i)

/-- Encoding a decoded query returns the actual supplied code. -/
@[simp]
theorem queryIndex_queryAt {L : ℕ} (q : Fin (10 ^ L)) : queryIndex (queryAt q) = q := by
  change (finFunctionFinEquiv fun i =>
    outputDigits.symm (outputDigits (finFunctionFinEquiv.symm q i))) = q
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Decoding a query's code returns every output coordinate unchanged. -/
@[simp]
theorem queryAt_queryIndex {L : ℕ} (w : OutStr L) : queryAt (queryIndex w) = w := by
  funext i
  change outputDigits ((finFunctionFinEquiv.symm
    (finFunctionFinEquiv fun j => outputDigits.symm (w j))) i) = w i
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The requested output set is computed from the ordinary initialized list of query codes.
Repeated list entries are allowed and will be reported in their original order. -/
def requested {L : ℕ} (qs : List (Fin (10 ^ L))) : Finset (OutStr L) :=
  qs.toFinset.image queryAt

/-- The request set's numerical image is precisely the set of supplied numerical codes. -/
theorem image_queryIndex_requested {L : ℕ} (qs : List (Fin (10 ^ L))) :
    (requested qs).image (fun w => (queryIndex w).val) = qs.toFinset.image Fin.val := by
  simp only [requested, Finset.image_image, Function.comp_def, queryIndex_queryAt]

/-- Every supplied list entry is one of the requested mathematical outputs. -/
theorem queryAt_mem_requested {L : ℕ} {qs : List (Fin (10 ^ L))} {q : Fin (10 ^ L)}
    (hq : q ∈ qs) : queryAt q ∈ requested qs :=
  Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, rfl⟩

/-- A query's code is the leaf-array address of its private leaf. -/
theorem queryIndex_privateLeaf {L : ℕ} (w : OutStr L) :
    queryIndex w = Encoding.leafIndex (privateLeaf w) := rfl

/-- Every flat code denotes exactly one output string. -/
theorem queryIndex_bijective (L : ℕ) : Function.Bijective (queryIndex (L := L)) :=
  finFunctionFinEquiv.bijective.comp
    (Equiv.piCongrRight fun _ : Fin L => outputDigits.symm).bijective

/-- Replacing output strings by their numerical codes preserves a request-set cardinality. -/
theorem card_image_queryIndex {L : ℕ} (S : Finset (OutStr L)) :
    (S.image (fun w => (queryIndex w).val)).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ he =>
    (queryIndex_bijective L).injective (Fin.ext he))

/-- The first query digit is its output-variable digit; the suffix is shifted by one place. -/
theorem queryIndex_cons {L : ℕ} (z : OutVar) (w : OutStr L) :
    (queryIndex (Fin.cons z w) : ℕ) = (outputDigits.symm z).val + 10 * (queryIndex w).val := by
  simp only [queryIndex, Encoding.leafIndex, privateLeaf, finFunctionFinEquiv_apply,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)

/-- Taking the first numerical digit recovers the first output variable. -/
theorem queryIndex_mod {L : ℕ} (w : OutStr (L + 1)) :
    (queryIndex w).val % 10 = (outputDigits.symm (w 0)).val := by
  conv_lhs => rw [← Fin.cons_self_tail w, queryIndex_cons]
  have := (outputDigits.symm (w 0)).isLt
  omega

/-- Integer division discards the first output coordinate. -/
theorem queryIndex_div {L : ℕ} (w : OutStr (L + 1)) :
    (queryIndex w).val / 10 = (queryIndex (Fin.tail w)).val := by
  conv_lhs => rw [← Fin.cons_self_tail w, queryIndex_cons]
  have := (outputDigits.symm (w 0)).isLt
  omega

/-- A term contributes to the inner digit or to its own outer digit. -/
theorem contributes_iff_digit (t : Fin 10) (z : OutVar) :
    (Encoding.termDigits t).Contributes z ↔
      (outputDigits.symm z).val = 9 ∨ (outputDigits.symm z).val = t.val := by
  decide +revert

/-- Numerical child requests are selected by the actual digit tests, then shortened by division.
The finite-set image removes repeated suffixes. Native code will implement that deduplication.
-/
def childCodes (S : Finset ℕ) (term : ℕ) : Finset ℕ :=
  (S.filter fun q => q % 10 = 9 ∨ q % 10 = term).image fun q => q / 10

/-- Child suffixes stay within the smaller numerical query space. -/
theorem childCodes_bounded {n : ℕ} {S : Finset ℕ} (term : ℕ)
    (hS : ∀ q ∈ S, q < 10 ^ (n + 1)) :
    ∀ q ∈ childCodes S term, q < 10 ^ n := by
  rintro _ hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (by simpa only [pow_succ] using hS p (Finset.mem_filter.mp hp).1)

/-- The numerical child requests agree exactly with the existing finite pruning definition. -/
theorem mem_childCodes {L : ℕ} (S : Finset (OutStr (L + 1))) (t : Fin 10) (w : OutStr L) :
    (queryIndex w).val ∈ childCodes (S.image fun v => (queryIndex v).val) t.val ↔
      w ∈ childSet S (Encoding.termDigits t) := by
  constructor
  · intro h
    obtain ⟨q, hq, htail⟩ := Finset.mem_image.mp h
    obtain ⟨hparent, hmatch⟩ := Finset.mem_filter.mp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hparent
    rw [queryIndex_div] at htail
    exact mem_childSet.mpr ⟨v, hv, (contributes_iff_digit t (v 0)).mpr
      (by simpa only [queryIndex_mod] using hmatch),
      (queryIndex_bijective L).injective (Fin.ext htail)⟩
  · intro h
    obtain ⟨v, hv, hc, rfl⟩ := mem_childSet.mp h
    exact Finset.mem_image.mpr ⟨(queryIndex v).val, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩,
        by simpa only [queryIndex_mod] using (contributes_iff_digit t (v 0)).mp hc⟩,
      queryIndex_div v⟩

/-- The whole native child-set specification is the numerical image of the existing child set. -/
theorem childCodes_eq_image {L : ℕ} (S : Finset (OutStr (L + 1))) (t : Fin 10) :
    childCodes (S.image fun w => (queryIndex w).val) t.val =
      (childSet S (Encoding.termDigits t)).image (fun w => (queryIndex w).val) := by
  ext q
  refine ⟨fun hq => ?_, fun hq => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    exact (mem_childCodes S t w).mpr hw⟩
  obtain ⟨w, hw⟩ := (queryIndex_bijective L).surjective ⟨q, childCodes_bounded t.val
    (fun _ hp => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
      exact (queryIndex v).isLt) q hq⟩
  have he : (queryIndex w).val = q := congrArg Fin.val hw
  exact Finset.mem_image.mpr ⟨w, (mem_childCodes S t w).mp (he.symm ▸ hq), he⟩

/-! ### Finite-set invariant of the deduplicating scan -/

/-- Root scans retain every query; child scans retain exactly contributing first digits. -/
def selected (child : Bool) (term code : ℕ) : Prop :=
  if child then code % 10 = 9 ∨ code % 10 = term else True

instance (child : Bool) (term code : ℕ) : Decidable (selected child term code) :=
  inferInstanceAs (Decidable (if child then code % 10 = 9 ∨ code % 10 = term else True))

/-- Child requests discard one digit; root requests keep the supplied complete code. -/
def shortened (child : Bool) (code : ℕ) : ℕ := if child then code / 10 else code

/-- The deduplicated codes selected from the first `k` actual input entries. -/
def scanSet (child : Bool) (term : ℕ) (input : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  ((range k).filter fun i => selected child term (input i)).image
    fun i => shortened child (input i)

/-- No input positions have been visited initially. -/
@[simp]
theorem scanSet_zero (child : Bool) (term : ℕ) (input : ℕ → ℕ) :
    scanSet child term input 0 = ∅ := by simp [scanSet]

/-- A scan step inserts one selected suffix, leaving any previous occurrence deduplicated. -/
theorem scanSet_succ (child : Bool) (term : ℕ) (input : ℕ → ℕ) (k : ℕ) :
    scanSet child term input (k + 1) =
      if selected child term (input k) then
        insert (shortened child (input k)) (scanSet child term input k)
      else scanSet child term input k := by
  by_cases h : selected child term (input k) <;> simp [scanSet, range_add_one, filter_insert, h]

/-- At most one new distinct code is emitted for each processed input word. -/
theorem card_scanSet_le (child : Bool) (term : ℕ) (input : ℕ → ℕ) (k : ℕ) :
    (scanSet child term input k).card ≤ k :=
  (card_image_le.trans (card_filter_le _ _)).trans_eq (card_range k)

/-- Root deduplication computes exactly the image of the input prefix. -/
theorem scanSet_root (term : ℕ) (input : ℕ → ℕ) (k : ℕ) :
    scanSet false term input k = (range k).image input := by
  simp [scanSet, selected, shortened]

/-- A child scan uses the same selected quotient image as the finite pruning specification. -/
theorem scanSet_child (term : ℕ) (input : ℕ → ℕ) (k : ℕ) :
    scanSet true term input k = childCodes ((range k).image input) term := by
  simp only [scanSet, selected, shortened, childCodes, filter_image, image_image,
    Function.comp_def, ↓reduceIte]

/-- Every stored code lies in the concrete destination capacity when each selected source does. -/
theorem scanSet_bounded {child : Bool} {term k capacity : ℕ} {input : ℕ → ℕ}
    (h : ∀ i < k, selected child term (input i) → shortened child (input i) < capacity) :
    ∀ q ∈ scanSet child term input k, q < capacity := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
  exact h i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2

/-! ### Finite trace weight and epoch allowance -/

/-- Weighting each call by its request count plus one pays for scans and fixed controller work. -/
def traceWeight {n : ℕ} (S : Finset (OutStr n)) : ℕ :=
  4096 * (Pruned.totalSize (fun _ => 0) (fun _ => 0) S +
    (Pruned.calls n (fun _ => 0) (fun _ => 0) S).card)

/-- A timestamp budget for a node with `n` levels remaining. A leaf scans no children;
an internal node scans ten children, each of which may use its own recursive budget. -/
def epochAllowance (n : ℕ) : ℕ := 2 * (10 ^ n - 1)

/-- A leaf needs no new child-set timestamp. -/
@[simp]
theorem epochAllowance_zero : epochAllowance 0 = 0 := rfl

/-- Ten fresh child scans and all ten recursive budgets fit in the parent's allowance. -/
theorem epochAllowance_succ (n : ℕ) :
    10 * (1 + epochAllowance n) ≤ epochAllowance (n + 1) := by
  have hp : 1 ≤ (10 : ℕ) ^ n := Nat.one_le_pow n _ (by decide)
  unfold epochAllowance
  rw [pow_succ]
  omega

/-- Every partial traversal of the ten children fits the same concrete timestamp allowance. -/
theorem mul_epochAllowance_le {n k : ℕ} (hk : k ≤ 10) :
    k * (1 + epochAllowance n) ≤ epochAllowance (n + 1) :=
  (Nat.mul_le_mul_right _ hk).trans (epochAllowance_succ n)

/-- The timestamp budget is bounded by twice the original leaf-array size. -/
theorem epochAllowance_le (n : ℕ) : epochAllowance n ≤ 2 * 10 ^ n := by
  unfold epochAllowance
  omega

/-- The weight of the zero-depth root, including the empty-query boundary. -/
theorem traceWeight_zero (S : Finset (OutStr 0)) : traceWeight S = 4096 * (S.card + 1) := by
  simp [traceWeight, Pruned.totalSize, Pruned.calls, Pruned.run]

/-- The existing leaf/passed-set theorem bounds this potential without a runtime assumption. -/
theorem traceWeight_le {n : ℕ} (S : Finset (OutStr n)) :
    traceWeight S ≤ 4096 * (2 * (n + 1) * (leaves S).card + 1) := by
  have hc := Pruned.card_calls_le_totalSize_add_one (fun _ => 0) (fun _ => 0) S
  have hs := Pruned.totalSize_le (fun _ => 0) (fun _ => 0) S
  unfold traceWeight
  nlinarith

/-- One root's scan budget and the weights of exactly its nonempty children. -/
theorem traceWeight_succ {n : ℕ} (S : Finset (OutStr (n + 1))) :
    traceWeight S = 4096 * (S.card + 1) + ∑ lam,
      if (childSet S lam).Nonempty then traceWeight (childSet S lam) else 0 := by
  unfold traceWeight
  rw [Pruned.totalSize_succ, Pruned.card_calls_succ]
  calc
    _ = 4096 * (S.card + 1) +
        4096 * ((∑ lam, if (childSet S lam).Nonempty then
          Pruned.totalSize (sliceAt (fun _ => 0) lam) (sliceAt (fun _ => 0) lam)
            (childSet S lam) else 0) +
          ∑ lam, if (childSet S lam).Nonempty then
            (Pruned.calls n (sliceAt (fun _ => 0) lam) (sliceAt (fun _ => 0) lam)
              (childSet S lam)).card else 0) := by ring
    _ = 4096 * (S.card + 1) + ∑ lam,
        4096 * ((if (childSet S lam).Nonempty then
          Pruned.totalSize (sliceAt (fun _ => 0) lam) (sliceAt (fun _ => 0) lam)
            (childSet S lam) else 0) +
          if (childSet S lam).Nonempty then
            (Pruned.calls n (sliceAt (fun _ => 0) lam) (sliceAt (fun _ => 0) lam)
              (childSet S lam)).card else 0) := by
        rw [← sum_add_distrib, mul_sum]
    _ = _ := by
      apply congrArg (Nat.add (4096 * (S.card + 1)))
      apply sum_congr rfl
      intro lam _
      split_ifs
      · rw [Pruned.totalSize_irrel _ _ (fun _ => 0) (fun _ => 0),
          Pruned.calls_irrel _ _ (fun _ => 0) (fun _ => 0)]
      · simp

/-- Potential contributed by the child subtrees with numerical labels below `k`. This is a
finite sum of mathematical trace weights, not an assumed execution-time bound. -/
def childWeightPrefix {n : ℕ} (S : Finset (OutStr (n + 1))) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if hi : i < 10 then
    if (childSet S (Encoding.termDigits ⟨i, hi⟩)).Nonempty then
      traceWeight (childSet S (Encoding.termDigits ⟨i, hi⟩)) else 0
    else 0

/-- No child potential has been spent before the first term. -/
@[simp]
theorem childWeightPrefix_zero {n : ℕ} (S : Finset (OutStr (n + 1))) :
    childWeightPrefix S 0 = 0 := by simp [childWeightPrefix]

/-- Advancing the native term counter adds exactly the next nonempty child's potential. -/
theorem childWeightPrefix_succ {n : ℕ} (S : Finset (OutStr (n + 1))) (k : Fin 10) :
    childWeightPrefix S (k.val + 1) = childWeightPrefix S k.val +
      if (childSet S (Encoding.termDigits k)).Nonempty then
        traceWeight (childSet S (Encoding.termDigits k)) else 0 := by
  simp only [childWeightPrefix, sum_range_succ, dite_eq_left k.isLt]

/-- After all ten terms, the child-prefix potential is exactly the recursive part of the
existing mathematical trace weight, in the program's unchanged numerical term order. -/
theorem traceWeight_succ_prefix {n : ℕ} (S : Finset (OutStr (n + 1))) :
    traceWeight S = 4096 * (S.card + 1) + childWeightPrefix S 10 := by
  rw [traceWeight_succ]
  congr 1

/-- The complete local controller work fits within the root summand of `traceWeight`.
The terms account for entry, ten scan/push/accumulate pairs, return, and all loop controls.
Empty children use less work than the displayed pair. Child recursive work is separate. -/
theorem node_local_cost_le (N : ℕ) :
    (7 * N + 30) + 10 * ((20 * N + 44) + (31 * N + 31)) + 28 ≤
      4096 * (N + 1) := by omega

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
