/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.BinPacking.FirstFit
public import CslibFrontier.Algorithms.Lean.BinPacking.NextFit
public import CslibFrontier.Computability.PCP.Approximation.BinPacking
public import CslibFrontier.Computability.Complexity.Problems.BinPacking

/-!
# Bin packing examples

These kernel-checked examples (using no `native_decide`) exercise:

1. Next Fit and First Fit on small instances, where First Fit packs better than Next Fit.
2. Packings that hold and fail (`IsPacking`), including a missing item and an overfull bin.
3. Tightness of the bounds `length_nextFit_lt` and `length_firstFit_lt`: instances with
   `NF = FF = 2 * OPT - 1`.
4. The hypotheses of `P_eq_NP_of_binPacking_approx`: an exact, not necessarily polynomial-time,
   algorithm satisfies them, while First Fit violates the ratio hypothesis. A polynomial-time
   algorithm satisfying them gives `P = NP`, so no unconditional witness is expected.
5. The decision problem `BinPacking`: a packed and an unpackable instance, the encodings, and the
   reductions from 3-partition and partition on small instances.
-/

public section

namespace CslibFrontierTests.BinPackingApprox

open Cslib.Algorithms.Lean.BinPacking Cslib.Complexity Cslib.Complexity.BinPacking
  Turing.MultiTapeTM

/-! ### 1. Next Fit and First Fit -/

example : nextFit 10 [6, 5, 4, 5] = [[6], [5, 4], [5]] := by decide

example : firstFit 10 [6, 5, 4, 5] = [[6, 4], [5, 5]] := by decide

example : nextFit 10 [] = [] ∧ firstFit 10 [] = [] := by decide

/-- Next Fit returns a packing. -/
example : IsPacking 10 [6, 5, 4, 5] (nextFit 10 [6, 5, 4, 5]) :=
  isPacking_nextFit (by decide)

/-- First Fit returns a packing. -/
example : IsPacking 10 [6, 5, 4, 5] (firstFit 10 [6, 5, 4, 5]) :=
  isPacking_firstFit (by decide)

/-! ### 2. Packings that hold and fail -/

example : IsPacking 10 [6, 5, 4, 5] [[5, 5], [6, 4]] :=
  ⟨by decide, by decide⟩

/-- A list of bins that misses an item is not a packing. -/
example : ¬ IsPacking 10 [6, 5, 4, 5] [[5, 5], [6]] := fun h => by
  have := h.perm.length_eq
  simp at this

/-- A list of bins with an overfull bin is not a packing. -/
example : ¬ IsPacking 10 [6, 5, 4, 5] [[6, 5], [4, 5]] := fun h => by
  have := h.sum_le [6, 5] (by simp)
  simp at this

/-- An item larger than the capacity has no packing. -/
example : ¬ ∃ bins, IsPacking 10 [11] bins := by
  rw [exists_isPacking_iff]
  simp

/-! ### 3. Tightness of the `2 * OPT - 1` bounds -/

/-- Next Fit uses `3 = 2 * 2 - 1` bins on an instance with a packing into `2` bins. -/
example : IsPacking 2 [1, 2, 1] [[1, 1], [2]] ∧ (nextFit 2 [1, 2, 1]).length = 3 :=
  ⟨⟨by decide, by decide⟩, by decide⟩

/-- First Fit uses `3 = 2 * 2 - 1` bins on an instance with a packing into `2` bins. -/
example : IsPacking 6 [1, 1, 5, 5] [[1, 5], [1, 5]] ∧ (firstFit 6 [1, 1, 5, 5]).length = 3 :=
  ⟨⟨by decide, by decide⟩, by decide⟩

/-! ### 4. The hypotheses and encoding of the hardness theorem -/

/-- `encBinPacking` preserves the former pair encoding `(items, capacity)` word-for-word. -/
example (x : BinPackingInstance) :
    encBinPacking x = encProd (encList encNat) encNat (x.items, x.capacity) := rfl

open Classical in
/-- An exact bin-packing algorithm: a packing with the fewest bins, when one exists. It is not
claimed to be polynomial-time. -/
noncomputable def exactPacking (x : BinPackingInstance) : List (List ℕ) :=
  if h : ∃ m bins, IsPacking x.capacity x.items bins ∧ bins.length = m then
    Classical.choose (Nat.find_spec h)
  else []

/-- The exact algorithm satisfies the validity and ratio hypotheses of
`Cslib.Complexity.P_eq_NP_of_binPacking_approx`, so they are consistent. -/
example :
    (∀ x : BinPackingInstance, (∀ a ∈ x.items, a ≤ x.capacity) →
      IsPacking x.capacity x.items (exactPacking x)) ∧
    ∀ (x : BinPackingInstance) Q, x.items ≠ [] → IsPacking x.capacity x.items Q →
      2 * (exactPacking x).length < 3 * Q.length := by
  classical
  have hspec : ∀ (x : BinPackingInstance) (h : ∃ m bins, IsPacking x.capacity x.items bins ∧
      bins.length = m),
      IsPacking x.capacity x.items (exactPacking x) ∧ (exactPacking x).length = Nat.find h := by
    intro x h
    unfold exactPacking
    split
    next h' => exact Classical.choose_spec (Nat.find_spec h')
    next h' => exact absurd h h'
  refine ⟨fun x hx => ?_, fun x Q hx hQ => ?_⟩
  · obtain ⟨bins, hbins⟩ := exists_isPacking_iff.2 hx
    exact (hspec x ⟨_, bins, hbins, rfl⟩).1
  · have h : ∃ m bins, IsPacking x.capacity x.items bins ∧ bins.length = m := ⟨_, Q, hQ, rfl⟩
    have hmin : Nat.find h ≤ Q.length := Nat.find_min' h ⟨Q, hQ, rfl⟩
    have hQ0 : 0 < Q.length := List.length_pos_iff.2 (hQ.ne_nil hx)
    rw [(hspec x h).2]
    omega

/-- First Fit violates the ratio hypothesis of `Cslib.Complexity.P_eq_NP_of_binPacking_approx`. -/
example : ¬ (2 * (firstFit 6 [1, 1, 5, 5]).length < 3 * [[1, 5], [1, 5]].length) := by decide

/-! ### 5. The decision problem -/

/-- The decision instance is the bin-packing instance followed by the number of bins. -/
example (x : BinPackingDecisionInstance) :
    encBinPackingDecision x = encProd encBinPacking encNat (x.packing, x.bins) := rfl

example (x : BinPackingDecisionInstance) :
    encBinPackingDecisionUnary x = encProd encBinPackingUnary encUnary (x.packing, x.bins) := rfl

/-- Items `3, 3, 4` fill one bin of capacity `10`. -/
example : (⟨⟨[3, 3, 4], 10⟩, 1⟩ : BinPackingDecisionInstance) ∈ BinPacking :=
  ⟨[[3, 3, 4]], ⟨by decide, by decide⟩, le_rfl⟩

/-- They do not fit into one bin of capacity `9`: the volume bound. -/
example : (⟨⟨[3, 3, 4], 9⟩, 1⟩ : BinPackingDecisionInstance) ∉ BinPacking := by
  rintro ⟨Q, hQ, hlen⟩
  have h := hQ.sum_le_mul_length
  simp only [List.sum_cons, List.sum_nil] at h hlen
  omega

/-- Nor with assignments: every item goes into bin `0`, which overflows. -/
example : (⟨⟨[3, 3, 4], 9⟩, 1⟩ : BinPackingDecisionInstance) ∉ BinPacking := by
  rw [BinPacking.mem_iff]
  rintro ⟨f, hf, hload⟩
  have h := hload 0
  rw [load_congr (g := fun _ => 0) fun i hi => Nat.lt_one_iff.1 (hf i hi)] at h
  exact absurd h (by decide)

/-- Several items may share a bin, and bins may stay empty: four items in three bins. -/
example : (⟨⟨[3, 3, 2, 2], 5⟩, 3⟩ : BinPackingDecisionInstance) ∈ BinPacking := by
  refine BinPacking.mem_iff.2 ⟨fun i => if i = 0 ∨ i = 2 then 0 else 1,
    fun i _ => by dsimp only; split <;> omega, fun b => ?_⟩
  obtain rfl | rfl | hb : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
  · decide
  · decide
  · rw [load_eq_zero fun i _ => by split <;> omega]
    exact Nat.zero_le _

/-- A valid 3-partition instance keeps its numbers: one group of target `10`. -/
example : ThreePartition.toBinPacking ⟨[3, 3, 4], 1, 10⟩ = ⟨⟨[3, 3, 4], 10⟩, 1⟩ := by decide

/-- An invalid one (`1` is not above `6 / 4`) goes to one item of size `2` in one bin of
capacity `1`. -/
example : ThreePartition.toBinPacking ⟨[1, 2, 3], 1, 6⟩ = ⟨⟨[2], 1⟩, 1⟩ := by decide

example : (ThreePartition.toBinPacking ⟨[1, 2, 3], 1, 6⟩).Positive :=
  ThreePartition.toBinPacking_positive _

/-- The partition reduction doubles the numbers and takes two bins of the original total. -/
example : Partition.toBinPacking [1, 2, 3] = ⟨⟨[2, 4, 6], 6⟩, 2⟩ := rfl

/-- `[1, 2, 3]` splits into `[3]` and `[1, 2]`, so its image packs into two bins. -/
example : Partition.toBinPacking [1, 2, 3] ∈ BinPacking :=
  (Partition.toBinPacking_mem_iff _).2 (mem_Partition_iff_sublist.2 ⟨[3], by decide, rfl⟩)

end CslibFrontierTests.BinPackingApprox
