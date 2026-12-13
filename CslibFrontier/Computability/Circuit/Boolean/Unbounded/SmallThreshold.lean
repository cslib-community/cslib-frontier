/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.FinsetGates
import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.LinearHash
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unbounded fan-in formulas for small thresholds

`smallThreshold t g L wire` is a formula of depth `2 L + 2` over the unbounded fan-in basis that
says whether at least `t` of the inputs `x (wire i)`, `i : ι`, are true, whenever
`2 t ^ 2 + 2 ≤ g ^ L`. It has at most `(2 t ^ 2 + 2) (|ι| + 1) ((t + 1) ^ g (g + 2)) ^ L + 1`
gates, which is `|ι| ^ (1 + o(1))` for a constant `L`, `t` polylogarithmic in `|ι|` and
`g ≈ √(log |ι|)`.

The formula is a disjunction over the linear hash maps `u` from the positions to a prime
`p = O(t ^ 2)` (`Cslib.linearHash`): some `u` is injective on any `t` true positions. Under `u`,
the formula asks whether at least `t` of the `p` buckets contain a true input, by an OR of ANDs
tree of arity `g` and height `L` that distributes the count over blocks of buckets.

This is not the sharpest construction: by [Håstad, Wegener, Wurm and Yi][HastadWegenerWurmYi1994],
`n ^ o(1)` gates suffice for thresholds up to `(log n) ^ c` in constant depth (see
[Oliveira and Santhanam, Lemma 34][OliveiraSanthanam2018]).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.smallThreshold`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.eval_smallThreshold_eq_true_iff`: it computes the threshold.
* `Cslib.Circuits.Boolean.Unbounded.size_smallThreshold_le`,
  `Cslib.Circuits.Boolean.Unbounded.depth_smallThreshold_le`: its size and depth.

## References

* [J. Håstad, I. Wegener, N. Wurm, S.-Z. Yi, *Optimal depth, very small size circuits for
  symmetrical functions in AC⁰*][HastadWegenerWurmYi1994]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Finset

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-! ### Counting in blocks -/

private theorem sum_range_mul (f : ℕ → ℕ) (g len : ℕ) :
    ∑ i ∈ range (g * len), f i = ∑ h : Fin g, ∑ i ∈ range len, f (h * len + i) := by
  induction g with
  | zero => simp
  | succ g ih => rw [add_one_mul, sum_range_add, ih, Fin.sum_univ_castSucc]; rfl

private theorem min_sum_le_sum_min {κ : Type*} (s : Finset κ) (f : κ → ℕ) (j : ℕ) :
    min j (∑ a ∈ s, f a) ≤ ∑ a ∈ s, min (f a) j := by
  by_cases h : ∃ a ∈ s, j ≤ f a
  · obtain ⟨a, ha, hj⟩ := h
    exact (min_le_left _ _).trans ((le_min hj le_rfl).trans
      (single_le_sum (f := fun a => min (f a) j) (fun _ _ => Nat.zero_le _) ha))
  · push Not at h
    exact (min_le_right _ _).trans_eq (sum_congr rfl fun a ha => (min_eq_left (h a ha).le).symm)

/-! ### The tree over blocks of leaves -/

/-- Whether at least `j` of the leaves `a, …, a + g ^ L - 1` are true: at height `L + 1`, some
distribution of the count over `g` blocks of `g ^ L` leaves is met by every block. -/
private noncomputable def blockThreshold (leaf : ℕ → Formula signature N) (g : ℕ) :
    ℕ → ℕ → ℕ → Formula signature N
  | 0, a, j =>
    if j = 0 then .gate (.and 0) Fin.elim0 else if j = 1 then leaf a else .gate (.or 0) Fin.elim0
  | L + 1, a, j => orOver univ fun c : Fin g → Fin (j + 1) =>
    if j ≤ ∑ h, (c h : ℕ) then
      andOver univ fun h : Fin g => blockThreshold leaf g L (a + h * g ^ L) (c h)
    else .gate (.or 0) Fin.elim0

private theorem eval_blockThreshold_eq_true_iff (leaf : ℕ → Formula signature N) (g : ℕ)
    (x : Fin N → Bool) (L a j : ℕ) :
    (blockThreshold leaf g L a j).eval interpretation x = true ↔
      j ≤ ∑ i ∈ range (g ^ L), ((leaf (a + i)).eval interpretation x).toNat := by
  induction L generalizing a j with
  | zero =>
    rw [blockThreshold, pow_zero, sum_range_one, add_zero]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      cases (leaf a).eval interpretation x <;> simp
    · have := Bool.toNat_le ((leaf a).eval interpretation x)
      simp only [Formula.eval_gate, interpretation_or, decide_eq_true_eq, IsEmpty.exists_iff,
        false_iff, not_le]
      omega
  | succ L ih =>
    have hblock : ∑ i ∈ range (g ^ (L + 1)), ((leaf (a + i)).eval interpretation x).toNat =
        ∑ h : Fin g, ∑ i ∈ range (g ^ L),
          ((leaf (a + h * g ^ L + i)).eval interpretation x).toNat := by
      rw [pow_succ', sum_range_mul]
      simp only [add_assoc]
    rw [blockThreshold, eval_orOver_eq_true_iff, hblock]
    constructor
    · rintro ⟨c, -, hc⟩
      split_ifs at hc with hj
      · rw [eval_andOver_eq_true_iff] at hc
        exact hj.trans (sum_le_sum fun h _ => (ih _ _).1 (hc h (mem_univ _)))
      · simp at hc
    · intro hj
      refine ⟨fun h => ⟨min (∑ i ∈ range (g ^ L),
        ((leaf (a + h * g ^ L + i)).eval interpretation x).toNat) j, by omega⟩, mem_univ _, ?_⟩
      rw [ite_eq_left ((le_min le_rfl hj).trans (min_sum_le_sum_min _ _ _)),
        eval_andOver_eq_true_iff]
      exact fun h _ => (ih _ _).2 (min_le_left _ _)

private theorem size_blockThreshold_le {leaf : ℕ → Formula signature N}
    (hleaf : ∀ b, (leaf b).size ≤ 1) {t g : ℕ} (L a : ℕ) {j : ℕ} (hj : j ≤ t) :
    (blockThreshold leaf g L a j).size ≤ ((t + 1) ^ g * (g + 2)) ^ L := by
  induction L generalizing a j with
  | zero =>
    rw [blockThreshold, pow_zero]
    split_ifs
    · exact le_of_eq rfl
    · exact hleaf a
    · exact le_of_eq rfl
  | succ L ih =>
    set τ := ((t + 1) ^ g * (g + 2)) ^ L with hτ
    have hτ1 : 1 ≤ τ := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
    have hbranch (c : Fin g → Fin (j + 1)) : (if j ≤ ∑ h, (c h : ℕ) then
        andOver univ fun h : Fin g => blockThreshold leaf g L (a + h * g ^ L) (c h)
        else .gate (.or 0) Fin.elim0).size ≤ g * τ + 1 := by
      split_ifs
      · rw [size_andOver]
        refine Nat.succ_le_succ ((sum_le_card_nsmul _ _ τ fun h _ => ?_).trans_eq (by simp))
        exact ih _ (by have := (c h).isLt; omega)
      · exact Nat.succ_le_succ (Nat.zero_le _)
    rw [blockThreshold, size_orOver, pow_succ', ← hτ]
    have hsum := (sum_le_card_nsmul univ _ _ fun c _ => hbranch c).trans_eq
      (show _ = (j + 1) ^ g * (g * τ + 1) by simp)
    have hpow : (j + 1) ^ g ≤ (t + 1) ^ g := Nat.pow_le_pow_left (by omega) _
    have h1 : 1 ≤ (t + 1) ^ g := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ (t + 1) ^ g * (g * τ + 1) + (t + 1) ^ g * 1 :=
          Nat.add_le_add (hsum.trans (Nat.mul_le_mul_right _ hpow)) (by omega)
      _ = (t + 1) ^ g * (g * τ + 2) := by ring
      _ ≤ (t + 1) ^ g * ((g + 2) * τ) := Nat.mul_le_mul_left _ (by rw [add_mul]; omega)
      _ = _ := by ring

private theorem depth_blockThreshold_le {leaf : ℕ → Formula signature N}
    (hleaf : ∀ b, (leaf b).depth ≤ 1) (g L a j : ℕ) :
    (blockThreshold leaf g L a j).depth ≤ 2 * L + 1 := by
  induction L generalizing a j with
  | zero =>
    rw [blockThreshold]
    split_ifs
    · exact le_of_eq rfl
    · exact hleaf a
    · exact le_of_eq rfl
  | succ L ih =>
    rw [blockThreshold]
    refine depth_orOver_le (D := 2 * L + 2) fun c _ => ?_
    split_ifs
    · exact depth_andOver_le fun h _ => ih _ _
    · exact Nat.succ_le_succ (Nat.zero_le _)

/-! ### Thresholds through hashing -/

/-- A prime between `t ^ 2 + 2` and `2 t ^ 2 + 2`, by Bertrand's postulate. -/
private noncomputable def thresholdPrime (t : ℕ) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul (t ^ 2 + 1) (Nat.succ_ne_zero _)).choose

private theorem thresholdPrime_spec (t : ℕ) :
    (thresholdPrime t).Prime ∧ t ^ 2 + 1 < thresholdPrime t ∧ thresholdPrime t ≤ 2 * (t ^ 2 + 1) :=
  (Nat.exists_prime_lt_and_le_two_mul (t ^ 2 + 1) (Nat.succ_ne_zero _)).choose_spec

private instance (t : ℕ) : Fact (thresholdPrime t).Prime := ⟨(thresholdPrime_spec t).1⟩

/-- Whether bucket `b` of the hash map `u` on the positions holds a true input. -/
private noncomputable def bucketOr (wire : ι → Fin N) (u : ℕ → ℕ) (b : ℕ) : Formula signature N :=
  orOver {i | u (Fintype.equivFin ι i) = b} fun i => .input (wire i)

private theorem eval_bucketOr_eq_true_iff (wire : ι → Fin N) (u : ℕ → ℕ) (b : ℕ)
    (x : Fin N → Bool) :
    (bucketOr wire u b).eval interpretation x = true ↔
      ∃ i, u (Fintype.equivFin ι i) = b ∧ x (wire i) = true := by
  simp [bucketOr, eval_orOver_eq_true_iff]

/-- **A formula for a small threshold**: some linear hash map to the buckets below a prime
`O(t ^ 2)` leaves at least `t` buckets with a true input, counted by a tree of arity `g` and
height `L`. -/
noncomputable def smallThreshold (t g L : ℕ) (wire : ι → Fin N) : Formula signature N :=
  orOver (linearHash (thresholdPrime t) (Fintype.card ι + 1)) fun u =>
    blockThreshold (bucketOr wire u) g L 0 t

/-- **Small thresholds.** With `2 t ^ 2 + 2 ≤ g ^ L`, `smallThreshold t g L wire` is true exactly
when at least `t` of the inputs `x (wire i)` are. -/
theorem eval_smallThreshold_eq_true_iff {t g L : ℕ} (hg : 2 * t ^ 2 + 2 ≤ g ^ L)
    (wire : ι → Fin N) (x : Fin N → Bool) :
    (smallThreshold t g L wire).eval interpretation x = true ↔
      t ≤ #{i | x (wire i) = true} := by
  classical
  obtain ⟨-, hlow, hhigh⟩ := thresholdPrime_spec t
  have hcount (u : ℕ → ℕ) :
      ∑ b ∈ range (g ^ L), ((bucketOr wire u (0 + b)).eval interpretation x).toNat =
        #{b ∈ range (g ^ L) | ∃ i, u (Fintype.equivFin ι i) = b ∧ x (wire i) = true} := by
    rw [card_filter]
    refine sum_congr rfl fun b _ => ?_
    rw [zero_add, ← if_congr (eval_bucketOr_eq_true_iff wire u b x) rfl rfl]
    cases (bucketOr wire u b).eval interpretation x <;> rfl
  simp only [smallThreshold, eval_orOver_eq_true_iff, eval_blockThreshold_eq_true_iff, hcount]
  constructor
  · rintro ⟨u, -, h⟩
    refine h.trans ((card_le_card fun b hb => ?_).trans
      (card_image_le (f := fun i => u (Fintype.equivFin ι i)) (s := {i | x (wire i) = true})))
    obtain ⟨-, i, hi, hx⟩ := mem_filter.1 hb
    exact mem_image.2 ⟨i, by simpa using hx, hi⟩
  · intro h
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
    set e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
    have hS : #(T.image e) = t := by
      rw [card_image_of_injective _ (show Function.Injective e from
        Fin.val_injective.comp (Fintype.equivFin ι).injective), hTc]
    have hsub : T.image e ⊆ range (Fintype.card ι + 1) := fun a ha => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      exact mem_range.2 ((Fintype.equivFin ι i).isLt.trans (Nat.lt_succ_self _))
    have hoff : #(T.image e).offDiag < thresholdPrime t := by
      rw [offDiag_card, hS]
      rw [pow_two] at hlow
      omega
    obtain ⟨u, hu, hinj⟩ := exists_injOn_linearHash hsub hoff
    refine ⟨u, hu, hS.symm.trans_le ((card_image_of_injOn hinj).symm.trans_le
      (card_le_card fun b hb => ?_))⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact mem_filter.2 ⟨mem_range.2 ((linearHash_lt hu _).trans_le (by omega)), i, rfl,
      (mem_filter.1 (hT hi)).2⟩

/-- The size of `smallThreshold`. -/
theorem size_smallThreshold_le (t g L : ℕ) (wire : ι → Fin N) :
    (smallThreshold t g L wire).size ≤
      (2 * t ^ 2 + 2) * (Fintype.card ι + 1) * ((t + 1) ^ g * (g + 2)) ^ L + 1 := by
  rw [smallThreshold, size_orOver]
  refine Nat.succ_le_succ ((sum_le_card_nsmul _ _ (((t + 1) ^ g * (g + 2)) ^ L) fun u _ => ?_).trans
    (Nat.mul_le_mul_right _ ((card_linearHash_le (Nat.succ_ne_zero _)).trans
      (Nat.mul_le_mul_right _ ((thresholdPrime_spec t).2.2.trans_eq (by ring))))))
  refine size_blockThreshold_le (fun b => ?_) L 0 le_rfl
  simp [bucketOr, size_orOver]

/-- `smallThreshold` has depth at most `2 L + 2`. -/
theorem depth_smallThreshold_le (t g L : ℕ) (wire : ι → Fin N) :
    (smallThreshold t g L wire).depth ≤ 2 * L + 2 := by
  refine depth_orOver_le fun u _ => depth_blockThreshold_le (fun b => ?_) g L 0 t
  exact depth_orOver_le (D := 0) fun _ _ => le_rfl

end Cslib.Circuits.Boolean.Unbounded
