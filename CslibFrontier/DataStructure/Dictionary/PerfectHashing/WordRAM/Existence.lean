/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Layout
import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.KWiseIndependent.Reduced

/-!
# Existence and probabilistic seed bounds for Word-RAM FKS multiply-shift tables

This file proves the probabilistic seed-selection guarantees behind Fredman–Komlós–Szemerédi
two-level perfect hashing [FredmanKomlosSzemeredi1984] ([CLRS2009], Section 11.5) instantiated
with Dietzfelbinger's 1-word multiply-shift family
[DietzfelbingerHagerupKatajainenPenttonen1997] (`Cslib.Probability.multiplyShift`):

1. **Top-level seed bound (`toOuterMeasure_bad_topSeed_le`,
   `toOuterMeasure_bad_topSeed_canonical_le`):** For any key set `S ⊆ Fin (2 ^ w₀)` and canonical
   bit-width `M₀ = topBits w₀ n` (`|S| ≤ n`), at most half of the `2 ^ (w₀ - 1)` odd multipliers
   yield squared bucket sizes exceeding `4 * |S|`: when `M₀ = w₀` multiplication by an odd word is
   injective on all of `Fin (2 ^ w₀)` (zero collisions), and otherwise `2 * |S| ≤ 2 ^ M₀` combined
   with `(2 / 2 ^ M₀)`-universality gives expected sum of squares `≤ 2 * |S| - 1`, so Markov's
   inequality bounds the bad probability by `1 / 2`.
2. **Secondary seed bound (`toOuterMeasure_bad_secSeed_le`):** For any bucket `B ⊆ Fin (2 ^ w₀)`
   and canonical bit-width `M = secBits w₀ |B|`, at most half of the `2 ^ (w₀ - 1)` odd multipliers
   fail to be injective on `B` (via `toOuterMeasure_not_injOn_multiplyShiftReduced_le`).
3. **Unconditional existence (`exists_valid_table`):** Every key list `keys : List (Fin (2 ^ w₀))`
   (`0 < w₀`) admits a valid concrete `w`-bit FKS table `T : Table w₀` occupying at most
   `28 * keys.length + 6` machine words.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.toOuterMeasure_bad_topSeed_le`,
  `toOuterMeasure_bad_topSeed_canonical_le`, `exists_good_topSeed`: top-level `≤ 1 / 2` failure
  bound and seed existence for `∑ b_j² ≤ 4 n`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.toOuterMeasure_bad_secSeed_le`,
  `exists_good_secSeed`: secondary `≤ 1 / 2` failure bound and collision-free seed existence.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.exists_valid_table`: every key list in
  `Fin (2 ^ w₀)` (`0 < w₀`) admits a valid `Table w₀` of word size at most `28 * n + 6`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.Probability
open scoped ENNReal

/-- If an event has outer measure at most `1 / 2` under a PMF, some outcome avoids it. -/
private theorem exists_not_mem_of_toOuterMeasure_le_half {α : Type*} (μ : PMF α) {s : Set α}
    (hs : μ.toOuterMeasure s ≤ 2⁻¹) : ∃ a, a ∉ s := by
  by_contra hno
  push Not at hno
  have hone : μ.toOuterMeasure s = 1 :=
    (μ.toOuterMeasure_apply_eq_one_iff s).mpr fun a _ => hno a
  rw [hone] at hs
  exact absurd hs (not_le.mpr (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))

/-! ### Top-level seed guarantee (`∑ b_j² ≤ 4 |S|`) -/

/-- **Top-level multiply-shift Markov bound**: for `0 < w₀`, `S : Finset (Fin (2 ^ w₀))`, and any
`M₀ ≤ w₀` with either `M₀ = w₀` or `2 * |S| ≤ 2 ^ M₀`, a uniform odd multiplier exceeds
`∑ b_j² ≤ 4 * |S|` with probability at most `1 / 2`. -/
theorem toOuterMeasure_bad_topSeed_le {w₀ M₀ : ℕ} (hw₀ : 0 < w₀) (hM₀ : M₀ ≤ w₀)
    (S : Finset (Fin (2 ^ w₀))) (hcap : M₀ = w₀ ∨ 2 * S.card ≤ 2 ^ M₀) :
    (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure
      {b | 4 * S.card < ∑ j : Fin (2 ^ M₀),
        (S.filter fun x => multiplyShift w₀ M₀ b x = j.val).card ^ 2} ≤ 2⁻¹ := by
  let h : Fin (2 ^ (w₀ - 1)) → Fin (2 ^ w₀) → Fin (2 ^ M₀) := fun b x =>
    ⟨multiplyShift w₀ M₀ b x,
      Nat.div_lt_of_lt_mul <| by
        rw [← pow_add, Nat.sub_add_cancel hM₀]
        exact Nat.mod_lt _ (by positivity)⟩
  have hfilt : ∀ b (j : Fin (2 ^ M₀)),
      (S.filter fun x => multiplyShift w₀ M₀ b x = j.val) = S.filter fun x => h b x = j := by
    intro b j; ext x; simp [h, Fin.ext_iff]
  simp_rw [hfilt]
  rcases hcap with hEq | hle
  · subst hEq
    have hempty : {b : Fin (2 ^ (M₀ - 1)) |
        4 * S.card < ∑ j : Fin (2 ^ M₀), (S.filter fun x => h b x = j).card ^ 2} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hinj : Function.Injective (h b) := fun x y hxy =>
        injective_multiplyShiftReduced_of_le (le_refl (2 ^ M₀)) le_rfl b
          (Fin.ext (by simpa [h, multiplyShift] using congrArg Fin.val hxy))
      rw [sum_card_filter_sq, orderedCollisionCount_eq_zero_iff.mpr hinj.injOn, add_zero]
      omega
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  · have huniv : IsUniversalHash (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))) h (2 / 2 ^ M₀) := by
      intro x y hxy
      have hset : {b | h b x = h b y} =
          {b | multiplyShift w₀ M₀ b x = multiplyShift w₀ M₀ b y} := by
        ext b; simp [h, Fin.ext_iff]
      rw [hset]
      exact isUniversalHash_multiplyShift hw₀ hM₀ x y hxy
    refine huniv.toOuterMeasure_four_mul_lt_sum_card_filter_sq_le S ?_
    rw [mul_div_assoc']
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast (show S.card * 2 ≤ 2 ^ M₀ by omega)

/-- Specialization of `toOuterMeasure_bad_topSeed_le` to the canonical bit-width `topBits w₀ n`
whenever `S.card ≤ n`. -/
theorem toOuterMeasure_bad_topSeed_canonical_le {w₀ n : ℕ} (hw₀ : 0 < w₀)
    {S : Finset (Fin (2 ^ w₀))} (hcard : S.card ≤ n) :
    (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure
      {b | 4 * S.card < ∑ j : Fin (2 ^ topBits w₀ n),
        (S.filter fun x => multiplyShift w₀ (topBits w₀ n) b x = j.val).card ^ 2} ≤ 2⁻¹ := by
  refine toOuterMeasure_bad_topSeed_le hw₀ (topBits_le w₀ n) S ?_
  rcases le_or_gt w₀ (Nat.clog 2 (2 * n)) with hle | hlt
  · exact Or.inl (min_eq_left hle)
  · right
    rw [topBits, min_eq_right hlt.le]
    exact (Nat.mul_le_mul_left 2 hcard).trans (Nat.le_pow_clog (by decide) (2 * n))

/-- Every key set `S` of size at most `n` admits a top-level multiply-shift seed into
`2 ^ topBits w₀ n` buckets with squared bucket sizes summing to at most `4 * |S|`. -/
theorem exists_good_topSeed {w₀ n : ℕ} (hw₀ : 0 < w₀) {S : Finset (Fin (2 ^ w₀))}
    (hcard : S.card ≤ n) :
    ∃ b : Fin (2 ^ (w₀ - 1)),
      ∑ j : Fin (2 ^ topBits w₀ n),
        (S.filter fun x => multiplyShift w₀ (topBits w₀ n) b x = j.val).card ^ 2 ≤ 4 * S.card := by
  obtain ⟨b, hb⟩ := exists_not_mem_of_toOuterMeasure_le_half _
    (toOuterMeasure_bad_topSeed_canonical_le hw₀ hcard)
  exact ⟨b, not_lt.mp hb⟩

/-! ### Secondary seed guarantee (injective on each bucket) -/

/-- **Secondary multiply-shift injectivity bound**: for `0 < w₀` and any bucket
`B : Finset (Fin (2 ^ w₀))`, a uniform odd multiplier into `2 ^ secBits w₀ B.card` slots fails to
be injective on `B` with probability at most `1 / 2`. -/
theorem toOuterMeasure_bad_secSeed_le {w₀ : ℕ} (hw₀ : 0 < w₀) (B : Finset (Fin (2 ^ w₀))) :
    (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure
      {b | ¬ Set.InjOn (multiplyShift w₀ (secBits w₀ B.card) b) (B : Set (Fin (2 ^ w₀)))} ≤
      2⁻¹ := by
  rcases le_or_gt B.card 1 with h1 | h2
  · have hempty : {b : Fin (2 ^ (w₀ - 1)) |
        ¬ Set.InjOn (multiplyShift w₀ (secBits w₀ B.card) b) (B : Set (Fin (2 ^ w₀)))} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact fun x hx y hy _ => Finset.card_le_one.mp h1 x hx y hy
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  · set R := Nat.clog 2 (2 * B.card * (B.card - 1))
    have hsub_eq : w₀ - R = w₀ - secBits w₀ B.card := by
      unfold secBits
      rcases le_or_gt w₀ R with hle | hlt
      · rw [min_eq_left hle, Nat.sub_eq_zero_of_le hle, Nat.sub_self]
      · rw [min_eq_right hlt.le]
    have hset : {b : Fin (2 ^ (w₀ - 1)) |
          ¬ Set.InjOn (multiplyShift w₀ (secBits w₀ B.card) b) (B : Set (Fin (2 ^ w₀)))} =
        {b | ¬ Set.InjOn (multiplyShiftReduced (2 ^ w₀) w₀ R b) (B : Set (Fin (2 ^ w₀)))} := by
      ext b
      simp only [Set.mem_ofPred_eq, not_iff_not]
      have heq : ∀ x : Fin (2 ^ w₀),
          (multiplyShiftReduced (2 ^ w₀) w₀ R b x).val =
            multiplyShift w₀ (secBits w₀ B.card) b x := fun x => by
        simp only [val_multiplyShiftReduced, multiplyShift, hsub_eq]
      constructor <;> intro hinj x hx y hy hxy
      · exact hinj hx hy (by rw [← heq x, ← heq y, hxy])
      · exact hinj hx hy (Fin.ext (by rw [heq x, heq y, hxy]))
    rw [hset]
    refine (toOuterMeasure_not_injOn_multiplyShiftReduced_le hw₀ le_rfl B).trans ?_
    rw [ENNReal.le_inv_iff_mul_le, mul_comm, mul_div_assoc']
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast (show 2 * (B.card * (B.card - 1)) ≤ 2 ^ R by
      have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * B.card * (B.card - 1))
      linarith)

/-- Every bucket `B : Finset (Fin (2 ^ w₀))` admits a multiply-shift seed into
`2 ^ secBits w₀ B.card` slots that is injective on `B`. -/
theorem exists_good_secSeed {w₀ : ℕ} (hw₀ : 0 < w₀) (B : Finset (Fin (2 ^ w₀))) :
    ∃ b : Fin (2 ^ (w₀ - 1)),
      Set.InjOn (multiplyShift w₀ (secBits w₀ B.card) b) (B : Set (Fin (2 ^ w₀))) := by
  obtain ⟨b, hb⟩ := exists_not_mem_of_toOuterMeasure_le_half _ (toOuterMeasure_bad_secSeed_le hw₀ B)
  exact ⟨b, not_not.mp hb⟩

/-! ### Unconditional existence of a valid linear-space Word-RAM FKS table -/

/-- **Existence of a valid `w`-bit Word-RAM FKS table**: for any universe bit-width `w₀ > 0` and
any key list `keys : List (Fin (2 ^ w₀))`, there exists a valid concrete multiply-shift table
`T : Table w₀` with `T.topBits = topBits w₀ keys.length` occupying at most `28 * keys.length + 6`
machine words. -/
theorem exists_valid_table {w₀ : ℕ} (hw₀ : 0 < w₀) (keys : List (Fin (2 ^ w₀))) :
    ∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
      T.wordSize keys ≤ spaceBound keys.length := by
  set M₀ := topBits w₀ keys.length
  obtain ⟨b₀, hb₀⟩ := exists_good_topSeed hw₀ (List.toFinset_card_le keys)
  let buck : Fin (2 ^ M₀) → Finset (Fin (2 ^ w₀)) := fun j =>
    keys.toFinset.filter fun x => multiplyShift w₀ M₀ b₀ x = j.val
  have hsec : ∀ j : Fin (2 ^ M₀), ∃ b : Fin (2 ^ (w₀ - 1)),
      Set.InjOn (multiplyShift w₀ (secBits w₀ (buck j).card) b) (buck j : Set (Fin (2 ^ w₀))) :=
    fun j => exists_good_secSeed hw₀ (buck j)
  choose bSec hbSec using hsec
  let T : Table w₀ :=
    { topBits := M₀
      topBits_le := topBits_le w₀ keys.length
      topSeed := b₀
      secBits := fun j => secBits w₀ (buck j).card
      secBits_le := fun j => secBits_le w₀ (buck j).card
      secSeed := bSec }
  have hbuck_eq : ∀ j, T.bucket keys j = buck j := fun j => by
    ext x; simp [Table.bucket, Table.topHash, T, buck, Fin.ext_iff]
  have hvalid : T.Valid keys :=
    { topBuckets_le := two_pow_topBits_le w₀ keys.length
      sum_sq_le := by
        simp_rw [hbuck_eq]
        exact hb₀.trans (Nat.mul_le_mul_left 4 (List.toFinset_card_le keys))
      secWidth_le := fun j hj => by
        rw [hbuck_eq] at hj ⊢
        exact two_pow_secBits_le hj
      secondaryInjective := fun j x hx y hy hxy => by
        rw [Finset.mem_coe, hbuck_eq] at hx hy
        exact hbSec j hx hy (congrArg Fin.val hxy) }
  exact ⟨T, hvalid, rfl, T.wordSize_le_of_valid hvalid⟩

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
