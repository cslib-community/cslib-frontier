/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Littlewood–Offord Anti-Concentration for `2`-Lacunary Weights

Proves scale-invariant `2`-lacunary (`2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|`) exponential
anti-concentration `≤ 2 ^ |ι| / 2 ^ #S` for Boolean linear forms
(`card_filter_sum_bool_le_of_twoLacunary`) and the geometric strict-rank sum bound
`∑ i ∈ S, 1 / 2 ^ #{j ∈ S | |a i| < |a j|} ≤ 2` (`sum_inv_two_pow_strictRank_le`), improving
Erdős–Littlewood–Offord (`1 / √(#S + 1)` and `2 √#S`) in the lacunary regime.

## References

* P. Erdős, *On a lemma of Littlewood and Offord* [Erdos1945].
-/

public section
namespace Cslib.Combinatorics.LittlewoodOfford
open Finset

/-- For `2`-lacunary positive magnitudes on `A` with lower bound `δ`, the sum of weights strictly
below `|a i|` is at most `|a i| - δ`. -/
theorem sum_lt_le_sub_of_twoLacunary {ι : Type*} (a : ι → ℝ) (A : Finset ι)
    {δ : ℝ} (hp : ∀ j ∈ A, 0 < |a j|) (hδ : ∀ j ∈ A, δ ≤ |a j|)
    (hl : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|) :
    ∀ i ∈ A, ∑ j ∈ A.filter (|a ·| < |a i|), |a j| ≤ |a i| - δ := fun i hi => by
  classical
  induction hc : #(A.filter (|a ·| < |a i|)) using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    set U := A.filter (|a ·| < |a i|)
    rcases U.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]; linarith [hδ i hi]
    · obtain ⟨j₀, hj₀, hm⟩ := U.exists_max_image (|a ·|) h
      have ⟨hA, hlt⟩ := mem_filter.mp hj₀
      have h2 : 2 * |a j₀| ≤ |a i| :=
        (hl j₀ hA i hi fun e => lt_irrefl _ (e ▸ hlt)).resolve_right (by linarith [hp j₀ hA])
      have her : U.erase j₀ = A.filter (|a ·| < |a j₀|) := by
        ext j; simp only [U, mem_erase, mem_filter]
        refine ⟨fun ⟨hn, hAj, hj⟩ => ⟨hAj, ?_⟩,
          fun ⟨hAj, hj⟩ => ⟨fun e => lt_irrefl _ (e ▸ hj), hAj, hj.trans hlt⟩⟩
        rcases hl j hAj j₀ hA hn with h | h <;>
          linarith [hm j (mem_filter.mpr ⟨hAj, hj⟩), hp j hAj, hp j₀ hA]
      rw [← add_sum_erase _ _ hj₀, her]
      linarith [ih _ (by rw [← her, ← hc]; exact card_erase_lt_of_mem hj₀) j₀ hA rfl]

/-- **Exponential `2`-lacunary Littlewood–Offord bound**: on a `2`-lacunary set `S` with
`∀ i ∈ S, δ ≤ |a i|`, any diameter-`< δ` predicate `P` holds for at most `2 ^ |ι| / 2 ^ #S`
Boolean vectors. -/
theorem card_filter_sum_bool_le_of_twoLacunary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (S : Finset ι) {δ : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i ∈ S, δ ≤ |a i|)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|)
    (hP : ∀ x y, P x → P y → |x - y| < δ) :
    (#{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ #S := by
  classical
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · rw [filter_false_of_mem fun w _ hw => by
      have h := hP _ _ hw hw; rw [sub_self, abs_zero] at h; linarith, card_empty, Nat.cast_zero]
    positivity
  have hfib (v : {i // i ∉ S} → Bool) :
      #{u : {i // i ∈ S} → Bool | P ((∑ i : {i // i ∈ S}, a i.val * (u i).toNat) +
        ∑ i : {i // i ∉ S}, a i.val * (v i).toNat)} ≤ 1 := by
    refine card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => by_contra fun hne => ?_
    set D : Finset {i // i ∈ S} := univ.filter fun i => u₁ i ≠ u₂ i
    obtain ⟨m, hmD, hmax⟩ := D.exists_max_image (fun j => |a j.val|)
      (let ⟨i, hi⟩ := Function.ne_iff.mp hne; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
    have hda (j : {i // i ∈ S}) (hj : j ∈ D) :
        |a j.val * (u₁ j).toNat - a j.val * (u₂ j).toNat| = |a j.val| := by
      have hne' := (mem_filter.mp hj).2
      cases h1 : u₁ j <;> cases h2 : u₂ j <;> simp [h1, h2] at hne' ⊢
    have hsub : D.erase m ⊆ univ.filter (fun j : {i // i ∈ S} => |a j.val| < |a m.val|) := by
      intro j hj; obtain ⟨hn, hjD⟩ := mem_erase.mp hj; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hl j.val j.property m.val m.property (Subtype.coe_ne_coe.mpr hn) with h | h <;>
        linarith [hmax j hjD, hδ j.val j.property, hδ m.val m.property]
    have htail : |∑ j ∈ D.erase m, (a j.val * (u₁ j).toNat - a j.val * (u₂ j).toNat)| ≤
        |a m.val| - δ :=
      (abs_sum_le_sum_abs _ _).trans <|
        (le_of_eq (sum_congr rfl fun j hj => hda j (mem_of_mem_erase hj))).trans <|
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans <|
        sum_lt_le_sub_of_twoLacunary (fun j : {i // i ∈ S} => a j.val) univ
          (fun j _ => hδ0.trans_le (hδ j.val j.property)) (fun j _ => hδ j.val j.property)
          (fun i _ j _ h => hl i.val i.property j.val j.property (Subtype.coe_ne_coe.mpr h))
          m (mem_univ m)
    have hlt := hP _ _ (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2
    rw [add_sub_add_right_eq_sub, ← sum_sub_distrib, ← sum_subset (subset_univ D)
      (fun i _ hi => by simp [show u₁ i = u₂ i by simpa [D] using hi]),
      ← add_sum_erase _ _ hmD] at hlt
    have hrev := abs_sub_abs_le_abs_add (a m.val * (u₁ m).toNat - a m.val * (u₂ m).toNat)
      (∑ j ∈ D.erase m, (a j.val * (u₁ j).toNat - a j.val * (u₂ j).toNat))
    rw [hda m hmD] at hrev; linarith
  have hnat : #{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} ≤ 2 ^ (Fintype.card ι - #S) := by
    let eqv := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
    have hsum (w : ι → Bool) : (∑ i : ι, a i * (w i).toNat) =
        (∑ i : {i // i ∈ S}, a i.val * ((eqv w).1 i).toNat) +
          ∑ i : {i // i ∉ S}, a i.val * ((eqv w).2 i).toNat := by
      rw [← sum_add_sum_compl S, sum_subtype S (fun _ => Iff.rfl),
        sum_subtype Sᶜ (fun _ => mem_compl)]; rfl
    simp only [card_filter, hsum]
    rw [eqv.sum_comp (fun p : ({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool) =>
      if P ((∑ i : {i // i ∈ S}, a i.val * (p.1 i).toNat) +
        ∑ i : {i // i ∉ S}, a i.val * (p.2 i).toNat) then 1 else 0),
      Fintype.sum_prod_type_right]
    simp_rw [← card_filter]
    exact (sum_le_sum fun v _ => hfib v).trans_eq (by simp [Fintype.card_subtype_compl])
  rw [le_div_iff₀ (by positivity)]
  have hc : (#{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} : ℝ) * (2 : ℝ) ^ #S ≤
      (2 : ℝ) ^ (Fintype.card ι - #S) * (2 : ℝ) ^ #S :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
  rwa [← pow_add, Nat.sub_add_cancel (card_le_univ S)] at hc

/-- Geometric strict-rank sum bound for `2`-lacunary weights:
`∑ i ∈ S, 1 / 2 ^ #{j ∈ S | |a i| < |a j|} ≤ 2`. -/
theorem sum_inv_two_pow_strictRank_le {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (hp : ∀ i ∈ S, 0 < |a i|)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|) :
    (∑ i ∈ S, (1 : ℝ) / (2 : ℝ) ^ #{j ∈ S | |a i| < |a j|}) ≤ 2 := by
  classical
  induction hn : #S generalizing S with
  | zero => rw [card_eq_zero.mp hn, sum_empty]; norm_num
  | succ m ih =>
    obtain ⟨i₀, hi₀, hm⟩ := S.exists_max_image (|a ·|) (card_pos.mp (by omega))
    rw [← add_sum_erase _ _ hi₀, filter_false_of_mem (fun j hj => not_lt.mpr (hm j hj)),
      card_empty, pow_zero, div_one]
    have hsh (i : ι) (hi : i ∈ S.erase i₀) :
        #{j ∈ S | |a i| < |a j|} = #{j ∈ S.erase i₀ | |a i| < |a j|} + 1 := by
      have ⟨hne, hiS⟩ := mem_erase.mp hi
      have hlt : |a i| < |a i₀| := by
        rcases hl i hiS i₀ hi₀ hne with h | h <;> linarith [hm i hiS, hp i hiS, hp i₀ hi₀]
      rw [show S.filter (|a i| < |a ·|) = insert i₀ ((S.erase i₀).filter (|a i| < |a ·|)) by
        ext j; by_cases hj : j = i₀ <;> simp [hj, hi₀, hlt], card_insert_of_notMem (by simp)]
    have hh : (∑ i ∈ S.erase i₀, (1 : ℝ) / (2 : ℝ) ^ #{j ∈ S | |a i| < |a j|}) =
        (1 / 2 : ℝ) * ∑ i ∈ S.erase i₀, (1 : ℝ) / (2 : ℝ) ^ #{j ∈ S.erase i₀ | |a i| < |a j|} := by
      rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [hsh i hi, pow_succ]; ring
    rw [hh]
    linarith [ih (S.erase i₀) (fun i hi => hp i (mem_of_mem_erase hi))
      (fun i hi j hj => hl i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
      (by rw [card_erase_of_mem hi₀, hn]; omega)]

end Cslib.Combinatorics.LittlewoodOfford
