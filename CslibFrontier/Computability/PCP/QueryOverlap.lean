/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice

/-!
# Combining local answers on overlapping proof queries

A local test reads one symbol for each query. Suppose each query may consult its own proof
table. Can one common proof preserve most of the accepting runs? Only the positions read
on **accepting** runs matter. Two queries incur a cost at a position only if their tables
disagree there, and only up to the smaller of their two masses there.

## Main results

* `Cslib.PCP.LocalTest.exists_proof_lost_mass_le_overlap` bounds the weight of runs lost
  when passing to a common proof by the sum of these costs over unordered query pairs.
  The same proof minimizes the changed mass separately at every position.

This is an original finite bound. It allows correlated queries and arbitrary alphabets.
-/

public section

namespace Cslib.PCP

open Finset

variable {ι Y A W : Type*} [Fintype ι] [LinearOrder ι] [Nonempty A] [DecidableEq A]
  [AddCommMonoid W] [LinearOrder W] [AddLeftMono W]

/-- At one address, charge each answer that disagrees with a heaviest query to its pair
with that query. An answer minimizing disagreement costs at most this much. -/
private theorem exists_answer_disagreement_le_overlap
    (w : ι → W) (hw : ∀ i, 0 ≤ w i) (b : ι → A) :
    ∃ a : A, (∀ c, ∑ i with b i ≠ a, w i ≤ ∑ i with b i ≠ c, w i) ∧
      ∑ i with b i ≠ a, w i ≤
        ∑ p : ι × ι with p.1 < p.2, if b p.1 ≠ b p.2 then min (w p.1) (w p.2) else 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨Classical.arbitrary A, by simp⟩
  obtain ⟨k, hk⟩ := Finite.exists_max w
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => ∑ i with b i ≠ b j, w i
  refine ⟨b j, fun c => ?_, (hj k).trans ?_⟩
  · by_cases hc : ∃ i, b i = c
    · obtain ⟨i, rfl⟩ := hc
      exact hj i
    · simp only [not_exists] at hc
      rw [filter_true_of_mem fun i _ => hc i]
      exact sum_le_univ_sum_of_nonneg hw
  refine sum_le_sum_of_injOn (fun i => (min i k, max i k)) ?_ ?_ ?_ ?_
  · intro i _ j _ h
    exact eq_of_inf_eq_sup_eq (a := k) (congrArg Prod.fst h) (congrArg Prod.snd h)
  · refine image_subset_iff.mpr fun i hi => mem_filter.mpr ⟨mem_univ _, min_lt_max.mpr ?_⟩
    exact ne_of_apply_ne b (mem_filter.mp hi).2
  · intro i hi
    have hne := (mem_filter.mp hi).2
    rcases le_total i k with h | h
    · simp [min_eq_left h, max_eq_right h, hne, min_eq_left (hk i)]
    · simp [min_eq_right h, max_eq_left h, hne.symm, min_eq_right (hk i)]
  · intro p _ _
    split
    · exact le_min (hw _) (hw _)
    · exact le_rfl

open Classical in
/-- Fix a finite sample of random strings and a separate answer table for each query.
Let `G` be the strings accepted using those tables, `U` the positions read on `G`, and
`w i y` the mass of strings in `G` where query `i` reads `y`. There is one proof that
minimizes disagreement at every position. The mass in `G` it loses is at most the total
changed query mass, itself at most the pairwise overlap on disagreeing positions.

With unit weights this counts lost strings. With probability weights and all random strings
in the sample it bounds the drop in acceptance probability. -/
theorem LocalTest.exists_proof_lost_mass_le_overlap {R : Type*} [DecidableEq Y]
    (T : LocalTest Y R ι A) (b : ι → Y → A) (S : Finset R) (μ : R → W) :
    let G := S.filter fun r => T.Accepts r fun i => b i (T.query r i)
    let U := G.biUnion fun r => univ.image (T.query r)
    let w := fun i y => ∑ r ∈ G with T.query r i = y, μ r
    (∀ r ∈ G, 0 ≤ μ r) →
    ∃ π : Y → A, (∀ y c, ∑ i with b i y ≠ π y, w i y ≤ ∑ i with b i y ≠ c, w i y) ∧
      (∑ r ∈ G with ¬ T.Passes π r, μ r) ≤ (∑ i, ∑ y ∈ U with b i y ≠ π y, w i y) ∧
      (∑ i, ∑ y ∈ U with b i y ≠ π y, w i y) ≤
        ∑ p : ι × ι with p.1 < p.2,
          ∑ y ∈ U with b p.1 y ≠ b p.2 y, min (w p.1 y) (w p.2 y) := by
  intro G U w hμ
  choose π hmin hle using fun y => exists_answer_disagreement_le_overlap (w · y)
    (fun _ => sum_nonneg fun r hr => hμ r (mem_filter.mp hr).1) (b · y)
  refine ⟨π, hmin, ?_, ?_⟩
  · have hfiber (i) : (∑ y ∈ U with b i y ≠ π y, w i y) =
        ∑ r ∈ G, if b i (T.query r i) ≠ π (T.query r i) then μ r else 0 := by
      dsimp only [w]
      rw [sum_fiberwise_eq_sum_filter (g := fun r => T.query r i), ← sum_filter]
      refine sum_congr (filter_congr fun r hr => ?_) fun _ _ => rfl
      exact mem_filter.trans (and_iff_right (mem_biUnion.mpr
        ⟨r, hr, mem_image_of_mem (T.query r) (mem_univ i)⟩))
    simp_rw [hfiber]
    rw [sum_filter, sum_comm]
    refine sum_le_sum fun r hr => ?_
    have hn (i) (_ : i ∈ univ) :
        0 ≤ if b i (T.query r i) ≠ π (T.query r i) then μ r else 0 := by
      split
      · exact hμ r hr
      · exact le_rfl
    split
    next h =>
      have hne : (fun i => b i (T.query r i)) ≠ fun i => π (T.query r i) := by
        intro he
        have ha := (mem_filter.mp hr).2
        rw [he] at ha
        exact h ha
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact (ite_eq_left hi).symm.le.trans (single_le_sum hn (mem_univ i))
    next => exact sum_nonneg hn
  · simp_rw [sum_filter (ι := Y)]
    rw [sum_comm, sum_comm (t := U)]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_filter]
    exact hle y

end Cslib.PCP
