/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Lattice

/-!
# Combining local answers on overlapping proof queries

Each query has its own answer table and assigns a nonnegative mass to each proof address.
In a probabilistic verifier the mass is the probability of querying that address. Zero mass
outside the query image makes the values chosen there immaterial.

## Main results

* `Cslib.PCP.exists_proof_disagreement_le_overlap` gives one proof minimizing disagreement
  at every address. Its total disagreement is at most the overlap of conflicting answers,
  counting each pair of queries once with the smaller mass.

This is an original finite result. It applies to any answer alphabet. For bit answers the
indicator of disagreement equals the squared difference of the bits.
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

/-- A single proof table can minimize the changed mass at every address simultaneously.
Its total changed mass, summed over queries, is bounded by the pairwise overlap of
disagreeing answers. The index order serves only to count each pair once. -/
theorem exists_proof_disagreement_le_overlap [Fintype Y]
    (w : ι → Y → W) (hw : ∀ i y, 0 ≤ w i y) (b : ι → Y → A) :
    ∃ π : Y → A, (∀ y c, ∑ i with b i y ≠ π y, w i y ≤ ∑ i with b i y ≠ c, w i y) ∧
      (∑ i, ∑ y with b i y ≠ π y, w i y) ≤
        ∑ p : ι × ι with p.1 < p.2,
          ∑ y with b p.1 y ≠ b p.2 y, min (w p.1 y) (w p.2 y) := by
  choose π hmin hle using fun y =>
    exists_answer_disagreement_le_overlap (w · y) (fun i => hw i y) (b · y)
  refine ⟨π, hmin, ?_⟩
  simp_rw [sum_filter (ι := Y)]
  rw [sum_comm, sum_comm (t := (univ : Finset Y))]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter]
  exact hle y

end Cslib.PCP
