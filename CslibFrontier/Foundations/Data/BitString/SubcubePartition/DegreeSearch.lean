/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.FiniteSearch
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Sharpness
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Singular

/-!
# Computing the greatest minimum degree for hitting clause-sets

The optimization ranges over all tight partitions, including singular ones. Eliminating
a singular variable preserves the deficiency and cannot lower the minimum degree. Thus
it suffices to search the bounded list of nonsingular partitions.

## Main results

* `Cslib.BitString.SubcubePartition.mem_nonsingularPartitions` specifies the exact list.
* `Cslib.BitString.SubcubePartition.isGreatest_hittingDegree` proves that the finite
  maximum equals the unrestricted optimum at each deficiency of at least two.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {k n d : ℕ} {P : Finset (PartialAssignment (Fin n))}

/-- Reduce to a nonsingular partition without changing the deficiency or losing a common
degree lower bound. The reduced partition may have no coordinates if `k = 1`. -/
private theorem exists_nonsingular_of_degree (h : IsPartition P) (ht : Tight P)
    (hc : P.card = n + k) (hd : ∀ i, d ≤ degree P i) :
    ∃ (m : ℕ) (Q : Finset (PartialAssignment (Fin m))), m ≤ n ∧ IsPartition Q ∧
      Nonsingular Q ∧ Q.card = m + k ∧ ∀ i, d ≤ degree Q i := by
  induction n with
  | zero => exact ⟨0, P, le_rfl, h, fun i => Fin.elim0 i, hc, hd⟩
  | succ n ih =>
    by_cases hs : Nonsingular P
    · exact ⟨_, P, le_rfl, h, hs, hc, hd⟩
    obtain ⟨Q, hQ, htQ, hcQ, hdQ⟩ := remove_singular h ht hs hd
    obtain ⟨m, R, hm, hR⟩ := ih hQ htQ (by omega) hdQ
    exact ⟨m, R, Nat.le.step hm, hR⟩

/-- Test exact coverage and both polarity counts on each candidate family. -/
@[expose] def nonsingularPartitions (k : ℕ) :
    Finset (Σ n : ℕ, Finset (PartialAssignment (Fin n))) :=
  (degreeCandidates k).filter fun p =>
    (∀ x, (p.2.filter fun ρ => ρ.Agrees x).card = 1) ∧
      ∀ i b, 2 ≤ (p.2.filter fun ρ => ρ i = some b).card

/-- Membership in the finite enumeration imposes no additional restriction. -/
theorem mem_nonsingularPartitions :
    ⟨n, P⟩ ∈ nonsingularPartitions k ↔ IsPartition P ∧ Nonsingular P ∧ P.card = n + k := by
  rw [nonsingularPartitions, mem_filter]
  change _ ∧ (∀ x, (P.filter fun ρ => ρ.Agrees x).card = 1) ∧ Nonsingular P ↔ _
  rw [← isPartition_iff_card_filter]
  exact ⟨fun ⟨hm, h, hs⟩ => ⟨h, hs, (mem_degreeCandidates.mp hm).2⟩,
    fun ⟨h, hs, hc⟩ => ⟨hs.mem_degreeCandidates h hc, h, hs⟩⟩

/-- The least degree of a variable, using zero as the default on an empty domain. -/
@[expose] def minimumDegree (P : Finset (PartialAssignment (Fin n))) : ℕ :=
  if h : 0 < n then univ.inf' ⟨⟨0, h⟩, mem_univ _⟩ (degree P) else 0

/-- With at least one variable, the default is never needed. -/
theorem isLeast_minimumDegree (hn : 0 < n) (P : Finset (PartialAssignment (Fin n))) :
    IsLeast (Set.range (degree P)) (minimumDegree P) := by
  rw [minimumDegree, dite_eq_left hn]
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0, hn⟩, mem_univ _⟩ (degree P)
  exact ⟨⟨i, hi.symm⟩, by rintro _ ⟨j, rfl⟩; exact inf'_le _ (mem_univ j)⟩

/-- The maximum of the minimum variable degrees over the finite search space. -/
@[expose] def hittingDegree (k : ℕ) : ℕ :=
  (nonsingularPartitions k).sup fun p => minimumDegree p.2

/-- For deficiency at least two, a nonsingular partition attains the greatest minimum
degree among all tight partitions of that deficiency. -/
theorem isGreatest_hittingDegree (hk : 2 ≤ k) :
    IsGreatest (minimumDegrees (fun _ => IsPartition) k) (hittingDegree k) := by
  have pos {m : ℕ} {Q : Finset (PartialAssignment (Fin m))}
      (hm : ⟨m, Q⟩ ∈ nonsingularPartitions k) : 0 < m := by
    have hex := exists_nonsingular_iff.mp ⟨Q, mem_nonsingularPartitions.mp hm⟩
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp only [zero_add, pow_zero] at hex
    omega
  constructor
  · obtain ⟨Q, hQ⟩ := (isGreatest_nonsingular_dimension hk).1
    have he : (nonsingularPartitions k).Nonempty := ⟨_, mem_nonsingularPartitions.mpr hQ⟩
    obtain ⟨⟨m, R⟩, hr, hmax⟩ := exists_mem_eq_sup _ he fun p => minimumDegree p.2
    obtain ⟨h, hs, hc⟩ := mem_nonsingularPartitions.mp hr
    rw [hittingDegree, hmax]
    exact ⟨m, R, h, hs.tight, hc, isLeast_minimumDegree (pos hr) R⟩
  · rintro d ⟨n, P, h, ht, hc, hd⟩
    obtain ⟨m, Q, _, hQ, hs, hm, hdeg⟩ :=
      exists_nonsingular_of_degree h ht hc (fun i => hd.2 (Set.mem_range_self i))
    have hmem := mem_nonsingularPartitions.mpr ⟨hQ, hs, hm⟩
    obtain ⟨i, hi⟩ := (isLeast_minimumDegree (pos hmem) Q).1
    exact Finset.le_sup_of_le hmem ((hdeg i).trans_eq hi)

/-- In every partition of deficiency at least two, some coordinate has degree
at most the value computed by the search. -/
theorem IsPartition.exists_degree_le_hittingDegree (h : IsPartition P)
    (hc : P.card = n + k) (hk : 2 ≤ k) (hn : 0 < n) : ∃ i, degree P i ≤ hittingDegree k := by
  by_cases ht : Tight P
  · have hm := isLeast_minimumDegree hn P
    obtain ⟨i, hi⟩ := hm.1
    exact ⟨i, hi.le.trans ((isGreatest_hittingDegree hk).2 ⟨n, P, h, ht, hc, hm⟩)⟩
  · rw [tight_iff_degree_pos] at ht
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨i, hi.trans (Nat.zero_le _)⟩

end Cslib.BitString.SubcubePartition
