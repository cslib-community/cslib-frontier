/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Covering a finite abelian group by sums at distinct indices

## Main results

* `Cslib.CyclicBasis.exists_labels`: if `r` positions have at least as many `k`-subsets
  as group elements, then with `t` additional positions, where `2 ^ t` exceeds the group
  order, we can realize every element as a sum at exactly `k + 1` distinct positions.

The argument is original here. Choose random labels for the first block. Each pair of
different subsets collides with probability the reciprocal of the group order. A second
moment bound gives a choice hitting at least half the group. Independent translates of
this image then suffice for full coverage.
-/

namespace Cslib.CyclicBasis

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] {r k t : ℕ}

private theorem sum_collision [DecidableEq G] {s u : Finset (Fin r)}
    (h : ¬ s ⊆ u) :
    Fintype.card G * (∑ a : Fin r → G, if ∑ i ∈ s, a i = ∑ i ∈ u, a i then 1 else 0) =
      Fintype.card (Fin r → G) := by
  obtain ⟨j, hs, hu⟩ := not_subset.mp h
  let v (x : G) (i : Fin r) := if j = i then x else 0
  have hshift (x : G) :
      (∑ a : Fin r → G, if ∑ i ∈ s, a i = ∑ i ∈ u, a i then 1 else 0) =
      ∑ a : Fin r → G, if x = (∑ i ∈ u, a i) - ∑ i ∈ s, a i then 1 else 0 := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (v x)) _ _ fun a => ?_
    simp [v, sum_add_distrib, hs, hu, eq_sub_iff_add_eq, add_comm]
  rw [← card_univ, ← Nat.nsmul_eq_mul, ← sum_const, sum_congr rfl (fun x _ => hshift x)]
  rw [sum_comm]
  simp

private theorem energy_lower {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    #s ^ 2 ≤ #(s.image f) *
      (∑ x ∈ s, ∑ y ∈ s, if f y = f x then 1 else 0) := by
  let n := fun z => #{x ∈ s | f x = z}
  have he : (∑ x ∈ s, n (f x)) = ∑ z ∈ s.image f, n z ^ 2 := by
    have hmap : Set.MapsTo f s (s.image f) := fun _ => mem_image_of_mem _
    rw [← sum_fiberwise_of_maps_to' (g := f) (t := s.image f) hmap n]
    simp only [sum_const, Nat.nsmul_eq_mul, sq, n]
  have h := sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1 : ℕ)) n
  simp only [one_mul, one_pow, sum_const, Nat.nsmul_eq_mul, mul_one, ← he] at h
  simpa only [n, ← card_eq_sum_card_image, ← card_filter] using h

private theorem exists_large_image [DecidableEq G] (hm : Fintype.card G ≤ r.choose k) :
    ∃ a : Fin r → G,
      Fintype.card G ≤ 2 * #((univ.powersetCard k).image fun s => ∑ i ∈ s, a i) := by
  let S := (univ : Finset (Fin r)).powersetCard k
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := S)
    (show Fintype.card G ≤ #S by simpa [S] using hm)
  let m := Fintype.card G
  let N := Fintype.card (Fin r → G)
  let hit := fun (a : Fin r → G) (s u : Finset (Fin r)) =>
    if ∑ i ∈ u, a i = ∑ i ∈ s, a i then 1 else (0 : ℕ)
  have hp (s) (hs : s ∈ B) (u) (hu : u ∈ B) :
      m * (∑ a, hit a s u) ≤ N * (1 + if s = u then m else 0) := by
    by_cases hsu : s = u
    · subst u
      simp only [hit, ite_true, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one, mul_add]
      rw [mul_comm m]
      exact Nat.le_add_left _ _
    have hn : ¬ u ⊆ s := fun h => hsu (eq_of_subset_of_card_le h
      (by rw [(mem_powersetCard.mp (hB hs)).2, (mem_powersetCard.mp (hB hu)).2])).symm
    rw [ite_eq_right hsu, add_zero, mul_one]
    exact (sum_collision (G := G) hn).le
  have havg : (∑ a, m * (∑ s ∈ B, ∑ u ∈ B, hit a s u)) ≤
      ∑ _a : Fin r → G, m * (2 * m) := by
    rw [← mul_sum, sum_comm, mul_sum]
    calc
      _ ≤ ∑ s ∈ B, ∑ u ∈ B, N * (1 + if s = u then m else 0) := by
        refine sum_le_sum fun s hs => ?_
        rw [sum_comm, mul_sum]
        exact sum_le_sum (hp s hs)
      _ = ∑ _s ∈ B, N * (2 * m) := by
        refine sum_congr rfl fun s hs => ?_
        rw [← mul_sum, sum_add_distrib, sum_ite_eq, ite_eq_left hs, sum_const, Nat.nsmul_eq_mul,
          mul_one, hc, two_mul]
      _ = _ := by
        rw [sum_const, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, hc, mul_left_comm]
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty havg
  have hl := energy_lower B (fun s => ∑ i ∈ s, a i)
  rw [hc, sq] at hl
  have hpos : 0 < m := Fintype.card_pos
  have hsmall := Nat.le_of_mul_le_mul_left ha hpos
  refine ⟨a, Nat.le_of_mul_le_mul_right ?_ hpos⟩
  refine hl.trans ((Nat.mul_le_mul (card_le_card (image_mono _ hB)) hsmall).trans ?_)
  rw [← mul_assoc, mul_comm _ 2]

private theorem exists_translates (S : Finset G)
    (hS : Fintype.card G ≤ 2 * #S) (ht : Fintype.card G < 2 ^ t) :
    ∃ b : Fin t → G, ∀ z : G, ∃ j, z - b j ∈ S := by
  classical
  let bad := fun z : G => univ.filter fun x : G => z - x ∉ S
  let miss := fun z => Fintype.piFinset fun _ : Fin t => bad z
  have hb (z : G) : #(bad z) = #Sᶜ := by
    refine card_equiv (Equiv.subLeft z) ?_
    simp [bad]
  have hm (z : G) (_ : z ∈ univ) : #(miss z) ≤ #Sᶜ ^ t := by
    exact (Fintype.card_piFinset_const (bad z) t).le.trans (by rw [hb])
  have hlt : #(univ.biUnion miss) < #(univ : Finset (Fin t → G)) := by
    refine (card_biUnion_le_card_mul univ miss _ hm).trans_lt ?_
    rw [card_univ, card_univ, Fintype.card_pi_const]
    by_cases he : #Sᶜ = 0
    · have ht' : t ≠ 0 := by
        rintro rfl
        exact Nat.not_lt_of_ge Fintype.card_pos ht
      rw [he, zero_pow ht', mul_zero]
      exact pow_pos Fintype.card_pos _
    have hs : 2 * #Sᶜ ≤ Fintype.card G := by
      rw [card_compl]
      have := card_le_univ S
      omega
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht
      (pow_pos (Nat.pos_of_ne_zero he) t)) ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hs _
  obtain ⟨b, _, h⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, fun z => ?_⟩
  by_contra! hf
  exact h (mem_biUnion.mpr ⟨z, mem_univ _, Fintype.mem_piFinset.mpr
    fun j => mem_filter.mpr ⟨mem_univ _, hf j⟩⟩)

/-- A group of order at most `r.choose k` and less than `2 ^ t` has an indexed additive
basis with `r + t` positions, using exactly `k + 1` distinct positions per sum. The labels
themselves may repeat. -/
public theorem exists_labels (hm : Fintype.card G ≤ r.choose k) (ht : Fintype.card G < 2 ^ t) :
    ∃ a : Fin (r + t) → G, ∀ z : G, ∃ s : Finset (Fin (r + t)),
      s.card = k + 1 ∧ ∑ i ∈ s, a i = z := by
  classical
  obtain ⟨a, ha⟩ := exists_large_image hm
  obtain ⟨b, hb⟩ := exists_translates _ ha ht
  refine ⟨Fin.addCases a b, fun z => ?_⟩
  obtain ⟨j, hj⟩ := hb z
  obtain ⟨s, hs, hv⟩ := mem_image.mp hj
  have hn : Fin.natAdd r j ∉ s.map (Fin.castAddEmb t) := by
    rintro h
    obtain ⟨i, _, h⟩ := mem_map.mp h
    have hd : i.val = r + j.val := congrArg Fin.val h
    omega
  refine ⟨insert (Fin.natAdd r j) (s.map (Fin.castAddEmb t)), ?_, ?_⟩
  · rw [card_insert_of_notMem hn, card_map, (mem_powersetCard.mp hs).2]
  · rw [sum_insert hn, sum_map]
    simpa [add_comm] using (eq_sub_iff_add_eq.mp hv)

end Cslib.CyclicBasis
