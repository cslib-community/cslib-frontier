/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Pi.Basic
import CslibFrontier.Algorithms.Games.ParitySmallProgressUB.Core
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Covering tape walks with small sets

This original finite bound concerns a cover in which one set must contain an entire walk.
It applies to arbitrary sets, including disconnected sets. The proof uses disjoint boxes,
a walk visiting one freely chosen site per box and an integer AM–GM estimate.

## Main results

* `two_pow_le_card_walkCover` bounds the number of sets needed to cover lattice walks from
  the origin in terms of a box width and a box count.

For example, in dimension two, two boxes of side 12 fit in 120 steps and have 288 sites.
A family covering every such walk with sets of at most 121 sites needs at least four sets.
-/

namespace Cslib.TapePacket

open Finset

private theorem two_pow_le_card_of_choices {X Y : Type*} [Fintype X] [Nonempty X] {m : ℕ}
    (F : Finset (Finset Y)) (site : Fin m → X → Y)
    (hinj : ∀ i j x y, site i x = site j y → i = j ∧ x = y)
    (hsize : ∀ B ∈ F, 2 * B.card ≤ m * Fintype.card X)
    (hcover : ∀ f : Fin m → X, ∃ B ∈ F, ∀ i, site i (f i) ∈ B) :
    2 ^ m ≤ F.card := by
  classical
  let slice (B : Finset Y) (i : Fin m) := univ.filter fun x => site i x ∈ B
  let choices (B : Finset Y) := Fintype.piFinset (slice B)
  have hfull : (univ : Finset (Fin m → X)) ⊆ F.biUnion choices := by
    intro f _
    obtain ⟨B, hB, hf⟩ := hcover f
    exact mem_biUnion.mpr ⟨B, hB, Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _, hf i⟩⟩
  have hbound (B : Finset Y) (hB : B ∈ F) :
      2 ^ m * (choices B).card ≤ Fintype.card X ^ m := by
    have hsum : ∑ i, (slice B i).card ≤ B.card := by
      rw [← card_sigma univ (slice B)]
      refine card_le_card_of_injOn (fun p => site p.1 p.2)
        (fun _ hp => (mem_filter.mp (mem_sigma.mp hp).2).2) ?_
      rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
      obtain ⟨rfl, rfl⟩ := hinj i j x y h
      rfl
    have hpos : 0 < m ^ m := by
      by_cases h : m = 0
      · simp [h]
      · exact Nat.pow_pos (Nat.pos_of_ne_zero h)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    rw [show (choices B).card = ∏ i, (slice B i).card from Fintype.card_piFinset _,
      mul_left_comm, ← mul_pow]
    calc
      _ ≤ 2 ^ m * (∑ i, (slice B i).card) ^ m := Nat.mul_le_mul_left _
        (Algorithms.Games.ParitySPM.nat_am_gm m fun i => (slice B i).card)
      _ ≤ _ := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ hsum).trans (hsize B hB)) _
  have hX : 0 < Fintype.card X ^ m := Nat.pow_pos Fintype.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ hX
  calc
    _ = 2 ^ m * (univ : Finset (Fin m → X)).card := by simp [Fintype.card_fun]
    _ ≤ 2 ^ m * ∑ B ∈ F, (choices B).card :=
      Nat.mul_le_mul_left _ ((card_le_card hfull).trans card_biUnion_le)
    _ ≤ _ := by
      rw [mul_sum]
      simpa only [smul_eq_mul] using sum_le_card_nsmul F _ _ hbound

variable {d a m : ℕ}

private def unitSteps (p : List (Fin d → ℤ)) : Prop :=
  ∀ v ∈ p, ∃ i : Fin d, v = Pi.single i 1 ∨ v = -Pi.single i 1

private theorem axisSum (i : Fin d) (a : ℕ) :
    (List.replicate a (Pi.single i 1 : Fin d → ℤ)).sum = Pi.single i (a : ℤ) := by
  rw [List.sum_replicate]
  ext k
  by_cases h : k = i <;> simp [h, Pi.single_apply]

private theorem boxSteps (z : Fin d → Fin a) :
    ∃ p : List (Fin d → ℤ), (∀ v ∈ p, ∃ i : Fin d, v = Pi.single i 1) ∧
      p.sum = (fun i => (z i : ℤ)) ∧ p.length ≤ d * a := by
  have h (s : Finset (Fin d)) :
      ∃ p : List (Fin d → ℤ), (∀ v ∈ p, ∃ i : Fin d, v = Pi.single i 1) ∧
        p.sum = ∑ i ∈ s, Pi.single i (z i : ℤ) ∧ p.length ≤ s.card * a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hp, he, hl⟩ := ih
      refine ⟨List.replicate (z i).val (Pi.single i 1) ++ p, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact ⟨i, (List.mem_replicate.mp hv).2⟩
        · exact hp v hv
      · rw [List.sum_append, he, axisSum, sum_insert hi]
      · rw [List.length_append, List.length_replicate, card_insert_of_notMem hi, Nat.succ_mul]
        omega
  have heq : (∑ i, Pi.single i (z i : ℤ) : Fin d → ℤ) = fun i => (z i : ℤ) := by
    ext j
    simp [Pi.single_apply]
  simpa only [heq, card_univ, Fintype.card_fin] using h univ

private def corner (i : Fin d) (a j : ℕ) : Fin d → ℤ :=
  Pi.single i ((j * a : ℕ) : ℤ)

private theorem visitBoxes (i : Fin d) (f : Fin m → Fin d → Fin a) :
    ∃ w : List (Fin d → ℤ), unitSteps w ∧ w.sum = corner i a m ∧
      w.length ≤ m * ((2 * d + 1) * a) ∧
      ∀ j : Fin m, ∃ t ≤ w.length, (w.take t).sum = corner i a j + fun k => (f j k : ℤ) := by
  induction m with
  | zero => exact ⟨[], by simp [unitSteps, corner]⟩
  | succ m ih =>
    obtain ⟨w, hw, he, hl, hmem⟩ := ih fun j => f j.castSucc
    obtain ⟨p, hp, hsum, hlen⟩ := boxSteps (f (Fin.last m))
    refine ⟨((w ++ p) ++ (p.map fun v => -v)) ++ List.replicate a (Pi.single i 1),
      ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hv
      rcases hv with ((hv | hv) | ⟨u, hu, rfl⟩) | ⟨_, rfl⟩
      · exact hw v hv
      · obtain ⟨j, rfl⟩ := hp v hv
        exact ⟨j, Or.inl rfl⟩
      · obtain ⟨j, rfl⟩ := hp u hu
        exact ⟨j, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
    · rw [List.sum_append, List.sum_append, List.sum_append, ← List.sum_neg,
        add_neg_cancel_right, he, axisSum, corner, corner, Nat.succ_mul, Nat.cast_add,
        Pi.single_add]
    · simp only [List.length_append, List.length_map, List.length_replicate,
        Nat.succ_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hl ⊢
      omega
    · intro j
      induction j using Fin.lastCases with
      | cast j =>
        obtain ⟨t, ht, ht'⟩ := hmem j
        refine ⟨t, ?_, ?_⟩
        · simp only [List.length_append]
          omega
        rw [List.append_assoc, List.append_assoc,
          List.take_append_of_le_length ht]
        exact ht'
      | last =>
        refine ⟨(w ++ p).length, ?_, ?_⟩
        · simp only [List.length_append]
          omega
        rw [List.append_assoc, List.take_left, List.sum_append, he, hsum]

/-- A finite geometric lower bound for covers by sets of at most `P` sites. Each step of
a walk adds or subtracts one basis vector. For every walk, one member must contain all
`q + 1` visited sites, with repetitions allowed. If `m` boxes of side `a` have total
volume at least `2 * P` and there is time for a round trip inside each box followed by
a move to the next corner, the family has at least `2 ^ m` members. -/
public theorem two_pow_le_card_walkCover {q P : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hvolume : 2 * P ≤ m * a ^ d) (htime : m * ((2 * d + 1) * a) ≤ q)
    (F : Finset (Finset (Fin d → ℤ))) (hsize : ∀ B ∈ F, B.card ≤ P)
    (hcover : ∀ p : ℕ → Fin d → ℤ, p 0 = 0 →
      (∀ t < q, ∃ i : Fin d, p (t + 1) = p t + Pi.single i 1 ∨
        p t = p (t + 1) + Pi.single i 1) → ∃ B ∈ F, ∀ t ≤ q, p t ∈ B) :
    2 ^ m ≤ F.card := by
  let i : Fin d := ⟨0, hd⟩
  letI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let site (j : Fin m) (x : Fin d → Fin a) := corner i a j + fun k => (x k : ℤ)
  apply two_pow_le_card_of_choices F site
  · intro j k x y h
    have he := congrFun h i
    simp only [site, corner, Pi.add_apply, Pi.single_eq_same] at he
    have he' : (x i).val + j.val * a = (y i).val + k.val * a := by omega
    have hjk : j = k := by
      apply Fin.ext
      have hh := congrArg (· / a) he'
      simpa [Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (x i).isLt,
        Nat.div_eq_of_lt (y i).isLt] using hh
    subst k
    refine ⟨rfl, funext fun t => Fin.ext ?_⟩
    unfold site at h
    have ht := congrFun (add_left_cancel h) t
    exact Int.ofNat_inj.mp ht
  · intro B hB
    simpa [Fintype.card_fun] using (Nat.mul_le_mul_left 2 (hsize B hB)).trans hvolume
  · intro f
    obtain ⟨w, hw, _, hl, hmem⟩ := visitBoxes i f
    let r : List (Fin d → ℤ) := List.replicate (q - w.length) (Pi.single i 1)
    let p (t : ℕ) := ((w ++ r).take t).sum
    have hlen : (w ++ r).length = q := by
      unfold r
      rw [List.length_append, List.length_replicate,
        Nat.add_sub_of_le (hl.trans htime)]
    obtain ⟨B, hB, hp⟩ := hcover p (by simp [p]) fun t ht => by
      have ht' : t < (w ++ r).length := ht.trans_eq hlen.symm
      have hs : unitSteps (w ++ r) := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hw v hv
        · exact ⟨i, Or.inl (List.mem_replicate.mp hv).2⟩
      obtain ⟨j, hj⟩ := hs _ (List.getElem_mem ht')
      refine ⟨j, ?_⟩
      unfold p
      rw [List.sum_take_succ _ _ ht']
      rcases hj with hj | hj
      · exact Or.inl (by rw [hj])
      · exact Or.inr (by rw [hj, neg_add_cancel_right])
    refine ⟨B, hB, fun j => ?_⟩
    obtain ⟨t, ht, he⟩ := hmem j
    have h := hp t (ht.trans (hl.trans htime))
    unfold p at h
    rw [List.take_append_of_le_length ht, he] at h
    exact h

end Cslib.TapePacket
