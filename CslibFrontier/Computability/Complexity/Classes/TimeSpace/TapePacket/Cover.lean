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
  have hfull : (univ : Finset (Fin m → X)) ⊆ F.biUnion choices := fun f _ => by
    obtain ⟨B, hB, hf⟩ := hcover f
    exact mem_biUnion.mpr ⟨B, hB, Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _, hf i⟩⟩
  have hbound (B : Finset Y) (hB : B ∈ F) : 2 ^ m * (choices B).card ≤ Fintype.card X ^ m := by
    have hsum : ∑ i, (slice B i).card ≤ B.card := by
      rw [← card_sigma univ (slice B)]
      refine card_le_card_of_injOn (fun p => site p.1 p.2)
        (fun _ hp => (mem_filter.mp (mem_sigma.mp hp).2).2) ?_
      rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
      obtain ⟨rfl, rfl⟩ := hinj i j x y h
      rfl
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_self_pos : 0 < m ^ m)
    rw [Fintype.card_piFinset, mul_left_comm, ← mul_pow]
    refine (Nat.mul_le_mul_left _ (Algorithms.Games.ParitySPM.nat_am_gm m
      fun i => (slice B i).card)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ hsum).trans (hsize B hB)) _
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := m) (Fintype.card_pos (α := X)))
  calc 2 ^ m * Fintype.card X ^ m
      = 2 ^ m * (univ : Finset (Fin m → X)).card := by simp
    _ ≤ 2 ^ m * ∑ B ∈ F, (choices B).card :=
        Nat.mul_le_mul_left _ ((card_le_card hfull).trans card_biUnion_le)
    _ ≤ F.card * Fintype.card X ^ m := by
        rw [mul_sum]
        simpa only [smul_eq_mul] using sum_le_card_nsmul F _ _ hbound

variable {d a m : ℕ}

private def unitSteps (p : List (Fin d → ℤ)) : Prop :=
  ∀ v ∈ p, ∃ i : Fin d, v = Pi.single i 1 ∨ v = -Pi.single i 1

private theorem axisSum (i : Fin d) (a : ℕ) :
    (List.replicate a (Pi.single i 1 : Fin d → ℤ)).sum = Pi.single i (a : ℤ) := by
  rw [List.sum_replicate]
  ext k
  by_cases h : k = i <;> simp [h]

private def boxWalk (z : Fin d → Fin a) : List (Fin d → ℤ) :=
  (List.finRange d).flatMap fun i => List.replicate (z i).val (Pi.single i 1)

private theorem mem_boxWalk {z : Fin d → Fin a} {v : Fin d → ℤ} (hv : v ∈ boxWalk z) :
    ∃ i : Fin d, v = Pi.single i 1 := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hv
  exact ⟨i, (List.mem_replicate.mp hi).2⟩

private theorem sum_boxWalk (z : Fin d → Fin a) : (boxWalk z).sum = fun i => (z i : ℤ) := by
  rw [boxWalk, List.flatMap_def, List.sum_flatten, List.map_map, ← Fin.sum_univ_def]
  simpa only [Function.comp_apply, axisSum] using Finset.univ_sum_single (fun i => (z i : ℤ))

private theorem length_boxWalk (z : Fin d → Fin a) : (boxWalk z).length ≤ d * a := by
  rw [boxWalk, List.length_flatMap, ← Fin.sum_univ_def]
  simpa only [List.length_replicate, smul_eq_mul, card_univ, Fintype.card_fin] using
    sum_le_card_nsmul univ (fun i : Fin d => (z i).val) a fun i _ => (z i).isLt.le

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
    let p := boxWalk (f (Fin.last m))
    refine ⟨((w ++ p) ++ (p.map (-·))) ++ List.replicate a (Pi.single i 1), ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hv
      rcases hv with ((hv | hv) | ⟨u, hu, rfl⟩) | ⟨_, rfl⟩
      · exact hw v hv
      · exact (mem_boxWalk hv).imp fun _ h => Or.inl h
      · exact (mem_boxWalk hu).imp fun _ h => Or.inr (congrArg Neg.neg h)
      · exact ⟨i, Or.inl rfl⟩
    · rw [List.sum_append, List.sum_append, List.sum_append, ← List.sum_neg,
        add_neg_cancel_right, he, axisSum, corner, corner, Nat.succ_mul, Nat.cast_add,
        Pi.single_add]
    · simp only [List.length_append, List.length_map, List.length_replicate]
      have hlen : p.length ≤ d * a := length_boxWalk _
      have hcost : (2 * d + 1) * a = 2 * (d * a) + a := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [Nat.succ_mul m]
      omega
    · intro j
      induction j using Fin.lastCases with
      | cast j =>
        obtain ⟨t, ht, ht'⟩ := hmem j
        refine ⟨t, ht.trans (by simp only [List.length_append, Nat.add_assoc, Nat.le_add_right]),
          ?_⟩
        rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length ht]
        exact ht'
      | last =>
        refine ⟨(w ++ p).length,
          by simp only [List.length_append, Nat.add_assoc, Nat.add_le_add_iff_left,
            Nat.le_add_right], ?_⟩
        rw [List.append_assoc, List.take_left, List.sum_append, he, sum_boxWalk, Fin.val_last]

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
  let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let site (j : Fin m) (x : Fin d → Fin a) := corner i a j + fun k => (x k : ℤ)
  refine two_pow_le_card_of_choices F site ?_ (fun B hB => ?_) ?_
  · intro j k x y h
    have he := congrFun h i
    simp only [site, corner, Pi.add_apply, Pi.single_eq_same] at he
    have hjk : j = k := Fin.ext <| by
      have hh := congrArg (· / a) (show (x i).val + j.val * a = (y i).val + k.val * a by omega)
      simpa [Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (x i).isLt,
        Nat.div_eq_of_lt (y i).isLt] using hh
    subst k
    exact ⟨rfl, funext fun t => Fin.ext (Int.ofNat_inj.mp (congrFun (add_left_cancel h) t))⟩
  · simpa [Fintype.card_fun] using (Nat.mul_le_mul_left 2 (hsize B hB)).trans hvolume
  · intro f
    obtain ⟨w, hw, _, hl, hmem⟩ := visitBoxes i f
    let r : List (Fin d → ℤ) := List.replicate (q - w.length) (Pi.single i 1)
    let p (t : ℕ) := ((w ++ r).take t).sum
    have hlen : (w ++ r).length = q := by
      rw [List.length_append, List.length_replicate, Nat.add_sub_of_le (hl.trans htime)]
    obtain ⟨B, hB, hp⟩ := hcover p (by simp [p]) fun t ht => by
      have ht' : t < (w ++ r).length := ht.trans_eq hlen.symm
      have hj : ∃ j : Fin d, (w ++ r)[t] = Pi.single j 1 ∨ (w ++ r)[t] = -Pi.single j 1 := by
        rcases List.mem_append.mp (List.getElem_mem ht') with h' | h'
        · exact hw _ h'
        · exact ⟨i, Or.inl (List.mem_replicate.mp h').2⟩
      refine hj.imp fun j hj => ?_
      simp only [p, List.sum_take_succ _ _ ht']
      exact hj.imp (fun h => by rw [h]) (fun h => by rw [h, neg_add_cancel_right])
    refine ⟨B, hB, fun j => ?_⟩
    obtain ⟨t, ht, he⟩ := hmem j
    have h := hp t (ht.trans (hl.trans htime))
    rwa [show p t = (w.take t).sum from congrArg List.sum (List.take_append_of_le_length ht),
      he] at h

end Cslib.TapePacket
