/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Triangular commutation of permutations

Suppose `P i` commutes with `Q j` for `i < j`, but the two compositions at a common
index disagree everywhere. The original bound `pow_le_card_sq_of_triangular` limits
the number of pairs on a finite nonempty state set of size `W` to `2 log₂ W`.
The family `exists_triangular_perms` attains this for `W = 4^r`.

Adjoin the left permutations in order. The orbits of the generated group grow and
those of its centralizer shrink. At each state where the two orders disagree,
one of the partitions changes. Multiplying orbit sizes over all states accounts for
uneven mergers and splits without rounding. The weighted version
`pow_sum_disagreements_le` bounds the total number of such disagreements.
-/

noncomputable section

namespace Cslib.Catalytic

open Equiv Finset MulAction Subgroup

variable {S I : Type*}
variable {G H : Subgroup (Perm S)}

private def sizeAt (G : Subgroup (Perm S)) (s : S) := (orbit G s).ncard

private lemma orbit_mono (h : G ≤ H) (s : S) : orbit G s ⊆ orbit H s := by
  rintro _ ⟨g, rfl⟩
  exact mem_orbit s (⟨g.val, h g.property⟩ : H)

private lemma enlarge [Finite S] (h : G ≤ H) {p : Perm S} (hp : p ∈ H) (s : S) :
    sizeAt G s * sizeAt G (p s) ≤ (sizeAt H s) ^ 2 ∧
    (p s ∉ orbit G s → 4 * (sizeAt G s * sizeAt G (p s)) ≤ (sizeAt H s) ^ 2) := by
  have hp' : p s ∈ orbit H s := mem_orbit s (⟨p, hp⟩ : H)
  have h₁ := orbit_mono h s
  have h₂ : orbit G (p s) ⊆ orbit H s :=
    (orbit_mono h _).trans (orbit_eq_iff.mpr hp').subset
  constructor
  · rw [sq]
    exact Nat.mul_le_mul (Set.ncard_le_ncard h₁) (Set.ncard_le_ncard h₂)
  intro hout
  have hd : Disjoint (orbit G s) (orbit G (p s)) := by
    refine Set.disjoint_left.mpr fun a ha hb ↦ hout ?_
    exact orbit_eq_iff.mp ((orbit_eq_iff.mpr hb).symm.trans (orbit_eq_iff.mpr ha))
  have hadd : sizeAt G s + sizeAt G (p s) ≤ sizeAt H s := by
    unfold sizeAt
    rw [← Set.ncard_union_eq hd]
    exact Set.ncard_le_ncard (Set.union_subset h₁ h₂)
  apply le_trans _ (Nat.pow_le_pow_left hadd 2)
  rw [← mul_assoc]
  exact four_mul_le_sq_add _ _

private lemma must_move (h : G ≤ H) {p q : Perm S}
    (hp : p ∈ H) (hq : q ∈ centralizer (G : Set (Perm S)))
    (s : S) (hne : p (q s) ≠ q (p s)) :
    p s ∉ orbit G s ∨ q s ∉ orbit (centralizer (H : Set (Perm S))) s := by
  by_contra! hx
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp hx.1
  obtain ⟨b, hb⟩ := mem_orbit_iff.mp hx.2
  change a.val s = p s at ha
  change b.val s = q s at hb
  apply hne
  calc
    _ = b.val (p s) := by
      rw [← hb]
      exact Equiv.congr_fun (mem_centralizer_iff.mp b.property _ hp) s
    _ = a.val (b.val s) := by
      rw [← ha]
      exact Equiv.congr_fun (mem_centralizer_iff.mp b.property _ (h a.property)).symm s
    _ = q (p s) := by
      rw [hb, ← ha]
      exact Equiv.congr_fun (mem_centralizer_iff.mp hq _ a.property) s

variable [Fintype S]

private def weight (G : Subgroup (Perm S)) := ∏ s, sizeAt G s

private lemma weight_pos (G : Subgroup (Perm S)) : 0 < weight G :=
  prod_pos fun s _ ↦ (Set.ncard_pos (Set.toFinite _)).mpr ⟨s, mem_orbit_self s⟩

private lemma weight_le (G : Subgroup (Perm S)) :
    weight G ≤ Fintype.card S ^ Fintype.card S := by
  simpa only [weight, prod_const, card_univ, Nat.card_eq_fintype_card] using
    prod_le_prod (s := univ) (f := sizeAt G) (g := fun _ ↦ Nat.card S)
      (fun s _ ↦ Set.ncard_le_card (orbit G s))

private lemma weight_step (h : G ≤ H) {p q : Perm S}
    (hp : p ∈ H) (hq : q ∈ centralizer (G : Set (Perm S))) :
    2 ^ Nat.card {s // p (q s) ≠ q (p s)} *
      (weight G * weight (centralizer (H : Set (Perm S)))) ≤
      weight H * weight (centralizer (G : Set (Perm S))) := by
  classical
  have step (s : S) :
      (if p (q s) ≠ q (p s) then 4 else 1) * (sizeAt G s * sizeAt G (p s) *
        (sizeAt (centralizer (H : Set (Perm S))) s *
          sizeAt (centralizer (H : Set (Perm S))) (q s))) ≤
      sizeAt H s ^ 2 * sizeAt (centralizer (G : Set (Perm S))) s ^ 2 := by
    have a := enlarge h hp s
    have b := enlarge (centralizer_le (show (G : Set (Perm S)) ⊆ H from h)) hq s
    split
    case isFalse =>
      rw [one_mul]
      exact Nat.mul_le_mul a.1 b.1
    next hne =>
      rcases must_move h hp hq s hne with hl | hr
      · rw [← mul_assoc]
        exact Nat.mul_le_mul (a.2 hl) b.1
      · rw [mul_left_comm]
        exact Nat.mul_le_mul a.1 (b.2 hr)
  have hall := prod_le_prod (s := univ) (fun s _ ↦ step s)
  simp only [prod_mul_distrib, ← prod_filter, prod_const, prod_pow, Equiv.prod_comp p (sizeAt G),
    Equiv.prod_comp q (sizeAt (centralizer (H : Set (Perm S))))] at hall
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_pow, mul_pow, mul_pow, ← pow_mul,
    mul_comm _ 2, pow_mul]
  simpa only [weight, sq, show 2 * 2 = (4 : ℕ) from rfl] using hall

/-- Under triangular commutation the total number of diagonal disagreements is
at most twice the state count times its binary logarithm, allowing partial agreement. -/
public theorem pow_sum_disagreements_le [Fintype I] [LinearOrder I]
    (P Q : I → Perm S) (hoff : ∀ i j, i < j → Commute (P i) (Q j)) :
    2 ^ (∑ i, Nat.card {s // P i (Q i s) ≠ Q i (P i s)}) ≤
      (Fintype.card S ^ Fintype.card S) ^ 2 := by
  let d (i : I) := Nat.card {s // P i (Q i s) ≠ Q i (P i s)}
  let L (t : Finset I) := Subgroup.closure (P '' (t : Set I))
  let R (t : Finset I) := centralizer (L t : Set (Perm S))
  let w := Fintype.card S
  have chain (t : Finset I) : 2 ^ (∑ j ∈ t, d j) * weight (R t) ≤ w ^ w * weight (L t) := by
    induction t using Finset.induction_on_max with
    | empty =>
      rw [sum_empty, pow_zero, one_mul]
      exact (weight_le _).trans (Nat.le_mul_of_pos_right _ (weight_pos _))
    | insert i t hlt ih =>
      have hle : L t ≤ L (insert i t) :=
        closure_mono (Set.image_mono (coe_subset.mpr (subset_insert _ _)))
      have hp : P i ∈ L (insert i t) :=
        Subgroup.subset_closure (Set.mem_image_of_mem _ (mem_insert_self _ _))
      have hq : Q i ∈ R t := by
        dsimp only [R, L]
        rw [centralizer_closure, mem_centralizer_iff]
        rintro _ ⟨j, hj, rfl⟩
        exact hoff _ _ (hlt j hj)
      have step : 2 ^ d i * (weight (L t) * weight (R (insert i t))) ≤
          weight (L (insert i t)) * weight (R t) := weight_step hle hp hq
      rw [sum_insert (fun hi ↦ (hlt i hi).false), pow_add]
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (weight_pos (R t)) (weight_pos (L t)))
      calc
        _ = (2 ^ (∑ j ∈ t, d j) * weight (R t)) *
            (2 ^ d i * (weight (L t) * weight (R (insert i t)))) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul ih step
        _ = _ := by ac_rfl
  rw [sq]
  exact (Nat.le_mul_of_pos_right _ (weight_pos (R univ))).trans
    ((chain univ).trans (Nat.mul_le_mul_left _ (weight_le _)))

/-- A triangular family on `W` points has at most `2 log₂ W` permutation pairs.
No commutation relation is imposed below the diagonal or within either family. -/
public theorem pow_le_card_sq_of_triangular [Nonempty S] [Fintype I] [LinearOrder I]
    (P Q : I → Perm S) (hoff : ∀ i j, i < j → Commute (P i) (Q j))
    (hdiag : ∀ i s, P i (Q i s) ≠ Q i (P i s)) :
    2 ^ Fintype.card I ≤ Fintype.card S ^ 2 := by
  apply (Nat.pow_le_pow_iff_left (n := Fintype.card S) Fintype.card_pos.ne').mp
  have hd (i : I) : Nat.card {s // P i (Q i s) ≠ Q i (P i s)} = Fintype.card S := by
    simp [hdiag, Nat.card_eq_fintype_card]
  rw [← pow_mul, ← pow_mul (Fintype.card S), mul_comm 2 (Fintype.card S), pow_mul (Fintype.card S)]
  simpa only [hd, sum_const, card_univ, smul_eq_mul] using pow_sum_disagreements_le P Q hoff

/-- The triangular bound is attained on every power of four. Each coordinate supports
four pairs. The lower triangle can have partial agreement, so this is sharpness for the
group theorem alone. -/
public theorem exists_triangular_perms (r : ℕ) :
    ∃ P Q : Fin (4 * r) → Perm (Fin r → Fin 4),
      (∀ i j, i < j → Commute (P i) (Q j)) ∧
      (∀ i s, P i (Q i s) ≠ Q i (P i s)) := by
  let a (i : Fin 4) : Perm (Fin 4) :=
    if i = 0 then swap 0 1 * swap 2 3 else if i = 1 then swap 0 2 * swap 1 3
    else if i = 2 then swap 0 1 else swap 0 2
  let b (i : Fin 4) := a (Fin.rev i)
  have off : ∀ i j, i < j → ∀ s, a i (b j s) = b j (a i s) := by
    unfold b a
    decide
  have diag : ∀ i s, a i (b i s) ≠ b i (a i s) := by
    unfold b a
    decide
  let pos (i : Fin (4 * r)) : Fin r := ⟨i.val / 4, by omega⟩
  let slot (i : Fin (4 * r)) : Fin 4 := ⟨i.val % 4, by omega⟩
  let lift (f : Fin 4 → Perm (Fin 4)) (i : Fin (4 * r)) : Perm (Fin r → Fin 4) :=
    piCongrRight fun j => if pos i = j then f (slot i) else 1
  refine ⟨lift a, lift b, ?_, ?_⟩
  · intro i j hij
    apply Perm.ext
    intro s
    funext t
    simp only [lift, Perm.mul_apply, piCongrRight_apply, Pi.map_apply]
    by_cases hi : pos i = t <;> by_cases hj : pos j = t
    · have hpos := congrArg Fin.val (hi.trans hj.symm)
      change i.val / 4 = j.val / 4 at hpos
      simp only [hi, hj, ↓reduceIte]
      apply off
      change i.val % 4 < j.val % 4
      omega
    all_goals simp [hi, hj]
  · intro i s h
    have he := congrFun h (pos i)
    exact diag (slot i) (s (pos i)) (by simpa [lift] using he)

end Cslib.Catalytic

end
