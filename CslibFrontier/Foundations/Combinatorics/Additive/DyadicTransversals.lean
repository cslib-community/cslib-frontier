/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Scores of pairs from partial transversals

A cyclic group of order twice a power of two has a unique involution.
Sets avoiding antipodal pairs have a sharp bound on their score against
an arbitrary antipodal sign. The proof uses a signed version of the
Dyson transform.

## Main result

* `partial_transversal_score_bound` controls a signed sum on two sets of sizes
  `a` and `b` in a group of order `2 * D`. It forces at least
  `⌊(a + b - D)² / 4⌋` misses for a sign function when `a + b ≥ D`.
  Taking one set of size `D` controls the largest values of the convolution
  of two full transversals.
-/

open Finset

namespace Cslib

private def loss (r : ℤ) := (max r 0) ^ 2 / 4

-- Each pair of opposite and equal matches pays for one lost positive term.
private theorem charge (i j r : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hr : r ≤ i + j) :
    loss r ≤ i * j + loss (r - 2 * j) + loss (r - 2 * i) := by
  have one (a b : ℤ) (ha : 0 ≤ a) (hab : r ≤ a + b) (h : 2 * a ≤ r) :
      loss r ≤ a * b + loss (r - 2 * a) := by
    unfold loss
    rw [max_eq_left (by omega : 0 ≤ r), max_eq_left (by omega : 0 ≤ r - 2 * a)]
    have : r ^ 2 ≤ 4 * (a * b) + (r - 2 * a) ^ 2 := by nlinarith
    omega
  have hp (x : ℤ) : 0 ≤ loss x := Int.ediv_nonneg (sq_nonneg _) (by decide)
  by_cases hi' : 2 * i ≤ r
  · linarith only [one i j hi hr hi', hp (r - 2 * j)]
  by_cases hj' : 2 * j ≤ r
  · linarith only [one j i hj (by omega) hj', hp (r - 2 * i)]
  have h : max r 0 ^ 2 ≤ 4 * (i * j) := by
    rw [sq]
    calc
      _ ≤ (2 * i) * (2 * j) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
      _ = _ := by ring
  have : loss r ≤ i * j := by unfold loss; omega
  linarith only [this, hp (r - 2 * i), hp (r - 2 * j)]

variable {G : Type} [AddCommGroup G]

private def sep (v : G) (A : Finset G) := ∀ x ∈ A, x + v ∉ A
private def tr (v : G) (A : Finset G) := A.map (Equiv.addRight v).toEmbedding

private theorem mem_tr {x v : G} {A : Finset G} : x ∈ tr v A ↔ x - v ∈ A := by
  simp [tr, sub_eq_add_neg]

private theorem card_tr (v : G) (A : Finset G) : #(tr v A) = #A := card_map _

private theorem sep_tr {v : G} {A : Finset G} (h : sep v A) (e : G) : sep v (tr e A) := by
  simp only [sep, mem_tr]
  intro x hx
  rw [show x + v - e = x - e + v by abel]
  exact h _ hx

private theorem no_period {v : G} (hv : ∀ d : G, d ≠ 0 → ∃ k : ℕ, k • d = v)
    {A : Finset G} (ha : sep v A) (hne : A.Nonempty) {d : G} (hd : d ≠ 0) :
    ∃ x ∈ A, x + d ∉ A := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk⟩ := hv d hd
  by_contra! h
  apply ha x hx
  rw [← hk]
  clear hk
  induction k with
  | zero => simpa
  | succ k ih => rw [succ_nsmul, ← add_assoc]; exact h _ ih

private theorem shift [DecidableEq G] {v : G} (hv : ∀ d : G, d ≠ 0 → ∃ k : ℕ, k • d = v)
    {A B : Finset G} (ha : sep v A) (hne : A.Nonempty) (hb : 1 < #B) :
    ∃ e, 0 < #(A ∩ tr e B) ∧ #(A ∩ tr e B) < #B := by
  obtain ⟨y, hy, z, hz, hne'⟩ := one_lt_card.mp hb
  obtain ⟨x, hx, hn⟩ := no_period hv ha hne (sub_ne_zero.mpr hne'.symm)
  refine ⟨x - y, card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, ?_⟩⟩, ?_⟩
  · rwa [mem_tr, sub_sub_cancel]
  · conv_rhs => rw [← card_tr (x - y) B]
    apply card_lt_card
    refine ⟨inter_subset_right, fun h => hn ?_⟩
    apply (mem_inter.mp (h (x := x + (z - y)) ?_)).1
    rwa [mem_tr, show x + (z - y) - (x - y) = z by abel]

private def score (f : G → ℤ) (A B : Finset G) := ∑ x ∈ A, ∑ y ∈ B, f (x + y)

private theorem score_comm (f : G → ℤ) (A B : Finset G) : score f A B = score f B A := by
  unfold score
  rw [sum_comm]
  simp only [add_comm]

private theorem score_add [DecidableEq G] (f : G → ℤ) (A B C : Finset G) (h : Disjoint A B) :
    score f (A ∪ B) C = score f A C + score f B C := sum_union h

private theorem score_tr {v : G} {f : G → ℤ} (hf : ∀ x, f (x + v) = -f x) (A B : Finset G) :
    score f (tr v A) B = -score f A B := by
  simp only [score, tr, sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    add_right_comm _ v, hf, sum_neg_distrib]

private theorem crude {f : G → ℤ} (hf : ∀ x, f x ≤ 1) (A B : Finset G) :
    score f A B ≤ (#A : ℤ) * #B := by
  simpa [score] using sum_le_sum (s := A) fun x _ => sum_le_sum (s := B) fun y _ => hf (x + y)

variable [DecidableEq G]

private theorem score_add_right (f : G → ℤ) (A B C : Finset G) (h : Disjoint B C) :
    score f A (B ∪ C) = score f A B + score f A C := by
  rw [score_comm, score_add _ _ _ _ h, score_comm f B, score_comm f C]

-- After translating the second set, I consists of matches and J of opposite
-- matches. The residual sets X and Y occupy disjoint classes modulo the
-- half-period. The two mixed terms between I and J cancel.
private theorem transform {v : G} {f : G → ℤ} (hf : ∀ x, f (x + v) = -f x)
    (I J X Y : Finset G)
    (h₁ : Disjoint I J) (h₂ : Disjoint (I ∪ J) X)
    (h₃ : Disjoint I (tr v J)) (h₄ : Disjoint (I ∪ tr v J) Y)
    (h₅ : Disjoint I X) (h₆ : Disjoint (I ∪ X) Y)
    (h₇ : Disjoint (tr v J) (tr v X)) (h₈ : Disjoint (tr v J ∪ tr v X) Y) :
    score f (I ∪ J ∪ X) (I ∪ tr v J ∪ Y) =
    score f (I ∪ X ∪ Y) I + score f (tr v J ∪ tr v X ∪ Y) J + score f X Y := by
  simp only [score_add _ _ _ _ h₁, score_add _ _ _ _ h₂, score_add_right _ _ _ _ h₃,
    score_add_right _ _ _ _ h₄, score_add _ _ _ _ h₅, score_add _ _ _ _ h₆,
    score_add _ _ _ _ h₇, score_add _ _ _ _ h₈]
  rw [score_comm f I (tr v J), score_comm f J (tr v J), score_comm f X (tr v J)]
  simp only [score_tr hf]
  rw [score_comm f I Y, score_comm f J Y, score_comm f J X]
  ring

omit [DecidableEq G] in
private theorem mem_flip {v x : G} (hv : v + v = 0) (A : Finset G) :
    x ∈ tr v A ↔ x + v ∈ A := by
  rw [mem_tr, sub_eq_add_neg, neg_eq_of_add_eq_zero_left hv]

omit [DecidableEq G] in
private theorem size_sep [Fintype G] {v : G} {A : Finset G} (h : sep v A) :
    2 * #A ≤ Fintype.card G := by
  classical
  have hd : Disjoint A (tr v A) := by
    refine disjoint_left.mpr fun x hx he => ?_
    exact h _ (mem_tr.mp he) (by simpa)
  simpa only [card_union_of_disjoint hd, card_tr, two_mul] using card_le_univ (A ∪ tr v A)

private theorem split [Fintype G] {v : G} (hv : v + v = 0) {f : G → ℤ}
    (hf : ∀ x, f (x + v) = -f x) {A B : Finset G}
    (ha : sep v A) (hb : sep v B) (hp : 0 < #(A ∩ B)) (hl : #(A ∩ B) < #B) :
    ∃ U V I J X Y : Finset G, sep v U ∧ sep v V ∧ sep v I ∧ sep v J ∧
      #I < #B ∧ #J < #B ∧ 2 * (#I + #J + #X + #Y) ≤ Fintype.card G ∧
      #A = #I + #J + #X ∧ #B = #I + #J + #Y ∧
      #U = #I + #X + #Y ∧ #V = #J + #X + #Y ∧
      score f A B = score f U I + score f V J + score f X Y := by
  let I := A ∩ B
  let J := A ∩ tr v B
  let X := A \ (B ∪ tr v B)
  let Y := B \ (A ∪ tr v A)
  have ht (x : G) : x + v + v = x := by rw [add_assoc, hv, add_zero]
  unfold sep at ha hb
  have d₁ : Disjoint I J := by
    simp only [I, J, disjoint_left, mem_inter, mem_flip hv]; grind
  have d₂ : Disjoint (I ∪ J) X := by
    simp only [I, J, X, disjoint_left, mem_inter, mem_sdiff, mem_union]; grind
  have d₃ : Disjoint I (tr v J) := by
    simp only [I, J, disjoint_left, mem_inter, mem_flip hv, ht]; grind
  have d₄ : Disjoint (I ∪ tr v J) Y := by
    simp only [I, J, Y, disjoint_left, mem_inter, mem_sdiff, mem_union, mem_flip hv, ht]; grind
  have d₅ : Disjoint I X := d₂.mono_left subset_union_left
  have d₆ : Disjoint (I ∪ X) Y := by
    simp only [I, X, Y, disjoint_left, mem_inter, mem_sdiff, mem_union]; grind
  have d₇ : Disjoint (tr v J) (tr v X) := by
    simp only [J, X, disjoint_left, mem_flip hv, mem_inter, mem_sdiff, mem_union, ht]; grind
  have d₈ : Disjoint (tr v J ∪ tr v X) Y := by
    simp only [J, X, Y, disjoint_left, mem_flip hv, mem_inter, mem_sdiff, mem_union, ht]; grind
  have ea : A = I ∪ J ∪ X := by
    ext; simp only [I, J, X, mem_inter, mem_union, mem_sdiff]; grind
  have eb : B = I ∪ tr v J ∪ Y := by
    ext; simp only [I, J, Y, mem_inter, mem_union, mem_sdiff, mem_flip hv, ht]; grind
  have ca := congrArg Finset.card ea
  have cb := congrArg Finset.card eb
  rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁] at ca
  rw [card_union_of_disjoint d₄, card_union_of_disjoint d₃, card_tr] at cb
  have hw : sep v (A ∪ Y) := by
    simp only [sep, Y, mem_sdiff, mem_union, mem_flip hv, ht]; grind
  have hd : Disjoint A Y := by simp only [Y, disjoint_left, mem_sdiff, mem_union]; grind
  have hs := size_sep hw
  rw [card_union_of_disjoint hd, ca] at hs
  change 0 < #I at hp
  refine ⟨I ∪ X ∪ Y, tr v J ∪ tr v X ∪ Y, I, J, X, Y, ?_, ?_, ?_, ?_, hl,
    by omega, hs, ca, cb, ?_, ?_, ?_⟩
  · simp only [sep, I, X, Y, mem_union, mem_inter, mem_sdiff, mem_flip hv, ht]; grind
  · simp only [sep, J, X, Y, mem_union, mem_inter, mem_sdiff, mem_flip hv, ht]; grind
  · exact fun x hx hy => ha x (mem_inter.mp hx).1 (mem_inter.mp hy).1
  · exact fun x hx hy => ha x (mem_inter.mp hx).1 (mem_inter.mp hy).1
  · rw [card_union_of_disjoint d₆, card_union_of_disjoint d₅]
  · rw [card_union_of_disjoint d₈, card_union_of_disjoint d₇, card_tr, card_tr]
  · exact (congrArg₂ (score f) ea eb).trans (transform hf I J X Y d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈)

private def budget (D : ℕ) (A B : Finset G) : ℤ :=
  #A * (#B : ℤ) - 2 * loss ((#A : ℤ) + #B - D)

omit [AddCommGroup G] [DecidableEq G] in
private theorem combine {D : ℕ} {A B U V I J X Y : Finset G}
    (hs : #I + #J + #X + #Y ≤ D)
    (ha : #A = #I + #J + #X) (hb : #B = #I + #J + #Y)
    (hu : #U = #I + #X + #Y) (hv : #V = #J + #X + #Y) :
    budget D U I + budget D V J + (#X : ℤ) * #Y ≤ budget D A B := by
  let r := (#A : ℤ) + #B - D
  have h := charge #I #J r (by omega) (by omega) (by unfold r; omega)
  rw [show r - 2 * #J = (#U : ℤ) + #I - D by unfold r; omega,
    show r - 2 * #I = (#V : ℤ) + #J - D by unfold r; omega] at h
  have he : (#A : ℤ) * #B = #U * (#I : ℤ) + #V * (#J : ℤ) + #X * (#Y : ℤ) +
      2 * (#I * (#J : ℤ)) := by
    rw [ha, hb, hu, hv]
    push_cast
    ring
  unfold budget
  unfold r at h
  linarith only [he, h]

omit [DecidableEq G] in
private theorem score_bound [Fintype G] {D : ℕ} (hc : Fintype.card G = 2 * D)
    {v : G} (hv : v + v = 0) (hgen : ∀ z : G, z ≠ 0 → ∃ k : ℕ, k • z = v)
    (A B : Finset G) (ha : sep v A) (hb : sep v B) (f : G → ℤ)
    (hf : ∀ x, f (x + v) = -f x) (hle : ∀ x, f x ≤ 1) : score f A B ≤ budget D A B := by
  classical
  -- Both recursive calls shrink the second argument, even when J is empty.
  generalize heB : #B = b
  induction b using Nat.strong_induction_on generalizing A B f with
  | _ b ih =>
    subst b
    by_cases h : #A + #B ≤ D + 1
    · have hz : loss ((#A : ℤ) + #B - D) = 0 := by
        have ht : max ((#A : ℤ) + #B - D) 0 = 0 ∨ max ((#A : ℤ) + #B - D) 0 = 1 := by omega
        unfold loss
        rcases ht with he | he <;> rw [he] <;> decide
      simpa only [budget, hz, mul_zero, sub_zero] using crude hle A B
    have h₁ := size_sep ha
    have h₂ := size_sep hb
    obtain ⟨e, hp, hl⟩ := shift (B := B) hgen ha (card_pos.mp (by omega)) (by omega)
    let g := fun x => f (x - e)
    have hg (x) : g (x + v) = -g x := by
      unfold g
      rw [show x + v - e = x - e + v by abel, hf]
    have hle' (x) : g x ≤ 1 := hle _
    have he : score f A B = score g A (tr e B) := by
      simp only [score, tr, sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight, g,
        ← add_assoc, add_sub_cancel_right]
    rw [he, show budget D A B = budget D A (tr e B) by simp only [budget, card_tr]]
    obtain ⟨U, V, I, J, X, Y, hU, hV, hI, hJ, hI', hJ', hs, ea, eb, eu, ev, eq⟩ :=
      split hv hg ha (sep_tr hb e) hp (by rwa [card_tr])
    rw [eq]
    rw [card_tr] at hI' hJ'
    exact le_trans (add_le_add (add_le_add (ih _ hI' U I hU hI g hg hle' rfl)
      (ih _ hJ' V J hV hJ g hg hle' rfl)) (crude hle' X Y)) (combine (by omega) ea eb eu ev)

private theorem half_multiple {n : ℕ} [NeZero n] (m : ℕ) (x : ZMod (2 * n))
    (hx : x ≠ 0) (hz : (2 ^ m : ℕ) • x = 0) : ∃ k : ℕ, k • x = ↑n := by
  induction m generalizing x with
  | zero => simp [hx] at hz
  | succ m ih =>
    by_cases h : x + x = 0
    · have he : x.val ≠ 0 := mt (ZMod.val_eq_zero x).mp hx
      have hl : 2 * n ≤ x.val + x.val := by
        by_contra! hn
        have ht := ZMod.val_add_of_lt (a := x) (b := x) hn
        rw [h, ZMod.val_zero] at ht
        omega
      have ht := ZMod.val_add_val_of_le (a := x) (b := x) hl
      rw [h, ZMod.val_zero] at ht
      refine ⟨1, ?_⟩
      have ht' := ZMod.natCast_zmod_val x
      rw [show x.val = n by omega] at ht'
      exact (one_smul ℕ x).trans ht'.symm
    · rw [pow_succ, mul_smul, two_smul] at hz
      obtain ⟨k, hk⟩ := ih (x + x) h hz
      exact ⟨k * 2, by rw [mul_smul, two_smul, hk]⟩

/-- A sharp bound on the signed sum of a pair of partial transversals.
A and B each contain at most one lift of each residue modulo the half-period.
The score function changes sign under translation by that half-period. -/
public theorem partial_transversal_score_bound (d : ℕ)
    (A B : Finset (ZMod (2 * 2 ^ d))) (f : ZMod (2 * 2 ^ d) → ℤ)
    (ha : ∀ x ∈ A, x + ↑(2 ^ d : ℕ) ∉ A) (hb : ∀ x ∈ B, x + ↑(2 ^ d : ℕ) ∉ B)
    (hf : ∀ x, f (x + ↑(2 ^ d : ℕ)) = -f x) (hle : ∀ x, f x ≤ 1) :
    (∑ x ∈ A, ∑ y ∈ B, f (x + y)) ≤
      #A * (#B : ℤ) - 2 * (max ((#A : ℤ) + #B - ↑(2 ^ d : ℕ)) 0 ^ 2 / 4) := by
  refine score_bound (D := 2 ^ d) (ZMod.card _) (v := ↑(2 ^ d : ℕ)) ?_ ?_ A B ha hb f hf hle
  · rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  · intro x hx
    apply half_multiple (d + 1) x hx
    rw [pow_succ', nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Cslib
