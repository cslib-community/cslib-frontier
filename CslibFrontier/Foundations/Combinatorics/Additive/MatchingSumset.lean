/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Tactic.Linarith

/-!
# Sums after deleting a matching

## Main results

* `Cslib.matching_sumset_cube` bounds the number `d` of missing sums after deleting
  a partial matching from `A × B` in any finite abelian group. If the two sizes
  add to more than the group order, then `d ^ 3 ≤ 24576 * min #A #B`.

This is an original result. Lev's Theorem 3 [Lev2000] and Grynkiewicz–Wang's
Theorem 3.2 [GrynkiewiczWang2026] give square-root estimates in this setting.
Duan–Ouyang–Wang [DuanOuyangWang2026, Theorem 1.1(i)] give a cube-root bound
in prime order, allowing bounded degrees and equality in the size condition.
Here the matching and strict inequality matter. At equality, taking both sets
to be the same index-two subgroup can leave half the group uncovered.

## Proof

Call missing sums labels. All pairs carrying these labels form a matching.
Lev's rectangle argument implies the nonzero ordered differences of labels
are distinct. As in the prime-order approach of Duan–Ouyang–Wang, Section 2,
we study shifts that move few points out of the first set. At least half the
labels have few representations, so their differences give quadratically many
such shifts.

The new step handles subgroups. Group shifts into nested balls by how many
points they move out. Every three successive layers contain a translate of
the differences unless a gap occurs. A gap makes the ball invariant under
all the differences. Its stabilizer then contains the differences and consists
of shifts moving out at most a sixty-fourth of the first set.

Pass to two cosets of this stabilizer whose slices still have combined size
greater than the subgroup order. Averaging the loss over the subgroup makes
the first slice small or nearly full. In the latter case the matching makes
the other slice small. Thus the smaller side drops by a factor of at least 16
while at least half the labels survive, enough for induction with exponent three.

## References

* [V. F. Lev, *Restricted Set Addition in Groups, II. A Generalization of the Erdős–Heilbronn
  Conjecture*, Electron. J. Combin. 7 (2000), R4][Lev2000]
* [D. J. Grynkiewicz and R. Wang, *Pollard's theorem in general abelian groups*,
  arXiv:2601.17922 (2026)][GrynkiewiczWang2026]
* [B. Duan, M. Ouyang, and Z. Wang, *Restricted Sumsets with Bounded-Degree Relations Near the
  Critical Line*, preprint (2026)][DuanOuyangWang2026]
-/

open Finset
open scoped Pointwise

namespace Cslib.MissingSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

-- Pairs with sums in D use each row at most once. Swap A and B for columns.
private def Rows (A B D : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, a + b ∈ D → a + c ∈ D → b = c

private def reps (A B : Finset G) (z : G) := #{x ∈ A | z - x ∈ B}

private def loss (A : Finset G) (g : G) := #{x ∈ A | x + g ∉ A}

private theorem holes_lt (A B : Finset G) (h : Fintype.card G < #A + #B) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} < reps A B i := by
  have hle : #{a ∈ A | i - a ∉ B} ≤ #{y ∈ Bᶜ | i - y ∈ A} := by
    refine card_le_card_of_injOn (fun a => i - a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_compl.mpr hb, by rwa [sub_sub_cancel]⟩
  have h₁ := card_filter_add_card_filter_not (s := A) (fun a => i - a ∈ B)
  have h₂ := card_filter_add_card_filter_not (s := Bᶜ) (fun y => i - y ∈ A)
  rw [card_compl] at h₂
  have := card_le_univ B
  unfold reps
  omega

-- Lev (2000), proof of Theorem 3, p. 8. A rectangle would inject the representations
-- of each diagonal label into the holes of the opposite label.
omit [DecidableEq G] in
private theorem sidon (A B D : Finset G) (h : Fintype.card G < #A + #B)
    (hab : Rows A B D) (hba : Rows B A D) {i j k l : G} (hi : i ∈ D) (hj : j ∈ D)
    (hk : k ∈ D) (hl : l ∈ D) (hne : i ≠ j) (he : i - j = k - l) : i = k := by
  classical
  have step {x y z w : G} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
      (hxy : x ≠ y) (hxz : x ≠ z) (eq : x + w = z + y) : reps A B x < reps A B w := by
    refine lt_of_le_of_lt ?_ (holes_lt A B h w)
    refine card_le_card_of_injOn (fun a => y - a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_compl.mpr fun hc => hxy (sub_left_inj.mp
      (hab a ha _ hb _ hc (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]))), ?_⟩
    intro hc
    have e : x - a + (w - (y - a)) = z := by
      rw [sub_sub_eq_add_sub, ← add_sub_assoc, sub_add_eq_add_sub, ← add_assoc,
        add_sub_cancel_right, eq, add_sub_cancel_right]
    have heq := hba _ hb a ha _ hc (by rwa [sub_add_cancel]) (by rwa [e])
    rw [← heq, sub_add_cancel] at e
    exact hxz e
  by_contra hik
  have eq := sub_eq_sub_iff_add_eq_add.mp he
  have hlj : l ≠ j := fun hlj => hik (sub_left_inj.mp (by rwa [hlj] at he))
  have hlk : l ≠ k := fun hlk => hne (sub_eq_zero.mp (by rw [he, hlk, sub_self]))
  exact lt_asymm (step hi hj hk hne hik eq) (step hl hj hk hlj hlk (by rwa [add_comm l]))

-- A shift between two labels loses only representations of one or holes of the other.
private theorem shift_loss (A B : Finset G) (h : Fintype.card G < #A + #B) (i j : G) :
    loss A (i - j) ≤ reps A B i + reps A B j := by
  let L := {x ∈ A | x + (i - j) ∉ A}
  have h₁ : #{x ∈ L | j - x ∈ B} ≤ reps A B j :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h₂ : #{x ∈ L | j - x ∉ B} ≤ #{y ∈ Bᶜ | i - y ∉ A} := by
    refine card_le_card_of_injOn (fun x => j - x) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro x hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_compl.mpr hy, by
      rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc]
      exact (mem_filter.mp hx).2⟩
  have := h₂.trans_lt (holes_lt A B h i)
  have := card_filter_add_card_filter_not (s := L) (fun x => j - x ∈ B)
  change #L ≤ _
  omega

private theorem many_small_shifts (A B D : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) :
    #D ≤ #A ∧ ∃ S ⊆ D, #D ≤ 2 * #S ∧ ∀ i ∈ S, ∀ j ∈ S, #D * loss A (i - j) ≤ 4 * #A := by
  have ht : ∑ z ∈ D, reps A B z ≤ #A := by
    let R (z : G) := {x ∈ A | z - x ∈ B}
    have hd : (D : Set G).PairwiseDisjoint R := by
      intro i hi j hj hne
      refine disjoint_left.mpr fun x hx hy => hne ?_
      obtain ⟨ha, hb⟩ := mem_filter.mp hx
      exact sub_left_inj.mp (hab x ha _ hb _ (mem_filter.mp hy).2
        (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]))
    rw [show reps A B = fun z => #(R z) from rfl, ← card_biUnion hd]
    exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  have hd : #D ≤ #A := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum fun z _ => (Nat.zero_le _).trans_lt (holes_lt A B h z)).trans ht
  let S := {z ∈ D | #D * reps A B z ≤ 2 * #A}
  refine ⟨hd, S, filter_subset _ _, ?_, ?_⟩
  · have hs := (D \ S).card_nsmul_le_sum (fun z => #D * reps A B z) (2 * #A) (by
      intro z hz
      obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
      exact le_of_not_ge fun he => hn (mem_filter.mpr ⟨hz, he⟩))
    rw [smul_eq_mul, ← mul_assoc, ← mul_sum] at hs
    have hb := hs.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans ht))
    have := card_sdiff_add_card_eq_card (show S ⊆ D from filter_subset _ _)
    have := card_le_univ B
    have := Nat.le_of_mul_le_mul_right hb (by omega)
    omega
  · intro i hi j hj
    have he := Nat.mul_le_mul_left #D (shift_loss A B h i j)
    rw [mul_add] at he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega

omit [Fintype G] in
private theorem loss_add (A : Finset G) (g k : G) :
    loss A (g + k) ≤ loss A g + loss A k := by
  let L := {x ∈ A | x + (g + k) ∉ A}
  have h : #{x ∈ L | x + g ∈ A} ≤ loss A k := by
    refine card_le_card_of_injOn (· + g) (fun x hx => ?_) (add_left_injective g).injOn
    obtain ⟨hy, ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha, by rw [add_assoc]; exact (mem_filter.mp hy).2⟩
  have h' : #{x ∈ L | x + g ∉ A} ≤ loss A g :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have he := card_filter_add_card_filter_not (s := L) (fun x => x + g ∈ A)
  change #L ≤ _
  omega

private theorem loss_total (A : Finset G) :
    ∑ g, loss A g = #A * (Fintype.card G - #A) := by
  have h (x : G) : (∑ g : G, if x + g ∉ A then 1 else 0 : ℕ) = Fintype.card G - #A := by
    refine (Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∉ A then (1 : ℕ) else 0)).trans ?_
    rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, card_sdiff_of_subset (subset_univ A),
      card_univ, smul_eq_mul, mul_one]
  have e (g : G) : loss A g = ∑ x ∈ A, if x + g ∉ A then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, loss]
  simp only [e]
  rw [sum_comm]
  exact sum_const_nat fun x _ => h x

private theorem small_side (X : Finset G) (m : ℕ) (hl : ∀ g, 64 * loss X g ≤ m) :
    32 * min #X (Fintype.card G - #X) ≤ m := by
  have hs := sum_le_sum (s := univ) fun g _ => hl g
  rw [← mul_sum, loss_total, sum_const, card_univ, smul_eq_mul] at hs
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  refine le_trans ?_ hs
  have he := Nat.add_sub_of_le (card_le_univ X)
  generalize Fintype.card G - #X = b at *
  have h₁ := Nat.mul_le_mul_left b (min_le_left #X b)
  have h₂ := Nat.mul_le_mul_left #X (min_le_right #X b)
  rw [← he]
  nlinarith

omit [Fintype G] in
private theorem few_shifts [Finite G] (A U : Finset G) (ha : 0 < #A)
    (hu : ∀ g ∈ U, 2 * loss A g ≤ #A) : #U ≤ 2 * #A := by
  let _ := Fintype.ofFinite G
  have h := sum_le_sum (s := U) fun g hg => hu g hg
  rw [← mul_sum, sum_const, smul_eq_mul] at h
  have hb := sum_le_sum (s := univ \ U) fun g _ =>
    (show loss A g ≤ #A from card_filter_le _ _)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ U), card_univ] at hb
  have ht := sum_sdiff (subset_univ U) (f := loss A)
  rw [loss_total] at ht
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [Nat.sub_mul] at hb
  rw [Nat.mul_sub] at ht
  have := Nat.mul_le_mul_right #A (card_le_univ U)
  rw [mul_comm (Fintype.card G) #A] at this hb
  rw [mul_assoc]
  omega

private def ball (A : Finset G) (d i : ℕ) : Finset G :=
  {x : G | d * loss A x ≤ i * (4 * #A)}

-- Translate all nonzero differences into the annulus using a shift in its middle layer.
private theorem grow (A S : Finset G) (d i : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (h : ∃ g ∈ ball A d (i + 2), g ∉ ball A d (i + 1)) :
    #(ball A d i) + #(S.offDiag.image (fun p => p.1 - p.2)) ≤ #(ball A d (i + 3)) := by
  obtain ⟨g, hg, hn⟩ := h
  simp only [ball, mem_filter, mem_univ, true_and, add_mul] at hg hn
  have hsub : ball A d i ⊆ ball A d (i + 3) := by
    simp only [ball, subset_iff, mem_filter, mem_univ, true_and, add_mul]
    omega
  refine le_trans ?_ (le_of_eq ((add_comm _ _).trans (card_sdiff_add_card_eq_card hsub)))
  refine Nat.add_le_add_left (card_le_card_of_injOn (g + ·) ?_ (add_right_injective g).injOn) _
  rintro _ hx
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hx
  obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
  have f := Nat.mul_le_mul_left d (loss_add A g (x - y))
  have b := Nat.mul_le_mul_left d (loss_add A (g + (x - y)) (y - x))
  rw [mul_add] at f
  rw [add_assoc, sub_add_sub_cancel, sub_self, add_zero, mul_add] at b
  have := hs x hx y hy
  have := hs y hy x hx
  simp only [mem_coe, mem_sdiff, ball, mem_filter, mem_univ, true_and, add_mul]
  omega

private theorem periods_of_gap (A S : Finset G) (d i : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (h : ball A d (i + 2) ⊆ ball A d (i + 1)) :
    ∀ x ∈ S, ∀ y ∈ S, x - y ∈ AddAction.stabilizer G (ball A d (i + 1)) := by
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (g) (hg : g ∈ ball A d (i + 1)) :
      g + (x - y) ∈ ball A d (i + 1) := by
    apply h
    have f := Nat.mul_le_mul_left d (loss_add A g (x - y))
    rw [mul_add] at f
    have := hs x hx y hy
    simp only [ball, mem_filter, mem_univ, true_and, add_mul] at hg ⊢
    omega
  intro x hx y hy
  refine AddAction.mem_stabilizer_finset'.mpr fun g hg => ?_
  change x - y + g ∈ _
  rw [add_comm (x - y) g]
  exact step x hx y hy g hg

-- Until a gap appears, each three successive layers pack another copy of the differences.
private theorem find_gap (A S : Finset G) (d n : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (hbig : 2 * #A < n * #(S.offDiag.image (fun p => p.1 - p.2)))
    (ha : 0 < #A) (hd : 768 * n ≤ d) :
    ∃ i, i + 1 ≤ 3 * n ∧ ball A d (i + 2) ⊆ ball A d (i + 1) := by
  by_contra! hn
  have hsteps (k : ℕ) (hk : k ≤ n) :
      k * #(S.offDiag.image (fun p => p.1 - p.2)) ≤ #(ball A d (3 * k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := grow A S d (3 * k) hs (not_subset.mp (hn _ (by omega)))
      rw [Nat.succ_mul, Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans h
  refine hbig.not_ge ((hsteps n le_rfl).trans (few_shifts A _ ha ?_))
  intro g hg
  have he := (mem_filter.mp hg).2
  have hp : n ≠ 0 := by intro e; simp [e] at hbig
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  have hl := Nat.mul_le_mul_right #A hd
  rw [mul_left_comm d]
  nlinarith

private theorem many_differences (A B D S : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) (hba : Rows B A D)
    (hs : S ⊆ D) (hl : #D ≤ 2 * #S) (hd : 4 ≤ #D) :
    #D * #D ≤ 8 * #(S.offDiag.image (fun p => p.1 - p.2)) := by
  have hi : Set.InjOn (fun p : G × G => p.1 - p.2) ↑S.offDiag := by
    rintro ⟨i, j⟩ hp ⟨k, l⟩ hq he
    obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hp
    obtain ⟨hk, hl', _⟩ := mem_offDiag.mp hq
    have e : i = k := sidon A B D h hab hba (hs hi) (hs hj) (hs hk) (hs hl') hne he
    change i - j = k - l at he
    subst k
    exact Prod.ext rfl (sub_right_inj.mp he)
  rw [card_image_of_injOn hi, offDiag_card]
  have h₁ := Nat.mul_le_mul hl hl
  have h₂ := Nat.mul_le_mul_right #S (show 2 ≤ #S by omega)
  have := Nat.sub_add_cancel (show #S ≤ #S * #S by omega)
  nlinarith

-- Two available labels force each column to miss at least one row.
omit [DecidableEq G] in
private theorem columns_bound (X Y T : Finset G) (h : Rows Y X T) (ht : 2 ≤ #T) :
    #Y ≤ 2 * (Fintype.card G - #X) := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp ht
  have bound (z : G) : #{y ∈ Y | z - y ∉ X} ≤ #Xᶜ :=
    card_le_card_of_injOn (fun y => z - y) (fun _ hy => mem_compl.mpr (mem_filter.mp hy).2)
      (fun _ _ _ _ eq => sub_right_inj.mp eq)
  have hcover : Y ⊆ {y ∈ Y | i - y ∉ X} ∪ {y ∈ Y | j - y ∉ X} := by
    intro y hy
    by_cases hiy : i - y ∈ X
    · refine mem_union_right _ (mem_filter.mpr ⟨hy, fun hjy => hij ?_⟩)
      exact sub_left_inj.mp (h y hy _ hiy _ hjy (by rwa [add_sub_cancel])
        (by rwa [add_sub_cancel]))
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hiy⟩)
  rw [← card_compl, two_mul]
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (add_le_add (bound i) (bound j)))

section
variable (H : AddSubgroup G) [Fintype H]

private def slice (A : Finset G) (x : G) : Finset H := {u : H | x + (u : G) ∈ A}

private theorem sum_slice (A : Finset G) :
    ∑ x : G, #(slice H A x) = Fintype.card H * #A := by
  have eq (x : G) : #(slice H A x) = ∑ u : H, if x + (u : G) ∈ A then 1 else 0 := by
    simp [slice]
  simp only [eq]
  rw [sum_comm]
  have h (u : H) : (∑ x : G, if x + (u : G) ∈ A then 1 else 0 : ℕ) = #A :=
    (Equiv.sum_comp (Equiv.addRight (u : G)) (fun x => if x ∈ A then (1 : ℕ) else 0)).trans
      (by simp)
  simp [h]

omit [Fintype G] in
private theorem slice_rows (A B S : Finset G) (h : Rows A B S) (x y : G) :
    Rows (slice H A x) (slice H B y) (slice H S (x + y)) := by
  intro u hu v hv w hw huv huw
  apply Subtype.ext
  apply add_left_cancel (a := y)
  apply h _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2 _ (mem_filter.mp hw).2
  · rw [add_add_add_comm]
    exact (mem_filter.mp huv).2
  · rw [add_add_add_comm]
    exact (mem_filter.mp huw).2

end

-- Some pair of cosets summing to the label coset retains the strict size inequality.
private theorem restrict_coset (A B S : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B S) (hba : Rows B A S) (hs : 2 ≤ #S)
    (H : AddSubgroup G) [Fintype H]
    (hd : ∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) (hl : ∀ g ∈ H, 64 * loss A g ≤ #A) :
    ∃ X Y T : Finset H, Fintype.card H < #X + #Y ∧ Rows X Y T ∧ Rows Y X T ∧
      #T = #S ∧ 16 * min #X #Y ≤ #A := by
  obtain ⟨s, hs'⟩ := card_pos.mp (show 0 < #S by omega)
  have he : ∃ x : G, Fintype.card H < #(slice H A x) + #(slice H B (s - x)) := by
    by_contra! hle
    have hh := sum_le_sum (s := univ) fun x _ => hle x
    have hb : ∑ x : G, #(slice H B (s - x)) = Fintype.card H * #B :=
      (Equiv.sum_comp (Equiv.subLeft s) (fun x => #(slice H B x))).trans (sum_slice H B)
    rw [sum_add_distrib, sum_slice, hb, sum_const, card_univ, smul_eq_mul, ← mul_add,
      mul_comm (Fintype.card G)] at hh
    exact (Nat.mul_lt_mul_of_pos_left h Fintype.card_pos).not_ge hh
  obtain ⟨x, hx⟩ := he
  have hT : #(slice H S s) = #S := by
    refine card_bij' (fun u _ => s + (u : G)) (fun i hi => ⟨i - s, hd i hi s hs'⟩)
      (fun _ hu => (mem_filter.mp hu).2) ?_ ?_ ?_
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩
    · exact fun u _ => Subtype.ext (add_sub_cancel_left s (u : G))
    · exact fun i _ => add_sub_cancel _ _
  have h₁ := slice_rows H A B S hab x (s - x)
  have h₂ := slice_rows H B A S hba (s - x) x
  rw [add_sub_cancel] at h₁
  rw [sub_add_cancel] at h₂
  refine ⟨_, _, _, hx, h₁, h₂, hT, ?_⟩
  have hcol := columns_bound _ _ _ h₂ (hT.symm ▸ hs)
  have hb := small_side (slice H A x) #A fun g => by
    refine le_trans (Nat.mul_le_mul_left _ ?_) (hl g g.property)
    refine card_le_card_of_injOn (fun u : H => x + (u : G)) ?_
      (fun _ _ _ _ he => Subtype.ext (add_left_cancel he))
    intro u hu
    obtain ⟨hx', hn⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp hx').2, fun hm =>
      hn (mem_filter.mpr ⟨mem_univ _, (add_assoc x (u : G) (g : G) ▸ hm)⟩)⟩
  omega

-- If the bound fails, half the labels lie in one coset of a group of approximate periods.
private theorem compress (A B D : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) (hba : Rows B A D)
    (hbig : 24576 * #A < #D ^ 3) :
    ∃ (S : Finset G) (H : AddSubgroup G), S ⊆ D ∧ #D ≤ 2 * #S ∧ 2 ≤ #S ∧
      (∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) ∧ ∀ g ∈ H, 64 * loss A g ≤ #A := by
  obtain ⟨hle, S, hs, hc, hshift⟩ := many_small_shifts A B D h hab
  have hd : 8 ≤ #D := by
    by_contra! he
    have := Nat.mul_le_mul (Nat.mul_le_mul he.le he.le) hle
    rw [pow_succ, sq] at hbig
    omega
  let U := S.offDiag.image (fun p => p.1 - p.2)
  have hu : #D * #D ≤ 8 * #U := many_differences A B D S h hab hba hs hc (by omega)
  have hub : #U ≤ 2 * #A := by
    refine few_shifts A U (by omega) ?_
    intro g hg
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hg
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hp
    have := (Nat.mul_le_mul_right _ hd).trans (hshift x hx y hy)
    change 2 * loss A (x - y) ≤ _
    omega
  have hmul : 24576 * #A < 8 * #U * #D := by
    rw [pow_succ, sq] at hbig
    exact hbig.trans_le (Nat.mul_le_mul_right _ hu)
  have hn : 2 * #A < #D / 768 * #U := by
    have hd' : 1536 < #D := by
      by_contra! he
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hub) he
      nlinarith
    have := Nat.mul_le_mul_left #U (show #D ≤ 1536 * (#D / 768) by omega)
    nlinarith
  obtain ⟨i, hi, hg⟩ := find_gap A S #D (#D / 768) hshift hn (by omega) (by omega)
  refine ⟨S, _, hs, hc, by omega, periods_of_gap A S #D i hshift hg, ?_⟩
  intro g hmem
  have hz : (0 : G) ∈ ball A #D (i + 1) :=
    mem_filter.mpr ⟨mem_univ _, by simp [loss, filter_notMem_eq_sdiff]⟩
  have hx : g + 0 ∈ ball A #D (i + 1) := AddAction.mem_stabilizer_finset'.mp hmem hz
  rw [add_zero] at hx
  have hb := (mem_filter.mp hx).2
  have := Nat.mul_le_mul_right #A (show 256 * (i + 1) ≤ #D by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < #D by omega)
  nlinarith only [this, hb]

-- Recurse on the smaller side. The ambient group may change at every step.
omit [DecidableEq G] in
private theorem bound (n : ℕ) (A B D : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) (hba : Rows B A D)
    (ha : #A ≤ n) : #D ^ 3 ≤ 24576 * #A := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_contra! hbig
    obtain ⟨S, H, hsub, hd, hs, hg, hl⟩ := compress A B D h hab hba hbig
    let _ := Fintype.ofFinite H
    obtain ⟨X, Y, T, hxy, hr, hc, ht, hm⟩ :=
      restrict_coset A B S h (fun a ha b hb c hxy' h₁ h₂ =>
        hab a ha b hb c hxy' (hsub h₁) (hsub h₂))
        (fun b hb a ha c hc h₁ h₂ => hba b hb a ha c hc (hsub h₁) (hsub h₂)) hs H hg hl
    have hpos : 0 < #A := by have := card_le_univ B; omega
    have small : #T ^ 3 ≤ 24576 * min #X #Y := by
      rcases le_total #X #Y with he | he
      · rw [min_eq_left he]
        exact ih #X (by omega) X Y T hxy hr hc le_rfl
      · rw [min_eq_right he]
        exact ih #Y (by omega) Y X T (by omega) hc hr le_rfl
    rw [ht] at small
    have he := Nat.pow_le_pow_left hd 3
    rw [mul_pow] at he
    omega

end Cslib.MissingSums

namespace Cslib

/-- When the side sizes sum to more than the group order, the cube of the number of
sums missing after deleting a matching is at most 24576 times the smaller side size. -/
public theorem matching_sumset_cube {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (R : Finset (G × G)) (h : Fintype.card G < #A + #B)
    (hr : Set.InjOn Prod.fst (R : Set (G × G))) (hc : Set.InjOn Prod.snd (R : Set (G × G))) :
    (Fintype.card G - #(((A ×ˢ B) \ R).image fun p => p.1 + p.2)) ^ 3 ≤
      24576 * min #A #B := by
  let D := (((A ×ˢ B) \ R).image fun p => p.1 + p.2)ᶜ
  have edge (x y : G) (hx : x ∈ A) (hy : y ∈ B) (hs : x + y ∈ D) : (x, y) ∈ R := by
    by_contra he
    exact mem_compl.mp hs (mem_image.mpr ⟨(x, y),
      mem_sdiff.mpr ⟨mem_product.mpr ⟨hx, hy⟩, he⟩, rfl⟩)
  have hab : MissingSums.Rows A B D := fun a ha b hb c hc' h₁ h₂ =>
    congrArg Prod.snd (hr (edge a b ha hb h₁) (edge a c ha hc' h₂) rfl)
  have hba : MissingSums.Rows B A D := fun b hb a ha c hc' h₁ h₂ =>
    congrArg Prod.fst (hc (edge a b ha hb (add_comm b a ▸ h₁))
      (edge c b hc' hb (add_comm b c ▸ h₂)) rfl)
  rw [← card_compl, mul_min]
  exact le_min (MissingSums.bound #A A B D h hab hba le_rfl)
    (MissingSums.bound #B B A D (by omega) hba hab le_rfl)

end Cslib
