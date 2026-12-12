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
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Missing sums after bounded-degree deletions

## Main results

* `Cslib.matching_sumset_cube` bounds the number `d` of missing sums after deleting
  a partial matching from `A × B` in any finite abelian group. If the two sizes
  add to more than the group order, then `d ^ 3 ≤ 24576 * min #A #B`.
* `Cslib.haar_degree_bound` gives a logarithmic estimate when a fixed positive
  integer `q` annihilates the group. For labels `D` whose pairs use each row
  and column at most `r` times, we prove
  `#D ≤ 16 * q * r * (Nat.log 2 (2 * min #A #B) + 2)` under the same size condition.
  Take for `D` the sums missing after deleting any relation of maximum degree `r`.

These are original results. Lev's Theorem 3 [Lev2000] and Grynkiewicz–Wang's
Theorem 3.2 [GrynkiewiczWang2026] give square-root estimates in this setting.
Duan–Ouyang–Wang [DuanOuyangWang2026, Theorem 1.1(i)] give a cube-root bound
in prime order, allowing bounded degrees and equality in the size condition.
The cubic estimate here assumes a matching. Both results use strict excess. At equality,
taking both sets to be the same index-two subgroup can leave half the group uncovered.

## Cube-root estimate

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

## Logarithmic estimate

Choose a label `z` with fewest representations. The sum over labels `x` of the
losses of the shifts `x - z` is at most twice the total representation count.
The proof uses no distinct-differences hypothesis. Instead it inducts on a
binary size bound. Restriction to cosets bounds how many labels can lie in
a small coset. Repeatedly adjoin a cheapest shift outside the subgroup,
charging each increase of its cost to all labels still outside. The exponent
bound controls the loss of arbitrary multiples of each generator. Too many
labels would therefore give a subgroup of small-loss shifts larger than either
the proper-subgroup bound or the bound from counting shifts.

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

private def Deg (A B D : Finset G) (r : ℕ) : Prop :=
  ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r

private theorem holes_bound (A B : Finset G) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} + #A + #B ≤ Fintype.card G + reps A B i := by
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

private theorem holes_lt (A B : Finset G) (h : Fintype.card G < #A + #B) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} < reps A B i := by
  have := holes_bound A B i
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

omit [Fintype G] in
private theorem rows_iff_degree {A B S : Finset G} : Rows A B S ↔ Deg A B S 1 := by
  constructor
  · intro h a ha
    refine card_le_one.mpr fun b hb c hc => ?_
    exact h a ha b (mem_filter.mp hb).1 c (mem_filter.mp hc).1
      (mem_filter.mp hb).2 (mem_filter.mp hc).2
  · intro h a ha b hb c hc h₁ h₂
    exact card_le_one.mp (h a ha) _ (mem_filter.mpr ⟨hb, h₁⟩) _ (mem_filter.mpr ⟨hc, h₂⟩)

omit [Fintype G] in
private theorem total_reps (A B D : Finset G) (r : ℕ) (hab : Deg A B D r) :
    ∑ z ∈ D, reps A B z ≤ r * #A := by
  simp only [reps, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  rw [← card_filter]
  refine le_trans ?_ (hab a ha)
  refine card_le_card_of_injOn (fun z => z - a) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).2, by rw [add_sub_cancel]; exact (mem_filter.mp hz).1⟩

private theorem many_small_shifts (A B D : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) :
    #D ≤ #A ∧ ∃ S ⊆ D, #D ≤ 2 * #S ∧ ∀ i ∈ S, ∀ j ∈ S, #D * loss A (i - j) ≤ 4 * #A := by
  have ht : ∑ z ∈ D, reps A B z ≤ #A := by
    simpa using total_reps A B D 1 (rows_iff_degree.mp hab)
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

private theorem small_side (X : Finset G) (m c : ℕ) (hl : ∀ g, 2 * c * loss X g ≤ m) :
    c * min #X (Fintype.card G - #X) ≤ m := by
  have hs := sum_le_sum (s := univ) fun g _ => hl g
  rw [← mul_sum, loss_total, sum_const, card_univ, smul_eq_mul] at hs
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  refine le_trans ?_ hs
  have he := Nat.add_sub_of_le (card_le_univ X)
  generalize Fintype.card G - #X = b at *
  have h₁ := Nat.mul_le_mul_left b (min_le_left #X b)
  have h₂ := Nat.mul_le_mul_left #X (min_le_right #X b)
  rw [← he]
  nlinarith only [Nat.mul_le_mul_left c h₁, Nat.mul_le_mul_left c h₂]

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
private theorem slice_degree (A B S : Finset G) {r : ℕ} (h : Deg A B S r) (x y : G) :
    Deg (slice H A x) (slice H B y) (slice H S (x + y)) r := by
  intro u hu
  refine le_trans ?_ (h (x + (u : G)) (mem_filter.mp hu).2)
  refine card_le_card_of_injOn (fun v : H => y + (v : G)) ?_
    (fun _ _ _ _ he => Subtype.ext (add_left_cancel he))
  intro v hv
  obtain ⟨hv, hs⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨(mem_filter.mp hv).2, ?_⟩
  rw [add_add_add_comm]
  exact (mem_filter.mp hs).2

end

-- Some pair of cosets summing to the label coset retains the strict size inequality.
private theorem good_slices (A B S : Finset G) (r : ℕ)
    (h : Fintype.card G < #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (H : AddSubgroup G) [Fintype H] (s : G) (hd : ∀ i ∈ S, i - s ∈ H) :
    ∃ x : G, Fintype.card H < #(slice H A x) + #(slice H B (s - x)) ∧
      Deg (slice H A x) (slice H B (s - x)) (slice H S s) r ∧
      Deg (slice H B (s - x)) (slice H A x) (slice H S s) r ∧ #(slice H S s) = #S := by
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
    refine card_bij' (fun u _ => s + (u : G)) (fun i hi => ⟨i - s, hd i hi⟩)
      (fun _ hu => (mem_filter.mp hu).2) ?_ ?_ ?_
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩
    · exact fun u _ => Subtype.ext (add_sub_cancel_left s (u : G))
    · exact fun i _ => add_sub_cancel _ _
  have h₁ := slice_degree H A B S hab x (s - x)
  have h₂ := slice_degree H B A S hba (s - x) x
  rw [add_sub_cancel] at h₁
  rw [sub_add_cancel] at h₂
  exact ⟨x, hx, h₁, h₂, hT⟩

private theorem restrict_coset (A B S : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B S) (hba : Rows B A S) (hs : 2 ≤ #S)
    (H : AddSubgroup G) [Fintype H]
    (hd : ∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) (hl : ∀ g ∈ H, 64 * loss A g ≤ #A) :
    ∃ X Y T : Finset H, Fintype.card H < #X + #Y ∧ Rows X Y T ∧ Rows Y X T ∧
      #T = #S ∧ 16 * min #X #Y ≤ #A := by
  obtain ⟨s, hs'⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨x, hx, h₁, h₂, hT⟩ :=
    good_slices A B S 1 h (rows_iff_degree.mp hab) (rows_iff_degree.mp hba)
      H s (fun i hi => hd i hi s hs')
  rw [← rows_iff_degree] at h₁ h₂
  refine ⟨_, _, _, hx, h₁, h₂, hT, ?_⟩
  have hcol := columns_bound _ _ _ h₂ (hT.symm ▸ hs)
  have hb := small_side (slice H A x) #A 32 fun g => by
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

omit [Fintype G] [DecidableEq G] in
private theorem double_card [Finite G] {H K : AddSubgroup G} (hK : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have h := AddSubgroup.card_lt_of_lt hK
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (Nat.dvd_sub (AddSubgroup.card_dvd_of_le hK.le) (dvd_refl _))
  omega

-- Adjoining a new generator doubles the order and adds at most q shifts to each path.
omit [Fintype G] in
private theorem extend_loss [Finite G] (A : Finset G) (q : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (H : AddSubgroup G) (x : G) (hx : x ∉ H)
    (b : ℕ) (hb : ∀ g ∈ H, loss A g ≤ b) :
    ∃ K : AddSubgroup G, 2 * Nat.card H ≤ Nat.card K ∧
      (∀ g ∈ K, loss A g ≤ b + q * loss A x) ∧ H ≤ K := by
  let K := H ⊔ AddSubgroup.zmultiples x
  have hK : H < K := lt_of_le_not_ge le_sup_left fun h =>
    hx (h ((show AddSubgroup.zmultiples x ≤ K from le_sup_right) (AddSubgroup.mem_zmultiples x)))
  refine ⟨K, ?_, ?_, hK.le⟩
  · exact double_card hK
  · intro g hg
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hg
    rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at hz
    obtain ⟨n, rfl⟩ := hz
    rw [nsmul_eq_mod_nsmul n (he x)]
    refine (loss_add A _ _).trans (add_le_add (hb y hy) ?_)
    have bound (m : ℕ) : loss A (m • x) ≤ m * loss A x := by
      induction m with
      | zero => simp [loss, filter_notMem_eq_sdiff]
      | succ m ih =>
        rw [succ_nsmul, Nat.succ_mul]
        exact (loss_add _ _ _).trans (Nat.add_le_add_right ih _)
    exact (bound _).trans (Nat.mul_le_mul_right _ (Nat.mod_lt n hq).le)

-- Raising the cutoff charges every label outside the current coset.
open scoped Classical in
private theorem raise_floor {ι : Type*} (D U : Finset ι) (hu : U ⊆ D)
    (w : ι → ℕ) (t v n : ℕ) (ht : t ≤ v) (hn : n ≤ #U) (hv : ∀ x ∈ U, v ≤ w x) :
    (∑ x ∈ D, min t (w x)) + n * v ≤ (∑ x ∈ D, min v (w x)) + n * t := by
  have h := sum_le_sum (s := D) fun x _ =>
    (show min t (w x) + (if x ∈ U then v - t else 0) ≤ min v (w x) from by
      split
      · have := hv x (by assumption)
        omega
      · omega)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset hu, sum_const, smul_eq_mul] at h
  have hh := Nat.mul_le_mul_right (v - t) hn
  rw [Nat.mul_sub] at hh
  omega

-- Each doubling spends one unit of rank. The floor tracks costs already charged
-- to labels still outside the subgroup.
open scoped Classical in
omit [Fintype G] in
private theorem grow_rank [Finite G] (A D : Finset G) (z : G) (q c k : ℕ)
    (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) →
      c * (k - i) < #{x ∈ D | x - z ∉ H}) :
    ∃ H : AddSubgroup G, 2 ^ k ≤ Nat.card H ∧
      ∀ g ∈ H, c * loss A g ≤ ∑ x ∈ D, q * loss A (x - z) := by
  classical
  let w (x : G) := q * loss A (x - z)
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ (H : AddSubgroup G) (b t : ℕ), 2 ^ i ≤ Nat.card H ∧ (∀ g ∈ H, loss A g ≤ b) ∧
        c * b + c * (k - i) * t ≤ ∑ x ∈ D, min t (w x) ∧
        (∀ x ∈ D, x - z ∉ H → t ≤ w x) := by
    induction i with
    | zero =>
      refine ⟨⊥, 0, 0, by simp, ?_,
        by simp, fun _ _ _ => Nat.zero_le _⟩
      intro g hg
      rw [AddSubgroup.mem_bot.mp hg]
      simp [loss, filter_notMem_eq_sdiff]
    | succ i ih =>
      obtain ⟨H, b, t, hh, hb, hw, ht⟩ := ih (by omega)
      have hstep : c * (k - i) = c * (k - (i + 1)) + c := by
        rw [show k - i = k - (i + 1) + 1 by omega, Nat.mul_succ]
      by_cases h : 2 ^ (i + 1) ≤ Nat.card H
      · refine ⟨H, b, t, h, hb, ?_, ht⟩
        rw [hstep, add_mul] at hw
        omega
      let U := {x ∈ D | x - z ∉ H}
      have hu : c * (k - i) < #U := hout i hi H (by omega)
      obtain ⟨x, hx, hv⟩ := U.exists_min_image w (card_pos.mp (by omega))
      obtain ⟨hd, hn⟩ := mem_filter.mp hx
      have hcost := raise_floor D U (filter_subset _ _) w t (w x) _
        (ht x hd hn) hu.le hv
      obtain ⟨K, hK, hL, hsub⟩ := extend_loss A q hq he H _ hn b hb
      refine ⟨K, b + w x, w x, ?_, hL, ?_, ?_⟩
      · rw [pow_succ']; exact (Nat.mul_le_mul_left 2 hh).trans hK
      · rw [hstep, add_mul, add_mul] at hcost
        rw [hstep, add_mul] at hw
        rw [mul_add]
        omega
      · exact fun y hy hny => hv y (mem_filter.mpr ⟨hy, fun e => hny (hsub e)⟩)
  obtain ⟨H, b, t, hh, hb, hw, _⟩ := aux k le_rfl
  refine ⟨H, hh, fun g hg => (Nat.mul_le_mul_left c (hb g hg)).trans ?_⟩
  exact (le_trans (Nat.le_add_right _ _) hw).trans (sum_le_sum fun _ _ => min_le_right _ _)

-- A subgroup moving few points cannot be the whole group when A is the smaller
-- side and even one label has at most half as many representations as rows.
private theorem period_size (A B : Finset G) (z : G) (H : AddSubgroup G)
    (ha : 0 < #A) (hab : #A ≤ #B) (hz : 2 * reps A B z ≤ #A)
    (hl : ∀ g ∈ H, 8 * loss A g ≤ #A) :
    2 * Nat.card H ≤ Fintype.card G ∧ Nat.card H ≤ 2 * #A := by
  classical
  constructor
  · have hne : H ≠ ⊤ := by
      rintro rfl
      have := holes_bound A B z
      have := small_side A #A 4 (fun g => hl g (by simp))
      omega
    have hd := double_card (lt_top_iff_ne_top.mpr hne)
    rwa [AddSubgroup.card_top, Nat.card_eq_fintype_card (α := G)] at hd
  · let _ := Fintype.ofFinite H
    have hu := few_shifts A (H : Set G).toFinset ha fun g hg => by
      have := hl g (Set.mem_toFinset.mp hg)
      omega
    simpa [Nat.card_eq_fintype_card] using hu

-- Either a small coset captures too many labels, or the greedy procedure
-- produces a large proper subgroup.
open scoped Classical in
private theorem force_large (A B D : Finset G) (q r k : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G < #A + #B)
    (ha : #A ≤ #B) (hab : Deg A B D r) (hbig : 16 * q * r * (k + 1) < #D)
    (hsparse : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) →
      ∀ z, #{x ∈ D | x - z ∈ H} ≤ 16 * q * r * (i + 1)) :
    2 ^ (k + 1) ≤ Fintype.card G ∧ 2 ^ k ≤ 2 * #A := by
  classical
  have ht := total_reps A B D r hab
  obtain ⟨z, _, hm⟩ := D.exists_min_image (reps A B) (card_pos.mp (by omega))
  have hz := (D.card_nsmul_le_sum (reps A B) _ hm).trans ht
  rw [smul_eq_mul] at hz
  have hp := Nat.mul_pos (show 0 < #D by omega) ((Nat.zero_le _).trans_lt (holes_lt A B h z))
  have hr : 0 < r := Nat.pos_of_mul_pos_right (hp.trans_le hz)
  have hA : 0 < #A := Nat.pos_of_mul_pos_left (hp.trans_le hz)
  have hhalf : 2 * reps A B z ≤ #A := by
    have hd : 2 * r ≤ #D := by
      rw [Nat.mul_succ] at hbig
      have hq' := Nat.mul_le_mul_right r hq
      rw [mul_assoc 16 q r] at hbig
      omega
    apply Nat.le_of_mul_le_mul_left _ hr
    nlinarith only [hz, Nat.mul_le_mul_right (reps A B z) hd]
  have htotal : (∑ x ∈ D, q * loss A (x - z)) ≤ q * (2 * (r * #A)) := by
    rw [← mul_sum]
    refine Nat.mul_le_mul_left q ?_
    have hu := sum_le_sum (s := D) fun x _ => shift_loss A B h x z
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hu
    omega
  obtain ⟨H, hs, hl⟩ := grow_rank A D z q (16 * q * r) k hq he (by
    intro i hi H hh
    have := hsparse i hi H hh z
    have := card_filter_add_card_filter_not (s := D) (fun x => x - z ∈ H)
    rw [show k + 1 = i + 1 + (k - i) by omega, mul_add] at hbig
    omega)
  obtain ⟨h₁, h₂⟩ := period_size A B z H hA ha hhalf fun g hg => by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hq hr)
    nlinarith only [(hl g hg).trans htotal]
  rw [pow_succ']
  omega

omit [Fintype G] in
private theorem deg_subset {A B S D : Finset G} {r : ℕ} (hab : Deg A B D r) (hs : S ⊆ D) :
    Deg A B S r := fun a ha =>
  (card_le_card (show {b ∈ B | a + b ∈ S} ⊆ {b ∈ B | a + b ∈ D} from
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hs (mem_filter.mp hx).2⟩)).trans (hab a ha)

private theorem log_bound (k q r : ℕ) (hq : 0 < q) (A B D : Finset G)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G < #A + #B)
    (hab : Deg A B D r) (hba : Deg B A D r)
    (hk : Fintype.card G < 2 ^ (k + 1) ∨ 2 * min #A #B < 2 ^ k) :
    #D ≤ 16 * q * r * (k + 1) := by
  classical
  induction k using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    by_contra! hbig
    have hsparse (i : ℕ) (hi : i < k) (H : AddSubgroup G) (hh : Nat.card H < 2 ^ (i + 1))
        (z : G) : #{x ∈ D | x - z ∈ H} ≤ 16 * q * r * (i + 1) := by
      let _ := Fintype.ofFinite H
      let S := {x ∈ D | x - z ∈ H}
      have hs : S ⊆ D := filter_subset _ _
      obtain ⟨x, hxy, hr, hc, ht⟩ := good_slices A B S r h
        (deg_subset hab hs) (deg_subset hba hs) H z (fun _ hi => (mem_filter.mp hi).2)
      have hex : ∀ x : H, q • x = 0 := fun x => Subtype.ext (he x.val)
      rw [Nat.card_eq_fintype_card] at hh
      change #S ≤ _
      rw [← ht]
      exact ih i hi _ _ _ hex hxy hr hc (Or.inl hh)
    rcases le_total #A #B with ha | ha
    · have := force_large A B D q r k hq he h ha hab hbig hsparse
      omega
    · have := force_large B A D q r k hq he (by omega) ha hba hbig hsparse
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

/-- In the bipartite graph on two copies of a finite abelian group with edges
`a + b ∈ D`, suppose more than half the vertices induce maximum degree at most `r`.
If `q > 0` annihilates the group, its original degree is at most logarithmic in
the smaller selected side for fixed `q` and `r`. Negating the first copy gives
the equivalent Haar graph convention `b - a ∈ D`. -/
public theorem haar_degree_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (q r : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (h : Fintype.card G < #A + #B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 16 * q * r * (Nat.log 2 (2 * min #A #B) + 2) :=
  MissingSums.log_bound (Nat.log 2 (2 * min #A #B) + 1) q r hq A B D he h hab hba
    (Or.inr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))

end Cslib
