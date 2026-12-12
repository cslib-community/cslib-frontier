/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
public import Mathlib.SetTheory.Cardinal.Finite
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.KLocality.Exposure
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Combinatorics.CubeRectangles

/-!
# Linear lower bounds for order-three localization

Fix a forbidden pattern in each four-bit block. No supported word may realize
one of these patterns. Require every word of opposite parity in all blocks to
be supported, apart from a specified exceptional set. This covers products of
parity checks, four-literal clauses and mixtures of the two. The masses can
be arbitrary and the remaining words may satisfy additional restrictions.

Regard the hidden extensions of each word as its available colors. One rectangle
of the same color in two parity slices gives eight zeros of a cubic energy.
Exchanging the second pair between slices preserves the total energy. If the
slices differ only where both rectangle directions vary, some crossed row hits
a forbidden pattern. So the rectangle and color recover the slice on those
coordinates. This gives 28 possible encodings per block. The two applications
of Cauchy–Schwarz contribute a factor of 128, giving 3584 in the fourth moment.

## Main results

* `IsKLocal.four_block_count` charges for the minimum number of completions.
* `four_block_deletion_lower` allows an exceptional set of absent words.
* `four_block_product_lower` gives a linear lower bound on the number of hidden
  bits for arbitrary order-three lifts.
-/

public section

namespace Cslib.BitString

open Finset Function

variable {J : Type*}

/-- A family of bit pairs. In block `i`, the first row starts at `a i` and has
parity `t i`. The second row starts at `b i` and has parity `u i`. -/
private def parityGrid (a b t u : J → Bool) (p : J × Bool × Bool) : Bool :=
  if p.2.1 then b p.1 ^^ (p.2.2 && u p.1) else a p.1 ^^ (p.2.2 && t p.1)

private theorem small_side (s : Finset (J × Bool × Bool)) (hs : s.card ≤ 3)
    (f : J × Bool × Bool → Bool) :
    ∃ side d : Bool, ∀ p ∈ s, p.2.1 = side → f p = d := by
  have h : ∃ side : Bool, (s.filter fun p => p.2.1 = side).card ≤ 1 := by
    have hc := card_filter_add_card_filter_not (s := s) (fun p => p.2.1 = true)
    simp only [Bool.not_eq_true] at hc
    by_cases ht : (s.filter fun p => p.2.1 = true).card ≤ 1
    · exact ⟨true, ht⟩
    exact ⟨false, by omega⟩
  obtain ⟨side, he⟩ := h
  by_cases h' : ∃ p ∈ s, p.2.1 = side
  · obtain ⟨p, hp, heq⟩ := h'
    exact ⟨side, f p, fun q hq hq' =>
      congrArg f (card_le_one.mp he q (mem_filter.mpr ⟨hq, hq'⟩)
        p (mem_filter.mpr ⟨hp, heq⟩))⟩
  exact ⟨side, false, fun p hp heq => (h' ⟨p, hp, heq⟩).elim⟩

private theorem observe_bit (a t : Bool → Bool) (x z c : Bool)
    (h : t false ≠ t true → a false ≠ a true) :
    (a x ^^ (c && t z)) =
      (a (x ^^ (c && (t false ^^ t true))) ^^ (c && t (!z))) := by
  cases c
  · simp
  by_cases ht : t false = t true
  · cases z <;> simp [ht]
  have hi := h ht
  cases x <;> cases z <;> simp [Bool.eq_not_of_ne ht, Bool.eq_not_of_ne hi]

private def switch (side d : Bool) (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if side then (x.1, x.2.1 ^^ d, x.2.2) else (x.1 ^^ d, x.2.1, !x.2.2)

private theorem switch_involutive (side d : Bool) : Involutive (switch side d) := by
  intro x
  cases side <;> cases d <;> simp [switch]

private theorem grid_reindex (a b t : Bool → J → Bool)
    (h : ∀ i, t false i ≠ t true i → a false i ≠ a true i ∧ b false i ≠ b true i)
    (s : Finset (J × Bool × Bool)) (hs : s.card ≤ 3) :
    ∃ e : Equiv.Perm (Bool × Bool × Bool), ∀ x, ∀ p ∈ s,
      parityGrid (a x.1) (b x.2.1) (t x.2.2) (t x.2.2) p =
        parityGrid (a (e x).1) (b (e x).2.1) (t (e x).2.2) (t (!(e x).2.2)) p := by
  obtain ⟨side, d, hd⟩ := small_side s hs
    (fun p => p.2.2 && (t false p.1 ^^ t true p.1))
  refine ⟨(switch_involutive side d).toPerm _, ?_⟩
  intro x p hp
  let y := switch side d x
  change parityGrid _ _ _ _ p =
    parityGrid (a y.1) (b y.2.1) (t y.2.2) (t (!y.2.2)) p
  cases side <;> cases he : p.2.1 <;> simp only [parityGrid, he, y, switch, ↓reduceIte,
    Bool.false_eq_true, Bool.not_not]
  · rw [← hd p hp he]
    exact observe_bit (fun r => a r p.1) (fun r => t r p.1) x.1 x.2.2 p.2.2
      (fun h' => (h _ h').1)
  rw [← hd p hp he]
  exact observe_bit (fun r => b r p.1) (fun r => t r p.1) x.2.1 x.2.2 p.2.2
    (fun h' => (h _ h').2)

/-- The sum of any cubic energy is preserved by exchanging the parity selector
on one of the two rows. The same selector is shared by every block. -/
private theorem sum_parityGrid_eq (a b t : Bool → J → Bool)
    (h : ∀ i, t false i ≠ t true i → a false i ≠ a true i ∧ b false i ≠ b true i)
    {E : (J × Bool × Bool → Bool) → ℝ} (hE : E ∈ lowDegree ℝ (J × Bool × Bool) 3) :
    ∑ x : Bool × Bool × Bool, E (parityGrid (a x.1) (b x.2.1) (t x.2.2) (t x.2.2)) =
      ∑ x : Bool × Bool × Bool, E (parityGrid (a x.1) (b x.2.1) (t x.2.2) (t (!x.2.2))) := by
  induction hE using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    obtain ⟨e, he⟩ := grid_reindex a b t h s hs
    rw [← Equiv.sum_comp e (fun x =>
      monomial ℝ s (parityGrid (a x.1) (b x.2.1) (t x.2.2) (t (!x.2.2))))]
    exact sum_congr rfl fun x _ => prod_congr rfl fun p hp => congrArg (bitVal ℝ) (he x p hp)
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, sum_add_distrib, hf, hg]
  | smul r f _ hf => simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hf]

private def translateGrid (z x : J × Bool × Bool → Bool) (i : J × Bool × Bool) :=
  z i ^^ (x i ^^ (i.2.1 && i.2.2))

private theorem grid_parity (z : J × Bool × Bool → Bool) (a b t : J → Bool) (j : J) :
    parityOn univ (fun i => translateGrid z (parityGrid a b t t) (j, i)) ≠
      parityOn univ (fun i => z (j, i)) := by
  let v (i : Bool × Bool) := parityGrid a b t t (j, i) ^^ (i.1 && i.2)
  change parityOn univ ((fun i => z (j, i)) + v) ≠ _
  have hv : parityOn univ v = true := by
    simp only [v, parityGrid]
    cases a j <;> cases b j <;> cases t j <;> decide
  rw [parityOn_add, hv]
  simp

private theorem exists_false {s : Bool → Bool} (hs : s false ≠ s true) : ∃ i, s i = false := by
  by_cases h : s false = false
  · exact ⟨false, h⟩
  exact ⟨true, by grind⟩

private theorem rectangle_unique (z : J × Bool × Bool → Bool) (a b t : Bool → J → Bool)
    (h : ∀ j, t false j ≠ t true j → a false j ≠ a true j ∧ b false j ≠ b true j)
    {E : (J × Bool × Bool → Bool) → ℝ} (hE : E ∈ lowDegree ℝ (J × Bool × Bool) 3)
    (hn : ∀ x, 0 ≤ E x)
    (hz : ∀ x, E x = 0 → ∀ j, ∃ i, translateGrid z x (j, i) ≠ z (j, i))
    (hs : ∀ u v w, E (parityGrid (a u) (b v) (t w) (t w)) = 0) : t false = t true := by
  have he := (sum_parityGrid_eq a b t h hE).symm
  simp only [hs, sum_const_zero] at he
  funext j
  by_contra ht
  obtain ⟨ha, hb⟩ := h j ht
  obtain ⟨u, hu⟩ := exists_false (s := fun i => a i j) ha
  obtain ⟨v, hv⟩ := exists_false (s := fun i => b i j) hb
  obtain ⟨w, hw⟩ := exists_false (s := fun i => t i j) ht
  have hw' : t (!w) j = true := by
    cases w <;> grind
  have hzero := (sum_eq_zero_iff_of_nonneg (fun _ _ => hn _)).mp he (u, v, w) (mem_univ _)
  obtain ⟨⟨r, s⟩, hne⟩ := hz _ hzero j
  cases r <;> cases s <;> simp [translateGrid, parityGrid, hu, hv, hw, hw'] at hne

private def gridWord (z : J × Bool × Bool → Bool)
    (w : (J → Bool) × (J → Bool) × (J → Bool)) :=
  translateGrid z (parityGrid w.2.2 w.2.1 w.1 w.1)

private theorem gridWord_injective (z : J × Bool × Bool → Bool) :
    Function.Injective (gridWord z) := by
  rintro ⟨t, b, a⟩ ⟨u, d, c⟩ h
  have ha : a = c := funext fun j => by
    simpa [gridWord, translateGrid, parityGrid] using congrFun h (j, false, false)
  have hb : b = d := funext fun j => by
    simpa [gridWord, translateGrid, parityGrid] using congrFun h (j, true, false)
  subst c d
  have ht : t = u := funext fun j => by
    simpa [gridWord, translateGrid, parityGrid] using congrFun h (j, false, true)
  rw [ht]

/-- **Counting with deletions.** Up to `B.card` of the required words may be
missing and the others have at least `M` completions. The constant is `7 * 8^3`,
so without deletions this gives `8^r M^4 ≤ 7^r 2^(4m)`. -/
theorem IsKLocal.four_block_count [Fintype J] {H : Type*} [Fintype H]
    {q : PMF (((J × Bool × Bool) ⊕ H) → Bool)} {M : ℕ}
    (hq : IsKLocal 3 q) (z : J × Bool × Bool → Bool) (B : Finset (J × Bool × Bool → Bool))
    (hmiss : ∀ x y, Sum.elim x y ∈ q.support → ∀ j, ∃ i, x (j, i) ≠ z (j, i))
    (hall : ∀ x : J × Bool × Bool → Bool, x ∉ B →
      (∀ j, parityOn univ (fun i => x (j, i)) ≠ parityOn univ (fun i => z (j, i))) →
      M ≤ Nat.card {y // Sum.elim x y ∈ q.support}) :
    ((8 ^ Fintype.card J - B.card) * M) ^ 4 ≤
      3584 ^ Fintype.card J * (2 ^ Fintype.card H) ^ 4 := by
  classical
  obtain ⟨E, hE, hn, hz, _⟩ := hq.exists_support_energy
  let F (y : H → Bool) (x) := E (Sum.elim (translateGrid z x) y)
  have hd (y) : F y ∈ lowDegree ℝ (J × Bool × Bool) 3 := by
    apply comp_mem_lowDegree (φ := fun x => Sum.elim (translateGrid z x) y) _ hE
    rintro (i | i)
    · simp only [Sum.elim_inl, translateGrid, Bool.xor_comm (z i), Bool.xor_assoc]
      cases (i.2.1 && i.2.2) ^^ z i
      · simpa using bitVal_mem_lowDegree (R := ℝ) i
      simpa [bitVal_not, Pi.sub_def] using one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) i)
    exact const_mem_lowDegree 1 (bitVal ℝ (y i))
  let P (a b t : J → Bool) (y : H → Bool) :=
    Sum.elim (translateGrid z (parityGrid a b t t)) y ∈ q.support
  refine le_trans (Nat.pow_le_pow_left ?_ 4) (cube_rectangle_multicount P ?_)
  · let G := univ.filter fun w => gridWord z w ∉ B
    have hg : 8 ^ Fintype.card J - B.card ≤ G.card := by
      have hc := card_le_card_of_injOn (gridWord z)
        (s := univ.filter fun w => gridWord z w ∈ B) (t := B)
        (fun _ hw => (mem_filter.mp hw).2) (gridWord_injective z).injOn
      have ht := card_filter_add_card_filter_not (s := univ) (fun w => gridWord z w ∈ B)
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, ← mul_pow, ← mul_pow] at ht
      change _ + G.card = 8 ^ Fintype.card J at ht
      omega
    let count (w : (J → Bool) × (J → Bool) × (J → Bool)) :=
      Nat.card {y // Sum.elim (gridWord z w) y ∈ q.support}
    calc
      _ ≤ ∑ _w ∈ G, M := by simpa using Nat.mul_le_mul_right M hg
      _ ≤ ∑ w ∈ G, count w := sum_le_sum fun ⟨t, b, a⟩ hw =>
        hall _ (mem_filter.mp hw).2 (grid_parity z a b t)
      _ ≤ ∑ w, count w := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp only [Fintype.sum_prod_type, count, gridWord, P]
  intro a a' b b' t t' y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ he
  let pair (u v : J → Bool) (r : Bool) := if r then v else u
  refine rectangle_unique z (pair a a') (pair b b') (pair t t')
    (fun j hj => ⟨fun h => hj (he j (.inl h)), fun h => hj (he j (.inr h))⟩)
    (hd y) (fun _ => hn _) (fun _ hx => hmiss _ y ((hz _).mp hx)) ?_
  intro u v w
  apply (hz _).mpr
  change P (pair a a' u) (pair b b' v) (pair t t' w) y
  cases u <;> cases v <;> cases w <;> assumption

/-- **Order-three direct product with deletions.** A constant surviving fraction of
the required words still costs linearly many hidden bits. -/
theorem four_block_deletion_lower [Fintype J] {p : PMF (J × Bool × Bool → Bool)} {m : ℕ}
    (z : J × Bool × Bool → Bool) (B : Finset (J × Bool × Bool → Bool))
    (hmiss : ∀ x ∈ p.support, ∀ j, ∃ i, x (j, i) ≠ z (j, i))
    (hall : ∀ x : J × Bool × Bool → Bool, x ∉ B →
      (∀ j, parityOn univ (fun i => x (j, i)) ≠ parityOn univ (fun i => z (j, i))) →
      x ∈ p.support)
    (h : localizationComplexity 3 p ≤ m) :
    (8 ^ Fintype.card J - B.card) ^ 4 ≤ 3584 ^ Fintype.card J * (2 ^ m) ^ 4 := by
  classical
  obtain ⟨l, hl, q, hq, rfl⟩ := localizationComplexity_le_iff.mp h
  have hbound := hq.four_block_count (M := 1) z B
    (fun x y hy => hmiss x (by rw [PMF.support_map]; exact ⟨_, hy, rfl⟩)) (by
      intro x hB hx
      have hm := hall x hB hx
      rw [PMF.support_map] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      apply Nat.card_pos_iff.mpr
      refine ⟨⟨⟨u ∘ Sum.inr, ?_⟩⟩, inferInstance⟩
      rwa [show Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u by
        funext i
        cases i <;> rfl])
  rw [mul_one, Fintype.card_fin] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide) hl) _))

/-- **Order-three direct product.** Fix one missing pattern per four-bit block.
If all words having the opposite parity in every block are supported, an order-three
localization using `m` hidden bits for `r` blocks satisfies `8^r ≤ 7^r * 2^(4*m)`.
No uniformity or independence of the distribution or the lift is assumed. -/
theorem four_block_product_lower [Fintype J] {p : PMF (J × Bool × Bool → Bool)} {m : ℕ}
    (z : J × Bool × Bool → Bool)
    (hmiss : ∀ x ∈ p.support, ∀ j, ∃ i, x (j, i) ≠ z (j, i))
    (hall : ∀ x : J × Bool × Bool → Bool,
      (∀ j, parityOn univ (fun i => x (j, i)) ≠ parityOn univ (fun i => z (j, i))) →
      x ∈ p.support)
    (h : localizationComplexity 3 p ≤ m) :
    8 ^ Fintype.card J ≤ 7 ^ Fintype.card J * (2 ^ m) ^ 4 := by
  have he := four_block_deletion_lower z ∅ hmiss (fun x _ => hall x) h
  rw [card_empty, Nat.sub_zero, pow_right_comm, show 8 ^ 4 = 512 * 8 by decide,
    show 3584 = 512 * 7 by decide, mul_pow, mul_pow, mul_assoc] at he
  exact Nat.le_of_mul_le_mul_left he (by positivity)

end Cslib.BitString
