/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.HeavyCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Different thresholds for pairs and triples of patterns

Each position determines a pattern of four bits giving its sides in four cuts.
When two patterns suffice they are complements and the two selected blocks support
a dominance query. Three patterns lead to a different counting problem on triples.
The two reductions benefit from different block sizes.

## Main result

* `Cslib.BitString.exists_pair_or_triple_cover` gives an original two-threshold bound.
  With equal halves, `a ≤ b / 4` and `6 * b + 2 * a < m` suffice for two complementary
  patterns occurring more than `a` times each, or three patterns occurring more than
  `b` times each and meeting all eight sides.

The strict inequality `6 * b + 2 * a < m` is sharp. For `b > 0` and `4 * a ≤ b`, split
patterns by their first bit. On side zero give the two constant three-bit suffixes
weight `a` and the other six weight `b`. On side one give the constant suffixes
weight `3 * b - 2 * a` and the rest weight `a`. All eight sides have mass `6 * b + 2 * a`.
Every complementary pair has an end of weight `a`, and no pattern on side zero exceeds `b`.
-/

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : (ι → Bool) → ℕ) {m a b : ℕ}

/-- If no complementary pair reaches the first threshold, a single pattern cannot
account for almost all of one side. Count the four sides opposite that pattern. -/
private theorem pattern_mass_lt (hι : Fintype.card ι = 4)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hgap : 3 * (∑ x, w x) + 22 * a < 7 * m)
    (hp : ∀ x, a < w x → w (fun i => !x i) ≤ a) (x : ι → Bool) (hx : a < w x) :
    w x + 7 * a < m := by
  let z : ι → Bool := fun i => !x i
  have hl := card_nsmul_le_sum univ
    (fun i => ∑ y : ι → Bool with y i = z i, w y) m fun i _ => hside i (z i)
  rw [card_univ, hι, Nat.nsmul_eq_mul, sum_comm' (t' := univ)
    (s' := fun y : ι → Bool => univ.filter fun i => y i = z i) fun _ _ => by simp] at hl
  have hu (y : ι → Bool) :
      (∑ _i ∈ univ.filter (fun i => y i = z i), w y) + (if y = x then 3 * w x else 0) ≤
        3 * w y + if y = z then a else 0 := by
    rw [sum_const, Nat.nsmul_eq_mul]
    by_cases h : y = x
    · subst y
      simp [z]
    rw [ite_eq_right h, add_zero]
    by_cases he : y = z
    · subst y
      rw [ite_eq_left rfl, filter_true_of_mem fun _ _ => rfl, card_univ, hι]
      have : w z ≤ a := hp x hx
      omega
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have hs : (univ.filter fun j => y j = z j) ⊂ univ :=
      ⟨subset_univ _, fun hsub => hi (mem_filter.mp (hsub (mem_univ i))).2⟩
    have hc := card_lt_card hs
    rw [card_univ, hι] at hc
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (show _ ≤ 3 from Nat.le_of_lt_succ hc))
  have h := sum_le_sum (s := univ) fun y _ => hu y
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h
  omega

/-- Every side contains two patterns above the first threshold. Their complements
give two discounts in the upper bound for the opposite side. -/
private theorem exists_heavy_on_side (hι : Fintype.card ι = 4)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hgap : 3 * (∑ x, w x) + 22 * a < 7 * m) (hsmall : 6 * b + 2 * a < m)
    (hab : a ≤ b) (hp : ∀ x, a < w x → w (fun i => !x i) ≤ a) (i : ι) (v : Bool) :
    ∃ x : ι → Bool, b < w x ∧ x i = v := by
  let S := fun c : Bool => univ.filter fun x : ι → Bool => x i = c
  have hc (c : Bool) : #(S c) = 8 := by
    rw [show 8 = 2 ^ (4 - 1 : ℕ) by decide]
    simpa only [S, Fintype.piFinset_univ, card_univ, Fintype.card_bool, hι] using
      Fintype.card_filter_piFinset_const_eq_of_mem univ i (mem_univ c)
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ S (!v), a < w y := by
    by_contra! hn
    have hu := sum_le_card_nsmul _ (fun x => w x) a hn
    rw [hc, Nat.nsmul_eq_mul] at hu
    have := (hside i (!v)).trans hu
    omega
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ (S (!v)).erase y, a < w z := by
    by_contra! hn
    have hu := sum_le_card_nsmul _ (fun x => w x) a hn
    rw [card_erase_of_mem hy, hc, Nat.nsmul_eq_mul] at hu
    have hl : m ≤ ∑ x ∈ S (!v), w x := hside i (!v)
    rw [← sum_erase_add _ w hy] at hl
    have := pattern_mass_lt w hι hside hgap hp y hy'
    omega
  let f := fun (x : ι → Bool) (j : ι) => !x j
  have hinv : Function.Involutive f := fun x => funext fun j => Bool.not_not (x j)
  have flip (x) (hx : x ∈ S (!v)) : f x ∈ S v :=
    mem_filter.mpr ⟨mem_univ _, by simp [f, (mem_filter.mp hx).2]⟩
  have hyf := flip y hy
  have hzf := mem_erase.mpr ⟨hinv.injective.ne (mem_erase.mp hz).1, flip z (mem_erase.mp hz).2⟩
  by_contra! hn
  have hu := sum_le_card_nsmul (((S v).erase (f y)).erase (f z)) (fun x => w x) b
    fun x hx => le_of_not_gt fun h => hn x h (mem_filter.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
  have hl : m ≤ ∑ x ∈ S v, w x := hside i v
  rw [← sum_erase_add _ w hyf, ← sum_erase_add _ w hzf] at hl
  rw [card_erase_of_mem hzf, card_erase_of_mem hyf, hc, Nat.nsmul_eq_mul] at hu
  have hfy : w (f y) ≤ a := hp y hy'
  have hfz : w (f z) ≤ a := hp z hz'
  omega

/-- Add the same mass to both ends of every pair containing a heavy pattern.
Every side gains the same amount. The lighter ends stay below the heavy threshold. -/
private theorem exists_small_cover_of_four_heavy (hι : Fintype.card ι = 4)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hp : ∀ x, a < w x → w (fun i => !x i) ≤ a) (hab : a ≤ b)
    (hgap : (∑ x, w x) + 9 * b + 8 * a < 4 * m)
    (hcard : 4 ≤ #{x | b < w x}) :
    ∃ s : Finset (ι → Bool), #s < 4 ∧ (∀ x ∈ s, b < w x) ∧ (∀ i v, ∃ x ∈ s, x i = v) := by
  let f := fun (x : ι → Bool) (j : ι) => !x j
  have hf : Function.Involutive f := fun x => funext fun j => Bool.not_not (x j)
  let u := fun x => if b < w x then b - a else 0
  let d := ∑ x, u x
  let W := fun x => w x + (u x + u (f x))
  have hd : 4 * (b - a) ≤ d := by
    unfold d u
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have mass (i : ι) (v : Bool) : m + d ≤ ∑ x : ι → Bool with x i = v, W x := by
    have he : (∑ x : ι → Bool with x i = v, u (f x)) =
        ∑ x : ι → Bool with x i ≠ v, u x := by
      rw [sum_filter, sum_filter]
      refine Fintype.sum_equiv hf.toPerm _ _ fun x => ?_
      change _ = if f x i ≠ v then u (f x) else 0
      cases v <;> simp [f]
    unfold W
    rw [sum_add_distrib, sum_add_distrib, he, sum_filter_add_sum_filter_not]
    exact Nat.add_le_add_right (hside i v) d
  have total : (∑ x, W x) = (∑ x, w x) + (d + d) := by
    unfold W
    rw [sum_add_distrib, sum_add_distrib]
    have he : (∑ x, u (f x)) = d := Fintype.sum_equiv hf.toPerm _ _ fun _ => rfl
    rw [he]
  obtain ⟨s, hs, hw, hc, _⟩ := exists_small_heavy_cover W (b := b) hι.ge mass (by
    rw [hι, total]
    omega)
  refine ⟨s, hι ▸ hs, fun x hx => ?_, hc⟩
  by_contra! hn
  have hu := hw x hx
  unfold W u at hu
  rw [ite_eq_right (not_lt.mpr hn)] at hu
  split at hu
  next h =>
    have := hp (f x) (hab.trans_lt h)
    change w (f (f x)) ≤ a at this
    rw [hf x] at this
    omega
  next => omega

/-- Four cuts with at least `m` positions on each side admit a complementary pair above
the first threshold or a covering triple above both thresholds. Either threshold may be
zero. The strict second inequality is sharp, including for equal halves. -/
public theorem exists_pair_or_triple_cover (hι : Fintype.card ι = 4)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hgap : 3 * (∑ x, w x) + 22 * a < 7 * m) (hsmall : 6 * b + 2 * a < m) :
    (∃ x, a < w x ∧ a < w (fun i => !x i)) ∨
      ∃ s : Finset (ι → Bool), #s = 3 ∧ (∀ x ∈ s, max a b < w x) ∧ (∀ i v, ∃ x ∈ s, x i = v) := by
  by_cases h : ∃ x, a < w x ∧ a < w (fun i => !x i)
  · exact Or.inl h
  push Not at h
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have htwo : m + m ≤ ∑ x, w x := by
    apply (Nat.add_le_add (hside i true) (hside i false)).trans_eq
    simpa using sum_filter_add_sum_filter_not univ (fun x : ι → Bool => x i = true) w
  let B := max a b
  have hab : a ≤ B := le_max_left _ _
  have hB : 6 * B + 2 * a < m := by
    unfold B
    omega
  obtain ⟨s, hs, hw, hc⟩ : ∃ s : Finset (ι → Bool), #s < 4 ∧ (∀ x ∈ s, B < w x) ∧
      (∀ i v, ∃ x ∈ s, x i = v) := by
    by_cases hcard : 4 ≤ #{x | B < w x}
    · exact exists_small_cover_of_four_heavy w hι hside h hab (by omega) hcard
    refine ⟨univ.filter fun x => B < w x, lt_of_not_ge hcard,
      fun _ hx => (mem_filter.mp hx).2, fun j v => ?_⟩
    obtain ⟨x, hx, he⟩ := exists_heavy_on_side w hι hside hgap hB hab h j v
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, he⟩
  refine Or.inr ⟨s, le_antisymm (Nat.le_of_lt_succ hs) ?_, hw, hc⟩
  obtain ⟨x, hx, hxi⟩ := hc i true
  obtain ⟨y, hy, hyi⟩ := hc i false
  have hne : y ≠ (fun j => !x j) :=
    ne_of_apply_ne w (ne_of_gt ((h x (hab.trans_lt (hw x hx))).trans_lt (hab.trans_lt (hw y hy))))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨z, hz, hzj⟩ := hc j (!x j)
  refine two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, ?_, ?_, ?_⟩
  · exact ne_of_apply_ne (fun u => u i) (by simp [hxi, hyi])
  · exact ne_of_apply_ne (fun u => u j) (by simp [hzj])
  · exact ne_of_apply_ne (fun u => u j) (hzj ▸ hj)

end Cslib.BitString
