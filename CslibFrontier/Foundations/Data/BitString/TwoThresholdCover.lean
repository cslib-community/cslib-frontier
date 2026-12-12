/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.HeavyCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Different thresholds for pairs and triples of patterns

Each position determines a pattern of four bits giving its sides in four cuts.
When two patterns suffice they are complements and the two selected blocks support
a dominance query. Three patterns lead to a different counting problem on triples.
The two reductions benefit from different block sizes.

## Main result

* `Cslib.BitString.exists_pair_or_triple_cover` gives an original two-threshold bound.
  With equal halves, `4 * a ≤ 3 * b` and `6 * b + 2 * a < m` suffice for two complementary
  patterns occurring more than `a` times each, or three patterns occurring more than
  `b` times each and meeting all eight sides.

The strict inequality `6 * b + 2 * a < m` is sharp. For `b > 0` and `4 * a < 3 * b`, split
patterns by their first bit. On side zero give the two constant three-bit suffixes
weight `a` and the other six weight `b`. On side one give the constant suffixes
weight `3 * b - 2 * a` and the rest weight `a`. All eight sides have mass `6 * b + 2 * a`.
Every complementary pair has an end of weight `a`, and no pattern on side zero exceeds `b`.
-/

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : (ι → Bool) → ℕ) {m a b : ℕ}

/-- Fixing one bit among four leaves eight patterns. -/
private theorem card_four_cut_side (hι : Fintype.card ι = 4) (i : ι) (v : Bool) :
    #{z : ι → Bool | z i = v} = 8 := by
  rw [show 8 = 2 ^ (4 - 1 : ℕ) by decide]
  simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_bool, hι] using
    Fintype.card_filter_piFinset_const_eq_of_mem univ i (mem_univ v)

/-- If one side has no weight above `b`, at most one of its eight weights can be at
most `a`. Two such weights would leave only six other contributions to its mass. -/
private theorem eq_of_light_on_side (hι : Fintype.card ι = 4)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hsmall : 6 * b + 2 * a < m) (i : ι) (v : Bool)
    (hu : ∀ x, x i = v → w x ≤ b)
    {x y : ι → Bool} (hx : x i = v) (hy : y i = v) (hxl : w x ≤ a) (hyl : w y ≤ a) :
    x = y := by
  by_contra hne
  let S := univ.filter fun z : ι → Bool => z i = v
  have hc : #S = 8 := card_four_cut_side hι i v
  have hx' : x ∈ S := mem_filter.mpr ⟨mem_univ _, hx⟩
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨Ne.symm hne, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have hb := sum_le_card_nsmul ((S.erase x).erase y) (fun z => w z) b
    fun z hz => hu z (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2
  have hl : m ≤ ∑ z ∈ S, w z := hside i v
  rw [← sum_erase_add _ w hx', ← sum_erase_add _ w hy'] at hl
  rw [card_erase_of_mem hy', card_erase_of_mem hx', hc, Nat.nsmul_eq_mul] at hb
  omega

/-- A side without a heavy pattern forces all but one pattern on the opposite
side to be light. Looking across a different coordinate then gives two light
patterns on a side without a heavy pattern. -/
private theorem exists_heavy_on_side (hι : Fintype.card ι = 4)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hsmall : 6 * b + 2 * a < m) (hab : a ≤ b)
    (hp : ∀ x, a < w x → w (fun i => !x i) ≤ a) (i : ι) (v : Bool) :
    ∃ x : ι → Bool, b < w x ∧ x i = v := by
  by_contra! hn
  have hu (x : ι → Bool) (hx : x i = v) : w x ≤ b := le_of_not_gt fun h => hn x h hx
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  let f := fun (x : ι → Bool) (k : ι) => !x k
  have hf : Function.Involutive f := fun x => funext fun k => Bool.not_not (x k)
  have unique {x y : ι → Bool} (hx : x i ≠ v) (hy : y i ≠ v)
      (hx' : a < w x) (hy' : a < w y) : x = y := by
    apply hf.injective
    apply eq_of_light_on_side w hι hside hsmall i v hu _ _ (hp x hx') (hp y hy')
    · cases v <;> simpa [f] using hx
    · cases v <;> simpa [f] using hy
  obtain ⟨x, hx, hx'⟩ : ∃ x : ι → Bool, x i ≠ v ∧ a < w x := by
    by_contra! h
    have hle := sum_le_card_nsmul (univ.filter fun x : ι → Bool => x i = !v) (fun x => w x) a
      fun x hx => h x (by simp [(mem_filter.mp hx).2])
    rw [card_four_cut_side hι, Nat.nsmul_eq_mul] at hle
    have := (hside i (!v)).trans hle
    omega
  let y := Function.update x j (!x j)
  have hy : y i ≠ v := by simpa [y, Ne.symm hji] using hx
  have low (z : ι → Bool) (hz : z j = !x j) (hi : z i ≠ v) : w z ≤ a := by
    by_contra! hb
    have he := unique hx hi hx' hb
    simp [← he] at hz
  have hub (z : ι → Bool) (hz : z j = !x j) : w z ≤ b := by
    by_cases hi : z i = v
    · exact hu z hi
    · exact (low z hz hi).trans hab
  have hyj : y j = !x j := by simp [y]
  have he : f x = y := eq_of_light_on_side w hι hside hsmall j (!x j) hub
    rfl hyj (hp x hx') (low y hyj hy)
  simpa [f, y, Ne.symm hji] using congrFun he i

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
    (hgap : (∑ x, w x) + 9 * max a b + 8 * a < 4 * m) (hsmall : 6 * b + 2 * a < m) :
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
    · exact exists_small_cover_of_four_heavy w hι hside h hab hgap hcard
    refine ⟨univ.filter fun x => B < w x, lt_of_not_ge hcard,
      fun _ hx => (mem_filter.mp hx).2, fun j v => ?_⟩
    obtain ⟨x, hx, he⟩ := exists_heavy_on_side w hι hside hB hab h j v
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
