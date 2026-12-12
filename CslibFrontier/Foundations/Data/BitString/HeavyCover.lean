/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Heavy patterns covering both sides of several cuts

A position determines a bit pattern, one side choice for each cut. Write `w x` for the
number of positions with pattern `x`. We seek a small set of patterns that meets both
sides of every cut and supplies many positions per pattern.

## Main results

* `Cslib.BitString.exists_small_heavy_cover` is an original bound for `k ≥ 4` cuts. For four
  cuts on `n` positions with at least `m` on each side, `n + 17 * b < 4 * m` suffices for
  an irredundant cover by two or three patterns, each occurring more than `b` times.

The strict inequality matters. Take `b = k - 2`, start each pattern at multiplicity `b`,
delete the zero pattern and add one copy of each unit vector. Each true side gains one
position. Each false side loses `b` and gains `k - 1`, so both sides have multiplicity
`m = (k - 2) * 2 ^ (k - 1) + 1`. Thus `n + m * b = k * m` and all `k` unit vectors
are needed to cover the true sides. For four cuts this gives `b = 2`, `m = 17` and `n = 34`.
-/

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι]

/-- Each member of a minimum cover has a private side. With at least as many members as
coordinates, they are in bijection. -/
private theorem exists_private_sides (s : Finset (ι → Bool)) (hs : 3 ≤ #s)
    (hcard : Fintype.card ι ≤ #s)
    (hpriv : ∀ x ∈ s, ∃ i, ∀ y ∈ s, y i = x i → y = x) :
    ∃ r : ι → (ι → Bool), (∀ i, r i ∈ s) ∧ ∀ i j, r i j = r j j ↔ i = j := by
  choose f hf using fun x : s => hpriv x x.property
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hne
    have hsize : 1 < #(s.erase x.val) := by
      rw [card_erase_of_mem x.property]
      omega
    obtain ⟨z, hz, hzy⟩ := exists_mem_ne hsize y.val
    obtain ⟨hzx, hzs⟩ := mem_erase.mp hz
    have hx : z (f x) ≠ x.val (f x) := mt (hf x z hzs) hzx
    have hy : z (f y) ≠ y.val (f y) := mt (hf y z hzs) hzy
    apply hne
    rw [he] at hx
    exact Subtype.ext (hf y x x.property
      ((Bool.eq_not_of_ne hx.symm).trans (Bool.eq_not_of_ne hy.symm).symm))
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) (by simpa using hcard)⟩
  let e := Equiv.ofBijective f hbij
  refine ⟨fun i => (e.symm i).val, fun i => (e.symm i).property,
    fun i j => ⟨?_, fun hij => by rw [hij]⟩⟩
  intro h
  apply e.symm.injective
  apply Subtype.ext
  apply hf (e.symm j) _ (e.symm i).property
  change (e.symm i).val (e (e.symm j)) = (e.symm j).val (e (e.symm j))
  simpa using h

/-- A minimum cover as large as the dimension forces the entire family into a ball of
radius one. Otherwise one pattern can take the place of two private sides. -/
private theorem exists_center_of_large_cover (hι : 4 ≤ Fintype.card ι)
    (H s : Finset (ι → Bool)) (hsub : s ⊆ H)
    (hpriv : ∀ x ∈ s, ∃ i, ∀ y ∈ s, y i = x i → y = x) (hcard : Fintype.card ι ≤ #s)
    (hmin : ∀ t ⊆ H, (∀ i v, ∃ x ∈ t, x i = v) → #s ≤ #t) :
    ∃ a : ι → Bool, ∀ x ∈ H, #{i | x i = a i} ≤ 1 := by
  classical
  obtain ⟨r, hr, he⟩ := exists_private_sides s (by omega) hcard hpriv
  refine ⟨fun i => r i i, fun x hx => ?_⟩
  by_contra! h
  obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp h
  let d := (univ.erase i).erase j
  have hd : #d = Fintype.card ι - 2 := by
    unfold d
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Nat.sub_sub]
  have hle := hmin (insert x (d.image r)) (insert_subset hx
    (image_subset_iff.mpr (fun k _ => hsub (hr k)))) (by
      intro k v
      by_cases hv : v = r k k
      · by_cases hk : k ∈ d
        · exact ⟨r k, mem_insert_of_mem (mem_image_of_mem _ hk), hv.symm⟩
        refine ⟨x, mem_insert_self _ _, ?_⟩
        rw [hv]
        by_cases hi' : k = i
        · subst k
          exact (mem_filter.mp hi).2
        by_cases hj' : k = j
        · subst k
          exact (mem_filter.mp hj).2
        exact (hk (mem_erase.mpr ⟨hj', mem_erase.mpr ⟨hi', mem_univ k⟩⟩)).elim
      obtain ⟨l, hl, hlk⟩ := exists_mem_ne (s := d) (by omega) k
      have hne : r l k ≠ r k k := mt (he l k).mp hlk
      exact ⟨r l, mem_insert_of_mem (mem_image_of_mem _ hl),
        (Bool.eq_not_of_ne hne).trans (Bool.eq_not_of_ne hv).symm⟩)
  have := hle.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  omega

variable [DecidableEq ι]

/-- Even placing mass `b` on every pattern outside the ball cannot increase the sum of
the opposite side masses by more than the displayed error. -/
private theorem sum_side_le_of_ball (w : (ι → Bool) → ℕ) (b : ℕ) (a : ι → Bool)
    (hrad : ∀ x, b < w x → #{i | x i = a i} ≤ 1)
    (hhalf : ∀ i v, #{x : ι → Bool | x i = v} = 2 ^ (Fintype.card ι - 1))
    (hι : 0 < Fintype.card ι) :
    (∑ i, ∑ x : ι → Bool with x i = a i, w x) ≤
      (∑ x, w x) + ((Fintype.card ι - 2) * 2 ^ (Fintype.card ι - 1) + 1) * b := by
  let c (x : ι → Bool) := #{i | x i = a i}
  have hcount (f : (ι → Bool) → ℕ) :
      (∑ i, ∑ x : ι → Bool with x i = a i, f x) = ∑ x, c x * f x := by
    rw [sum_comm' (t' := univ) (s' := fun x : ι → Bool => univ.filter fun i => x i = a i)
      fun _ _ => by simp]
    simp only [sum_const, Nat.nsmul_eq_mul, c]
  have he (x : ι → Bool) :
      c x * w x + b ≤ w x + c x * b + if x = (fun i => !a i) then b else 0 := by
    by_cases h : c x = 0
    · have hx : x = (fun i => !a i) := by
        funext i
        apply Bool.eq_not.mpr
        intro he
        have hpos : 0 < c x := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, he⟩⟩
        exact hpos.ne' h
      rw [h, ite_eq_left hx, Nat.zero_mul, Nat.zero_mul]
      omega
    apply Nat.le_add_right_of_le
    by_cases hw : b < w x
    · have hc : c x = 1 := le_antisymm (hrad x hw) (by omega)
      simp [hc]
    have hmul := Nat.mul_le_mul_left (c x - 1) (le_of_not_gt hw)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at hmul
    have := Nat.mul_le_mul_right b (show 1 ≤ c x by omega)
    omega
  have h := sum_le_sum (s := univ) fun x _ => he x
  simp only [sum_add_distrib, ← hcount w, ← hcount (fun _ => b), sum_ite_eq',
    mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    hhalf, Nat.nsmul_eq_mul] at h
  rw [show 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hι], mul_assoc] at h
  rw [Nat.add_mul, one_mul, mul_assoc, Nat.sub_mul]
  omega

/-- Suppose both sides of every cut contain at least `m` positions. If the total
multiplicity plus the error for threshold `b` is strictly below `k * m` for `k ≥ 4` cuts,
fewer than `k` patterns occurring more than `b` times suffice to meet both sides of all
cuts. Each selected pattern is alone on some side, so the cover is irredundant. -/
public theorem exists_small_heavy_cover (w : (ι → Bool) → ℕ) {m b : ℕ}
    (hι : 4 ≤ Fintype.card ι)
    (hside : ∀ i v, m ≤ ∑ x : ι → Bool with x i = v, w x)
    (hgap : (∑ x, w x) + ((Fintype.card ι - 2) * 2 ^ (Fintype.card ι - 1) + 1) * b <
      Fintype.card ι * m) :
    ∃ s : Finset (ι → Bool), #s < Fintype.card ι ∧ (∀ x ∈ s, b < w x) ∧
      (∀ i v, ∃ x ∈ s, x i = v) ∧ (∀ x ∈ s, ∃ i, ∀ y ∈ s, y i = x i → y = x) := by
  classical
  have hhalf (i : ι) (v : Bool) : #{x : ι → Bool | x i = v} = 2 ^ (Fintype.card ι - 1) := by
    simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_bool] using
      Fintype.card_filter_piFinset_const_eq_of_mem univ i (mem_univ v)
  have hmass : 2 ^ (Fintype.card ι - 1) * b < m := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have htwo : m + m ≤ ∑ x, w x := by
      apply (Nat.add_le_add (hside i true) (hside i false)).trans_eq
      simpa using sum_filter_add_sum_filter_not univ (fun x : ι → Bool => x i = true) w
    by_contra! hn
    have := Nat.mul_le_mul_left (Fintype.card ι - 2) hn
    rw [Nat.sub_mul] at this
    rw [Nat.add_mul, mul_assoc] at hgap
    omega
  let H := univ.filter fun x => b < w x
  have hcov (i : ι) (v : Bool) : ∃ x ∈ H, x i = v := by
    by_contra! hn
    apply (hmass.trans_le (hside i v)).not_ge
    rw [← hhalf i v, ← Nat.nsmul_eq_mul]
    exact sum_le_card_nsmul _ w _ fun x hx => le_of_not_gt fun hw =>
      hn x (mem_filter.mpr ⟨mem_univ _, hw⟩) (mem_filter.mp hx).2
  obtain ⟨s, hs, hm⟩ := exists_min_image
    (H.powerset.filter fun t => ∀ i v, ∃ x ∈ t, x i = v) card
      ⟨H, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl H), hcov⟩⟩
  obtain ⟨hsub, hcover⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hsub
  have hmin (t) (ht : t ⊆ H) (hc : ∀ i v, ∃ x ∈ t, x i = v) : #s ≤ #t :=
    hm t (mem_filter.mpr ⟨mem_powerset.mpr ht, hc⟩)
  have hpriv (x) (hx : x ∈ s) : ∃ i, ∀ y ∈ s, y i = x i → y = x := by
    by_contra! h
    apply (card_erase_lt_of_mem hx).not_ge
    apply hmin _ ((erase_subset x s).trans hsub)
    intro i v
    obtain ⟨y, hy, rfl⟩ := hcover i v
    by_cases he : y = x
    · subst y
      obtain ⟨z, hz, heq, hne⟩ := h i
      exact ⟨z, mem_erase.mpr ⟨hne, hz⟩, heq⟩
    exact ⟨y, mem_erase.mpr ⟨he, hy⟩, rfl⟩
  refine ⟨s, ?_, fun x hx => (mem_filter.mp (hsub hx)).2, hcover, hpriv⟩
  by_contra! hcard
  obtain ⟨a, ha⟩ := exists_center_of_large_cover hι H s hsub hpriv hcard hmin
  have hle := card_nsmul_le_sum univ
    (fun i => ∑ x : ι → Bool with x i = a i, w x) m fun i _ => hside i (a i)
  rw [card_univ, Nat.nsmul_eq_mul] at hle
  exact hgap.not_ge (hle.trans (sum_side_le_of_ball w b a
    (fun x hx => ha x (mem_filter.mpr ⟨mem_univ _, hx⟩)) hhalf (by omega)))

end Cslib.BitString
