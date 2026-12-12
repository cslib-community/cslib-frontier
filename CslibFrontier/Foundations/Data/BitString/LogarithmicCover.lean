/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic covers of nearly balanced cuts

A row is a bit pattern across the cuts. We want a few rows witnessing both bits at
every coordinate. For example, a circuit counting algorithm can keep a block of
variables of each selected pattern and enumerate the rest.

## Main results

* `Cslib.BitString.exists_logarithmic_cover` is an original robust bound. For `k` cuts,
  if the absolute bias of each column under some distribution on the allowed rows
  is strictly less than `1 / k`, then `k + 2 ≤ 2 ^ t` suffices for a cover by at most
  `t` allowed rows. In particular six balanced cuts need at most three rows.

The cut count is sharp even for exact balance. For `t ≥ 1` use the uniform rows indexed
by binary vectors of length `t`, with all `2 ^ t - 1` nonzero linear forms as columns.
The differences of any `t` rows from the first span a space of dimension at most `t - 1`,
so some column is constant on them.

The proof finds one row from which every nonempty coordinate set admits a strict
majority of differences. If each row had an obstructing set, normalized signed sums on
those sets would be nonnegative on all rows, one on their own row and small on average.
A maximum-determinant choice of columns rules this out.
-/

namespace Cslib.BitString

open Finset Matrix

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Maximize the absolute determinant over the supplied columns and a scaled
standard basis. Cramer's rule bounds all expansion coefficients by one. -/
private theorem exists_dominating_columns [DecidableEq ι]
    (V : Finset (ι → K)) (c : K) (hc : 0 < c) :
    ∃ f : ι → (ι → K), (∀ i, f i ∈ V ∨ ∃ j, f i = Pi.single j c) ∧
      ∀ v ∈ V, ∀ x : ι → K, |v ⬝ᵥ x| ≤ ∑ i, |f i ⬝ᵥ x| := by
  classical
  let e : ι → ι → K := fun i => Pi.single i c
  let S := Fintype.piFinset fun _ : ι => V ∪ univ.image e
  let A (g : ι → ι → K) := (Matrix.of g)ᵀ
  have he : e ∈ S := Fintype.mem_piFinset.mpr fun i =>
    mem_union_right _ (mem_image_of_mem e (mem_univ i))
  obtain ⟨f, hf, hmax⟩ := S.exists_max_image (fun g => |(A g).det|) ⟨e, he⟩
  have hp : 0 < |(A f).det| := by
    refine lt_of_lt_of_le ?_ (hmax e he)
    have hd : A e = diagonal fun _ : ι => c := by
      ext i j
      change (Pi.single j c : ι → K) i = _
      rw [Pi.single_apply, diagonal_apply]
    rw [hd, det_diagonal]
    exact abs_pos.mpr (prod_ne_zero_iff.mpr fun _ _ => hc.ne')
  refine ⟨f, fun i => ?_, fun v hv x => ?_⟩
  · simpa [e, eq_comm] using mem_union.mp (Fintype.mem_piFinset.mp hf i)
  have hb (j : ι) : |(A f).cramer v j| ≤ |(A f).det| := by
    unfold A
    rw [cramer_apply, updateCol_transpose]
    apply hmax (Function.update f j v)
    apply Fintype.mem_piFinset.mpr
    exact (Function.forall_update_iff f (a := j) (b := v)
      (fun _ y => y ∈ V ∪ univ.image e)).mpr
        ⟨mem_union_left _ hv, fun i _ => Fintype.mem_piFinset.mp hf i⟩
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_mul, mul_comm, dotProduct_comm v x, ← smul_eq_mul, ← dotProduct_smul,
    ← mulVec_cramer, dotProduct_mulVec, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, dotProduct_comm (f i) x]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

omit [Fintype ι] in
/-- Keep the anchor and split strictly more than half of the remaining coordinates. -/
private theorem cover_from_anchor {H : Finset (ι → Bool)} {x : ι → Bool} (hx : x ∈ H)
    (h : ∀ S : Finset ι, S.Nonempty → ∃ y ∈ H, 2 * #{i ∈ S | x i = y i} < #S)
    (t : ℕ) (S : Finset ι) (ht : #S + 2 ≤ 2 ^ t) :
    ∃ s ⊆ H, #s ≤ t ∧ x ∈ s ∧ ∀ i ∈ S, ∀ v, ∃ y ∈ s, y i = v := by
  classical
  induction t generalizing S with
  | zero =>
    rw [pow_zero] at ht
    omega
  | succ t ih =>
    by_cases he : S.Nonempty
    · obtain ⟨y, hy, hlt⟩ := h S he
      rw [pow_succ] at ht
      obtain ⟨s, hs, hcard, hxs, hc⟩ := ih (S.filter fun i => x i = y i) (by omega)
      refine ⟨insert y s, insert_subset hy hs, (card_insert_le _ _).trans (by omega),
        mem_insert_of_mem hxs, fun i hi v => ?_⟩
      by_cases heq : x i = y i
      · obtain ⟨z, hz, hzi⟩ := hc i (mem_filter.mpr ⟨hi, heq⟩) v
        exact ⟨z, mem_insert_of_mem hz, hzi⟩
      by_cases hv : x i = v
      · exact ⟨x, mem_insert_of_mem hxs, hv⟩
      exact ⟨y, mem_insert_self _ _, (Bool.eq_not_of_ne (Ne.symm heq)).trans
        (Bool.eq_not_of_ne (Ne.symm hv)).symm⟩
    · exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, mem_singleton_self _,
        by simp [not_nonempty_iff_eq_empty.mp he]⟩

/-- Entries are signs, so a signed inner product counts agreements minus differences. -/
private def signs (K : Type*) [Field K] (x : ι → Bool) : ι → K :=
  fun i => if x i then 1 else -1

/-- A coordinate set on which no row differs in a strict majority gives a
linear form with value one on the chosen row and small expected absolute value. -/
private theorem exists_obstruction (H : Finset (ι → Bool)) (p : (ι → Bool) → K)
    (ht : ∑ y ∈ H, p y = 1)
    (hb : ∀ i v, (Fintype.card ι : K) * (2 * (∑ y ∈ H with y i = v, p y) - 1) < 1)
    (x : ι → Bool) (S : Finset ι) (hs : S.Nonempty)
    (h : ∀ y ∈ H, #S ≤ 2 * #{i ∈ S | x i = y i}) :
    ∃ a : ι → K, a ⬝ᵥ signs K x = 1 ∧
      (Fintype.card ι : K) * (∑ y ∈ H, p y * |a ⬝ᵥ signs K y|) < 1 := by
  classical
  let a : ι → K := fun i => if i ∈ S then signs K x i / #S else 0
  let g := fun (i : ι) (y : ι → Bool) => if x i = y i then (1 : K) else -1
  have hg (y : ι → Bool) : a ⬝ᵥ signs K y = (∑ i ∈ S, g i y) / #S := by
    have he : (univ.filter fun i => i ∈ S) = S := by ext; simp
    rw [dotProduct, sum_div]
    conv_rhs =>
      arg 1
      rw [← he]
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · cases hx : x i <;> cases hy : y i <;>
        simp [a, g, signs, hi, hx, hy, div_eq_mul_inv]
    · simp [a, hi]
  have hp : (0 : K) < #S := by exact_mod_cast card_pos.mpr hs
  refine ⟨a, ?_, ?_⟩
  · rw [hg]
    simp [g, div_self hp.ne']
  have hnonneg (y : ι → Bool) (hy : y ∈ H) : 0 ≤ a ⬝ᵥ signs K y := by
    rw [hg]
    apply div_nonneg _ hp.le
    have e (i : ι) : g i y = (if x i = y i then (2 : K) else 0) - 1 := by
      unfold g
      split <;> ring
    simp only [e, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [sub_nonneg, mul_comm]
    exact_mod_cast h y hy
  have hi (i : ι) : (Fintype.card ι : K) * (∑ y ∈ H, p y * g i y) < 1 := by
    have e (y : ι → Bool) : p y * g i y = 2 * (if y i = x i then p y else 0) - p y := by
      unfold g
      by_cases hxy : x i = y i
      · rw [ite_eq_left hxy, ite_eq_left hxy.symm]
        ring
      · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
        ring
    simp only [e, sum_sub_distrib, ← mul_sum, ← sum_filter, ht]
    exact hb i (x i)
  have he : (∑ y ∈ H, p y * |a ⬝ᵥ signs K y|) =
      (∑ i ∈ S, ∑ y ∈ H, p y * g i y) / #S := by
    rw [sum_comm (s := S), sum_div]
    refine sum_congr rfl fun y hy => ?_
    rw [abs_of_nonneg (hnonneg y hy), hg, ← mul_sum, mul_div_assoc]
  rw [he, ← mul_div_assoc, div_lt_iff₀ hp, one_mul, mul_sum]
  simpa using sum_lt_sum_of_nonempty hs (fun i _ => hi i)

/-- A family of near-unbiased columns has a row whose every restriction admits
a strict minority of agreements with some other row. -/
private theorem exists_splitting_anchor (H : Finset (ι → Bool)) (p : (ι → Bool) → K)
    (hp : ∀ y ∈ H, 0 ≤ p y) (ht : ∑ y ∈ H, p y = 1)
    (hb : ∀ i v, (Fintype.card ι : K) * (2 * (∑ y ∈ H with y i = v, p y) - 1) < 1) :
    ∃ x ∈ H, ∀ S : Finset ι, S.Nonempty → ∃ y ∈ H, 2 * #{i ∈ S | x i = y i} < #S := by
  classical
  by_contra! h
  have hH : H.Nonempty := by
    by_contra! he
    simp [he] at ht
  obtain ⟨x, hx⟩ := hH
  obtain ⟨S, hS, _⟩ := h x hx
  have hn : (univ : Finset ι).Nonempty := hS.mono (subset_univ S)
  have obstruct (z) (hz : z ∈ H) : ∃ a : ι → K, a ⬝ᵥ signs K z = 1 ∧
      (Fintype.card ι : K) * (∑ y ∈ H, p y * |a ⬝ᵥ signs K y|) < 1 := by
    obtain ⟨T, hT, he⟩ := h z hz
    exact exists_obstruction H p ht hb z T hT he
  choose! a ha he using obstruct
  let k : K := Fintype.card ι
  let c : K := 1 / (k + 1)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hc : 0 < c := div_pos one_pos (by linarith)
  obtain ⟨f, hf, hd⟩ := exists_dominating_columns (H.image a) c hc
  have hlt (i : ι) : k * (∑ y ∈ H, p y * |f i ⬝ᵥ signs K y|) < 1 := by
    rcases hf i with hmem | ⟨j, hj⟩
    · obtain ⟨z, hz, hzi⟩ := mem_image.mp hmem
      rw [← hzi]
      exact he z hz
    have eq (y : ι → Bool) : |f i ⬝ᵥ signs K y| = c := by
      rw [hj, single_dotProduct]
      cases hbit : y j <;> simp [signs, hbit, abs_of_pos hc]
    simp only [eq, ← sum_mul, ht, one_mul]
    rw [show c = 1 / (k + 1) from rfl, ← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < k + 1)]
    linarith
  have hlo : 1 ≤ ∑ y ∈ H, ∑ i, p y * |f i ⬝ᵥ signs K y| := by
    refine ht.symm.le.trans ?_
    refine sum_le_sum fun y hy => ?_
    rw [← mul_sum]
    have hdy := hd (a y) (mem_image_of_mem a hy) (signs K y)
    rw [ha y hy, abs_one] at hdy
    exact le_mul_of_one_le_right (hp y hy) hdy
  have hu := sum_lt_sum_of_nonempty hn (fun i _ => hlt i)
  rw [← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_one] at hu
  exact (not_le_of_gt hu) (le_mul_of_one_le_right hk hlo)

/-- For `k` cuts with absolute bias strictly less than `1 / k`, at most `t` rows
suffice to cover both sides of every cut if `k + 2 ≤ 2 ^ t`. The division-free bias
condition uses both bit values and makes sense also when there are no cuts. -/
public theorem exists_logarithmic_cover (H : Finset (ι → Bool)) (p : (ι → Bool) → K)
    (hp : ∀ y ∈ H, 0 ≤ p y) (ht : ∑ y ∈ H, p y = 1)
    (hb : ∀ i v, (Fintype.card ι : K) * (2 * (∑ y ∈ H with y i = v, p y) - 1) < 1)
    {t : ℕ} (hk : Fintype.card ι + 2 ≤ 2 ^ t) :
    ∃ s ⊆ H, #s ≤ t ∧ ∀ i v, ∃ y ∈ s, y i = v := by
  obtain ⟨x, hx, h⟩ := exists_splitting_anchor H p hp ht hb
  obtain ⟨s, hs, hn, _, hv⟩ := cover_from_anchor hx h t univ (by rwa [card_univ])
  exact ⟨s, hs, hn, fun i => hv i (mem_univ i)⟩

end Cslib.BitString
