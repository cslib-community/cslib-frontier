/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lifting restricted sums to cyclic bases

The original construction below represents each label by a short arithmetic progression.
Any prescribed set of `k` different progressions sums onto the entire second coordinate.
Partial fractions give a bounded representation of 1 modulo `q^k` on each such support.
The same representation furnishes carry rules that keep the progression lengths within
an additive constant of `q`.

## Main results

* `Cslib.CyclicBasis.lift_labels` preserves the ratio of modulus to the `k`th power of
  the number of labels in the leading term, with no restriction on the number of labels.
* `Cslib.CyclicBasis.lift_symmetric_labels` also preserves inversion symmetry by
  centering the progressions and allowing multiple labels per direction.
-/

open Finset
open scoped Pointwise

namespace Cslib.CyclicBasis

/-- A partial fraction step with cleared denominators. Multiplication by a new factor
`X * c j` consumes one factor of `M` from the old coefficient. -/
private theorem split_poles {R : Type*} [CommRing R] {X x y : R} {a b M t : ℤ}
    (hx : (X + a) * x = 1) (hy : (X + b) * y = 1) (ht : (a - b) * t = M * b) :
    X * y * M * x = ((M + t : ℤ) : R) * x - t * y := by
  have ht' := congrArg (Int.castRingHom R) ht
  simp only [map_mul, map_sub, Int.coe_castRingHom] at ht'
  rw [Int.cast_add]
  linear_combination -(t : R) * y * hx + ((M : R) + t) * x * hy + x * y * ht'

/-- The integral coefficients are independent of the ring and evaluation point.
The divisibility hypothesis reserves one denominator per insertion. -/
private theorem partial_fractions {ι : Type*} (s : Finset ι)
    (a : ι → ℤ) (M : ℤ) (hsep : ∀ i j, i ≠ j → (a i - a j) ∣ M * a j)
    (D : ℤ) (hD : ∀ i, D * M ^ s.card ∣ a i) :
    ∃ w : ι → ℤ, ∀ {R : Type} [CommRing R] (X : R) (c : ι → R),
      (∀ i, (X + a i) * c i = 1) →
      ∏ i ∈ s, (X * c i) = 1 + ∑ i ∈ s, ((D * w i : ℤ) : R) * c i := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj, pow_succ', ← mul_assoc] at hD
    obtain ⟨w, hw⟩ := ih (D * M) hD
    obtain ⟨e, he⟩ := (dvd_mul_right D M).trans ((dvd_mul_right _ _).trans (hD j))
    let t := fun i => M * a j / (a i - a j)
    let u := Function.update (fun i => w i * (M + t i)) j (-e - ∑ i ∈ s, w i * t i)
    refine ⟨u, ?_⟩
    intro R _ X c hc
    have hstep (i) (hi : i ∈ s) :
        X * c j * (((D * M * w i : ℤ) : R) * c i) =
        ((D * u i : ℤ) : R) * c i - ((D * (w i * t i) : ℤ) : R) * c j := by
      have hne := ne_of_mem_of_not_mem hi hj
      have ht : (a i - a j) * t i = M * a j :=
        Int.mul_ediv_cancel_of_dvd (hsep i j hne)
      have h := split_poles (hc i) (hc j) ht
      rw [Int.cast_add] at h
      rw [show u i = w i * (M + t i) from Function.update_of_ne hne _ _]
      simp only [Int.cast_mul, Int.cast_add]
      linear_combination (D : R) * (w i : R) * h
    rw [prod_insert hj, hw X c hc, mul_add, mul_one, mul_sum, sum_congr rfl hstep,
      sum_sub_distrib, sum_insert hj, show u j = _ from Function.update_self ..]
    have h := hc j
    rw [he, Int.cast_mul] at h
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_sum, ← sum_mul, ← mul_sum]
    linear_combination h

/-- At the nilpotent point `q` in `ℤ/(q^k)`, the product vanishes. Thus even the
constant 1 has a bounded integral representation on every prescribed support. -/
private theorem pole_weights {r k : ℕ} (s : Finset (Fin r)) (hs : s.card = k)
    (a : Fin r → ℕ) (hscale : ∀ i, r.factorial ^ k ∣ a i)
    (hsep : ∀ i j, i ≠ j → ((a i : ℤ) - a j) ∣ (r.factorial : ℤ) * a j) :
    ∃ w : Fin r → ℤ, ∀ (q : ℕ) (c : Fin r → ZMod (q ^ k)),
      (∀ i, (q + (a i : ZMod (q ^ k))) * c i = 1) →
      ∑ i ∈ s, (w i : ZMod (q ^ k)) * c i = 1 := by
  obtain ⟨w, hw⟩ := partial_fractions s (fun i => (a i : ℤ)) r.factorial hsep 1
    (fun i => by
      rw [one_mul, hs, ← Nat.cast_pow]
      exact_mod_cast hscale i)
  refine ⟨fun i => -w i, fun q c hc => ?_⟩
  have h := hw (q : ZMod (q ^ k)) c (by simpa only [Int.cast_natCast] using hc)
  rw [prod_mul_distrib, prod_const, hs, ← Nat.cast_pow, ZMod.natCast_self, zero_mul] at h
  simp only [one_mul] at h
  simp only [Int.cast_neg, neg_mul, sum_neg_distrib]
  exact (eq_neg_of_add_eq_zero_left h.symm).symm

/-- Spacing by a factorial power supplies both the common scale and all the
denominators needed by `partial_fractions`. -/
private theorem pole_separation {r : ℕ} (L : ℕ) (i j : Fin r) (h : i ≠ j) :
    (((L * (i.val + 1) : ℕ) : ℤ) - ((L * (j.val + 1) : ℕ) : ℤ)) ∣
      (r.factorial : ℤ) * ((L * (j.val + 1) : ℕ) : ℤ) := by
  have hv : i.val ≠ j.val := mt Fin.ext h
  have hd : ((i.val : ℤ) - j.val) ∣ (r.factorial : ℤ) := by
    rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨d, hd⟩ := hd
  refine ⟨d * (j.val + 1 : ℤ), ?_⟩
  rw [hd]
  push_cast
  ring

private theorem carry_sum {ι : Type*} {R : Type*} [CommRing R]
    (s : Finset ι) (c : ι → R) (b : ι → ι → ℤ) {q : ℕ}
    (hrel : ∀ j ∈ s, (q : R) * c j = ∑ i ∈ s, (b j i : R) * c i) (x : ι → ℤ) :
    ∑ i ∈ s, (((x i % q + ∑ j ∈ s, x j / q * b j i : ℤ) : R) * c i) =
      ∑ i ∈ s, (x i : R) * c i := by
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, add_mul, sum_add_distrib, sum_mul]
  rw [sum_comm (s := s) (t := s), ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [mul_assoc, ← mul_sum, ← hrel i hi]
  rw [← mul_assoc, show (q : R) = ((q : ℤ) : R) by simp, ← Int.cast_mul,
    ← add_mul, ← Int.cast_add,
    Int.emod_add_ediv_mul]

/-- Replacing all base-`q` quotients in parallel preserves the sum and contracts
the largest absolute quotient until a final carry leaves each digit in `[-B, q+B)`. -/
private theorem reduce_coefficients {ι : Type*} {R : Type*} [CommRing R]
    (s : Finset ι) (c : ι → R) (b : ι → ι → ℤ) {q B : ℕ} (hq : 2 * B < q)
    (hB : ∀ i ∈ s, ∑ j ∈ s, |b j i| ≤ (B : ℤ))
    (hrel : ∀ j ∈ s, (q : R) * c j = ∑ i ∈ s, (b j i : R) * c i) (x : ι → ℤ) :
    ∃ y : ι → ℤ, (∀ i ∈ s, -(B : ℤ) ≤ y i ∧ y i < (q : ℤ) + B) ∧
      ∑ i ∈ s, (y i : R) * c i = ∑ i ∈ s, (x i : R) * c i := by
  let n := s.sup fun i => (x i / q).natAbs
  have hx : ∀ i ∈ s, |x i / (q : ℤ)| ≤ (n : ℤ) + 1 := by
    intro i hi
    have : (x i / q).natAbs ≤ n := le_sup (f := fun j => (x j / q).natAbs) hi
    rw [← Int.natCast_natAbs]
    omega
  clear_value n
  have hq' : 0 < (q : ℤ) := by omega
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    let y := fun i => x i % (q : ℤ) + ∑ j ∈ s, x j / q * b j i
    have hy : ∀ i ∈ s, -(((n : ℤ) + 1) * B) ≤ y i ∧ y i < q + ((n : ℤ) + 1) * B := by
      intro i hi
      have hb : |∑ j ∈ s, x j / (q : ℤ) * b j i| ≤ ((n : ℤ) + 1) * B := by
        refine (abs_sum_le_sum_abs ..).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB i hi) (show 0 ≤ (n : ℤ) + 1 by omega))
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hx j hj) (abs_nonneg _)
      have := abs_le.mp hb
      have hlo := Int.emod_nonneg (x i) hq'.ne'
      have hhi := Int.emod_lt_of_pos (x i) hq'
      dsimp [y]
      omega
    have heq := carry_sum s c b hrel x
    by_cases hn : n = 0
    · exact ⟨y, by simpa [hn] using hy, heq⟩
    have hbound : ((n : ℤ) + 1) * B ≤ (n : ℤ) * q := by
      calc
        _ ≤ ((n : ℤ) + n) * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ = (n : ℤ) * (2 * B) := by rw [← two_mul, mul_comm 2, mul_assoc]
        _ ≤ (n : ℤ) * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    obtain ⟨z, hz, he⟩ := ih (n - 1) (by omega) y fun i hi => by
      rw [abs_le, Int.le_ediv_iff_mul_le hq', ← Int.lt_add_one_iff (a := y i / q),
        Int.ediv_lt_iff_lt_mul hq']
      rw [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega, neg_mul, add_mul, one_mul]
      have := hy i hi
      omega
    exact ⟨z, hz, he.trans heq⟩

/-- A common box works for every support of size `k`. First obtain a representation of
1 on each support, then use its coefficients to carry independently of the modulus. -/
private theorem simultaneous_box (r k : ℕ) :
    ∃ B : ℕ, ∀ q : ℕ, 2 * B < q → Nat.Coprime r.factorial q →
      ∃ c : Fin r → ZMod (q ^ k), ∀ s : Finset (Fin r), s.card = k →
        ∀ z : ZMod (q ^ k), ∃ y : Fin r → ℤ,
          (∀ i ∈ s, -(B : ℤ) ≤ y i ∧ y i < (q : ℤ) + B) ∧
          ∑ i ∈ s, (y i : ZMod (q ^ k)) * c i = z := by
  let a := fun i : Fin r => r.factorial ^ k * (i.val + 1)
  have weights (s : Finset (Fin r)) : ∃ w : Fin r → ℤ, s.card = k →
      ∀ (q : ℕ) (c : Fin r → ZMod (q ^ k)),
        (∀ i, (q + (a i : ZMod (q ^ k))) * c i = 1) →
        ∑ i ∈ s, (w i : ZMod (q ^ k)) * c i = 1 := by
    by_cases hs : s.card = k
    · obtain ⟨w, hw⟩ := pole_weights s hs a (fun _ => dvd_mul_right ..) (pole_separation _)
      exact ⟨w, fun _ => hw⟩
    exact ⟨0, fun h => (hs h).elim⟩
  choose w hw using weights
  let b := fun s j i => w s i - if j = i then (a i : ℤ) else 0
  let B := univ.sup fun s : Finset (Fin r) => s.sup fun i => ∑ j ∈ s, (b s j i).natAbs
  refine ⟨B, ?_⟩
  intro q hq hcop
  have : NeZero q := ⟨by omega⟩
  let c := fun i => ((q + a i : ℕ) : ZMod (q ^ k))⁻¹
  have hc (i) : (q + (a i : ZMod (q ^ k))) * c i = 1 := by
    rw [← Nat.cast_add]
    apply ZMod.coe_mul_inv_eq_one
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_self_add_left]
    exact (hcop.pow_left k).mul_left (hcop.of_dvd_left (Nat.dvd_factorial (by omega) i.isLt))
  refine ⟨c, ?_⟩
  intro s hs z
  have h1 := hw s hs q c hc
  have hB (i) (hi : i ∈ s) : ∑ j ∈ s, |b s j i| ≤ (B : ℤ) := by
    simp only [← Int.natCast_natAbs, ← Nat.cast_sum, Nat.cast_le]
    exact le_sup_of_le (mem_univ s)
      (le_sup (f := fun i => ∑ j ∈ s, (b s j i).natAbs) hi)
  have hrel (j) (hj : j ∈ s) : (q : ZMod (q ^ k)) * c j =
      ∑ i ∈ s, (b s j i : ZMod (q ^ k)) * c i := by
    simp only [b, Int.cast_sub, apply_ite (Int.cast (R := ZMod (q ^ k))), Int.cast_zero,
      Int.cast_natCast, sub_mul, ite_mul, zero_mul, sum_sub_distrib, h1, sum_ite_eq, ite_eq_left hj]
    exact eq_sub_of_add_eq (by rw [← add_mul, hc])
  obtain ⟨y, hy, he⟩ := reduce_coefficients s c (b s) hq hB hrel (fun i => z.val * w s i)
  refine ⟨y, hy, he.trans ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc, ← mul_sum, h1,
    mul_one]

/-- A direction can carry several labels. Center the interval so negating a label
and its coefficient implements inversion without using another direction. -/
private theorem lift_box {m r k q B : ℕ} (hcop : Nat.Coprime m q)
    (L : Finset (Fin r × ZMod m))
    (ha : ∀ z : ZMod m, ∃ s : Finset (Fin r), ∃ b : Fin r → ZMod m,
      s.card = k ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z)
    (c : Fin r → ZMod (q ^ k))
    (hc : ∀ s : Finset (Fin r), s.card = k → ∀ z : ZMod (q ^ k), ∃ y : Fin r → ℤ,
      (∀ i ∈ s, -(B : ℤ) ≤ y i ∧ y i < (q : ℤ) + B) ∧
      ∑ i ∈ s, (y i : ZMod (q ^ k)) * c i = z) :
    ∃ A : Finset (ZMod (m * q ^ k)), A.card ≤ L.card * (q + 2 * (B + 1)) ∧
      (∀ z, z ∈ k • A) ∧ ((∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) →
        ∀ x ∈ A, -x ∈ A ∧ x ≠ -x) := by
  let e := ZMod.chineseRemainder (hcop.pow_right k)
  let f := fun p : (Fin r × ZMod m) × ℤ => e.symm (p.1.2, p.2 * c p.1.1)
  let t := (q : ℤ) / 2
  let box := L ×ˢ Icc (-(t + B)) (t + B)
  refine ⟨box.image f, card_image_le.trans ?_, ?_, ?_⟩
  · dsimp only [box]
    rw [card_product, Int.card_Icc]
    unfold t
    exact Nat.mul_le_mul_left _ (by omega)
  · intro z
    obtain ⟨s, b, hs, hb, h₁⟩ := ha (e z).1
    obtain ⟨y, hy, h₂⟩ := hc s hs ((e z).2 + ∑ i ∈ s, (t : ZMod (q ^ k)) * c i)
    have he : ∑ i ∈ s, f ((i, b i), y i - t) = z := by
      apply e.injective
      rw [map_sum]
      apply Prod.ext
      · simpa only [Prod.fst_sum, f, RingEquiv.apply_symm_apply] using h₁
      · simp only [Prod.snd_sum, f, RingEquiv.apply_symm_apply, Int.cast_sub, sub_mul,
          sum_sub_distrib, h₂, add_sub_cancel_right]
    have hbox (i) (hi : i ∈ s) : ((i, b i), y i - t) ∈ box := by
      refine mem_product.mpr ⟨hb i hi, mem_Icc.mpr ?_⟩
      have := hy i hi
      change -(t + B) ≤ y i - t ∧ y i - t ≤ t + B
      unfold t
      omega
    have hmem := Set.finsetSum_mem_finsetSum s (fun _ => ↑(box.image f))
      (fun i => f ((i, b i), y i - t)) (fun i hi => mem_image_of_mem f (hbox i hi))
    simpa only [sum_const, ← coe_nsmul, mem_coe, hs, he] using hmem
  · intro hL x hx
    obtain ⟨⟨⟨i, u⟩, y⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hy⟩ := mem_product.mp hp
    have hy' : -(t + B) ≤ y ∧ y ≤ t + B := mem_Icc.mp hy
    obtain ⟨hu', hne⟩ := hL (i, u) hu
    constructor
    · refine mem_image.mpr ⟨((i, -u), -y), mem_product.mpr
        ⟨hu', mem_Icc.mpr (by
          change -(t + B) ≤ -y ∧ -y ≤ t + B
          omega)⟩, ?_⟩
      apply e.injective
      simp [f]
    · intro he
      apply hne
      simpa [f] using congrArg (fun x => (e x).1) he

/-- Choose the cyclic modulus parameter in a fixed arithmetic progression. The gap in
the degree budget is independent of `d`. -/
private theorem tune_degree {r T B : ℕ} (hr : 0 < r) (hT : 2 * B < T) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ q : ℕ,
      2 * B < q ∧ T.Coprime q ∧ d - C ≤ r * q ∧ r * (q + 2 * B) ≤ d := by
  let C := r * (T + 1 + 2 * B)
  refine ⟨C, fun d hd => ?_⟩
  let u := (d - C) / (r * T)
  refine ⟨(u + 1) * T + 1, ?_, ?_, ?_, ?_⟩
  · rw [add_mul, one_mul]
    omega
  · rw [Nat.coprime_mul_right_add_right]
    exact Nat.coprime_one_right _
  · have he : d - C < u * (r * T) + r * T :=
      Nat.lt_div_mul_add (Nat.mul_pos hr (by omega))
    exact he.le.trans (by
      rw [← add_one_mul, mul_left_comm]
      exact Nat.mul_le_mul_left r (Nat.le_add_right ..))
  · have he : r * ((u + 1) * T + 1 + 2 * B) = r * T * u + C := by
      unfold C
      ring
    rw [he]
    exact (Nat.add_le_add_right (Nat.mul_div_le (d - C) (r * T)) C).trans
      (Nat.sub_add_cancel hd).le

private theorem lift_family {r k m : ℕ}
    (L : Finset (Fin r × ZMod m))
    (ha : ∀ z : ZMod m, ∃ s : Finset (Fin r), ∃ b : Fin r → ZMod m,
      s.card = k ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ m * (d - C) ^ k ≤ L.card ^ k * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ (∀ z, z ∈ k • A) ∧
        ((∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) →
          ∀ x ∈ A, -x ∈ A ∧ x ≠ -x) := by
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    let A := L.image Prod.snd
    have h : (Set.univ : Set (ZMod 0)).Finite := by
      apply (k • A : Finset (ZMod 0)).finite_toSet.subset
      intro z _
      obtain ⟨s, b, hs, hb, he⟩ := ha z
      have hmem := Set.finsetSum_mem_finsetSum s (fun _ => ↑A) b
        (fun i hi => show b i ∈ A from mem_image_of_mem Prod.snd (hb i hi))
      simpa only [sum_const, ← coe_nsmul, hs, he] using hmem
    change (Set.univ : Set ℤ).Finite at h
    exact Set.infinite_univ h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun d _ => ⟨m, hm, dvd_refl _, by simp, ∅, by simp, fun z => ?_, by simp⟩⟩
    obtain ⟨s, b, hs, _, hz⟩ := ha z
    rw [card_eq_zero.mp hs, sum_empty] at hz
    simp [← hz]
  have hr : 0 < L.card := by
    obtain ⟨s, b, hs, hb, _⟩ := ha 0
    obtain ⟨i, hi⟩ := card_pos.mp (hs.symm ▸ hk : 0 < s.card)
    exact card_pos.mpr ⟨_, hb i hi⟩
  obtain ⟨B, hB⟩ := simultaneous_box r k
  let T := (2 * (B + 1) + 1) * (m * r.factorial)
  have hT : 2 * (B + 1) < T :=
    Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm (Nat.factorial_pos _)))
  obtain ⟨C, hC⟩ := tune_degree hr hT
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨q, hq, hcop, hlo, hhi⟩ := hC d hd
  have hp : Nat.Coprime (m * r.factorial) q := hcop.of_dvd_left (dvd_mul_left ..)
  obtain ⟨c, hc⟩ := hB q (by omega) (hp.of_dvd_left (dvd_mul_left ..))
  obtain ⟨A, hA, hcover⟩ := lift_box (hp.of_dvd_left (dvd_mul_right ..)) L ha c hc
  refine ⟨m * q ^ k, Nat.mul_pos hm (pow_pos (by omega) _), dvd_mul_right .., ?_,
    A, hA.trans hhi, hcover⟩
  rw [mul_left_comm (L.card ^ k), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)

/-- Lift a cover by sums at `k` distinct indices to ordinary cyclic `k`-bases for every
sufficiently large size budget `d`. The label values may repeat. The leading coefficient
in the guaranteed group order is `m / r^k`. In particular the number of indices `r`
can be arbitrarily large relative to `k`. -/
public theorem lift_labels {r k m : ℕ} (a : Fin r → ZMod m)
    (ha : ∀ z : ZMod m, ∃ s : Finset (Fin r), s.card = k ∧ ∑ i ∈ s, a i = z) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ m * (d - C) ^ k ≤ r ^ k * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ k • A := by
  let L := univ.image (fun i : Fin r => (i, a i))
  have hL : L.card ≤ r := card_image_le.trans (by simp)
  obtain ⟨C, hC⟩ := lift_family L (fun z => by
    obtain ⟨s, hs, he⟩ := ha z
    exact ⟨s, a, hs, fun i _ => mem_image_of_mem _ (mem_univ i), he⟩)
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, _, he, A, hA, hc, _⟩ := hC d hd
  exact ⟨n, hn, he.trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hL _)), A, hA, hc⟩

/-- Lift a family of labels closed under negation within each direction, with no
self-inverse labels. Every residue must be represented using `k` distinct directions.
The new modulus is a multiple of the label modulus, so an even order can be preserved. -/
public theorem lift_symmetric_labels {r k m : ℕ}
    (L : Finset (Fin r × ZMod m)) (hL : ∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2)
    (ha : ∀ z : ZMod m, ∃ s : Finset (Fin r), ∃ b : Fin r → ZMod m,
      s.card = k ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ m * (d - C) ^ k ≤ L.card ^ k * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ (∀ x ∈ A, -x ∈ A ∧ x ≠ -x) ∧
        ∀ z, z ∈ k • A := by
  obtain ⟨C, hC⟩ := lift_family L ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, hdvd, he, A, hA, hc, hneg⟩ := hC d hd
  exact ⟨n, hn, hdvd, he, A, hA, hneg hL, hc⟩

end Cslib.CyclicBasis
