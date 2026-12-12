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
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Additive.CyclicBasis
import CslibFrontier.Foundations.Combinatorics.Additive.CyclicLabels
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Cyclic bases near the counting bound

These are original bounds. A set of `d` residues has at most `(d + k - 1).choose k` sums
of `k` terms with repetition. For fixed `k` the leading coefficient in this count is `1/k!`.

## Main results

* `Cslib.CyclicBasis.exists_basis` loses a factor of at most `16 k (⌊log₂ k⌋ + 2)` in
  the leading coefficient, for every positive order `k`.
* `Cslib.CyclicBasis.exists_triple_basis` gives the sharper leading coefficient `5/54`
  at order three.
* `Cslib.CyclicBasis.exists_symmetric_triple_basis` gives `255/4096` for inverse-closed bases.
* `Cslib.CyclicBasis.exists_even_order_symmetric_triple_basis` gives `3/49` while also
  guaranteeing even group order. Both symmetric bases exclude self-inverse elements.

The group order may be chosen for each size budget. Using the nonzero elements of the
basis as directed jumps gives a circulant network of outdegree at most `d` and diameter
at most `k`. A zero summand simply omits a jump. All statements use the sumset formulation.
-/

open scoped Pointwise

namespace Cslib.CyclicBasis

/-- If a relative loss is at most `1 / (2k)`, raising to the `k`th power loses at most
a factor of two. -/
private theorem pow_le_twice {x y k : ℕ} (hk : 0 < k) (hxy : x ≤ y)
    (hgap : 2 * ((y - x) * k) ≤ y) : y ^ k ≤ 2 * x ^ k := by
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le (y : ℤ) (x : ℤ) k)
  rw [abs_of_nonneg (show 0 ≤ (y : ℤ) - x by omega), ← Nat.cast_sub hxy,
    abs_of_nonneg (Int.natCast_nonneg y), abs_of_nonneg (Int.natCast_nonneg x),
    max_eq_left (by omega), sub_le_iff_le_add] at h
  have hle : y ^ k ≤ (y - x) * k * y ^ (k - 1) + x ^ k := by exact_mod_cast h
  have hmul := Nat.mul_le_mul_right (y ^ (k - 1)) hgap
  rw [mul_assoc 2, mul_pow_sub_one hk.ne'] at hmul
  omega

/-- With `8k²L` initial labels and `3kL` translates for `L = ⌊log₂ k⌋ + 2`, the `k`th power
of their total count is at most `16kL` times the counting benchmark `k! m`. -/
private theorem exists_parameters (k : ℕ) (hk : 0 < k) :
    ∃ r m t : ℕ, 0 < m ∧ m ≤ r.choose (k - 1) ∧ m < 2 ^ t ∧
      (r + t) ^ k ≤ 16 * k * (Nat.log 2 k + 2) * k.factorial * m := by
  let L := Nat.log 2 k + 2
  let r := 8 * k ^ 2 * L
  let t := 3 * (k * L)
  have hL : 0 < L := Nat.succ_pos _
  have hkr : k ≤ r := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_right _ hL))
  refine ⟨r, r.choose (k - 1), t, Nat.choose_pos (by omega), le_rfl, ?_, ?_⟩
  · have hk' : k ≤ 2 ^ (L - 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
    have hL' : L ≤ 2 ^ (L - 1) := by
      have h : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
      omega
    have hr : r ≤ 2 ^ (3 * L) := calc
      r ≤ 8 * (2 ^ (L - 1)) ^ 2 * 2 ^ (L - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' _)) hL'
      _ = (2 * 2 ^ (L - 1)) ^ 3 := by ring
      _ = 2 ^ (3 * L) := by rw [mul_pow_sub_one hL.ne', ← pow_mul, mul_comm L]
    calc
      r.choose (k - 1) ≤ r ^ (k - 1) := Nat.choose_le_pow ..
      _ ≤ (2 ^ (3 * L)) ^ (k - 1) := Nat.pow_le_pow_left hr _
      _ < 2 ^ t := by
        unfold t
        rw [← pow_mul, mul_comm k L, ← mul_assoc]
        exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  · have hgap : 2 * ((r + t - (r - k)) * k) ≤ r + t := by
      have hmul := Nat.le_mul_of_pos_right k hL
      have hd : r + t - (r - k) ≤ 4 * (k * L) := by
        unfold t
        omega
      calc
        _ ≤ 2 * (4 * (k * L) * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
        _ = r := by
          unfold r
          ring
        _ ≤ _ := Nat.le_add_right ..
    have hdesc : (r - k) ^ (k - 1) ≤ (k - 1).factorial * r.choose (k - 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.pow_le_pow_left (show r - k ≤ r + 1 - (k - 1) by omega) _).trans
        (Nat.pow_sub_le_descFactorial ..)
    have hfac := Nat.factorial_succ (k - 1)
    rw [Nat.sub_add_cancel hk] at hfac
    calc
      (r + t) ^ k ≤ 2 * (r - k) ^ k := pow_le_twice hk (by omega) hgap
      _ = 2 * ((r - k) ^ (k - 1) * (r - k)) := by rw [pow_sub_one_mul hk.ne']
      _ ≤ 2 * (((k - 1).factorial * r.choose (k - 1)) * r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hdesc (Nat.sub_le ..))
      _ = 16 * k * (Nat.log 2 k + 2) * k.factorial * r.choose (k - 1) := by
        rw [hfac]
        unfold r L
        ring

/-- Every positive order admits cyclic bases within a logarithmic times linear factor
of the leading term of the multiset count. The additive loss `C` may depend on `k` alone.
The conclusion concerns every sufficiently large budget, including budgets between
successive moduli of the construction. -/
public theorem exists_basis (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧
      (d - C) ^ k ≤ 16 * k * (Nat.log 2 k + 2) * k.factorial * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ k • A := by
  obtain ⟨r, m, t, hm, hchoose, ht, hratio⟩ := exists_parameters k hk
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, ha⟩ := exists_labels (G := ZMod m) (r := r) (k := k - 1) (t := t)
    (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [Nat.sub_add_cancel hk] at ha
  obtain ⟨C, hC⟩ := lift_labels a ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, hbound, hA⟩ := hC d hd
  refine ⟨n, hn, Nat.le_of_mul_le_mul_left ?_ hm, hA⟩
  exact hbound.trans ((Nat.mul_le_mul_right n hratio).trans (by
    apply le_of_eq
    ac_rfl))


private theorem triple_labels :
    ∃ a : Fin 6 → ZMod 20, ∀ z : ZMod 20, ∃ s : Finset (Fin 6),
      s.card = 3 ∧ ∑ i ∈ s, a i = z := by
  let a : Fin 6 → ZMod 20 := ![0, 1, 2, 4, 7, 13]
  let T : Fin 20 → Finset (Fin 6) :=
    ![{0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {0, 1, 2}, {3, 4, 5},
      {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4},
      {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 5},
      {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}]
  have h : ∀ z : ZMod 20, (T z).card = 3 ∧ ∑ i ∈ T z, a i = z := by
    unfold T a
    decide +kernel
  exact ⟨a, fun z => ⟨T z, h z⟩⟩

/-- The twenty triples of six labels give all residues modulo twenty. Lifting this
cover yields a cyclic triple basis with leading coefficient `20 / 6³ = 5 / 54`. -/
public theorem exists_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 5 * (d - C) ^ 3 ≤ 54 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ 3 • A := by
  obtain ⟨a, ha⟩ := triple_labels
  obtain ⟨C, hC⟩ := lift_labels a ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, hbound, hA⟩ := hC d hd
  rw [show (6 : ℕ) ^ 3 = 216 by decide] at hbound
  exact ⟨n, hn, by omega, hA⟩

open Finset

/-- Turn a table of three signed label indices per residue into a choice of
one label in each of three distinct directions. -/
private theorem triple_cover {r m t : ℕ} (a : Fin t → Fin r × ZMod m)
    (T : ZMod m → Fin 3 → Fin t)
    (h : ∀ z, (a (T z 0)).1 ≠ (a (T z 1)).1 ∧ (a (T z 0)).1 ≠ (a (T z 2)).1 ∧
      (a (T z 1)).1 ≠ (a (T z 2)).1 ∧
      (a (T z 0)).2 + (a (T z 1)).2 + (a (T z 2)).2 = z) :
    ∀ z : ZMod m, ∃ s : Finset (Fin r), ∃ b : Fin r → ZMod m,
      s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ univ.image a) ∧ ∑ i ∈ s, b i = z := by
  intro z
  specialize h z
  generalize hu : a (T z 0) = p at h
  generalize hv : a (T z 1) = q at h
  generalize hw : a (T z 2) = e at h
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  obtain ⟨k, l⟩ := e
  dsimp only at h
  obtain ⟨hij, hik, hjk, hs⟩ := h
  let b := fun d => if d = i then x else if d = j then y else l
  refine ⟨{i, j, k}, b, by simp [hij, hik, hjk], ?_, ?_⟩
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with hd | hd | hd <;> subst d
    · exact mem_image.mpr ⟨T z 0, mem_univ _, by simp [hu, b]⟩
    · exact mem_image.mpr ⟨T z 1, mem_univ _, by simp [hv, b, hij.symm]⟩
    · exact mem_image.mpr ⟨T z 2, mem_univ _, by simp [hw, b, hik.symm, hjk.symm]⟩
  · simpa [b, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, add_assoc] using hs

/-- Each block holds sixteen witnesses, one hexadecimal digit per index in each
of three columns. Read from low to high within a block. The fallback cannot
certify a missing block since the directions would coincide. -/
private def readRow {t : ℕ} [NeZero t] (rows : List (Fin 3 → ℕ)) (z : ℕ) (i : Fin 3) :
    Fin t :=
  Fin.ofNat t ((rows.getD (z / 16) (fun _ => 0) i >>> (4 * (z % 16))) % 16)

private theorem signed_labels_168 :
    ∃ L : Finset (Fin 7 × ZMod 168), L.card = 14 ∧ (∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) ∧
      ∀ z : ZMod 168, ∃ s : Finset (Fin 7), ∃ b : Fin 7 → ZMod 168,
        s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z := by
  let a : Fin 14 → Fin 7 × ZMod 168 :=
    ![(0, 79), (0, 89), (1, 56), (1, 112), (2, 52), (2, 116), (3, 62), (3, 106),
     (4, 49), (4, 119), (5, 27), (5, 141), (6, 45), (6, 123)]
  let rows : List (Fin 3 → ℕ) :=
    [![0x1710315001010230, 0x88925574b3829475, 0xcabc9bdcdbcab69b],
     ![0x2401510530230010, 0x59267248467826b2, 0xaa6cb86aa8aa4cd8],
     ![0x9230253312531231, 0xb447784b2a694956, 0xd78a8ccd6dab6ab8],
     ![0x2001230430223024, 0x47a3449865596359, 0xdcda96ad8a8ccacc],
     ![0x1130020014001041, 0x43753b23ab439765, 0x7ca84c78dc7ca89a],
     ![0x1310200730060026, 0x3a26625a5238244b, 0x6d59bd6da96b59bc],
     ![0x1230113051011500, 0x8552b65476825ab6, 0xb78bcdcb89bd6dcd],
     ![0x2431238531233025, 0x596655a842784679, 0xdd9b96cddbdd9b9c],
     ![0x1040053023024202, 0x536738474858793a, 0x79ad5bb9ab7abd7c],
     ![0x4021060100123024, 0x64438993a5396359, 0xca8dabd9cd5bbdbb],
     ![0x23101011, 0x658392a5, 0x87abdacd]]
  refine ⟨univ.image a, ?_, ?_, triple_cover a (fun z => readRow rows z.val) ?_⟩
  · unfold a
    decide +kernel
  · unfold a
    decide +kernel
  · unfold a rows
    decide +kernel

private theorem signed_labels_255 :
    ∃ L : Finset (Fin 8 × ZMod 255), L.card = 16 ∧ (∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) ∧
      ∀ z : ZMod 255, ∃ s : Finset (Fin 8), ∃ b : Fin 8 → ZMod 255,
        s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z := by
  let a : Fin 16 → Fin 8 × ZMod 255 :=
    ![(0, 33), (0, 222), (1, 43), (1, 212), (2, 118), (2, 137), (3, 114), (3, 141),
     (4, 84), (4, 171), (5, 66), (5, 189), (6, 102), (6, 153), (7, 87), (7, 168)]
  let rows : List (Fin 3 → ℕ) :=
    [![0x032010212032001a, 0x877a3253a766754c, 0xd98feb88debc8e9e],
     ![0x2002212132011002, 0x785d5387da754d57, 0xcf6eccd9ffc9bece],
     ![0x2203413221005413, 0x496b63985349a8d7, 0x7edda4ff667eeefb],
     ![0x0310227020540500, 0x69364c836b8c8a4c, 0x9b5fdfeadeeebcdf],
     ![0x2201702052000210, 0xb532c367c6b54534, 0xcdeae89defcd977f],
     ![0x1120205400090205, 0x32536777754a5766, 0x98fcb9a8f9bcfdb8],
     ![0x6320347040520512, 0x8ad387a3d9a7d625, 0xfef4acd6edd9fce9],
     ![0x0731754052054211, 0x3da28d9b879a8532, 0x5ec6deeddbfffbbc],
     ![0x0035403405460261, 0x3249b968b8c83bc2, 0xdaaeebabfffb7df4],
     ![0x3041341516521327, 0x437c6b8c2b692cb9, 0x8fde8ccf7cdb5efe],
     ![0x4131811154130300, 0x7764b54666672432, 0x9aceda8e9b8aee98],
     ![0x1031103403160033, 0x52454a7d872d324a, 0xe668ceefa89fbccd],
     ![0x1140540316321021, 0xd5b8d9a729da7287, 0xecdeffccbfeee4a8],
     ![0x2054010332052133, 0x6c9b85249827a785, 0xaeffc677ee5bccf6],
     ![0x3010003203032113, 0x64c546bc68244496, 0xfefa8eee8bdda7ed],
     ![0x000320202101320, 0x54a77642532b667, 0x8cddace9aafe98a]]
  refine ⟨univ.image a, ?_, ?_, triple_cover a (fun z => readRow rows z.val) ?_⟩
  · unfold a
    decide +kernel
  · unfold a
    decide +kernel
  · unfold a rows
    decide +kernel

/-- Seven pairs of labels modulo 168 give an inverse-closed basis of even group
order with coefficient `168 / 14³ = 3 / 49`. There are no self-inverse jumps,
so one can add the unique involution for an odd degree. -/
public theorem exists_even_order_symmetric_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 2 ∣ n ∧ 3 * (d - C) ^ 3 ≤ 49 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ (∀ x ∈ A, -x ∈ A ∧ x ≠ -x) ∧
        ∀ z, z ∈ 3 • A := by
  obtain ⟨L, hcard, hneg, ha⟩ := signed_labels_168
  obtain ⟨C, hC⟩ := lift_symmetric_labels L hneg ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, hdvd, hbound, hA⟩ := hC d hd
  rw [hcard, show (14 : ℕ) ^ 3 = 2744 by decide] at hbound
  exact ⟨n, hn, dvd_trans (by decide : 2 ∣ 168) hdvd, by omega, hA⟩

/-- Eight pairs of labels modulo 255 improve the coefficient to `255 / 16³`
when the group order need not be even. -/
public theorem exists_symmetric_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 255 * (d - C) ^ 3 ≤ 4096 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ (∀ x ∈ A, -x ∈ A ∧ x ≠ -x) ∧
        ∀ z, z ∈ 3 • A := by
  obtain ⟨L, hcard, hneg, ha⟩ := signed_labels_255
  obtain ⟨C, hC⟩ := lift_symmetric_labels L hneg ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, _, hbound, hA⟩ := hC d hd
  rw [hcard] at hbound
  exact ⟨n, hn, hbound, hA⟩

end Cslib.CyclicBasis
