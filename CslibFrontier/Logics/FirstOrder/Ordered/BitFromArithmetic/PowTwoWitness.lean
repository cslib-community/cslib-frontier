/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Witnesses for Binary Exponentiation on `Fin n`

This module isolates the elementary number-theoretic characterization of `y = 2 ^ k` on
`{0, …, n - 1}` used by `CslibFrontier.Logics.FirstOrder.Ordered.BitFromArithmetic` to define
`BIT(x, k)` in purely relational finite arithmetic `FO(≤, +, ×)`.

For `12 ≤ k`, choosing the largest base exponent `d ≥ 3` with `2 ^ (d * (d + 1)) < n` allows
writing `k = q * d + r` (`r < d`, `q < 2 ^ d - 1`) and certifying both `2 ^ (d * q)` and `2 ^ r`
via geometric-series quotients `(2 ^ d - 1) * T + 1 = 2 ^ (d * s)` and Mersenne divisibility
`(2 * 2 ^ d - 1) ∣ (P * y_r - 1)`.

## Main definitions

* `Cslib.Logic.FO.Ordered.IsMinBaseWitness`: minimal geometric-series witness certifying
  `P = 2 ^ (d * d)` and `d = T % (B - 1)` for `B = 2 ^ d`.
* `Cslib.Logic.FO.Ordered.IsSmallBasePair`: pair `(d, B)` with `B = 2 ^ d` and
  `2 ^ (d * (d + 1)) < n`.
* `Cslib.Logic.FO.Ordered.PowTwoWitness`: 11-element witness tuple in `Fin n` certifying
  `y.val = 2 ^ k.val` for `12 ≤ k.val`.

## Main results

* `Cslib.Logic.FO.Ordered.isPowTwo_iff_forall_dvd_even`: characterization of powers of two by
  evenness of all nontrivial divisors.
* `Cslib.Logic.FO.Ordered.eq_two_pow_of_powTwoWitness`,
  `Cslib.Logic.FO.Ordered.exists_powTwoWitness_of_eq_two_pow`: soundness and completeness of
  `PowTwoWitness` for `y.val = 2 ^ k.val` when `12 ≤ k.val`.
-/

public section

namespace Cslib.Logic.FO.Ordered

private lemma dvd_two_pow_even {k d : ℕ} (hd : 1 < d) (hdx : d ∣ 2 ^ k) : 2 ∣ d := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdx
  cases i with
  | zero => omega
  | succ i => exact ⟨2 ^ i, by ring⟩

/-- A natural number is a power of two iff it is positive and every divisor greater than `1` is
even. -/
theorem isPowTwo_iff_forall_dvd_even (x : ℕ) :
    (∃ k : ℕ, x = 2 ^ k) ↔ 1 ≤ x ∧ ∀ d : ℕ, 1 < d → d ∣ x → 2 ∣ d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.one_le_two_pow, fun _ hd hdx ↦ dvd_two_pow_even hd hdx⟩
  · induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨hx1, hdiv⟩
      by_cases hx_eq : x = 1
      · exact ⟨0, by simp [hx_eq]⟩
      · obtain ⟨y, rfl⟩ := hdiv x (by omega) (dvd_refl x)
        obtain ⟨k, rfl⟩ := ih y (by omega)
          ⟨by omega, fun d hd hdy ↦ hdiv d hd (dvd_mul_of_dvd_right hdy 2)⟩
        exact ⟨k + 1, by ring⟩

private lemma geom_two_pow_mod (B s : ℕ) (hB : 2 ≤ B) :
    ((B ^ s - 1) / (B - 1)) % (B - 1) = s % (B - 1) := by
  rw [← Nat.geomSum_eq hB s]
  have hBmod : B % (B - 1) = 1 % (B - 1) := by
    set m := B - 1
    rw [show B = 1 + m * 1 by omega, Nat.add_mul_mod_self_left]
  have hpow_mod (i : ℕ) : B ^ i % (B - 1) = 1 % (B - 1) := by
    rw [Nat.pow_mod, hBmod, ← Nat.pow_mod, one_pow]
  induction s with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow_mod k, ← Nat.add_mod]

private lemma geom_quot_mod_eq {B T s : ℕ} (hB : 2 ≤ B)
    (hT : (B - 1) * T + 1 = B ^ s) (hs : s < B - 1) :
    T % (B - 1) = s := by
  have hTeq : T = (B ^ s - 1) / (B - 1) := by
    rw [← hT, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  rw [hTeq, geom_two_pow_mod B s hB, Nat.mod_eq_of_lt hs]

private lemma self_lt_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : m < 2 ^ m - 1 := by
  have hlt : m + 1 < 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  omega

private lemma exists_geom_quot {d s : ℕ} (hd : 2 ≤ d) (hs : s < 2 ^ d - 1) :
    ∃ T : ℕ, T < 2 ^ (d * s) ∧ (2 ^ d - 1) * T + 1 = 2 ^ (d * s) ∧
      s = T % (2 ^ d - 1) := by
  obtain ⟨T, hT⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff (b := d) one_lt_two).mpr ⟨s, rfl⟩
  have hB4 : 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
  have hpow1 : 1 ≤ 2 ^ (d * s) := Nat.one_le_two_pow
  have hPT : (2 ^ d - 1) * T + 1 = 2 ^ (d * s) := by omega
  have hTlt : T < 2 ^ (d * s) := by
    have : T ≤ (2 ^ d - 1) * T := Nat.le_mul_of_pos_left T (by omega)
    omega
  refine ⟨T, hTlt, hPT, ?_⟩
  exact (geom_quot_mod_eq (by omega) (by rwa [← pow_mul]) hs).symm

private lemma two_pow_mul_ge_of_dvd_mersenne {d a : ℕ} (ha1 : 1 < 2 ^ a)
    (hd1 : (2 ^ d - 1) ∣ (2 ^ a - 1)) (hd2 : (2 * 2 ^ d - 1) ∣ (2 ^ a * 2 ^ d - 1)) :
    ∃ s : ℕ, a = d * s ∧ d ≤ s := by
  obtain ⟨s, rfl⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff (b := d) one_lt_two).mp hd1
  have hs1 : 1 ≤ s := by
    rcases s with _ | s
    · simp at ha1
    · omega
  have hPB_eq : 2 ^ (d * s) * 2 ^ d = 2 ^ (d * (s + 1)) := by
    rw [← pow_add]
    ring_nf
  have h2B_eq : 2 * 2 ^ d = 2 ^ (d + 1) := by ring
  rw [hPB_eq, h2B_eq, Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt_two] at hd2
  have hcop : Nat.Coprime (d + 1) d := by simp
  have hge : d + 1 ≤ s + 1 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hd2)
  exact ⟨s, rfl, by omega⟩

/-- Minimal geometric-series witness certifying that `P = 2 ^ (d * d)` and `d = T % (B - 1)` when
`B = 2 ^ d` with `2 ≤ d` and `2 ^ (d * (d + 1)) < n`. -/
@[expose] def IsMinBaseWitness (n B P T : ℕ) : Prop :=
  1 < P ∧ P < n ∧ P * B < n ∧ (∃ a, P = 2 ^ a) ∧
    (B - 1) * T + 1 = P ∧ (2 * B - 1) ∣ (P * B - 1) ∧
    ∀ Q : ℕ, 1 < Q → Q < P → (∃ a, Q = 2 ^ a) →
      ¬((B - 1) ∣ (Q - 1) ∧ (2 * B - 1) ∣ (Q * B - 1))

private lemma isMinBaseWitness_eq {n m P T : ℕ} (hm : 2 ≤ m)
    (hw : IsMinBaseWitness n (2 ^ m) P T) :
    P = 2 ^ (m * m) ∧ T % (2 ^ m - 1) = m ∧ 2 ^ (m * (m + 1)) < n := by
  obtain ⟨hP1, _, hPBn, ⟨a, rfl⟩, hPT, hPB_dvd, hmin⟩ := hw
  obtain ⟨s, rfl, hge⟩ := two_pow_mul_ge_of_dvd_mersenne hP1
    ⟨T, by rw [← hPT, Nat.add_sub_cancel]⟩ hPB_dvd
  have hPB_eq : 2 ^ (m * s) * 2 ^ m = 2 ^ (m * (s + 1)) := by
    rw [← pow_add]
    ring_nf
  have hsm : s = m := by
    by_contra hne
    have hQ1 : 1 < 2 ^ (m * m) := Nat.one_lt_pow (by positivity) (by decide)
    have hQlt : 2 ^ (m * m) < 2 ^ (m * s) :=
      Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    refine hmin (2 ^ (m * m)) hQ1 hQlt ⟨m * m, rfl⟩
      ⟨(Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt_two).mpr ⟨m, rfl⟩, ?_⟩
    rw [show 2 ^ (m * m) * 2 ^ m = 2 ^ ((m + 1) * m) by
        rw [← pow_add]
        ring_nf,
      show 2 * 2 ^ m = 2 ^ (m + 1) by ring]
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt_two).mpr ⟨m, rfl⟩
  subst hsm
  have hB4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  exact ⟨rfl, geom_quot_mod_eq (by omega) (by rwa [← pow_mul]) (self_lt_two_pow_sub_one hm),
    by rwa [← hPB_eq]⟩

private lemma exists_isMinBaseWitness {n d : ℕ} (hd : 2 ≤ d) (hbound : 2 ^ (d * (d + 1)) < n) :
    ∃ T : ℕ, T < n ∧ IsMinBaseWitness n (2 ^ d) (2 ^ (d * d)) T ∧
      d = T % (2 ^ d - 1) := by
  obtain ⟨T, hTlt, hPT, hd_mod⟩ := exists_geom_quot hd (self_lt_two_pow_sub_one hd)
  have hPB_eq : 2 ^ (d * d) * 2 ^ d = 2 ^ (d * (d + 1)) := by
    rw [← pow_add]
    ring_nf
  have hPn : 2 ^ (d * d) < n :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : d * d < d * (d + 1))).trans hbound
  have hP1 : 1 < 2 ^ (d * d) := Nat.one_lt_pow (by nlinarith) (by decide)
  refine ⟨T, hTlt.trans hPn, ⟨hP1, hPn, hPB_eq.trans_lt hbound, ⟨d * d, rfl⟩, hPT, ?_, ?_⟩, hd_mod⟩
  · rw [hPB_eq, show 2 * 2 ^ d = 2 ^ (d + 1) by ring,
      Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt_two]
    exact ⟨d, by ring⟩
  · rintro Q hQ1 hQP ⟨a, rfl⟩ ⟨hd1, hd2⟩
    obtain ⟨s, rfl, hle⟩ := two_pow_mul_ge_of_dvd_mersenne hQ1 hd1 hd2
    have hge : 2 ^ (d * d) ≤ 2 ^ (d * s) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hle)
    omega

/-- Pair `(d, B)` with `B = 2 ^ d` and `2 ^ (d * (d + 1)) < n`, certified in `{0, …, n - 1}`. -/
@[expose] def IsSmallBasePair (n d B : ℕ) : Prop :=
  4 ≤ B ∧ B < n ∧ (∃ m, B = 2 ^ m) ∧
    ∃ P T : ℕ, T < n ∧ IsMinBaseWitness n B P T ∧ d = T % (B - 1)

private lemma isSmallBasePair_iff {n d B : ℕ} :
    IsSmallBasePair n d B ↔ 2 ≤ d ∧ B = 2 ^ d ∧ 2 ^ (d * (d + 1)) < n := by
  constructor
  · rintro ⟨hB4, _, ⟨m, rfl⟩, P, T, _, hw, hd⟩
    have hm2 : 2 ≤ m := by rcases m with _ | _ | m <;> simp at hB4 ⊢
    obtain ⟨_, hT_mod, hbound⟩ := isMinBaseWitness_eq hm2 hw
    have hdm : d = m := hd.trans hT_mod
    exact ⟨hdm ▸ hm2, by rw [hdm], hdm ▸ hbound⟩
  · rintro ⟨hd, rfl, hbound⟩
    obtain ⟨T, hTn, hw, hmod⟩ := exists_isMinBaseWitness hd hbound
    exact ⟨Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd,
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : d < d * (d + 1))).trans hbound,
      ⟨d, rfl⟩, 2 ^ (d * d), T, hTn, hw, hmod⟩

private lemma digitPowTwo_sound {d r yr : ℕ} (hd : 2 ≤ d) (hr : r < d)
    (hyr_lt : yr < 2 ^ d) (hyr_pow : ∃ t, yr = 2 ^ t)
    {P2 T2 : ℕ} (hT2_lt : T2 < 2 ^ (d * d)) (hP2_pow : ∃ a, P2 = 2 ^ a)
    (hP2T : (2 ^ d - 1) * T2 + 1 = P2) (hP1_dvd : (2 * 2 ^ d - 1) ∣ (P2 * yr - 1))
    (hr_mod : r = T2 % (2 ^ d - 1)) : yr = 2 ^ r := by
  have hB4 : 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
  have hd_lt : d < 2 ^ d - 1 := self_lt_two_pow_sub_one hd
  obtain ⟨t, rfl⟩ := hyr_pow
  obtain ⟨a, rfl⟩ := hP2_pow
  have ht_lt : t < d := by
    by_contra hge
    exact not_le_of_gt hyr_lt (Nat.pow_le_pow_right (by decide) (le_of_not_gt hge))
  obtain ⟨s, rfl⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff (b := d) one_lt_two).mp
    ⟨T2, by rw [← hP2T, Nat.add_sub_cancel]⟩
  have hs_le : s ≤ d := by
    by_contra hgt
    have hge : 2 ^ d * 2 ^ (d * d) ≤ 2 ^ (d * s) := by
      rw [← pow_add, show d + d * d = d * (d + 1) by ring]
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_left d (by omega))
    have h1 : 1 ≤ 2 ^ (d * d) := Nat.one_le_two_pow
    have hB1 : 1 ≤ 2 ^ d := by omega
    have hle1 : (2 ^ d - 1) * T2 ≤ (2 ^ d - 1) * (2 ^ (d * d) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hlt2 : (2 ^ d - 1) * (2 ^ (d * d) - 1) + 1 < 2 ^ d * 2 ^ (d * d) := by
      zify [hB1, h1]
      nlinarith
    omega
  have hsr : s = r :=
    (geom_quot_mod_eq (by omega) (by rwa [← pow_mul]) (by omega)).symm.trans hr_mod.symm
  subst hsr
  rw [← pow_add, show 2 * 2 ^ d = 2 ^ (d + 1) by ring,
    Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt_two] at hP1_dvd
  obtain ⟨s', hs'⟩ := hP1_dvd
  have hs'_eq : s' = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs1 : 1 ≤ s := by omega
      have hle1 : (d + 1) * s' ≤ (d + 1) * (s - 1) := Nat.mul_le_mul_left _ (by omega)
      zify [hs1] at hle1 hs' hr ht_lt
      nlinarith
    · have hle1 : (d + 1) * (s + 1) ≤ (d + 1) * s' := Nat.mul_le_mul_left _ hgt
      nlinarith
  subst hs'_eq
  congr 1
  linarith

private lemma digitPowTwo_complete {n d r : ℕ} (hd : 2 ≤ d) (hbound : 2 ^ (d * (d + 1)) < n)
    (hr : r < d) :
    2 ^ r < 2 ^ d ∧ (∃ t, 2 ^ r = 2 ^ t) ∧
      ∃ P2 T2 : ℕ, P2 < n ∧ T2 < 2 ^ (d * d) ∧ P2 * 2 ^ r < n ∧ (∃ a, P2 = 2 ^ a) ∧
        (2 ^ d - 1) * T2 + 1 = P2 ∧ (2 * 2 ^ d - 1) ∣ (P2 * 2 ^ r - 1) ∧
        r = T2 % (2 ^ d - 1) := by
  have hd_lt : d < 2 ^ d - 1 := self_lt_two_pow_sub_one hd
  obtain ⟨T2, hT2_lt_r, hP2T, hr_mod⟩ := exists_geom_quot hd (hr.trans hd_lt)
  have hP1_eq : 2 ^ (d * r) * 2 ^ r = 2 ^ ((d + 1) * r) := by
    rw [← pow_add]
    ring_nf
  have hP1_lt : 2 ^ ((d + 1) * r) < n :=
    (Nat.pow_lt_pow_right (by decide) (by nlinarith : (d + 1) * r < d * (d + 1))).trans hbound
  have hP2_lt : 2 ^ (d * r) < n :=
    (Nat.pow_le_pow_right (by decide) (by nlinarith : d * r ≤ (d + 1) * r)).trans_lt hP1_lt
  have hT2_lt : T2 < 2 ^ (d * d) :=
    hT2_lt_r.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hr.le))
  refine ⟨Nat.pow_lt_pow_right (by decide) hr, ⟨r, rfl⟩, 2 ^ (d * r), T2, hP2_lt, hT2_lt,
    hP1_eq.trans_lt hP1_lt, ⟨d * r, rfl⟩, hP2T, ?_, hr_mod⟩
  rw [hP1_eq, show 2 * 2 ^ d = 2 ^ (d + 1) by ring,
    Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt_two]
  exact ⟨r, rfl⟩

private lemma quad_lt_base_mul (d : ℕ) (hd : 3 ≤ d) :
    (d + 1) * (d + 2) < d * (2 ^ d - 1) := by
  have hpow : d + 5 ≤ 2 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  zify [h1] at hpow ⊢
  nlinarith

private lemma exists_max_smallBase_exp {n : ℕ} (h3 : 2 ^ (3 * (3 + 1)) < n) :
    ∃ d : ℕ, 3 ≤ d ∧ 2 ^ (d * (d + 1)) < n ∧ n ≤ 2 ^ ((d + 1) * (d + 2)) := by
  classical
  have hex : ∃ m : ℕ, 3 ≤ m ∧ n ≤ 2 ^ (m * (m + 1)) :=
    ⟨n + 3, by omega, (lt_of_le_of_lt (by nlinarith : n ≤ (n + 3) * (n + 4))
      Nat.lt_two_pow_self).le⟩
  set m0 := Nat.find hex
  obtain ⟨hm0_ge, hm0_fail⟩ := Nat.find_spec hex
  have hm0_gt : 3 < m0 := by
    by_contra hle
    have hm3 : Nat.find hex = 3 := by omega
    rw [hm3] at hm0_fail
    omega
  refine ⟨m0 - 1, by omega, ?_, ?_⟩
  · by_contra hge
    exact Nat.find_min hex (by omega : m0 - 1 < m0) ⟨by omega, le_of_not_gt hge⟩
  · rwa [show m0 - 1 + 1 = m0 by omega, show m0 - 1 + 2 = m0 + 1 by omega]

/-- 11-element arithmetic witness tuple in `Fin n` (coordinates
`d, B, Pd, Td, q, r, Pq, Tq, yr, P2, T2`) certifying `y.val = 2 ^ k.val` for `12 ≤ k.val`. -/
@[expose] def PowTwoWitness (n : ℕ) (k y : Fin n) (w : Fin 11 → Fin n) : Prop :=
  3 ≤ (w 0).val ∧ 4 ≤ (w 1).val ∧ (∃ m, (w 1).val = 2 ^ m) ∧
  IsMinBaseWitness n (w 1).val (w 2).val (w 3).val ∧
  (w 0).val = (w 3).val % ((w 1).val - 1) ∧
  (∀ d' B' : Fin n, d'.val = (w 0).val + 1 → ¬IsSmallBasePair n d'.val B'.val) ∧
  k.val = (w 4).val * (w 0).val + (w 5).val ∧
  (w 5).val < (w 0).val ∧
  (∃ a, (w 6).val = 2 ^ a) ∧ ((w 1).val - 1) * (w 7).val + 1 = (w 6).val ∧
  (w 4).val = (w 7).val % ((w 1).val - 1) ∧
  (w 8).val < (w 1).val ∧ (∃ t, (w 8).val = 2 ^ t) ∧
  (w 10).val < (w 2).val ∧ (w 9).val * (w 8).val < n ∧ (∃ a, (w 9).val = 2 ^ a) ∧
  ((w 1).val - 1) * (w 10).val + 1 = (w 9).val ∧
  (2 * (w 1).val - 1) ∣ ((w 9).val * (w 8).val - 1) ∧
  (w 5).val = (w 10).val % ((w 1).val - 1) ∧
  y.val = (w 6).val * (w 8).val

/-- Soundness of `PowTwoWitness`: any 11-element witness forces `y.val = 2 ^ k.val`. -/
theorem eq_two_pow_of_powTwoWitness {n : ℕ} {k y : Fin n} {w : Fin 11 → Fin n}
    (hw : PowTwoWitness n k y w) : y.val = 2 ^ k.val := by
  obtain ⟨hd3, hB4, ⟨m, hm⟩, hmin, hd_mod, hmax, hk_eq, hrd,
    ⟨aq, hPq⟩, hPqT, hq_mod, hyrB, hyrP, hT2Pd, _, hP2P, hP2T, hP2dvd, hr_mod, hy_eq⟩ := hw
  have hm2 : 2 ≤ m := by
    rw [hm] at hB4
    rcases m with _ | _ | m <;> simp at hB4 ⊢
  obtain ⟨hPd_eq, hTd_mod, _⟩ := isMinBaseWitness_eq hm2 (hm ▸ hmin)
  have hd_eq : (w 0).val = m := by rw [hd_mod, hm, hTd_mod]
  have hn_le : n ≤ 2 ^ ((m + 1) * (m + 2)) := by
    by_contra hgt
    push Not at hgt
    have hd'n : m + 1 < n :=
      lt_trans (lt_of_lt_of_le (by nlinarith : m + 1 < (m + 1) * (m + 2))
        Nat.lt_two_pow_self.le) hgt
    have hB'n : 2 ^ (m + 1) < n :=
      (Nat.pow_lt_pow_right (by decide : 1 < 2)
        (by nlinarith : m + 1 < (m + 1) * (m + 2))).trans hgt
    exact hmax ⟨m + 1, hd'n⟩ ⟨2 ^ (m + 1), hB'n⟩ (by
        change m + 1 = (w 0).val + 1
        rw [hd_eq])
      ((isSmallBasePair_iff (n := n) (d := m + 1) (B := 2 ^ (m + 1))).mpr ⟨by omega, rfl, hgt⟩)
  rw [hm] at hPqT hq_mod hyrB hP2T hP2dvd hr_mod
  rw [hd_eq] at hd3 hk_eq hrd
  rw [hPd_eq] at hT2Pd
  obtain ⟨sq, rfl⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff (b := m) one_lt_two).mp
    ⟨(w 7).val, by
      rw [← hPq]
      omega⟩
  have hmsq : m * sq < (m + 1) * (m + 2) := by
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_not_gt hge)
    have := (w 6).isLt
    omega
  have hsq_lt : sq < 2 ^ m - 1 :=
    Nat.lt_of_mul_lt_mul_left (hmsq.trans (quad_lt_base_mul m hd3))
  have hq_eq : (w 4).val = sq := by
    rw [hq_mod, geom_quot_mod_eq (by omega) (by rwa [← pow_mul, ← hPq]) hsq_lt]
  have hyr_eq : (w 8).val = 2 ^ (w 5).val :=
    digitPowTwo_sound hm2 hrd hyrB hyrP hT2Pd hP2P hP2T hP2dvd hr_mod
  rw [hy_eq, hPq, hyr_eq, ← hq_eq, ← pow_add, hk_eq, mul_comm]

/-- Completeness of `PowTwoWitness`: whenever `12 ≤ k.val` and `y.val = 2 ^ k.val` in `Fin n`, an
11-element witness tuple exists in `Fin n`. -/
theorem exists_powTwoWitness_of_eq_two_pow {n : ℕ} {k y : Fin n}
    (hk12 : 12 ≤ k.val) (hy_eq : y.val = 2 ^ k.val) :
    ∃ w : Fin 11 → Fin n, PowTwoWitness n k y w := by
  have h2k_lt : 2 ^ k.val < n := hy_eq ▸ y.isLt
  obtain ⟨d, hd3, hd_ok, hd_max⟩ := exists_max_smallBase_exp
    ((Nat.pow_le_pow_right (by decide) hk12).trans_lt h2k_lt)
  obtain ⟨Td, hTdn, hmin, hd_mod⟩ := exists_isMinBaseWitness (by omega : 2 ≤ d) hd_ok
  set B := 2 ^ d
  have hB4 : 4 ≤ B := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ d)
  have hBn : B < n :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : d < d * (d + 1))).trans hd_ok
  have hdn : d < n := Nat.lt_two_pow_self.trans hBn
  set q := k.val / d
  set r := k.val % d
  have hk_eq : k.val = q * d + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod k.val d).symm
  have hrd : r < d := Nat.mod_lt _ (by omega)
  have hq_lt : q < B - 1 := by
    have hk_lt : k.val < (d + 1) * (d + 2) := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_not_gt hge)
      omega
    exact Nat.lt_of_mul_lt_mul_left
      ((by linarith : d * q ≤ k.val).trans_lt (hk_lt.trans (quad_lt_base_mul d hd3)))
  obtain ⟨Tq, hTq_lt, hPqT, hq_mod⟩ := exists_geom_quot (by omega : 2 ≤ d) hq_lt
  have hPqn : 2 ^ (d * q) < n :=
    (Nat.pow_le_pow_right (by decide) (by linarith : d * q ≤ k.val)).trans_lt h2k_lt
  obtain ⟨hyrB, hyrP, P2, T2, hP2n, hT2Pd, hP2yr, hP2P, hP2T, hP2dvd, hr_mod⟩ :=
    digitPowTwo_complete (by omega : 2 ≤ d) hd_ok hrd
  refine ⟨![⟨d, hdn⟩, ⟨B, hBn⟩, ⟨2 ^ (d * d), hmin.2.1⟩, ⟨Td, hTdn⟩,
    ⟨q, (Nat.div_le_self _ _).trans_lt k.isLt⟩, ⟨r, hrd.trans hdn⟩,
    ⟨2 ^ (d * q), hPqn⟩, ⟨Tq, hTq_lt.trans hPqn⟩, ⟨2 ^ r, hyrB.trans hBn⟩, ⟨P2, hP2n⟩,
    ⟨T2, hT2Pd.trans hmin.2.1⟩],
    hd3, hB4, ⟨d, rfl⟩, hmin, hd_mod, ?_, hk_eq, hrd, ⟨d * q, rfl⟩,
    hPqT, hq_mod, hyrB, hyrP, hT2Pd, hP2yr, hP2P, hP2T, hP2dvd, hr_mod, ?_⟩
  · intro d' B' hd' hpair
    obtain ⟨_, _, hok'⟩ := isSmallBasePair_iff.mp hpair
    have hd'eq : d'.val = d + 1 := hd'
    rw [hd'eq, show d + 1 + 1 = d + 2 from rfl] at hok'
    omega
  · dsimp only [Matrix.cons_val]
    rw [hy_eq, hk_eq, mul_comm q d, pow_add]

end Cslib.Logic.FO.Ordered
