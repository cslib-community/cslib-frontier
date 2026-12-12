/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meshulam's arithmetic uncertainty bound

Purely arithmetic formalization of Meshulam's finite-abelian-group Fourier uncertainty bound
function `Matrix.meshulamBound n k`, defined for `1 ≤ k < n` as
`min { (n / d₂) * (d₂ / d₁ + 1 - k / d₁) | 1 ≤ d₁ ≤ k ≤ d₂ ≤ n, d₁ ∣ d₂, d₂ ∣ n }`.

This module isolates all number-theoretic and divisor-peeling ingredients needed by
`CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamUncertainty`, without
importing `Field`, `ZMod`, or `Matrix`.

## Main definitions

* `Matrix.meshulamBound`: Meshulam's exact finite-abelian-group uncertainty bound function.

## Main results

* `Matrix.meshulamBound_prime`: for prime `p` and `1 ≤ k ≤ p`, `meshulamBound p k = p + 1 - k`.
* `Matrix.meshulamBound_dvd`: for every divisor `d ∣ n` with `1 ≤ d`, `meshulamBound n d = n / d`.
* `Matrix.le_mul_meshulamBound`: Donoho–Stark product lower bound `n ≤ k * meshulamBound n k`.
* `Matrix.meshulamBound_step_le`: prime-quotient quadratic induction step
  `meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m)`.
* `Matrix.exists_prime_step_minimizer`: every value `meshulamBound n k` (`1 ≤ k < n`) is attained
  by a prime-ratio divisor pair `(d₁, p * d₁)` with `p` prime.
* `Matrix.peel_prime_step_prod`: peels a prime-step divisor pair `p * d₁ ∣ ∏ t, ns t` into
  coordinatewise divisors `ds t ∣ ns t` with a coordinate satisfying `p * ds t₀ ∣ ns t₀`.

## Implementation notes

* The minimum over divisor pairs is implemented via `Finset.fold min n` over the explicit product
  filter `meshulamSet n k`, keeping `meshulamBound` computable and avoiding `sInf` junk values.
* `exists_prime_step_minimizer` chooses a minimizer of minimal quotient `d₂ / d₁`; if `d₂ / d₁`
  were composite `a * b`, splitting at `a * d₁` would yield a strictly smaller quotient with no
  larger objective value.

## References

* R. Meshulam, *An uncertainty inequality for finite abelian groups*, European J. Combin.
  27(1):63–67, 2006 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

section BoundAndBasic

/-- **Meshulam's finite-abelian-group uncertainty bound** (Meshulam, 2006; exact locator not
verified offline):
`min { (n / d₂) * (d₂ / d₁ + 1 - k / d₁) | 1 ≤ d₁ ≤ k ≤ d₂ ≤ n, d₁ ∣ d₂, d₂ ∣ n }`. -/
@[expose] def meshulamBound (n k : ℕ) : ℕ :=
  if n = 0 ∨ k = 0 then 0
  else if n ≤ k then 1
  else
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun d =>
      1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n).fold
        min n fun d => (n / d.snd) * (d.snd / d.fst + 1 - k / d.fst)

private def meshulamSet (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun d =>
    1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n

private def meshulamVal (n k : ℕ) (d : ℕ × ℕ) : ℕ :=
  (n / d.snd) * (d.snd / d.fst + 1 - k / d.fst)

private theorem fold_min_le_of_mem {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℕ) {x : α}
    (hx : x ∈ s) : s.fold min b f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxs)

private theorem le_fold_min_iff {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℕ) (m : ℕ) :
    m ≤ s.fold min b f ↔ m ≤ b ∧ ∀ x ∈ s, m ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, le_min_iff, ih]
    exact ⟨fun ⟨hma, hmb, hall⟩ => ⟨hmb, fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ hma) (hall x)⟩,
      fun ⟨hmb, hall⟩ => ⟨hall a (Finset.mem_insert_self a s), hmb,
        fun x hx => hall x (Finset.mem_insert_of_mem hx)⟩⟩

private theorem fold_min_eq_init_or_exists_mem {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℕ) :
    s.fold min b f = b ∨ ∃ x ∈ s, s.fold min b f = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.fold_empty
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (s.fold min b f) with hle | hge
    · exact Or.inr ⟨a, Finset.mem_insert_self a s, min_eq_left hle⟩
    · rw [min_eq_right hge]
      rcases ih with hb | ⟨x, hxs, hfx⟩
      · exact Or.inl hb
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

private theorem meshulamBound_eq_fold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    meshulamBound n k = (meshulamSet n k).fold min n (meshulamVal n k) := by
  have h0 : ¬ (n = 0 ∨ k = 0) := by omega
  have hle : ¬ (n ≤ k) := by omega
  simp only [meshulamBound, h0, hle, ↓reduceIte]
  rfl

private theorem mem_meshulamSet_of_dvd {n k d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₁)
    (hdk : d₁ ≤ k) (hkd2 : k ≤ d₂) (hd12 : d₁ ∣ d₂) (hd2n : d₂ ∣ n) :
    (d₁, d₂) ∈ meshulamSet n k := by
  have hd2_le : d₂ ≤ n := Nat.le_of_dvd hn hd2n
  have hd1_le : d₁ ≤ d₂ := hdk.trans hkd2
  simp only [meshulamSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, hd1, hdk, hkd2, hd12, hd2n⟩

private theorem one_pair_mem_meshulamSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1, n) ∈ meshulamSet n k :=
  mem_meshulamSet_of_dvd (hk1.trans hkn) le_rfl hk1 hkn (one_dvd n) (dvd_refl n)

private theorem meshulamBound_attained_in_set {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ d ∈ meshulamSet n k, meshulamBound n k = meshulamVal n k d := by
  rw [meshulamBound_eq_fold hk1 hkn]
  have hmem := one_pair_mem_meshulamSet hk1 hkn.le
  rcases fold_min_eq_init_or_exists_mem (meshulamSet n k) n (meshulamVal n k) with hinit | hex
  · refine ⟨(1, n), hmem, hinit.trans ?_⟩
    have hval_ge : n ≤ meshulamVal n k (1, n) := by
      have h := fold_min_le_of_mem (meshulamSet n k) n (meshulamVal n k) hmem
      rwa [hinit] at h
    have hval_le : meshulamVal n k (1, n) ≤ n := by
      simp only [meshulamVal, Nat.div_self (by omega : 0 < n), Nat.div_one, one_mul]
      omega
    omega
  · exact hex

private theorem le_mul_meshulamVal {n k : ℕ} {d : ℕ × ℕ} (hd : d ∈ meshulamSet n k) :
    n ≤ k * meshulamVal n k d := by
  rcases Finset.mem_filter.mp hd with ⟨_, hd1, hdk, hkd2, hd12, hd2n⟩
  let A := d.snd / d.fst
  let q := n / d.snd
  let c := k / d.fst
  have hA_eq : d.fst * A = d.snd := Nat.mul_div_cancel' hd12
  have hq_eq : d.snd * q = n := Nat.mul_div_cancel' hd2n
  have hc1 : 1 ≤ c := Nat.div_pos hdk hd1
  have hcA : c ≤ A := Nat.div_le_div_right hkd2
  have hdc_le : d.fst * c ≤ k := Nat.mul_div_le k d.fst
  have hquad : A ≤ c * (A + 1 - c) := by
    have hz : (A : ℤ) ≤ (c : ℤ) * ((A : ℤ) + 1 - (c : ℤ)) := by
      have hc1z : (1 : ℤ) ≤ c := Int.ofNat_le.mpr hc1
      have hcAz : (c : ℤ) ≤ A := Int.ofNat_le.mpr hcA
      have hid : (c : ℤ) * ((A : ℤ) + 1 - (c : ℤ)) - (A : ℤ) =
          ((c : ℤ) - 1) * ((A : ℤ) - (c : ℤ)) := by ring
      exact sub_nonneg.mp (hid ▸ mul_nonneg (sub_nonneg.mpr hc1z) (sub_nonneg.mpr hcAz))
    have hcast : (((c * (A + 1 - c) : ℕ) : ℤ)) = (c : ℤ) * ((A : ℤ) + 1 - (c : ℤ)) := by
      rw [Nat.cast_mul, Int.ofNat_sub (by omega : c ≤ A + 1), Nat.cast_add, Nat.cast_one]
    exact Int.ofNat_le.mp (hcast ▸ hz)
  dsimp only [meshulamVal]
  change n ≤ k * (q * (A + 1 - c))
  calc n = q * (d.fst * A) := by rw [hA_eq, mul_comm q, hq_eq]
    _ ≤ q * (d.fst * (c * (A + 1 - c))) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left d.fst hquad)
    _ = (d.fst * c) * (q * (A + 1 - c)) := by ring
    _ ≤ k * (q * (A + 1 - c)) := Nat.mul_le_mul_right _ hdc_le

/-- For `1 ≤ n ≤ k`, `meshulamBound n k = 1`. -/
theorem meshulamBound_of_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) : meshulamBound n k = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  simp [meshulamBound, hn0, hk0, hnk]

/-- Donoho–Stark product lower bound `n ≤ k * meshulamBound n k` for `1 ≤ k ≤ n`. -/
theorem le_mul_meshulamBound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n ≤ k * meshulamBound n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [meshulamBound_of_le hk1 le_rfl, mul_one]
  · obtain ⟨d, hd_mem, hd_eq⟩ := meshulamBound_attained_in_set hk1 hlt
    rw [hd_eq]
    exact le_mul_meshulamVal hd_mem

/-- For prime `p` and `1 ≤ k ≤ p`, `meshulamBound p k = p + 1 - k`. -/
theorem meshulamBound_prime {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    meshulamBound p k = p + 1 - k := by
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · rw [meshulamBound_of_le hk1 le_rfl]
    omega
  · rw [meshulamBound_eq_fold hk1 hlt]
    refine le_antisymm ?_ ?_
    · refine (fold_min_le_of_mem _ _ _ (one_pair_mem_meshulamSet hk1 hlt.le)).trans ?_
      simp [meshulamVal, Nat.div_self hp.pos]
    · rw [le_fold_min_iff]
      refine ⟨by omega, fun d hd => ?_⟩
      rcases Finset.mem_filter.mp hd with ⟨_, hd1, hdk, hkd2, hd12, hd2p⟩
      rcases hp.eq_one_or_self_of_dvd d.snd hd2p with hd2_1 | hd2_p
      · have hk_eq1 : k = 1 := by omega
        have hd1_eq1 : d.fst = 1 := by omega
        simp only [meshulamVal, hd2_1, hd1_eq1, hk_eq1, Nat.div_one]
        omega
      · rcases hp.eq_one_or_self_of_dvd d.fst (hd2_p ▸ hd12) with hd1_1 | hd1_p
        · simp [meshulamVal, hd2_p, hd1_1, Nat.div_self hp.pos]
        · omega

/-- When `1 ≤ d` and `d ∣ n`, `meshulamBound n d = n / d`. -/
theorem meshulamBound_dvd {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ∣ n) :
    meshulamBound n d = n / d := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [meshulamBound]
  · have hdn_le : d ≤ n := Nat.le_of_dvd hnpos hdn
    rcases eq_or_lt_of_le hdn_le with rfl | hlt
    · rw [meshulamBound_of_le hd1 le_rfl, Nat.div_self hnpos]
    · refine le_antisymm ?_ ?_
      · rw [meshulamBound_eq_fold hd1 hlt]
        have hmem := mem_meshulamSet_of_dvd hnpos hd1 le_rfl le_rfl (dvd_refl d) hdn
        refine (fold_min_le_of_mem _ _ _ hmem).trans ?_
        simp only [meshulamVal, Nat.div_self hd1]
        omega
      · let mb := meshulamBound n d
        have hmul : n ≤ d * mb := le_mul_meshulamBound hd1 hlt.le
        have hnd : d * (n / d) = n := Nat.mul_div_cancel' hdn
        rw [← hnd] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hd1

end BoundAndBasic

section InductiveStep

private theorem meshulam_quad {p Q A B c m : ℕ} (hA : A + c = Q + 1) (hB : B + m = p + 1)
    (hA1 : 1 ≤ A) (hBQ : p + 1 ≤ B * (Q + 1)) (hAB : A * B ≤ p + 1) :
    (p + 1 - A * B) * Q ≤ c * m := by
  have hz : (((p + 1 - A * B) * Q : ℕ) : ℤ) ≤ ((c * m : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.ofNat_sub hAB, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
    have hAz : (A : ℤ) + c = Q + 1 := by exact_mod_cast hA
    have hBz : (B : ℤ) + m = p + 1 := by exact_mod_cast hB
    have hc_z : (c : ℤ) = (Q : ℤ) + 1 - A := by linarith only [hAz]
    have hm_z : (m : ℤ) = (p : ℤ) + 1 - B := by linarith only [hBz]
    have hA1z : (0 : ℤ) ≤ (A : ℤ) - 1 := sub_nonneg.mpr (Int.ofNat_le.mpr hA1)
    have hBQz : (0 : ℤ) ≤ (B : ℤ) * ((Q : ℤ) + 1) - ((p : ℤ) + 1) :=
      sub_nonneg.mpr (by exact_mod_cast hBQ)
    have hid : (c : ℤ) * m - ((p : ℤ) + 1 - (A : ℤ) * B) * Q =
        ((A : ℤ) - 1) * ((B : ℤ) * ((Q : ℤ) + 1) - ((p : ℤ) + 1)) := by
      rw [hc_z, hm_z]
      ring
    exact sub_nonneg.mp (hid ▸ mul_nonneg hA1z hBQz)
  exact Int.ofNat_le.mp hz

private theorem meshulam_win_bound {p Q A B c m e₁ d' k : ℕ}
    (hA : A + c = Q + 1) (hB : B + m = p + 1) (hA1 : 1 ≤ A)
    (hBQ : p + 1 ≤ B * (Q + 1)) (hd'_pos : 0 < d') (hd'k : d' ≤ k)
    (hdiv : e₁ * Q = d') (hcm : e₁ * (c * m) ≤ k) :
    p + 1 - k / d' ≤ A * B := by
  by_cases hpAB : p + 1 ≤ A * B
  · have hk1_div : 1 ≤ k / d' := Nat.div_pos hd'k hd'_pos
    omega
  · have hmul_le := meshulam_quad hA hB hA1 hBQ (by omega)
    have hkd' : p + 1 - A * B ≤ k / d' :=
      (Nat.le_div_iff_mul_le hd'_pos).mpr (by
        calc (p + 1 - A * B) * d' = e₁ * ((p + 1 - A * B) * Q) := by
              rw [← hdiv]
              ring
          _ ≤ e₁ * (c * m) := Nat.mul_le_mul_left e₁ hmul_le
          _ ≤ k := hcm)
    omega

private theorem meshulam_mul_compl_ge {p Q B m : ℕ} (hB : B + m = p + 1) (hQ : 1 ≤ Q)
    (hlt : ¬ p + 1 ≤ B * (Q + 1)) : p + 1 ≤ m * (Q + 1) := by
  have h1 : B * (Q + 1) + m * (Q + 1) = (p + 1) * (Q + 1) := by rw [← add_mul, hB]
  have h2 : (p + 1) * 2 ≤ (p + 1) * (Q + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem meshulam_quad_step {p Q A B c m t : ℕ}
    (hA : A + c = Q + 1) (hB : B + m = p + 1) (hc1 : 1 ≤ c)
    (hmQ : p + 1 ≤ m * (Q + 1)) (hcmt : c * m ≤ t) :
    Q * (p + 1 - t) ≤ A * B := by
  by_cases hcmp : p + 1 ≤ c * m
  · have h0 : p + 1 - t = 0 := by omega
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · have hle := meshulam_quad (add_comm A c ▸ hA) (add_comm B m ▸ hB) hc1 hmQ (by omega)
    rw [mul_comm _ Q] at hle
    exact (Nat.mul_le_mul_left Q (by omega : p + 1 - t ≤ p + 1 - c * m)).trans hle

/-- Quotient-step quadratic induction inequality for `meshulamBound`: for `1 ≤ m ≤ min p k`,
`meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m)`. -/
theorem meshulamBound_step_le {p d k m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) (hmk : m ≤ k) :
    meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [meshulamBound]
  have hk1 : 1 ≤ k := hm1.trans hmk
  have hpd_pos : 1 ≤ p * d := Nat.mul_pos (by omega) hd
  set s := min d (k / m)
  have hs1 : 1 ≤ s := le_min hd (Nat.div_pos hmk hm1)
  have hsd : s ≤ d := min_le_left d (k / m)
  -- Boundary case 1: `p * d ≤ k`, where `meshulamBound (p * d) k = 1`.
  rcases le_or_gt (p * d) k with hk_ge | hk_lt
  · rw [meshulamBound_of_le hpd_pos hk_ge]
    have hds_pos : 1 ≤ meshulamBound d s := Nat.pos_of_ne_zero fun hz => by
      have hm_ds := le_mul_meshulamBound hs1 hsd
      rw [hz, mul_zero] at hm_ds
      omega
    exact Nat.mul_pos hds_pos (by omega)
  · -- Boundary case 2: `s = d`, handled directly by the divisor pair `(d, p * d)`.
    rcases eq_or_lt_of_le hsd with hs_eq_d | hs_lt_d
    · rw [hs_eq_d, meshulamBound_of_le hd le_rfl, one_mul, meshulamBound_eq_fold hk1 hk_lt]
      have hdm_le : d * m ≤ k := (Nat.le_div_iff_mul_le hm1).mp (hs_eq_d ▸ min_le_right d (k / m))
      have hd_le_k : d ≤ k := (Nat.le_mul_of_pos_right d hm1).trans hdm_le
      have hm_le_kd : m ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr (mul_comm m d ▸ hdm_le)
      have hmem := mem_meshulamSet_of_dvd hpd_pos hd hd_le_k hk_lt.le (dvd_mul_left d p)
        (dvd_refl _)
      refine (fold_min_le_of_mem _ _ _ hmem).trans ?_
      simp only [meshulamVal, Nat.div_self hpd_pos, Nat.mul_div_cancel _ hd, one_mul]
      omega
    · -- Main case: `s < d`; lift an optimal divisor pair `e = (e₁, e₂)` for `(d, s)` to `p * d`.
      obtain ⟨e, he_mem, he_eq⟩ := meshulamBound_attained_in_set hs1 hs_lt_d
      rw [he_eq, meshulamBound_eq_fold hk1 hk_lt]
      rcases Finset.mem_filter.mp he_mem with ⟨_, he1, hes, hse2, he12, he2d⟩
      have hs_val : s = k / m := min_eq_right_of_lt (by omega)
      set qd := d / e.snd
      set Q := e.snd / e.fst
      set c := s / e.fst
      set A := Q + 1 - c
      set B := p + 1 - m
      set t := k / e.fst
      have he2_pos : 1 ≤ e.snd := by omega
      have hqd_eq : e.snd * qd = d := Nat.mul_div_cancel' he2d
      have hQ_eq : e.fst * Q = e.snd := Nat.mul_div_cancel' he12
      have hc1 : 1 ≤ c := Nat.div_pos hes he1
      have hcQ : c ≤ Q := Nat.div_le_div_right hse2
      have hQ1 : 1 ≤ Q := hc1.trans hcQ
      have hA1 : 1 ≤ A := by omega
      have hB1 : 1 ≤ B := by omega
      have hcm_e1 : e.fst * (c * m) ≤ k := by
        calc e.fst * (c * m) = (e.fst * c) * m := by ring
          _ ≤ s * m := Nat.mul_le_mul_right m (Nat.mul_div_le s e.fst)
          _ ≤ k := hs_val ▸ Nat.div_mul_le_self k m
      have hcm_le_t : c * m ≤ t := (Nat.le_div_iff_mul_le he1).mpr (mul_comm (c * m) e.fst ▸ hcm_e1)
      have he1_le_k : e.fst ≤ k := hes.trans (hs_val ▸ Nat.div_le_self k m)
      have hpe2_pos : 1 ≤ p * e.snd := Nat.mul_pos (by omega) he2_pos
      have hpe1_pos : 1 ≤ p * e.fst := Nat.mul_pos (by omega) he1
      have hpd_div_pe2 : (p * d) / (p * e.snd) = qd := by
        rw [← hqd_eq, ← mul_assoc, Nat.mul_div_right _ hpe2_pos]
      change (meshulamSet (p * d) k).fold min (p * d) (meshulamVal (p * d) k) ≤ (qd * A) * B
      -- If `p * e₂ ≤ k`, the candidate `(p * e₂, p * d)` wins outright.
      by_cases hpe2 : p * e.snd ≤ k
      · have hmem5 := mem_meshulamSet_of_dvd hpd_pos hpe2_pos hpe2 hk_lt.le
          (mul_dvd_mul_left p he2d) (dvd_refl _)
        refine (fold_min_le_of_mem _ _ _ hmem5).trans ?_
        have hkdiv1 : 1 ≤ k / (p * e.snd) := Nat.div_pos hpe2 hpe2_pos
        simp only [meshulamVal, Nat.div_self hpd_pos, hpd_div_pe2, one_mul]
        calc qd + 1 - k / (p * e.snd) ≤ qd * 1 := by omega
          _ ≤ qd * (A * B) := Nat.mul_le_mul_left qd (Nat.mul_pos hA1 hB1)
          _ = (qd * A) * B := by ring
      · -- Otherwise `k < p * e₂`; compare the four lifted candidates
        -- `(e₁, e₂)`, `(e₁, p * e₁)`, `(e₂, p * e₂)`, `(p * e₁, p * e₂)`.
        push Not at hpe2
        set F_lhs := (meshulamSet (p * d) k).fold min (p * d) (meshulamVal (p * d) k)
        have hW3 : e.snd ≤ k → p + 1 - k / e.snd ≤ A * B → F_lhs ≤ (qd * A) * B :=
          fun he2k hfac => by
          have hmem3 := mem_meshulamSet_of_dvd hpd_pos he2_pos he2k hpe2.le
            (dvd_mul_left e.snd p) (mul_dvd_mul_left p he2d)
          refine (fold_min_le_of_mem _ _ _ hmem3).trans ?_
          simp only [meshulamVal, hpd_div_pe2, Nat.mul_div_left p he2_pos]
          calc qd * (p + 1 - k / e.snd) ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
            _ = (qd * A) * B := by ring
        have hW4 : p * e.fst ≤ k → Q + 1 - k / (p * e.fst) ≤ A * B → F_lhs ≤ (qd * A) * B :=
          fun hpe1k hfac => by
            have hmem4 := mem_meshulamSet_of_dvd hpd_pos hpe1_pos hpe1k hpe2.le
              (mul_dvd_mul_left p he12) (mul_dvd_mul_left p he2d)
            refine (fold_min_le_of_mem _ _ _ hmem4).trans ?_
            have hdiv2 : (p * e.snd) / (p * e.fst) = Q := by
              rw [← hQ_eq, ← mul_assoc, Nat.mul_div_right _ hpe1_pos]
            simp only [meshulamVal, hpd_div_pe2, hdiv2]
            calc qd * (Q + 1 - k / (p * e.fst)) ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
              _ = (qd * A) * B := by ring
        have hW2 : k ≤ p * e.fst → Q * (p + 1 - t) ≤ A * B → F_lhs ≤ (qd * A) * B :=
          fun hk_pe1 hfac => by
            have hmem2 := mem_meshulamSet_of_dvd hpd_pos he1 he1_le_k hk_pe1
              (dvd_mul_left e.fst p) (mul_dvd_mul_left p (dvd_trans he12 he2d))
            refine (fold_min_le_of_mem _ _ _ hmem2).trans ?_
            have hdiv1 : (p * d) / (p * e.fst) = qd * Q := by
              have heq_pd : p * d = (p * e.fst) * (qd * Q) := by
                rw [← hqd_eq, ← hQ_eq]
                ring
              rw [heq_pd, Nat.mul_div_right _ hpe1_pos]
            simp only [meshulamVal, hdiv1, Nat.mul_div_left p he1]
            calc (qd * Q) * (p + 1 - t) = qd * (Q * (p + 1 - t)) := by ring
              _ ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
              _ = (qd * A) * B := by ring
        have hW1 : k ≤ e.snd → p * (Q + 1 - t) ≤ A * B → F_lhs ≤ (qd * A) * B :=
          fun hk_e2 hfac => by
            have hmem1 := mem_meshulamSet_of_dvd hpd_pos he1 he1_le_k hk_e2 he12
              (dvd_trans he2d (dvd_mul_left d p))
            refine (fold_min_le_of_mem _ _ _ hmem1).trans ?_
            have hdiv1 : (p * d) / e.snd = qd * p := by
              have heq_pd : p * d = e.snd * (qd * p) := by
                rw [← hqd_eq]
                ring
              rw [heq_pd, Nat.mul_div_right _ he2_pos]
            simp only [meshulamVal, hdiv1]
            calc (qd * p) * (Q + 1 - t) = qd * (p * (Q + 1 - t)) := by ring
              _ ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
              _ = (qd * A) * B := by ring
        clear_value F_lhs
        have hA_id : A + c = Q + 1 := Nat.sub_add_cancel (hcQ.trans (Nat.le_succ Q))
        have hB_id : B + m = p + 1 := Nat.sub_add_cancel (hmp.trans (Nat.le_succ p))
        have hW3_win : e.snd ≤ k → p + 1 ≤ B * (Q + 1) → p + 1 - k / e.snd ≤ A * B :=
          fun he2k hBQ => meshulam_win_bound hA_id hB_id hA1 hBQ he2_pos he2k hQ_eq hcm_e1
        have hW4_win : p * e.fst ≤ k → Q + 1 ≤ A * (p + 1) → Q + 1 - k / (p * e.fst) ≤ A * B :=
          fun hpe1k hAp => mul_comm B A ▸
            meshulam_win_bound hB_id hA_id hB1 hAp hpe1_pos hpe1k (mul_comm e.fst p)
              (mul_comm c m ▸ hcm_e1)
        clear_value qd Q c A B t
        by_cases he2k : e.snd ≤ k
        · by_cases hpe1k : p * e.fst ≤ k
          · rcases le_total p Q with hpQ | hQp
            · exact hW3 he2k (hW3_win he2k
                ((by omega : p + 1 ≤ Q + 1).trans (Nat.le_mul_of_pos_left _ hB1)))
            · exact hW4 hpe1k (hW4_win hpe1k
                ((by omega : Q + 1 ≤ p + 1).trans (Nat.le_mul_of_pos_left _ hA1)))
          · push Not at hpe1k
            by_cases hBQ : p + 1 ≤ B * (Q + 1)
            · exact hW3 he2k (hW3_win he2k hBQ)
            · exact hW2 hpe1k.le (meshulam_quad_step hA_id hB_id hc1
                (meshulam_mul_compl_ge hB_id hQ1 hBQ) hcm_le_t)
        · push Not at he2k
          by_cases hpe1k : p * e.fst ≤ k
          · by_cases hAp : Q + 1 ≤ A * (p + 1)
            · exact hW4 hpe1k (hW4_win hpe1k hAp)
            · exact hW1 he2k.le (mul_comm B A ▸ meshulam_quad_step hB_id hA_id hm1
                (meshulam_mul_compl_ge hA_id (by omega) hAp) (mul_comm c m ▸ hcm_le_t))
          · push Not at hpe1k
            by_cases hpcQ : Q + 1 ≤ c * (p + 1)
            · exact hW1 he2k.le (mul_comm B A ▸ meshulam_quad_step hB_id hA_id hm1 hpcQ
                (mul_comm c m ▸ hcm_le_t))
            · have hmQ : p + 1 ≤ m * (Q + 1) :=
                calc p + 1 ≤ c * (p + 1) := Nat.le_mul_of_pos_left _ hc1
                  _ ≤ Q + 1 := by omega
                  _ ≤ m * (Q + 1) := Nat.le_mul_of_pos_left _ hm1
              exact hW2 hpe1k.le (meshulam_quad_step hA_id hB_id hc1 hmQ hcm_le_t)

end InductiveStep

section PrimeStepMinimizerAndPeeling

/-- Every `meshulamBound n k` (`1 ≤ k < n`) is attained by a prime-ratio divisor pair
`(d₁, p * d₁)` with `p` prime, `1 ≤ d₁ ≤ k < p * d₁`, and `p * d₁ ∣ n`. -/
theorem exists_prime_step_minimizer {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (d₁ p : ℕ), p.Prime ∧ 1 ≤ d₁ ∧ d₁ ≤ k ∧ k < p * d₁ ∧ p * d₁ ∣ n ∧
      meshulamBound n k = (n / (p * d₁)) * (p + 1 - k / d₁) := by
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := meshulamBound_attained_in_set hk1 hkn
  -- First find an optimal divisor pair with strict upper inequality `k < d.snd`.
  let S_strict : Finset (ℕ × ℕ) :=
    (meshulamSet n k).filter fun d => k < d.snd ∧ meshulamVal n k d = meshulamBound n k
  have hS_nonempty : S_strict.Nonempty := by
    rcases Finset.mem_filter.mp hd₀_mem with ⟨_, _, _, hkd02, _, hd02n⟩
    rcases eq_or_lt_of_le hkd02 with hkd_eq | hkd_lt
    · have hk_dvd_n : k ∣ n := hkd_eq ▸ hd02n
      let q := n / k
      have hkq : k * q = n := Nat.mul_div_cancel' hk_dvd_n
      have hq2 : 2 ≤ q := by rcases q with _ | _ | q' <;> omega
      let p₀ := q.minFac
      have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
      obtain ⟨r, hr⟩ := Nat.minFac_dvd q
      have hn_eq : n = (p₀ * k) * r := by
        rw [← hkq, hr]
        ring
      have hkp₀k : k < p₀ * k := lt_mul_of_one_lt_left hk1 hp₀.one_lt
      have hmem_new := mem_meshulamSet_of_dvd (by omega) hk1 le_rfl hkp₀k.le
        (dvd_mul_left k p₀) ⟨r, hn_eq⟩
      have hval_new : meshulamVal n k (k, p₀ * k) = meshulamBound n k := by
        have hdiv_pk : n / (p₀ * k) = r := by
          rw [hn_eq, Nat.mul_div_right _ (Nat.mul_pos hp₀.pos hk1)]
        have hdiv_k : n / k = p₀ * r := by rw [← hkq, Nat.mul_div_right _ hk1, hr]
        rw [meshulamBound_dvd hk1 hk_dvd_n]
        dsimp only [meshulamVal]
        rw [Nat.mul_div_left p₀ hk1, Nat.div_self hk1, Nat.add_sub_cancel, hdiv_pk, hdiv_k,
          mul_comm]
      exact ⟨(k, p₀ * k), Finset.mem_filter.mpr ⟨hmem_new, hkp₀k, hval_new⟩⟩
    · exact ⟨d₀, Finset.mem_filter.mpr ⟨hd₀_mem, hkd_lt, hd₀_eq.symm⟩⟩
  -- Pick a pair `d ∈ S_strict` minimizing the quotient `p = d.snd / d.fst`.
  obtain ⟨d, hd_S, hd_min⟩ := Finset.exists_min_image S_strict (fun x => x.snd / x.fst) hS_nonempty
  rcases Finset.mem_filter.mp hd_S with ⟨hd_mem, hkd2, hd_val⟩
  rcases Finset.mem_filter.mp hd_mem with ⟨_, hd1, hdk, _, hd12, hd2n⟩
  let p := d.snd / d.fst
  have hp_mul : p * d.fst = d.snd := mul_comm d.fst p ▸ Nat.mul_div_cancel' hd12
  have hp2 : 2 ≤ p := by
    have hlt : d.fst < p * d.fst := hp_mul.symm ▸ hdk.trans_lt hkd2
    rcases p with _ | _ | p' <;> omega
  -- If `p = a * b` were composite, splitting at `d' = a * d.fst` gives a smaller quotient.
  have hp_prime : p.Prime := by
    by_contra hnp
    let a := p.minFac
    have ha_prime : a.Prime := Nat.minFac_prime (by omega)
    have ha_dvd : a ∣ p := Nat.minFac_dvd p
    let b := p / a
    have hab : a * b = p := Nat.mul_div_cancel' ha_dvd
    have ha2 : 2 ≤ a := ha_prime.two_le
    have hb2 : 2 ≤ b := by
      rcases b with _ | _ | b'
      · omega
      · exact absurd ((by omega : a = p) ▸ ha_prime) hnp
      · omega
    let d' := a * d.fst
    have hd'_pos : 0 < d' := Nat.mul_pos ha_prime.pos hd1
    have hd2_eq : d.snd = d' * b := by
      dsimp only [d']
      rw [← hp_mul, ← hab]
      ring
    have hd'_dvd_d2 : d' ∣ d.snd := ⟨b, hd2_eq⟩
    have hcontra_min : ∀ x ∈ meshulamSet n k, k < x.snd →
        meshulamVal n k x ≤ meshulamVal n k d → x.snd / x.fst < p → False := by
      intro x hx_mem hkx hval_le hquot_lt
      have hval_eq : meshulamVal n k x = meshulamBound n k :=
        le_antisymm (hval_le.trans_eq hd_val)
          (meshulamBound_eq_fold hk1 hkn ▸ fold_min_le_of_mem _ _ _ hx_mem)
      have hmin_le : p ≤ x.snd / x.fst := hd_min x (Finset.mem_filter.mpr ⟨hx_mem, hkx, hval_eq⟩)
      omega
    by_cases hkd' : k < d'
    · have hmem' := mem_meshulamSet_of_dvd (by omega) hd1 hdk hkd'.le
        (dvd_mul_left d.fst a) (dvd_trans hd'_dvd_d2 hd2n)
      have hval_le : meshulamVal n k (d.fst, d') ≤ meshulamVal n k d := by
        dsimp only [meshulamVal]
        have hnd' : n / d' = (n / d.snd) * b := by
          have hn_eq : n = d' * ((n / d.snd) * b) := by
            calc n = d.snd * (n / d.snd) := (Nat.mul_div_cancel' hd2n).symm
              _ = (d' * b) * (n / d.snd) := by rw [← hd2_eq]
              _ = d' * ((n / d.snd) * b) := by ring
          conv_lhs => rw [hn_eq]
          exact Nat.mul_div_right _ hd'_pos
        rw [hnd', Nat.mul_div_left a hd1, mul_assoc]
        refine Nat.mul_le_mul_left (n / d.snd) ?_
        let qk := k / d.fst
        have hqk1 : 1 ≤ qk := Nat.div_pos hdk hd1
        have hqka : qk < a := Nat.div_lt_of_lt_mul (mul_comm d.fst a ▸ hkd')
        have hap : a ≤ p := Nat.le_of_dvd (by omega) ha_dvd
        refine Int.ofNat_le.mp ?_
        rw [Nat.cast_mul, Int.ofNat_sub (by omega : qk ≤ a + 1),
          Int.ofNat_sub (by omega : qk ≤ p + 1)]
        push_cast
        have hab_z : (a : ℤ) * b = p := by exact_mod_cast hab
        have hnn : (0 : ℤ) ≤ ((b : ℤ) - 1) * ((qk : ℤ) - 1) := mul_nonneg (by omega) (by omega)
        nlinarith only [hab_z, hnn]
      exact hcontra_min (d.fst, d') hmem' hkd' hval_le (by
        dsimp only
        rw [Nat.mul_div_left a hd1]
        exact hab ▸ lt_mul_of_one_lt_right ha_prime.pos (by omega : 1 < b))
    · push Not at hkd'
      have hmem' := mem_meshulamSet_of_dvd (by omega) hd'_pos hkd' hkd2.le hd'_dvd_d2 hd2n
      have hd2_d' : d.snd / d' = b := by rw [hd2_eq, Nat.mul_div_right _ hd'_pos]
      have hval_le : meshulamVal n k (d', d.snd) ≤ meshulamVal n k d := by
        dsimp only [meshulamVal]
        rw [hd2_d']
        refine Nat.mul_le_mul_left (n / d.snd) ?_
        let qk := k / d.fst
        let q' := k / d'
        have hq'_eq : q' = qk / a := by
          dsimp only [q', qk, d']
          rw [Nat.div_div_eq_div_mul, mul_comm d.fst a]
        let ρ := qk % a
        have hdiv_qk : a * q' + ρ = qk := hq'_eq ▸ Nat.div_add_mod qk a
        have hρ_lt : ρ < a := Nat.mod_lt qk ha_prime.pos
        have hq'_lt_b : q' < b := Nat.div_lt_of_lt_mul (hd2_eq ▸ hkd2)
        have hqk_lt_p : qk < p := Nat.div_lt_of_lt_mul (mul_comm d.fst p ▸ hp_mul ▸ hkd2)
        refine Int.ofNat_le.mp ?_
        rw [Int.ofNat_sub (by omega : q' ≤ b + 1), Int.ofNat_sub (by omega : qk ≤ p + 1)]
        push_cast
        have hab_z : (a : ℤ) * b = p := by exact_mod_cast hab
        have hdiv_z : (a : ℤ) * q' + ρ = qk := by exact_mod_cast hdiv_qk
        have hprod : ((a : ℤ) - 1) * 1 ≤ ((a : ℤ) - 1) * ((b : ℤ) - q') :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        nlinarith only [hab_z, hdiv_z, hprod, (by omega : (ρ : ℤ) ≤ (a : ℤ) - 1)]
      exact hcontra_min (d', d.snd) hmem' hkd2 hval_le (by
        dsimp only
        rw [hd2_d']
        exact hab ▸ lt_mul_of_one_lt_left (by omega : 0 < b) ha_prime.one_lt)
  refine ⟨d.fst, p, hp_prime, hd1, hdk, hp_mul.symm ▸ hkd2, hp_mul.symm ▸ hd2n,
    hd_val.symm.trans ?_⟩
  dsimp only [meshulamVal]
  rw [← hp_mul, Nat.mul_div_left p hd1]

private theorem peel_dvd_prod {r : ℕ} (ms : Fin r → ℕ) {m : ℕ}
    (hm_pos : 0 < m) (hdvd : m ∣ ∏ t : Fin r, ms t) :
    ∃ ds : Fin r → ℕ, (∀ t, 1 ≤ ds t ∧ ds t ∣ ms t) ∧ ∏ t : Fin r, ds t = m := by
  induction r generalizing m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hdvd
    exact ⟨Fin.elim0, fun t => Fin.elim0 t, by rw [Finset.univ_eq_empty, Finset.prod_empty, hm1]⟩
  | succ r ih =>
    rw [Fin.prod_univ_succ] at hdvd
    let g := Nat.gcd m (ms 0)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (ms 0) hm_pos
    have hg_m : g ∣ m := Nat.gcd_dvd_left m (ms 0)
    have hg_ms0 : g ∣ ms 0 := Nat.gcd_dvd_right m (ms 0)
    let m' := m / g
    have hgm' : g * m' = m := Nat.mul_div_cancel' hg_m
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | hp0
      · exfalso
        change m' = 0 at h0
        rw [h0, mul_zero] at hgm'
        omega
      · exact hp0
    have hcop : Nat.Coprime m' (ms 0 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hm'_dvd : m' ∣ ∏ i : Fin r, ms i.succ := by
      obtain ⟨c, hc⟩ := hdvd
      have hms0_eq : g * (ms 0 / g) = ms 0 := Nat.mul_div_cancel' hg_ms0
      have hmul_eq : g * ((ms 0 / g) * ∏ i : Fin r, ms i.succ) = g * (m' * c) := by
        calc g * ((ms 0 / g) * ∏ i : Fin r, ms i.succ)
            = (g * (ms 0 / g)) * ∏ i : Fin r, ms i.succ := by ring
          _ = ms 0 * ∏ i : Fin r, ms i.succ := by rw [hms0_eq]
          _ = m * c := hc
          _ = (g * m') * c := by rw [hgm']
          _ = g * (m' * c) := by ring
      have hdvd_prod : m' ∣ (ms 0 / g) * ∏ i : Fin r, ms i.succ :=
        ⟨c, Nat.mul_left_cancel hg_pos hmul_eq⟩
      exact hcop.dvd_of_dvd_mul_left hdvd_prod
    obtain ⟨ds', hds', hprod'⟩ := ih (fun i => ms i.succ) hm'_pos hm'_dvd
    refine ⟨Fin.cons g ds', fun t => Fin.cases ⟨hg_pos, hg_ms0⟩ hds' t, ?_⟩
    rw [Fin.prod_univ_succ]
    simp [hprod', hgm']

/-- Given a prime `p` and `d₁ ≥ 1` with `p * d₁ ∣ ∏ t, ns t`, factor `d₁ = ∏ t, ds t` into
coordinatewise divisors `ds t ∣ ns t` such that some coordinate `t₀` absorbs the extra factor `p`
(`p * ds t₀ ∣ ns t₀`). -/
theorem peel_prime_step_prod {r : ℕ} (ns : Fin r → ℕ)
    {p d₁ : ℕ} (hp : p.Prime) (hd₁ : 1 ≤ d₁) (hdvd : p * d₁ ∣ ∏ t : Fin r, ns t) :
    ∃ (t₀ : Fin r) (ds : Fin r → ℕ),
      (∀ t, 1 ≤ ds t ∧ ds t ∣ ns t) ∧ (∏ t : Fin r, ds t = d₁) ∧ p * ds t₀ ∣ ns t₀ := by
  induction r generalizing d₁ with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
    have h1 : p * d₁ ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    have hp2 := hp.two_le
    nlinarith
  | succ r ih =>
    rw [Fin.prod_univ_succ] at hdvd
    let g₂ := Nat.gcd (p * d₁) (ns 0)
    let g₁ := Nat.gcd d₁ (ns 0)
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left (ns 0) hd₁
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left (ns 0) (Nat.mul_pos hp.pos hd₁)
    have hg₁_dvd_d₁ : g₁ ∣ d₁ := Nat.gcd_dvd_left d₁ (ns 0)
    have hg₁_dvd_ns0 : g₁ ∣ ns 0 := Nat.gcd_dvd_right d₁ (ns 0)
    have hg₁_dvd_g₂ : g₁ ∣ g₂ :=
      Nat.dvd_gcd (dvd_trans hg₁_dvd_d₁ (dvd_mul_left d₁ p)) hg₁_dvd_ns0
    have hg₂_dvd_pg₁ : g₂ ∣ p * g₁ := by
      have h3 := Nat.dvd_gcd (Nat.gcd_dvd_left (p * d₁) (ns 0))
        (dvd_trans (Nat.gcd_dvd_right (p * d₁) (ns 0)) (dvd_mul_left (ns 0) p))
      rwa [Nat.gcd_mul_left] at h3
    -- The quotient `g₂ / g₁` divides the prime `p`, so either `g₂ = g₁` or `g₂ = p * g₁`.
    have hq_dvd_p : g₂ / g₁ ∣ p := by
      obtain ⟨c, hc⟩ := hg₂_dvd_pg₁
      refine ⟨c, Nat.mul_left_cancel hg₁_pos ?_⟩
      calc g₁ * p = p * g₁ := mul_comm g₁ p
        _ = g₂ * c := hc
        _ = g₁ * (g₂ / g₁ * c) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hg₁_dvd_g₂]
            ring
    have htail_dvd₂ : (p * d₁) / g₂ ∣ ∏ i : Fin r, ns i.succ := by
      obtain ⟨c, hc⟩ := hdvd
      have hmul_eq : g₂ * ((ns 0 / g₂) * ∏ i : Fin r, ns i.succ) =
          g₂ * (((p * d₁) / g₂) * c) := by
        calc g₂ * ((ns 0 / g₂) * ∏ i : Fin r, ns i.succ)
            = ns 0 * ∏ i : Fin r, ns i.succ := by
                rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right (p * d₁) (ns 0))]
          _ = (p * d₁) * c := hc
          _ = g₂ * (((p * d₁) / g₂) * c) := by
                conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left (p * d₁) (ns 0))]
                ring
      exact (Nat.coprime_div_gcd_div_gcd hg₂_pos).dvd_of_dvd_mul_left
        ⟨c, Nat.mul_left_cancel hg₂_pos hmul_eq⟩
    let d₁' := d₁ / g₁
    have hd₁'_eq : g₁ * d₁' = d₁ := Nat.mul_div_cancel' hg₁_dvd_d₁
    have hd₁'_pos : 1 ≤ d₁' := Nat.pos_of_ne_zero fun h0 => by
      change d₁' = 0 at h0
      rw [h0, mul_zero] at hd₁'_eq
      omega
    rcases hp.eq_one_or_self_of_dvd (g₂ / g₁) hq_dvd_p with hq1 | hqp
    · -- Case `g₂ = g₁`: coordinate `0` cannot absorb `p`, so recurse on the tail coordinates.
      have hg₂_eq : g₂ = g₁ := by
        have h1 := Nat.mul_div_cancel' hg₁_dvd_g₂
        rw [hq1, mul_one] at h1
        exact h1.symm
      have hdiv_eq : (p * d₁) / g₂ = p * d₁' := by
        have hpd_mul : p * d₁ = g₁ * (p * d₁') := by
          rw [← hd₁'_eq]
          ring
        rw [hg₂_eq, hpd_mul, Nat.mul_div_right _ hg₁_pos]
      obtain ⟨t₀', ds', hds', hprod', hpt₀'⟩ :=
        ih (fun i => ns i.succ) hd₁'_pos (hdiv_eq ▸ htail_dvd₂)
      refine ⟨t₀'.succ, Fin.cons g₁ ds', fun t => Fin.cases ⟨hg₁_pos, hg₁_dvd_ns0⟩ hds' t,
        ?_, by simpa only [Fin.cons_succ] using hpt₀'⟩
      rw [Fin.prod_univ_succ]
      simp [hprod', hd₁'_eq]
    · -- Case `g₂ = p * g₁`: coordinate `0` absorbs `p`, and `peel_dvd_prod` splits the rest.
      have hg₂_eq : g₂ = p * g₁ := by
        have h1 := Nat.mul_div_cancel' hg₁_dvd_g₂
        rw [hqp, mul_comm] at h1
        exact h1.symm
      have hdiv_eq : (p * d₁) / g₂ = d₁' := by
        have hpd_mul : p * d₁ = (p * g₁) * d₁' := by
          rw [← hd₁'_eq]
          ring
        rw [hg₂_eq, hpd_mul, Nat.mul_div_right _ (Nat.mul_pos hp.pos hg₁_pos)]
      obtain ⟨ds', hds', hprod'⟩ :=
        peel_dvd_prod (fun i => ns i.succ) hd₁'_pos (hdiv_eq ▸ htail_dvd₂)
      refine ⟨0, Fin.cons g₁ ds', fun t => Fin.cases ⟨hg₁_pos, hg₁_dvd_ns0⟩ hds' t, ?_, ?_⟩
      · rw [Fin.prod_univ_succ]
        simp [hprod', hd₁'_eq]
      · simp only [Fin.cons_zero, ← hg₂_eq]
        exact Nat.gcd_dvd_right (p * d₁) (ns 0)

end PrimeStepMinimizerAndPeeling

end Matrix
