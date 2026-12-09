/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Zagier's Involution, Fermat–Euler Two-Squares, and Hermite's `SL_3(ℤ)` Classification

Strictly computable (`0 noncomputable`), zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of:

1. **D. Zagier's one-sentence involution (1990)** on positive integer triples `(x, y, z)` solving
   `x^2 + 4 y z = p` for primes `p ≡ 1 (mod 4)`, yielding `x^2 + (2 y)^2 = p`.
2. **Fermat–Euler two-squares classification (`iff`)**: `n` is a sum of two natural-number squares
   iff every prime `p ≡ 3 (mod 4)` has even multiplicity in `n.primeFactorsList`.
3. **C. Hermite's `SL_3(ℤ)` unimodular positive-definite classification (1850)**: every
   positive-definite symmetric `3 × 3` integer matrix `M` with `M.det = 1` is `SL_3(ℤ)`-congruent
   to `1`.

## Main definitions

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.ZagierTriple`, `zagierFinset`, `zagierInv`,
  `IsIntPosDefSymm`.

## Main results

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.zagier_involution_and_prime_two_squares`,
  `fermat_euler_two_squares_iff`, `hermite_unimodular_posDef_three`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.RamanujanSumsAndThreeSquares

open scoped BigOperators

/-- Positive integer triple `(x, y, z)` for D. Zagier's (1990) involution on `x^2 + 4 y z = p`. -/
@[ext]
structure ZagierTriple where
  /-- Odd-square coordinate `x`. -/
  x : ℕ
  /-- First factor `y` in `4 y z`. -/
  y : ℕ
  /-- Second factor `z` in `4 y z`. -/
  z : ℕ
  deriving DecidableEq

/-- Finite set of positive integer triples `(x, y, z)` solving `x^2 + 4 y z = p`. -/
@[expose] def zagierFinset (p : ℕ) : Finset ZagierTriple :=
  ((Finset.Icc 1 p).biUnion fun a =>
    (Finset.Icc 1 p).biUnion fun b =>
      (Finset.Icc 1 p).image fun c => ({ x := a, y := b, z := c } : ZagierTriple)).filter
    (fun t => t.x ^ 2 + 4 * t.y * t.z = p)

/-- **Zagier's computable one-sentence involution (1990)** on `{(x, y, z) | x^2 + 4 y z = p}`. -/
@[expose] def zagierInv (t : ZagierTriple) : ZagierTriple :=
  if t.x + t.z < t.y then ⟨t.x + 2 * t.z, t.z, t.y - t.x - t.z⟩
  else if t.x < 2 * t.y then ⟨2 * t.y - t.x, t.y, t.x + t.z - t.y⟩
  else ⟨t.x - 2 * t.y, t.x + t.z - t.y, t.y⟩

/-- Parity lemma for finite involutions: for any involution `f` on a finite set `S`,
`S.card` and `(S.filter fun t => f t = t).card` have the same parity. -/
private theorem card_mod_two_eq_card_fixed_of_involution {α : Type} [DecidableEq α]
    (S : Finset α) (f : α → α) (hmem : ∀ t ∈ S, f t ∈ S) (hinv : ∀ t ∈ S, f (f t) = t) :
    S.card % 2 = (S.filter fun t => f t = t).card % 2 := by
  suffices h : ∀ k : ℕ, ∀ T : Finset α, T.card = k → (∀ t ∈ T, f t ∈ T) →
      (∀ t ∈ T, f (f t) = t) → T.card % 2 = (T.filter fun t => f t = t).card % 2 from
    h S.card S rfl hmem hinv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hcard hTmem hTinv
    by_cases hall : ∀ t ∈ T, f t = t
    · rw [Finset.filter_true_of_mem hall]
    · push Not at hall
      obtain ⟨a, haT, hfa_ne⟩ := hall
      have hfaT : f a ∈ T := hTmem a haT
      let T' := (T.erase a).erase (f a)
      have hT'_card : T'.card + 2 = T.card := by
        have h1 : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one haT
        have h2 : T'.card + 1 = (T.erase a).card :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hfa_ne, hfaT⟩)
        omega
      have hT'_mem : ∀ t ∈ T', f t ∈ T' := fun t ht => by
        rcases Finset.mem_erase.mp ht with ⟨ht_fa, ht1⟩
        rcases Finset.mem_erase.mp ht1 with ⟨ht_a, htT⟩
        refine Finset.mem_erase.mpr ⟨fun h => ht_a (by
          have := congrArg f h; rw [hTinv t htT, hTinv a haT] at this; exact this),
          Finset.mem_erase.mpr ⟨fun h => ht_fa (by
            have := congrArg f h; rw [hTinv t htT] at this; exact this), hTmem t htT⟩⟩
      have hT'_inv : ∀ t ∈ T', f (f t) = t := fun t ht =>
        hTinv t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
      have hfix_eq : T.filter (fun t => f t = t) = T'.filter (fun t => f t = t) := by
        ext t; simp only [Finset.mem_filter, T', Finset.mem_erase]
        refine ⟨fun ⟨htT, hft⟩ => ⟨⟨fun h => hfa_ne (by
            have h1 := h ▸ hft; rw [hTinv a haT] at h1; exact h1.symm),
          fun h => hfa_ne (by rw [← h, hft]), htT⟩, hft⟩, fun ⟨⟨_, _, htT⟩, hft⟩ => ⟨htT, hft⟩⟩
      have hih := ih T'.card (by omega) T' rfl hT'_mem hT'_inv
      rw [hfix_eq, ← hT'_card]; omega

private theorem mem_zagierFinset_iff {p : ℕ} (t : ZagierTriple) :
    t ∈ zagierFinset p ↔ 1 ≤ t.x ∧ 1 ≤ t.y ∧ 1 ≤ t.z ∧ t.x ^ 2 + 4 * t.y * t.z = p := by
  unfold zagierFinset
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨a, ⟨ha1, _⟩, b, ⟨hb1, _⟩, c, ⟨hc1, _⟩, rfl⟩, heq⟩
    exact ⟨ha1, hb1, hc1, heq⟩
  · rintro ⟨hx1, hy1, hz1, heq⟩
    exact ⟨⟨t.x, ⟨hx1, by nlinarith⟩, t.y, ⟨hy1, by nlinarith⟩, t.z, ⟨hz1, by nlinarith⟩,
      by cases t; rfl⟩, heq⟩

private theorem zagier_no_boundary {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {t : ZagierTriple} (ht : t ∈ zagierFinset p) :
    t.x + t.z ≠ t.y ∧ t.x ≠ 2 * t.y := by
  obtain ⟨_, _, _, heq⟩ := (mem_zagierFinset_iff t).mp ht
  constructor
  · intro h
    have hsq : p = (t.y + t.z) ^ 2 := by
      have hx : t.x = t.y - t.z := by omega
      have hle : t.z ≤ t.y := by omega
      zify [hle] at heq hx ⊢
      linear_combination -heq + (t.x + (t.y - t.z)) * hx
    exact hp.not_isSquare ⟨t.y + t.z, by rw [← sq]; exact hsq⟩
  · intro h
    rw [h] at heq
    have hp4' : p = 4 * (t.y * t.y + t.y * t.z) := by nlinarith
    omega

private theorem zagierInv_mem_and_invol {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {t : ZagierTriple} (ht : t ∈ zagierFinset p) :
    zagierInv t ∈ zagierFinset p ∧ zagierInv (zagierInv t) = t := by
  obtain ⟨hx1, hy1, hz1, heq⟩ := (mem_zagierFinset_iff t).mp ht
  obtain ⟨hne1, hne2⟩ := zagier_no_boundary hp hp4 ht
  by_cases h1 : t.x + t.z < t.y
  · have hstep : zagierInv t = ⟨t.x + 2 * t.z, t.z, t.y - t.x - t.z⟩ := by
      unfold zagierInv; simp only [h1, ↓reduceIte]
    rw [hstep]
    refine ⟨(mem_zagierFinset_iff _).mpr (by
      dsimp only; refine ⟨by omega, hz1, by omega, ?_⟩
      rw [Nat.sub_sub]; have hle : t.x + t.z ≤ t.y := by omega
      zify [hle] at heq ⊢; linear_combination heq), ?_⟩
    unfold zagierInv
    have hn1 : ¬ (t.x + 2 * t.z + (t.y - t.x - t.z) < t.z) := by omega
    have hn2 : ¬ (t.x + 2 * t.z < 2 * t.z) := by omega
    simp only [hn1, hn2, ↓reduceIte]; ext <;> dsimp only <;> omega
  · by_cases h2 : t.x < 2 * t.y
    · have hstep : zagierInv t = ⟨2 * t.y - t.x, t.y, t.x + t.z - t.y⟩ := by
        unfold zagierInv; simp only [h1, h2, ↓reduceIte]
      rw [hstep]
      refine ⟨(mem_zagierFinset_iff _).mpr (by
        dsimp only; refine ⟨by omega, hy1, by omega, ?_⟩
        have hle1 : t.x ≤ 2 * t.y := by omega
        have hle2 : t.y ≤ t.x + t.z := by omega
        zify [hle1, hle2] at heq ⊢; linear_combination heq), ?_⟩
      unfold zagierInv
      have hn1 : ¬ ((2 * t.y - t.x) + (t.x + t.z - t.y) < t.y) := by omega
      have hy2 : 2 * t.y - t.x < 2 * t.y := by omega
      simp only [hn1, hy2, ↓reduceIte]; ext <;> dsimp only <;> omega
    · have hstep : zagierInv t = ⟨t.x - 2 * t.y, t.x + t.z - t.y, t.y⟩ := by
        unfold zagierInv; simp only [h1, h2, ↓reduceIte]
      rw [hstep]
      refine ⟨(mem_zagierFinset_iff _).mpr (by
        dsimp only; refine ⟨by omega, by omega, hy1, ?_⟩
        have hle1 : 2 * t.y ≤ t.x := by omega
        have hle2 : t.y ≤ t.x + t.z := by omega
        zify [hle1, hle2] at heq ⊢; linear_combination heq), ?_⟩
      unfold zagierInv
      have hy1' : (t.x - 2 * t.y) + t.y < t.x + t.z - t.y := by omega
      simp only [hy1', ↓reduceIte]; ext <;> dsimp only <;> omega

private theorem zagierInv_fixed_eq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (zagierFinset p).filter (fun t => zagierInv t = t) = {⟨1, 1, (p - 1) / 4⟩} := by
  have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hft⟩
    obtain ⟨hx1, hy1, hz1, heq⟩ := (mem_zagierFinset_iff t).mp ht
    unfold zagierInv at hft
    split_ifs at hft with h1 h2
    · have := congrArg ZagierTriple.x hft; dsimp only at this; omega
    · have hxe := congrArg ZagierTriple.x hft; dsimp only at hxe
      have hxy : t.x = t.y := by omega
      rw [hxy] at heq
      have hfac : t.y * (t.y + 4 * t.z) = p := by nlinarith
      rcases hp.eq_one_or_self_of_dvd t.y ⟨t.y + 4 * t.z, hfac.symm⟩ with hy1' | hyp
      · rw [hy1'] at heq
        have h1sq : (1 : ℕ) ^ 2 = 1 := rfl
        ext <;> dsimp only <;> omega
      · nlinarith
    · have := congrArg ZagierTriple.x hft; dsimp only at this; omega
  · rintro rfl
    refine ⟨(mem_zagierFinset_iff _).mpr ⟨le_rfl, le_rfl, by dsimp only; omega, by
      dsimp only; have h1 : (1 : ℕ) ^ 2 = 1 := rfl; omega⟩, ?_⟩
    unfold zagierInv
    have hn1 : ¬ (1 + (p - 1) / 4 < 1) := by omega
    have hy2 : 1 < 2 * 1 := by decide
    simp only [hn1, hy2, ↓reduceIte]
    ext
    · dsimp only
    · rfl
    · dsimp only; omega

/-- **D. Zagier's one-sentence involution (1990):** for every prime `p ≡ 1 (mod 4)`, `zagierInv`
maps `zagierFinset p` into itself, is involutive, has the unique fixed point
`⟨1, 1, (p - 1) / 4⟩`, implies `Odd (zagierFinset p).card`, and yields `x^2 + (2 * y)^2 = p`. -/
theorem zagier_involution_and_prime_two_squares {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∀ t ∈ zagierFinset p, zagierInv t ∈ zagierFinset p ∧ zagierInv (zagierInv t) = t) ∧
      (zagierFinset p).filter (fun t => zagierInv t = t) = {⟨1, 1, (p - 1) / 4⟩} ∧
      Odd (zagierFinset p).card ∧
      ∃ x y : ℕ, x ^ 2 + (2 * y) ^ 2 = p := by
  have hinv_props : ∀ t ∈ zagierFinset p,
      zagierInv t ∈ zagierFinset p ∧ zagierInv (zagierInv t) = t :=
    fun _ ht => zagierInv_mem_and_invol hp hp4 ht
  have hfix := zagierInv_fixed_eq hp hp4
  have hodd_card : Odd (zagierFinset p).card := by
    have hpar := card_mod_two_eq_card_fixed_of_involution (zagierFinset p) zagierInv
      (fun t ht => (hinv_props t ht).left) (fun t ht => (hinv_props t ht).right)
    rw [hfix, Finset.card_singleton] at hpar
    exact Nat.odd_iff.mpr hpar
  let swap : ZagierTriple → ZagierTriple := fun t => ⟨t.x, t.z, t.y⟩
  have hswap_par := card_mod_two_eq_card_fixed_of_involution (zagierFinset p) swap
    (fun t ht => by
      obtain ⟨hx1, hy1, hz1, heq⟩ := (mem_zagierFinset_iff t).mp ht
      exact (mem_zagierFinset_iff _).mpr ⟨hx1, hz1, hy1, by linarith⟩)
    (fun t _ => by cases t; rfl)
  have hfix_pos : 0 < ((zagierFinset p).filter fun t => swap t = t).card := by
    have h1 := Nat.odd_iff.mp hodd_card; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hfix_pos
  rcases Finset.mem_filter.mp ht with ⟨ht_mem, ht_fix⟩
  have hyz : t.z = t.y := congrArg ZagierTriple.y ht_fix
  obtain ⟨_, _, _, heq⟩ := (mem_zagierFinset_iff t).mp ht_mem
  refine ⟨hinv_props, hfix, hodd_card, t.x, t.y, ?_⟩
  rw [hyz] at heq; nlinarith

/-- Brahmagupta–Fibonacci two-square multiplication identity on `ℕ`. -/
private theorem sum_two_sq_mul {a b c d : ℕ} :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c + b * d) ^ 2 + (Int.natAbs ((a : ℤ) * d - b * c)) ^ 2 := by
  zify; rw [sq_abs]; ring

/-- In `ZMod p` for a prime `p ≡ 3 (mod 4)`, `-1` is not a square. -/
private theorem not_isSquare_neg_one_zmod_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) : ¬ ∃ z : ZMod p, z ^ 2 = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro ⟨z, hz⟩
  have hz_ne : z ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hz
    exact zero_ne_one (show (0 : ZMod p) = 1 by linear_combination -hz)
  have hfermat : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have hp1 : p - 1 = 2 * (2 * k + 1) := by omega
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hp1, pow_mul, hz, hodd.neg_one_pow] at hfermat
  have h20 : (2 : ZMod p) = 0 := by linear_combination -hfermat
  have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  have hple2 : p ≤ 2 := Nat.le_of_dvd (by decide) hpdvd2
  omega

private theorem primeFactorsList_count_mul_prime_of_ne {p m q : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hqp : q ≠ p) : (p * m).primeFactorsList.count q = m.primeFactorsList.count q := by
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hm
  rw [hperm.count_eq, List.count_append, Nat.primeFactorsList_prime hp, List.count_singleton]
  simp [hqp.symm]

private theorem fermat_euler_two_squares_mp (n : ℕ) (h : ∃ x y : ℕ, x ^ 2 + y ^ 2 = n) :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.primeFactorsList.count p) := by
  obtain ⟨x, y, hxy⟩ := h
  induction n using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    intro p hp hp3
    by_cases hn0 : n = 0
    · subst hn0; simp
    by_cases hpn : p ∣ n
    · let _ : Fact p.Prime := ⟨hp⟩
      have hmod : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
        have hcast : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = (n : ZMod p) := congrArg Nat.cast hxy
        rw [(ZMod.natCast_eq_zero_iff n p).mpr hpn] at hcast
        simpa using hcast
      have hy0 : (y : ZMod p) = 0 := by
        by_contra hyne
        apply not_isSquare_neg_one_zmod_of_mod_four_eq_three hp hp3
        exact ⟨(x : ZMod p) / (y : ZMod p), by field_simp [hyne]; linear_combination hmod⟩
      have hx0 : (x : ZMod p) = 0 := by
        rw [hy0, zero_pow (by decide), add_zero] at hmod; exact sq_eq_zero_iff.mp hmod
      obtain ⟨x', rfl⟩ := (ZMod.natCast_eq_zero_iff x p).mp hx0
      obtain ⟨y', rfl⟩ := (ZMod.natCast_eq_zero_iff y p).mp hy0
      have hn_eq : n = p * p * (x' ^ 2 + y' ^ 2) := by rw [← hxy]; ring
      set m := x' ^ 2 + y' ^ 2
      have hm_pos : 0 < m := by
        by_contra hm0; have : m = 0 := by omega
        rw [this, mul_zero] at hn_eq; exact hn0 hn_eq
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpp : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨k, hk⟩ := ih m hm_lt x' y' rfl p hp hp3
      have hcnt : n.primeFactorsList.count p = m.primeFactorsList.count p + 2 := by
        rw [hn_eq, mul_assoc]
        have hperm := (Nat.perm_primeFactorsList_mul hp.ne_zero
          (mul_ne_zero hp.ne_zero hm_pos.ne')).trans
          (List.Perm.append_left _ (Nat.perm_primeFactorsList_mul hp.ne_zero hm_pos.ne'))
        rw [hperm.count_eq, List.count_append, List.count_append, Nat.primeFactorsList_prime hp]
        simp only [List.count_singleton_self]; omega
      exact ⟨k + 1, by omega⟩
    · rw [List.count_eq_zero.mpr fun hmem => hpn (Nat.dvd_of_mem_primeFactorsList hmem)]
      exact Even.zero

private theorem fermat_euler_two_squares_mpr (n : ℕ)
    (hev : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.primeFactorsList.count p)) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, 0, by ring⟩
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨1, 0, by ring⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := fun h0 => hn0 (by simp [h0])
      obtain ⟨x, y, hxy⟩ := ih m (by omega) fun q hq hq3 =>
        primeFactorsList_count_mul_prime_of_ne (q := q) Nat.prime_two hm0
          (fun h => by rw [h] at hq3; omega) ▸ hev q hq hq3
      refine ⟨x + y, Int.natAbs ((y : ℤ) - x), ?_⟩
      have h2s := sum_two_sq_mul (a := 1) (b := 1) (c := x) (d := y)
      have h2m : 2 * m = (1 ^ 2 + 1 ^ 2) * (x ^ 2 + y ^ 2) := by rw [hxy]; ring
      rw [h2m, h2s]; simp [one_mul]
    · have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      by_cases hp4 : p % 4 = 1
      · obtain ⟨m, rfl⟩ := hpn
        have hm0 : m ≠ 0 := fun h0 => hn0 (by simp [h0])
        have hm_lt : m < p * m := by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hm0]
        obtain ⟨c, d, hcd⟩ := ih m hm_lt fun q hq hq3 =>
          primeFactorsList_count_mul_prime_of_ne (q := q) hp hm0
            (fun h => by rw [h] at hq3; omega) ▸ hev q hq hq3
        obtain ⟨a, b, hab⟩ := (zagier_involution_and_prime_two_squares hp hp4).right.right.right
        exact ⟨a * c + 2 * b * d, Int.natAbs ((a : ℤ) * d - 2 * b * c), by
          have := sum_two_sq_mul (a := a) (b := 2 * b) (c := c) (d := d)
          rw [hab, hcd] at this; simpa [mul_assoc] using this.symm⟩
      · have hp3 : p % 4 = 3 := by omega
        have hcnt_pos : 0 < n.primeFactorsList.count p :=
          List.count_pos_iff.mpr ((Nat.mem_primeFactorsList hn0).mpr ⟨hp, hpn⟩)
        obtain ⟨k, hk⟩ := hev p hp hp3
        have hp2_dvd : p * p ∣ n := by
          rw [← sq]
          exact (hp.pow_dvd_iff_le_factorization hn0).mpr
            (by rw [← Nat.primeFactorsList_count_eq]; omega)
        obtain ⟨m, rfl⟩ := hp2_dvd
        have hm0 : m ≠ 0 := fun h0 => hn0 (by simp [h0])
        have hm_lt : m < p * p * m := by
          have hp2' : 2 ≤ p := hp.two_le
          have hpp : 4 ≤ p * p := by nlinarith
          nlinarith [Nat.pos_of_ne_zero hm0]
        obtain ⟨x, y, hxy⟩ := ih m hm_lt fun q hq hq3 => by
          have hperm :=
            (Nat.perm_primeFactorsList_mul (mul_ne_zero hp.ne_zero hp.ne_zero) hm0).trans
            (List.Perm.append_right _ (Nat.perm_primeFactorsList_mul hp.ne_zero hp.ne_zero))
          have htot := hev q hq hq3
          rw [hperm.count_eq, List.count_append, List.count_append,
            Nat.primeFactorsList_prime hp, List.count_singleton] at htot
          by_cases h : p = q
          · subst h; simp only [beq_self_eq_true, ↓reduceIte] at htot
            rcases htot with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
          · have hbeq : (p == q) = false := beq_eq_false_iff_ne.mpr h
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_add] at htot; exact htot
        exact ⟨p * x, p * y, by rw [← hxy]; ring⟩

/-- **Fermat–Euler complete two-square classification (`iff`):** a natural number `n` (including
`0`) is a sum of two natural-number squares iff every prime `p ≡ 3 (mod 4)` appears with even
multiplicity in `n.primeFactorsList`. -/
theorem fermat_euler_two_squares_iff (n : ℕ) :
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = n) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.primeFactorsList.count p) :=
  ⟨fermat_euler_two_squares_mp n, fermat_euler_two_squares_mpr n⟩

/-! ### Hermite's `SL_3(ℤ)` unimodular positive-definite classification (1850) -/

/-- Positive-definiteness of a symmetric integral matrix `M : Matrix (Fin k) (Fin k) ℤ`:
`∑ i j, M i j * v i * v j > 0` for every nonzero `v : Fin k → ℤ`. -/
@[expose] def IsIntPosDefSymm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Prop :=
  M.transpose = M ∧ ∀ v : Fin k → ℤ, v ≠ 0 → 0 < ∑ i : Fin k, ∑ j : Fin k, M i j * v i * v j

/-- Quadratic-form congruence identity `Q_{Uᵀ M U}(v) = Q_M(U v)`. -/
private theorem quadForm_congr {k : ℕ} (M U : Matrix (Fin k) (Fin k) ℤ) (v : Fin k → ℤ) :
    ∑ i : Fin k, ∑ j : Fin k, (U.transpose * M * U) i j * v i * v j =
      ∑ a : Fin k, ∑ b : Fin k,
        M a b * (∑ i : Fin k, U a i * v i) * (∑ j : Fin k, U b j * v j) := by
  have h1 : ∀ i j : Fin k, (U.transpose * M * U) i j * v i * v j =
      ∑ a : Fin k, ∑ b : Fin k, M a b * (U a i * v i) * (U b j * v j) := fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  trans ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin k, ∑ j : Fin k,
      M a b * (U a i * v i) * (U b j * v j)
  · calc ∑ i : Fin k, ∑ j : Fin k, ∑ a : Fin k, ∑ b : Fin k,
            M a b * (U a i * v i) * (U b j * v j)
        = ∑ i : Fin k, ∑ a : Fin k, ∑ j : Fin k, ∑ b : Fin k,
            M a b * (U a i * v i) * (U b j * v j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin k, ∑ i : Fin k, ∑ j : Fin k, ∑ b : Fin k,
            M a b * (U a i * v i) * (U b j * v j) :=
          Finset.sum_comm
      _ = ∑ a : Fin k, ∑ i : Fin k, ∑ b : Fin k, ∑ j : Fin k,
            M a b * (U a i * v i) * (U b j * v j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin k, ∑ j : Fin k,
            M a b * (U a i * v i) * (U b j * v j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Unimodular congruence preserves `IsIntPosDefSymm`. -/
private theorem isIntPosDefSymm_congr {k : ℕ} {M U : Matrix (Fin k) (Fin k) ℤ}
    (hpos : IsIntPosDefSymm M) (hU : U.det = 1) :
    IsIntPosDefSymm (U.transpose * M * U) := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hpos.left,
      Matrix.mul_assoc]
  · rw [quadForm_congr]
    apply hpos.right
    intro huv
    apply hv
    funext i
    have hmul : U.mulVec v = 0 := funext fun a => by
      simpa [Matrix.mulVec, dotProduct] using congrFun huv a
    have hadj := congrArg (U.adjugate.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hU, one_smul, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    exact congrFun hadj i

/-- Nearest integer rounding: for `m > 0` and any `x : ℤ`, `q := (2 * x + m) / (2 * m)` satisfies
`2 * |x - m * q| ≤ m`. -/
private theorem nearest_int_round {m : ℤ} (hm : 0 < m) (x : ℤ) :
    let q := (2 * x + m) / (2 * m);
    -m ≤ 2 * (x - m * q) ∧ 2 * (x - m * q) ≤ m := by
  dsimp only
  have h2m : 0 < 2 * m := by omega
  have hdiv := Int.mul_ediv_add_emod (2 * x + m) (2 * m)
  have hmul : 2 * m * ((2 * x + m) / (2 * m)) = 2 * (m * ((2 * x + m) / (2 * m))) := by ring
  have hmod_ge : 0 ≤ (2 * x + m) % (2 * m) := Int.emod_nonneg _ h2m.ne'
  have hmod_lt : (2 * x + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ h2m
  omega

/-- 2D Lagrange unimodular reduction: every positive-definite symmetric `2 × 2` integer matrix `B`
is `SL_2(ℤ)`-congruent to `B'` with `3 * (B' 0 0)^2 ≤ 4 * B.det` and `0 < B' 0 0`. -/
private theorem lagrange_reduce_two {B : Matrix (Fin 2) (Fin 2) ℤ} (hpos : IsIntPosDefSymm B) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
      let B' := U.transpose * B * U
      0 < B' 0 0 ∧ 3 * (B' 0 0) ^ 2 ≤ 4 * B.det := by
  have h00_pos : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, IsIntPosDefSymm M → 0 < M 0 0 := fun M hM => by
    have h := hM.right ![1, 0] (fun h0 => by have := congrFun h0 0; norm_num at this)
    simpa [Fin.sum_univ_two] using h
  suffices hind : ∀ k : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) ℤ, IsIntPosDefSymm M →
      (M 0 0).toNat = k →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
        0 < (U.transpose * M * U) 0 0 ∧ 3 * ((U.transpose * M * U) 0 0) ^ 2 ≤ 4 * M.det from
    hind (B 0 0).toNat B hpos rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hM hk
    have ha_pos : 0 < M 0 0 := h00_pos M hM
    let q := (2 * M 0 1 + M 0 0) / (2 * M 0 0)
    obtain ⟨hlo, hhi⟩ := nearest_int_round ha_pos (M 0 1)
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -q; 0, 1]
    have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
    set M₁ := S.transpose * M * S
    have hM1_pos : IsIntPosDefSymm M₁ := isIntPosDefSymm_congr hM hSdet
    have hM1_det : M₁.det = M.det := by simp [M₁, Matrix.det_mul, Matrix.det_transpose, hSdet]
    have hM1_00 : M₁ 0 0 = M 0 0 := by simp [M₁, S, Matrix.mul_apply, Fin.sum_univ_two]
    have hM1_01 : M₁ 0 1 = M 0 1 - M 0 0 * q := by
      simp [M₁, S, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hM1_10 : M₁ 1 0 = M₁ 0 1 := by
      simpa [Matrix.transpose_apply] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hM1_pos.left
    have hM1_det_exp : M₁.det = M₁ 0 0 * M₁ 1 1 - (M₁ 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, hM1_10, sq]
    by_cases hle : M₁ 0 0 ≤ M₁ 1 1
    · refine ⟨S, hSdet, by change 0 < M₁ 0 0; rw [hM1_00]; exact ha_pos, ?_⟩
      have hsq : 4 * (M₁ 0 1) ^ 2 ≤ (M₁ 0 0) ^ 2 := by rw [hM1_00, hM1_01]; nlinarith
      rw [← hM1_det, hM1_det_exp]; nlinarith
    · let J : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
      have hJdet : J.det = 1 := by simp [J, Matrix.det_fin_two]
      set M₂ := J.transpose * M₁ * J
      have hM2_pos : IsIntPosDefSymm M₂ := isIntPosDefSymm_congr hM1_pos hJdet
      have hM2_00 : M₂ 0 0 = M₁ 1 1 := by simp [M₂, J, Matrix.mul_apply, Fin.sum_univ_two]
      have hM2_00_pos : 0 < M₂ 0 0 := h00_pos M₂ hM2_pos
      obtain ⟨U', hU'det, hU'pos, hU'bnd⟩ := ih (M₂ 0 0).toNat (by omega) M₂ hM2_pos rfl
      have heq : (S * J * U').transpose * M * (S * J * U') = U'.transpose * M₂ * U' := by
        simp only [M₂, M₁, Matrix.transpose_mul, Matrix.mul_assoc]
      have hM2_det : M₂.det = M.det := by
        simp [M₂, hM1_det, Matrix.det_mul, Matrix.det_transpose, hJdet]
      exact ⟨S * J * U', by simp [Matrix.det_mul, hSdet, hJdet, hU'det],
        heq.symm ▸ hU'pos, by rw [heq, ← hM2_det]; exact hU'bnd⟩

private theorem unimodular_posDef_two_eq_id {C : Matrix (Fin 2) (Fin 2) ℤ}
    (hC_pos : IsIntPosDefSymm C) (hC_det : C.det = 1) :
    ∃ U₂ : Matrix (Fin 2) (Fin 2) ℤ, U₂.det = 1 ∧ U₂.transpose * C * U₂ = 1 := by
  obtain ⟨U, hUdet, hU00_pos, hUbnd⟩ := lagrange_reduce_two hC_pos
  set C' := U.transpose * C * U
  have hC'00 : C' 0 0 = 1 := by rw [hC_det] at hUbnd; nlinarith
  have hC'det : C'.det = 1 := by simp [C', Matrix.det_mul, Matrix.det_transpose, hUdet, hC_det]
  have hC'10 : C' 1 0 = C' 0 1 := by
    simpa [Matrix.transpose_apply] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) (isIntPosDefSymm_congr hC_pos hUdet).left
  have hC'11 : C' 1 1 = 1 + (C' 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, hC'00, hC'10] at hC'det; linarith
  let S₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, -C' 0 1; 0, 1]
  have hS2det : S₂.det = 1 := by simp [S₂, Matrix.det_fin_two]
  refine ⟨U * S₂, by simp [Matrix.det_mul, hUdet, hS2det], ?_⟩
  have heq : (U * S₂).transpose * C * (U * S₂) = S₂.transpose * C' * S₂ := by
    simp only [C', Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  ext i j; fin_cases i <;> fin_cases j
  · simp [S₂, Matrix.mul_apply, Fin.sum_univ_two, hC'00]
  · simp [S₂, Matrix.mul_apply, Fin.sum_univ_two, hC'00]
  · simp [S₂, Matrix.mul_apply, Fin.sum_univ_two, hC'00, hC'10]
  · simp [S₂, Matrix.mul_apply, Fin.sum_univ_two, hC'00, hC'10, hC'11]; ring

private theorem isIntPosDefSymm_symm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ}
    (hM : IsIntPosDefSymm M) (i j : Fin k) : M j i = M i j := by
  simpa [Matrix.transpose_apply] using congrArg (fun X : Matrix (Fin k) (Fin k) ℤ => X i j) hM.left

private theorem hermite_base_one {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : IsIntPosDefSymm A)
    (hAdet : A.det = 1) (ha1 : A 0 0 = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ P.transpose * A * P = 1 := by
  let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, -A 0 1, -A 0 2; 0, 1, 0; 0, 0, 1]
  have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_three]
  set A₁ := S.transpose * A * S
  have hA1_pos : IsIntPosDefSymm A₁ := isIntPosDefSymm_congr hA hSdet
  have hA1_det : A₁.det = 1 := by simp [A₁, Matrix.det_mul, Matrix.det_transpose, hSdet, hAdet]
  have hA1_00 : A₁ 0 0 = 1 := by simp [A₁, S, Matrix.mul_apply, Fin.sum_univ_three, ha1]
  have hA1_01 : A₁ 0 1 = 0 := by simp [A₁, S, Matrix.mul_apply, Fin.sum_univ_three, ha1]
  have hA1_02 : A₁ 0 2 = 0 := by simp [A₁, S, Matrix.mul_apply, Fin.sum_univ_three, ha1]
  have hA1_10 : A₁ 1 0 = 0 := (isIntPosDefSymm_symm hA1_pos 0 1).trans hA1_01
  have hA1_20 : A₁ 2 0 = 0 := (isIntPosDefSymm_symm hA1_pos 0 2).trans hA1_02
  have hA1_21 : A₁ 2 1 = A₁ 1 2 := isIntPosDefSymm_symm hA1_pos 1 2
  let C : Matrix (Fin 2) (Fin 2) ℤ := !![A₁ 1 1, A₁ 1 2; A₁ 1 2, A₁ 2 2]
  have hC_pos : IsIntPosDefSymm C := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [C], fun v hv => ?_⟩
    have h3 := hA1_pos.right ![0, v 0, v 1] fun h0 => hv (funext fun i => by
      fin_cases i
      · exact congrFun h0 1
      · exact congrFun h0 2)
    have heq : ∑ i : Fin 2, ∑ j : Fin 2, C i j * v i * v j =
        ∑ i : Fin 3, ∑ j : Fin 3, A₁ i j * ![0, v 0, v 1] i * ![0, v 0, v 1] j := by
      simp [C, Fin.sum_univ_two, Fin.sum_univ_three, hA1_21]
    rw [heq]; exact h3
  have hC_det : C.det = 1 := by
    rw [Matrix.det_fin_three, hA1_00, hA1_01, hA1_02, hA1_10, hA1_20, hA1_21] at hA1_det
    simp [C, Matrix.det_fin_two]; linarith
  obtain ⟨U₂, hU2det, hC_id⟩ := unimodular_posDef_two_eq_id hC_pos hC_det
  let L : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, U₂ 0 0, U₂ 0 1; 0, U₂ 1 0, U₂ 1 1]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_fin_two] at hU2det; simp [L, Matrix.det_fin_three]; linarith
  refine ⟨S * L, by simp [Matrix.det_mul, hSdet, hLdet], ?_⟩
  have heq : (S * L).transpose * A * (S * L) = L.transpose * A₁ * L := by
    simp only [A₁, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) hC_id
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hC_id
  have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 1 0) hC_id
  have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 1 1) hC_id
  simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq] at h00 h01 h10 h11
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [L, Matrix.mul_apply, Fin.sum_univ_three,
      hA1_00, hA1_01, hA1_02, hA1_10, hA1_20, hA1_21]
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h11

private theorem hermite_schur_posDef_det {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : IsIntPosDefSymm A)
    (hAdet : A.det = 1) (hm : 0 < A 0 0) :
    let m := A 0 0
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      !![m * A 1 1 - (A 0 1) ^ 2, m * A 1 2 - A 0 1 * A 0 2;
         m * A 1 2 - A 0 1 * A 0 2, m * A 2 2 - (A 0 2) ^ 2]
    IsIntPosDefSymm B ∧ B.det = m := by
  set m := A 0 0
  have hA10 : A 1 0 = A 0 1 := isIntPosDefSymm_symm hA 0 1
  have hA20 : A 2 0 = A 0 2 := isIntPosDefSymm_symm hA 0 2
  have hA21 : A 2 1 = A 1 2 := isIntPosDefSymm_symm hA 1 2
  dsimp only
  refine ⟨⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv => ?_⟩, ?_⟩
  · let w : Fin 3 → ℤ := ![-(A 0 1 * v 0 + A 0 2 * v 1), m * v 0, m * v 1]
    have hw_ne : w ≠ 0 := fun h0 => hv (funext fun i => by
      fin_cases i
      · exact (mul_eq_zero.mp (congrFun h0 1)).resolve_left (by omega)
      · exact (mul_eq_zero.mp (congrFun h0 2)).resolve_left (by omega))
    have hAw := hA.right w hw_ne
    have hid : ∑ i : Fin 3, ∑ j : Fin 3, A i j * w i * w j =
        m * (∑ i : Fin 2, ∑ j : Fin 2,
          (!![m * A 1 1 - (A 0 1) ^ 2, m * A 1 2 - A 0 1 * A 0 2;
              m * A 1 2 - A 0 1 * A 0 2, m * A 2 2 - (A 0 2) ^ 2] : Matrix (Fin 2) (Fin 2) ℤ) i j *
            v i * v j) := by
      simp [w, m, Fin.sum_univ_two, Fin.sum_univ_three, hA10, hA20, hA21]; ring
    rw [hid] at hAw; nlinarith
  · rw [Matrix.det_fin_three, hA10, hA20, hA21] at hAdet
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination m * hAdet

private theorem hermite_descent_step {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : IsIntPosDefSymm A)
    (hAdet : A.det = 1) (hm2 : 2 ≤ A 0 0) :
    ∃ W : Matrix (Fin 3) (Fin 3) ℤ, W.det = 1 ∧ (W.transpose * A * W) 0 0 < A 0 0 := by
  set m := A 0 0
  have ha_pos : 0 < m := by omega
  have hA10 : A 1 0 = A 0 1 := isIntPosDefSymm_symm hA 0 1
  have hA20 : A 2 0 = A 0 2 := isIntPosDefSymm_symm hA 0 2
  have hA21 : A 2 1 = A 1 2 := isIntPosDefSymm_symm hA 1 2
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    !![m * A 1 1 - (A 0 1) ^ 2, m * A 1 2 - A 0 1 * A 0 2;
       m * A 1 2 - A 0 1 * A 0 2, m * A 2 2 - (A 0 2) ^ 2]
  obtain ⟨hB_pos, hB_det⟩ := hermite_schur_posDef_det hA hAdet ha_pos
  obtain ⟨U, hUdet, hU00_pos, hUbnd⟩ := lagrange_reduce_two hB_pos
  rw [hB_det] at hUbnd
  let L : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, U 0 0, U 0 1; 0, U 1 0, U 1 1]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_fin_two] at hUdet; simp [L, Matrix.det_fin_three]; linarith
  set A₂ := L.transpose * A * L
  have hA2_pos : IsIntPosDefSymm A₂ := isIntPosDefSymm_congr hA hLdet
  have hA2_00 : A₂ 0 0 = m := by simp [A₂, L, m, Matrix.mul_apply, Fin.sum_univ_three]
  have hA2_10 : A₂ 1 0 = A₂ 0 1 := isIntPosDefSymm_symm hA2_pos 0 1
  set muVal := (U.transpose * B * U) 0 0
  have hschur : m * A₂ 1 1 - (A₂ 0 1) ^ 2 = muVal := by
    simp [muVal, A₂, B, L, m, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, hA10, hA20, hA21]; ring
  let qx := (2 * A₂ 0 1 + m) / (2 * m)
  obtain ⟨hlo, hhi⟩ := nearest_int_round ha_pos (A₂ 0 1)
  let E : Matrix (Fin 3) (Fin 3) ℤ := !![-qx, 1, 0; 1, 0, 0; 0, 0, -1]
  have hEdet : E.det = 1 := by simp [E, Matrix.det_fin_three]
  set A₃ := E.transpose * A₂ * E
  have hA3_id : 4 * m * A₃ 0 0 = 4 * (A₂ 0 1 - m * qx) ^ 2 + 4 * muVal := by
    have h00 : A₃ 0 0 = m * qx ^ 2 - 2 * A₂ 0 1 * qx + A₂ 1 1 := by
      simp [A₃, E, Matrix.mul_apply, Fin.sum_univ_three, hA2_00, hA2_10]; ring
    rw [h00]; linear_combination 4 * hschur
  have h4mu_lt : 4 * muVal < 3 * m ^ 2 := by
    have h1 : 3 * (4 * muVal) ^ 2 ≤ 64 * m := by nlinarith
    have h2 : 64 * m < 3 * (3 * m ^ 2) ^ 2 := by nlinarith [sq_nonneg (m - 2)]
    nlinarith
  have hA3_lt : A₃ 0 0 < m := by
    have hrem_sq : 4 * (A₂ 0 1 - m * qx) ^ 2 ≤ m ^ 2 := by nlinarith
    nlinarith
  refine ⟨L * E, by simp [Matrix.det_mul, hLdet, hEdet], ?_⟩
  have heq : (L * E).transpose * A * (L * E) = A₃ := by
    simp only [A₃, A₂, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]; exact hA3_lt

/-- **C. Hermite's `SL_3(ℤ)` unimodular `I_3` classification (1850):** every positive-definite
symmetric `3 × 3` integer matrix `M` with `M.det = 1` is `SL_3(ℤ)`-congruent to `1`. -/
theorem hermite_unimodular_posDef_three {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hpos : IsIntPosDefSymm M) (hdet : M.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ P.transpose * M * P = 1 := by
  have h00_pos : ∀ A : Matrix (Fin 3) (Fin 3) ℤ, IsIntPosDefSymm A → 0 < A 0 0 := fun A hA => by
    have h := hA.right ![1, 0, 0] (fun h0 => by have := congrFun h0 0; norm_num at this)
    simpa [Fin.sum_univ_three] using h
  suffices hind : ∀ k : ℕ, ∀ A : Matrix (Fin 3) (Fin 3) ℤ, IsIntPosDefSymm A → A.det = 1 →
      (A 0 0).toNat = k → ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ P.transpose * A * P = 1 from
    hind (M 0 0).toNat M hpos hdet rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hA hAdet hk
    have ha_pos : 0 < A 0 0 := h00_pos A hA
    by_cases ha1 : A 0 0 = 1
    · exact hermite_base_one hA hAdet ha1
    · obtain ⟨W, hWdet, hWlt⟩ := hermite_descent_step hA hAdet (by omega)
      set A' := W.transpose * A * W
      have hA'_pos : IsIntPosDefSymm A' := isIntPosDefSymm_congr hA hWdet
      have hA'_det : A'.det = 1 := by
        simp [A', Matrix.det_mul, Matrix.det_transpose, hWdet, hAdet]
      have hA'_00_pos : 0 < A' 0 0 := h00_pos A' hA'_pos
      obtain ⟨P', hP'det, hP'eq⟩ := ih (A' 0 0).toNat (by omega) A' hA'_pos hA'_det rfl
      refine ⟨W * P', by simp [Matrix.det_mul, hWdet, hP'det], ?_⟩
      have heq : (W * P').transpose * A * (W * P') = P'.transpose * A' * P' := by
        simp only [A', Matrix.transpose_mul, Matrix.mul_assoc]
      rw [heq]; exact hP'eq

end Cslib.NumberTheory.RamanujanSumsAndThreeSquares
