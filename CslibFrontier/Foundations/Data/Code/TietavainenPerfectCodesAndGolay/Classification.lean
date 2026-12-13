/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryElimination
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryGolay
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.NonBinaryElimination
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.TernaryGolay
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Tietäväinen–van Lint–Zinoviev–Leontiev Prime-Power Perfect-Code Classification

This module assembles the complete prime-power classification of unrestricted (linear or
nonlinear) `e`-perfect codes over every finite alphabet `|α| = p^f`:

* `isPerfectCode_primePow_classification`: exact parameter and cardinality classification
  including the trivial single-codeword regime `n ≤ e ∧ C.card = 1`.
* `exists_nontrivial_perfectCode_primePow_iff`: exact existence `iff` characterizing nontrivial
  (`2 ≤ C.card`) prime-power `e`-perfect codes as `q`-ary Hamming codes, odd-length binary
  repetition codes, the binary Golay code `(23, 2, 3)`, and the ternary Golay code `(11, 3, 2)`.

## Main results

* `Cslib.Code.TietavainenGolay.isPerfectCode_primePow_classification`: exact parameter and
  cardinality classification over every prime-power alphabet.
* `Cslib.Code.TietavainenGolay.exists_nontrivial_perfectCode_primePow_iff`: necessary and
  sufficient parameter characterization of nontrivial prime-power perfect codes.

## Implementation notes

* Necessity combines `primePow_e_eq_one_classification` (radius `1`), `binary_half_choose_sum`
  (binary repetition codes), `binary_perfectCode_classification` (`q = 2, e ≥ 2, n ≥ 2e + 2`),
  and `primePow_q_ge3_e_ge2_classification` (`q ≥ 3, e ≥ 2`).
* Sufficiency transports the constructive witnesses from `HammingAndRepetition`, `BinaryGolay`,
  and `TernaryGolay` to an arbitrary finite alphabet `α` via `isPerfectCode_equiv_alphabet`.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

section PrimePowClassification

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Exact code-cardinality refinement of the prime-power perfect-code classification, including
the trivial single-codeword case `n ≤ e ∧ C.card = 1`. -/
theorem isPerfectCode_primePow_classification
    {p f n e : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 1 ≤ n) (he : 1 ≤ e) {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    (n ≤ e ∧ C.card = 1) ∨
    (e = 1 ∧ ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1) ∧
      C.card = (p ^ f) ^ (n - r)) ∨
    (p ^ f = 2 ∧ n = 2 * e + 1 ∧ C.card = 2) ∨
    (n = 23 ∧ p ^ f = 2 ∧ e = 3 ∧ C.card = 2 ^ 12) ∨
    (n = 11 ∧ p ^ f = 3 ∧ e = 2 ∧ C.card = 3 ^ 6) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hq2 : 2 ≤ Fintype.card α := by
      rw [hq]
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
    -- Separate the trivial regime `n ≤ e` (`|C| = 1`) from the nontrivial regime (`n ≥ 2e + 1`).
    by_cases hle : m + 1 ≤ e
    · exact Or.inl ⟨hle, card_eq_one_of_le_of_isPerfectCode (by omega) hle hC⟩
    · have hlt : e < m + 1 := by omega
      have hC2 := two_le_card_of_lt_of_isPerfectCode hq2 hlt hC
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
      have hn_ge : 2 * e + 1 ≤ m + 1 :=
        (minDist_of_isPerfectCode hC hc₁ hc₂ hcne).trans (codeWordDist_le_length c₁ c₂)
      by_cases he1 : e = 1
      · subst he1
        obtain ⟨r, hr2, hn_eq, hcard⟩ :=
          primePow_e_eq_one_classification hp hf hq (by omega) hC
        exact Or.inr (Or.inl ⟨rfl, r, hr2, hn_eq, hcard⟩)
      · have he2 : 2 ≤ e := by omega
        by_cases hq_eq2 : p ^ f = 2
        · -- Binary case `q = 2, e ≥ 2`: either repetition (`n = 2e + 1`) or binary Golay.
          by_cases hrep : m + 1 = 2 * e + 1
          · refine Or.inr (Or.inr (Or.inl ⟨hq_eq2, hrep, ?_⟩))
            have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
            rw [hq, hq_eq2] at hpack
            have hpack' : C.card * ∑ j ∈ range (e + 1), (2 * e + 1).choose j = 2 ^ (2 * e + 1) := by
              generalize C.card = M at hpack ⊢
              rw [hrep] at hpack
              simpa using hpack
            have hsum := binary_half_choose_sum e
            have h2 : 2 * (C.card * ∑ j ∈ range (e + 1), (2 * e + 1).choose j) =
                2 * 2 ^ (2 * e + 1) := congr_arg (2 * ·) hpack'
            have h3 : C.card * (2 * ∑ j ∈ range (e + 1), (2 * e + 1).choose j) =
                2 * 2 ^ (2 * e + 1) := by linarith
            rw [hsum] at h3
            exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h3
          · have hn22 : 2 * e + 2 ≤ m + 1 := by omega
            obtain ⟨hn23, he3, hcard⟩ :=
              binary_perfectCode_classification (hq.trans hq_eq2) he2 hn22 hC
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn23, hq_eq2, he3, hcard⟩)))
        · -- Non-binary case `q ≥ 3, e ≥ 2`: unique survivor is ternary Golay `(11, 3, 2)`.
          have hq3 : 3 ≤ p ^ f := by omega
          obtain ⟨hn11, hq3eq, he2eq, hcard⟩ :=
            primePow_q_ge3_e_ge2_classification hp hq hq3 he2 hn_ge hC
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn11, hq3eq, he2eq, hcard⟩)))

/-- Tietäväinen–van Lint–Zinoviev–Leontiev complete `iff` classification of nontrivial
prime-power perfect codes (linear or nonlinear): over every alphabet `|α| = p^f`, a nontrivial
`e`-perfect code exists iff `(n, p^f, e)` has `q`-ary Hamming, odd binary repetition, binary Golay
`(23, 2, 3)`, or ternary Golay `(11, 3, 2)` parameters. -/
theorem exists_nontrivial_perfectCode_primePow_iff
    {p f n e : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 1 ≤ n) (he : 1 ≤ e) :
    (∃ C : Finset (Fin n → α), 2 ≤ C.card ∧ IsPerfectCode e C) ↔
      (e = 1 ∧ ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1)) ∨
      (p ^ f = 2 ∧ n = 2 * e + 1) ∨
      (n = 23 ∧ p ^ f = 2 ∧ e = 3) ∨
      (n = 11 ∧ p ^ f = 3 ∧ e = 2) := by
  constructor
  · -- Necessity: drop the trivial `#C = 1` branch from `isPerfectCode_primePow_classification`.
    rintro ⟨C, hC2, hC⟩
    rcases isPerfectCode_primePow_classification hp hf hq hn he hC with
      ⟨_, h1⟩ | ⟨he1, r, hr2, hn_eq, _⟩ | ⟨hq2, hrep, _⟩ | ⟨hn23, hq2, he3, _⟩ |
        ⟨hn11, hq3, he2, _⟩
    · omega
    · exact Or.inl ⟨he1, r, hr2, hn_eq⟩
    · exact Or.inr (Or.inl ⟨hq2, hrep⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hn23, hq2, he3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hn11, hq3, he2⟩))
  · -- Sufficiency: transport Hamming, repetition, `G_{23}`, and `G_{11}` witnesses onto `α`.
    rintro (⟨rfl, r, hr2, rfl⟩ | ⟨hq2, rfl⟩ | ⟨rfl, hq2, rfl⟩ | ⟨rfl, hq3, rfl⟩)
    · obtain ⟨C, hcard, hperf⟩ := exists_hamming_perfect (r := r) hp hf hq
      refine ⟨C, ?_, hperf⟩
      have hq_ge2 : 2 ≤ p ^ f := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
      have hr_lt : r < (p ^ (f * r) - 1) / (p ^ f - 1) := by
        rw [pow_mul]
        set d := p ^ f - 1
        have hd1 : 1 ≤ d := by omega
        have hqd : p ^ f = d + 1 := by omega
        have hbern : ∀ m : ℕ, 2 ≤ m → 1 + (m + 1) * d ≤ (d + 1) ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
            · rw [pow_succ, pow_one]
              nlinarith
            · have hih := ih hm2
              rw [pow_succ]
              calc 1 + (m + 1 + 1) * d ≤ (1 + (m + 1) * d) * (d + 1) := by
                    simp only [mul_add, add_mul, one_mul, mul_one]
                    omega
                _ ≤ (d + 1) ^ m * (d + 1) := Nat.mul_le_mul_right _ hih
        have hmul_gt : (r + 1) * d ≤ (p ^ f) ^ r - 1 := by
          have hb := hbern r hr2
          rw [← hqd] at hb
          omega
        have hle := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hmul_gt
        omega
      rw [hcard]
      calc 2 ≤ p ^ f := hq_ge2
        _ = (p ^ f) ^ 1 := (pow_one _).symm
        _ ≤ (p ^ f) ^ ((p ^ (f * r) - 1) / (p ^ f - 1) - r) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    · obtain ⟨C, hcard, hperf⟩ := exists_binaryRepetition_perfect (hq.trans hq2) e
      exact ⟨C, by omega, hperf⟩
    · obtain ⟨_, Cfin, _, _, _, hcard, hperf⟩ := exists_binaryGolay23_perfect
      have eqv : ZMod 2 ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hq, hq2])
      obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet eqv hperf
      refine ⟨_, ?_, hperf'⟩
      rw [hcard', hcard]
      decide
    · obtain ⟨_, Cfin, _, _, _, hcard, hperf⟩ := exists_ternaryGolay11_perfect
      have eqv : ZMod 3 ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hq, hq3])
      obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet eqv hperf
      refine ⟨_, ?_, hperf'⟩
      rw [hcard', hcard]
      decide

end PrimePowClassification

end Cslib.Code.TietavainenGolay
