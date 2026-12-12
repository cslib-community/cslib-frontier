/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.BentDuality
import CslibFrontier.Foundations.Data.Finset.Involution
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering Radius of `RM(1, n)` and the Berlekamp–Welch `n = 5` Theorem

This module formalizes the distance `rm1Dist` and covering radius `rm1CoveringRadius` of the
first-order binary Reed–Muller code `RM(1, n)`:

* exact even-variable covering radius `rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`,
  attained by `f` iff `IsBent f` (`rm1CoveringRadius_even_and_iff_isBent`);
* odd-variable Parseval pincer and exact quadratic covering radius `2 ^ (2 * k) - 2 ^ k`
  (`rm1CoveringRadius_odd_pincer`);
* exact values `rm1CoveringRadius 1 = 0`, `rm1CoveringRadius 3 = 2`, and the Berlekamp–Welch (1972)
  theorem `rm1CoveringRadius 5 = 12` (`rm1CoveringRadius_one_three_five`).

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.rm1Dist`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius`

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_even_and_iff_isBent`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_odd_pincer`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_one_three_five`

## Implementation notes

* The fundamental link between nonlinearity and the peak Walsh coefficient is the exact integer
  identity `2 * rm1Dist f + sup_α |boolWalshSum f α| = 2 ^ n` (`two_mul_rm1Dist_add_sup_walsh`).
* The `n = 5` impossibility proof rules out `rm1Dist f = 13` (which forces `|W_f(α)| ≤ 6` for all
  `α`) by combining the mod-`4` Walsh congruence, Parseval's identity (forcing `28` values with
  `W_f(α)² = 36` and `4` with `W_f(α)² = 4`, so `∑ W_f(α)⁴ = 36,352`), and Titsworth's fourth-moment
  identity (`titsworth_fourth_moment`), which gives `∑ W_f(α)⁴ ≥ 48,640`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Distance to `RM(1, n)` and covering radius definitions -/

/-- Distance (nonlinearity) `min_{α, c} #{x | f x ≠ x ⬝ᵥ α + c}` of `f` to `RM(1, n)`. -/
@[expose] def rm1Dist {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  univ.inf' univ_nonempty fun p : (Fin n → ZMod 2) × ZMod 2 =>
    (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card

/-- Covering radius `max_f rm1Dist f` of the first-order binary Reed–Muller code `RM(1, n)`. -/
@[expose] def rm1CoveringRadius (n : ℕ) : ℕ :=
  univ.sup (@rm1Dist n)

private theorem rm1Dist_pair_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) (c : ZMod 2) :
    (2 : ℤ) * ((univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card : ℤ) =
      (2 : ℤ) ^ n - zmod2Sign c * boolWalshSum f α := by
  have h1 : boolWalshSum (fun x => f x + dotProduct x α + c) 0 =
      zmod2Sign c * boolWalshSum f α := by
    rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [dotProduct_zero, add_zero]
    rw [← zmod2Sign_add, add_comm c]
  have h2 := boolWalshSum_zero_eq (fun x => f x + dotProduct x α + c)
  rw [h1] at h2
  have hwt : boolHammingWeight (fun x => f x + dotProduct x α + c) =
      (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card := by
    unfold boolHammingWeight
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    constructor
    · intro hne heq
      apply hne
      rw [heq]
      calc dotProduct x α + c + dotProduct x α + c
          = (dotProduct x α + dotProduct x α) + (c + c) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
    · intro hne h0
      apply hne
      apply CharTwo.add_eq_zero.mp
      rwa [← add_assoc]
  rw [hwt] at h2
  linarith only [h2]

private theorem two_mul_rm1Dist_add_sup_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    2 * rm1Dist f + univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) = 2 ^ n := by
  have hbound : ∀ (α : Fin n → ZMod 2),
      2 * rm1Dist f + (boolWalshSum f α).natAbs ≤ 2 ^ n := fun α => by
    have h0 := rm1Dist_pair_walsh f α 0
    have h1 := rm1Dist_pair_walsh f α 1
    simp only [zmod2Sign_zero, one_mul, zmod2Sign_one, neg_one_mul, sub_neg_eq_add] at h0 h1
    have hle0 : rm1Dist f ≤ (univ.filter fun x : Fin n → ZMod 2 =>
        f x ≠ dotProduct x α + 0).card :=
      Finset.inf'_le (f := fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
        (mem_univ (α, 0))
    have hle1 : rm1Dist f ≤ (univ.filter fun x : Fin n → ZMod 2 =>
        f x ≠ dotProduct x α + 1).card :=
      Finset.inf'_le (f := fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
        (mem_univ (α, 1))
    have hle_int : (2 : ℤ) * (rm1Dist f : ℤ) + ((boolWalshSum f α).natAbs : ℤ) ≤ (2 : ℤ) ^ n := by
      rw [Int.natCast_natAbs]
      rcases abs_cases (boolWalshSum f α) with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha]
        have hle0' : (rm1Dist f : ℤ) ≤ _ := Nat.cast_le.mpr hle0
        linarith only [h0, hle0']
      · rw [ha]
        have hle1' : (rm1Dist f : ℤ) ≤ _ := Nat.cast_le.mpr hle1
        linarith only [h1, hle1']
    exact_mod_cast hle_int
  have hsup_le : 2 * rm1Dist f + univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) ≤
      2 ^ n := by
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n → ZMod 2)) univ_nonempty
      (fun α => (boolWalshSum f α).natAbs)
    rw [hα]
    exact hbound α
  have hge : 2 ^ n ≤ 2 * rm1Dist f +
      univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) := by
    obtain ⟨⟨α, c⟩, _, hp⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
    have hrel := rm1Dist_pair_walsh f α c
    have hdist : rm1Dist f = (univ.filter fun x : Fin n → ZMod 2 =>
        f x ≠ dotProduct x α + c).card := hp
    rw [← hdist] at hrel
    have hsup_ge : (boolWalshSum f α).natAbs ≤
        univ.sup (fun β : Fin n → ZMod 2 => (boolWalshSum f β).natAbs) :=
      Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
    have hge_int : (2 : ℤ) ^ n ≤ (2 : ℤ) * (rm1Dist f : ℤ) + ((boolWalshSum f α).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · rw [zmod2Sign_zero, one_mul] at hrel
        have hle := le_abs_self (boolWalshSum f α)
        linarith only [hrel, hle]
      · rw [zmod2Sign_one, neg_one_mul] at hrel
        have hle := neg_le_abs (boolWalshSum f α)
        linarith only [hrel, hle]
    have hge_nat : 2 ^ n ≤ 2 * rm1Dist f + (boolWalshSum f α).natAbs := by exact_mod_cast hge_int
    omega
  exact le_antisymm hsup_le hge

private theorem exists_walsh_sq_ge {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ α : Fin n → ZMod 2, (2 : ℤ) ^ n ≤ boolWalshSum f α ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hsum : (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2) <
      ∑ _α : Fin n → ZMod 2, (2 : ℤ) ^ n :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun α _ => hlt α
  rw [sum_boolWalshSum_sq f, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul] at hsum
  exact lt_irrefl _ hsum

private theorem pow_le_natAbs_of_two_mul_pow_le_sq {z : ℤ} {m : ℕ}
    (h : (2 : ℤ) ^ (2 * m) ≤ z ^ 2) : 2 ^ m ≤ z.natAbs := by
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  have h1 : ((2 ^ m : ℕ) : ℤ) ^ 2 ≤ (z.natAbs : ℤ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2, Int.natAbs_sq]
    exact h
  exact_mod_cast h1

private theorem natAbs_eq_two_pow_of_sq_eq {z : ℤ} {m : ℕ}
    (h : z ^ 2 = (2 : ℤ) ^ (2 * m)) : z.natAbs = 2 ^ m := by
  refine Nat.pow_left_injective (by decide : 2 ≠ 0) ?_
  have h1 : (z.natAbs : ℤ) ^ 2 = ((2 ^ m : ℕ) : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, h, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2]
  exact_mod_cast h1

/-! ### Even and odd covering radius theorems -/

/-- **Exact covering radius of `RM(1, 2k)` (`1 ≤ k`, Rothaus 1976):**
`rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`, attained by `f` iff `IsBent f`. -/
theorem rm1CoveringRadius_even_and_iff_isBent {k : ℕ} (hk : 1 ≤ k) :
    rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∧
    ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔ IsBent f := by
  have h2_2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := (mul_pow_sub_one (by omega) 2).symm
  have h2_k : 2 ^ k = 2 * 2 ^ (k - 1) := (mul_pow_sub_one (by omega) 2).symm
  have hle_pow : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdist_le : ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1) := fun f => by
    obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have habs_ge : 2 ^ k ≤ (boolWalshSum f α).natAbs := pow_le_natAbs_of_two_mul_pow_le_sq hα
    have hsup_ge : 2 ^ k ≤ univ.sup (fun β : Fin (2 * k) → ZMod 2 => (boolWalshSum f β).natAbs) :=
      habs_ge.trans (Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega
  -- Equality holds iff `|W_f(α)| = 2 ^ k` everywhere, by Parseval's identity.
  have hiff : ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔ IsBent f := fun f => by
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    constructor
    · intro hdist
      have hsup_eq : univ.sup (fun α : Fin (2 * k) → ZMod 2 => (boolWalshSum f α).natAbs) =
          2 ^ k := by omega
      have hle_all : ∀ α : Fin (2 * k) → ZMod 2, boolWalshSum f α ^ 2 ≤ (2 : ℤ) ^ (2 * k) := by
        intro α
        have h1 : (boolWalshSum f α).natAbs ≤ 2 ^ k := by
          rw [← hsup_eq]
          exact Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
        have h2 : ((boolWalshSum f α).natAbs : ℤ) ^ 2 ≤ ((2 : ℤ) ^ k) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left h1 2
        rw [Int.natAbs_sq, ← pow_mul, mul_comm k 2] at h2
        exact h2
      intro α
      by_contra hne
      have hlt : boolWalshSum f α ^ 2 < (2 : ℤ) ^ (2 * k) := lt_of_le_of_ne (hle_all α) hne
      have hsum : (∑ β : Fin (2 * k) → ZMod 2, boolWalshSum f β ^ 2) <
          ∑ _β : Fin (2 * k) → ZMod 2, (2 : ℤ) ^ (2 * k) :=
        Finset.sum_lt_sum (fun β _ => hle_all β) ⟨α, mem_univ α, hlt⟩
      rw [sum_boolWalshSum_sq f, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul] at hsum
      exact lt_irrefl _ hsum
    · intro hbent
      have hsup_eq : univ.sup (fun α : Fin (2 * k) → ZMod 2 => (boolWalshSum f α).natAbs) =
          2 ^ k := by
        refine le_antisymm ?_ ?_
        · rw [Finset.sup_le_iff]
          intro α _
          exact (natAbs_eq_two_pow_of_sq_eq (hbent α)).le
        · rw [← natAbs_eq_two_pow_of_sq_eq (hbent 0)]
          exact Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ 0)
      omega
  refine ⟨?_, hiff⟩
  unfold rm1CoveringRadius
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro f _
    exact hdist_le f
  · obtain ⟨f₀, hf₀⟩ := (exists_isBent_iff_even (2 * k)).mpr ⟨k, two_mul k⟩
    rw [← (hiff f₀).mpr hf₀]
    exact Finset.le_sup (f := @rm1Dist (2 * k)) (mem_univ f₀)

/-- **Odd-variable `RM(1, 2k + 1)` covering-radius pincer and exact quadratic covering radius**
(`1 ≤ k`). -/
theorem rm1CoveringRadius_odd_pincer {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) - 2 ^ k ≤ rm1CoveringRadius (2 * k + 1) ∧
    2 ^ (2 * k - 1) + 1 ≤ (2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1)) ^ 2 ∧
    (univ.filter fun f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2).sup rm1Dist = 2 ^ (2 * k) - 2 ^ k := by
  have h2_2k1 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by
    rw [pow_succ]
    ring
  have h2_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hle_pow : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  -- Step 1: The canonical rank-`2k` quadratic `f₀` attains distance `2 ^ (2 * k) - 2 ^ k`.
  set f₀ := dicksonNormalForm (2 * k + 1) k false 0
  have hf₀_deg : boolAlgDeg f₀ ≤ 2 := boolAlgDeg_dicksonNormalForm_le _ _ _ _
  have hf₀_rank : 2 * k + Module.finrank (ZMod 2) (polarRadical f₀ hf₀_deg) = 2 * k + 1 :=
    finrank_polarRadical_dicksonNormalForm (by omega)
  obtain ⟨_, hf₀_card, hf₀_sq, _⟩ := quadratic_boolWalshSum_spectrum hf₀_deg hf₀_rank
  have hf₀_dist : rm1Dist f₀ = 2 ^ (2 * k) - 2 ^ k := by
    have hrel := two_mul_rm1Dist_add_sup_walsh f₀
    have habs_eq : ∀ α : Fin (2 * k + 1) → ZMod 2, boolWalshSum f₀ α ≠ 0 →
        (boolWalshSum f₀ α).natAbs = 2 ^ (k + 1) := fun α h0 =>
      natAbs_eq_two_pow_of_sq_eq (by
        rw [hf₀_sq α h0]
        congr 1
        omega)
    have hsup_eq : univ.sup (fun α : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f₀ α).natAbs) =
        2 ^ (k + 1) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup_le_iff]
        intro α _
        by_cases h0 : boolWalshSum f₀ α = 0
        · simp [h0]
        · exact (habs_eq α h0).le
      · have hne_card : 0 < (univ.filter fun α : Fin (2 * k + 1) → ZMod 2 =>
            boolWalshSum f₀ α ≠ 0).card := by
          rw [hf₀_card]
          exact Nat.pow_pos (by omega)
        obtain ⟨α, hα⟩ := Finset.card_pos.mp hne_card
        rw [← habs_eq α (mem_filter.mp hα).2]
        exact Finset.le_sup (f := fun β => (boolWalshSum f₀ β).natAbs) (mem_univ α)
    omega
  have hlower : 2 ^ (2 * k) - 2 ^ k ≤ rm1CoveringRadius (2 * k + 1) := by
    rw [← hf₀_dist]
    exact Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_univ f₀)
  -- Step 2: Every quadratic function on `2 * k + 1` bits has `rm1Dist f ≤ 2 ^ (2 * k) - 2 ^ k`.
  have hquad_le : ∀ f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2,
      boolAlgDeg f ≤ 2 → rm1Dist f ≤ 2 ^ (2 * k) - 2 ^ k := fun f hf => by
    obtain ⟨⟨h, ε, c⟩, ⟨hv, heq⟩, _⟩ := existsUnique_dicksonNormalForm f hf
    obtain ⟨hrank, _, _⟩ := dickson_invariants_and_weight hf hv heq
    have hhk : h ≤ k := by omega
    obtain ⟨_, hspec_card, hspec_sq, _⟩ := quadratic_boolWalshSum_spectrum hf hrank
    have hne_card : 0 < (univ.filter fun α : Fin (2 * k + 1) → ZMod 2 =>
        boolWalshSum f α ≠ 0).card := by
      rw [hspec_card]
      exact Nat.pow_pos (by omega)
    obtain ⟨α, hα⟩ := Finset.card_pos.mp hne_card
    have hsq := hspec_sq α (mem_filter.mp hα).2
    have habs_ge : 2 ^ (k + 1) ≤ (boolWalshSum f α).natAbs :=
      pow_le_natAbs_of_two_mul_pow_le_sq (by
        rw [hsq]
        exact pow_le_pow_right₀ (by omega) (by omega))
    have hsup_ge : 2 ^ (k + 1) ≤
        univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f β).natAbs) :=
      habs_ge.trans (Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega
  have hquad_sup : (univ.filter fun f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2).sup rm1Dist = 2 ^ (2 * k) - 2 ^ k := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro f hf
      exact hquad_le f (mem_filter.mp hf).2
    · rw [← hf₀_dist]
      exact Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_filter.mpr ⟨mem_univ _, hf₀_deg⟩)
  -- Step 3: Strict Parseval upper bound using parity of `2 * k + 1` and evenness of `W_f(α)`.
  have hupper : 2 ^ (2 * k - 1) + 1 ≤ (2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1)) ^ 2 := by
    obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
      (univ : Finset ((Fin (2 * k + 1) → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist (2 * k + 1))
    have hr : rm1CoveringRadius (2 * k + 1) = rm1Dist f := hf_eq
    rw [hr]
    obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have hnat_ge : 2 ^ (2 * k + 1) ≤ (boolWalshSum f α).natAbs ^ 2 := by
      have h1 : (2 : ℤ) ^ (2 * k + 1) ≤ ((boolWalshSum f α).natAbs : ℤ) ^ 2 := by
        rwa [Int.natAbs_sq]
      exact_mod_cast h1
    have hne_sq : (boolWalshSum f α).natAbs ^ 2 ≠ 2 ^ (2 * k + 1) := fun heq => by
      obtain ⟨t, ht⟩ := even_of_sq_eq_two_pow heq
      omega
    have hstrict : 2 ^ (2 * k + 1) < (boolWalshSum f α).natAbs ^ 2 :=
      lt_of_le_of_ne hnat_ge hne_sq.symm
    have heven_w : 2 ∣ (boolWalshSum f α).natAbs := by
      have hpair := rm1Dist_pair_walsh f α 0
      simp only [zmod2Sign_zero, one_mul] at hpair
      have h2dvd : (2 : ℤ) ∣ boolWalshSum f α := by
        have h2pow : (2 : ℤ) ^ (2 * k + 1) = 2 * (2 : ℤ) ^ (2 * k) := by
          rw [pow_succ]
          ring
        refine ⟨(2 : ℤ) ^ (2 * k) -
          ((univ.filter fun x : Fin (2 * k + 1) → ZMod 2 => f x ≠ dotProduct x α + 0).card : ℤ),
          ?_⟩
        linarith only [hpair, h2pow]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2dvd)
    obtain ⟨m, hm⟩ := heven_w
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    have hsup_ge : 2 * m ≤
        univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f β).natAbs) := by
      rw [← hm]
      exact Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
    have hm_le : m ≤ 2 ^ (2 * k) - rm1Dist f := by omega
    have hm_sq : 2 ^ (2 * k - 1) + 1 ≤ m ^ 2 := by
      rw [hm] at hstrict
      have h4 : 2 ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) := by
        have : 2 * k + 1 = (2 * k - 1) + 2 := by omega
        rw [this, pow_add]
        ring
      rw [h4] at hstrict
      have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    exact hm_sq.trans (Nat.pow_le_pow_left hm_le 2)
  exact ⟨hlower, hupper, hquad_sup⟩

/-! ### Titsworth's fourth-moment identity and Berlekamp–Welch `n = 1, 3, 5` theorem -/

private theorem titsworth_fourth_moment {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4) =
      (2 : ℤ) ^ n * ∑ u : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, zmod2Sign (f x + f (x + u))) ^ 2 := by
  let Δ (u : Fin n → ZMod 2) : ℤ := ∑ x : Fin n → ZMod 2, zmod2Sign (f x + f (x + u))
  -- Step 1: Wiener–Khinchin identity `∑ α, W_f(α)² (-1)^(u·α) = 2 ^ n * Δ u`.
  have hwiener : ∀ u : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α)) =
        (2 : ℤ) ^ n * Δ u := fun u => by
    have h1 : ∀ α : Fin n → ZMod 2,
        boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α) =
          ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y + u)) := fun α => by
      sum_ring [boolWalshSum_eq_sum_sign, dotProduct_comm α, add_dotProduct, zmod2Sign_add]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y + u))) =
          (2 : ℤ) ^ n * zmod2Sign (f x + f (x + u)) := fun x => by
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin n → ZMod 2,
          (∑ α : Fin n → ZMod 2, zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y + u))) =
            if y = x + u then (2 : ℤ) ^ n * zmod2Sign (f x + f (x + u)) else 0 := fun y => by
        rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
        by_cases hy : y = x + u
        · subst hy
          have h0 : x + (x + u) + u = 0 := by
            ext i
            simp only [Pi.add_apply, Pi.zero_apply]
            calc x i + (x i + u i) + u i = (x i + x i) + (u i + u i) := by ring
              _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
          rw [ite_eq_left h0, ite_eq_left rfl, mul_comm]
        · have hne : x + y + u ≠ 0 := fun h0 => by
            apply hy
            ext i
            have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            apply CharTwo.add_eq_zero.mp
            calc y i + (x i + u i) = x i + y i + u i := by ring
              _ = 0 := hi
          rw [ite_eq_right hne, ite_eq_right hy, mul_zero]
      simp_rw [hinner]
      simp
    simp_rw [h2, ← Finset.mul_sum]
    rfl
  -- Step 2: Square and sum over `u` via Parseval on `α ↦ W_f(α)²`, then cancel `2 ^ n`.
  have hparseval : (∑ u : Fin n → ZMod 2, ((2 : ℤ) ^ n * Δ u) ^ 2) =
      (2 : ℤ) ^ n * ∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4 := by
    simp_rw [← hwiener]
    have hsq : ∀ u : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α)) ^ 2 =
          ∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
            boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2 * zmod2Sign (dotProduct u (α + β)) :=
      fun u => by sum_ring [dotProduct_add, zmod2Sign_add]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have houter : ∀ α : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
            boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2 * zmod2Sign (dotProduct u (α + β))) =
          (2 : ℤ) ^ n * boolWalshSum f α ^ 4 := fun α => by
      rw [Finset.sum_comm]
      have hinner : ∀ β : Fin n → ZMod 2,
          (∑ u : Fin n → ZMod 2,
              boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2 * zmod2Sign (dotProduct u (α + β))) =
            if β = α then (2 : ℤ) ^ n * boolWalshSum f α ^ 4 else 0 := fun β => by
        rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
        by_cases hβα : β = α
        · subst β
          simp only [show α + α = 0 from funext fun i => CharTwo.add_self_eq_zero _, ↓reduceIte]
          ring
        · have hne : α + β ≠ 0 := fun h0 =>
            hβα (funext fun i => (CharTwo.add_eq_zero.mp (congrFun h0 i)).symm)
          rw [ite_eq_right hne, ite_eq_right hβα, mul_zero]
      simp_rw [hinner]
      simp
    simp_rw [houter, ← Finset.mul_sum]
  have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hmul : (2 : ℤ) ^ n * (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4) =
      (2 : ℤ) ^ n * ((2 : ℤ) ^ n * ∑ u : Fin n → ZMod 2, Δ u ^ 2) := by
    rw [← hparseval]
    sum_ring [mul_pow]
  exact mul_left_cancel₀ (ne_of_gt h2n_pos) hmul

/-- **Exact odd covering radii for `n = 1, 3, 5` (including Berlekamp–Welch 1972 at `n = 5`).** -/
theorem rm1CoveringRadius_one_three_five :
    rm1CoveringRadius 1 = 0 ∧ rm1CoveringRadius 3 = 2 ∧ rm1CoveringRadius 5 = 12 := by
  -- Case `n = 1`: every `1`-bit Boolean function is affine.
  have hr1 : rm1CoveringRadius 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold rm1CoveringRadius
    rw [Finset.sup_le_iff]
    intro f _
    let α : Fin 1 → ZMod 2 := fun _ => f (fun _ => 1) + f 0
    let c : ZMod 2 := f 0
    have hle : rm1Dist f ≤ (univ.filter fun x : Fin 1 → ZMod 2 =>
        f x ≠ dotProduct x α + c).card :=
      Finset.inf'_le (f := fun p : (Fin 1 → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
        (mem_univ (α, c))
    have hemp : (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x α + c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [not_not]
      rcases ZMod.eq_zero_or_one (x 0) with hx0 | hx1
      · have hx : x = 0 := funext (Fin.forall_fin_one.mpr hx0)
        subst hx
        simp [c]
      · have hx : x = fun _ => 1 := funext (Fin.forall_fin_one.mpr hx1)
        subst hx
        simp [dotProduct, α, c, CharTwo.add_cancel_right]
    rw [hemp, Finset.card_empty] at hle
    exact hle
  -- Extract the odd Parseval upper bound for `n = 3` (`≤ 2`) and `n = 5` (`≤ 13`).
  have hodd_le : ∀ (k m : ℕ), 1 ≤ k → m < 2 ^ (2 * k) →
      (2 ^ (2 * k) - (m + 1)) ^ 2 < 2 ^ (2 * k - 1) + 1 →
      rm1CoveringRadius (2 * k + 1) ≤ m := fun k m hk hm hsq_lt => by
    obtain ⟨_, hp, _⟩ := rm1CoveringRadius_odd_pincer hk
    have hle_half : rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) := by
      unfold rm1CoveringRadius
      rw [Finset.sup_le_iff]
      intro f _
      have hrel := two_mul_rm1Dist_add_sup_walsh f
      have h2 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ, mul_comm]
      omega
    by_contra hgt
    have hsub : 2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) - (m + 1) := by omega
    have hsq := Nat.pow_le_pow_left hsub 2
    omega
  have hr3 : rm1CoveringRadius 3 = 2 := by
    have hlo : 2 ≤ rm1CoveringRadius 3 := by
      simpa only [show 2 * 1 + 1 = 3 by omega, show 2 ^ (2 * 1) - 2 ^ 1 = 2 by decide] using
        (rm1CoveringRadius_odd_pincer (k := 1) (le_refl 1)).1
    have hhi : rm1CoveringRadius 3 ≤ 2 := by
      simpa only [show 2 * 1 + 1 = 3 by omega] using
        hodd_le 1 2 (le_refl 1) (by decide) (by decide)
    omega
  -- Case `n = 5` (Berlekamp–Welch 1972): rule out `rm1CoveringRadius 5 = 13`.
  have hr5 : rm1CoveringRadius 5 = 12 := by
    have hlo : 12 ≤ rm1CoveringRadius 5 := by
      simpa only [show 2 * 2 + 1 = 5 by omega, show 2 ^ (2 * 2) - 2 ^ 2 = 12 by decide] using
        (rm1CoveringRadius_odd_pincer (k := 2) (by omega)).1
    have hle13 : rm1CoveringRadius 5 ≤ 13 := by
      simpa only [show 2 * 2 + 1 = 5 by omega] using
        hodd_le 2 13 (by omega) (by decide) (by decide)
    by_contra hne
    have hr13 : rm1CoveringRadius 5 = 13 := by omega
    obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
      (univ : Finset ((Fin 5 → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist 5)
    have hdist13 : rm1Dist f = 13 := hf_eq.symm.trans hr13
    have hw_le6 : ∀ α : Fin 5 → ZMod 2, (boolWalshSum f α).natAbs ≤ 6 := fun α => by
      have hrel := two_mul_rm1Dist_add_sup_walsh f
      have hle := Finset.le_sup (f := fun β : Fin 5 → ZMod 2 => (boolWalshSum f β).natAbs)
        (mem_univ α)
      omega
    -- All Walsh values of `f` are congruent to `W_f(0)` modulo `4`.
    have hw_mod4 : ∀ α : Fin 5 → ZMod 2,
        (4 : ℤ) ∣ boolWalshSum f α - boolWalshSum f 0 := fun α => by
      have hpt : ∀ x : Fin 5 → ZMod 2,
          zmod2Sign (f x + dotProduct x α) - zmod2Sign (f x) - zmod2Sign (dotProduct x α) + 1 =
            4 * if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0 := fun x => by
        rcases ZMod.eq_zero_or_one (f x) with h1 | h1 <;>
          rcases ZMod.eq_zero_or_one (dotProduct x α) with h2 | h2 <;>
          simp [h1, h2, zmod2Sign, CharTwo.add_self_eq_zero]
      have hsum_pt := Finset.sum_congr rfl (fun x (_ : x ∈ univ) => hpt x)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
      have hcard32 : (∑ _x : Fin 5 → ZMod 2, (1 : ℤ)) = 32 := by
        simp [Fintype.card_pi, Fintype.card_fin]
      have hdot_sum : (∑ x : Fin 5 → ZMod 2, zmod2Sign (dotProduct x α)) =
          if α = 0 then (32 : ℤ) else 0 := by
        simpa using sum_zmod2Sign_dotProduct α
      have hf0 : (∑ x : Fin 5 → ZMod 2, zmod2Sign (f x)) = boolWalshSum f 0 := by
        rw [boolWalshSum_eq_sum_sign]
        exact sum_congr rfl fun _ _ => by simp
      rw [← boolWalshSum_eq_sum_sign, hf0, hdot_sum, hcard32] at hsum_pt
      have h4_dot : (4 : ℤ) ∣ (if α = 0 then (32 : ℤ) else 0) - 32 := by
        by_cases hα : α = 0 <;> simp [hα]
      have hdiff : boolWalshSum f α - boolWalshSum f 0 =
          4 * (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0) +
          ((if α = 0 then (32 : ℤ) else 0) - 32) := by linarith only [hsum_pt]
      rw [hdiff]
      exact dvd_add (dvd_mul_right 4 _) h4_dot
    have hparseval : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) = 1024 := by
      simpa using sum_boolWalshSum_sq f
    by_cases hev : Even (boolHammingWeight f)
    · -- Even weight forces `4 ∣ W_f(α)` so `W_f(α)² ≤ 16`, contradicting `∑ W_f(α)² = 1024`.
      obtain ⟨m, hm⟩ := hev
      have h4w0 : (4 : ℤ) ∣ boolWalshSum f 0 := by
        rw [boolWalshSum_zero_eq, hm]
        exact ⟨8 - (m : ℤ), by omega⟩
      have hsq_le16 : ∀ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2 ≤ 16 := fun α => by
        have h4α : (4 : ℤ) ∣ boolWalshSum f α := by
          simpa using dvd_add (hw_mod4 α) h4w0
        obtain ⟨q, hq⟩ := h4α
        have hle6z : |boolWalshSum f α| ≤ 6 := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hw_le6 α
        rw [hq] at hle6z ⊢
        have hq_le : |q| ≤ 1 := by
          have h4q : 4 * |q| ≤ 6 := by simpa [abs_mul] using hle6z
          omega
        have hq_sq : q ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith only [hq_le, abs_nonneg q]
        rw [mul_pow]
        linarith only [hq_sq]
      have hsum_le : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) ≤
          ∑ _α : Fin 5 → ZMod 2, (16 : ℤ) := Finset.sum_le_sum fun α _ => hsq_le16 α
      have h512 : (∑ _α : Fin 5 → ZMod 2, (16 : ℤ)) = 512 := by
        simp [Fintype.card_pi, Fintype.card_fin]
      linarith only [hparseval, hsum_le, h512]
    · -- Odd weight forces `W_f(α)² ∈ {4, 36}`, pinning `∑ W_f(α)⁴ = 36,352 < 48,640`.
      have hodd : Odd (boolHammingWeight f) := Nat.not_even_iff_odd.mp hev
      obtain ⟨m, hm⟩ := hodd
      have hsq_val : ∀ α : Fin 5 → ZMod 2,
          boolWalshSum f α ^ 2 = 4 ∨ boolWalshSum f α ^ 2 = 36 := fun α => by
        have hmod : (4 : ℤ) ∣ boolWalshSum f α - 2 := by
          have h0 : (4 : ℤ) ∣ boolWalshSum f 0 - 2 := by
            rw [boolWalshSum_zero_eq, hm]
            exact ⟨7 - (m : ℤ), by omega⟩
          simpa [sub_eq_add_neg, add_assoc] using dvd_add (hw_mod4 α) h0
        obtain ⟨q, hq⟩ := hmod
        have hval : boolWalshSum f α = 4 * q + 2 := by linarith only [hq]
        have hle6z : |boolWalshSum f α| ≤ 6 := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hw_le6 α
        rw [hval] at hle6z ⊢
        have hq_range : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by
          rcases abs_cases (4 * q + 2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rcases hq_range with rfl | rfl | rfl | rfl <;> norm_num
      let A := univ.filter fun α : Fin 5 → ZMod 2 => boolWalshSum f α ^ 2 = 36
      have hsum_two : ∀ (g : (Fin 5 → ZMod 2) → ℤ) (a b : ℤ),
          (∀ α ∈ A, g α = a) → (∀ α ∈ Aᶜ, g α = b) →
          (∑ α : Fin 5 → ZMod 2, g α) = a * (A.card : ℤ) + b * (32 - (A.card : ℤ)) := by
        intro g a b ha hb
        rw [← Finset.sum_add_sum_compl A g, Finset.sum_congr rfl ha, Finset.sum_congr rfl hb,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ a,
          mul_comm _ b, Finset.card_compl]
        have hcard32 : Fintype.card (Fin 5 → ZMod 2) = 32 := by simp [Fintype.card_pi]
        have hAle : A.card ≤ 32 := hcard32 ▸ Finset.card_le_univ A
        rw [hcard32, Nat.cast_sub hAle, Nat.cast_ofNat]
      have hsum2 : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) =
          36 * (A.card : ℤ) + 4 * (32 - (A.card : ℤ)) :=
        hsum_two _ 36 4 (fun α hα => (mem_filter.mp hα).2)
          (fun α hα => (hsq_val α).resolve_right (by simpa [A] using hα))
      have hA28 : (A.card : ℤ) = 28 := by linarith only [hparseval, hsum2]
      have hsum4 : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4) = 36352 := by
        have h4 := hsum_two (fun α => boolWalshSum f α ^ 4) 1296 16
          (fun α hα => by nlinarith only [(mem_filter.mp hα).2])
          (fun α hα => by nlinarith only [(hsq_val α).resolve_right (by simpa [A] using hα)])
        rw [h4, hA28]
        norm_num
      -- Apply Titsworth's fourth-moment identity: every nonzero `u` satisfies `Δ u ^ 2 ≥ 16`.
      have htits := titsworth_fourth_moment f
      let Δ (u : Fin 5 → ZMod 2) : ℤ := ∑ x : Fin 5 → ZMod 2, zmod2Sign (f x + f (x + u))
      have hΔ0 : Δ 0 ^ 2 = 1024 := by
        simp [Δ, CharTwo.add_self_eq_zero, zmod2Sign_zero, Fintype.card_pi]
      have hΔ_nz : ∀ u : Fin 5 → ZMod 2, u ≠ 0 → 16 ≤ Δ u ^ 2 := fun u hu => by
        have hpt : ∀ x : Fin 5 → ZMod 2,
            zmod2Sign (f x + f (x + u)) =
              1 - 2 * (if f x ≠ 0 then (1 : ℤ) else 0) -
                2 * (if f (x + u) ≠ 0 then (1 : ℤ) else 0) +
                4 * (if f x ≠ 0 ∧ f (x + u) ≠ 0 then (1 : ℤ) else 0) := fun x => by
          rcases ZMod.eq_zero_or_one (f x) with h1 | h1 <;>
            rcases ZMod.eq_zero_or_one (f (x + u)) with h2 | h2 <;>
            simp [h1, h2, zmod2Sign, CharTwo.add_self_eq_zero]
        have hΔ_eq : Δ u = 32 - 4 * (boolHammingWeight f : ℤ) +
            4 * ((univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card : ℤ) := by
          dsimp only [Δ]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hcard32 : (∑ _x : Fin 5 → ZMod 2, (1 : ℤ)) = 32 := by
            simp [Fintype.card_pi, Fintype.card_fin]
          have hwt1 : (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 then (1 : ℤ) else 0) =
              (boolHammingWeight f : ℤ) := by
            rw [boolHammingWeight, Finset.card_filter, Nat.cast_sum]
            exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
          have hwt2 : (∑ x : Fin 5 → ZMod 2, if f (x + u) ≠ 0 then (1 : ℤ) else 0) =
              (boolHammingWeight f : ℤ) :=
            (Equiv.sum_comp (Equiv.addRight u)
              (fun x => if f x ≠ 0 then (1 : ℤ) else 0)).trans hwt1
          have hboth : (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 ∧ f (x + u) ≠ 0 then (1 : ℤ) else 0) =
              ((univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card : ℤ) := by
            simp [Finset.sum_boole]
          rw [hcard32, hwt1, hwt2, hboth]
          ring
        have hpair_even :
            Even (univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card := by
          refine Finset.even_card_of_involution (fun x => x + u) ?_ ?_ ?_
          · intro x hx
            rcases (mem_filter.mp hx).2 with ⟨h1, h2⟩
            have hxx : x + u + u = x := funext fun i => CharTwo.add_cancel_right (x i) (u i)
            exact mem_filter.mpr ⟨mem_univ _, h2, hxx.symm ▸ h1⟩
          · intro x _
            exact funext fun i => CharTwo.add_cancel_right (x i) (u i)
          · intro x _ hEq
            exact hu (add_left_cancel (hEq.trans (add_zero x).symm))
        obtain ⟨r, hr⟩ := hpair_even
        rw [hm, hr] at hΔ_eq
        have hfactor : Δ u = 4 * (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) := by omega
        have hs_ne : 8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ) ≠ 0 := by omega
        have hs_sq : 1 ≤ (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) ^ 2 := sq_pos_of_ne_zero hs_ne
        rw [hfactor, mul_pow]
        linarith only [hs_sq]
      have hsum_Δ : (1520 : ℤ) ≤ ∑ u : Fin 5 → ZMod 2, Δ u ^ 2 := by
        have hsplit : (∑ u : Fin 5 → ZMod 2, Δ u ^ 2) =
            Δ 0 ^ 2 + ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 :=
          (Finset.add_sum_erase univ (fun u => Δ u ^ 2) (mem_univ 0)).symm
        rw [hsplit, hΔ0]
        have hrest : (496 : ℤ) ≤ ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 := by
          calc (496 : ℤ) = ∑ _u ∈ univ.erase (0 : Fin 5 → ZMod 2), (16 : ℤ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ,
                  Fintype.card_pi]
                simp [Fintype.card_fin]
            _ ≤ ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 :=
                Finset.sum_le_sum fun u hu => hΔ_nz u (Finset.mem_erase.mp hu).1
        linarith only [hrest]
      have hge48640 : (48640 : ℤ) ≤ ∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4 := by
        rw [htits]
        change (48640 : ℤ) ≤ (2 : ℤ) ^ 5 * ∑ u : Fin 5 → ZMod 2, Δ u ^ 2
        linarith only [hsum_Δ]
      linarith only [hsum4, hge48640]
  exact ⟨hr1, hr3, hr5⟩

end

end Cslib.BooleanAnalysis.DicksonBent
