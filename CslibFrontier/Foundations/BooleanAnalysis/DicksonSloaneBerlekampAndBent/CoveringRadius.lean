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
* `Cslib.BooleanAnalysis.DicksonBent.titsworth_fourth_moment`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_one`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_three`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_five`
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
  have h2 := boolWalshSum_zero_eq (fun x => f x + dotProduct x α + c)
  rw [boolWalshSum_add_affine_zero f α c] at h2
  have hwt : boolHammingWeight (fun x => f x + dotProduct x α + c) =
      (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card := by
    unfold boolHammingWeight
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    refine ⟨fun hne heq => hne (by
        rw [heq]
        calc dotProduct x α + c + dotProduct x α + c
            = (dotProduct x α + dotProduct x α) + (c + c) := by ring
          _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]),
      fun hne h0 => hne (CharTwo.add_eq_zero.mp (by rwa [← add_assoc]))⟩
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
      refine le_antisymm (Finset.sup_le fun α _ =>
          if h0 : boolWalshSum f₀ α = 0 then by simp [h0] else (habs_eq α h0).le) ?_
      obtain ⟨α, hα⟩ := Finset.card_pos.mp (hf₀_card.symm ▸ Nat.pow_pos (by omega : 0 < 2))
      rw [← habs_eq α (mem_filter.mp hα).2]
      exact Finset.le_sup (f := fun β => (boolWalshSum f₀ β).natAbs) (mem_univ α)
    omega
  have hlower : 2 ^ (2 * k) - 2 ^ k ≤ rm1CoveringRadius (2 * k + 1) :=
    hf₀_dist ▸ Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_univ f₀)
  -- Step 2: Every quadratic function on `2 * k + 1` bits has `rm1Dist f ≤ 2 ^ (2 * k) - 2 ^ k`.
  have hquad_sup : (univ.filter fun f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2).sup rm1Dist = 2 ^ (2 * k) - 2 ^ k := by
    refine le_antisymm (Finset.sup_le fun f hf => ?_)
      (hf₀_dist ▸ Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_filter.mpr ⟨mem_univ _, hf₀_deg⟩))
    have hdeg := (mem_filter.mp hf).2
    obtain ⟨⟨h, ε, c⟩, ⟨hv, heq⟩, _⟩ := existsUnique_dicksonNormalForm f hdeg
    obtain ⟨hrank, _, _⟩ := dickson_invariants_and_weight hdeg hv heq
    obtain ⟨_, hspec_card, hspec_sq, _⟩ := quadratic_boolWalshSum_spectrum hdeg hrank
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (hspec_card.symm ▸ Nat.pow_pos (by omega : 0 < 2))
    have habs_ge : 2 ^ (k + 1) ≤ (boolWalshSum f α).natAbs :=
      pow_le_natAbs_of_two_mul_pow_le_sq (by
        rw [hspec_sq α (mem_filter.mp hα).2]
        exact pow_le_pow_right₀ (by omega) (by omega))
    have hsup_ge :=
      habs_ge.trans (Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega
  -- Step 3: Strict Parseval upper bound using parity of `2 * k + 1` and evenness of `W_f(α)`.
  have hupper : 2 ^ (2 * k - 1) + 1 ≤ (2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1)) ^ 2 := by
    obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
      (univ : Finset ((Fin (2 * k + 1) → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist (2 * k + 1))
    rw [show rm1CoveringRadius (2 * k + 1) = rm1Dist f from hf_eq]
    obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have hnat_ge : 2 ^ (2 * k + 1) ≤ (boolWalshSum f α).natAbs ^ 2 := by
      have hα' : (2 : ℤ) ^ (2 * k + 1) ≤ ((boolWalshSum f α).natAbs : ℤ) ^ 2 := by
        rwa [Int.natAbs_sq]
      exact_mod_cast hα'
    have hstrict : 2 ^ (2 * k + 1) < (boolWalshSum f α).natAbs ^ 2 :=
      lt_of_le_of_ne hnat_ge fun heq => by
        obtain ⟨t, ht⟩ := even_of_sq_eq_two_pow heq.symm
        omega
    have h2dvd : (2 : ℤ) ∣ boolWalshSum f α := by
      have hpair := rm1Dist_pair_walsh f α 0
      simp only [zmod2Sign_zero, one_mul] at hpair
      have h2pow : (2 : ℤ) ^ (2 * k + 1) = 2 * (2 : ℤ) ^ (2 * k) := by
        rw [pow_succ]
        ring
      refine ⟨(2 : ℤ) ^ (2 * k) -
        ((univ.filter fun x : Fin (2 * k + 1) → ZMod 2 => f x ≠ dotProduct x α + 0).card : ℤ),
        by linarith only [hpair, h2pow]⟩
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2dvd)
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    rw [h2_2k1] at hrel
    have hsup_ge :
        2 * m ≤ univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f β).natAbs) :=
      hm ▸ Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
    have hm_sq : 2 ^ (2 * k - 1) + 1 ≤ m ^ 2 := by
      have h4pow : 2 ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, pow_add]
        ring
      have h2m : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      rw [hm, h4pow, h2m] at hstrict
      omega
    exact hm_sq.trans (Nat.pow_le_pow_left (by omega : m ≤ 2 ^ (2 * k) - rm1Dist f) 2)
  exact ⟨hlower, hupper, hquad_sup⟩

/-! ### Titsworth's fourth-moment identity and Berlekamp–Welch `n = 1, 3, 5` theorem -/

/-- **Titsworth's fourth-moment identity:** `∑ α, W_f(α)⁴ = 2ⁿ ∑ u, Δ_f(u)²`, relating the fourth
Walsh–Hadamard moment of a Boolean function `f` to the squared autocorrelation spectrum. -/
theorem titsworth_fourth_moment {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4) =
      (2 : ℤ) ^ n * ∑ u : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, if f x + f (x + u) = 0 then (1 : ℤ) else -1) ^ 2 := by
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

private theorem rm1CoveringRadius_odd_le {k m : ℕ} (hk : 1 ≤ k) (hm : m < 2 ^ (2 * k))
    (hsq_lt : (2 ^ (2 * k) - (m + 1)) ^ 2 < 2 ^ (2 * k - 1) + 1) :
    rm1CoveringRadius (2 * k + 1) ≤ m := by
  obtain ⟨_, hp, _⟩ := rm1CoveringRadius_odd_pincer hk
  have hle_half : rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) := Finset.sup_le fun f _ => by
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    have h2 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ, mul_comm]
    omega
  by_contra hgt
  have hsq := Nat.pow_le_pow_left
    (by omega : 2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) - (m + 1)) 2
  omega

private theorem four_dvd_boolWalshSum_sub_zero {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    (4 : ℤ) ∣ boolWalshSum f α - boolWalshSum f 0 := by
  have hpt : ∀ x : Fin n → ZMod 2,
      zmod2Sign (f x + dotProduct x α) - zmod2Sign (f x) - zmod2Sign (dotProduct x α) + 1 =
        4 * if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0 := fun x => by
    rcases ZMod.eq_zero_or_one (f x) with h1 | h1 <;>
      rcases ZMod.eq_zero_or_one (dotProduct x α) with h2 | h2 <;>
      simp [h1, h2, zmod2Sign, CharTwo.add_self_eq_zero]
  have hsum_pt := Finset.sum_congr rfl fun x (_ : x ∈ univ) => hpt x
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
  have hcard : (∑ _x : Fin n → ZMod 2, (1 : ℤ)) = (2 : ℤ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have hdot := sum_zmod2Sign_dotProduct α
  have hf0 : (∑ x : Fin n → ZMod 2, zmod2Sign (f x)) = boolWalshSum f 0 := by
    rw [boolWalshSum_eq_sum_sign]
    exact sum_congr rfl fun _ _ => by simp
  rw [← boolWalshSum_eq_sum_sign, hf0, hdot, hcard] at hsum_pt
  have h4n : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
    simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using pow_dvd_pow (2 : ℤ) hn
  have h4_dot : (4 : ℤ) ∣ (if α = 0 then (2 : ℤ) ^ n else 0) - (2 : ℤ) ^ n := by
    by_cases hα : α = 0 <;> simp [hα, h4n]
  rw [show boolWalshSum f α - boolWalshSum f 0 =
      4 * (∑ x : Fin n → ZMod 2, if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0) +
      ((if α = 0 then (2 : ℤ) ^ n else 0) - (2 : ℤ) ^ n) by linarith only [hsum_pt]]
  exact dvd_add (dvd_mul_right 4 _) h4_dot

/-- Exact covering radius of `RM(1, 1)`: every 1-bit Boolean function is affine, so
`rm1CoveringRadius 1 = 0`. -/
theorem rm1CoveringRadius_one : rm1CoveringRadius 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun f _ => ?_)
  let α : Fin 1 → ZMod 2 := fun _ => f (fun _ => 1) + f 0
  have hle : rm1Dist f ≤ (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x α + f 0).card :=
    Finset.inf'_le (f := fun p : (Fin 1 → ZMod 2) × ZMod 2 =>
      (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
      (mem_univ (α, f 0))
  have hemp : (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x α + f 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    rw [not_not]
    rcases ZMod.eq_zero_or_one (x 0) with hx0 | hx1
    · rw [show x = 0 from funext (Fin.forall_fin_one.mpr hx0)]
      simp
    · rw [show x = fun _ => 1 from funext (Fin.forall_fin_one.mpr hx1)]
      simp [dotProduct, α, CharTwo.add_cancel_right]
  rwa [hemp, Finset.card_empty] at hle

/-- Exact covering radius of `RM(1, 3)`: `rm1CoveringRadius 3 = 2`. -/
theorem rm1CoveringRadius_three : rm1CoveringRadius 3 = 2 := by
  have hlo : 2 ≤ rm1CoveringRadius 3 := by
    simpa only [show 2 * 1 + 1 = 3 by omega, show 2 ^ (2 * 1) - 2 ^ 1 = 2 by decide] using
      (rm1CoveringRadius_odd_pincer (k := 1) (le_refl 1)).1
  have hhi : rm1CoveringRadius 3 ≤ 2 := by
    simpa only [show 2 * 1 + 1 = 3 by omega] using
      rm1CoveringRadius_odd_le (k := 1) (m := 2) (le_refl 1) (by decide) (by decide)
  omega

/-- **Berlekamp–Welch theorem (1972):** exact covering radius `rm1CoveringRadius 5 = 12` of
`RM(1, 5)`, ruling out distance `13` via Titsworth's fourth-moment identity. -/
theorem rm1CoveringRadius_five : rm1CoveringRadius 5 = 12 := by
  have hlo : 12 ≤ rm1CoveringRadius 5 := by
    simpa only [show 2 * 2 + 1 = 5 by omega, show 2 ^ (2 * 2) - 2 ^ 2 = 12 by decide] using
      (rm1CoveringRadius_odd_pincer (k := 2) (by omega)).1
  have hle13 : rm1CoveringRadius 5 ≤ 13 := by
    simpa only [show 2 * 2 + 1 = 5 by omega] using
      rm1CoveringRadius_odd_le (k := 2) (m := 13) (by omega) (by decide) (by decide)
  by_contra hne
  obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
    (univ : Finset ((Fin 5 → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist 5)
  have hdist13 : rm1Dist f = 13 := by
    change rm1CoveringRadius 5 = rm1Dist f at hf_eq
    omega
  have hw_le6 : ∀ α : Fin 5 → ZMod 2, |boolWalshSum f α| ≤ 6 := fun α => by
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    have hle := Finset.le_sup
      (f := fun β : Fin 5 → ZMod 2 => (boolWalshSum f β).natAbs) (mem_univ α)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : (boolWalshSum f α).natAbs ≤ 6)
  have hparseval : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) = 1024 := by
    simpa using sum_boolWalshSum_sq f
  by_cases hev : Even (boolHammingWeight f)
  · obtain ⟨m, hm⟩ := hev
    have h4w0 : (4 : ℤ) ∣ boolWalshSum f 0 := by
      rw [boolWalshSum_zero_eq, hm]
      exact ⟨8 - (m : ℤ), by omega⟩
    have hsq_le16 : ∀ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2 ≤ 16 := fun α => by
      obtain ⟨q, hq⟩ := dvd_add (four_dvd_boolWalshSum_sub_zero (by omega) f α) h4w0
      have hval : boolWalshSum f α = 4 * q := by linarith only [hq]
      have h4q : 4 * |q| ≤ 6 := by simpa [hval, abs_mul] using hw_le6 α
      have hq1 : |q| ≤ 1 := by omega
      have hq_sq : q ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith only [hq1, abs_nonneg q]
      rw [hval, mul_pow]
      linarith only [hq_sq]
    have hsum_le : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) ≤ 512 :=
      (Finset.sum_le_sum fun α _ => hsq_le16 α).trans_eq
        (by simp [Fintype.card_pi, Fintype.card_fin])
    linarith only [hparseval, hsum_le]
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    have hsq_val : ∀ α : Fin 5 → ZMod 2,
        boolWalshSum f α ^ 2 = 4 ∨ boolWalshSum f α ^ 2 = 36 := fun α => by
      have h0 : (4 : ℤ) ∣ boolWalshSum f 0 - 2 := by
        rw [boolWalshSum_zero_eq, hm]
        exact ⟨7 - (m : ℤ), by omega⟩
      obtain ⟨q, hq⟩ := dvd_add (four_dvd_boolWalshSum_sub_zero (by omega) f α) h0
      have hval : boolWalshSum f α = 4 * q + 2 := by linarith only [hq]
      have hle6z := hval ▸ hw_le6 α
      have hq_range : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by
        rcases abs_cases (4 * q + 2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hval]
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
      rw [hcard32, Nat.cast_sub (hcard32 ▸ Finset.card_le_univ A), Nat.cast_ofNat]
    have hsum2 := hsum_two (fun α => boolWalshSum f α ^ 2) 36 4
      (fun α hα => (mem_filter.mp hα).2)
      (fun α hα => (hsq_val α).resolve_right (by simpa [A] using hα))
    have hsum4 : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4) = 36352 := by
      have h4 := hsum_two (fun α => boolWalshSum f α ^ 4) 1296 16
        (fun α hα => by nlinarith only [(mem_filter.mp hα).2])
        (fun α hα => by nlinarith only [(hsq_val α).resolve_right (by simpa [A] using hα)])
      linarith only [h4, hparseval, hsum2]
    let Δ (u : Fin 5 → ZMod 2) : ℤ := ∑ x : Fin 5 → ZMod 2, zmod2Sign (f x + f (x + u))
    have hΔ0 : Δ 0 ^ 2 = 1024 := by
      simp [Δ, CharTwo.add_self_eq_zero, zmod2Sign_zero, Fintype.card_pi]
    have hΔ_ge16 : ∀ u : Fin 5 → ZMod 2, u ≠ 0 → (16 : ℤ) ≤ Δ u ^ 2 := fun u hu => by
      have hpt : ∀ x : Fin 5 → ZMod 2,
          zmod2Sign (f x + f (x + u)) = 1 - 2 * (if f x ≠ 0 then (1 : ℤ) else 0) -
            2 * (if f (x + u) ≠ 0 then (1 : ℤ) else 0) +
            4 * (if f x ≠ 0 ∧ f (x + u) ≠ 0 then (1 : ℤ) else 0) := fun x => by
        rcases ZMod.eq_zero_or_one (f x) with h1 | h1 <;>
          rcases ZMod.eq_zero_or_one (f (x + u)) with h2 | h2 <;>
          simp [h1, h2, zmod2Sign, CharTwo.add_self_eq_zero]
      have hwt1 : (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 then (1 : ℤ) else 0) =
          (boolHammingWeight f : ℤ) := by
        rw [boolHammingWeight, Finset.card_filter, Nat.cast_sum]
        exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
      have hwt2 : (∑ x : Fin 5 → ZMod 2, if f (x + u) ≠ 0 then (1 : ℤ) else 0) =
          (boolHammingWeight f : ℤ) :=
        (Equiv.sum_comp (Equiv.addRight u) (fun x => if f x ≠ 0 then (1 : ℤ) else 0)).trans hwt1
      have hΔ_eq : Δ u = 32 - 4 * (boolHammingWeight f : ℤ) +
          4 * ((univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card : ℤ) := by
        dsimp only [Δ]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hwt1, hwt2, Finset.sum_boole]
        have hcard : (∑ _x : Fin 5 → ZMod 2, (1 : ℤ)) = 32 := by simp [Fintype.card_pi]
        rw [hcard]
        ring
      have hpair_even :
          Even (univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card :=
        Finset.even_card_of_involution (fun x => x + u)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2, by
            have hxx : x + u + u = x := funext fun i => CharTwo.add_cancel_right (x i) (u i)
            exact hxx.symm ▸ (mem_filter.mp hx).2.1⟩)
          (fun x _ => funext fun i => CharTwo.add_cancel_right (x i) (u i))
          fun x _ hEq => hu (add_left_cancel (hEq.trans (add_zero x).symm))
      obtain ⟨r, hr⟩ := hpair_even
      have hfactor : Δ u = 4 * (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) := by
        rw [hΔ_eq, hm, hr]
        push_cast
        ring
      have hne0 : (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) ≠ 0 := by omega
      have hs_sq : 1 ≤ (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) ^ 2 := sq_pos_of_ne_zero hne0
      rw [hfactor, mul_pow]
      linarith only [hs_sq]
    have hsum_Δ : (1520 : ℤ) ≤ ∑ u : Fin 5 → ZMod 2, Δ u ^ 2 := by
      rw [← Finset.add_sum_erase univ (fun u => Δ u ^ 2) (mem_univ 0), hΔ0]
      have h496 : (496 : ℤ) = ∑ _u ∈ univ.erase (0 : Fin 5 → ZMod 2), (16 : ℤ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ,
          Fintype.card_pi]
        simp [Fintype.card_fin]
      have hrest : (496 : ℤ) ≤ ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 :=
        h496.trans_le (Finset.sum_le_sum fun u hu => hΔ_ge16 u (Finset.mem_erase.mp hu).1)
      linarith only [hrest]
    have htits := titsworth_fourth_moment f
    change (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4) = (2 : ℤ) ^ 5 * ∑ u, Δ u ^ 2 at htits
    linarith only [hsum4, htits, hsum_Δ]

/-- **Exact odd covering radii for `n = 1, 3, 5` (including Berlekamp–Welch 1972 at `n = 5`).** -/
theorem rm1CoveringRadius_one_three_five :
    rm1CoveringRadius 1 = 0 ∧ rm1CoveringRadius 3 = 2 ∧ rm1CoveringRadius 5 = 12 :=
  ⟨rm1CoveringRadius_one, rm1CoveringRadius_three, rm1CoveringRadius_five⟩

end

end Cslib.BooleanAnalysis.DicksonBent
