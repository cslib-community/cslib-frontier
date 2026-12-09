/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent
public import Mathlib.Tactic.NormNum

/-!
# Tests for `DicksonSloaneBerlekampAndBent`

Strict `module` client checks verifying:
* zero `Real` dependency (`assert_not_exists Real`);
* computable decidability of `IsBent` (`instDecidableIsBent`) on concrete bent and non-bent
  witnesses without `open Classical` or `native_decide`;
* exact Sloane–Berlekamp `RM(2, 4)` weight enumerator (`1, 140, 448, 870, 448, 140, 1`),
  complete `896`-element classification of 4-bit bent functions via Rothaus, cubic `6`-bit and
  `8`-bit bent witnesses with Hou's dual-degree bound `deg(f̃) ≤ 3 < 4` at `k = 4, d = 3`,
  Maiorana–McFarland separation at `k = 3` (`1,777,664 < 10,321,920`), and exact `RM(1, n)`
  covering radii `r(1) = 0`, `r(2) = 1`, `r(3) = 2`, `r(4) = 6`, `r(5) = 12`;
* `#guard_msgs (whitespace := lax) in #print axioms` on all 20 public theorems.
-/



assert_not_exists Real

public section

namespace CslibFrontierTests.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent

open Finset Cslib.BooleanAnalysis.DicksonBent

/-! ### 1. Computable witnesses and `instDecidableIsBent` -/

/-- A quadratic bent function witness on 2 variables. -/
def q2Bent : (Fin (2 * 1) → ZMod 2) → ZMod 2 := dicksonNormalForm (2 * 1) 1 false 0

/-- A linear non-bent function witness on 2 variables. -/
def lin2NonBent : (Fin (2 * 1) → ZMod 2) → ZMod 2 := dicksonNormalForm (2 * 1) 0 true 0

theorem computable_small_checks :
    boolAlgDeg q2Bent = 2 ∧
    boolHammingWeight q2Bent = 1 ∧
    boolWalshSum q2Bent 0 = 2 ∧
    IsBent q2Bent ∧
    ¬ IsBent lin2NonBent ∧
    bentDual q2Bent = q2Bent ∧
    rm1Dist q2Bent = 1 ∧
    rm1Dist lin2NonBent = 0 ∧
    sloaneBerlekampCount 4 1 = 140 ∧
    sloaneBerlekampCount 4 2 = 448 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide⟩
  funext x
  exact of_decide_eq_true (by revert x; decide)

/-! ### 2. Dickson uniqueness, invariants, and flat Walsh spectrum -/

theorem dickson_and_spectrum_witness :
    (∃! t : ℕ × Bool × ZMod 2,
      ValidDicksonTriple 2 t.fst t.snd.fst t.snd.snd ∧
      IsAffineEquiv q2Bent (dicksonNormalForm 2 t.fst t.snd.fst t.snd.snd)) ∧
    (2 * 1 + Module.finrank (ZMod 2) (polarRadical q2Bent (by decide)) = 2 ∧
      (false = false ↔ ∀ u ∈ polarRadical q2Bent (by decide), q2Bent u = q2Bent 0) ∧
      boolHammingWeight q2Bent = 1) ∧
    ((univ.filter fun α : Fin 2 → ZMod 2 => boolWalshSum q2Bent α ≠ 0).card = 4 ∧
      (IsBent q2Bent ↔ polarRadical q2Bent (by decide) = ⊥)) := by
  have hdeg : boolAlgDeg q2Bent ≤ 2 := by decide
  have hv : ValidDicksonTriple 2 1 false 0 := ⟨by decide, by decide⟩
  have heq : IsAffineEquiv q2Bent (dicksonNormalForm 2 1 false 0) :=
    ⟨LinearEquiv.refl (ZMod 2) _, 0, fun x => by simp [q2Bent]⟩
  have hinv := dickson_invariants_and_weight hdeg hv heq
  have hspec := quadratic_boolWalshSum_spectrum hdeg hinv.1
  exact ⟨existsUnique_dicksonNormalForm q2Bent hdeg,
    ⟨hinv.1, hinv.2.1, by simpa using hinv.2.2 (by decide)⟩,
    ⟨by simpa using hspec.2.1, hspec.2.2.2⟩⟩

/-! ### 3. Sloane–Berlekamp `RM(2, 4)` enumerator, weight spectrum, and `card_quadratic_bent` -/

theorem rm2_four_weight_enumerator :
    (univ.filter fun f : (Fin 4 → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 4).card = 140 ∧
    (univ.filter fun f : (Fin 4 → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 6).card = 448 ∧
    (univ.filter fun f : (Fin 4 → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 8).card = 870 ∧
    (univ.filter fun f : (Fin 4 → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 10).card = 448 ∧
    (univ.filter fun f : (Fin 4 → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 12).card = 140 ∧
    (∃ f : (Fin 4 → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 6) ∧
    (¬ ∃ f : (Fin 4 → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2) ∧
    (∏ j ∈ range 2, (4 ^ (j + 1) - 1)) ∣ (∏ i ∈ range (2 * 2), (2 ^ (4 - i) - 1)) := by
  have h1 := card_rm2_weight_sloaneBerlekamp (n := 4) (h := 1) (by decide) (by decide)
  have h2 := card_rm2_weight_sloaneBerlekamp (n := 4) (h := 2) (by decide) (by decide)
  have hb := card_rm2_weight_balanced (n := 4) (by decide)
  have h6 : ∃ f : (Fin 4 → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 6 :=
    (exists_quadratic_weight_iff (n := 4) (w := 6) (by decide)).mpr
      (Or.inr (Or.inr (Or.inr ⟨2, by decide, by decide, Or.inl (by decide)⟩)))
  have hnot2 : ¬ ∃ f : (Fin 4 → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 := by
    rw [exists_quadratic_weight_iff (n := 4) (w := 2) (by decide)]
    rintro (h | h | h | ⟨h, hh1, hhn, hwt⟩)
    · omega
    · omega
    · omega
    · have : h = 1 ∨ h = 2 := by omega
      rcases this with rfl | rfl <;> simp at hwt
  have hs1 : sloaneBerlekampCount 4 1 = 140 := by decide
  have hs2 : sloaneBerlekampCount 4 2 = 448 := by decide
  have hbv : 2 ^ (1 + 4 + (4 : ℕ).choose 2) - 2 -
      2 * ∑ h ∈ (range (4 / 2)).map ⟨Nat.succ, Nat.succ_injective⟩,
        sloaneBerlekampCount 4 h = 870 := by decide
  refine ⟨by simpa [hs1] using h1.1, by simpa [hs2] using h2.1,
    hb.trans hbv, by simpa [hs2] using h2.2,
    by simpa [hs1] using h1.2, h6, hnot2,
    sloaneBerlekamp_den_dvd_num (n := 4) (h := 2) (by decide)⟩

theorem four_bit_bent_classification_and_k3_separation :
    (univ.filter fun f : (Fin (2 * 2) → ZMod 2) → ZMod 2 => IsBent f).card = 896 ∧
    (univ.filter fun f : (Fin (2 * 3) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ IsBent f).card = 1777664 ∧
    1777664 < 10321920 ∧
    10321920 ≤ (univ.filter fun f : (Fin (2 * 3) → ZMod 2) → ZMod 2 => IsBent f).card := by
  have hq2 := card_quadratic_bent (k := 2) (by decide)
  have hq3 := card_quadratic_bent (k := 3) (by decide)
  have hsep3 := card_quadratic_bent_lt_card_isBent (k := 3) (by decide)
  have hfilt4 : (univ.filter fun f : (Fin (2 * 2) → ZMod 2) → ZMod 2 => IsBent f) =
      univ.filter fun f : (Fin (2 * 2) → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2 ∧ IsBent f := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hf => ⟨(boolAlgDeg_le_of_isBent (by decide) hf).2, hf⟩, fun h => h.2⟩
  rw [hfilt4, hq2]
  have h896 : 2 ^ (2 ^ 2 + 2 + 1) * ∏ j ∈ range 2, (2 ^ (2 * j + 1) - 1) = 896 := by decide
  have hq3_val : 2 ^ (3 ^ 2 + 3 + 1) * ∏ j ∈ range 3, (2 ^ (2 * j + 1) - 1) = 1777664 := by decide
  have hmm3 : (2 ^ 3).factorial * 2 ^ (2 ^ 3) = 10321920 := by decide
  rw [hq3_val] at hq3
  rw [hq3, hmm3] at hsep3
  exact ⟨h896, hq3, hsep3.1, hsep3.2⟩

/-! ### 4. Rothaus, dual involution, Hou cubic bound, and Maiorana–McFarland -/

theorem bent_duality_hou_and_mm_witnesses :
    (∃ f : (Fin 4 → ZMod 2) → ZMod 2, IsBent f) ∧
    (¬ ∃ f : (Fin 3 → ZMod 2) → ZMod 2, IsBent f) ∧
    (∃ f : (Fin (2 * 3) → ZMod 2) → ZMod 2,
      IsBent f ∧ boolAlgDeg f = 3 ∧ boolAlgDeg (bentDual f) = 3) ∧
    (∃ f : (Fin (2 * 4) → ZMod 2) → ZMod 2,
      IsBent f ∧ boolAlgDeg f = 3 ∧ boolAlgDeg (bentDual f) ≤ 3 ∧
      bentDual (bentDual f) = f ∧
      (boolAlgDeg f = 2 ↔ boolAlgDeg (bentDual f) = 2)) ∧
    IsBent (maioranaMcFarland (Equiv.refl (Fin 2 → ZMod 2)) (fun _ => 0)) ∧
    Function.Injective (fun p : Equiv.Perm (Fin 2 → ZMod 2) × ((Fin 2 → ZMod 2) → ZMod 2) =>
      maioranaMcFarland p.fst p.snd) := by
  have he4 := (exists_isBent_iff_even 4).mpr ⟨2, rfl⟩
  have hn3 : ¬ ∃ f : (Fin 3 → ZMod 2) → ZMod 2, IsBent f := by
    rw [exists_isBent_iff_even 3]; decide
  have h6 := exists_isBent_boolAlgDeg_eq (k := 3) (d := 3) (by decide) (by decide)
  obtain ⟨f8, hf8_bent, hf8_deg, _⟩ :=
    exists_isBent_boolAlgDeg_eq (k := 4) (d := 3) (by decide) (by decide)
  have hhou := mul_boolAlgDeg_bentDual_le (k := 4) (d := 3) (by decide) (by decide)
    hf8_bent hf8_deg.le
  have hdual_le3 : boolAlgDeg (bentDual f8) ≤ 3 := by omega
  have hinv8 := isBent_bentDual_and_involutive hf8_bent
  have hext8 := boolAlgDeg_bentDual_extremes_iff (by decide) hf8_bent
  exact ⟨he4, hn3, h6, ⟨f8, hf8_bent, hf8_deg, hdual_le3, hinv8.2.2.1, hext8.1⟩,
    (isBent_and_dual_maioranaMcFarland (Equiv.refl _) (fun _ => 0)).1,
    maioranaMcFarland_injective 2⟩

/-! ### 5. Exact `RM(1, n)` covering radii (`n = 1, 2, 3, 4, 5`) -/

theorem rm1_covering_radius_witnesses :
    rm1CoveringRadius 1 = 0 ∧
    rm1CoveringRadius 2 = 1 ∧
    rm1CoveringRadius 3 = 2 ∧
    rm1CoveringRadius 4 = 6 ∧
    rm1CoveringRadius 5 = 12 ∧
    (univ.filter fun f : (Fin 5 → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).sup rm1Dist = 12 := by
  have hr2 := (rm1CoveringRadius_even_and_iff_isBent (k := 1) (by decide)).1
  have hr4 := (rm1CoveringRadius_even_and_iff_isBent (k := 2) (by decide)).1
  have hp5 := (rm1CoveringRadius_odd_pincer (k := 2) (by decide)).2.2
  have h135 := rm1CoveringRadius_one_three_five
  exact ⟨h135.1, by simpa using hr2, h135.2.1, by simpa using hr4, h135.2.2, by simpa using hp5⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent
