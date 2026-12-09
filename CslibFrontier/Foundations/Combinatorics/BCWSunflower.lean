/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.ImprovedSunflower
public import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
public import CslibFrontier.Foundations.Combinatorics.Sunflower.RaoRobustSunflower
public import CslibFrontier.Init

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Valued Spread Bridge and Domination Over `ImprovedSunflower`

Bridges the pure-`ℚ`, zero-`Real` coding-fragmentation sunflower thresholds
`Cslib.SetFamily.raoSunflowerBase` (`≤ (5 r - 1) (⌊log₂ w⌋ + 1)`) from
`CslibFrontier.Foundations.Combinatorics.Sunflower.RaoRobustSunflower` and
`Cslib.SetFamily.ratSunflowerBase` (`≤ 18 r (⌊log₂ w⌋ + 1)`) from
`CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound` (after
[Rao2020], [BellChueluechaWarnke2021], [FrankstonKahnNarayananPark2021], and [ParkPham2024]) to
the `ℝ`-valued spreadness and Shannon-entropy sunflower API of `ImprovedSunflower`:

1. **Pairwise-disjoint extraction on `Cslib.IsSpread`:** Any nonempty
   `(raoSunflowerBase r w : ℝ)`-spread family of nonempty sets of size at most `w` on an arbitrary
   ground type `α` contains `r` pairwise disjoint sets
   (`Cslib.exists_pairwiseDisjoint_of_raoSunflowerBase`).
2. **Strict pointwise and asymptotic domination over `ImprovedSunflower`:** `ratSunflowerBase r w`
   (and hence also `raoSunflowerBase r w < ratSunflowerBase r w`) strictly beats
   `Cslib.spreadThreshold r w` for all `1 ≤ r` and all `w`, its `w`-th power strictly beats
   `Cslib.improvedSunflowerBound r w` for all `1 ≤ r`, `1 ≤ w`, and `ratSunflowerBase r w` beats
   `Cslib.spreadThreshold r w` by any constant multiplier `C` for sufficiently large `w`.

## Main results

* `Cslib.exists_pairwiseDisjoint_of_raoSunflowerBase`: `r` pairwise disjoint sets in any nonempty
  `(raoSunflowerBase r w : ℝ)`-spread family of nonempty sets of size at most `w`.
* `Cslib.ratSunflowerBase_lt_spreadThreshold`: strict pointwise domination
  `ratSunflowerBase r w < Cslib.spreadThreshold r w` (`1 ≤ r`).
* `Cslib.ratSunflowerBase_pow_lt_improvedSunflowerBound`: strict pointwise domination
  `(ratSunflowerBase r w) ^ w < Cslib.improvedSunflowerBound r w` (`1 ≤ r`, `1 ≤ w`).
* `Cslib.ratSunflowerBase_mul_lt_spreadThreshold_eventually`: asymptotic `log log`-factor
  separation `C * ratSunflowerBase r w < Cslib.spreadThreshold r w` for large `w`.

## References

* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024]
* [K. Frankston, J. Kahn, B. Narayanan, J. Park, *Thresholds versus fractional
  expectation-thresholds*][FrankstonKahnNarayananPark2021]
* [T. Bell, S. Chueluecha, L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [A. Rao, *Coding for Sunflowers*][Rao2020]
* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
-/

public section

namespace Cslib

open Finset Cslib.SetFamily

section BCWSunflower

/-- **Sharpened `log log`-Free Pairwise-Disjoint Extraction (`ℝ`-spread bridge)** (after
[BellChueluechaWarnke2021], [Rao2020], [ParkPham2024]): every nonempty
`(raoSunflowerBase r w : ℝ)`-spread family of nonempty finite sets of size at most `w` on an
arbitrary ground type `α` contains `r` pairwise disjoint sets. -/
theorem exists_pairwiseDisjoint_of_raoSunflowerBase {α : Type*} [DecidableEq α] {r w : ℕ}
    {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hFpos : ∀ S ∈ F, S.Nonempty) (hFw : ∀ S ∈ F, S.card ≤ w)
    (hsp : IsSpread (raoSunflowerBase r w : ℝ) F) :
    ∃ D ⊆ F, D.card = r ∧ (D : Set (Finset α)).Pairwise Disjoint :=
  exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase hFne hFpos hFw fun T => by
    exact_mod_cast hsp T

/-! ### Strict Pointwise and Asymptotic Domination Over `ImprovedSunflower` -/

private theorem log_add_one_le_alwz_s {r : ℕ} (hr : 1 ≤ r) (w : ℕ) :
    Nat.log 2 w + 1 ≤ Nat.clog 2 (2 * r * max 1 w) := by
  have hpow : 2 ^ (Nat.log 2 w + 1) ≤ 2 * r * max 1 w := by
    rcases w with _ | w'
    · rw [Nat.log_zero_right, zero_add, pow_one, max_eq_left (Nat.zero_le 1), mul_one]
      omega
    · have h1 : 2 ^ (Nat.log 2 (w' + 1) + 1) ≤ 2 * (w' + 1) := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero w'))
      have h2 : 2 * (w' + 1) ≤ 2 * r * max 1 (w' + 1) := by
        rw [max_eq_right (Nat.succ_pos w')]
        nlinarith
      exact h1.trans h2
  calc Nat.log 2 w + 1
      = Nat.clog 2 (2 ^ (Nat.log 2 w + 1)) := (Nat.clog_pow 2 _ one_lt_two).symm
    _ ≤ Nat.clog 2 (2 * r * max 1 w) := Nat.clog_mono_right 2 hpow

private theorem ratSunflowerBase_mul_clog_le_spreadThreshold {r : ℕ} (hr : 1 ≤ r) (w : ℕ) :
    Nat.clog 2 (4 * r * max 1 (Nat.clog 2 (2 * r * max 1 w))) * ratSunflowerBase r w ≤
      spreadThreshold r w := by
  set s : ℕ := Nat.clog 2 (2 * r * max 1 w)
  have hle32 : ratSunflowerBase r w ≤ 32 * r * s :=
    (ratSunflowerBase_le_eighteen_mul hr w).trans
      (Nat.mul_le_mul (by omega : 18 * r ≤ 32 * r) (log_add_one_le_alwz_s hr w))
  calc Nat.clog 2 (4 * r * max 1 s) * ratSunflowerBase r w
      ≤ Nat.clog 2 (4 * r * max 1 s) * (32 * r * s) := Nat.mul_le_mul_left _ hle32
    _ = 16 * r * s * (2 * Nat.clog 2 (4 * r * max 1 s)) := by ring
    _ = spreadThreshold r w := rfl

/-- For every `1 ≤ r` and `w`, `ratSunflowerBase r w < Cslib.spreadThreshold r w`. -/
theorem ratSunflowerBase_lt_spreadThreshold {r : ℕ} (hr : 1 ≤ r) (w : ℕ) :
    ratSunflowerBase r w < spreadThreshold r w := by
  set s : ℕ := Nat.clog 2 (2 * r * max 1 w)
  have hclog_ge2 : 2 ≤ Nat.clog 2 (4 * r * max 1 s) := by
    have h4 : 4 ≤ 4 * r * max 1 s := by
      have : 1 ≤ max 1 s := le_max_left 1 s
      nlinarith
    exact (by decide : 2 ≤ Nat.clog 2 4).trans (Nat.clog_mono_right 2 h4)
  have hpos : 0 < ratSunflowerBase r w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  calc ratSunflowerBase r w
      < 2 * ratSunflowerBase r w := by omega
    _ ≤ Nat.clog 2 (4 * r * max 1 s) * ratSunflowerBase r w :=
        Nat.mul_le_mul_right _ hclog_ge2
    _ ≤ spreadThreshold r w := ratSunflowerBase_mul_clog_le_spreadThreshold hr w

/-- For every `1 ≤ r` and `1 ≤ w`,
`(ratSunflowerBase r w) ^ w < Cslib.improvedSunflowerBound r w`. -/
theorem ratSunflowerBase_pow_lt_improvedSunflowerBound {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (ratSunflowerBase r w) ^ w < improvedSunflowerBound r w :=
  Nat.pow_lt_pow_left (ratSunflowerBase_lt_spreadThreshold hr w) (by omega)

/-- Asymptotic `log log`-factor separation: for every `1 ≤ r` and every multiplier `C : ℕ`,
`C * ratSunflowerBase r w < Cslib.spreadThreshold r w` holds for all sufficiently large `w`. -/
theorem ratSunflowerBase_mul_lt_spreadThreshold_eventually {r : ℕ} (hr : 1 ≤ r) (C : ℕ) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → C * ratSunflowerBase r w < spreadThreshold r w := by
  refine ⟨2 ^ (2 ^ C), fun w hw => ?_⟩
  set s : ℕ := Nat.clog 2 (2 * r * max 1 w)
  have hlog_ge : 2 ^ C ≤ Nat.log 2 w := by
    calc 2 ^ C = Nat.log 2 (2 ^ (2 ^ C)) := (Nat.log_pow one_lt_two _).symm
      _ ≤ Nat.log 2 w := Nat.log_mono_right hw
  have hs_gt : 2 ^ C < 4 * r * max 1 s := by
    have hlog_le_s : Nat.log 2 w + 1 ≤ s := log_add_one_le_alwz_s hr w
    have hsm : s ≤ max 1 s := le_max_right 1 s
    nlinarith
  have hclog_gt : C < Nat.clog 2 (4 * r * max 1 s) :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hs_gt
  have hpos : 0 < ratSunflowerBase r w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  calc C * ratSunflowerBase r w
      < Nat.clog 2 (4 * r * max 1 s) * ratSunflowerBase r w :=
        Nat.mul_lt_mul_of_pos_right hclog_gt hpos
    _ ≤ spreadThreshold r w := ratSunflowerBase_mul_clog_le_spreadThreshold hr w

end BCWSunflower

end Cslib
