/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests: Zero-`Real` Sharpened `C = 10` Spread Lemma, ALWZ Robust Sunflowers, and Random Matchings

Binder-free non-vacuous concrete witnesses exercising every public theorem of
`CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound` in the genuinely
non-saturated sub-`1` probability regime (`p < 1`, `ratBernProb p < 1`, strictly positive LHS,
nontrivial `w ≥ 2` uniformities, and nonempty exact ALWZ kernels `K = ⋂_{A ∈ S} A`), and strict
zero-`Real`/zero-`Complex` guards (`assert_not_exists Real`, `assert_not_exists Complex`).
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.SpreadLemmaAndSunflowerBound

open Finset Cslib.SetFamily

/-- Non-saturated `300`-uniform witness for `isRatSpread_bipartitePerfectMatchings`,
`ratBernProb_ge_of_isRatFracSpread`, `rat_spread_lemma`, and
`ratBernProb_bipartitePerfectMatchings_ge` at `n = 300`: `bipartitePerfectMatchings 300` is
`300`-uniform and `100`-spread, so at strictly sub-`1` edge density `p = 9 / 10 < 1`
(`min 1 (30 * (Nat.log 2 300 + 1) / 300) = 9 / 10`), `ratBernProb (9 / 10) (upperClosure H)` lies
strictly below `1` while exceeding `29 / 50` and `1 / 2`. -/
example :
    let H := bipartitePerfectMatchings 300
    IsRatSpread 100 H ∧
    IsRatFracSpread (1 / 100 : ℚ) H ∧
    (29 / 50 : ℚ) ≤ ratBernProb (9 / 10 : ℚ) (upperClosure H) ∧
    (1 - (1 / 2 : ℚ)) < ratBernProb (9 / 10 : ℚ) (upperClosure H) ∧
    ratBernProb (9 / 10 : ℚ) (upperClosure H) < 1 := by
  have hgen : ∀ n : ℕ, n = 300 →
      IsRatSpread 100 (bipartitePerfectMatchings n) ∧
      IsRatFracSpread (1 / 100 : ℚ) (bipartitePerfectMatchings n) ∧
      (29 / 50 : ℚ) ≤ ratBernProb (9 / 10 : ℚ) (upperClosure (bipartitePerfectMatchings n)) ∧
      (1 - (1 / 2 : ℚ)) < ratBernProb (9 / 10 : ℚ) (upperClosure (bipartitePerfectMatchings n)) ∧
      ratBernProb (9 / 10 : ℚ) (upperClosure (bipartitePerfectMatchings n)) < 1 := by
    intro n hn_eq
    classical
    set H := bipartitePerfectMatchings n
    have hsp : IsRatSpread 100 H := by
      have h := isRatSpread_bipartitePerfectMatchings n
      have hval : ((n : ℚ) / 3) = 100 := by rw [hn_eq]; norm_num
      rwa [hval] at h
    have hne : H.Nonempty :=
      ⟨Cslib.Sunflower.functionGraph ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n),
        mem_image.2 ⟨(1 : Equiv.Perm (Fin n)), mem_univ _, rfl⟩⟩
    have hw : ∀ S ∈ H, S.card ≤ 300 := by
      intro S hS
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hS
      have hc := Cslib.Sunflower.card_functionGraph (σ : Fin n → Fin n)
      rw [Fintype.card_fin] at hc
      omega
    have hHpos : (0 : ℚ) < (H.card : ℚ) := Nat.cast_pos.2 hne.card_pos
    have hfrac : IsRatFracSpread (1 / 100 : ℚ) H := by
      refine ⟨fun _ => (H.card : ℚ)⁻¹, fun _ _ => inv_nonneg.2 hHpos.le, ?_, fun T => ?_⟩
      · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hHpos.ne']
      · rw [sum_const, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hHpos]
        have hpow : (0 : ℚ) < (100 : ℚ) ^ T.card := by positivity
        have hT := hsp T
        calc
          ((H.filter (T ⊆ ·)).card : ℚ)
            = ((100 : ℚ) ^ T.card)⁻¹ * ((100 : ℚ) ^ T.card * ((H.filter (T ⊆ ·)).card : ℚ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]
          _ ≤ ((100 : ℚ) ^ T.card)⁻¹ * (H.card : ℚ) :=
              mul_le_mul_of_nonneg_left hT (inv_nonneg.2 hpow.le)
    have hlog : Nat.log 2 300 = 8 := by decide
    have hhit_frac : (29 / 50 : ℚ) ≤ ratBernProb (9 / 10 : ℚ) (upperClosure H) := by
      have h := ratBernProb_ge_of_isRatFracSpread hw (by norm_num) hfrac
      have hp : min (1 : ℚ) (10 * ((Nat.log 2 300 + 1 : ℕ) : ℚ) * (1 / 100 : ℚ)) = 9 / 10 := by
        rw [hlog]
        norm_num
      rwa [hp] at h
    have hhit_bpm : (29 / 50 : ℚ) ≤ ratBernProb (9 / 10 : ℚ) (upperClosure H) := by
      refine ratBernProb_bipartitePerfectMatchings_ge (by omega) ?_ (by norm_num)
      rw [hn_eq, hlog]
      norm_num
    have hthresh :
        ((10 * max 1 (Nat.clog 2 ⌈(1 / 2 : ℚ)⁻¹⌉₊) * (Nat.log 2 300 + 1) : ℕ) : ℚ) ≤
          (9 / 10 : ℚ) * (100 : ℚ) := by
      have hceil : ⌈(1 / 2 : ℚ)⁻¹⌉₊ = 2 := by
        have h2 : ((1 / 2 : ℚ)⁻¹) = (2 : ℕ) := by norm_num
        rw [h2, Nat.ceil_natCast]
      have hclog : Nat.clog 2 2 = 1 := by decide
      rw [hceil, hclog, hlog]
      norm_num
    have hspread_lt :=
      rat_spread_lemma hne hw (by norm_num) (by norm_num) (by norm_num) hsp hthresh
    have hlt1 : ratBernProb (9 / 10 : ℚ) (upperClosure H) < 1 := by
      have hsub : upperClosure H ⊆
          upperClosure (Cslib.Sunflower.graphFamily (Fin n) (Fin n)) := by
        intro W hW
        obtain ⟨S, hSH, hSW⟩ := (mem_filter.1 hW).right
        obtain ⟨σ, -, rfl⟩ := mem_image.1 hSH
        exact mem_filter.2 ⟨mem_univ _, _,
          Cslib.Sunflower.mem_graphFamily.2 ⟨(σ : Fin n → Fin n), rfl⟩, hSW⟩
      have hle : ratBernProb (9 / 10 : ℚ) (upperClosure H) ≤
          ratBernProb (9 / 10 : ℚ)
            (upperClosure (Cslib.Sunflower.graphFamily (Fin n) (Fin n))) :=
        sum_le_sum_of_subset_of_nonneg hsub fun W _ _ =>
          mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
      rw [ratBernProb_graphFamily] at hle
      have hrhs_lt : (1 - (1 - (9 / 10 : ℚ)) ^ n) ^ n < 1 := by
        rw [hn_eq, show (1 : ℚ) - 9 / 10 = 1 / 10 by norm_num]
        have hbase_lt : 1 - (1 / 10 : ℚ) ^ 300 < 1 :=
          sub_lt_self 1 (pow_pos (by norm_num) 300)
        have hbase_nn : (0 : ℚ) ≤ 1 - (1 / 10 : ℚ) ^ 300 :=
          sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
        simpa only [one_pow] using pow_lt_pow_left₀ hbase_lt hbase_nn (by omega : 300 ≠ 0)
      exact lt_of_le_of_lt hle hrhs_lt
    exact ⟨hsp, hfrac, le_trans (le_min hhit_frac hhit_bpm) (min_le_left _ _), hspread_lt, hlt1⟩
  exact hgen 300 rfl

/-- Non-saturated, strictly positive-LHS (`19 / 50 > 0`) witness for
`rat_coverCost_sub_le_ratBernProb` in a regime where `IsRatFracSpread` fails (`c = 4 / 5 < 1`):
`H = graphFamily (Fin 1) (Fin 24)` (`24` singletons) with `q = 1 / 30` and `c = 4 / 5`, giving
`p = 1 / 3 < 1` and `19 / 50 ≤ ratBernProb (1 / 3) (upperClosure H) = 1 - (2 / 3) ^ 24 < 1`. -/
example :
    let H := Cslib.Sunflower.graphFamily (Fin 1) (Fin 24)
    ¬ IsRatFracSpread (1 / 30 : ℚ) H ∧
    (0 : ℚ) < (4 / 5 : ℚ) - 21 / 50 ∧
    (4 / 5 : ℚ) - 21 / 50 ≤ ratBernProb (1 / 3 : ℚ) (upperClosure H) ∧
    ratBernProb (1 / 3 : ℚ) (upperClosure H) < 1 := by
  set H := Cslib.Sunflower.graphFamily (Fin 1) (Fin 24)
  have hHcard : H.card = 24 := by
    rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin, pow_one]
  have hw1 : ∀ S ∈ H, S.card = 1 := fun S hS => by
    simpa only [Fintype.card_fin] using Cslib.Sunflower.card_of_mem_graphFamily hS
  have hw : ∀ S ∈ H, S.card ≤ 1 := fun S hS => (hw1 S hS).le
  have hnot_sp : ¬ IsRatFracSpread (1 / 30 : ℚ) H := by
    rintro ⟨ν, _, hsum1, hsp⟩
    have hsingle : ∀ S ∈ H, ν S ≤ 1 / 30 := by
      intro S hS
      have hflt : H.filter (S ⊆ ·) = {S} := by
        ext A
        simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hAH, hSA⟩ => (eq_of_subset_of_card_le hSA (by rw [hw1 A hAH, hw1 S hS])).symm,
          fun h => by subst h; exact ⟨hS, Subset.rfl⟩⟩
      have hb := hsp S
      rw [hflt, sum_singleton, hw1 S hS, pow_one] at hb
      exact hb
    have hle : ∑ S ∈ H, ν S ≤ ∑ _S ∈ H, (1 / 30 : ℚ) := sum_le_sum hsingle
    rw [sum_const, hHcard, nsmul_eq_mul] at hle
    linarith
  have hcov : ∀ G : Finset (Finset (Fin 1 × Fin 24)), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (4 / 5 : ℚ) ≤ ∑ T ∈ G, (1 / 30 : ℚ) ^ T.card := by
    intro G hG
    by_cases hemp : (∅ : Finset (Fin 1 × Fin 24)) ∈ G
    · have h1 : (4 / 5 : ℚ) ≤ (1 / 30 : ℚ) ^ (∅ : Finset (Fin 1 × Fin 24)).card := by norm_num
      exact h1.trans (single_le_sum (f := fun T : Finset (Fin 1 × Fin 24) => (1 / 30 : ℚ) ^ T.card)
        (fun T _ => pow_nonneg (by norm_num) _) hemp)
    · have hsub : H ⊆ G := by
        intro S hS
        obtain ⟨x, rfl⟩ := card_eq_one.1 (hw1 S hS)
        obtain ⟨T, hTG, hTx⟩ := hG {x} hS
        rcases subset_singleton_iff.1 hTx with rfl | rfl
        · exact absurd hTG hemp
        · exact hTG
      have hle := sum_le_sum_of_subset_of_nonneg hsub fun T _ _ =>
        pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 30) T.card
      have heval : ∑ T ∈ H, (1 / 30 : ℚ) ^ T.card = 4 / 5 := by
        have hconst : ∑ T ∈ H, (1 / 30 : ℚ) ^ T.card = ∑ _T ∈ H, (1 / 30 : ℚ) :=
          sum_congr rfl fun T hT => by rw [hw1 T hT, pow_one]
        rw [hconst, sum_const, hHcard, nsmul_eq_mul]
        norm_num
      linarith
  have hmain := rat_coverCost_sub_le_ratBernProb hw (by norm_num) hcov
  have hlog : Nat.log 2 1 = 0 := by decide
  have hp : min (1 : ℚ) (10 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * (1 / 30 : ℚ)) = 1 / 3 := by
    rw [hlog]
    norm_num
  rw [hp] at hmain
  have hlt1 : ratBernProb (1 / 3 : ℚ) (upperClosure H) < 1 := by
    rw [ratBernProb_graphFamily]
    norm_num
  exact ⟨hnot_sp, by norm_num, hmain, hlt1⟩

/-- Non-saturated half-cost witness for `rat_fractional_kahnKalai` (`q = 1 / 40`, `p = 1 / 2 < 1`)
and unit-cost witness for `rat_unitCost_fractional_kahnKalai` (`q = 1 / 20`, `p = 1 / 2 < 1`),
both with `ratBernProb (1 / 2) < 1`. -/
example :
    let H₃₀ := Cslib.Sunflower.graphFamily (Fin 1) (Fin 30)
    let H₂₀ := Cslib.Sunflower.graphFamily (Fin 1) (Fin 20)
    ¬ HasRatFracCoverLe (1 / 40 : ℚ) (1 / 2) H₃₀ ∧
    (1 / 2 : ℚ) < ratBernProb (1 / 2 : ℚ) (upperClosure H₃₀) ∧
    ratBernProb (1 / 2 : ℚ) (upperClosure H₃₀) < 1 ∧
    (1 / 2 : ℚ) < ratBernProb (1 / 2 : ℚ) (upperClosure H₂₀) ∧
    ratBernProb (1 / 2 : ℚ) (upperClosure H₂₀) < 1 := by
  set H₃₀ := Cslib.Sunflower.graphFamily (Fin 1) (Fin 30)
  set H₂₀ := Cslib.Sunflower.graphFamily (Fin 1) (Fin 20)
  have hcard30 : H₃₀.card = 30 := by
    rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin, pow_one]
  have hcard20 : H₂₀.card = 20 := by
    rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin, pow_one]
  have hw30 : ∀ S ∈ H₃₀, S.card = 1 := fun S hS => by
    simpa only [Fintype.card_fin] using Cslib.Sunflower.card_of_mem_graphFamily hS
  have hw20 : ∀ S ∈ H₂₀, S.card = 1 := fun S hS => by
    simpa only [Fintype.card_fin] using Cslib.Sunflower.card_of_mem_graphFamily hS
  have hnocov30 : ¬ HasRatFracCoverLe (1 / 40 : ℚ) (1 / 2) H₃₀ := by
    rintro ⟨g, hg0, hcov, hwt⟩
    have hpt : ∀ S ∈ H₃₀, 1 ≤ g ∅ + g S := by
      intro S hS
      obtain ⟨x, rfl⟩ := card_eq_one.1 (hw30 S hS)
      have hpow : ({x} : Finset (Fin 1 × Fin 30)).powerset = {∅, {x}} := by
        ext T
        simp only [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
      have h := hcov {x} hS
      rwa [hpow, sum_pair (singleton_nonempty x).ne_empty.symm] at h
    have hsum30 : (30 : ℚ) ≤ 30 * g ∅ + ∑ S ∈ H₃₀, g S := by
      have hle : ∑ _S ∈ H₃₀, (1 : ℚ) ≤ ∑ S ∈ H₃₀, (g ∅ + g S) := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, sum_const, hcard30, nsmul_eq_mul, nsmul_eq_mul] at hle
      norm_num at hle
      linarith
    have hemp_not : (∅ : Finset (Fin 1 × Fin 30)) ∉ H₃₀ := fun h0 => by
      have := hw30 ∅ h0
      simp only [card_empty] at this
      omega
    have hsub : insert (∅ : Finset (Fin 1 × Fin 30)) H₃₀ ⊆ Finset.univ := subset_univ _
    have hwt_sub : ∑ T ∈ insert (∅ : Finset (Fin 1 × Fin 30)) H₃₀,
        g T * (1 / 40 : ℚ) ^ T.card ≤ 1 / 2 :=
      (sum_le_sum_of_subset_of_nonneg hsub fun T _ _ =>
        mul_nonneg (hg0 T) (pow_nonneg (by norm_num) _)).trans hwt
    rw [sum_insert hemp_not, card_empty, pow_zero, mul_one] at hwt_sub
    have hconst : ∑ T ∈ H₃₀, g T * (1 / 40 : ℚ) ^ T.card =
        (1 / 40 : ℚ) * ∑ S ∈ H₃₀, g S := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun S hS => by rw [hw30 S hS, pow_one]; ring
    rw [hconst] at hwt_sub
    have hg0_empty : 0 ≤ g ∅ := hg0 ∅
    linarith
  have hnocov20 : ∀ c : ℚ, c < 1 → ¬ HasRatFracCoverLe (1 / 20 : ℚ) c H₂₀ := by
    rintro c hc ⟨g, hg0, hcov, hwt⟩
    have hpt : ∀ S ∈ H₂₀, 1 ≤ g ∅ + g S := by
      intro S hS
      obtain ⟨x, rfl⟩ := card_eq_one.1 (hw20 S hS)
      have hpow : ({x} : Finset (Fin 1 × Fin 20)).powerset = {∅, {x}} := by
        ext T
        simp only [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
      have h := hcov {x} hS
      rwa [hpow, sum_pair (singleton_nonempty x).ne_empty.symm] at h
    have hsum20 : (20 : ℚ) ≤ 20 * g ∅ + ∑ S ∈ H₂₀, g S := by
      have hle : ∑ _S ∈ H₂₀, (1 : ℚ) ≤ ∑ S ∈ H₂₀, (g ∅ + g S) := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, sum_const, hcard20, nsmul_eq_mul, nsmul_eq_mul] at hle
      norm_num at hle
      linarith
    have hemp_not : (∅ : Finset (Fin 1 × Fin 20)) ∉ H₂₀ := fun h0 => by
      have := hw20 ∅ h0
      simp only [card_empty] at this
      omega
    have hsub : insert (∅ : Finset (Fin 1 × Fin 20)) H₂₀ ⊆ Finset.univ := subset_univ _
    have hwt_sub : ∑ T ∈ insert (∅ : Finset (Fin 1 × Fin 20)) H₂₀,
        g T * (1 / 20 : ℚ) ^ T.card ≤ c :=
      (sum_le_sum_of_subset_of_nonneg hsub fun T _ _ =>
        mul_nonneg (hg0 T) (pow_nonneg (by norm_num) _)).trans hwt
    rw [sum_insert hemp_not, card_empty, pow_zero, mul_one] at hwt_sub
    have hconst : ∑ T ∈ H₂₀, g T * (1 / 20 : ℚ) ^ T.card =
        (1 / 20 : ℚ) * ∑ S ∈ H₂₀, g S := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun S hS => by rw [hw20 S hS, pow_one]; ring
    rw [hconst] at hwt_sub
    linarith
  have hlog : Nat.log 2 1 = 0 := by decide
  have hkk30 := rat_fractional_kahnKalai (fun S hS => (hw30 S hS).le) (by norm_num) hnocov30
  have hp30 : min (1 : ℚ) (20 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * (1 / 40 : ℚ)) = 1 / 2 := by
    rw [hlog]; norm_num
  rw [hp30] at hkk30
  have hkk20 :=
    rat_unitCost_fractional_kahnKalai (fun S hS => (hw20 S hS).le) (by norm_num) hnocov20
  have hp20 : min (1 : ℚ) (10 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * (1 / 20 : ℚ)) = 1 / 2 := by
    rw [hlog]; norm_num
  rw [hp20] at hkk20
  have hlt30 : ratBernProb (1 / 2 : ℚ) (upperClosure H₃₀) < 1 := by
    rw [ratBernProb_graphFamily]; norm_num
  have hlt20 : ratBernProb (1 / 2 : ℚ) (upperClosure H₂₀) < 1 := by
    rw [ratBernProb_graphFamily]; norm_num
  exact ⟨hnocov30, hkk30, hlt30, hkk20, hlt20⟩

/-- Nonempty-kernel `2`-uniform witness for `IsRobustSunflower` and
`IsRobustSunflower.exists_isSunflower`, plus exact-kernel rejection of singletons `{{0}}` with
false kernel `∅`: `S = {{0, 1}, {0, 2}, {0, 3}}` on `Fin 4` has exact kernel `{0} = ⋂_{A ∈ S} A`
and `ratBernProb (1 / 2) = 7 / 8` (`1 / 2 < 7 / 8 < 1`), yielding a `2`-petal sunflower with core
`{0}`. -/
example :
    ¬ IsRobustSunflower (1 / 2 : ℚ) (1 / 2 : ℚ) ({{0}} : Finset (Finset (Fin 2))) ∅ ∧
    (∃ T ⊆ ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))),
      T.card = 2 ∧ Cslib.IsSunflower T {0}) := by
  have hrej : ¬ IsRobustSunflower (1 / 2 : ℚ) (1 / 2 : ℚ) ({{0}} : Finset (Finset (Fin 2))) ∅ := by
    rintro ⟨_, hKiff, _, _⟩
    have h0 : (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) :=
      (hKiff 0).2 fun A hA => by rw [mem_singleton.1 hA]; exact mem_singleton_self 0
    exact notMem_empty 0 h0
  set S : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  have hrob : IsRobustSunflower ((2 : ℕ) : ℚ)⁻¹ (1 / 2 : ℚ) S {0} := by
    refine ⟨⟨{0, 1}, by decide⟩, by decide, by decide, ?_⟩
    have hP : S.image (· \ {0}) = ({{1}, {2}, {3}} : Finset (Finset (Fin 4))) := by decide
    rw [hP]
    have hconst4 : ∀ U : Finset (Finset (Fin 4)),
        ratBernProb (((2 : ℕ) : ℚ)⁻¹) U = (U.card : ℚ) * (1 / 16 : ℚ) := by
      intro U
      rw [ratBernProb]
      have heq : ∀ W ∈ U, (((2 : ℕ) : ℚ)⁻¹) ^ W.card *
          (1 - ((2 : ℕ) : ℚ)⁻¹) ^ (Fintype.card (Fin 4) - W.card) = 1 / 16 := by
        intro W _
        have hle : W.card ≤ 4 := (card_le_univ W).trans_eq (Fintype.card_fin 4)
        rw [Fintype.card_fin, show (((2 : ℕ) : ℚ)⁻¹) = 1 / 2 by norm_num,
          show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]
        norm_num
      rw [sum_congr rfl heq, sum_const, nsmul_eq_mul]
    have hcardU : (upperClosure ({{1}, {2}, {3}} : Finset (Finset (Fin 4)))).card = 14 := by decide
    rw [hconst4, hcardU]
    norm_num
  exact ⟨hrej, hrob.exists_isSunflower (by omega) (by norm_num)⟩

/-- Non-saturated `2`-uniform witness (`w = 2`, `α = 1 / 2 < 1`, `β = 1 / 2`) for
`exists_isRobustSunflower_of_pow_lt` and `containsSunflower_of_ratSunflowerBase_pow_lt` on
`graphFamily (Fin 2) (Fin 41)` (`41 ^ 2 = 1681 > 40 ^ 2 = 1600`). -/
example :
    let F := Cslib.Sunflower.graphFamily (Fin 2) (Fin 41)
    (∃ S ⊆ F, ∃ K, IsRobustSunflower (1 / 2 : ℚ) (1 / 2 : ℚ) S K) ∧
    Cslib.ContainsSunflower 2 F := by
  set F := Cslib.Sunflower.graphFamily (Fin 2) (Fin 41)
  have hunif : ∀ A ∈ F, A.card = 2 := fun A hA => by
    simpa only [Fintype.card_fin] using Cslib.Sunflower.card_of_mem_graphFamily hA
  have hcard : F.card = 1681 := by
    rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hlarge_rob :
      (((10 * max 1 (Nat.clog 2 ⌈(1 / 2 : ℚ)⁻¹⌉₊) * (Nat.log 2 2 + 1) : ℕ) : ℚ) /
        (1 / 2 : ℚ)) ^ 2 < (F.card : ℚ) := by
    have hceil : ⌈(1 / 2 : ℚ)⁻¹⌉₊ = 2 := by
      have h2 : ((1 / 2 : ℚ)⁻¹) = (2 : ℕ) := by norm_num
      rw [h2, Nat.ceil_natCast]
    have hclog : Nat.clog 2 2 = 1 := by decide
    rw [hceil, hclog, hlog2, hcard]
    norm_num
  have hlarge_sun : (ratSunflowerBase 2 2) ^ 2 < F.card := by
    rw [ratSunflowerBase, hlog2, hcard]
    norm_num
  exact ⟨exists_isRobustSunflower_of_pow_lt hunif (by norm_num) (by norm_num) (by norm_num)
    hlarge_rob,
    containsSunflower_of_ratSunflowerBase_pow_lt hunif hlarge_sun⟩

/-- Tight `β = (1 - α) ^ m` boundary witness for `ratBernProb_graphFamily` and
`not_exists_isRobustSunflower_graphFamily` at `w = 2, m = 2, α = 1 / 2, β = 1 / 4` (where `m * α =
1 > 3 / 4 = 1 - β` exceeds the linear union bound, exercising the exact `(1 - α) ^ m` bound). -/
example :
    ratBernProb (1 / 2 : ℚ) (upperClosure (Cslib.Sunflower.graphFamily (Fin 2) (Fin 2))) =
      9 / 16 ∧
    ¬ ∃ S ⊆ Cslib.Sunflower.graphFamily (Fin 2) (Fin 2),
      ∃ K, IsRobustSunflower (1 / 2 : ℚ) (1 / 4 : ℚ) S K := by
  refine ⟨?_, not_exists_isRobustSunflower_graphFamily (by norm_num) (by norm_num) (by norm_num)⟩
  rw [ratBernProb_graphFamily]
  norm_num

/-- Concrete witnesses for `ratSunflowerBase_le_eighteen_mul` and
`mul_pow_ratSunflowerBase_lt_sunflowerBound_eventually`. -/
example :
    ratSunflowerBase 3 4 = 120 ∧
    ratSunflowerBase 3 4 ≤ 18 * 3 * (Nat.log 2 4 + 1) ∧
    ∃ w₀ : ℕ, ∀ w ≥ w₀, 2 ^ w * (ratSunflowerBase 3 w) ^ w < Cslib.sunflowerBound 3 w := by
  have hval : ratSunflowerBase 3 4 = 120 := by
    have hlog4 : Nat.log 2 4 = 2 := by decide
    rw [ratSunflowerBase, hlog4]
  exact ⟨hval, ratSunflowerBase_le_eighteen_mul (r := 3) (by omega) 4,
    mul_pow_ratSunflowerBase_lt_sunflowerBound_eventually (r := 3) (C := 2) (by omega)⟩

end CslibFrontierTests.SpreadLemmaAndSunflowerBound
