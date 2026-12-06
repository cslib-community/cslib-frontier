/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete Game-Based Liu–Pass Bounds and Boundary Attacks

This module packages quantitative concrete security bounds and exact probability-`1` boundary breaks
around `CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse` and
`CslibFrontier.Computability.Kolmogorov.AverageCase` (`[LiuPass2020]`) in the resource-indexed
concrete game framework (`Cslib.Crypto.Game.SuccWithin`,
`Cslib.Crypto.Game.IndistinguishableWithin`).

## Main definitions

* `Cslib.Crypto.kolmogorovExactGame`, `Cslib.Crypto.kolmogorovOneSidedGame`,
  `Cslib.Crypto.kolmogorovApproxGame`: concrete `Game` formulations of exact and `g`-approximate
  average-case `timeBoundedNat t` prediction over `x ← BitString.uniformList n`.
* `Cslib.Crypto.liuPassInverterHeuristic`: seeded `K^t` search heuristic invoking
  `LiuPassConverse.heuristicCand` from a deterministic inverter evaluator.
* `Cslib.Crypto.kolmogorovThresholdGame`: threshold distinguisher testing `threshold ≤ v` for
  generator-to-`K^t` reductions.
* `Cslib.Crypto.constZeroHeuristic`, `Cslib.Crypto.liuPassZeroTimeInverter`: concrete boundary
  attackers witnessing `= 1` success when the approximation window collapses
  (`maxComplexity n ≤ g n`) or when the `liuPassCore` clock constraint `n + 1 ≤ t n` fails
  (`t n = 0`).

## Main results

* `Cslib.Crypto.kolmogorovExact_succ_le_oneSided`,
  `Cslib.Crypto.kolmogorovOneSided_succ_le_approx`: concrete prediction-game monotonicity chain.
* `Cslib.Crypto.succProbability_liuPassCore_familyInversion_le`,
  `Cslib.Crypto.liuPassCore_familyInversion_of_within`: pointwise inequality and Rule-2 conditional
  concrete Theorem 4.1 transfer step reducing `OneWayReindex.familyInversionGame inputSchedule
  (liuPassCore t)` to `kolmogorovExactGame t`.
* `Cslib.Crypto.weakOneWay_reindex_liuPassCore_of_within`: resource-schedule `WeakOneWay` recovery
  routed through `liuPassCore_familyInversion_of_within` and `OneWayReindex.weakOneWay`.
* `Cslib.Crypto.mildlyHardOnAverage_of_kolmogorovExact_succWithin`,
  `Cslib.Crypto.mildlyHardOnAverage_of_kolmogorovOneSided_succWithin`: shared resource-schedule
  `MildlyHardOnAverage` recovery bridges from concrete `Game.SuccWithin` bounds.
* `Cslib.Crypto.succProbability_kolmogorovOneSided_le_of_generator`,
  `Cslib.Crypto.kolmogorovOneSided_succWithin_of_generator_within`,
  `Cslib.Crypto.mildlyHardOnAverage_of_concrete_generator`: pointwise generator inequality, Rule-2
  conditional concrete Theorem 5.2 transfer step, and end-to-end asymptotic recovery.
* `Cslib.Crypto.succProbability_kolmogorovOneSided_largeWindow_eq_one`,
  `Cslib.Crypto.not_kolmogorovOneSided_largeWindow_succWithin`,
  `Cslib.Crypto.succProbability_kolmogorovApprox_largeWindow_eq_one`,
  `Cslib.Crypto.not_kolmogorovApprox_largeWindow_succWithin`: exact `= 1` approximation-window
  boundary breaks.
* `Cslib.Crypto.succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one`,
  `Cslib.Crypto.not_familyInversion_liuPassCore_zeroTime_succWithin`: exact `= 1` degenerate-clock
  (`t n = 0`) inversion break directly on `liuPassCore`.

## Scope

* **Conditional Rule-2 concrete transfer steps:** `liuPassCore_familyInversion_of_within` and
  `kolmogorovOneSided_succWithin_of_generator_within` are conditional helper steps that take
  caller-supplied admissibility-transfer witnesses `hwithin` rather than certifying resource
  preservation across arbitrary abstract `{Within}` predicates.
* **Description-size and resource-schedule caveat (`#5285`):** asymptotic recovery theorems require
  resource-dependent error surfaces `ε : ℕ → Res → ℝ≥0` bounded eventually along admissible
  schedules `PolyResource r` (`Game.IndistinguishableWithin.indistinguishable` pattern). A
  resource-independent `ε n _ = 1 - 1 / p(n)` fails at `n = 0` (`BitString.uniformList 0 =
  PMF.pure []`) and on lookup/brute-force regimes at large budgets `r`, and fixed-circuit predicates
  without schedule growth cannot serve directly as `IsPPTOn` in pointwise `Game.SuccWithin`.

## References

* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Sections 3, 4, and 5).
-/

public section

namespace Cslib.Crypto

open Cslib.Complexity Probability Probability.PMF BitString Kolmogorov Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `K^t` prediction and approximation games -/

/-- Concrete exact `timeBoundedNat t` prediction game over `x ← {0, 1}^n`. -/
noncomputable def kolmogorovExactGame (t : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (v = timeBoundedNat t x)

/-- Concrete one-sided `g`-approximation game `timeBoundedNat t x - g n ≤ v ≤ timeBoundedNat t x`
over `x ← {0, 1}^n`. -/
noncomputable def kolmogorovOneSidedGame (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (timeBoundedNat t x - g n ≤ v ∧ v ≤ timeBoundedNat t x)

/-- Concrete symmetric `g`-approximation game `Nat.dist v (timeBoundedNat t x) ≤ g n` over
`x ← {0, 1}^n`. -/
noncomputable def kolmogorovApproxGame (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (Nat.dist v (timeBoundedNat t x) ≤ g n)

/-- Every exact hit lies in the one-sided `g`-approximation window. -/
theorem kolmogorovExact_succ_le_oneSided (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (kolmogorovExactGame t H n) ≤
      Game.succProbability (kolmogorovOneSidedGame t g H n) := by
  refine Game.succProbability_mono ?_
  simp only [kolmogorovExactGame, kolmogorovOneSidedGame, pmf_norm]
  exact PMF.bind_apply_mono_on_support _ true fun x _ =>
    PMF.map_true_mono _ fun v _ hv => by simp only [decide_eq_true_eq] at hv ⊢; omega

/-- One-sided underestimation accuracy is bounded above by symmetric `g`-approximation accuracy. -/
theorem kolmogorovOneSided_succ_le_approx (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (kolmogorovOneSidedGame t g H n) ≤
      Game.succProbability (kolmogorovApproxGame t g H n) := by
  refine Game.succProbability_mono ?_
  simp only [kolmogorovOneSidedGame, kolmogorovApproxGame, pmf_norm]
  exact PMF.bind_apply_mono_on_support _ true fun x _ =>
    PMF.map_true_mono _ fun v _ hv => by
      unfold Nat.dist
      simp only [decide_eq_true_eq] at hv ⊢
      omega

/-! ### Concrete Liu–Pass Theorem 4.1 (`K^t` -> `liuPassCore` OWF inversion) -/

open LiuPassConverse

/-- Concrete seeded Liu–Pass `K^t` heuristic delegating candidate recovery to
`LiuPassConverse.heuristicCand` with coin schedule `coins`. -/
noncomputable def liuPassInverterHeuristic (t coins : ℕ → ℕ)
    (evalA : ℕ → List Bool → List Bool → List Bool) (y : List Bool) : ProbComp ℕ :=
  heuristicCand t (Function.uncurry evalA) y <$> BitString.sampleList (coins y.length)

private theorem kolmogorovExact_liuPassInverterHeuristic_false_eq {t coins : ℕ → ℕ}
    {evalA : ℕ → List Bool → List Bool → List Bool} {n : ℕ} :
    kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n false =
      ((BitString.uniformList n).bind fun y =>
        (BitString.uniformList (coins n)).map fun c =>
          decide (heuristicCand t (Function.uncurry evalA) y c = timeBoundedNat t y)) false := by
  rw [kolmogorovExactGame]
  congr 1
  refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hlen : y.length = n := BitString.length_of_mem_support_uniformList hy
  simp [liuPassInverterHeuristic, hlen, PMF.map, Function.comp_def, PMF.monad_bind_eq_bind]

/-- Pointwise concrete Theorem 4.1 inequality: when `n + 1 ≤ t n` and inverter `A` is realized at
parameter `n` on all framed challenges `targetImage i y` (`i ≤ maxComplexity n`, `y.length = n`) by
seeded evaluator `evalA` with `coins n` random bits, `A`'s inversion probability in
`familyInversionGame inputSchedule (liuPassCore t)` is bounded by
`1 - (1 - heurSucc) / 2 ^ (lenWidth n + copyOverhead)`. -/
theorem succProbability_liuPassCore_familyInversion_le {t coins : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) {A : Inverter} {evalA : ℕ → List Bool → List Bool → List Bool}
    (hlaw : ∀ i ≤ maxComplexity n, ∀ y : List Bool, y.length = n →
      ProbComp.eval (A n (targetImage i y)) =
        (BitString.uniformList (coins n)).map (evalA n (targetImage i y))) :
    (Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) : ℝ) ≤
      1 - (1 - (Game.succProbability
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) : ℝ)) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
  have hreal := heuristic_fail_mul_le_family_fail ht (B := coins n)
    (evalA := Function.uncurry evalA) hlaw
  rw [← kolmogorovExact_liuPassInverterHeuristic_false_eq] at hreal
  ennreal_to_real at hreal
  have hsumA := congrArg NNReal.toReal (Game.succProbability_add_failProbability
    (ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)))
  have hsumH := congrArg NNReal.toReal (Game.succProbability_add_failProbability
    (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n))
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability, Game.coe_failProbability]
    at hsumA hsumH ⊢
  have hdiv : ((2 : ℝ) ^ (lenWidth n + copyOverhead))⁻¹ *
      ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) false).toReal =
      (1 - ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) true).toReal) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    have hsum1 :
        ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) false).toReal =
        1 - ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) true).toReal := by
      linarith
    rw [hsum1]
    ring
  linarith

/-- Conditional concrete reduction step (Liu–Pass Theorem 4.1 transfer; `[LiuPass2020]`, §4):
leaves the seeded-evaluator realization and `WithinK` admissibility transfer witness `hwithin` to
the caller rather than certifying resource preservation across abstract predicates `WithinInv` and
`WithinK`. -/
theorem liuPassCore_familyInversion_of_within {InvRes KRes : Type*} {t : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n)
    {WithinInv : ℕ → InvRes → Inverter → Prop}
    {WithinK : ℕ → KRes → (List Bool → ProbComp ℕ) → Prop}
    {δ : ℕ → KRes → ℝ≥0} (mapRes : ℕ → InvRes → KRes)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK (fun n s => 1 - δ n s))
    (hδ : ∀ n r, δ n (mapRes n r) ≤ 1)
    (hwithin : ∀ n r A, WithinInv n r A →
      ∃ coins evalA,
        (∀ i ≤ maxComplexity n, ∀ y : List Bool, y.length = n →
          ProbComp.eval (A n (targetImage i y)) =
            (BitString.uniformList (coins n)).map (evalA n (targetImage i y))) ∧
        WithinK n (mapRes n r) (liuPassInverterHeuristic t coins evalA)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n))
      WithinInv (fun n r => 1 - δ n (mapRes n r) / 2 ^ (lenWidth n + copyOverhead)) := by
  intro n r A hw
  obtain ⟨coins, evalA, hlaw, hwk⟩ := hwithin n r A hw
  have hk := NNReal.coe_le_coe.mpr (hK n (mapRes n r) _ hwk)
  rw [NNReal.coe_sub (hδ n r), NNReal.coe_one] at hk
  have hle := succProbability_liuPassCore_familyInversion_le (ht n) hlaw
  have hstep : (δ n (mapRes n r) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) ≤
      (1 - (Game.succProbability
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) : ℝ)) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    gcongr
    linarith [hk]
  have hsub : (Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) : ℝ) ≤
      1 - (δ n (mapRes n r) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) := by linarith
  rw [← NNReal.coe_le_coe]
  refine hsub.trans ?_
  rw [NNReal.coe_sub_def]
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
  exact le_max_left _ _

/-- Resource-schedule concrete-to-asymptotic recovery of Theorem 4.1 (`WeakOneWay`): routes
`liuPassCore_familyInversion_of_within` through `OneWayReindex.weakOneWay` along polynomial
schedules `PolyK` on which failure slack eventually satisfies `1 / p(n) ≤ δ n (r n)` (allowing
arbitrary collapse such as `δ 0 s = 0` outside the asymptotic regime). -/
theorem weakOneWay_reindex_liuPassCore_of_within {KRes : Type*} {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) (ht : ∀ n, n + 1 ≤ t n)
    {WithinK : ℕ → KRes → (List Bool → ProbComp ℕ) → Prop} {δ : ℕ → KRes → ℝ≥0}
    (PolyK : (ℕ → KRes) → Prop) {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK (fun n s => 1 - δ n s))
    (hδ : ∀ n s, δ n s ≤ 1)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → KRes, PolyK r ∧ ∀ᶠ n in Filter.atTop, WithinK n (r n) H)
    (hbound : ∀ r : ℕ → KRes, PolyK r →
      ∀ᶠ n in Filter.atTop, 1 / ((Polynomial.eval n p : ℕ) : ℝ≥0) ≤ δ n (r n)) :
    WeakOneWay (OneWayReindex.reindex inputSchedule (liuPassCore t)) := by
  let C : ℕ := 2 ^ (Kolmogorov.copyOverhead + 1)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let q : Polynomial ℕ :=
    Polynomial.C C * (Polynomial.X + Polynomial.C (Kolmogorov.copyOverhead + 1)) * p
  have hq_eval (n : ℕ) : q.eval n = C * (n + (Kolmogorov.copyOverhead + 1)) * p.eval n := by
    simp [q]
  have hq_pos (n : ℕ) : 0 < q.eval n := by rw [hq_eval]; have := hp_pos n; positivity
  refine OneWayReindex.weakOneWay computableInPolyTime_inputSchedule le_inputSchedule
    (computableInPolyTime_liuPassCore ht_comp) hq_pos fun A hA => ?_
  obtain ⟨coins, evalA, hlaw, hH_ppt⟩ := exists_seeded_heuristic_of_isPPT ht_comp hA
  obtain ⟨r, hr_poly, hr_within⟩ := hsched _ hH_ppt
  let WithinInv : ℕ → KRes → Inverter → Prop := fun n s adv =>
    (∀ i ≤ maxComplexity n, ∀ y : List Bool, y.length = n →
      ProbComp.eval (adv n (targetImage i y)) =
        (BitString.uniformList (coins n)).map (evalA n (targetImage i y))) ∧
    WithinK n s (liuPassInverterHeuristic t coins evalA)
  have hInv := liuPassCore_familyInversion_of_within ht (WithinInv := WithinInv) (fun _ s => s) hK
    (fun n s => hδ n s) fun n s adv h => ⟨coins, evalA, h.1, h.2⟩
  filter_upwards [hr_within, hbound r hr_poly] with n hw hbn
  have hsucc := NNReal.coe_le_coe.mpr (hInv n (r n) A ⟨hlaw n, hw⟩)
  have hpow_nat : 2 ^ (lenWidth n + Kolmogorov.copyOverhead) ≤
      C * (n + (Kolmogorov.copyOverhead + 1)) := by
    have htwo : 2 ^ lenWidth n ≤ 2 * (maxComplexity n + 1) := by
      rw [lenWidth, pow_succ']
      by_cases hm : maxComplexity n = 0
      · simp [hm]
      · exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hm).trans (Nat.le_succ _))
    rw [pow_add]
    refine (Nat.mul_le_mul_right _ htwo).trans_eq ?_
    dsimp [C, maxComplexity]; rw [pow_succ']; ring
  have hdiv : (1 : ℝ) / ((q.eval n : ℕ) : ℝ) ≤
      (δ n (r n) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    have hp_r : (1 : ℝ) / ((p.eval n : ℕ) : ℝ) ≤ δ n (r n) := by
      simpa using NNReal.coe_le_coe.mpr hbn
    have hpow_r : (2 : ℝ) ^ (lenWidth n + copyOverhead) ≤
        (C : ℝ) * ((n + (copyOverhead + 1) : ℕ) : ℝ) := by exact_mod_cast hpow_nat
    have hq_cast : ((q.eval n : ℕ) : ℝ) =
        ((C : ℝ) * ((n + (copyOverhead + 1) : ℕ) : ℝ)) * ((p.eval n : ℕ) : ℝ) := by
      rw [hq_eval]; push_cast; ring
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (lenWidth n + copyOverhead) := by positivity
    rw [hq_cast, ← one_div_mul_one_div]
    exact (mul_le_mul (one_div_le_one_div_of_le hden_pos hpow_r) hp_r
      (by positivity) (by positivity)).trans_eq (by rw [one_div, ← div_eq_inv_mul])
  rw [NNReal.coe_sub_def] at hsucc
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] at hsucc
  have hq1 : (1 : ℝ) ≤ ((q.eval n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hq_pos n)
  have hle_one : (1 : ℝ) / ((q.eval n : ℕ) : ℝ) ≤ 1 := div_le_self zero_le_one hq1
  exact hsucc.trans (max_le (by linarith) (sub_nonneg.mpr hle_one))

/-! ### Shared resource-schedule `MildlyHardOnAverage` bridge -/

/-- Shared concrete-to-asymptotic recovery of `MildlyHardOnAverage (timeBoundedNat t)` from
resource-dependent `Game.SuccWithin` hardness of `kolmogorovExactGame t` along `PolyResource`
schedules (`Game.IndistinguishableWithin.indistinguishable` pattern). -/
theorem mildlyHardOnAverage_of_kolmogorovExact_succWithin {HRes : Type*} {t : ℕ → ℕ}
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {ε : ℕ → HRes → ℝ≥0} (PolyResource : (ℕ → HRes) → Prop)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinH ε)
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyResource r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hbound : ∀ r : ℕ → HRes, PolyResource r →
      ∀ᶠ n in Filter.atTop, (ε n (r n) : ℝ) ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ)) :
    MildlyHardOnAverage (timeBoundedNat t) := by
  refine ⟨p, hp_pos, fun H hH => ?_⟩
  obtain ⟨r, hr_poly, hr_within⟩ := hsched H hH
  filter_upwards [hr_within, hbound r hr_poly] with n hw hb
  have hsucc : (((BitString.uniformList n).bind fun x =>
      (ProbComp.eval (H x)).map fun v => decide (v = timeBoundedNat t x)) true).toReal =
      Game.succProbability (kolmogorovExactGame t H n) := by
    simp [kolmogorovExactGame, Game.coe_succProbability, PMF.monad_bind_eq_bind]
  rw [PMF.monad_bind_eq_bind, hsucc]
  exact (NNReal.coe_le_coe.mpr (hK n (r n) H hw)).trans hb

/-- Shared concrete-to-asymptotic recovery of `MildlyHardOnAverage (timeBoundedNat t)` from
`Game.SuccWithin` hardness of `kolmogorovOneSidedGame t (fun _ => 0)`. -/
theorem mildlyHardOnAverage_of_kolmogorovOneSided_succWithin {HRes : Type*} {t : ℕ → ℕ}
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {ε : ℕ → HRes → ℝ≥0} (PolyResource : (ℕ → HRes) → Prop)
    (hK : Game.SuccWithin (kolmogorovOneSidedGame t (fun _ => 0)) WithinH ε)
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyResource r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hbound : ∀ r : ℕ → HRes, PolyResource r →
      ∀ᶠ n in Filter.atTop, (ε n (r n) : ℝ) ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ)) :
    MildlyHardOnAverage (timeBoundedNat t) :=
  mildlyHardOnAverage_of_kolmogorovExact_succWithin PolyResource
    (fun n r H hw => (kolmogorovExact_succ_le_oneSided t (fun _ => 0) H n).trans
      (hK n r H hw)) hp_pos hsched hbound

/-! ### Concrete Liu–Pass Theorem 5.2 (generator -> `K^t` hardness) -/

/-- Threshold distinguisher checking `threshold ≤ v` against heuristic `H` on distribution
`dist`. -/
noncomputable def kolmogorovThresholdGame (H : List Bool → ProbComp ℕ)
    (dist : PMF (List Bool)) (threshold : ℕ) : Game := do
  let y ← dist
  let v ← ProbComp.eval (H y)
  return decide (threshold ≤ v)

/-- Pointwise concrete Theorem 5.2 generator-transfer inequality (without redundant `1 ≤ m`,
derived from `(pG n).support` + `hlow`). -/
theorem succProbability_kolmogorovOneSided_le_of_generator {t : ℕ → ℕ} {m : ℕ}
    (ht : m + 1 ≤ t m) {pG : PMF (BitString m)} {B : ℝ}
    (hB3 : 3 ≤ B) (hent : B ≤ PMF.entropy pG) (k g_err : ℕ)
    (hlow : ∀ x ∈ pG.support, timeBoundedNat t (List.ofFn x) < m - k - g_err)
    (H : List Bool → ProbComp ℕ) {εPRG : ℝ}
    (hadv : (Game.advantage
      (kolmogorovThresholdGame H (pG.map List.ofFn) (m - k - g_err))
      (kolmogorovThresholdGame H (BitString.uniformList m) (m - k - g_err)) : ℝ) ≤ εPRG) :
    (Game.succProbability (kolmogorovOneSidedGame t (fun _ => g_err) H m) : ℝ) ≤
      1 - (1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG) /
        (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) := by
  have hm : 1 ≤ m := by
    obtain ⟨x, hx⟩ := pG.support_nonempty
    have hlt := hlow x hx
    omega
  let p_succ := (kolmogorovOneSidedGame t (fun _ => g_err) H m true).toReal
  have hc1 := uniformList_threshold_accept_ge ht k g_err (fun y => ProbComp.eval (H y))
  have hc2 := generator_threshold_accept_le hm hB3 hent k g_err hlow (fun y => ProbComp.eval (H y))
  have hdiff :
      ((kolmogorovThresholdGame H (BitString.uniformList m) (m - k - g_err) true).toReal) -
        ((kolmogorovThresholdGame H (pG.map List.ofFn) (m - k - g_err) true).toReal) ≤ εPRG := by
    rw [Game.coe_advantage, abs_sub_comm, Game.coe_succProbability, Game.coe_succProbability]
      at hadv
    exact (le_abs_self _).trans hadv
  have hadv' :
      (((BitString.uniformList m).bind fun y => (ProbComp.eval (H y)).map fun v =>
          decide (m - k - g_err ≤ v)) true).toReal -
        (((pG.map List.ofFn).bind fun y => (ProbComp.eval (H y)).map fun v =>
          decide (m - k - g_err ≤ v)) true).toReal ≤ εPRG := by
    simpa [kolmogorovThresholdGame, PMF.monad_bind_eq_bind] using hdiff
  have hp1 : (((BitString.uniformList m).bind fun y => (ProbComp.eval (H y)).map fun v =>
      decide (timeBoundedNat t y - g_err ≤ v ∧ v ≤ timeBoundedNat t y)) true).toReal = p_succ :=
    rfl
  rw [hp1] at hc1 hc2
  have hcomb : (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) * (1 - p_succ) ≥
      1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG := by linarith
  have hpow : (0 : ℝ) < 1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3)) := by positivity
  have hdiv : (1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG) /
      (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) ≤ 1 - p_succ := (div_le_iff₀' hpow).mpr hcomb
  rw [Game.coe_succProbability]
  change p_succ ≤ _
  linarith

/-- Conditional concrete reduction step (Liu–Pass Theorem 5.2 generator transfer; `[LiuPass2020]`,
§5.2): leaves the threshold-distinguisher admissibility witness `hwithin` to the caller rather than
certifying resource transfer from `WithinH` to `WithinPRG`. Converts a
`Game.IndistinguishableWithin` generator assumption into a `Game.SuccWithin` bound on
`kolmogorovOneSidedGame`. -/
theorem kolmogorovOneSided_succWithin_of_generator_within {HRes PRGRes : Type*} {t : ℕ → ℕ}
    (m k g_err : ℕ → ℕ) (pG : ∀ n, PMF (BitString (m n))) (B : ℕ → ℝ)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {WithinPRG : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0} (mapRes : ℕ → HRes → PRGRes)
    (ht : ∀ n, m n + 1 ≤ t (m n))
    (hB3 : ∀ n, 3 ≤ B n) (hent : ∀ n, B n ≤ PMF.entropy (pG n))
    (hlow : ∀ n, ∀ x ∈ (pG n).support, timeBoundedNat t (List.ofFn x) < m n - k n - g_err n)
    (hPRG : Game.IndistinguishableWithin
      (fun D n => (pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y))
      (fun D n => (BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y))
      WithinPRG εPRG)
    (hwithin : ∀ n r H, WithinH (m n) r H →
      WithinPRG n (mapRes n r) fun len y => (fun v => decide (len - k n - g_err n ≤ v)) <$> H y) :
    Game.SuccWithin
      (fun H n => kolmogorovOneSidedGame t (fun _ => g_err n) H (m n))
      (fun n r H => WithinH (m n) r H)
      (fun n r => Real.toNNReal (1 - (1 / (m n : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) -
        (εPRG n (mapRes n r) : ℝ)) / (1 + (2 : ℝ) ^ ((m n : ℝ) - (B n - 3))))) := by
  intro n r H hw
  let D : ℕ → List Bool → ProbComp Bool :=
    fun len y => (fun v => decide (len - k n - g_err n ≤ v)) <$> H y
  have hadv := NNReal.coe_le_coe.mpr (hPRG n (mapRes n r) D (hwithin n r H hw))
  dsimp only at hadv
  have heq1 : ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y)) =
      kolmogorovThresholdGame H ((pG n).map List.ofFn) (m n - k n - g_err n) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map]; rfl
  have heq2 : ((BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y)) =
      kolmogorovThresholdGame H (BitString.uniformList (m n)) (m n - k n - g_err n) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map]; rfl
  rw [heq1, heq2] at hadv
  have hreal := succProbability_kolmogorovOneSided_le_of_generator (ht n) (hB3 n) (hent n)
    (k n) (g_err n) (hlow n) H hadv
  exact Real.toNNReal_coe.symm.trans_le (Real.toNNReal_mono hreal)

/-- End-to-end concrete-generator-to-asymptotic recovery of `MildlyHardOnAverage (timeBoundedNat t)`
via `kolmogorovOneSided_succWithin_of_generator_within` and
`mildlyHardOnAverage_of_kolmogorovOneSided_succWithin` when `m n = n` and `g_err _ = 0`. -/
theorem mildlyHardOnAverage_of_concrete_generator {HRes PRGRes : Type*} {t : ℕ → ℕ}
    (k : ℕ → ℕ) (pG : ∀ n, PMF (BitString n)) (B : ℕ → ℝ)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {WithinPRG : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0} (mapRes : ℕ → HRes → PRGRes)
    (PolyH : (ℕ → HRes) → Prop)
    (ht : ∀ n, n + 1 ≤ t n)
    (hB3 : ∀ n, 3 ≤ B n) (hent : ∀ n, B n ≤ PMF.entropy (pG n))
    (hlow : ∀ n, ∀ x ∈ (pG n).support, timeBoundedNat t (List.ofFn x) < n - k n)
    (hPRG : Game.IndistinguishableWithin
      (fun D n => (pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D n y))
      (fun D n => (BitString.uniformList n).bind fun y => ProbComp.eval (D n y))
      WithinPRG εPRG)
    (hwithin : ∀ n r H, WithinH n r H →
      WithinPRG n (mapRes n r) fun len y => (fun v => decide (len - k n - 0 ≤ v)) <$> H y)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyH r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hpoly : ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧ ∀ r : ℕ → HRes, PolyH r →
      ∀ᶠ n in Filter.atTop,
        1 / ((Polynomial.eval n p : ℕ) : ℝ) ≤
          (1 / (n : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) - (εPRG n (mapRes n (r n)) : ℝ)) /
            (1 + (2 : ℝ) ^ ((n : ℝ) - (B n - 3)))) :
    MildlyHardOnAverage (timeBoundedNat t) := by
  obtain ⟨p, hp_pos, hslack⟩ := hpoly
  have hconc := kolmogorovOneSided_succWithin_of_generator_within id k (fun _ => 0) pG B mapRes
    ht hB3 hent (fun n x hx => by simpa using hlow n x hx) hPRG hwithin
  refine mildlyHardOnAverage_of_kolmogorovOneSided_succWithin PolyH hconc hp_pos hsched
    fun r hr => ?_
  filter_upwards [hslack r hr] with n hn
  have hle1 : 1 - (1 / (n : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) - (εPRG n (mapRes n (r n)) : ℝ)) /
      (1 + (2 : ℝ) ^ ((n : ℝ) - (B n - 3))) ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ) := by
    linarith
  have hnonneg : 0 ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ) := by
    have hp1 : (1 : ℝ) ≤ ((Polynomial.eval n p : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hp_pos n)
    have : 1 / ((Polynomial.eval n p : ℕ) : ℝ) ≤ 1 := div_le_self zero_le_one hp1
    linarith
  change (Real.toNNReal _ : ℝ) ≤ _
  by_cases h0 : 0 ≤ 1 - (1 / ((id n : ℕ) : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) -
      (εPRG n (mapRes n (r n)) : ℝ)) / (1 + (2 : ℝ) ^ (((id n : ℕ) : ℝ) - (B n - 3)))
  · rw [Real.coe_toNNReal _ h0]; simpa using hle1
  · rw [Real.toNNReal_of_nonpos (le_of_not_ge h0)]; simpa using hnonneg

/-! ### Exact `= 1` boundary breaks on concrete games -/

/-- Constant zero heuristic for `K^t` approximation boundary checks. -/
@[expose] def constZeroHeuristic : List Bool → ProbComp ℕ := fun _ => pure 0

/-- **One-sided approximation window break (`= 1`):** whenever `n + 1 ≤ t n` and `maxComplexity n ≤
g n`, `constZeroHeuristic` wins `kolmogorovOneSidedGame` with probability `1`. -/
theorem succProbability_kolmogorovOneSided_largeWindow_eq_one {t g : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n) :
    Game.succProbability (kolmogorovOneSidedGame t g constZeroHeuristic n) = 1 := by
  have heval : kolmogorovOneSidedGame t g constZeroHeuristic n = PMF.pure true := by
    simp only [kolmogorovOneSidedGame, constZeroHeuristic, ProbComp.eval_pure, pmf_norm,
      PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun x hx => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hx
    have htx : x.length + 1 ≤ t x.length := hlen ▸ ht
    have hle := timeBoundedNat_le_length_add htx
    rw [hlen] at hle
    have hsub : timeBoundedNat t x - g n = 0 := Nat.sub_eq_zero_of_le (hle.trans hg)
    simp [hsub]
  simp [heval, Game.succProbability]

/-- **One-sided window-boundary refutation:** `kolmogorovOneSidedGame t g` cannot satisfy
`Game.SuccWithin` below `1` over any `{Within}` admitting `constZeroHeuristic` when
`maxComplexity n ≤ g n`. -/
theorem not_kolmogorovOneSided_largeWindow_succWithin {Res : Type*} {t g : ℕ → ℕ}
    {Within : ℕ → Res → (List Bool → ProbComp ℕ) → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n)
    (hw : Within n r constZeroHeuristic) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (kolmogorovOneSidedGame t g) Within ε :=
  fun h => not_le_of_gt hε
    (succProbability_kolmogorovOneSided_largeWindow_eq_one ht hg ▸ h n r constZeroHeuristic hw)

/-- **Symmetric approximation window break (`= 1`):** deduced directly from
`succProbability_kolmogorovOneSided_largeWindow_eq_one` via `kolmogorovOneSided_succ_le_approx`. -/
theorem succProbability_kolmogorovApprox_largeWindow_eq_one {t g : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n) :
    Game.succProbability (kolmogorovApproxGame t g constZeroHeuristic n) = 1 :=
  le_antisymm (Game.succProbability_le_one _)
    ((succProbability_kolmogorovOneSided_largeWindow_eq_one ht hg).symm.trans_le
      (kolmogorovOneSided_succ_le_approx t g constZeroHeuristic n))

/-- **Symmetric window-boundary refutation:** `kolmogorovApproxGame t g` cannot satisfy
`Game.SuccWithin` below `1` over any `{Within}` admitting `constZeroHeuristic` when
`maxComplexity n ≤ g n`. -/
theorem not_kolmogorovApprox_largeWindow_succWithin {Res : Type*} {t g : ℕ → ℕ}
    {Within : ℕ → Res → (List Bool → ProbComp ℕ) → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n)
    (hw : Within n r constZeroHeuristic) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (kolmogorovApproxGame t g) Within ε :=
  fun h => not_le_of_gt hε
    (succProbability_kolmogorovApprox_largeWindow_eq_one ht hg ▸ h n r constZeroHeuristic hw)

/-- Explicit inverter for the degenerate `t n = 0` boundary of `liuPassCore`: extracts the framed
length prefix `i := decodeLen n x` from `(Cslib.Encoding.undelimit w).length` and re-encodes it
into `lenWidth n` bits. -/
@[expose] noncomputable def liuPassZeroTimeInverter : Inverter :=
  fun n w => pure (BitString.binaryWord (lenWidth n) (Cslib.Encoding.undelimit w).length)

/-- **Degenerate-clock inversion break (`= 1`):** whenever `t n = 0` (violating `n + 1 ≤ t n`),
`universalTMRunFor _ 0 = none`, so `liuPassCore t n` depends solely on `decodeLen n x` and
`liuPassZeroTimeInverter` inverts `familyInversionGame inputSchedule (liuPassCore t)` with
probability `1`. -/
theorem succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one {t : ℕ → ℕ} {n : ℕ}
    (ht0 : t n = 0) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)
        liuPassZeroTimeInverter n)) = 1 := by
  have heval : ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)
        liuPassZeroTimeInverter n) = PMF.pure true := by
    simp only [OneWayReindex.familyInversionGame, liuPassZeroTimeInverter, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    have hcore : liuPassCore t n x =
        encProd encUnary (encSilentOption encBits) (decodeLen n x, none) := by
      simp [liuPassCore, ht0, DescriptionMethod.universalTMRunFor_zero]
    have hlen_und : (Cslib.Encoding.undelimit (liuPassCore t n x)).length = decodeLen n x := by
      rw [hcore, encProd_apply, Cslib.Encoding.undelimit_delimit_append, encUnary_apply,
        List.length_replicate]
    set cand := BitString.binaryWord (lenWidth n) (decodeLen n x)
    have hlt : decodeLen n x < 2 ^ lenWidth n :=
      lt_of_le_of_lt (decodeLen_le n x)
        (by rw [lenWidth]; exact Nat.lt_pow_succ_log_self (by norm_num) (maxComplexity n))
    have hcand_len : cand.length = lenWidth n := BitString.length_binaryWord hlt
    have hcand_le : cand.length ≤ inputSchedule n := by
      rw [hcand_len]; dsimp [inputSchedule]; omega
    have hdec_cand : decodeLen n (cand.take (inputSchedule n)) = decodeLen n x := by
      rw [List.take_of_length_le hcand_le, decodeLen, List.take_of_length_le hcand_len.le,
        BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord,
        Nat.min_eq_right (decodeLen_le n x)]
    have hcore_cand : liuPassCore t n (cand.take (inputSchedule n)) = liuPassCore t n x := by
      rw [liuPassCore, hdec_cand, ht0, DescriptionMethod.universalTMRunFor_zero, ← hcore]
    simp [hlen_und, cand, hcore_cand]
  simp [heval, Game.succProbability]

/-- **Arbitrary-`{Within}` degenerate-clock refutation on `liuPassCore`:** when `t n = 0`,
`OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)` cannot satisfy `Game.SuccWithin`
below `1` over any `{Within}` admitting `liuPassZeroTimeInverter`. -/
theorem not_familyInversion_liuPassCore_zeroTime_succWithin {Res : Type*} {t : ℕ → ℕ}
    {Within : ℕ → Res → Inverter → Prop} {ε : ℕ → Res → ℝ≥0} {n : ℕ} {r : Res}
    (ht0 : t n = 0) (hw : Within n r liuPassZeroTimeInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A m))
        Within ε :=
  fun h => not_le_of_gt hε
    (succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one ht0 ▸
      h n r liuPassZeroTimeInverter hw)

end Cslib.Crypto
