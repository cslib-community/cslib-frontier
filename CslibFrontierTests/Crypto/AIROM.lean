/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.ConcreteToAsymptotic
import CslibFrontier.Crypto.Models.AIROM
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# AI-ROM Presampling and `ConcreteToAsymptotic` Boundary Tests

Checked boundary witnesses for `CslibFrontier.Crypto.Models.AIROM` and
`CslibFrontier.Crypto.Game.ConcreteToAsymptotic`:

1. **Concrete non-vacuity regime witness:** On `D = R = BitString 10` (`|D| = |R| = 1024`), every
   `(2, 1)`-`AI-ROM` adversary satisfies `(S + slack) * (T + 1) / P < 1` (`P = 12`, `slack = 2`)
   and OWF inversion probability strictly below `1 / 2` (hence strictly below `1`), and the
   distinguishing presampling overhead is strictly below `1` on concrete parameters.
2. **Concrete negative preprocessing attack witness:** On `D = R = BitString 2` (`|D| = |R| = 4`),
   `S = 8` bits of advice suffice to store the full preimage table `R → D` (`4 ^ 4 = 256 ≤ 2 ^ 8`),
   and `AIROM.fullTableAdversary` makes `0` online queries while inverting with probability `1`.
3. **`ConcreteToAsymptotic` instantiation checks:** Direct lifting of concrete birthday bounds
   `q ^ 2 / 2 ^ n`, single- and two-assumption polynomial-loss reductions
   `c * q * Adv_B + poly(n, q) / 2 ^ n`, and asymptotic `AI-ROM` OWF inversion security on
   `BitString n`.
-/

set_option linter.privateModule false

namespace Cslib.Tests.AIROM

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Concrete Non-Vacuity Regime Witness -/

/-- Cardinality of `BitString k` is `2 ^ k`. -/
private theorem card_bitString (k : ℕ) : Fintype.card (BitString k) = 2 ^ k := by
  simp [BitString]

/-- On `D = R = BitString 10`, concrete presampling parameters `(S, T, slack, P) = (2, 1, 2, 12)`
lie strictly inside the non-vacuous search regime: `(S + slack) * (T + 1) / P < 1`,
`(S + slack) * (T + 2) ≤ P`, and every `(2, 1)`-`AI-ROM` OWF inverter succeeds with probability
strictly less than `1 / 2` (and hence strictly less than `1`). -/
theorem airom_roInvert_concrete_nonvacuous
    (A : AIROM.AIROMAdversary (BitString 10) (BitString 10) 2 (BitString 10) (BitString 10))
    (hA : A.IsQueryBounded 1) :
    (((2 : ℝ) + 2) * ((1 + 1 : ℕ) : ℝ) / (12 : ℝ) < 1) ∧
    (Game.succProbability (AIROM.roInvertGame A) : ℝ) < 1 / 2 := by
  refine ⟨by norm_num, ?_⟩
  have hbound := AIROM.airom_roInvert_le_two A hA (P := 12) (slack := 2)
    (by norm_num) (by norm_num)
  rw [card_bitString 10] at hbound
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow] at hbound
  have hnum : (2 : ℝ) * (((12 + 1 + 1 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ) +
      ((12 + 1 + 1 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ)) + 1 / 4 < 1 / 2 := by
    norm_num
  exact lt_of_le_of_lt hbound hnum

/-- Concrete non-vacuity of the `AI-ROM` distinguishing presampling loss: for
`(S, T_exp, slack, P) = (2, 2, 2, 32)`, the total presampling overhead
`2 * log 2 * (S + slack) * T_exp / P + 2 ^ (-slack)` is strictly below `1`. -/
theorem airom_distinguish_overhead_concrete_nonvacuous :
    2 * Real.log 2 * ((2 : ℝ) + 2) * (2 : ℝ) / (32 : ℝ) + (2 : ℝ) ^ (-(2 : ℝ)) < 1 := by
  have hlog : Real.log 2 < 1 := by
    have hlt := Real.log_two_lt_d9
    linarith
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow]
  linarith

/-! ### 2. Concrete Negative Preprocessing Attack Witness -/

/-- On `D = R = BitString 2` (`|D| = |R| = 4`), `S = 8` bits of advice suffice to encode a full
preimage lookup table `R → D` (`4 ^ 4 = 256 ≤ 2 ^ 8`), deduced via
`AIROM.card_fun_le_two_pow_of_card_le`. -/
theorem fullTable_advice_sufficient_2bit :
    Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8 := by
  have h := AIROM.card_fun_le_two_pow_of_card_le (D := BitString 2) (R := BitString 2) (b := 2)
    (by rw [card_bitString 2])
  rw [card_bitString 2] at h
  exact h

/-- The zero-query full-table adversary on `BitString 2 → BitString 2` with `S = 8` advice bits
makes `0` online queries and breaks OWF inversion with probability `1`. -/
theorem fullTable_breaks_roInvert_2bit :
    let A := AIROM.fullTableAdversary fullTable_advice_sufficient_2bit
    A.IsQueryBounded 0 ∧ Game.succProbability (AIROM.roInvertGame A) = 1 :=
  ⟨AIROM.fullTableAdversary_isQueryBounded fullTable_advice_sufficient_2bit,
    AIROM.succProbability_roInvertGame_fullTable fullTable_advice_sufficient_2bit⟩

/-! ### 3. `ConcreteToAsymptotic` Instantiation Witnesses -/

/-- Lifting a concrete `(t, q, q ^ 2 / 2 ^ n)` bound via `ErrorSurface.birthdaySq` pulled back onto
`PolyTimeAndQueries`. -/
theorem birthday_tq_concrete_to_asymptotic_witness
    {Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    (game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game)
    (hconcrete : Game.IndistinguishableWithin game1 game2 (Game.WithinTimeAndQueries output)
      (fun n r => (r.2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n)) :
    Game.Indistinguishable game1 game2 (IsOraclePPT output) :=
  Game.IndistinguishableWithin.toAsymptotic_timeAndQueryBounded
    (Game.ErrorSurface.birthdaySq.comp (fun _ r => r.2) fun _ hr => hr.snd) hconcrete

/-- Lifting a concrete query-bounded birthday bound `q ^ 2 / 2 ^ n` directly via
`Game.IndistinguishableWithin.toAsymptotic_birthday`. -/
theorem birthday_query_concrete_to_asymptotic_witness
    {Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    (game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game)
    (hconcrete : Game.IndistinguishableWithin game1 game2 Game.WithinQueries
      (fun n q => (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n)) :
    Game.Indistinguishable game1 game2 (IsOraclePPT output) :=
  hconcrete.toAsymptotic_birthday

/-- Lifting a concrete reduction `Adv_target(A, n) ≤ c * Q * Adv_source(B A, n) + (n + Q) / 2 ^ n`
directly to asymptotic `Game.Indistinguishable` via
`Game.Indistinguishable.of_concretePolyReduction_queryBounded`. -/
theorem polyReduction_concrete_to_asymptotic_witness
    {SourceAdversary Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    (hsource : Game.Indistinguishable source1 source2 SourceAdmissible)
    (reduce : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary)
    (hadm : ∀ adv, IsOraclePPT output adv → SourceAdmissible (reduce adv))
    (c : ℝ≥0)
    (hbound : ∀ n Q adv, Game.WithinQueries n Q adv →
      Game.advantage (target1 adv n) (target2 adv n) ≤
        c * (Q : ℝ≥0) * Game.advantage (source1 (reduce adv) n) (source2 (reduce adv) n) +
          ((n + Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) :
    Game.Indistinguishable target1 target2 (IsOraclePPT output) :=
  Game.Indistinguishable.of_concretePolyReduction_queryBounded hsource reduce hadm c 1 1 0
    Nat.one_pos (fun n Q => n + Q) (fun _ hQ => PolynomiallyBounded.id.add hQ) fun n Q adv hw => by
      simpa only [pow_one, one_mul, add_zero] using hbound n Q adv hw

/-- Lifting a concrete two-assumption reduction directly to asymptotic `Game.Indistinguishable`
via `Game.Indistinguishable.of_concreteTwoPolyReduction_queryBounded`. -/
theorem twoPolyReduction_concrete_to_asymptotic_witness
    {SourceAdversary₁ SourceAdversary₂ Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {source1₁ source2₁ : SourceAdversary₁ → ℕ → Game}
    {source1₂ source2₂ : SourceAdversary₂ → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible₁ : SourceAdversary₁ → Prop}
    {SourceAdmissible₂ : SourceAdversary₂ → Prop}
    (hsource₁ : Game.Indistinguishable source1₁ source2₁ SourceAdmissible₁)
    (hsource₂ : Game.Indistinguishable source1₂ source2₂ SourceAdmissible₂)
    (reduce₁ : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary₁)
    (reduce₂ : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary₂)
    (hadm₁ : ∀ adv, IsOraclePPT output adv → SourceAdmissible₁ (reduce₁ adv))
    (hadm₂ : ∀ adv, IsOraclePPT output adv → SourceAdmissible₂ (reduce₂ adv))
    (hbound : ∀ n Q adv, Game.WithinQueries n Q adv →
      Game.advantage (target1 adv n) (target2 adv n) ≤
        2 * (Q : ℝ≥0) * Game.advantage (source1₁ (reduce₁ adv) n) (source2₁ (reduce₁ adv) n) +
          3 * (Q : ℝ≥0) ^ 2 * Game.advantage (source1₂ (reduce₂ adv) n) (source2₂ (reduce₂ adv) n) +
          ((Q ^ 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) :
    Game.Indistinguishable target1 target2 (IsOraclePPT output) :=
  Game.Indistinguishable.of_concreteTwoPolyReduction_queryBounded hsource₁ hsource₂ reduce₁ reduce₂
    hadm₁ hadm₂ 2 3 1 2 1 0 Nat.one_pos (fun _ Q => Q ^ 2) (fun _ hQ => hQ.pow 2)
    fun n Q adv hw => by
      simpa only [pow_one, one_mul, add_zero] using hbound n Q adv hw

/-- Lifting a one-sided search bound `q ^ 2 / 2 ^ n` via `Game.SuccWithin.toAsymptotic_queryBounded`
and `Game.ErrorSurface.birthdaySq`. -/
theorem succ_query_concrete_to_asymptotic_witness
    {Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    (game : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game)
    (hconcrete : Game.SuccWithin game Game.WithinQueries
      (fun n q => (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n)) :
    Game.Indistinguishable game (fun _ _ => PMF.pure false) (IsOraclePPT output) :=
  Game.SuccWithin.toAsymptotic_queryBounded Game.ErrorSurface.birthdaySq hconcrete

/-- Asymptotic `AI-ROM` OWF inversion security on `BitString n → BitString n` against any family of
`(n ^ 2, n + 1)`-preprocessing adversaries. -/
theorem airom_roInvert_asymptotic_bitString_witness
    (A : ∀ n, AIROM.AIROMAdversary (BitString n) (BitString n) (n ^ 2) (BitString n) (BitString n))
    (hA : ∀ n, (A n).IsQueryBounded (n + 1)) :
    Negligible (fun n => Game.succProbability (AIROM.roInvertGame (A n))) :=
  AIROM.negligible_airom_roInvert (PolynomiallyBounded.id.pow 2)
    (PolynomiallyBounded.id.add (.const 1)) (fun n => by rw [card_bitString])
    (fun n => by rw [card_bitString]) A hA

/-- Sanity check for `IsDense` and `scoped grind` / `simp` normal forms in `AIROM` and
`ConcreteToAsymptotic`. -/
theorem simp_grind_api_smoke_test
    (O : AIROM.BitFixingOracle (BitString 4) (BitString 4) 5) (n q : ℕ) :
    AIROM.IsDense 5 0 O.toPMF ∧ O.fixed.card ≤ 5 ∧
      (Game.ErrorSurface.birthdaySq + Game.ErrorSurface.zero).bound n q =
        (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n := by
  open scoped Cslib.Crypto.AIROM Cslib.Crypto.Game in
  refine ⟨AIROM.bitFixingOracle_isDense_zero O, by grind, ?_⟩
  simp

end Cslib.Tests.AIROM
