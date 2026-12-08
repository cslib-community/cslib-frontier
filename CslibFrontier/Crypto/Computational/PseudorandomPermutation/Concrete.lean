/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomPermutation.BirthdayAttack
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation.StrongSwitching
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import Mathlib.Tactic.NormNum

/-!
# Concrete query-bounded PRP/PRF switching and birthday tightness bounds

This module equips pseudorandom permutation switching and the word-level birthday attack of
`StrongSwitching.lean` and `BirthdayAttack.lean` ([BonehShoup2023], Sections 4.1.3 and 4.4.3) with
concrete `Game.IndistinguishableWithin` bounds over `Game.WithinQueries`, together with concrete
birthday lower bounds and existential-schedule refutations:

1. **Strong PRP vs. forgetful-sampler switching (`strongPRPForgetfulGame`):** Lifts
   `advantage_strongPRPIdealGame_forgetful_le` into a query-bounded `(q, ε)`
   `Game.IndistinguishableWithin` theorem
   (`indistinguishableWithin_strongPRPIdealGame_forgetful_queries`), together with asymptotic
   `IsOraclePPT` recovery when `(2 ^ blockLen n)⁻¹` is negligible. (Section 4.1.3 of
   [BonehShoup2023] defines strong PRPs; `StrongSwitching.lean` extends the §4.4.3 switching lemma
   to bidirectional queries against `forgetfulAnswer`.)
2. **Ideal PRP/PRF switching:** Packages `advantage_prpIdealGame_prfIdealGame_le` into
   `Game.IndistinguishableWithin` over `Game.WithinQueries`
   (`indistinguishableWithin_prpIdealGame_prfIdealGame_queries`, [BonehShoup2023], Attack Game 4.3
   and Theorem 4.6).
3. **Birthday lower-bound tightness (`wordBirthdayDistinguisher`):** Proves `ℝ≥0`-valued concrete
   birthday lower bounds for arbitrary `Q : ℕ → ℕ`, uniform polynomial-time `WithinTimeAndQueries`
   realization (`withinTimeAndQueries_wordBirthdayDistinguisher`), and uniform existential-schedule
   `(t, q)` refutations where a single schedule `T` is exhibited independently of `n` and `ε`.

## Main definitions

* `Cslib.Crypto.strongPRPForgetfulGame`: run of a `StrongPRPDistinguisher` against the lazy
  forgetful permutation sampler via `strongBitStringCodec`.

## Main results

* `Cslib.Crypto.indistinguishableWithin_strongPRPIdealGame_forgetful_queries`: concrete `(q, ε)`
  bidirectional switching against `forgetfulAnswer`.
* `Cslib.Crypto.indistinguishable_strongPRPIdealGame_forgetful_of_concrete`: asymptotic recovery
  from concrete bidirectional switching.
* `Cslib.Crypto.indistinguishableWithin_prpIdealGame_prfIdealGame_queries`: concrete `(q, ε)`
  ideal PRP/PRF switching.
* `Cslib.Crypto.withinTimeAndQueries_wordBirthdayDistinguisher`: explicit `(t, q)` polynomial-time
  realization of `wordBirthdayDistinguisher` for unary polynomial-time `Q : ℕ → ℕ`.
* `Cslib.Crypto.nnReal_min_le_advantage_wordBirthdayDistinguisher`,
  `Cslib.Crypto.nnReal_min_le_prfAdvantage_wordBirthdayDistinguisher`: `ℝ≥0`-valued quadratic
  birthday lower bounds for `wordBirthdayDistinguisher` usable directly with
  `Game.IndistinguishableWithin.not_of_lt` across arbitrary `{Within}` predicates.
* `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`,
  `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_half`,
  `Cslib.Crypto.not_indistinguishableWithin_prfRealGame_of_birthday`: uniform existential-schedule
  concrete birthday refutations in `Game.WithinTimeAndQueries`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.1.3 (p. 101) and Section 4.4.3 (Attack Game 4.3, Theorem 4.4, Theorem 4.6,
  pp. 134–136).
-/

public section

namespace Cslib.Crypto

open Probability RandomPermutation Turing.MultiTapeTM
open scoped NNReal

/-! ### Strong PRP vs. forgetful-sampler and ideal PRP/PRF switching -/

/-- Run of a bidirectional distinguisher against `RandomPermutation.forgetfulAnswer` through
`strongBitStringCodec (blockLen n)`. -/
@[expose] noncomputable def strongPRPForgetfulGame (blockLen : ℕ → ℕ)
    (adversary : StrongPRPDistinguisher) (n : ℕ) : Game :=
  (ProbOracleComp.runWith ((strongBitStringCodec (blockLen n)).wordOracle forgetfulAnswer)
    (adversary n []) []).map Prod.fst

/-- **Concrete `(q, ε)` bidirectional switching against the forgetful sampler** (generalizing
[BonehShoup2023], Section 4.4.3, to Section 4.1.3 strong-PRP bidirectional queries via
`advantage_strongPRPIdealGame_forgetful_le`). -/
theorem indistinguishableWithin_strongPRPIdealGame_forgetful_queries (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (strongPRPIdealGame blockLen adversary n))
      (strongPRPForgetfulGame blockLen)
      Game.WithinQueries
      fun n q => (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n q adversary hq
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_strongPRPIdealGame_forgetful_le blockLen adversary n q hq

/-- Asymptotic recovery: when `(2 ^ blockLen n)⁻¹` is negligible, no `IsOraclePPT` bidirectional
distinguisher tells `strongPRPIdealGame` from `strongPRPForgetfulGame`. -/
theorem indistinguishable_strongPRPIdealGame_forgetful_of_concrete {blockLen : ℕ → ℕ}
    (hneg : Negligible fun n => ((2 : ℝ≥0) ^ blockLen n)⁻¹) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (strongPRPIdealGame blockLen adversary n))
      (strongPRPForgetfulGame blockLen)
      (IsOraclePPT encBool) := by
  refine Game.Indistinguishable.of_queryBounded
    (fun n q => (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹)
    (indistinguishableWithin_strongPRPIdealGame_forgetful_queries blockLen)
    fun Q hQ => ?_
  simpa only [Nat.cast_mul] using
    hneg.polynomiallyBounded_mul (Cslib.PolynomiallyBounded.choose_two hQ)

/-- **Concrete `(q, ε)` ideal PRP/PRF switching** ([BonehShoup2023], Attack Game 4.3 and
Theorem 4.6). -/
theorem indistinguishableWithin_prpIdealGame_prfIdealGame_queries (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prpIdealGame blockLen adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame blockLen blockLen adversary n))
      Game.WithinQueries
      fun n q => (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n q adversary hq
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_prpIdealGame_prfIdealGame_le blockLen adversary n q hq

/-! ### Concrete birthday lower bounds and tightness refutations -/

/-- When `blockLen` and `Q` are unary polynomial-time computable, `wordBirthdayDistinguisher
blockLen Q` admits a polynomially bounded halting schedule and satisfies `Game.WithinTimeAndQueries`
at every parameter `n`. -/
theorem withinTimeAndQueries_wordBirthdayDistinguisher {blockLen Q : ℕ → ℕ}
    (hblockLen : ComputableInPolyTime blockLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ComputesOracleInTime encBool T (wordBirthdayDistinguisher blockLen Q) ∧
      ∀ n, Game.WithinTimeAndQueries encBool n (T n 0, min (Q n) (2 ^ blockLen n))
        (wordBirthdayDistinguisher blockLen Q) := by
  obtain ⟨T, hpoly, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
      (isOraclePPT_wordBirthdayDistinguisher hblockLen hQ)
  refine ⟨T, hpoly, hcomp, fun n => ⟨Game.withinOracleTime_iff.mpr ⟨T, le_rfl, hcomp⟩, ?_⟩⟩
  exact isQueryBounded_wordBirthdayDistinguisher blockLen Q n []

private theorem coe_birthday_lower_le (q m : ℕ) :
    min (((((q : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)) / (4 * (2 : ℝ≥0) ^ m) : ℝ≥0) : ℝ)) 0.63 ≤
      min ((q : ℝ) * (q - 1) / (4 * (2 : ℝ) ^ m)) 0.63 := by
  refine min_le_min ?_ le_rfl
  cases q with
  | zero => simp
  | succ k => simp [add_sub_cancel_right]

/-- `ℝ≥0`-valued quadratic birthday lower bound on `wordBirthdayDistinguisher E.blockLen Q` between
`E.prpRealGame` and `prfIdealGame`. Callers refute any `{Within}` predicate via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem nnReal_min_le_advantage_wordBirthdayDistinguisher (E : BlockCipher) (Q : ℕ → ℕ) (n : ℕ) :
    min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
        ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
      (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) ≤
      Game.advantage
        (ProbComp.eval (E.prpRealGame (wordBirthdayDistinguisher E.blockLen Q) n))
        (ProbComp.eval (prfIdealGame E.blockLen E.blockLen
          (wordBirthdayDistinguisher E.blockLen Q) n)) := by
  rw [← NNReal.coe_le_coe]
  refine le_trans ?_ (min_le_advantage_wordBirthdayDistinguisher E Q n)
  simpa only [NNReal.coe_min, show ((63 / 100 : ℝ≥0) : ℝ) = 0.63 by norm_num] using
    coe_birthday_lower_le (min (Q n) (2 ^ E.blockLen n)) (E.blockLen n)

/-- `ℝ≥0`-valued quadratic birthday lower bound on `wordBirthdayDistinguisher E.blockLen Q` between
`prfRealGame` and `prfIdealGame` when `E.keyLen = id`. -/
theorem nnReal_min_le_prfAdvantage_wordBirthdayDistinguisher (E : BlockCipher)
    (hkey : E.keyLen = id) (Q : ℕ → ℕ) (n : ℕ) :
    min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
        ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
      (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x)
          (wordBirthdayDistinguisher E.blockLen Q) n))
        (ProbComp.eval (prfIdealGame E.blockLen E.blockLen
          (wordBirthdayDistinguisher E.blockLen Q) n)) := by
  simpa only [eval_prpRealGame_eq_eval_prfRealGame hkey] using
    nnReal_min_le_advantage_wordBirthdayDistinguisher E Q n

/-- **Uniform existential-schedule birthday refutation for `E.prpRealGame` vs. `prfIdealGame`**
([BonehShoup2023], Section 4.4.3): exhibits one polynomially bounded halting schedule `T` (chosen
independently of `n` and `ε`) realizing `wordBirthdayDistinguisher E.blockLen Q`, refuting
`Game.WithinTimeAndQueries` indistinguishability at any `(n, ε)` whose error surface at
`(T n 0, min (Q n) (2 ^ E.blockLen n))` lies strictly below the birthday lower bound. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday (E : BlockCipher)
    (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        ε n (T n 0, min (Q n) (2 ^ E.blockLen n)) <
          min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
              ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
            (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  exact ⟨T, hpoly, fun n {_} hsmall =>
    Game.IndistinguishableWithin.not_of_lt n (T n 0, min (Q n) (2 ^ E.blockLen n))
      (wordBirthdayDistinguisher E.blockLen Q) (hw n)
      (lt_of_lt_of_le hsmall (nnReal_min_le_advantage_wordBirthdayDistinguisher E Q n))⟩

/-- Uniform existential-schedule constant `1 / 2` concrete birthday refutation whenever `Q` is
unary polynomial-time computable, `1 ≤ E.blockLen n`, and `2 ^ E.blockLen n ≤ Q n`. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_half (E : BlockCipher)
    (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        1 ≤ E.blockLen n → 2 ^ E.blockLen n ≤ Q n →
        ε n (T n 0, 2 ^ E.blockLen n) < 1 / 2 →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  refine ⟨T, hpoly, fun n {_} hpos hQn hsmall => ?_⟩
  have hwn := hw n
  rw [min_eq_right hQn] at hwn
  exact Game.IndistinguishableWithin.not_of_lt n (T n 0, 2 ^ E.blockLen n)
    (wordBirthdayDistinguisher E.blockLen Q) hwn
    (lt_of_lt_of_le hsmall (half_le_advantage_wordBirthdayDistinguisher E Q hpos hQn))

/-- PRF-experiment counterpart of `not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`
when `E.keyLen = id`. -/
theorem not_indistinguishableWithin_prfRealGame_of_birthday (E : BlockCipher) (hkey : E.keyLen = id)
    (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        ε n (T n 0, min (Q n) (2 ^ E.blockLen n)) <
          min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
              ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
            (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval
              (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x) adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  exact ⟨T, hpoly, fun n {_} hsmall =>
    Game.IndistinguishableWithin.not_of_lt n (T n 0, min (Q n) (2 ^ E.blockLen n))
      (wordBirthdayDistinguisher E.blockLen Q) (hw n)
      (lt_of_lt_of_le hsmall (nnReal_min_le_prfAdvantage_wordBirthdayDistinguisher E hkey Q n))⟩

end Cslib.Crypto
