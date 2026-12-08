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
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import Mathlib.Tactic.NormNum

/-!
# Concrete query-bounded PRP/PRF switching and birthday tightness bounds

This module equips pseudorandom permutation switching and the word-level birthday attack of
`StrongSwitching.lean` and `BirthdayAttack.lean` ([BonehShoup2023], Sections 4.1.3 and 4.4.3) with
concrete `Game.IndistinguishableWithin` bounds over `Game.WithinQueries`, together with concrete
birthday lower-bound refutations:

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
3. **Birthday lower-bound tightness (`wordBirthdayDistinguisher`):** Proves both `WithinQueries` and
   existential polynomial-time `WithinTimeAndQueries` realization for `wordBirthdayDistinguisher`,
   plus polymorphic `{Within}` and existential-schedule `(t, q)` birthday refutations showing the
   `q.choose 2 / 2 ^ w` switching error cannot be improved beyond a constant factor.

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
* `Cslib.Crypto.withinQueries_wordBirthdayDistinguisher`,
  `Cslib.Crypto.withinTimeAndQueries_wordBirthdayDistinguisher`: explicit query and `(t, q)`
  polynomial-time realization of `wordBirthdayDistinguisher` for fixed query count `q`.
* `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_of_within`,
  `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_half_of_within`,
  `Cslib.Crypto.not_indistinguishableWithin_prfRealGame_of_within`,
  `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`,
  `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_half`,
  `Cslib.Crypto.not_indistinguishableWithin_prfRealGame_of_birthday`: concrete birthday
  refutations over arbitrary `{Within}` predicates and existential polynomial schedules `T` in
  `Game.WithinTimeAndQueries`.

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

/-- Fixed-budget `wordBirthdayDistinguisher` makes at most `min q (2 ^ blockLen n)` queries. -/
theorem withinQueries_wordBirthdayDistinguisher (blockLen : ℕ → ℕ) (q n : ℕ) :
    Game.WithinQueries n (min q (2 ^ blockLen n))
      (wordBirthdayDistinguisher blockLen (fun _ => q)) :=
  isQueryBounded_wordBirthdayDistinguisher blockLen (fun _ => q) n []

/-- When `blockLen` is unary polynomial-time computable and `q : ℕ`,
`wordBirthdayDistinguisher blockLen (fun _ => q)` admits a polynomially bounded halting schedule and
satisfies `Game.WithinTimeAndQueries` at every parameter `n`. -/
theorem withinTimeAndQueries_wordBirthdayDistinguisher {blockLen : ℕ → ℕ}
    (hblockLen : ComputableInPolyTime blockLen encUnary encUnary) (q : ℕ) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ComputesOracleInTime encBool T (wordBirthdayDistinguisher blockLen (fun _ => q)) ∧
      ∀ n, Game.WithinTimeAndQueries encBool n (T n 0, min q (2 ^ blockLen n))
        (wordBirthdayDistinguisher blockLen (fun _ => q)) := by
  obtain ⟨T, hpoly, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
      (isOraclePPT_wordBirthdayDistinguisher hblockLen (ComputableInPolyTime.const q))
  refine ⟨T, hpoly, hcomp, fun n => ⟨Game.withinOracleTime_iff.mpr ⟨T, le_rfl, hcomp⟩, ?_⟩⟩
  exact isQueryBounded_wordBirthdayDistinguisher blockLen (fun _ => q) n []

private theorem coe_birthday_lower_le (q m : ℕ) :
    min (((((q : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)) / (4 * (2 : ℝ≥0) ^ m) : ℝ≥0) : ℝ)) 0.63 ≤
      min ((q : ℝ) * (q - 1) / (4 * (2 : ℝ) ^ m)) 0.63 := by
  refine min_le_min ?_ le_rfl
  cases q with
  | zero => simp
  | succ k => simp [add_sub_cancel_right]

/-- Polymorphic birthday refutation for `E.prpRealGame` vs `prfIdealGame` against any resource
predicate `{Within}` admitting `wordBirthdayDistinguisher E.blockLen (fun _ => q)` at `(n, r)`.
-/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_of_within (E : BlockCipher)
    (q n : ℕ) {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (r : Resource)
    (hadmit : Within n r (wordBirthdayDistinguisher E.blockLen (fun _ => q)))
    (hsmall :
      ε n r <
        min (((min q (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
            ((min q (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
          (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100)) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
        (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
        Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r
    (wordBirthdayDistinguisher E.blockLen (fun _ => q)) hadmit ?_
  rw [← NNReal.coe_lt_coe]
  refine lt_of_lt_of_le (lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hsmall) ?_)
    (min_le_advantage_wordBirthdayDistinguisher E (fun _ => q) n)
  simpa only [NNReal.coe_min, show ((63 / 100 : ℝ≥0) : ℝ) = 0.63 by norm_num] using
    coe_birthday_lower_le (min q (2 ^ E.blockLen n)) (E.blockLen n)

/-- Polymorphic constant `1 / 2` birthday refutation once `1 ≤ E.blockLen n`, for any `{Within}`
admitting `wordBirthdayDistinguisher E.blockLen (fun _ => 2 ^ E.blockLen n)` at `(n, r)`. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_half_of_within (E : BlockCipher)
    {n : ℕ} (hpos : 1 ≤ E.blockLen n) {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource)
    (hadmit : Within n r (wordBirthdayDistinguisher E.blockLen (fun _ => 2 ^ E.blockLen n)))
    (hsmall : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
        (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r
    (wordBirthdayDistinguisher E.blockLen (fun _ => 2 ^ E.blockLen n)) hadmit
    (lt_of_lt_of_le hsmall
      (half_le_advantage_wordBirthdayDistinguisher E (fun _ => 2 ^ E.blockLen n) hpos le_rfl))

/-- Polymorphic birthday refutation for `prfRealGame` when `E.keyLen = id`. -/
theorem not_indistinguishableWithin_prfRealGame_of_within (E : BlockCipher) (hkey : E.keyLen = id)
    (q n : ℕ) {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (r : Resource)
    (hadmit : Within n r (wordBirthdayDistinguisher E.blockLen (fun _ => q)))
    (hsmall :
      ε n r <
        min (((min q (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
            ((min q (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
          (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100)) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m =>
          ProbComp.eval (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x) adversary m))
        (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
        Within ε := by
  intro hind
  refine not_indistinguishableWithin_prpRealGame_prfIdealGame_of_within E q n r hadmit hsmall ?_
  intro m r' adversary hw
  simpa only [eval_prpRealGame_eq_eval_prfRealGame hkey] using hind m r' adversary hw

/-- **Existential-schedule birthday refutation for `E.prpRealGame` vs. `prfIdealGame`**
([BonehShoup2023], Section 4.4.3): exhibits an explicit polynomially bounded halting schedule `T`
realizing `wordBirthdayDistinguisher E.blockLen (fun _ => q)`, refuting `Game.WithinTimeAndQueries`
indistinguishability whenever `ε n (T n 0, min q (2 ^ E.blockLen n))` is strictly below the
birthday lower bound (holding even if `ε n (t, q)` grows at larger `t`). -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday (E : BlockCipher)
    (q n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0} :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      (ε n (T n 0, min q (2 ^ E.blockLen n)) <
        min (((min q (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
            ((min q (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
          (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε) := by
  obtain ⟨T, hpoly, _, hw⟩ := withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime q
  exact ⟨T, hpoly, fun hsmall =>
    not_indistinguishableWithin_prpRealGame_prfIdealGame_of_within E q n
      (T n 0, min q (2 ^ E.blockLen n)) (hw n) hsmall⟩

/-- Existential-schedule constant `1 / 2` concrete birthday refutation once `1 ≤ E.blockLen n`. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_half (E : BlockCipher)
    {n : ℕ} (hpos : 1 ≤ E.blockLen n) {ε : ℕ → ℕ × ℕ → ℝ≥0} :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      (ε n (T n 0, 2 ^ E.blockLen n) < 1 / 2 →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε) := by
  obtain ⟨T, hpoly, _, hw⟩ :=
    withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime (2 ^ E.blockLen n)
  have hwn := hw n
  simp only [min_self] at hwn
  exact ⟨T, hpoly, fun hsmall =>
    not_indistinguishableWithin_prpRealGame_prfIdealGame_half_of_within E hpos
      (T n 0, 2 ^ E.blockLen n) hwn hsmall⟩

/-- PRF-experiment counterpart of `not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`
when `E.keyLen = id`. -/
theorem not_indistinguishableWithin_prfRealGame_of_birthday (E : BlockCipher) (hkey : E.keyLen = id)
    (q n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0} :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      (ε n (T n 0, min q (2 ^ E.blockLen n)) <
        min (((min q (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
            ((min q (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
          (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100) →
        ¬ Game.IndistinguishableWithin
            (fun adversary m => ProbComp.eval
              (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x) adversary m))
            (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
            (Game.WithinTimeAndQueries encBool) ε) := by
  obtain ⟨T, hpoly, _, hw⟩ := withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime q
  exact ⟨T, hpoly, fun hsmall =>
    not_indistinguishableWithin_prfRealGame_of_within E hkey q n
      (T n 0, min q (2 ^ E.blockLen n)) (hw n) hsmall⟩

end Cslib.Crypto
