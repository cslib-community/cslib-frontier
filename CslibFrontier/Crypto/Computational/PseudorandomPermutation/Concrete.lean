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
import CslibFrontier.Tactic.Negligible

/-!
# Concrete PRP/PRF switching and birthday tightness bounds

This module equips pseudorandom permutation switching and the word-level birthday attack of
[BonehShoup2023], Sections 4.1.3 and 4.4.3, with concrete `Game.IndistinguishableWithin` bounds
over `Game.WithinQueries` and `Game.WithinTimeAndQueries`:

1. **Strong PRP vs. forgetful-sampler switching (`strongPRPForgetfulGame`):** Lifts
   `advantage_strongPRPIdealGame_forgetful_le` into concrete `(q, ε)` and `(t, q, ε)`
   `Game.IndistinguishableWithin` bounds
   (`indistinguishableWithin_strongPRPIdealGame_forgetful_queries`,
   `indistinguishableWithin_strongPRPIdealGame_forgetful`), together with asymptotic recovery when
   `(2 ^ blockLen n)⁻¹` is negligible.
2. **Ideal PRP/PRF switching:** Packages `advantage_prpIdealGame_prfIdealGame_le` cleanly into
   `Game.IndistinguishableWithin` over `Game.WithinQueries` and `Game.WithinTimeAndQueries`.
3. **Birthday lower-bound tightness (`wordBirthdayDistinguisher`):** Lifts
   `min_le_advantage_wordBirthdayDistinguisher`,
   `half_le_advantage_wordBirthdayDistinguisher`, and their `prfRealGame` counterparts into
   explicit `WithinTimeAndQueries` realizations and concrete `Game.IndistinguishableWithin`
   refutations (`not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`,
   `not_indistinguishableWithin_prpRealGame_prfIdealGame_half`,
   `not_indistinguishableWithin_prfRealGame_of_birthday`), showing that the `q.choose 2 / 2 ^ w`
   switching error is tight up to a constant factor.

## Main definitions

* `Cslib.Crypto.strongPRPForgetfulGame`: run of a `StrongPRPDistinguisher` against the lazy
  forgetful permutation sampler via `strongBitStringCodec`.

## Main results

* `Cslib.Crypto.indistinguishableWithin_strongPRPIdealGame_forgetful_queries`,
  `Cslib.Crypto.indistinguishableWithin_strongPRPIdealGame_forgetful`: concrete `(q, ε)` and
  `(t, q, ε)` bidirectional switching against the forgetful sampler.
* `Cslib.Crypto.indistinguishable_strongPRPIdealGame_forgetful_of_concrete`: asymptotic recovery
  from concrete bidirectional switching.
* `Cslib.Crypto.indistinguishableWithin_prpIdealGame_prfIdealGame_queries`,
  `Cslib.Crypto.indistinguishableWithin_prpIdealGame_prfIdealGame`: concrete `(q, ε)` and
  `(t, q, ε)` ideal PRP/PRF switching.
* `Cslib.Crypto.withinTimeAndQueries_wordBirthdayDistinguisher`: explicit `(t, q)` realization of
  `wordBirthdayDistinguisher` for polynomial-time `blockLen` and `Q`.
* `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`,
  `Cslib.Crypto.not_indistinguishableWithin_prpRealGame_prfIdealGame_half`,
  `Cslib.Crypto.not_indistinguishableWithin_prfRealGame_of_birthday`: concrete birthday
  lower-bound refutations of `Game.IndistinguishableWithin`.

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

/-- **Concrete `(q, ε)` bidirectional switching against the forgetful sampler**
([BonehShoup2023], Section 4.1.3). -/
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

/-- **Concrete `(t, q, ε)` bidirectional switching against the forgetful sampler.** -/
theorem indistinguishableWithin_strongPRPIdealGame_forgetful (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (strongPRPIdealGame blockLen adversary n))
      (strongPRPForgetfulGame blockLen)
      (Game.WithinTimeAndQueries encBool)
      fun n r => (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n (_, q) adversary ⟨_, hq⟩
  exact indistinguishableWithin_strongPRPIdealGame_forgetful_queries blockLen n q adversary hq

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
  simpa only [Nat.cast_mul] using hneg.polynomiallyBounded_mul hQ.choose_two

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

/-- **Concrete `(t, q, ε)` ideal PRP/PRF switching** over `Game.WithinTimeAndQueries`. -/
theorem indistinguishableWithin_prpIdealGame_prfIdealGame (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prpIdealGame blockLen adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame blockLen blockLen adversary n))
      (Game.WithinTimeAndQueries encBool)
      fun n r => (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n (_, q) adversary ⟨_, hq⟩
  exact indistinguishableWithin_prpIdealGame_prfIdealGame_queries blockLen n q adversary hq

/-! ### Concrete birthday lower bounds and tightness refutations -/

/-- When `blockLen` and `Q` are unary polynomial-time computable, `wordBirthdayDistinguisher` admits
a polynomially bounded halting schedule and satisfies `Game.WithinTimeAndQueries` at every
parameter `n`. -/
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

/-- **Concrete birthday tightness refutation for `E.prpRealGame` vs. `prfIdealGame`**
([BonehShoup2023], Section 4.4.3): for any block cipher `E`, polynomial-time query schedule `Q`, and
security parameter `n`, any `Game.WithinTimeAndQueries` indistinguishability claim with error below
the quadratic birthday bound `min (q * (q - 1) / (4 * 2 ^ E.blockLen n)) (63 / 100)` (where
`q = min (Q n) (2 ^ E.blockLen n)`) is refuted. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday (E : BlockCipher)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) (n : ℕ)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hsmall : ∀ t : ℕ,
      ε n (t, min (Q n) (2 ^ E.blockLen n)) <
        min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
            ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
          (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100)) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
        (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
        (Game.WithinTimeAndQueries encBool) ε := by
  intro hind
  obtain ⟨T, -, -, hw⟩ := withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime hQ
  let q : ℕ := min (Q n) (2 ^ E.blockLen n)
  have hadv := hind n (T n 0, q) (wordBirthdayDistinguisher E.blockLen Q) (hw n)
  have hlow : min ((q : ℝ) * (q - 1) / (4 * 2 ^ E.blockLen n)) 0.63 ≤ _ :=
    min_le_advantage_wordBirthdayDistinguisher E Q n
  have hreal : ((ε n (T n 0, q) : ℝ≥0) : ℝ) <
      min ((q : ℝ) * (q - 1) / (4 * (2 : ℝ) ^ E.blockLen n)) 0.63 := by
    refine lt_of_lt_of_le (NNReal.coe_lt_coe.mpr (hsmall (T n 0))) ?_
    simpa only [NNReal.coe_min, show ((63 / 100 : ℝ≥0) : ℝ) = 0.63 by norm_num] using
      coe_birthday_lower_le q (E.blockLen n)
  exact (NNReal.coe_le_coe.mpr hadv).not_gt (lt_of_lt_of_le hreal hlow)

/-- Constant `1 / 2` concrete birthday refutation once `1 ≤ E.blockLen n` and
`2 ^ E.blockLen n ≤ q`. -/
theorem not_indistinguishableWithin_prpRealGame_prfIdealGame_half (E : BlockCipher)
    {n q : ℕ} (hpos : 1 ≤ E.blockLen n) (hq : 2 ^ E.blockLen n ≤ q)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hsmall : ∀ t : ℕ, ε n (t, 2 ^ E.blockLen n) < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
        (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
        (Game.WithinTimeAndQueries encBool) ε := by
  intro hind
  obtain ⟨T, -, -, hw⟩ := withinTimeAndQueries_wordBirthdayDistinguisher E.blockLen_polyTime
    (ComputableInPolyTime.const q)
  have hw' := hw n
  simp only [min_eq_right hq] at hw'
  have hadv := hind n (T n 0, 2 ^ E.blockLen n)
    (wordBirthdayDistinguisher E.blockLen (fun _ => q)) hw'
  have hhalf := half_le_advantage_wordBirthdayDistinguisher E (fun _ => q) hpos hq
  exact (hsmall (T n 0)).not_ge (hhalf.trans hadv)

/-- PRF-experiment counterpart of `not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday`
when `E.keyLen = id`. -/
theorem not_indistinguishableWithin_prfRealGame_of_birthday (E : BlockCipher) (hkey : E.keyLen = id)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) (n : ℕ)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hsmall : ∀ t : ℕ,
      ε n (t, min (Q n) (2 ^ E.blockLen n)) <
        min (((min (Q n) (2 ^ E.blockLen n) : ℕ) : ℝ≥0) *
            ((min (Q n) (2 ^ E.blockLen n) - 1 : ℕ) : ℝ≥0) /
          (4 * (2 : ℝ≥0) ^ E.blockLen n)) (63 / 100)) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m =>
          ProbComp.eval (prfRealGame E.blockLen (fun k x => E.encrypt k.length k x) adversary m))
        (fun adversary m => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary m))
        (Game.WithinTimeAndQueries encBool) ε := by
  intro hind
  refine not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday E hQ n hsmall ?_
  intro m r adversary hw
  simpa only [eval_prpRealGame_eq_eval_prfRealGame hkey] using hind m r adversary hw

end Cslib.Crypto
