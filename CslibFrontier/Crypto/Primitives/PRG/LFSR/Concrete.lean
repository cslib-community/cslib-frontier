/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete LFSR `WithinTime` refutations in `Game.IndistinguishableWithin`

This module lifts the word-level polynomial-time distinguisher of
`CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR` into
`Cslib.Crypto.Game.IndistinguishableWithin`:

* `Cslib.Crypto.PRG.LFSR.exists_withinTime_rerunDistinguisher`,
  `Cslib.Crypto.PRG.LFSR.advantage_prg_rerunDistinguisher`, and
  `Cslib.Crypto.PRG.LFSR.not_indistinguishableWithin_wordGenerator`: genuine word-level
  `Game.WithinTime encBool` polynomial-time concrete refutation for any polynomial-time LFSR
  family with `n < ℓ n`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 3.8, p. 75.
-/

public section

namespace Cslib.Crypto.PRG.LFSR

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- **Explicit polynomial halting-time realization** of `rerunDistinguisher taps ℓ` under
`Game.WithinTime encBool` whenever `taps` and `ℓ` are unary-to-bits / unary polynomial-time
computable. -/
theorem exists_withinTime_rerunDistinguisher {taps : ℕ → List Bool} {ℓ : ℕ → ℕ}
    (htaps : ComputableInPolyTime taps encUnary encBits)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ n, Game.WithinTime encBool n (T n) (rerunDistinguisher taps ℓ) := by
  obtain ⟨T₀, hT₀, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp
    (isPPT_rerunDistinguisher (computableInPolyTime_wordGenerator htaps hℓ))
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let T : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  refine ⟨T, hT, fun n => Game.withinTime_iff.mpr ⟨T₀, ?_, hcomp⟩⟩
  simpa only [Function.uncurry_apply_pair, T, add_zero] using hle (n, 0)

/-- At every parameter `n` with `n < ℓ n`, `rerunDistinguisher taps ℓ` distinguishes `wordGenerator`
from uniform words in `prgRealGame` / `prgIdealGame` with advantage `1 / 2`. -/
theorem advantage_prg_rerunDistinguisher (taps : ℕ → List Bool) {ℓ : ℕ → ℕ} {n : ℕ}
    (hℓ : n < ℓ n) :
    Game.advantage
      (ProbComp.eval (prgRealGame (wordGenerator taps ℓ) (rerunDistinguisher taps ℓ) n))
      (ProbComp.eval (prgIdealGame ℓ (rerunDistinguisher taps ℓ) n)) = 1 / 2 := by
  have hadv : (wordFamily (wordGenerator taps ℓ) ℓ n).advantage
      (predictionTest ⟨n, hℓ⟩ (predictor (taps n) n n)) = 1 / 2 := by
    rw [wordFamily_wordGenerator, advantage_predictionTest_predictor _ ⟨n, hℓ⟩ le_rfl]
  rw [eval_prgRealGame, eval_prgIdealGame,
    ← PRG.wordFamily_realExperiment (length_wordGenerator taps ℓ),
    ← PRG.wordFamily_idealExperiment]
  have hreal : (wordFamily (wordGenerator taps ℓ) ℓ n).realExperiment
      (fun bits => ProbComp.eval (rerunDistinguisher taps ℓ n (List.ofFn bits))) =
      (wordFamily (wordGenerator taps ℓ) ℓ n).realExperiment
        (predictionTest ⟨n, hℓ⟩ (predictor (taps n) n n)) := by
    congr 1
    funext bits
    exact eval_rerunDistinguisher_ofFn taps hℓ bits
  have hideal : Generator.idealExperiment
      (fun bits : BitString (ℓ n) =>
        ProbComp.eval (rerunDistinguisher taps ℓ n (List.ofFn bits))) =
      Generator.idealExperiment (predictionTest ⟨n, hℓ⟩ (predictor (taps n) n n)) := by
    congr 1
    funext bits
    exact eval_rerunDistinguisher_ofFn taps hℓ bits
  rw [hreal, hideal]
  apply NNReal.coe_injective
  rw [← Generator.advantage_eq_game, hadv]
  norm_num

/-- **Word-level `Game.WithinTime` refutation for any polynomial-time LFSR family**: whenever
`taps` and `ℓ` are polynomial-time computable and `n < ℓ n`, any `Game.WithinTime encBool`
indistinguishability bound with `∀ t, ε n t < 1 / 2` is refuted by `rerunDistinguisher taps ℓ`. -/
theorem not_indistinguishableWithin_wordGenerator {taps : ℕ → List Bool} {ℓ : ℕ → ℕ}
    (htaps : ComputableInPolyTime taps encUnary encBits)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {n : ℕ} (hn : n < ℓ n)
    {ε : ℕ → ℕ → ℝ≥0} (hsmall : ∀ t : ℕ, ε n t < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (wordGenerator taps ℓ) A m))
        (fun A m => ProbComp.eval (prgIdealGame ℓ A m))
        (Game.WithinTime encBool) ε := by
  intro h
  obtain ⟨T, -, hw⟩ := exists_withinTime_rerunDistinguisher htaps hℓ
  have hle := h n (T n) (rerunDistinguisher taps ℓ) (hw n)
  rw [advantage_prg_rerunDistinguisher taps hn] at hle
  exact absurd (hsmall (T n)) (not_lt.mpr hle)

end Cslib.Crypto.PRG.LFSR
