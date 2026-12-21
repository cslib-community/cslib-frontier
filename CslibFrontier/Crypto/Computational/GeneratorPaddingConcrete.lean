/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.GeneratorPadding
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control reductions for padded generators

Original concrete-security infrastructure building on `Cslib.Crypto.GeneratorPadding`
([Holenstein2006], Section 5, final proof of Theorem 1) and
`Cslib.Probability.ControlTime.WithinControlProfile`, targeting concrete `#4088` PRG/padding
reductions:

* **Finite-control concrete reductions (`exists_withinControlProfile_test`,
  `indistinguishableWithin_of_control`):** tracks fixed work-tape, control-state, and
  encoded-length step overheads for `GeneratorPadding.test` via `samplePrepareControlProfile`
  (`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`, `#5285`) and transfers
  concrete `Game.IndistinguishableWithin _ _ WithinDistinguisherControl` bounds from raw
  generators to `generate`.

## Main results

* `Cslib.Crypto.GeneratorPadding.exists_withinControlProfile_test`: explicit finite-control bound
  for `GeneratorPadding.test` via `samplePrepareControlProfile`.
* `Cslib.Crypto.GeneratorPadding.indistinguishableWithin_of_control`: finite-control concrete
  `Game.IndistinguishableWithin` transfer for `GeneratorPadding.generate`.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006][Holenstein2006], Section 5, final proof of Theorem 1, for the underlying
  padding construction `GeneratorPadding.generate` and reduction `GeneratorPadding.test`
  (the finite-control reduction theorems are original formalization infrastructure).
-/

public section

namespace Cslib.Crypto.GeneratorPadding

open Probability Probability.ControlTime BitString Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite-control concrete reductions (`#5285`) -/

/-- Explicit finite-control bound for `GeneratorPadding.test`: whenever `seedBits` and `commonBits`
are unary polynomial-time computable, fixed reduction overheads `(kGlue, sGlue, c, d)`
independent of `adversary` and `n` lift any `WithinDistinguisherControl` adversary through
`test` at profile `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_test {seedBits commonBits : ℕ → ℕ}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          fun m word => test (seedBits m) (commonBits m) (adversary m) word := by
  have hsampPPT :
      IsPPTOn (encProd encUnary encBits) encBits
        fun x : ℕ × List Bool => BitString.sampleList (commonBits x.1 - seedBits x.1) := by
    realize_ppt
  let prep : (ℕ × List Bool) × List Bool → ℕ × List Bool :=
    fun z => (z.1.1, (z.1.2 ++ z.2).take (commonBits z.1.1 + 1))
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ :=
    exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hD =>
    (h n B (fun x => adversary x.1 x.2) hD).congr fun x => by
      simp only [test, prep]⟩

/-- **Concrete finite-control transfer for `GeneratorPadding.generate`**: whenever `seedBits` and
`commonBits` are unary polynomial-time computable with `seedBits n ≤ commonBits n` and
`seedBits n < outputBits n`, fixed reduction overheads `(kGlue, sGlue, c, d)` lift any
`WithinDistinguisherControl` bound `ε` on raw `generator` to `generate` at profile
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem indistinguishableWithin_of_control
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (commonBits n)).map
          (generate (seedBits n) (commonBits n) (generator n))) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (commonBits n + 1)) (adversary n))
      WithinDistinguisherControl
      (fun n B => ε n (samplePrepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_test hseedBits hcommon
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hadv => ?_⟩
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
  rw [advantage_eq (generator n) (adversary n) (hfits n) (hexpands n)]
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
    hraw n (samplePrepareControlProfile kGlue sGlue c d B)
      (fun m word => test (seedBits m) (commonBits m) (adversary m) word) (hmap n B adversary hadv)

end Cslib.Crypto.GeneratorPadding
