/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.GeneratorPadding
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security and finite-control reductions for padded generators

Original concrete-security infrastructure building on `Cslib.Crypto.GeneratorPadding`
([Holenstein2006], Section 5, final proof of Theorem 1) and
`Cslib.Probability.ControlTime.WithinControlProfile`:

* **Statistical `CloseTo` lifts** (`closeTo_ideal_padding`, `closeTo_generate_of_closeTo`,
  `ne_ideal_distribution_of_le`): whenever `seedBits ≤ commonBits` and `seedBits < outputBits`,
  `ε`-closeness of a raw distribution (or `(uniformList seedBits).map generator`) to
  `uniformList outputBits` preserves `ε`-closeness under uniform suffix padding and under
  `GeneratorPadding.generate`; conversely `ideal_distribution` fails whenever
  `outputBits ≤ seedBits ≤ commonBits`.
* **Finite-control concrete reductions and asymptotic recovery**
  (`exists_withinControlProfile_test`, `indistinguishableWithin_of_control`,
  `computationallyIndistinguishable_of_controlWithin`): tracks fixed work-tape, control-state, and
  encoded-length step overheads for `GeneratorPadding.test` via `samplePrepareControlProfile`
  (`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`, `#5285`), transfers
  concrete `Game.IndistinguishableWithin _ _ WithinDistinguisherControl` bounds from raw
  generators to `generate`, and recovers `ComputationallyIndistinguishable` when the raw error
  surface is negligible for every polynomially bounded step profile (`#4088`, `#11120`).

## Main results

* `Cslib.Crypto.GeneratorPadding.closeTo_ideal_padding`: uniform suffix padding preserves
  `CloseTo` to uniform words when `seedBits < outputBits`.
* `Cslib.Crypto.GeneratorPadding.closeTo_generate_of_closeTo`: `CloseTo` lift for
  `GeneratorPadding.generate`.
* `Cslib.Crypto.GeneratorPadding.ne_ideal_distribution_of_le`: necessity of `seedBits < outputBits`
  in `ideal_distribution`.
* `Cslib.Crypto.GeneratorPadding.exists_withinControlProfile_test`: explicit finite-control bound
  for `GeneratorPadding.test` via `samplePrepareControlProfile`.
* `Cslib.Crypto.GeneratorPadding.indistinguishableWithin_of_control`: finite-control concrete
  `Game.IndistinguishableWithin` transfer for `GeneratorPadding.generate`.
* `Cslib.Crypto.GeneratorPadding.computationallyIndistinguishable_of_controlWithin`: asymptotic
  recovery of `ComputationallyIndistinguishable` for `GeneratorPadding.generate`.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006][Holenstein2006], Section 5, final proof of Theorem 1, for the underlying
  padding construction `GeneratorPadding.generate` and reduction `GeneratorPadding.test`
  (the statistical `CloseTo` padding lifts, expansion-necessity witness, and finite-control
  reduction theorems are original formalization infrastructure).
-/

public section

namespace Cslib.Crypto.GeneratorPadding

open Probability Probability.ControlTime BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Statistical `CloseTo` lifts and necessity of `seedBits < outputBits` -/

/-- Statistical `ε`-closeness of an arbitrary raw word distribution `raw` to
`uniformList outputBits` is preserved by uniform suffix padding whenever `seedBits < outputBits`
(including `ε = 0` when `raw = uniformList outputBits`). -/
theorem closeTo_ideal_padding (seedBits outputBits commonBits : ℕ) (raw : PMF (List Bool))
    {ε : ℝ≥0∞} (hexpands : seedBits < outputBits)
    (hclose : CloseTo raw (uniformList outputBits) ε) :
    CloseTo
      (raw.bind fun word =>
        (uniformList (commonBits - seedBits)).map
          (fun padding => (word ++ padding).take (commonBits + 1)))
      (uniformList (commonBits + 1)) ε := by
  let mix : List Bool → PMF (List Bool) := fun word =>
    (uniformList (commonBits - seedBits)).map
      (fun padding => (word ++ padding).take (commonBits + 1))
  rw [← ideal_distribution (seedBits := seedBits) (outputBits := outputBits)
    (commonBits := commonBits) hexpands]
  exact hclose.bind_left mix

/-- If `(uniformList seedBits).map generator` is within statistical distance `ε` of
`uniformList outputBits` for `seedBits < outputBits` and `seedBits ≤ commonBits`, then the padded
generator output is within statistical distance `ε` of `uniformList (commonBits + 1)`. -/
theorem closeTo_generate_of_closeTo (seedBits outputBits commonBits : ℕ)
    (generator : List Bool → List Bool) {ε : ℝ≥0∞}
    (hfits : seedBits ≤ commonBits) (hexpands : seedBits < outputBits)
    (hclose : CloseTo ((uniformList seedBits).map generator) (uniformList outputBits) ε) :
    CloseTo ((uniformList commonBits).map (generate seedBits commonBits generator))
      (uniformList (commonBits + 1)) ε := by
  rw [generate_distribution generator hfits]
  exact closeTo_ideal_padding seedBits outputBits commonBits _ hexpands hclose

/-- `ideal_distribution` genuinely requires `seedBits < outputBits`: whenever
`outputBits ≤ seedBits` and `seedBits ≤ commonBits`, every padded output word has length at most
`commonBits < commonBits + 1`, so the ideal padding law never equals `uniformList (commonBits + 1)`.
-/
theorem ne_ideal_distribution_of_le {seedBits outputBits commonBits : ℕ}
    (hle : outputBits ≤ seedBits) (hfits : seedBits ≤ commonBits) :
    (do
      let word ← uniformList outputBits
      (uniformList (commonBits - seedBits)).map (fun padding => (word ++ padding).take
        (commonBits + 1))) ≠ uniformList (commonBits + 1) := by
  intro heq
  have hmem : List.replicate (commonBits + 1) false ∈ (uniformList (commonBits + 1)).support :=
    mem_support_uniformList_iff.mpr List.length_replicate
  rw [← heq] at hmem
  supp_cases hmem with ⟨word, hword, padding, hpad, htake⟩
  have hlen1 : (List.replicate (commonBits + 1) false).length = commonBits + 1 :=
    List.length_replicate
  have hlen2 : ((word ++ padding).take (commonBits + 1)).length ≤ commonBits := by
    have hw := length_of_mem_support_uniformList hword
    have hp := length_of_mem_support_uniformList hpad
    rw [List.length_take, List.length_append, hw, hp]
    omega
  rw [← htake] at hlen1
  omega

/-! ### Finite-control concrete reductions and asymptotic recovery (`#5285`) -/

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

/-- Recover uniform strict-PPT `ComputationallyIndistinguishable` for `GeneratorPadding.generate`
from finite-control `WithinDistinguisherControl` bounds on the raw generator whose error surface
is negligible for every polynomially bounded step profile (`#4088`, `#5285`, `#11120`). -/
theorem computationallyIndistinguishable_of_controlWithin
    {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable
      (fun n => (uniformList (commonBits n)).map
        (generate (seedBits n) (commonBits n) (generator n)))
      (fun n => uniformList (commonBits n + 1)) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hctrl⟩ :=
    indistinguishableWithin_of_control hseedBits hcommon hfits hexpands hraw
  exact indistinguishable_of_controlWithin hctrl fun B hB =>
    hneg (samplePrepareControlProfile kGlue sGlue c d B) (polynomiallyBounded_samplePrepareSteps hB)

end Cslib.Crypto.GeneratorPadding
