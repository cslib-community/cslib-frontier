/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.HardCore.NoUniversal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Last
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security and barriers for hard-core predicates

Provides explicit finite-control machine-overhead accounting (`ControlTime.ControlProfile`) and
concrete `Game.IndistinguishableWithin` / `Game.SuccWithin` transfers for
`Cslib.Crypto.HardCore` and `Cslib.Crypto.appendPredicate`
(`CslibFrontier/Crypto/Computational/HardCore.lean`,
`CslibFrontier/Crypto/Computational/HardCore/NoUniversal.lean`), together with asymptotic recovery
and unconditional quantitative refutations:

* **Finite-control PRG reduction (`exists_withinControlProfile_hardCorePredictor`,
  `indistinguishableWithin_hardCoreIdeal_of_control`,
  `indistinguishableWithin_uniform_of_control`):**
  Constructively charges deterministic bit-appending preparation and trial-bit post-processing
  (`hardCorePredictorSteps`, `hardCorePredictorControlProfile`) for `hardCorePredictor` with
  fixed `(kGlue, sGlue, c, d)` independent of the distinguisher and security parameter `n`,
  removing caller-supplied resource-admission premises (`#4088`).
* **Asymptotic recovery (`hardCore_of_controlWithin`, `hardCore_indistinguishable_of_controlWithin`,
  `hardCore_pseudorandomGenerator_of_controlWithin`):** Recover uniform strict-PPT `HardCore`,
  `ComputationallyIndistinguishable`, and `PseudorandomGenerator` from negligible finite-control
  bounds along polynomially bounded profiles.
* **Concrete `appendPredicate` inversion preservation (`WithinInverterControl`,
  `exists_withinControlProfile_guessBitInverter`,
  `succWithin_inversionGame_appendPredicate_of_control`,
  `oneWay_appendPredicate_of_controlWithin`):**
  Tracks the two-stage `samplePrepare` overhead of `guessBitInverter` to transfer concrete
  `Game.SuccWithin` inversion hardness (with factor-`2` loss) to `appendPredicate f b`.
* **Concrete and finite-control barriers (`not_indistinguishableWithin_prediction_appendPredicate`,
  `not_indistinguishableWithin_prg_appendPredicate`, `not_indistinguishableWithin_prediction_zero`,
  `not_indistinguishableWithin_prediction_id`):** Refutes prediction and PRG indistinguishability
  below `(2 : ℝ≥0)⁻¹` via explicit finite-control predictors and distinguishers.

## Main definitions

* `Cslib.Crypto.hardCorePredictorSteps`, `Cslib.Crypto.hardCorePredictorControlProfile`:
  finite-control step schedule and lifted `ControlProfile` for `hardCorePredictor`.
* `Cslib.Crypto.WithinInverterControl`: finite-control `ControlProfile` admissibility predicate for
  `Cslib.Crypto.Inverter`.
* `Cslib.Crypto.lastTwoEqualDistinguisher`: PRG distinguisher testing equality of the last two
  output bits.

## Main results

* `Cslib.Crypto.polynomiallyBounded_hardCorePredictorSteps`: polynomial closure of
  `hardCorePredictorSteps`.
* `Cslib.Crypto.exists_withinControlProfile_hardCorePredictor`: fixed finite-control machine
  overhead for `hardCorePredictor`.
* `Cslib.Crypto.indistinguishableWithin_hardCoreIdeal_of_control`,
  `Cslib.Crypto.indistinguishableWithin_uniform_of_control`: concrete finite-control PRG transfer
  from prediction unpredictability.
* `Cslib.Crypto.hardCore_of_controlWithin`,
  `Cslib.Crypto.hardCore_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.hardCore_pseudorandomGenerator_of_controlWithin`: asymptotic recovery from concrete
  finite-control prediction security.
* `Cslib.Crypto.exists_withinControlProfile_guessBitInverter`,
  `Cslib.Crypto.succWithin_inversionGame_appendPredicate_of_control`,
  `Cslib.Crypto.oneWay_of_controlWithin`, `Cslib.Crypto.oneWay_appendPredicate_of_controlWithin`:
  concrete and asymptotic `guessBitInverter` transfer for `appendPredicate`.
* `Cslib.Crypto.not_indistinguishableWithin_prediction_appendPredicate`,
  `Cslib.Crypto.exists_controlProfile_lastBitPredictor`,
  `Cslib.Crypto.not_indistinguishableWithin_prg_appendPredicate`,
  `Cslib.Crypto.exists_controlProfile_lastTwoEqualDistinguisher`,
  `Cslib.Crypto.not_indistinguishableWithin_prediction_zero`,
  `Cslib.Crypto.not_indistinguishableWithin_prediction_id`: unconditional concrete and
  finite-control `2⁻¹` separation barriers.

## References

* [O. Goldreich, *Foundations of Cryptography (Fragments of a Book – Version 2.03)*,
  1998 draft][Goldreich1998Fragments], Theorem 3.4.1, p. 91.
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft `r4.pdf` of
  March 2007][Goldreich2007DraftR4], Exercise 7.8, p. 306.
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control `HardCore` PRG reduction and asymptotic recovery -/

/-- Step schedule achieved by deterministic input preparation (`prepareSteps`) followed by
constant-time trial-bit post-processing (`gluePoly`) in `hardCorePredictor`. -/
@[expose] def hardCorePredictorSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (prepareSteps c d t) (gluePoly c d)

/-- Finite-control `ControlProfile` lifted across `hardCorePredictor` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def hardCorePredictorControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := hardCorePredictorSteps c d B.profile

/-- Polynomial closure of `hardCorePredictorSteps`. -/
theorem polynomiallyBounded_hardCorePredictorSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (hardCorePredictorSteps c d t) :=
  polynomiallyBounded_seqTime
    (polynomiallyBounded_prepareSteps ht) (polynomiallyBounded_gluePoly c d)

private theorem exists_controlProfile_hardCorePredictor_trial (trial : Bool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n
          (hardCorePredictorControlProfile kGlue sGlue c d B)
          (hardCorePredictor adversary trial) := by
  let prep : ℕ × List Bool → ℕ × List Bool := fun x => (x.1, x.2 ++ [trial])
  have hprep : ComputableInPolyTime prep
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt [prep]
  let post : Bool → Bool := fun accept => if accept then trial else !trial
  have hpost : ComputableInPolyTime post encBool encBool := by
    fun_prop
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := max c₁ c₂
  let d := max d₁ d₂
  refine ⟨k₁ + k₂ + 4, s₁ + s₂ + compOverheadStates + compOverheadStates,
    c, d, le_trans hc₁ (le_max_left _ _), le_trans hd₁ (le_max_left _ _),
    fun n B adversary hD => ?_⟩
  have hstage1 : ComputesInControlTimeOn (encProd encUnary encBits) encBool
      (B.tapes + k₁ + 2) (s₁ + B.states + compOverheadStates)
      (fun x => prepareSteps c d B.profile (encProd encUnary encBits x).length)
      (fun x => adversary x.1 (x.2 ++ [trial])) := by
    refine (h1 hD).mono le_rfl le_rfl fun x => ?_
    have hg : gluePoly c₁ d₁ (encProd encUnary encBits x).length ≤
        gluePoly c d (encProd encUnary encBits x).length :=
      gluePoly_mono (le_max_left c₁ c₂) (le_max_left d₁ d₂) le_rfl
    have hse := stepEnvelope_mono B.profile hg
    simp only [prepareSteps]
    omega
  have hstage2 : ComputesInControlTimeOn encBool encBool k₂ s₂
      (fun b => gluePoly c d (encBool b).length) (fun b => pure (post b)) :=
    h2.mono le_rfl le_rfl fun _ => gluePoly_mono (le_max_right c₁ c₂) (le_max_right d₁ d₂) le_rfl
  have hcomb := hstage1.bind_seqTime (gluePoly_mono_right c d) hstage2
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [hardCorePredictorControlProfile]; omega
  · dsimp only [hardCorePredictorControlProfile]; omega
  · simp only [hardCorePredictor, trialPredictor, post, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm

/-- Explicit finite-control overhead for `hardCorePredictor`: fixed constants `(kGlue, sGlue, c, d)`
independent of `adversary`, `trial`, and `n` lift any `WithinDistinguisherControl` adversary `D` to
`hardCorePredictor D trial` at profile `hardCorePredictorControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_hardCorePredictor :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher) (trial : Bool),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (hardCorePredictorControlProfile kGlue sGlue c d B)
          (hardCorePredictor adversary trial) := by
  obtain ⟨kF, sF, cF, dF, hcF, hdF, hF⟩ := exists_controlProfile_hardCorePredictor_trial false
  obtain ⟨kT, sT, cT, dT, hcT, hdT, hT⟩ := exists_controlProfile_hardCorePredictor_trial true
  let k := max kF kT
  let s := max sF sT
  let c := max cF cT
  let d := max dF dT
  refine ⟨k, s, c, d, le_trans hcF (le_max_left _ _), le_trans hdF (le_max_left _ _),
    fun n B adversary trial hD => ?_⟩
  have monoLift {k₀ s₀ c₀ d₀ : ℕ} (hk : k₀ ≤ k) (hs : s₀ ≤ s) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
      (h : WithinDistinguisherControl n (hardCorePredictorControlProfile k₀ s₀ c₀ d₀ B)
        (hardCorePredictor adversary trial)) :
      WithinDistinguisherControl n (hardCorePredictorControlProfile k s c d B)
        (hardCorePredictor adversary trial) := by
    refine h.mono ?_ ?_ fun _ => ?_
    · dsimp only [hardCorePredictorControlProfile]; omega
    · dsimp only [hardCorePredictorControlProfile]; omega
    · refine seqTime_le (fun m => ?_) (fun m => gluePoly_mono hc hd le_rfl)
        (gluePoly_mono_right c d) _
      have hg := gluePoly_mono hc hd (le_refl m)
      have hse := stepEnvelope_mono B.profile hg
      simp only [prepareSteps]
      omega
  cases trial
  · exact monoLift (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (hF n B adversary hD)
  · exact monoLift (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (hT n B adversary hD)

/-- **Concrete finite-control hard-core ideal hybrid:** any concrete `WithinDistinguisherControl`
unpredictability bound `ε` for `predictionGame f predicate` yields fixed reduction overheads
`(kGlue, sGlue, c, d)` under which distinguishing `f seed ++ [predicate seed]` from
`hardCoreIdeal f n` has advantage at most `ε n (hardCorePredictorControlProfile kGlue sGlue c d B)`.
-/
theorem indistinguishableWithin_hardCoreIdeal_of_control
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
        (fun D n => distinguishingGame (hardCoreIdeal f n) (D n))
        WithinDistinguisherControl
        (fun n B => ε n (hardCorePredictorControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_hardCorePredictor
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => ?_⟩
  have h0 : predictionAdvantage f predicate (hardCorePredictor D false) n ≤
      ε n (hardCorePredictorControlProfile kGlue sGlue c d B) :=
    hpred n _ (hardCorePredictor D false) (hmap n B D false hD)
  have h1 : predictionAdvantage f predicate (hardCorePredictor D true) n ≤
      ε n (hardCorePredictorControlProfile kGlue sGlue c d B) :=
    hpred n _ (hardCorePredictor D true) (hmap n B D true hD)
  refine (hardCore_advantage_le f predicate D n).trans ?_
  calc
    (predictionAdvantage f predicate (hardCorePredictor D false) n +
        predictionAdvantage f predicate (hardCorePredictor D true) n) / 2
      ≤ (ε n (hardCorePredictorControlProfile kGlue sGlue c d B) +
          ε n (hardCorePredictorControlProfile kGlue sGlue c d B)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h0 h1) (by positivity)
    _ = ε n (hardCorePredictorControlProfile kGlue sGlue c d B) := by
        apply NNReal.coe_injective
        push_cast
        ring

/-- **Concrete finite-control PRG transfer:** when `f` preserves uniform `n`-bit seeds, concrete
`WithinDistinguisherControl` unpredictability of `predicate` gives concrete
`WithinDistinguisherControl` pseudorandomness of `seed ↦ f seed ++ [predicate seed]` against
`BitString.uniformList (n + 1)`. -/
theorem indistinguishableWithin_uniform_of_control
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
        (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
        WithinDistinguisherControl
        (fun n B => ε n (hardCorePredictorControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hind⟩ :=
    indistinguishableWithin_hardCoreIdeal_of_control hpred
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  have hideal : hardCoreIdeal f = fun n => BitString.uniformList (n + 1) := by
    funext n
    change (BitString.uniformList n).bind
      ((fun word => (PMF.uniformOfFintype Bool).map (fun bit => word ++ [bit])) ∘ f) = _
    rw [← PMF.bind_map, huniform]
    exact (BitString.uniformList_snoc n).symm
  simpa only [hideal] using hind

/-- Recover asymptotic `HardCore` from efficient predicate evaluation and concrete
`WithinDistinguisherControl` unpredictability whose error surface is negligible for every
polynomially bounded step profile. -/
theorem hardCore_of_controlWithin {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hp : ComputableInPolyTime predicate encBits encBool)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    HardCore f predicate := by
  refine HardCore.of_unpredictable hp fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hpred n B adversary (hw n)

/-- Recover asymptotic `ComputationallyIndistinguishable` against `hardCoreIdeal f` directly from
concrete `WithinDistinguisherControl` prediction bounds. -/
theorem hardCore_indistinguishable_of_controlWithin
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable
      (generatorEnsemble fun seed => f seed ++ [predicate seed]) (hardCoreIdeal f) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hind⟩ := indistinguishableWithin_hardCoreIdeal_of_control hpred
  intro adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  have hneg' : Negligible fun n => ε n (hardCorePredictorControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_hardCorePredictorSteps hB)
  exact negligible_of_le hneg' fun n => by
    simpa only [eval_prgRealGame] using hind n B adversary (hw n)

/-- Recover `PseudorandomGenerator` (`n + 1` output length) directly from efficient `f` and
`predicate`, length preservation, uniformity preservation, and negligible finite-control prediction
error. -/
theorem hardCore_pseudorandomGenerator_of_controlWithin
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hp : ComputableInPolyTime predicate encBits encBool)
    (hlen : ∀ word, (f word).length = word.length)
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    PseudorandomGenerator (fun seed => f seed ++ [predicate seed]) (fun n => n + 1) :=
  (hardCore_of_controlWithin hp hpred hneg).pseudorandomGenerator hf hlen huniform

/-! ### 2. Finite-control `appendPredicate` inversion preservation -/

/-- A one-way-function `Inverter` runs within the finite-control profile `B` on
`encProd encUnary encBits (n, image)`. -/
abbrev WithinInverterControl (_n : ℕ) (B : ControlProfile) (adversary : Inverter) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits _n B fun x => adversary x.1 x.2

/-- Recover asymptotic `OneWay f` from polynomial-time evaluation and negligible finite-control
`WithinInverterControl` success probability. -/
theorem oneWay_of_controlWithin {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n))
      WithinInverterControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWay f := by
  refine OneWay.of_inversion_negligible hf fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hinv n B adversary (hw n)

/-- Explicit finite-control overhead for `guessBitInverter`: fixed reduction constants
`(kGlue, sGlue, c, d)` lift any `WithinInverterControl` inverter `I` to `guessBitInverter I` at
profile `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_guessBitInverter :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Inverter),
        WithinInverterControl n B adversary →
        WithinInverterControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (guessBitInverter adversary) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBool fun _ => ProbComp.uniform Bool := by
    realize_ppt
  let prep : (ℕ × List Bool) × Bool → ℕ × List Bool := fun z => (z.1.1, z.1.2 ++ [z.2])
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsamp hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hI =>
    (h n B (fun x => adversary x.1 x.2) hI).congr fun x => by
      simp only [guessBitInverter, prep, ProbComp.eval_bind]⟩

/-- Concrete finite-control inversion preservation under `appendPredicate`: any
`WithinInverterControl` success bound `ε` on `inversionGame f` yields
`2 * ε n (samplePrepareControlProfile kGlue sGlue c d B)` on
`inversionGame (appendPredicate f b)`. -/
theorem succWithin_inversionGame_appendPredicate_of_control
    {f : List Bool → List Bool} (b : List Bool → Bool)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n))
      WithinInverterControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun I n => ProbComp.eval (inversionGame (appendPredicate f b) I n))
        WithinInverterControl
        (fun n B => 2 * ε n (samplePrepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_guessBitInverter
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using hinv.of_reduction guessBitInverter
    (fun _ => samplePrepareControlProfile kGlue sGlue c d) (fun _ _ => 2) (fun _ _ => 0) hmap
    fun n _ adversary _ => by
      simpa using succProbability_inversionGame_appendPredicate_le f b adversary n

/-- Recover asymptotic `OneWay (appendPredicate f b)` directly from concrete `WithinInverterControl`
inversion security of `f` and efficient evaluation of `f` and `b`. -/
theorem oneWay_appendPredicate_of_controlWithin
    {f : List Bool → List Bool} {b : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hb : ComputableInPolyTime b encBits encBool)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n))
      WithinInverterControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWay (appendPredicate f b) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hsucc⟩ :=
    succWithin_inversionGame_appendPredicate_of_control b hinv
  refine oneWay_of_controlWithin (computableInPolyTime_appendPredicate hf hb) hsucc fun B hB => ?_
  exact (hneg _ (polynomiallyBounded_samplePrepareSteps hB)).const_mul 2

/-! ### 3. Unconditional concrete and finite-control separation barriers -/

/-- Unconditional concrete separation on `appendPredicate f b` ([Goldreich2007DraftR4], Ex. 7.8):
whenever `Within n r₀ lastBitPredictor`, concrete prediction indistinguishability for `b` from
`appendPredicate f b` fails for every `ε n r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_prediction_appendPredicate {Resource : Type*}
    (f : List Bool → List Bool) (b : List Bool → Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ lastBitPredictor) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (predictionGame (appendPredicate f b) b P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ lastBitPredictor hWithin ?_
  have hadv :
      Game.advantage (ProbComp.eval (predictionGame (appendPredicate f b) b lastBitPredictor n))
        (PMF.uniformOfFintype Bool) = (2 : ℝ≥0)⁻¹ := by
    simpa [predictionAdvantage, Game.guessingAdvantage, one_div] using
      predictionAdvantage_lastBitPredictor f b n
  exact hε.trans_eq hadv.symm

/-- Fixed polynomially bounded `ControlProfile` witnessing `lastBitPredictor` at every length
`n`. -/
theorem exists_controlProfile_lastBitPredictor :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ n, WithinDistinguisherControl n B₀ lastBitPredictor := by
  have hPPT : IsPPT encBool lastBitPredictor := (ComputableInPolyTime.bitsGetLastD false).isPPT
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn hPPT
  exact ⟨B₀, hB₀, fun n => hw n⟩

private theorem succProbability_uniform_bool :
    Game.succProbability (PMF.uniformOfFintype Bool) = (2 : ℝ≥0)⁻¹ := by
  apply NNReal.coe_injective
  simp [Game.coe_succProbability, PMF.uniformOfFintype_apply]

private theorem advantage_pure_true_of_succ_half {g : Game}
    (hg : Game.succProbability g = (2 : ℝ≥0)⁻¹) :
    Game.advantage (PMF.pure true) g = (2 : ℝ≥0)⁻¹ := by
  apply NNReal.coe_injective
  rw [Game.coe_advantage, Game.coe_succProbability, PMF.pure_apply_self,
    ENNReal.toReal_one, hg]
  push_cast
  norm_num

/-- PRG distinguisher checking equality of the last two bits of a `List Bool` word. -/
@[expose] def lastTwoEqualDistinguisher : Distinguisher :=
  fun _ word =>
    let tail := word.reverse.take 2
    pure (tail == [true, true] || tail == [false, false])

private theorem isPPT_lastTwoEqualDistinguisher : IsPPT encBool lastTwoEqualDistinguisher := by
  unfold lastTwoEqualDistinguisher
  ppt

/-- Fixed polynomially bounded `ControlProfile` witnessing `lastTwoEqualDistinguisher` at every
length `n`. -/
theorem exists_controlProfile_lastTwoEqualDistinguisher :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ n, WithinDistinguisherControl n B₀ lastTwoEqualDistinguisher := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lastTwoEqualDistinguisher
  exact ⟨B₀, hB₀, fun n => hw n⟩

/-- `lastTwoEqualDistinguisher` distinguishes `appendPredicate f b` extended by `b` from
`hardCoreIdeal (appendPredicate f b)` with exact advantage `2⁻¹` at every length `n`. -/
theorem advantage_prg_appendPredicate_lastTwoEqualDistinguisher
    (f : List Bool → List Bool) (b : List Bool → Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed])
          lastTwoEqualDistinguisher n))
        (distinguishingGame (hardCoreIdeal (appendPredicate f b) n)
          (lastTwoEqualDistinguisher n)) = (2 : ℝ≥0)⁻¹ := by
  have tailCheck (u : List Bool) (x y : Bool) :
      let tail := (u ++ [x] ++ [y]).reverse.take 2
      (tail == [true, true] || tail == [false, false]) = (y == x) := by
    have hrev : (u ++ [x] ++ [y]).reverse = y :: x :: u.reverse := by
      simp [List.append_assoc]
    simp only [hrev, List.take_succ_cons, List.take_zero]
    cases x <;> cases y <;> decide
  have hreal : ProbComp.eval (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed])
      lastTwoEqualDistinguisher n) = PMF.pure true := by
    rw [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [Function.comp_def, lastTwoEqualDistinguisher, appendPredicate, ProbComp.eval_pure,
      tailCheck, beq_self_eq_true, PMF.bind_const]
  have hideal : Game.succProbability (distinguishingGame (hardCoreIdeal (appendPredicate f b) n)
      (lastTwoEqualDistinguisher n)) = (2 : ℝ≥0)⁻¹ := by
    simp only [distinguishingGame_eq_bind, hardCoreIdeal, Probability.PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    have hstep (s : List Bool) :
        ((PMF.uniformOfFintype Bool).map fun bit => appendPredicate f b s ++ [bit]).bind
          (fun word => ProbComp.eval (lastTwoEqualDistinguisher n word)) =
          PMF.uniformOfFintype Bool := by
      rw [PMF.bind_map]
      ext c
      simp only [Function.comp_def, lastTwoEqualDistinguisher, appendPredicate, ProbComp.eval_pure,
        tailCheck (f s) (b s)]
      cases b s <;> cases c <;>
        simp [PMF.bind_apply, PMF.uniformOfFintype_apply]
    simp_rw [hstep, PMF.bind_const]
    exact succProbability_uniform_bool
  rw [hreal]
  exact advantage_pure_true_of_succ_half hideal

/-- Unconditional concrete PRG refutation for `appendPredicate f b` extended by `b`: whenever
`Within n r₀ lastTwoEqualDistinguisher` and `ε n r₀ < 2⁻¹`, concrete PRG indistinguishability from
`hardCoreIdeal (appendPredicate f b)` fails. -/
theorem not_indistinguishableWithin_prg_appendPredicate {Resource : Type*}
    (f : List Bool → List Bool) (b : List Bool → Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ lastTwoEqualDistinguisher) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval
          (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed]) D m))
        (fun D m => distinguishingGame (hardCoreIdeal (appendPredicate f b) m) (D m))
        Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ lastTwoEqualDistinguisher hWithin ?_
  simpa only [advantage_prg_appendPredicate_lastTwoEqualDistinguisher] using hε

/-- At seed length `0`, the only seed is `[]`, so constant prediction `fun _ _ => pure (b [])` wins
`predictionGame f b` with certainty and achieves advantage `2⁻¹`, refuting concrete `0`-length
indistinguishability below `2⁻¹` even for functions (such as `fun _ => []`) that are perfectly
hard-core for all positive seed lengths `n + 1`. -/
theorem not_indistinguishableWithin_prediction_zero {Resource : Type*}
    (f : List Bool → List Bool) (b : List Bool → Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {r₀ : Resource}
    (hWithin : Within 0 r₀ (fun _ _ => pure (b []))) (hε : ε 0 r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (predictionGame f b P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt 0 r₀ (fun _ _ => pure (b [])) hWithin ?_
  have hgame : ProbComp.eval (predictionGame f b (fun _ _ => pure (b [])) 0) = PMF.pure true := by
    simp [predictionGame, predictionExperiment, BitString.eval_sampleList,
      BitString.uniformList_zero]
  rw [hgame]
  exact hε.trans_eq (advantage_pure_true_of_succ_half succProbability_uniform_bool).symm

/-- For the identity function `id`, predicting `b` directly from the image achieves advantage `2⁻¹`
at every seed length `n`, refuting concrete `predictionGame id b` security below `2⁻¹`. -/
theorem not_indistinguishableWithin_prediction_id {Resource : Type*}
    (b : List Bool → Bool) (Within : ℕ → Resource → Distinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (fun _ y => pure (b y))) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (predictionGame id b P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ (fun _ y => pure (b y)) hWithin ?_
  have hgame : ProbComp.eval (predictionGame id b (fun _ y => pure (b y)) n) = PMF.pure true := by
    simp only [predictionGame, predictionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.pure_bind, id_eq, BEq.rfl]
    change (BitString.uniformList n).map (fun _ => true) = PMF.pure true
    exact PMF.map_const _ _
  rw [hgame]
  exact hε.trans_eq (advantage_pure_true_of_succ_half succProbability_uniform_bool).symm

end Cslib.Crypto
