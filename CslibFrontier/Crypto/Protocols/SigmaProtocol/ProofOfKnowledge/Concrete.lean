/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete guessing sharpness and witnessless soundness for Sigma proofs of knowledge

This module adds concrete results on top of
`CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge` and
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Concrete` using the shared certified strict
PPT guessing prover `wordGuessingProver` (`isPPT_wordGuessingProver`):

* **Sharper multiplicative simulator-error lower bound:** `(1 - errBound) / |C i|` lower bounds
  on `wordAcceptanceGame` for `wordGuessingProver` against `WordSimulatorRealizedBy` (both at a
  fixed statement `y` and averaged over a statement distribution `μ : PMF (Y i)`). Unlike the
  additive `(Fintype.card (C i))⁻¹ - errBound` bound in `Efficient.Concrete`, this stays positive
  for every `errBound < 1` regardless of `|C i|`.
* **Polymorphic `Game.SuccWithin` refutations:** refuting any concrete `Game.SuccWithin` bound
  strictly below `(1 - errBound) / |C i|` over arbitrary `{Within}` predicates admitting
  `wordGuessingProver`.
* **Witnessless statistical soundness upper bounds:** whenever `∀ x, ¬ R i x y`, every
  `MaliciousProver` has `extractionGame = PMF.pure false` unconditionally and therefore satisfies
  `Game.SuccWithin (wordAcceptanceGame P enc i y) Within` at error `(Fintype.card (C i))⁻¹ +
  2 * δ` (or `(Fintype.card (C i))⁻¹` for an exactly uniform PPT challenge sampler).

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.one_sub_div_card_le_wordAcceptanceGame`:
  fixed-statement `(1 - errBound) / |C i|` lower bound on `wordAcceptanceGame` for
  `wordGuessingProver`.
* `Cslib.Crypto.Protocols.SigmaProtocol.one_sub_div_card_le_bind_wordAcceptanceGame`:
  statement-distribution averaged `(1 - errBound) / |C i|` lower bound over `μ : PMF (Y i)`.
* `Cslib.Crypto.Protocols.SigmaProtocol.not_wordAcceptanceGame_succWithin_lt_one_sub_div_card`:
  concrete `Game.SuccWithin` refutation strictly below `(1 - errBound) / |C i|`.
* `Cslib.Crypto.Protocols.SigmaProtocol.extractionGame_eq_pure_false_of_not_exists`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_wordAcceptanceGame_of_not_exists`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_wordAcceptanceGame_uniform_of_not_exists`:
  witnessless soundness extraction collapse and resulting statistical `Game.SuccWithin` upper
  bounds over arbitrary `{Within}`.

## References

* [M. Bellare, O. Goldreich, *On Defining Proofs of Knowledge*][BellareGoldreich1992],
  Definition 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.3 and 20.1–20.3.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability
open scoped ENNReal NNReal

variable {I : Type} {X Y T C Z W : I → Type}

private theorem one_sub_div_card_le_wordAcceptanceGame_true
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (y : Y i)
    (hsim : ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound) (n : ℕ) :
    ((1 - errBound : ℝ≥0) : ℝ≥0∞) / (Fintype.card (C i) : ℝ≥0∞) ≤
      wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n true := by
  classical
  simp only [wordAcceptanceGame, acceptanceGame, wordGuessingProver, pmf_norm]
  refine Probability.PMF.le_bind_apply_on_support _ fun c₀ hc₀ => ?_
  rw [PMF.bind_comm]
  have hsingle : ((1 - errBound : ℝ≥0) : ℝ≥0∞) ≤
      ((ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀))).bind fun tz =>
        PMF.pure (decide (AcceptsWord P enc i y tz.1 c₀ tz.2))) true := by
    let event : List Bool × List Bool → Game := fun tz =>
      PMF.pure (decide (AcceptsWord P enc i y tz.1 c₀ tz.2))
    have hideal_eq : ((simulate i y c₀).map
        (Prod.map (enc.commitment i) (enc.response i))).bind event = PMF.pure true := by
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun tz htz => ?_
      obtain ⟨⟨t, z⟩, htz₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
      have hacc : AcceptsWord P enc i y (enc.commitment i t) c₀ (enc.response i z) :=
        ⟨t, z, rfl, rfl, hsim c₀ hc₀ (t, z) htz₀⟩
      simp [event, hacc]
    have hideal : (((simulate i y c₀).map
        (Prod.map (enc.commitment i) (enc.response i))).bind event) true = 1 := by
      simp [hideal_eq]
    have hclose : CloseTo
        (((simulate i y c₀).map (Prod.map (enc.commitment i) (enc.response i))).bind event)
        ((ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀))).bind event)
        errBound :=
      ((hword i y c₀).mono hδ).bind_left event
    have h1 := hclose {true}
    simp only [PMF.toOuterMeasure_apply_singleton, hideal] at h1
    rw [ENNReal.coe_sub]
    exact tsub_le_iff_right.mpr h1
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ c₀)
  rw [PMF.uniformOfFintype_apply, div_eq_mul_inv, mul_comm]
  exact mul_le_mul' le_rfl hsingle

/-- Sharper fixed-statement guessing lower bound: under `WordSimulatorRealizedBy` with bound
`errBound` and simulator acceptance on `sampleChallenge i`'s support, `wordGuessingProver`
succeeds in `wordAcceptanceGame` with probability at least
`(1 - errBound) / Fintype.card (C i)`. -/
theorem one_sub_div_card_le_wordAcceptanceGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (y : Y i)
    (hsim : ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound) (n : ℕ) :
    (1 - errBound) / Fintype.card (C i) ≤ Game.succProbability
      (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) := by
  have hne : (Fintype.card (C i) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_div hne,
    ENNReal.coe_natCast]
  exact one_sub_div_card_le_wordAcceptanceGame_true y hsim hword hδ n

/-- Statement-distribution averaged `(1 - errBound) / Fintype.card (C i)` guessing lower bound
over `μ : PMF (Y i)` for `wordGuessingProver`. -/
theorem one_sub_div_card_le_bind_wordAcceptanceGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (μ : PMF (Y i))
    (hsim : ∀ y ∈ μ.support, ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound) (n : ℕ) :
    (1 - errBound) / Fintype.card (C i) ≤ Game.succProbability
      (μ.bind fun y =>
        wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) := by
  have hne : (Fintype.card (C i) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_div hne,
    ENNReal.coe_natCast]
  exact Probability.PMF.le_bind_apply_on_support _ fun y hy =>
    one_sub_div_card_le_wordAcceptanceGame_true y (hsim y hy) hword hδ n

/-- Concrete `Game.SuccWithin` refutation strictly below `(1 - errBound) / Fintype.card (C i)`
using the certified strict PPT `wordGuessingProver` over arbitrary `{Within}`. -/
theorem not_wordAcceptanceGame_succWithin_lt_one_sub_div_card {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (y : Y i)
    (hsim : ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound)
    {Within : ℕ → Resource → MaliciousProver I → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (wordGuessingProver enc sampleChallenge wordSim))
    (hlt : ε κ r < (1 - errBound) / Fintype.card (C i)) :
    ¬ Game.SuccWithin (wordAcceptanceGame P enc i y) Within ε := fun h =>
  not_lt_of_ge ((one_sub_div_card_le_wordAcceptanceGame y hsim hword hδ κ).trans
    (h κ r _ hA)) hlt

/-- When `y` has no witness under `R i`, every word extractor fails in `extractionGame` with
probability `1` (`PMF.pure false`). -/
theorem extractionGame_eq_pure_false_of_not_exists (enc : Encoding I Y T C Z)
    (encW : ∀ i, W i ↪ List Bool) (R : ∀ i, W i → Y i → Prop)
    (E : I × List Bool → ProbComp (List Bool)) (i : I) (y : Y i) (hno : ∀ x, ¬ R i x y) :
    extractionGame enc encW R E i y = PMF.pure false := by
  classical
  unfold extractionGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w _ => ?_
  simp [hno]

/-- Witnessless statistical soundness upper bound for arbitrary provers: when `y` has no witness
under `R i` and `sampleChallenge i` is within statistical distance `δ` of uniform, every
`MaliciousProver` succeeds in `wordAcceptanceGame` with probability at most
`(Fintype.card (C i) : ℝ≥0)⁻¹ + 2 * δ`. -/
theorem succWithin_wordAcceptanceGame_of_not_exists {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {R : ∀ i, W i → Y i → Prop} {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    {encW : ∀ i, W i ↪ List Bool}
    {extractWord :
      I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    {sampleChallenge : ∀ i, ProbComp (C i)} {i : I} {y : Y i} {δ : ℝ≥0}
    (hclose : CloseTo (PMF.uniformOfFintype (C i)) (ProbComp.eval (sampleChallenge i)) δ)
    (hno : ∀ x, ¬ R i x y)
    (Within : ℕ → Resource → MaliciousProver I → Prop) :
    Game.SuccWithin (wordAcceptanceGame P enc i y) Within
      (fun _ _ => (Fintype.card (C i) : ℝ≥0)⁻¹ + 2 * δ) := by
  intro _ _ A _
  have hle := le_add_sqrt_extractionGame (P := P) (enc := enc) (R := R) (extract := extract)
    (encW := encW) (extractWord := extractWord) hsound hreal A i y hclose
  rw [extractionGame_eq_pure_false_of_not_exists enc encW R _ i y hno] at hle
  have hzero : Game.succProbability (PMF.pure false) = 0 := by simp [Game.succProbability]
  rw [hzero, NNReal.coe_zero, Real.sqrt_zero, add_zero, one_div] at hle
  change ((acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))).succProbability : ℝ) ≤
      (Fintype.card (C i) : ℝ)⁻¹ + 2 * δ at hle
  exact_mod_cast hle

/-- Witnessless statistical soundness upper bound for an exactly uniform challenge sampler:
every `MaliciousProver` succeeds in `wordAcceptanceGame` with probability at most
`(Fintype.card (C i) : ℝ≥0)⁻¹`. -/
theorem succWithin_wordAcceptanceGame_uniform_of_not_exists {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {R : ∀ i, W i → Y i → Prop} {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    {encW : ∀ i, W i ↪ List Bool}
    {extractWord :
      I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    {sampleChallenge : ∀ i, ProbComp (C i)} {i : I} {y : Y i}
    (huniform : ProbComp.eval (sampleChallenge i) = PMF.uniformOfFintype (C i))
    (hno : ∀ x, ¬ R i x y)
    (Within : ℕ → Resource → MaliciousProver I → Prop) :
    Game.SuccWithin (wordAcceptanceGame P enc i y) Within
      (fun _ _ => (Fintype.card (C i) : ℝ≥0)⁻¹) := by
  have hclose :
      CloseTo (PMF.uniformOfFintype (C i)) (ProbComp.eval (sampleChallenge i)) (0 : ℝ≥0) := by
    rw [huniform]
    exact CloseTo.refl _
  simpa using succWithin_wordAcceptanceGame_of_not_exists hsound hreal hclose hno Within

end Cslib.Crypto.Protocols.SigmaProtocol
