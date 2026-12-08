/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.PedersenCommitment.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked tests for concrete Pedersen hiding bounds, sharpness, and converse binding reduction

Standalone private regression tests (`0` `public import`s, `0` exported user declarations)
exercising:

* generalized `(Resource, Within)` concrete hiding bounds
  (`indistinguishableWithin_pedersenHidingProbForKey` and
  `indistinguishableWithin_pedersenHidingProbGame`, including a `< 1` regime check
  `1 / 11 + 4 / 2 ^ 128 < 1`),
* uniform strict-PPT zero-key hiding attacks breaking `pedersenHidingProbForKey ⟨d23, 0⟩` with
  exact advantage `1` (`advantage_pedersenHidingProbForKey_zero_eq_one`, refuting
  `Game.IndistinguishableWithin` at error `< 1` via `Game.not_of_lt`) and achieving the matching
  `(11 : ℝ≥0)⁻¹ - 4 / 2 ^ 128` advantage lower bound in `pedersenHidingProbGame`
  (`inv_sub_le_advantage_pedersenHidingProbGame`),
* an explicit `d23` binding collision witness (`succProbability = 1`), and
* uniform strict-PPT converse binding reduction (`pedersenEquivocatorOfDL`) on an explicit `d23`
  discrete-logarithm solver `d23TwoGuesser` winning on `{1, 2}` (`2 / 11`), yielding a strictly
  positive `1 / 11 - 1 / 2 ^ 128 ≤ bindingGame` lower bound via
  `succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePedersenCommitment

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
  Turing.MultiTapeTM
open scoped NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private def d23Key : schnorrGroups.Carrier d23 :=
  (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23

private theorem d23Key_ne_zero : d23Key ≠ 0 := by
  decide

/-- Generalized `Within` hiding bound at fixed non-identity key `d23Key`, and concrete `< 1` regime
bound under `pedersenHidingProbGame` with a nontrivial resource predicate. -/
example {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop) :
    Game.IndistinguishableWithin
      (fun adversary n => schnorrGroups.pedersenHidingProbForKey ⟨d23, d23Key⟩ adversary false n)
      (fun adversary n => schnorrGroups.pedersenHidingProbForKey ⟨d23, d23Key⟩ adversary true n)
      Within (fun n _ => 2 / 2 ^ n) :=
  schnorrGroups.indistinguishableWithin_pedersenHidingProbForKey Within d23 d23Key_ne_zero

example :
    Game.IndistinguishableWithin
      (fun adversary n =>
        schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23) adversary false n)
      (fun adversary n =>
        schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23) adversary true n)
      (fun n (budget : ℕ) _ => 128 ≤ n ∧ budget ≤ 128) (fun n _ => 1 / 11 + 4 / 2 ^ n) :=
  schnorrGroups.indistinguishableWithin_pedersenHidingProbGame
    (fun n (budget : ℕ) _ => 128 ≤ n ∧ budget ≤ 128)
    (fun _ => PMF.pure d23) (m := fun _ => 11) (fun _ => by decide)
    (fun _ d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; decide)

example : (1 : ℝ≥0) / 11 + 4 / 2 ^ 128 < 1 := by
  norm_num

/-- At identity key `h = 0`, fair-coin `pedersenHidingProbForKey` is broken with exact advantage
`1` by the uniform strict-PPT adversary `pedersenZeroKeyHidingAdversary`, refuting any concrete
`< 1` hiding bound against PPT adversaries. -/
example (n : ℕ) :
    pedersenZeroKeyHidingAdversary.IsPPT ∧
      Game.advantage
        (schnorrGroups.pedersenHidingProbForKey ⟨d23, 0⟩ pedersenZeroKeyHidingAdversary false n)
        (schnorrGroups.pedersenHidingProbForKey ⟨d23, 0⟩ pedersenZeroKeyHidingAdversary true n) =
        1 :=
  ⟨isPPT_pedersenZeroKeyHidingAdversary,
    schnorrGroups.advantage_pedersenHidingProbForKey_zero_eq_one d23 n⟩

example {ε : ℕ → Unit → ℝ≥0} (hε : ε 128 () < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => schnorrGroups.pedersenHidingProbForKey ⟨d23, 0⟩ adversary false n)
      (fun adversary n => schnorrGroups.pedersenHidingProbForKey ⟨d23, 0⟩ adversary true n)
      (fun _ _ adversary => adversary.IsPPT) ε := by
  refine Game.IndistinguishableWithin.not_of_lt 128 () pedersenZeroKeyHidingAdversary
    isPPT_pedersenZeroKeyHidingAdversary ?_
  simpa only [schnorrGroups.advantage_pedersenHidingProbForKey_zero_eq_one d23 128] using hε

/-- On `d23`, `pedersenZeroKeyHidingAdversary` attains the matching `(11 : ℝ≥0)⁻¹ - 4 / 2 ^ 128`
strictly positive advantage lower bound in fair-coin `pedersenHidingProbGame`. -/
example :
    (0 : ℝ≥0) < (11 : ℝ≥0)⁻¹ - 4 / 2 ^ 128 ∧
      (11 : ℝ≥0)⁻¹ - 4 / 2 ^ 128 ≤
        Game.advantage
          (schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23)
            pedersenZeroKeyHidingAdversary false 128)
          (schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23)
            pedersenZeroKeyHidingAdversary true 128) := by
  refine ⟨by norm_num, ?_⟩
  exact schnorrGroups.inv_sub_le_advantage_pedersenHidingProbGame (fun _ => PMF.pure d23)
    fun d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; decide

private abbrev TestBindingOut : Type :=
  List Bool × (List Bool × List Bool) × (List Bool × List Bool)

private def d23BindingBreaker : ℕ → List Bool → ProbComp TestBindingOut :=
  fun _ _ => pure (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2))

private theorem d23_binding_nonvacuous (n : ℕ) :
    Game.succProbability
      (schnorrGroups.pedersenScheme.bindingGame (fun _ => PMF.pure ⟨d23, d23Key⟩)
        d23BindingBreaker n) = 1 := by
  have hcoll : schnorrGroups.pedersenScheme.isBindingCollision ⟨d23, d23Key⟩
      (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2)) = true := by
    decide
  simp [CommitmentScheme.bindingGame, d23BindingBreaker, hcoll, Game.succProbability]

/-- Explicit PPT discrete-logarithm solver on `d23` guessing `1` when the challenge equals `g` and
`2` otherwise, winning with probability `2 / 11`. -/
private def d23TwoGuesser (_ : ℕ) (input : schnorrGroups.Desc × List Bool) :
    ProbComp (List Bool) :=
  pure (if input.2 == schnorrGroups.encode d23 (schnorrGroups.generator d23) then [true]
    else [false, true])

private theorem isPPTOn_d23TwoGuesser :
    IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits
      (fun input => d23TwoGuesser input.1 input.2) := by
  unfold d23TwoGuesser
  ppt

private theorem d23TwoGuesser_succProb (n : ℕ) :
    Game.succProbability
      (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23) d23TwoGuesser n) = 2 / 11 := by
  have hprob : schnorrGroups.discreteLogGame (fun _ => PMF.pure d23) d23TwoGuesser n =
      (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))).map fun α =>
        decide (α = 1 ∨ α = 2) := by
    simp only [discreteLogGame, d23TwoGuesser, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map]
    congr 1 with α : 1
    by_cases hα : α = 1
    · subst hα; simp [show ofBits [true] = 1 from rfl]
    · have hne : schnorrGroups.encode d23 (α • schnorrGroups.generator d23) ≠
          schnorrGroups.encode d23 (schnorrGroups.generator d23) := by
        simpa using (schnorrGroups.encode_injective d23).ne
          (by simpa only [one_smul] using (schnorrGroups.smul_generator_injective d23).ne hα)
      have h2_eq : ∀ α : ZMod (schnorrGroups.order d23),
          ((ofBits [false, true] : ℕ) : ZMod (schnorrGroups.order d23)) = α ↔ α = 2 := by
        decide
      simp [hα, hne, h2_eq]
  rw [hprob]
  apply NNReal.coe_injective
  have hcard : schnorrGroups.order d23 = 11 := rfl
  have hfilt : (Finset.filter (fun α : ZMod (schnorrGroups.order d23) =>
      true = decide (α = 1 ∨ α = 2)) Finset.univ).card = 2 := by
    decide
  simp only [Game.coe_succProbability, PMF.map_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, ZMod.card, hcard, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    hfilt]
  norm_num

/-- Converse word-level binding reduction applied to `d23TwoGuesser`: PPT preservation plus the
strictly positive binding lower bound `(11 : ℝ≥0)⁻¹ - 1 / 2 ^ 128 ≤ bindingGame` under
`pedersenKeyDistProb`. -/
example :
    IsPPTOn (encProd encUnary encBits)
        (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
        (fun input =>
          schnorrGroups.pedersenEquivocatorOfDL (fun _ => d23) d23TwoGuesser input.1 input.2) ∧
      (0 : ℝ≥0) < (11 : ℝ≥0)⁻¹ - 1 / 2 ^ 128 ∧
      (11 : ℝ≥0)⁻¹ - 1 / 2 ^ 128 ≤
        Game.succProbability
          (schnorrGroups.pedersenScheme.bindingGame
            (schnorrGroups.pedersenKeyDistProb fun _ => PMF.pure d23)
            (schnorrGroups.pedersenEquivocatorOfDL (fun _ => d23) d23TwoGuesser) 128) := by
  have hppt :=
    schnorrGroups.isPPTOn_pedersenEquivocatorOfDL (ComputableInPolyTime.const d23)
      isPPTOn_d23TwoGuesser
  have hbound :=
    schnorrGroups.succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add
      (fun _ => d23) (fun _ => PMF.pure d23) d23TwoGuesser (n := 128) (m := 11)
      (by decide) (fun d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; decide)
      (fun d hd => by rw [PMF.mem_support_pure_iff] at hd; exact hd.symm)
  rw [d23TwoGuesser_succProb] at hbound
  refine ⟨hppt, by norm_num, ?_⟩
  rw [tsub_le_iff_right]
  have h2 : (11 : ℝ≥0)⁻¹ + (11 : ℝ≥0)⁻¹ = (2 : ℝ≥0) / 11 := by ring
  rw [← h2, add_assoc] at hbound
  exact le_of_add_le_add_right (hbound.trans_eq (by ring))

end CslibFrontierTests.Crypto.ConcretePedersenCommitment
