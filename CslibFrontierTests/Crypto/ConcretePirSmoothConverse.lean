/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Cube
import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse.Concrete

/-!
# Concrete tests for PIR smooth-code converse bounds and threshold refutations
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.ConcretePirSmoothConverseTests

open Cslib.Crypto
open Cslib.Crypto.Protocols.PIR
open scoped NNReal

/-- Single-server fixture whose query sends `i : ι` in the clear and returns `x q`. -/
private def echoQueryPIR (ι : Type) : Scheme ι Unit PUnit ι Bool Bool where
  query i := pure (PUnit.unit, fun _ => i)
  answer _ x q := x q
  reconstruct _ _ ans := ans ()

private theorem isCorrect_echoQueryPIR (ι : Type) : (echoQueryPIR ι).IsCorrect :=
  (echoQueryPIR ι).isCorrect_iff_eval_run.mpr fun x i => by
    rw [Scheme.eval_run]
    simp [echoQueryPIR, ProbComp.eval_pure, PMF.map, PMF.pure_bind]

private theorem not_echoQueryPIR_indistinguishableWithin_lt {ι : Type} [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ι → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (finsetQueryDistinguisher {i₀})) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (serverPrivacyGame (echoQueryPIR ι) () i₀)
        (serverPrivacyGame (echoQueryPIR ι) () i₁) Within ε := by
  intro hsec
  have h0 : serverPrivacyGame (echoQueryPIR ι) () i₀ (finsetQueryDistinguisher {i₀}) n =
      PMF.pure true := by
    rw [serverPrivacyGame, Scheme.eval_serverQuery]
    simp [echoQueryPIR, finsetQueryDistinguisher, queryPredicateDistinguisher,
      ProbComp.eval_pure, PMF.map]
  have h1 : serverPrivacyGame (echoQueryPIR ι) () i₁ (finsetQueryDistinguisher {i₀}) n =
      PMF.pure false := by
    rw [serverPrivacyGame, Scheme.eval_serverQuery]
    simp [echoQueryPIR, finsetQueryDistinguisher, queryPredicateDistinguisher,
      ProbComp.eval_pure, PMF.map, decide_eq_false hne.symm]
  have hadv : Game.advantage
      (serverPrivacyGame (echoQueryPIR ι) () i₀ (finsetQueryDistinguisher {i₀}) n)
      (serverPrivacyGame (echoQueryPIR ι) () i₁ (finsetQueryDistinguisher {i₀}) n) = 1 := by
    rw [h0, h1]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

private theorem pir_twoServer_smooth_concrete_fin4 (x : Fin 4 → Bool) (i₀ i : Fin 4) :
    Game.IndistinguishableWithin (serverPrivacyGame (twoServer (Fin 4)) false i₀)
      (serverPrivacyGame (twoServer (Fin 4)) false i)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (smoothDecodeDistGame (twoServer (Fin 4)) i₀ x i)
      (pirIdealBitGame x i)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_serverPrivacyGame_of_isPrivate (P := twoServer (Fin 4))
    isPrivate_twoServer false i₀ i,
   indistinguishableWithin_smoothDecoder_vs_ideal_of_isCorrect (twoServer (Fin 4))
    isCorrect_twoServer isPrivate_twoServer i₀ x i (fun _ _ _ => True)⟩

private theorem pir_echoQuery_and_converse_threshold_broken :
    (echoQueryPIR (Fin 5)).IsCorrect ∧
    ¬ Game.IndistinguishableWithin
        (serverPrivacyGame (echoQueryPIR (Fin 5)) () 0)
        (serverPrivacyGame (echoQueryPIR (Fin 5)) () 1)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ (∀ s i₀ i₁, Game.IndistinguishableWithin
        (serverPrivacyGame (echoQueryPIR (Fin 5)) s i₀)
        (serverPrivacyGame (echoQueryPIR (Fin 5)) s i₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0))) := by
  refine ⟨isCorrect_echoQueryPIR (Fin 5),
    not_echoQueryPIR_indistinguishableWithin_lt (by decide) (fun _ _ _ => True) 0 () trivial
      (by norm_num),
    ?_⟩
  simpa using not_serverPrivacyGame_indistinguishableWithin_of_card_lt (echoQueryPIR (Fin 5))
    (δ := 0) (ε := 1 / 2) le_rfl (by norm_num) (isCorrect_echoQueryPIR (Fin 5)).recovers
    (by norm_num) (fun _ _ _ => True) 0 () (fun _ => trivial)

private theorem pir_nonzero_delta_smooth_and_threshold_concrete (x : Fin 4 → Bool)
    (i₀ i : Fin 4) :
    Game.IndistinguishableWithin (smoothDecodeDistGame (twoServer (Fin 4)) i₀ x i)
      (pirIdealBitGame x i)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => Real.toNNReal (1 / 2 - (1 / 2 - (Fintype.card Bool : ℝ) * (1 / 4) / 2))) ∧
    ¬ (∀ s i₀ i₁, Game.IndistinguishableWithin
        (serverPrivacyGame (echoQueryPIR (Fin 17)) s i₀)
        (serverPrivacyGame (echoQueryPIR (Fin 17)) s i₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => Real.toNNReal (1 / 2 : ℝ))) := by
  refine ⟨indistinguishableWithin_smoothDecoder_vs_ideal (twoServer (Fin 4)) i₀
      (δ := 1 / 4) (ε := 1 / 2) (by norm_num)
      (fun s i' => (isPrivate_twoServer.isStatPrivate_zero.isStatPrivateAt i₀ s i').mono
        (ENNReal.ofReal_le_ofReal (by norm_num)))
      (isCorrect_twoServer (ι := Fin 4)).recovers x i (fun _ _ _ => True),
    ?_⟩
  exact not_serverPrivacyGame_indistinguishableWithin_of_card_lt (echoQueryPIR (Fin 17))
    (δ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num)
    (isCorrect_echoQueryPIR (Fin 17)).recovers (by norm_num)
    (fun _ _ _ => True) 0 () (fun _ => trivial)

end Cslib.Crypto.Protocols.ConcretePirSmoothConverseTests
