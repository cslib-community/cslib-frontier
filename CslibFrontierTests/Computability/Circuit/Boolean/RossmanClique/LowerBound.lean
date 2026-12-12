/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy
import Mathlib.Tactic.NormNum

/-!
# Endpoint tests for Rossman (2008) clique lower bound and `FO^v[arb]` hierarchy

Concrete witnesses covering:
* non-vacuous `ParamsLayerBudget` instance at `n = 16, k = 3, d = 0` (`Approximation`);
* `cliqueTwoCircuit` positive (planted edge) and negative (empty graph) evaluations (`LowerBound`);
* `HasClique 3` positive (`K₃`) and negative (`⊥`) graph witnesses (`FirstOrderHierarchy`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Circuits.Boolean.RossmanClique

/-! ### Non-vacuous `ParamsLayerBudget` witness at `n = 16, k = 3, d = 0` -/

private noncomputable def sampleParams : ApproxParams where
  k := 3; d := 0; s := 1; p := 1 / 16; q := 1 / 4
  γ := 1 / 2; γShrunk := 1 / 2; τ := 1 / 2; L := 1; βStep := 1 / 2; m := 1

private theorem sampleBudget : ParamsLayerBudget 16 0 sampleParams 100 := by
  have h16 : ((16 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα : cliqueAlpha 3 = 1 := by unfold cliqueAlpha; norm_num
  have h0 : ∀ ℓ < sampleParams.d, False := fun _ h => Nat.not_lt_zero _ h
  exact
    { hk := by decide
      hs := by decide
      hn := by decide
      hp0 := by norm_num [sampleParams]
      hp1 := by norm_num [sampleParams]
      hq0 := by norm_num [sampleParams]
      hq1 := by norm_num [sampleParams]
      hγ0 := by norm_num [sampleParams]
      hγ1 := by norm_num [sampleParams]
      hpγ := by norm_num [sampleParams]
      hγsh0 := by norm_num [sampleParams]
      hτ0 := by norm_num [sampleParams]
      hτ1 := by norm_num [sampleParams]
      hL1 := by norm_num [sampleParams]
      hβ0 := by norm_num [sampleParams]
      hγ_clean := fun ℓ h => (h0 ℓ h).elim
      hγ_sh_sm := fun ℓ h => (h0 ℓ h).elim
      hγ_sh_out := fun ℓ h => (h0 ℓ h).elim
      hp_eq := by dsimp only [sampleParams]; rw [hα, Real.rpow_neg_one]; norm_num
      hq_eq := by dsimp only [sampleParams]; rw [Real.rpow_neg (by norm_num), h16]; norm_num
      hδ_pos := by norm_num
      hsize_beta := by dsimp only [sampleParams]; rw [h16]; norm_num
      hk_small := by unfold sizeThresh; dsimp only [sampleParams]; norm_num
      hsize_tail := by unfold sizeThresh; dsimp only [sampleParams]; norm_num
      hbatch_params := fun ℓ h => (h0 ℓ h).elim
      hshrink_err := fun ℓ h => (h0 ℓ h).elim
      hraw_eval_err := fun ℓ h => (h0 ℓ h).elim
      hrestr_eval_err := fun ℓ h => (h0 ℓ h).elim
      hraw_small_err := fun ℓ h => (h0 ℓ h).elim
      hrestr_small_err := fun ℓ h => (h0 ℓ h).elim }

example :
    StateValid (n := 16) (Program.empty (σ := Unbounded.signature) (inputCount := edgeCount 16))
      sampleParams univ ∅ (baseApproxState Program.empty) :=
  (baseApproxState_valid_agree_small Program.empty sampleBudget.toParamsStepOK ∅ ∅).1

example (i : Fin (edgeCount 16)) :
    (baseApproxState (n := 16) (Program.empty (σ := Unbounded.signature))).wireApprox (.input i) =
      SignedPairDNF.edgeLit ((edgeEquiv 16).symm i) :=
  rfl

example (st : ApproxState 16 0) (hst : st.allGood = false) :
    (stepApproxState (Program.empty (σ := Unbounded.signature))
      sampleParams univ univ ∅ ∅ st).allGood = false :=
  stepApproxState_allGood_of_false _ _ _ _ _ _ hst

/-! ### `cliqueTwoCircuit` and `HasClique` positive and negative witnesses -/

example :
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3)))) 0 = true ∧
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (∅ : Finset (Edge 3))) 0 = false ∧
    HasClique 3 3 (⊤ : SimpleGraph (Fin 3)) ∧
    ¬ HasClique 3 3 (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨?_, ?_, ⟨Finset.univ, fun _ _ _ _ huv => huv, by simp⟩, ?_⟩
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3))))) 0
    rw [h, single_apply]
    exact clique_toBitString_plantClique ∅ (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (∅ : Finset (Edge 3)))) 0
    rw [h, single_apply, Bool.eq_false_iff]
    intro ht
    obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 3))).mp ht
    have hce : (cliqueEdges X).card = 1 := by
      rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]; decide
    have hle := card_le_card hsub
    simp only [card_empty, hce] at hle
    omega
  · rintro ⟨s, hcl, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    exact hcl hu hv huv

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound
