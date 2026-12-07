/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation
import Mathlib.Tactic.NormNum

/-!
# Tests for bottom-up `SignedPairDNF` circuit approximation (`RossmanClique.Approximation`)

Concrete instances exercising `bernExpect_comp`, `layerExpect_unplanted`, `layerExpect_vertexOnly`,
`bernExpect_choose`, `widthAt`, `ParamsLayerBudget`, `baseApproxState_valid_agree_small`,
`multiStep_unplanted_le`, and `multiStep_planted_le`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Approximation

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Circuits.Boolean.RossmanClique

theorem bernExpect_comp_fin3 :
    bernExpect (univ : Finset (Fin 3)) (1 / 2)
      (fun t => bernExpect t (1 / 2) (fun s => (s.card : ℝ))) =
    bernExpect (univ : Finset (Fin 3)) (1 / 4) (fun s => (s.card : ℝ)) := by
  rw [bernExpect_comp]
  norm_num

theorem layerExpect_unplanted_fin4 (h : Finset (Edge 4) → ℝ) :
    layerExpect (n := 4) (fun _ _ _ _ (_ : Unit) => ()) 2 (1 / 2) (1 / 2) univ ∅ ()
      (fun U_f G_f _ => bernExpect (cliqueEdges U_f) (1 / 2) (fun G_in => h (G_f ∪ G_in))) =
    bernExpect (cliqueEdges (univ : Finset (Fin 4))) (1 / 2) h := by
  simpa using layerExpect_unplanted (n := 4) (fun _ _ _ _ (_ : Unit) => ()) 2 (1 / 2) (1 / 2)
    univ ∅ () h

theorem layerExpect_vertexOnly_fin4 (φ : Finset (Fin 4) → ℝ) :
    layerExpect (n := 4) (fun _ _ _ _ (_ : Unit) => ()) 2 (1 / 2) (1 / 2) univ ∅ ()
      (fun U_f _ _ => φ U_f) =
    bernExpect (univ : Finset (Fin 4)) (1 / 4) φ := by
  rw [layerExpect_vertexOnly]
  norm_num

theorem bernExpect_choose_fin4 :
    bernExpect (univ : Finset (Fin 4)) (1 / 2) (fun U' => (U'.card.choose 2 : ℝ)) = 3 / 2 := by
  have hch : ((univ : Finset (Fin 4)).card.choose 2) = 6 := by decide
  rw [bernExpect_choose, hch]
  norm_num

theorem widthAt_bounds : 1 ≤ widthAt 1 2 ∧ widthAt 1 1 ≤ widthAt 1 2 :=
  ⟨widthAt_pos le_rfl 2, widthAt_mono le_rfl (by omega)⟩

/-- Concrete non-vacuous `ApproxParams` witness at `n = 16`, `k = 3`, `d = 0`. -/
@[expose] noncomputable def sampleParams : ApproxParams where
  k := 3; d := 0; s := 1; p := 1 / 16; q := 1 / 4
  γ := 1 / 2; γShrunk := 1 / 2; τ := 1 / 2; L := 1; βStep := 1 / 2; m := 1

theorem sampleBudget : ParamsLayerBudget 16 0 sampleParams 100 := by
  have h16 : ((16 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα : cliqueAlpha 3 = 1 := by unfold cliqueAlpha; norm_num
  have h0 : ∀ ℓ < sampleParams.d, False := fun _ h => Nat.not_lt_zero _ h
  refine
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

theorem baseApproxState_valid_empty :
    StateValid (n := 16) (Program.empty (σ := Unbounded.signature) (inputCount := edgeCount 16))
      sampleParams univ ∅ (baseApproxState Program.empty) :=
  (baseApproxState_valid_agree_small Program.empty sampleBudget.toParamsStepOK ∅ ∅).1

theorem multiStep_unplanted_empty :
    layerExpect (stepApproxState (n := 16) Program.empty sampleParams) 0
        sampleParams.p sampleParams.q univ ∅ (baseApproxState Program.empty)
        (fun U_f G_f st_f => bernProb (cliqueEdges U_f) sampleParams.p
          (fun G_in => BadUnplanted Program.empty G_f G_in st_f)) ≤
      bernProb (cliqueEdges (univ : Finset (Fin 16))) sampleParams.p
        (fun G_in => BadUnplanted Program.empty ∅ G_in (baseApproxState Program.empty)) +
        (0 : ℕ) * ((100 : ℝ) / 3) :=
  multiStep_unplanted_le Program.empty sampleBudget 0 baseApproxState_valid_empty
    (by simp [sampleParams])

open scoped Classical in
theorem multiStep_planted_empty :
    layerExpect (stepApproxState (n := 16) Program.empty sampleParams) 0
        sampleParams.p sampleParams.q univ ∅ (baseApproxState Program.empty)
        (fun U_f G_f st_f => bernExpect (cliqueEdges U_f) sampleParams.p (fun G_in =>
          ∑ X ∈ U_f.powersetCard sampleParams.k,
            if BadPlanted Program.empty sampleParams.k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
      (sampleParams.q ^ sampleParams.k) ^ 0 *
        bernExpect (cliqueEdges (univ : Finset (Fin 16))) sampleParams.p (fun G_in =>
          ∑ X ∈ (univ : Finset (Fin 16)).powersetCard sampleParams.k,
            if BadPlanted Program.empty sampleParams.k ∅ G_in X
              (baseApproxState Program.empty) then (1 : ℝ) else 0) +
        (0 : ℕ) * ((5 / 12 * (100 : ℝ)) *
          ((sampleParams.q ^ sampleParams.k) ^ 0 * ((univ : Finset (Fin 16)).card.choose 3 : ℝ)) +
          ((100 : ℝ) / 12) * ((sampleParams.q ^ sampleParams.k) ^ 0 * ((16 : ℕ).choose 3 : ℝ))) :=
  multiStep_planted_le Program.empty sampleBudget 0 baseApproxState_valid_empty
    (by simp [sampleParams])

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Approximation
