/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.QROM.HashAndSignQROM
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Tactic.NormNum

/-!
# Generic GPV Hash-and-Sign QROM & Rényi Loss Tests

External-module non-vacuity, boundary, and sharpness checks for `GPVTrapdoor`,
`RenyiTrapdoorLoss`, and `HashAndSignQROM`.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.GPVQROM

open Cslib.Crypto
open Cslib.Crypto.QROM
open Cslib.Crypto.Falcon.QROM
open Cslib.Probability
open Cslib.Quantum
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. GPV Trapdoor Disintegration and `Sign` vs `Sign⁺` -/

/-- Concrete 2-element GPV trapdoor where `eval = id` on `Bool`. -/
noncomputable def toyTrapdoor : PreimageTrapdoor Unit Unit Bool Bool where
  keyGen := PMF.pure ((), ())
  eval := fun _ => id
  isShort := fun _ _ => true
  sampleDom := fun _ => PMF.uniformOfFintype Bool
  samplePre := fun _ c => PMF.pure c

example : toyTrapdoor.syndromeDist () = PMF.uniformOfFintype Bool := by
  simp [PreimageTrapdoor.syndromeDist, toyTrapdoor, PMF.map_id]

example : (toyTrapdoor.syndromeDist ()).bind
      (fun t => (toyTrapdoor.condPre () t).map (t, ·)) =
    toyTrapdoor.jointDist () :=
  toyTrapdoor.bind_condPre_eq_jointDist ()

example :
    let K : Bool → PMF Bool := fun b =>
      if b then PMF.pure true else PMF.uniformOfFintype Bool
    ∃ (hpos : ∀ r : Bool, ∃ s ∈ {s : Bool | s = true}, s ∈ (K r).support)
      (hpos' : ∃ p ∈ {p : Bool × Bool | p.2 = true},
        p ∈ ((PMF.uniformOfFintype Bool).bind fun r => (K r).map (r, ·)).support),
      CloseTo (saltReuseSignDist K id hpos) (saltResampleSignDist K id hpos')
        (ENNReal.ofReal ((𝔼 r : Bool,
          |acceptProb (K r) id - (𝔼 r' : Bool, acceptProb (K r') id)|) /
          (2 * (𝔼 r : Bool, acceptProb (K r) id)))) := by
  intro K
  have hpos : ∀ r : Bool, ∃ s ∈ {s : Bool | s = true}, s ∈ (K r).support := by
    intro r
    refine ⟨true, rfl, ?_⟩
    cases r <;> simp [K]
  exact ⟨hpos, exists_saltResample_witness K id hpos,
    closeTo_saltReuse_saltResample K id hpos (exists_saltResample_witness K id hpos)⟩

/-! ### 2. Rényi Probability Preservation and Prest Quadratic Relative-Error Bounds -/

example : prestRenyiBound 2 (1 / 2) =
    1 + 2 * (2 - 1) * (1 / 2) ^ 2 / (2 * (1 - 1 / 2) ^ (2 + 1 : ℝ)) := by
  unfold prestRenyiBound
  rfl

example : 1 ≤ prestRenyiBound 2 (1 / 4) :=
  one_le_prestRenyiBound (by norm_num) (by norm_num)

example : (5 / 4 : ℝ) ^ (2 : ℝ) ≤
    1 + 2 * (5 / 4 - 1) + 2 * (2 - 1) * (1 / 4) ^ 2 / (2 * (1 - 1 / 4) ^ (2 + 1 : ℝ)) :=
  rpow_le_linear_add_quad_of_mem_Icc (α := 2) (δ := 1 / 4) (t := 5 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete relative-error witness on biased vs fair `Bool` coins (`δ = 1 / 2`). -/
noncomputable def biasedCoin : PMF Bool :=
  Cslib.Probability.PMF.coin ⟨3 / 4, by norm_num, by norm_num⟩

/-- Fair `Bool` coin. -/
noncomputable def fairCoin : PMF Bool :=
  Cslib.Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩

private theorem biased_lo (b : Bool) :
    ENNReal.ofReal (1 - (1 / 2 : ℝ)) * fairCoin b ≤ biasedCoin b := by
  cases b <;>
    simp only [biasedCoin, fairCoin, Cslib.Probability.PMF.coin_apply,
      ↓reduceIte, Bool.false_eq_true]
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem biased_hi (b : Bool) :
    biasedCoin b ≤ ENNReal.ofReal (1 + (1 / 2 : ℝ)) * fairCoin b := by
  cases b <;>
    simp only [biasedCoin, fairCoin, Cslib.Probability.PMF.coin_apply,
      ↓reduceIte, Bool.false_eq_true]
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

example : Cslib.Probability.renyiMoment 2 biasedCoin fairCoin ≤
    ENNReal.ofReal (1 + (1 / 2 : ℝ) ^ 2) :=
  renyiMoment_two_le_one_add_sq (by norm_num) biased_lo biased_hi

example : Cslib.Probability.PMF.renyiDiv 2 biasedCoin fairCoin ≤
    ENNReal.ofReal (Real.log (prestRenyiBound 2 (1 / 2)) / (2 - 1)) :=
  renyiDiv_le_log_prestRenyiBound (by norm_num) (by norm_num) (by norm_num) biased_lo biased_hi

example : (Game.succProbability biasedCoin : ℝ) ≤
    Real.exp (((2 - 1) / 2) * (Real.log (prestRenyiBound 2 (1 / 2)) / (2 - 1))) *
      (Game.succProbability fairCoin : ℝ) ^ (1 - 1 / (2 : ℝ)) :=
  succProbability_le_of_renyiDiv_le (α := 2) (by norm_num)
    (div_nonneg (Real.log_nonneg (one_le_prestRenyiBound (by norm_num) (by norm_num)))
      (by norm_num))
    (renyiDiv_le_log_prestRenyiBound (by norm_num) (by norm_num) (by norm_num)
      biased_lo biased_hi)

/-! ### 3. Generic GPV Hash-and-Sign QROM Reductions and Reprogramming Barrier -/

/-- Zero-query quantum oracle algorithm on `Unit × ZMod 2 × Unit` outputting the initial state. -/
noncomputable def zeroQueryAlg : QuantumOracleAlg Unit (ZMod 2) Unit where
  queries := 0
  init := EuclideanSpace.single ((), (0 : ZMod 2), ()) (1 : ℂ)
  unitary := fun _ => LinearIsometry.id

private theorem norm_zeroQueryAlg_init : ‖zeroQueryAlg.init‖ ≤ 1 := by
  simp [zeroQueryAlg, PiLp.norm_single]

example (p q : PMF (ZMod 2)) (acc : Finset (Unit × ZMod 2 × Unit)) :
    Game.advantage
        (randOracleGame addStep zeroQueryAlg norm_zeroQueryAlg_init
          (Cslib.Probability.PMF.pi fun _ : Unit => p) id acc)
        (randOracleGame addStep zeroQueryAlg norm_zeroQueryAlg_init
          (Cslib.Probability.PMF.pi fun _ : Unit => q) id acc) ≤
      4 * (zeroQueryAlg.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) :=
  productOracle_qrom_advantage_le addStep zeroQueryAlg norm_zeroQueryAlg_init p q acc

example (pred : Unit → ZMod 2 → Unit → Bool) (ν : PMF (ZMod 2)) :
    Game.succProbability
        (productROGame addStep zeroQueryAlg norm_zeroQueryAlg_init
          (fun p => p.1) (fun p => p.2.2) pred ν) ≤
      ((2 * zeroQueryAlg.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
        Game.succProbability
          (weightedMRSimGame addStep zeroQueryAlg norm_zeroQueryAlg_init
            (fun p => p.1) (fun p => p.2.2) pred
            (Cslib.Probability.PMF.pi fun _ : Unit => ν) ν) :=
  dfms19_measure_and_reprogram_pi addStep zeroQueryAlg norm_zeroQueryAlg_init
    (fun p => p.1) (fun p => p.2.2) pred ν

example (pred : Unit → ZMod 2 → Unit → Bool) (ν : PMF (ZMod 2)) (δ : ℝ≥0)
    (hdist : CloseTo ν (PMF.uniformOfFintype (ZMod 2)) δ) :
    Game.succProbability
        (mrRealGame addStep zeroQueryAlg norm_zeroQueryAlg_init
          (fun p => p.1) (fun p => p.2.2) pred) ≤
      ((2 * 0 + 1 : ℕ) : ℝ≥0) ^ 2 *
        (Game.succProbability
          (trapdoorMRSimGame addStep zeroQueryAlg norm_zeroQueryAlg_init
            (fun p => p.1) (fun p => p.2.2) pred ν) + δ) +
        4 * ((0 + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ :=
  gpv_hashAndSign_qrom_unconditional_le zeroQueryAlg norm_zeroQueryAlg_init le_rfl
    (fun p => p.1) (fun p => p.2.2) pred ν hdist

/-- Reprogramming tightness barrier check (Lemma 3, Jackson–Miller 2026). -/
example : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < 1 * (1 / Real.sqrt ε) ^ (-(2 - (1 / 2 : ℝ))) :=
  not_subquadratic_reprogramming_for_subsetSearch (C := 1) (c := 1) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

end CslibFrontierTests.Crypto.GPVQROM

end
