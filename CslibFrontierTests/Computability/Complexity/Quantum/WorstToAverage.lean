/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.Reduction
public import Mathlib.Tactic.NormNum

/-!
# Tests and Non-Vacuity Witnesses for Quantum Worst-Case to Average-Case Reductions (#18399)

Strict `module` client checks verifying:
* concrete finite-dimensional `QuadMap (ZMod 2) 3` shift-recovery (`QuadMap.shiftRecover_eq`) and
  7-point quadratic self-correction (`QuadMap.seven_point_recovery`) witnesses;
* concrete Weyl anticommutation and Uncertainty Principle (`uncertainty_principle`) witness on
  `𝔽₂²`;
* concrete `thresholdGrid_mem_Icc` range check;
* non-vacuous `quantum_wc_to_ac_reduction_f2_exp` and
  `quantum_wc_to_ac_reduction_of_relative_u3_inverse` instantiations on `𝔽₂²`;
* non-vacuous Theorem A.5 (`no_uniform_classical_rsr_degree_d`) instantiation (`n = 4, d = 2`).
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Quantum.WorstToAverage

open Finset Cslib.Complexity.Quantum.WorstToAverage
open Cslib.Quantum Cslib.Fourier
open Cslib.BooleanAnalysis.QuadraticBogolyubov
open scoped BigOperators

/-! ### 1. Concrete `QuadMap (ZMod 2) 3` shift-recovery and 7-point self-correction witness -/

/-- Sample quadratic map `Q : 𝔽₂³ → 𝔽₂³` with nontrivial quadratic, linear, and constant parts. -/
@[expose] def sampleQuadMap : QuadMap (ZMod 2) 3 where
  quad
    | 0 => !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | 1 => !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    | 2 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  lin
    | 0 => ![0, 0, 1]
    | 1 => ![0, 0, 0]
    | 2 => ![1, 0, 0]
  const := ![0, 1, 0]

/-- Concrete evaluation, shift-recovery, and 7-point self-correction checks on `sampleQuadMap`. -/
theorem concrete_quadMap_witnesses :
    sampleQuadMap.eval ![1, 1, 1] = ![0, 0, 0] ∧
    (∀ x s : Fin 3 → ZMod 2,
      sampleQuadMap.shiftRecover x (sampleQuadMap.eval (x + s)) s = sampleQuadMap.eval x) ∧
    (∀ w x₁ x₂ x₃ : Fin 3 → ZMod 2,
      sampleQuadMap.eval w =
        sampleQuadMap.eval (w + x₁) + sampleQuadMap.eval (w + x₂) + sampleQuadMap.eval (w + x₃) +
        sampleQuadMap.eval (w + x₁ + x₂) + sampleQuadMap.eval (w + x₁ + x₃) +
        sampleQuadMap.eval (w + x₂ + x₃) + sampleQuadMap.eval (w + x₁ + x₂ + x₃)) :=
  ⟨by decide, fun x s => sampleQuadMap.shiftRecover_eq x s,
    fun w x₁ x₂ x₃ => sampleQuadMap.seven_point_recovery w x₁ x₂ x₃⟩

/-! ### 2. Concrete Weyl anticommutation and Uncertainty Principle witness on `𝔽₂²` -/

/-- Concrete symplectic anticommutation and Uncertainty Principle witness on `𝔽₂²`. -/
theorem concrete_uncertainty_witness (g : (Fin 2 → ZMod 2) → ℂ) :
    pauliSymp (N := 2) (![1, 0], ![0, 0]) (![0, 0], ![1, 0]) = 1 ∧
    ‖fourierCoeff (mulDeriv ![1, 0] g) (zmodPiChar ![0, 0])‖ ^ 2 +
      ‖fourierCoeff (mulDeriv ![0, 0] g) (zmodPiChar ![1, 0])‖ ^ 2 ≤ l2Sq g ^ 2 :=
  ⟨by decide,
    uncertainty_principle (u := (![1, 0], ![0, 0])) (v := (![0, 0], ![1, 0])) g (by decide)⟩

/-! ### 3. Concrete threshold-grid range and WC→AC instantiations on `𝔽₂²` -/

/-- Concrete `thresholdGrid_mem_Icc` range check for `τ = 1 / 4`, `M = 4`. -/
theorem concrete_thresholdGrid_witness (j : Fin 4) :
    (1 / 4 : ℝ) ≤ thresholdGrid (1 / 4) 4 j ∧ thresholdGrid (1 / 4) 4 j ≤ 1 / 2 := by
  have h := thresholdGrid_mem_Icc (τ := (1 / 4 : ℝ)) (by norm_num) (M := 4) (by decide) j
  refine ⟨h.1, ?_⟩
  linarith [h.2]

/-- Non-vacuous instantiation of `quantum_wc_to_ac_reduction_f2_exp` on `𝔽₂²`
(`α = 1/2`, `δ = 1/10`). -/
theorem concrete_wc_to_ac_instantiation :
    ∃ W : QuadraticVariety 2, W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovExpComplexity (1 / 4) := by
  let Q : QuadMap (ZMod 2) 2 := ⟨0, fun _ => 0, 0⟩
  let p : (Fin 2 → ZMod 2) → ℝ := fun _ => 1 / 2
  let a : (Fin 2 → ZMod 2) → ℝ := fun _ => 1 / 2
  let r : (Fin 2 → ZMod 2) → ℝ := fun _ => 1 / 4
  have h := quantum_wc_to_ac_reduction_f2_exp (by decide : 0 < 2) Q p a r
    (α := 1 / 2) (δ := 1 / 10) (by norm_num) (by norm_num)
    (fun _ => le_rfl) (fun _ => by norm_num [a, p]) (fun _ => by norm_num [a])
    (by simp [p]) (fun _ => by norm_num [r]) (fun _ => by norm_num [r])
  obtain ⟨_, _, ⟨W, hne, hcomp, _⟩, _, _⟩ := h
  refine ⟨W, hne, ?_⟩
  rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hcomp

/-- Non-vacuous conditional instantiation of `quantum_wc_to_ac_reduction_of_relative_u3_inverse`
on `𝔽₂²` (`α = 1/2`, `δ = 1/10`). -/
theorem concrete_wc_to_ac_conditional_instantiation {C₀ k₀ : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) :
    ∃ W : QuadraticVariety 2, W.carrier.Nonempty := by
  let Q : QuadMap (ZMod 2) 2 := ⟨0, fun _ => 0, 0⟩
  let p : (Fin 2 → ZMod 2) → ℝ := fun _ => 1 / 2
  let a : (Fin 2 → ZMod 2) → ℝ := fun _ => 1 / 2
  let r : (Fin 2 → ZMod 2) → ℝ := fun _ => 1 / 4
  have h := quantum_wc_to_ac_reduction_of_relative_u3_inverse hInv (by decide : 0 < 2) Q p a r
    (α := 1 / 2) (δ := 1 / 10) (by norm_num) (by norm_num)
    (fun _ => le_rfl) (fun _ => by norm_num [a, p]) (fun _ => by norm_num [a])
    (by simp [p]) (fun _ => by norm_num [r]) (fun _ => by norm_num [r])
  obtain ⟨_, _, ⟨W, hne, _⟩, _, _⟩ := h
  exact ⟨W, hne⟩

/-! ### 4. Non-vacuous Theorem A.5 (`no_uniform_classical_rsr_degree_d`) instantiation -/

/-- Non-vacuous instantiation of `no_uniform_classical_rsr_degree_d` at `n = 4, d = 2, t = 2`:
any 2-query uniform classical RSR succeeds with probability at most `2 / 24 + 1 / 4 = 1 / 3`. -/
theorem concrete_classical_rsr_lower_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (alg : Ω → AdaptiveQueryTree (MonomialIdx 4 2) (ZMod 2) (Fin 4 → ZMod 2))
    (hdepth : ∀ ω, (alg ω).DepthLe 2) :
    (𝔼 idx : MonomialIdx 4 2, 𝔼 ω : Ω,
      let (i, S) := idx
      if (alg ω).eval (AdaptiveQueryTree.singleMonomialOracle (i, S)) =
          singleMonomialEval i S.val (fun _ => 1)
      then (1 : ℝ) else 0) ≤ (1 / 3 : ℝ) := by
  have h := no_uniform_classical_rsr_degree_d (n := 4) (d := 2) (t := 2) (F := ZMod 2)
    (by decide) (by decide) alg hdepth
  refine h.trans ?_
  norm_num [Nat.choose]

end CslibFrontierTests.Computability.Complexity.Quantum.WorstToAverage
