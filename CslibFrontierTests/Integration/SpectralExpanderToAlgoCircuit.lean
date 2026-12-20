-- upstream: local-only (tests)

module

import CslibFrontier.Algorithms.CommunityDetection.Spectral
import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost
import CslibFrontier.Computability.Complexity.Classes.BPP.ExpanderAmplification
import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import CslibFrontier.Foundations.Combinatorics.Expander.Chernoff
import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Probability.Fooling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Cross-area stress test: Expanders → Spectral community recovery, Circuit norms, BPP walks. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.SpectralExpanderToAlgoCircuit

open Cslib Cslib.Algorithms.CommunityDetection Cslib.BitString Cslib.Circuits Cslib.Complexity
open Cslib.Probability.StochasticBlockModel Cslib.RotationMap Finset
open scoped unitInterval

theorem shearTranslation_edgeExpansion_and_chernoff (n : ℕ) (hn : 2 ≤ n)
    (B : Finset (ZMod n × ZMod n)) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    have : NeZero n := ⟨by omega⟩
    (1 / 1024 : ℝ) ≤ (shearTranslation n).edgeExpansion ∧
      (dens {p : (ZMod n × ZMod n) × (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) |
        δ < |((shearTranslation n).lazy.visitCount B p : ℝ) / (t + 1) - dens B|} : ℝ) ≤
        2 * Real.exp (-(1 / 8192 : ℝ) * δ ^ 2 * (t + 1) / 36) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hcheeg := (shearTranslation n).card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion
  have hgap := secondEigenvalue_shearTranslation_le n
  have hcard : (Fintype.card (Fin 4 × Bool) : ℝ) = 8 := by norm_num
  rw [hcard] at hcheeg
  have hlazy := spectralExpansion_lazy_shearTranslation_le n
  have hch := (shearTranslation n).lazy.dens_filter_abs_visitCount_div_sub_dens_gt_le B hδ t
  refine ⟨by linarith, hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)⟩
  nlinarith [mul_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)]

theorem isSmallBias_fools_circuit_nonlinearCost {sig : Signature} {n m : ℕ}
    (c : Circuit sig n m) (interp : Interpretation sig Bool) (hArity : ∀ op, sig.Arity op ≤ 2)
    (j : Fin m) {X : PMF (BitString n)} {ε : ℝ} (hε : 0 ≤ ε) (hX : IsSmallBias ε X) :
    Fools X ((2 : ℝ) ^ c.program.cost (Boolean.nonlinearCost interp) * ε)
      (fun x => signVal (c.eval interp x j)) :=
  (hX.fools hε _).mono (mul_le_mul_of_nonneg_right
    (c.sum_abs_fourierCoeff_signVal_eval_le_two_pow_nonlinearCost interp hArity j) hε)

example :
    let f : Fin 4 → Fin 4 := ![1, 0, 3, 2]
    let R : RotationMap (Fin 4) Unit :=
      RotationMap.ofInvolutive f (fun i => by fin_cases i <;> rfl)
    let g : Fin 4 → Bool := ![true, true, false, false]
    let p1 : I := ⟨1, zero_le_one, le_rfl⟩
    let q0 : I := ⟨0, le_rfl, zero_le_one⟩
    R.toSimpleGraph.IsRegularOfDegree 1 ∧
      (recoverSpectral p1 q0 R.toSimpleGraph = g ∨
        recoverSpectral p1 q0 R.toSimpleGraph = fun i => !g i) ∧
      ErrorExponentAt Turing.MultiTapeTM.encBool 1
        (0 + 1 + Polynomial.C (4 * expanderBppStepFactor) * (1 + 1))
        (expanderWalkMajority Turing.MultiTapeTM.encBool
          (Polynomial.C expanderBppStepFactor * (1 + 1)) 0 (fun p : Bool × List Bool => p.1))
        true true := by
  intro f R g p1 q0
  have hS : R.IsSimple :=
    ⟨fun v _ => by
      fin_cases v <;> simp only [R, f, RotationMap.neighbor, RotationMap.ofInvolutive] <;> decide,
      fun _ _ _ _ => rfl⟩
  have hadj (i j : Fin 4) : R.toSimpleGraph.Adj i j ↔ f i = j := by
    rw [hS.toSimpleGraph_adj_iff]
    simp only [R, RotationMap.neighbor, RotationMap.ofInvolutive, exists_const]
  have hM : shiftedCenteredAdjacency p1 q0 R.toSimpleGraph =
      gap p1 q0 • Matrix.vecMulVec (fun i => signVal (g i)) (fun i => signVal (g i)) := by
    ext i j
    simp only [shiftedCenteredAdjacency, centeredAdjacency, gap,
      Probability.StochasticBlockModel.midpoint, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      SimpleGraph.adjMatrix_apply, hadj]
    fin_cases i <;> fin_cases j <;> simp only [p1, q0, g, f, signVal] <;> norm_num
  have hrec := recoverSpectral_eq_or_not_of_opNorm_le p1 q0 R.toSimpleGraph g (by decide)
    (by norm_num [gap, p1, q0]) (r := 0) (by rw [hM, sub_self, map_zero, norm_zero]) (fun i => by
      rw [hM]
      fin_cases i <;>
        simp only [Fin.sum_univ_four, gap, p1, q0, g, Matrix.smul_apply, Matrix.vecMulVec_apply,
          signVal] <;> norm_num)
  have hbe : BoundedErrorAt Turing.MultiTapeTM.encBool 0 (fun p : Bool × List Bool => p.1)
      true true := by
    simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, Finset.filter_true,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  exact ⟨by simpa only [Fintype.card_unit] using hS.isRegularOfDegree, hrec, hbe.expanderWalk 1⟩

end CslibFrontierTests.Integration.SpectralExpanderToAlgoCircuit
