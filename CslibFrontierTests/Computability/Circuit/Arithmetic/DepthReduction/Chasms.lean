/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.GKKSDepthThree
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination

/-!
# Subsystem cross-module and non-vacuity tests for algebraic depth chasms

Permanent external-module (`module`, using only exported public interfaces) cross-module and
non-vacuity witnesses spanning the Track A depth-reduction pipeline (`Balanced`,
`TavenasDepthFour`, `DepthFivePowering`, `SaxenaDuality`, `FieldDescent`, and `GKKSDepthThree`),
kept strictly disjoint from the inline library witnesses in `FieldDescent.lean` and
`GKKSDepthThree.lean`:

* Genuine end-to-end compilation of `X 0 * X 1` over `ℚ`:
  `Circuit → HomogDepthFourCircuit → DepthFivePoweringCircuit → DepthThreeCircuit → SPCircuit`
  and back to `DepthFivePoweringCircuit`, wiring `exists_depthFivePoweringCircuit_of_homogDepthFour`
  directly into `exists_depthThreeCircuit_of_depthFive_base` and
  `exists_depthFivePoweringCircuit_of_depthThree_rpow`.
* Concrete `d = 2` determinant depth-four tight chasm non-vacuity (`det_depthFour_tight ℚ`) with
  the `HomogDepthFourCircuit.toSPCircuit` bridge.
* Concrete `ℂ → ℝ` quadratic field-descent size-bound and `SPCircuit` bridge witness
  (`X 0 ^ 2 + X 1 ^ 2` descending from `topFanIn = 1` over `ℂ` to `topFanIn = 3`, `fanIn ≤ 2`,
  `totalSize ≤ 9`, and `toSPCircuit.size ≤ 11` over `ℝ`).
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.DepthReduction.Chasms

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.DepthReduction
open MvPolynomial

/-- Genuine end-to-end compilation witness over `ℚ`: `X 0 * X 1` compiles sequentially through
Tavenas depth-4 (`SPCircuit`/`SPFormula` bridges), GKKS depth-5 powering (`PoweringCircuit`
bridge), base-field GKKS depth-3 via `exists_depthThreeCircuit_of_depthFive_base` (`SPCircuit`
bridge), and back to depth-5 powering via the §5.2 converse. -/
example :
    ∃ (D4 : HomogDepthFourCircuit ℚ 2) (C5 : DepthFivePoweringCircuit ℚ 2)
      (D3 : DepthThreeCircuit ℚ (Fin 2)) (C5' : DepthFivePoweringCircuit ℚ 2),
      D4.polynomial = X 0 * X 1 ∧ D4.IsHomogeneous 2 ∧
      D4.toSPCircuit.productDepth ≤ 2 ∧ D4.toSPFormula.HasBottomProdFanInLe D4.bottomDeg ∧
      C5.polynomial = X 0 * X 1 ∧ C5.toPoweringCircuit.prodDepth ≤ 2 ∧
      D3.polynomial = X 0 * X 1 ∧ D3.toSPCircuit.polynomial = X 0 * X 1 ∧
      D3.toSPCircuit.productDepth ≤ 1 ∧
      C5'.polynomial = X 0 * X 1 ∧ C5'.outerDeg ≤ 2 ∧ C5'.innerDeg ≤ 2 := by
  let c : Circuit (arithSignature ℚ) 2 1 := Circuit.oneGate ArithOp.mul fun i : Fin 2 => i
  have hc : c.polynomial 0 = (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    simp [c, Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]
  have hhom : (c.polynomial 0).IsHomogeneous 2 :=
    hc ▸ (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
  have hdeg : (c.polynomial 0).totalDegree ≤ 2 := hhom.totalDegree_le
  obtain ⟨D4, hD4p, hD4h, -, -, -⟩ := exists_homogDepthFourCircuit_of_circuit c (by omega) hdeg
  obtain ⟨C5, hC5p, hC5unit, hC5unif, -, -, -, -⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D4 le_rfl le_rfl
  obtain ⟨D3, hD3p, -, -, -⟩ :=
    exists_depthThreeCircuit_of_depthFive_base C5 hC5unit hC5unif
  have hD3eq : D3.polynomial = X 0 * X 1 := hD3p.trans (hC5p.trans (hD4p.trans hc))
  obtain ⟨C5', hC5'p, hC5'o, hC5'i, -⟩ :=
    exists_depthFivePoweringCircuit_of_depthThree_rpow (d := 2) D3 (by simpa [hD3eq, hc] using hdeg)
  exact ⟨D4, C5, D3, C5', hD4p.trans hc, hD4h hhom, D4.productDepth_toSPCircuit_le,
    D4.hasBottomProdFanInLe_toSPFormula, hC5p.trans (hD4p.trans hc),
    C5.prodDepth_toPoweringCircuit_le, hD3eq, D3.polynomial_toSPCircuit.trans hD3eq,
    D3.productDepth_toSPCircuit_le, hC5'p.trans hD3eq, hC5'o, hC5'i⟩

/-- Concrete `d = 2` determinant depth-four chasm non-vacuity over `ℚ` with the `SPCircuit`
compilation bridge (distinct from the depth-three determinant witness in `GKKSDepthThree.lean`). -/
example :
    ∃ D4 : HomogDepthFourCircuit ℚ 4,
      D4.polynomial = (genericMatrix ℚ 2).det ∧ D4.IsHomogeneous 2 ∧
      D4.toSPCircuit.polynomial = (genericMatrix ℚ 2).det ∧
      D4.toSPCircuit.productDepth ≤ 2 := by
  obtain ⟨⟨_, _, hdet4⟩, _⟩ := det_depthFour_tight ℚ
  obtain ⟨D4, hD4p, hD4h, -, -, -⟩ := hdet4 2 (by omega)
  exact ⟨D4, hD4p, hD4h, D4.polynomial_toSPCircuit.trans hD4p, D4.productDepth_toSPCircuit_le⟩

/-- Concrete `ℂ → ℝ` quadratic field-descent size-bound and `SPCircuit` bridge witness:
`X 0 ^ 2 + X 1 ^ 2` factors as `(X 0 + I * X 1) * (X 0 - I * X 1)` (`topFanIn = 1`, `fanIn = 2`)
over `ℂ` and descends via `exists_depthThreeCircuit_descent` to exact `topFanIn = 3`, `fanIn ≤ 2`,
`totalSize ≤ 9`, and `toSPCircuit.size ≤ 11` over `ℝ`. -/
example :
    ∃ C' : DepthThreeCircuit ℝ (Fin 2),
      C'.polynomial = (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 ∧
      C'.topFanIn = 3 ∧ (∀ T ∈ C'.terms, T.fanIn ≤ 2) ∧
      C'.totalSize ≤ 9 ∧ C'.toSPCircuit.size ≤ 11 ∧ C'.toSPCircuit.productDepth ≤ 1 := by
  let C : DepthThreeCircuit ℂ (Fin 2) :=
    ⟨[⟨2, ⟨fun j v => if v = 0 then 1 else if j = 0 then Complex.I else -Complex.I, fun _ => 0⟩⟩]⟩
  have hf : MvPolynomial.map (algebraMap ℝ ℂ)
      ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) = C.polynomial := by
    simp only [C, DepthThreeCircuit.polynomial, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
      Fin.prod_univ_two, Fin.sum_univ_two, smul_eq_C_mul, map_add, map_pow,
      MvPolynomial.map_X, map_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, map_one, map_neg,
      one_mul]
    have hsq : MvPolynomial.C (σ := Fin 2) Complex.I * MvPolynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination X (1 : Fin 2) ^ 2 * hsq
  obtain ⟨C', hpoly, htop, hfan, htot⟩ := exists_depthThreeCircuit_descent (K := ℝ) (L := ℂ)
    (D := 2) C _ hf (fun T' hT' => by simp_all [C])
  have htop' : C'.topFanIn = 3 := by
    simpa [C, DepthThreeCircuit.topFanIn, Complex.finrank_real_complex] using htop
  have htot' : C'.totalSize ≤ 9 := by
    simpa [C, DepthThreeCircuit.topFanIn, Complex.finrank_real_complex] using htot
  exact ⟨C', hpoly, htop', hfan, htot',
    (DepthThreeCircuit.size_toSPCircuit C').le.trans (Nat.add_le_add_right htot' 2),
    C'.productDepth_toSPCircuit_le⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.DepthReduction.Chasms
