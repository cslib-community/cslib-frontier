/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.BivarSeries
import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselPrep

/-!
# Checked client tests for `Kaltofen.{HenselPrep, PolyMulTransfer, BivarSeries}`

Instantiates Gauss's lemma over `MvPolynomial` UFDs, Kaltofen's affine monicization and coprime
specialization preparation (`exists_bivar_hensel_prep`), polynomial multiplication complexity bounds
(`two_mul_add_one_le_polyMulComplexity`, `polyMulComplexity_two_mul`), and bivariate power-series
Newton inversion and Barrett division over `ℚ`.
-/

namespace CslibFrontierTests.KaltofenBivarSeries

open Cslib.Circuits.Arithmetic

/-- Linear lower bound and schoolbook upper bound on univariate polynomial multiplication over `ℚ`
at degree `2`. -/
example : 5 ≤ polyMulComplexity ℚ 2 ∧ polyMulComplexity ℚ 2 ≤ 18 :=
  ⟨two_mul_add_one_le_polyMulComplexity ℚ 2, polyMulComplexity_le ℚ 2⟩

/-- Doubling bound `M(4) ≤ 7 M(2)` over `ℚ`. -/
example : polyMulComplexity ℚ 4 ≤ 7 * polyMulComplexity ℚ 2 :=
  polyMulComplexity_two_mul ℚ 2

/-- Algebra transfer of degree-`1` multiplication circuits from `ℚ` to `Polynomial ℚ`. -/
example :
    ∃ c : Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature ℚ) 4 3,
      c.size = polyMulComplexity ℚ 1 ∧
      ∀ ab : Fin 4 → Polynomial ℚ,
        c.eval (Cslib.Circuits.arithInterpretationWith ℚ (algebraMap ℚ (Polynomial ℚ))) ab =
          polyMulTarget (Polynomial ℚ) 1 ab := by
  obtain ⟨c, hsz, halg⟩ := exists_circuit_polyMulTarget_algebra ℚ 1
  exact ⟨c, hsz, fun ab ↦ halg ab⟩

/-- Kaltofen affine monicization and coprime specialization instantiates on a concrete
factorization `f = X₀ ^ 2 * 1` in `ℚ[X₀, X₁]`. -/
example :
    ∃ (α β : Fin 1 → ℚ) (c : ℚ)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))),
      c ≠ 0 ∧
      bivarHomLift α β ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * 1) = G ^ 2 * H ∧
      G.coeff 1 = 1 := by
  have hg_deg : 1 ≤ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).totalDegree := by
    simp [MvPolynomial.totalDegree_X]
  obtain ⟨α, β, c, G, H, _, hc, hfac, _, htop, _⟩ :=
    exists_bivar_hensel_prep (f := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * 1)
      (g := MvPolynomial.X 0) (h := 1) (e := 2)
      hg_deg one_ne_zero isRelPrime_one_right rfl
  refine ⟨α, β, c, G, H, hc, hfac, ?_⟩
  simpa [MvPolynomial.totalDegree_X] using htop

/-- Quadratic Newton inversion in `(ℚ[X₀][t]/(t^2))[Y]` on the unit `U = 1` produces a reciprocal
SLP with `truncBivar 2 2 (W * 1) = truncBivar 2 2 1`. -/
example :
    ∃ (W : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ)))
      (L' : List (MvPolynomial (Fin 1) ℚ)),
      IsArithSLPFrom 1 id L' ∧
      BivarInSLP 2 2 L' W ∧
      truncBivar 2 2 (W * 1) = truncBivar 2 2 1 := by
  have hL0 : IsArithSLPFrom (F := ℚ) 1 id ((List.finRange 1).map fun i ↦ MvPolynomial.X i) :=
    isArithSLPFrom_inputs 1 id
  obtain ⟨L1, hL1, _, _, hU⟩ :=
    bivarConst_inSLP (M := 2) (D := 2) hL0 (1 : Polynomial (Polynomial ℚ))
  have hU1 : BivarInSLP 2 2 L1 (1 : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) := by
    simpa [Polynomial.map_one] using hU
  obtain ⟨W, L', hL', _, _, hWm, _, hWinv⟩ :=
    newtonInv_inSLP (M := 2) (K := 2) hL1 (by decide) hU1 (fun i _ ↦ by
      simp [Polynomial.coeff_one])
  exact ⟨W, L', hL', hWm, hWinv⟩

end CslibFrontierTests.KaltofenBivarSeries
