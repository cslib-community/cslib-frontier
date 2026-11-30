/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle

/-! Tests for the single-cycle predicate: a permutation matrix in row-major order, the lowest
component of an indicator polynomial, a split vertex, homogenization of a syntactically
multilinear product, and a caller of the Section 11 transfer, conditional on its hypotheses. -/

public section

namespace CslibFrontierTests.IncidenceCNFSingleCycle

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF MvPolynomial Finset

-- The permutation matrix of the rotation of `Fin 3` has three ones, in row-major order at
-- `(0, 1)`, `(1, 2)` and `(2, 0)`.
example : #{z | (finRotate 3).matrixBits z = true} = 3 := Equiv.Perm.card_matrixBits _

example :
    (finRotate 3).matrixBits = ![false, true, false, false, false, true, true, false, false] := by
  decide

-- The lowest component of the indicator polynomial `x₀ (1 - x₁)` is `x₀`.
example : homogeneousComponent 1 (BitString.indicatorPoly ![true, false] : MvPolynomial (Fin 2) ℚ) =
    X 0 := by
  have h := homogeneousComponent_indicatorPoly (R := ℚ) ![true, false]
  have hc : #{i | (![true, false] : Fin 2 → Bool) i = true} = 1 := by decide
  rw [hc] at h
  rw [h, Fin.prod_univ_two]
  simp

-- Splitting vertex `0`: the only arc leaving `0` is the forced arc to the new vertex, which takes
-- over the arcs that left `0`.
example : Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) none = 1 := by
  simp [Matrix.splitVertex]

example : Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) (some 1) = 0 := by
  simp [Matrix.splitVertex]

example : Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 none (some 1) = 2 := by
  simp [Matrix.splitVertex]

-- Homogenizing the syntactically multilinear product `x₀ x₁` keeps it syntactically multilinear.
example : ∃ c : Circuit (arithSignature ℚ) 2 1, c.IsSyntacticallyMultilinear ∧
    c.size ≤ 1 + 3 * (2 + 1) ^ 2 * 1 ∧
      c.eval (arithInterpretationWith ℚ C) X 0 = homogeneousComponent 2 (X 0 * X 1) := by
  have hsml : (Circuit.oneGate (σ := arithSignature ℚ) ArithOp.mul
      (![0, 1] : Fin 2 → Fin 2)).IsSyntacticallyMultilinear := by
    rw [Circuit.IsSyntacticallyMultilinear, Program.isDecomposableAt_iff_decomposesOver,
      Circuit.decomposesOver_oneGate]
    intro _ a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨c, hc, hs, he⟩ := hsml.exists_homogeneousComponent 2
  exact ⟨c, hc, by simpa using hs, by rw [he 0]; rfl⟩

-- The Section 11 transfer, conditional on its two hypotheses: with Theorem 1's exponent `1 / 2`,
-- every exponent below `1 / 4` works.
example (hV : VerifierProjection ℚ) (hT : SMLBound ℚ (1 / 2)) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ A : Circuit (arithSignature ℚ) (m * m) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleFn m) →
        (2 : ℝ) ^ (((m * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) ≤ A.size :=
  rpow_le_size_cycleFn_of_verifierProjection_of_smlBound hV hT (by norm_num) (by norm_num)

end CslibFrontierTests.IncidenceCNFSingleCycle
