/-
Copyright (c) 2026 Dmitry Novikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Novikov, Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthFour.IdentityRank

/-!
# Tests for quadratic depth-four identity rank

Concrete checks for `QuadraticDepth4Id`, `IsSimpleMinimal`, `cycleQuadId`,
`bilinear_det_irreducible`, and `homog_linear_k3_rank_le_len_succ`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.DepthFour.IdentityRank

open Cslib.Circuits.Arithmetic.DepthFour MvPolynomial

/-- A concrete `k = 3` linear identity `x (y - z) + y (z - x) + z (x - y) = 0`. -/
noncomputable def eulerCycleId : QuadraticDepth4Id ℚ 3 3 where
  terms i := match i with
    | 0 => ⟨1, one_ne_zero, [X 0, X 1 - X 2], fun P hP => by
        rcases List.mem_cons.mp hP with rfl | hP
        · exact isQuadraticFactor_X 0
        · rw [List.mem_singleton.mp hP]; exact isQuadraticFactor_X_sub_X (by decide)⟩
    | 1 => ⟨1, one_ne_zero, [X 1, X 2 - X 0], fun P hP => by
        rcases List.mem_cons.mp hP with rfl | hP
        · exact isQuadraticFactor_X 1
        · rw [List.mem_singleton.mp hP]; exact isQuadraticFactor_X_sub_X (by decide)⟩
    | 2 => ⟨1, one_ne_zero, [X 2, X 0 - X 1], fun P hP => by
        rcases List.mem_cons.mp hP with rfl | hP
        · exact isQuadraticFactor_X 2
        · rw [List.mem_singleton.mp hP]; exact isQuadraticFactor_X_sub_X (by decide)⟩
  sum_eq_zero := by
    simp only [Fin.sum_univ_three, QuadProductTerm.evalTerm, List.prod_cons, List.prod_nil,
      mul_one, map_one, one_mul]
    ring

theorem eulerCycleId_isMinimal : eulerCycleId.IsMinimal :=
  isMinimal_of_k3 eulerCycleId

theorem eulerCycleId_rank_le : eulerCycleId.factorRank ≤ 3 :=
  homog_linear_k3_rank_le_len_succ eulerCycleId (fun idx F hF => by
    fin_cases idx <;>
      simp only [eulerCycleId, List.mem_cons, List.not_mem_nil, or_false] at hF <;>
      rcases hF with rfl | rfl
    all_goals first
      | exact isHomogeneous_X ℚ _
      | exact (isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _)) 0

theorem cycle4_simple_rank :
    (cycleQuadId ℚ 4 (by decide)).IsSimpleMinimal ∧
      (cycleQuadId ℚ 4 (by decide)).factorRank = 3 := by
  simpa using cycle_quadratic_rank_k_sub_one ℚ 4 (by decide)

theorem bilinear_det_example :
    Irreducible ((X 0 * X 3 + C (2 : ℚ) * (X 1 * X 2)) : MvPolynomial (Fin 4) ℚ) ∧
      ((X 0 * X 3 + C (2 : ℚ) * (X 1 * X 2)) : MvPolynomial (Fin 4) ℚ).totalDegree = 2 :=
  bilinear_det_irreducible (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num)

theorem bilinear_det_repeated_bc_example :
    Irreducible ((X 0 * X 2 + C (-1 : ℚ) * (X 1 * X 1)) : MvPolynomial (Fin 3) ℚ) ∧
      ((X 0 * X 2 + C (-1 : ℚ) * (X 1 * X 1)) : MvPolynomial (Fin 3) ℚ).totalDegree = 2 :=
  bilinear_det_irreducible (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num)

theorem no_k1_over_rat : IsEmpty (QuadraticDepth4Id ℚ 3 1) :=
  no_depth4_id_k1 ℚ 3

end CslibFrontierTests.Computability.Circuit.Arithmetic.DepthFour.IdentityRank
