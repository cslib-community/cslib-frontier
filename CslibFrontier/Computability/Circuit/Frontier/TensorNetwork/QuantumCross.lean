/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CrossInterpolation
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch

/-!
# Quantum pivot detection for an open tensor network

Partition the exterior bits of an open network into row and column bits. Its partially
contracted tensor is a matrix, whose total sum is the contraction obtained by capping every
exterior bit with the all-one table. Exact cross interpolation reconstructs this sum from
selected row and column marginals once a nonsingular selected minor reaches the matrix rank.

The discrepancy oracle tests a bordered determinant, so its predicate uses no division. For
any nonsingular selected minor, either the cross reconstructs the whole exterior tensor, or
the existing random-iteration Grover algorithm finds a discrepancy with probability at least
`1/4`. A discrepancy certifies that the exterior matrix has greater rank than the selected
minor. The search makes `Nat.sqrt d` phase queries, where `d` is the number of pairs of boundary
assignments. This is one search stage in the quantum query model, counting calls to the residual
phase oracle. Its implementation from boundary-entry evaluations has a separate cost, and no
gate-complexity bound is asserted here. Composing repeated stages into an adaptive
pivot-discovery loop and connecting `OpenBitNetwork` to `#SAT` (`ClauseNetwork`) counting are
tracked in #12376.

The construction combines the existing open-network contraction semantics, exact cross
interpolation, and the search analysis of
[Boyer, Brassard, Høyer, Tapp][BoyerBrassardHoyerTapp1998].
The bridge is original here; it does not assert a new quantum search theorem.

## Main definitions

* `Cslib.Circuits.Frontier.OpenBitNetwork.boundaryMatrix`: the exterior tensor viewed as a matrix.
* `Cslib.Circuits.Frontier.OpenBitNetwork.crossOracle`: the division-free discrepancy predicate.

## Main results

* `Cslib.Circuits.Frontier.OpenBitNetwork.cross_reconstruct_or_search`: exact contraction from
  selected marginals, or quantum discovery of a discrepancy certifying a larger rank.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Finset Matrix
open scoped BigOperators

variable {K I J V E : Type*} [Fintype I] [Fintype J] [Fintype V] [Fintype E] [DecidableEq E]

/-- The exterior tensor with the `I` bits indexing rows and the `J` bits indexing columns.
Internal wires are contracted before either boundary assignment is summed. -/
@[expose] noncomputable def boundaryMatrix [CommSemiring K]
    (N : OpenBitNetwork K (I ⊕ J) V E) : Matrix (I → Bool) (J → Bool) K :=
  fun x y => N.contraction (Sum.elim x y)

/-- Capping every exterior bit with the all-one table sums every entry of the boundary matrix.
This includes an empty row side or column side, each of which has one assignment. -/
theorem contraction_cap_eq_sum_boundaryMatrix [DecidableEq I] [DecidableEq J] [CommSemiring K]
    (N : OpenBitNetwork K (I ⊕ J) V E) :
    (N.cap (Equiv.emptySum Empty (I ⊕ J)) (fun _ _ => 1)).contraction Empty.elim =
      ∑ x, ∑ y, N.boundaryMatrix x y := by
  rw [contraction_cap]
  simp only [Finset.prod_const_one, one_mul]
  rw [← Fintype.sum_prod_type (f := fun p : (I → Bool) × (J → Bool) => N.boundaryMatrix p.1 p.2)]
  convert Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J Bool)
    (fun z => N.contraction ((Empty.elim ⊕ᵥ z) ∘ (Equiv.emptySum Empty (I ⊕ J)).symm))
    (fun p => N.boundaryMatrix p.1 p.2) fun z =>
      congrArg N.contraction (funext fun x => by cases x <;> rfl)

variable {k d : ℕ}

open scoped Classical in
/-- Mark a boundary pair when its bordered determinant is nonzero. With a nonsingular selected
minor, this is exactly disagreement with the cross interpolant. `index` specifies the query
register's numbering of boundary assignments. -/
@[expose] noncomputable def crossOracle [CommRing K] (N : OpenBitNetwork K (I ⊕ J) V E)
    (rows : Fin k → (I → Bool))
    (cols : Fin k → (J → Bool)) (index : Fin d ≃ (I → Bool) × (J → Bool)) : Fin d → Bool :=
  fun z => decide (Matrix.crossResidualNumerator N.boundaryMatrix rows cols
    (index z).1 (index z).2 ≠ 0)

variable [Field K] (N : OpenBitNetwork K (I ⊕ J) V E)

/-- A nonsingular cross either reconstructs the capped contraction from selected marginals,
or a concrete `Nat.sqrt d`-query Grover stage finds a discrepancy with probability at least
`1/4`. The discrepancy also certifies that the boundary matrix has rank greater than `k`.
This is a single-stage query statement, counting calls to the residual phase oracle. -/
theorem cross_reconstruct_or_search [DecidableEq I] [DecidableEq J] (rows : Fin k → (I → Bool))
    (cols : Fin k → (J → Bool)) (index : Fin d ≃ (I → Bool) × (J → Bool))
    (hdet : (N.boundaryMatrix.submatrix rows cols).det ≠ 0) :
    (Matrix.crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix ∧
      (N.cap (Equiv.emptySum Empty (I ⊕ J)) (fun _ _ => 1)).contraction Empty.elim =
        (fun a => ∑ x, N.boundaryMatrix x (cols a)) ⬝ᵥ
          ((N.boundaryMatrix.submatrix rows cols)⁻¹ *ᵥ
            fun a => ∑ y, N.boundaryMatrix (rows a) y)) ∨
    (k < N.boundaryMatrix.rank ∧
      1 / 4 ≤ ∑ z with N.crossOracle rows cols index z = true,
        Quantum.regProb
          (Quantum.run (Quantum.randomGrover d (Nat.sqrt d + 1))
            (Quantum.randomGroverInit d (Nat.sqrt d + 1))
            (N.crossOracle rows cols index) (Nat.sqrt d)) z) := by
  by_cases h : Matrix.crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix
  · left
    refine ⟨h, ?_⟩
    calc
      (N.cap (Equiv.emptySum Empty (I ⊕ J)) (fun _ _ => 1)).contraction Empty.elim =
          ∑ x, ∑ y, N.boundaryMatrix x y := N.contraction_cap_eq_sum_boundaryMatrix
      _ = ∑ x, ∑ y, Matrix.crossInterpolation N.boundaryMatrix rows cols x y :=
        congrArg (fun M : Matrix (I → Bool) (J → Bool) K => ∑ x, ∑ y, M x y) h.symm
      _ = _ := Matrix.sum_crossInterpolation N.boundaryMatrix rows cols
  · right
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    obtain ⟨y, hxy⟩ := Function.ne_iff.mp hx
    refine ⟨Matrix.rank_lt_of_ne_crossInterpolation hdet (Ne.symm hxy), ?_⟩
    have hd : 0 < d := Nat.zero_lt_of_lt (index.symm (x, y)).isLt
    apply (Quantum.randomGrover_search hd).2.2
    refine ⟨index.symm (x, y), ?_⟩
    simp only [crossOracle, Equiv.apply_symm_apply, decide_eq_true_eq]
    exact (Matrix.crossResidualNumerator_ne_zero_iff hdet x y).mpr (Ne.symm hxy)

end Cslib.Circuits.Frontier.OpenBitNetwork
