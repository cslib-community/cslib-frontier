/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hankel matrices of represented series

The *Hankel matrix* of a series `f` on words has its rows and columns indexed by words, with the
entry `f (u ++ v)` at `(u, v)`. For the series of a linear representation with state type `Q`, every
column is the image of a vector indexed by `Q` under one linear map, so the matrix has rank at most
`|Q|`.

## Main results

* `Cslib.Automata.Weighted.Rep.cRank_hankel_le`: the lower bound of Fliess's theorem.

**Scope.** The other half of Fliess's theorem, a representation with as many states as the rank of
the Hankel matrix, is not stated.

## References

* [N. Fijalkow, G. Lagarde and P. Ohlmann, *Tight bounds using Hankel matrix for arithmetic
  circuits with unique parse trees*][FijalkowLagardeOhlmann2018], §2, Theorem 7.
-/

public section

namespace Cslib.Automata.Weighted.Rep

open Matrix

variable {F Ω Q : Type*} [CommRing F] [Fintype Q]

/-- **Fliess's lower bound** ([FijalkowLagardeOhlmann2018], Theorem 7, first part). The Hankel
matrix of the series of a linear representation, whose entry at the words `u` and `v` is the value
at `u ++ v`, has rank at most the number of states. -/
theorem cRank_hankel_le [StrongRankCondition F] (r : Rep F Ω Q) :
    (Matrix.of fun u v : List Ω => r.series (u ++ v)).cRank ≤ Fintype.card Q := by
  classical
  -- every column is the image of a column vector of the representation under one linear map
  let φ : (Q → F) →ₗ[F] (List Ω → F) :=
    (Matrix.of fun (u : List Ω) q => (r.lam ᵥ* (u.map r.mu).prod) q).mulVecLin
  have h : Submodule.span F (Set.range (Matrix.of fun u v : List Ω => r.series (u ++ v)).col) ≤
      LinearMap.range φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨r.tail v, funext fun u => ?_⟩
    change (r.lam ᵥ* (u.map r.mu).prod) ⬝ᵥ r.tail v = r.series (u ++ v)
    rw [series, tail_append, dotProduct_mulVec]
  refine (Submodule.rank_mono h).trans (Cardinal.lift_le_nat_iff.mp ?_)
  exact (lift_rank_range_le φ).trans_eq (by rw [rank_fun', Cardinal.lift_natCast])

end Cslib.Automata.Weighted.Rep
