/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Refinement
public import CslibFrontier.Crypto.Computational.OneWay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Q′ and one-way permutations

If Q′ holds, then there are no one-way permutations ([FennerFortnowNaikRogers2003], 1995 version,
Proposition 9 (ii)): the inverse of a length-preserving permutation `f` computable in polynomial
time is a total single-valued `NPSV` function, so Lemma 8
(`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV`) computes it in polynomial time, and an
inverter that always succeeds refutes one-wayness (`Cslib.Crypto.not_oneWay_of_inverse`).

One-way permutations are those of the library (`Cslib.Crypto.OneWayPermutation`): inversion with
negligible success against uniform probabilistic polynomial-time inverters. The source does not
fix a notion; under Q′ the inverse is even computed deterministically on every input, which
refutes any notion of one-wayness that a polynomial-time inverse breaks. Since these notions are
unrelativized, Q′ is assumed relative to an oracle in `P`, which includes the unrelativized case.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.PropositionQ'.not_oneWayPermutation`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {A : Set (List Bool)}

/-- **Under Q′ there are no one-way permutations** ([FennerFortnowNaikRogers2003], 1995 version,
Proposition 9 (ii)), for Q′ relative to an oracle in `P`, in particular without an oracle. -/
theorem PropositionQ'.not_oneWayPermutation (hQ : PropositionQ' A) (hA : A ∈ P encBits)
    (f : List Bool → List Bool) : ¬ Crypto.OneWayPermutation f := by
  intro hf
  have hfp := hf.oneWay.polyTime
  -- The inverse of `f`: the preimage of `y`, which has the length of `y`.
  have hR : (fun y x => f x = y ∧ x.length = y.length) ∈ NPSVWithOracle A encBits := by
    refine ⟨FNPWithOracle_subset_NPMVWithOracle ⟨⟨Polynomial.X, fun y x h => by simp [h.2]⟩,
      fun yx => decide (f yx.2 = yx.1) && decide (yx.2.length = yx.1.length), ?_,
      fun y x => by simp⟩, fun y x x' hx hx' => hf.bijective.1 (hx.1.trans hx'.1.symm)⟩
    exact (hfp.computableInPolyTimeWithOracle A).preprocess
      (input := encProd encBits encBits) (g := fun yx : List Bool × List Bool => yx.2)
      (by fun_prop) |>.map_with (output := encBool)
      (g := fun yx v => decide (v = yx.1) && decide (yx.2.length = yx.1.length)) (by fun_prop)
  obtain ⟨g, hg, hgf⟩ := hQ.polyTimeSelectable_of_NPSV hR fun y => by
    obtain ⟨x, rfl⟩ := hf.bijective.2 y
    exact ⟨x, rfl, (hf.length_eq x).symm⟩
  exact Crypto.not_oneWay_of_inverse f (fun _ y => g y) (hg.computableInPolyTime hA).isPPT
    (fun x => (hgf (f x)).1) hf.oneWay

end Cslib.Complexity
