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
Proposition 9 (ii)). The source's introduction (§1, p. 1) defines one-way functions in the worst
case: one-to-one, honest, and not invertible in polynomial time. So the proposition says that every
honest bijection on words computable in polynomial time has an inverse computable in polynomial
time (`Cslib.Complexity.PropositionQ'.exists_inverse_of_bijective`), stated here relative to every
oracle. The inverse of such a bijection is a total single-valued `NPSV` function, so Lemma 8
(`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV`) computes it in polynomial time.

As a corollary, there are no one-way permutations in the cryptographic sense of the library
(`Cslib.Crypto.OneWayPermutation`: length-preserving bijections whose inversion has negligible
success against probabilistic polynomial-time inverters), for Q′ relative to an oracle in `P`
(`Cslib.Complexity.PropositionQ'.not_oneWayPermutation`): an inverter that always succeeds refutes
one-wayness (`Cslib.Crypto.not_oneWay_of_inverse`). This is the weaker statement, since a
cryptographic one-way permutation is one-way in the worst case.

The proposition number cited here is that of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*.

## Main results

* `Cslib.Complexity.PropositionQ'.exists_inverse_of_bijective`: FFNR Proposition 9 (ii).
* `Cslib.Complexity.PropositionQ'.not_oneWayPermutation`: its cryptographic corollary.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {A : Set (List Bool)}

/-- **Under Q′ there are no one-way permutations** ([FennerFortnowNaikRogers2003], 1995 version,
Proposition 9 (ii)), relative to every oracle: every honest bijection on words computable in
polynomial time has an inverse computable in polynomial time. -/
theorem PropositionQ'.exists_inverse_of_bijective (hQ : PropositionQ' A)
    {f : List Bool → List Bool} (hf : ComputableInPolyTimeWithOracle A f encBits encBits)
    (hhonest : ∃ q : Polynomial ℕ, ∀ x, x.length ≤ q.eval (f x).length)
    (hbij : Function.Bijective f) :
    ∃ g : List Bool → List Bool, ComputableInPolyTimeWithOracle A g encBits encBits ∧
      ∀ y, f (g y) = y := by
  obtain ⟨q, hq⟩ := hhonest
  -- The inverse of `f`: the preimage of `y`.
  have hR : (fun y x => f x = y) ∈ NPSVWithOracle A encBits := by
    refine ⟨FNPWithOracle_subset_NPMVWithOracle <| mem_FNPWithOracle.2 ⟨⟨q, fun y x h => h ▸ hq x⟩,
      fun yx => decide (f yx.2 = yx.1), ?_, fun y x => by simp⟩,
      fun y x x' hx hx' => hbij.1 (hx.trans hx'.symm)⟩
    exact (hf.preprocess (input := encProd encBits encBits)
      (g := fun yx : List Bool × List Bool => yx.2) (by fun_prop)).map_with (output := encBool)
      (g := fun yx v => decide (v = yx.1)) (by fun_prop)
  exact hQ.polyTimeSelectable_of_NPSV hR hbij.2

/-- **Under Q′ there are no cryptographic one-way permutations**, a corollary of FFNR
Proposition 9 (ii) (`Cslib.Complexity.PropositionQ'.exists_inverse_of_bijective`) for Q′ relative
to an oracle in `P`, in particular without an oracle, and for the library's one-way permutations
(`Cslib.Crypto.OneWayPermutation`), which are one-way in the worst case. -/
theorem PropositionQ'.not_oneWayPermutation (hQ : PropositionQ' A) (hA : A ∈ P encBits)
    (f : List Bool → List Bool) : ¬ Crypto.OneWayPermutation f := by
  intro hf
  obtain ⟨g, hg, hgf⟩ := hQ.exists_inverse_of_bijective
    (hf.oneWay.polyTime.computableInPolyTimeWithOracle A)
    ⟨Polynomial.X, fun x => by simp [hf.length_eq x]⟩ hf.bijective
  exact Crypto.not_oneWay_of_inverse f (fun _ y => g y) (hg.computableInPolyTime hA).isPPT
    (fun x => hgf (f x)) hf.oneWay

end Cslib.Complexity
