/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver`

Concrete `ZMod 7` non-vacuity and boundary tests for `invProtocol` and `divProtocol`:
* Static-coalition privacy of `invProtocol` for all coalitions `I : Finset (Fin 3)` (including
  `Finset.univ`) when `∑ x ≠ 0`.
* Proper-coalition privacy of the composed `divProtocol` consumer over `ZMod 7`.
* Zero-sum input boundary and `m = 0` empty-party boundary on `invProtocol` and `divProtocol`
  (without assuming an unverified support witness).
-/

public section

namespace CslibFrontierTests.Crypto.MPCBarIlanBeaver

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BarIlanBeaver

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity of `invSim` and `idealJoint_eq_realJoint_invProtocol` for both proper (`{0, 1}`)
and full (`Finset.univ`) static coalitions over `ZMod 7`. -/
theorem invProtocol_zmod7_privacy (I : Finset (Fin 3)) :
    let x : Fin 3 → ZMod 7 := ![2, 1, 2]
    ProbComp.eval
        (idealJoint (invFunctionality (ZMod 7) 3) I (invSim (ZMod 7) 3 I) x) =
      (invProtocol (ZMod 7) 3).realJoint (invWorld (ZMod 7) 3) I x :=
  idealJoint_eq_realJoint_invProtocol I ![2, 1, 2] (by simp only [Fin.sum_univ_three]; decide)

/-- Non-vacuity of the composed `divProtocol` consumer and `divSim` for every proper static
coalition `I ≠ Finset.univ` over `ZMod 7`. -/
theorem divProtocol_zmod7_privacy (I : Finset (Fin 3)) (hI : I ≠ Finset.univ) :
    let ab : Fin 3 → ZMod 7 × ZMod 7 := ![(3, 2), (1, 1), (0, 2)]
    ProbComp.eval
        (idealJoint (divFunctionality (ZMod 7) 3) I (divSim (ZMod 7) 3 I) ab) =
      (divProtocol (ZMod 7) 3).realJoint (invWorld (ZMod 7) 3) I ab :=
  idealJoint_eq_realJoint_divProtocol I hI ![(3, 2), (1, 1), (0, 2)]
    (by simp only [Fin.sum_univ_three]; decide)

/-- Zero-sum boundary on `invProtocol`: there exists a supported execution on zero inputs, and
every supported execution outputs shares summing to `0 = (0 : ZMod 7)⁻¹`. -/
theorem invProtocol_zmod7_zero_boundary :
    ∃ res ∈ ((invProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3) (fun _ => 0)).support,
      (∑ i : Fin 3, res.snd i) = 0 := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((invProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3) (fun _ => 0))
  exact ⟨res, hres, by simpa using sum_output_invProtocol (fun _ : Fin 3 => (0 : ZMod 7)) hres⟩

/-- Zero-denominator and empty-party (`m = 0`) boundary on `divProtocol`: supported executions
exist and sum to `0`. -/
theorem divProtocol_zmod7_zero_and_empty_boundary :
    (∃ res ∈ ((divProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3)
        (fun _ => (1, 0))).support, (∑ i : Fin 3, res.snd i) = 0) ∧
    (∃ res ∈ ((divProtocol (ZMod 7) 0).evalWith (invWorld (ZMod 7) 0) Fin.elim0).support,
      (∑ i : Fin 0, res.snd i) = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨res, hres⟩ :=
      PMF.support_nonempty ((divProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3)
        (fun _ => (1, 0)))
    exact ⟨res, hres, by simpa using sum_output_divProtocol (fun _ : Fin 3 => (1, 0)) hres⟩
  · obtain ⟨res, hres⟩ :=
      PMF.support_nonempty ((divProtocol (ZMod 7) 0).evalWith (invWorld (ZMod 7) 0) Fin.elim0)
    exact ⟨res, hres, by simp⟩

end CslibFrontierTests.Crypto.MPCBarIlanBeaver
