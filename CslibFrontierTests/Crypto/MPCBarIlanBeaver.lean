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

Concrete `ZMod 7` unit tests for `invLocalShare`, `invProtocol` output correctness and
static-coalition privacy (including full-coalition `Finset.univ` when `∑ x ≠ 0`), and the
zero-sum input / zero-mask degeneracy boundary.
-/

public section

namespace CslibFrontierTests.Crypto.MPCBarIlanBeaver

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BarIlanBeaver

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def x7 : Fin 3 → ZMod 7 := ![2, 1, 2]
private def r7Shares : Fin 3 → ZMod 7 := ![4, 5, 1]

/-- Concrete `ZMod 7` check of `invLocalShare`: `(5 * 3)⁻¹ = 1` over `ZMod 7`, so summing the
scaled shares of `r = 3` gives `5⁻¹ = 3`. -/
example : (∑ i : Fin 3, invLocalShare ((5 : ZMod 7) * 3) (r7Shares i)) = (3 : ZMod 7) := by
  have h15 : (5 : ZMod 7) * 3 = 1 := by decide
  simp only [invLocalShare, h15, inv_one, one_mul, r7Shares, Fin.sum_univ_three]
  decide

/-- Every supported execution of `invProtocol (ZMod 7) 3` on `x7` (`∑ x7 = 5`) outputs shares
summing to `5⁻¹ = 3`. -/
example {res}
    (hres : res ∈ ((invProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3) x7).support) :
    (∑ i : Fin 3, res.snd i) = 3 := by
  have hx5 : (∑ i : Fin 3, x7 i) = 5 := by
    simp only [x7, Fin.sum_univ_three]; decide
  have h := sum_output_invProtocol x7 (by rw [hx5]; decide) hres
  rw [hx5] at h
  exact h.trans (inv_eq_of_mul_eq_one_right (by decide))

/-- Non-vacuity of `invSim` and `idealJoint_eq_realJoint_invProtocol` for both proper (`{0, 1}`)
and full (`Finset.univ`) static coalitions over `ZMod 7`. -/
example (I : Finset (Fin 3)) :
    ProbComp.eval
        (idealJoint (invFunctionality (ZMod 7) 3) I (invSim (ZMod 7) 3 I) x7) =
      (invProtocol (ZMod 7) 3).realJoint (invWorld (ZMod 7) 3) I x7 :=
  idealJoint_eq_realJoint_invProtocol I x7 (by simp only [x7, Fin.sum_univ_three]; decide)

/-- Zero-sum boundary: when `∑ x = 0`, `invLocalShare` returns `0` everywhere rather than an
inverse. -/
example : ∑ i : Fin 3, invLocalShare ((∑ _ : Fin 3, (0 : ZMod 7)) * 3) (r7Shares i) = 0 := by
  simp [invLocalShare]

end CslibFrontierTests.Crypto.MPCBarIlanBeaver
