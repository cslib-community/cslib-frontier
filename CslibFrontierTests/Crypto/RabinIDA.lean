/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.RabinIDA
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Cslib.Crypto.Protocols.SecretSharing.RabinIDA`

Non-vacuity and boundary witnesses over `ZMod 11`:
* non-vacuity of `IDAParams` and `idaReconstruct_idaShare_eq` for `(3, 5)` dispersal;
* negative boundary witness over symmetric evaluation points `![1, 10, 2, 3, 4]` where `{0, 1}`
  (`1` and `-1 mod 11`) uniquely determines the middle coordinate `msg 1`.
-/

public section

namespace CslibFrontierTests.Crypto.RabinIDA

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.RabinIDA

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def ida35 : IDAParams (ZMod 11) 5 where
  point := ![1, 2, 3, 4, 5]
  point_injective := by decide

private def idaSym : IDAParams (ZMod 11) 5 where
  point := ![1, 10, 2, 3, 4]
  point_injective := by decide

/-- Non-vacuity witness for `(3, 5)` `IDAParams` and recovery on `{0, 2, 4}` over `ZMod 11`. -/
example :
    let msg : Fin 3 → ZMod 11 := ![2, 5, 9]
    idaReconstruct ida35 3 {0, 2, 4} (fun i => idaShare ida35 msg i) = msg :=
  idaReconstruct_idaShare_eq ida35 ![2, 5, 9] (by decide)

/-- Under-threshold linear leak boundary: for `![1, 10, 2, 3, 4]` over `ZMod 11`, shares on
`{0, 1}` (`1` and `-1 mod 11`) uniquely determine the middle coordinate `msg 1`, showing why
`ida_underThreshold_equivocation_last` and `ida_underThreshold_equivocation_const` do not extend
to arbitrary middle coordinates. -/
example (msg msg' : Fin 3 → ZMod 11)
    (h : ∀ i ∈ ({0, 1} : Finset (Fin 5)), idaShare idaSym msg' i = idaShare idaSym msg i) :
    msg' 1 = msg 1 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have heval (v : Fin 3 → ZMod 11) (i : Fin 5) :
      idaShare idaSym v i = v 0 + v 1 * idaSym.point i + v 2 * idaSym.point i ^ 2 := by
    have hdeg : (Shamir.Polynomial.tailPolynomial 3 v).natDegree < 3 := by
      by_cases hp : Shamir.Polynomial.tailPolynomial 3 v = 0
      · simp [hp]
      · have hlt := Shamir.Polynomial.tailPolynomial_degree_lt 3 v
        rw [_root_.Polynomial.degree_eq_natDegree hp] at hlt
        exact_mod_cast hlt
    have hc0 : (Shamir.Polynomial.tailPolynomial 3 v).coeff 0 = v 0 :=
      Shamir.Polynomial.tailPolynomial_coeff 3 v 0
    have hc1 : (Shamir.Polynomial.tailPolynomial 3 v).coeff 1 = v 1 :=
      Shamir.Polynomial.tailPolynomial_coeff 3 v 1
    have hc2 : (Shamir.Polynomial.tailPolynomial 3 v).coeff 2 = v 2 :=
      Shamir.Polynomial.tailPolynomial_coeff 3 v 2
    rw [idaShare, _root_.Polynomial.eval_eq_sum_range' hdeg]
    simp [Finset.sum_range_succ, hc0, hc1, hc2]
  have heval0 (v : Fin 3 → ZMod 11) : idaShare idaSym v 0 = v 0 + v 1 + v 2 := by
    rw [heval]
    have hp0 : idaSym.point 0 = (1 : ZMod 11) := by decide
    rw [hp0]
    ring
  have heval1 (v : Fin 3 → ZMod 11) : idaShare idaSym v 1 = v 0 - v 1 + v 2 := by
    rw [heval]
    have hp1 : idaSym.point 1 = (-1 : ZMod 11) := by decide
    rw [hp1]
    ring
  rw [heval0 msg', heval0 msg] at h0
  rw [heval1 msg', heval1 msg] at h1
  have hdiff : (msg' 1 - msg 1) * 2 = 0 := by
    linear_combination h0 - h1
  rcases mul_eq_zero.mp hdiff with hzero | htwo
  · exact sub_eq_zero.mp hzero
  · exact absurd htwo (by decide)

end CslibFrontierTests.Crypto.RabinIDA
