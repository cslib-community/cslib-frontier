/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.HMQV

/-!
# Tests for HMQV Raw Diffie–Hellman Key Derivation

Concrete `decide` checks and exact `PMF` boundary witnesses over `ZMod 7` and `ZMod 6` for
`Cslib.Crypto.Protocols.HMQV`: concrete `sharedKey` evaluation, zero-point cancellation
`Y = -(e • B)`, ephemeral collapse to `PMF.pure 0` under adversarial `H`, and composite-modulus
`ZMod 6` non-uniformity for actual `initiatorKey`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HMQV

open Cslib.Crypto.Protocols.HMQV
open Cslib.Probability

/-- Identity-tagged algebraic dual-challenge map over `ZMod q` (`id : Fin 2`). -/
private def toyH {q : ℕ} (P : ZMod q) (pid : Fin 2) : ZMod q :=
  P + (pid.val + 1 : ZMod q)

/-- Constant challenge map returning `2` over `ZMod q`. -/
private def constTwoH {q : ℕ} (_ : ZMod q) (_ : Fin 2) : ZMod q := 2

/-- Challenge map returning `-P` over `ZMod q`, cancelling `x` when `a = 1`. -/
private def negIdH {q : ℕ} (P : ZMod q) (_ : Fin 2) : ZMod q := -P

/-- Malicious `Y` cancelling `2 • B` for `B = 5 • 3` over `ZMod 7`. -/
private def malY7 : ZMod 7 := -(2 • ((5 : ZMod 7) • (3 : ZMod 7)))

/-- Concrete `ZMod 7` `sharedKey` computation (`decide`). -/
private theorem sharedKey_concrete_zmod7 :
    sharedKey (3 : ZMod 7) toyH 0 1 2 3 5 6 = (1 : ZMod 7) := by
  decide

/-- Concrete `ZMod 7` witness for zero-point cancellation (`Y = -(e • B)`). -/
private theorem neg_cancellation_zmod7 :
    initiatorKey (3 : ZMod 7) constTwoH 0 1 2 4 ((5 : ZMod 7) • 3) malY7 = 0 := by
  decide

/-- Concrete `ZMod 7` witness that uniform ephemeral `x` collapses actual `initiatorKey` to
`PMF.pure 0` when `a = 1` and `H (x • 1) idB = -x`. -/
private theorem neg_ephemeral_collapse_zmod7 :
    (PMF.uniformOfFintype (ZMod 7)).map
        (fun x => initiatorKey (1 : ZMod 7) negIdH 0 1 1 x
          ((5 : ZMod 7) • (1 : ZMod 7)) ((6 : ZMod 7) • (1 : ZMod 7))) =
      PMF.pure (0 : ZMod 7) := by
  have hconst :
      (fun x : ZMod 7 => initiatorKey (1 : ZMod 7) negIdH 0 1 1 x
        ((5 : ZMod 7) • (1 : ZMod 7)) ((6 : ZMod 7) • (1 : ZMod 7))) =
        fun _ => (0 : ZMod 7) := by
    funext x
    revert x
    decide
  rw [hconst]
  exact PMF.map_const _ _

/-- Composite-modulus `ZMod 6` non-uniformity witnesses for actual `initiatorKey` in `a` and `x`. -/
private theorem neg_composite_zmod6_nonuniform :
    (PMF.uniformOfFintype (ZMod 6)).map
          (fun a => initiatorKey (1 : ZMod 6) constTwoH 0 1 a 1 1 1) =
        PMF.pure (3 : ZMod 6) ∧
      ((PMF.uniformOfFintype (ZMod 6)).map
          (fun x => initiatorKey (1 : ZMod 6) constTwoH 0 1 1 x 1 1)) 1 = 0 := by
  refine ⟨?_, ?_⟩
  · have hconst :
        (fun a : ZMod 6 => initiatorKey (1 : ZMod 6) constTwoH 0 1 a 1 1 1) =
          fun _ => (3 : ZMod 6) := by
      funext a
      revert a
      decide
    rw [hconst]
    exact PMF.map_const _ _
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨x, -, hx⟩
    have hne : initiatorKey (1 : ZMod 6) constTwoH 0 1 1 x 1 1 ≠ (1 : ZMod 6) := by
      clear hx
      revert x
      decide
    exact hne hx

end CslibFrontierTests.Crypto.HMQV
