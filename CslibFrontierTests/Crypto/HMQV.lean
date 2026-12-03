/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.HMQV
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for HMQV Raw Diffie–Hellman Key Derivation

Concrete `decide` checks and exact `PMF` boundary witnesses over `ZMod 7` and `ZMod 6` for
`Cslib.Crypto.Protocols.HMQV`: initiator/responder agreement (`sharedKey`), zero-point cancellation
`Y = -(e • B)`, identity-blind reflection, ephemeral collapse to `PMF.pure 0` under adversarial
`H`, and composite-modulus `ZMod 6` non-uniformity for actual `initiatorKey`.
-/

public section

namespace CslibFrontierTests.Crypto.HMQV

open Cslib.Crypto.Protocols.HMQV
open Cslib.Probability

/-- Identity-tagged algebraic dual-challenge map over `ZMod q` (`id : Fin 2`). -/
@[expose] def toyH {q : ℕ} (P : ZMod q) (pid : Fin 2) : ZMod q :=
  P + (pid.val + 1 : ZMod q)

/-- Identity-blind challenge map over `ZMod 7`. -/
@[expose] def blindH7 (P : ZMod 7) (_ : Fin 2) : ZMod 7 :=
  P + 2

/-- Constant challenge map returning `2` over `ZMod q`. -/
@[expose] def constTwoH {q : ℕ} (_ : ZMod q) (_ : Fin 2) : ZMod q := 2

/-- Challenge map returning `-P` over `ZMod q`, cancelling `x` when `a = 1`. -/
@[expose] def negIdH {q : ℕ} (P : ZMod q) (_ : Fin 2) : ZMod q := -P

/-- Malicious `Y` cancelling `2 • B` for `B = 5 • 3` over `ZMod 7`. -/
@[expose] def malY7 : ZMod 7 := -(2 • ((5 : ZMod 7) • (3 : ZMod 7)))

/-- Concrete `ZMod 7` initiator/responder agreement and `sharedKey` check (`decide`). -/
theorem agreement_and_shared_zmod7 :
    initiatorKey (3 : ZMod 7) toyH 0 1 2 3 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) =
        responderKey (3 : ZMod 7) toyH 0 1 5 6 ((2 : ZMod 7) • 3) ((3 : ZMod 7) • 3) ∧
      initiatorKey (3 : ZMod 7) toyH 0 1 2 3 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) =
        sharedKey (3 : ZMod 7) toyH 0 1 2 3 5 6 ∧
      sharedKey (3 : ZMod 7) toyH 0 1 2 3 5 6 = (1 : ZMod 7) := by
  decide

/-- Concrete `ZMod 7` witnesses for zero-point cancellation and identity-blind reflection. -/
theorem neg_cancellation_and_reflection_zmod7 :
    initiatorKey (3 : ZMod 7) constTwoH 0 1 2 4 ((5 : ZMod 7) • 3) malY7 = 0 ∧
      initiatorKey (3 : ZMod 7) blindH7 0 1 2 4 ((2 : ZMod 7) • 3) ((4 : ZMod 7) • 3) =
        ((effExp (3 : ZMod 7) blindH7 1 2 4) ^ 2) • (3 : ZMod 7) ∧
      responderKey (3 : ZMod 7) blindH7 0 1 2 4 ((2 : ZMod 7) • 3) ((4 : ZMod 7) • 3) =
        ((effExp (3 : ZMod 7) blindH7 1 2 4) ^ 2) • (3 : ZMod 7) := by
  decide

/-- Concrete `ZMod 7` witness that uniform ephemeral `x` collapses actual `initiatorKey` to
`PMF.pure 0` when `a = 1` and `H (x • 1) idB = -x`. -/
theorem neg_ephemeral_collapse_zmod7 :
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
theorem neg_composite_zmod6_nonuniform :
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
