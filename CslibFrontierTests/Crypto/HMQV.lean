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
# Tests for HMQV Key Exchange

Executable `decide` checks and exact `PMF` uniformity instantiations over `ZMod 7` and `ZMod 11`
for `Cslib.Crypto.Protocols.HMQV`, exercising initiator/responder agreement, DH collapse at
`d = e = 0`, ephemeral (`7⁻¹`) and static-fallback (`11⁻¹`) uniformity, zero-point cancellation
`Y = -(e • B)`, `d = 0` static-key dropout, identity-blind reflection, and composite-modulus
`ZMod 6` non-uniformity.
-/

public section

namespace CslibFrontierTests.Crypto.HMQV

open Cslib.Crypto.Protocols.HMQV
open Cslib.Probability
open scoped ENNReal

/-- Primes `7` and `11` for finite-field tests. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Identity-tagged algebraic dual-challenge map over `ZMod q` (`id : Fin 2`). -/
@[expose] def toyH {q : ℕ} (P : ZMod q) (pid : Fin 2) : ZMod q :=
  P + (pid.val + 1 : ZMod q)

/-- Identity-blind challenge map over `ZMod 7`. -/
@[expose] def blindH7 (P : ZMod 7) (_ : Fin 2) : ZMod 7 :=
  P + 2

/-- Constant-zero challenge map over `ZMod 7`. -/
@[expose] def zeroH7 (_ : ZMod 7) (_ : Fin 2) : ZMod 7 := 0

/-- Cancellation challenge map over `ZMod q` mapping every point to `2`. -/
@[expose] def constTwoH {q : ℕ} (_ : ZMod q) (_ : Fin 2) : ZMod q := 2

/-- Malicious `Y` cancelling `2 • B` for `B = 5 • 3` over `ZMod 7`. -/
@[expose] def malY7 : ZMod 7 := -(2 • ((5 : ZMod 7) • (3 : ZMod 7)))

/-! ### 1. Exact key agreement and DH collapse (`decide`) -/

theorem agreement_and_shared_zmod7 :
    initiatorKey (3 : ZMod 7) toyH 0 1 2 3 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) =
        responderKey (3 : ZMod 7) toyH 0 1 5 6 ((2 : ZMod 7) • 3) ((3 : ZMod 7) • 3) ∧
      initiatorKey (3 : ZMod 7) toyH 0 1 2 3 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) =
        sharedKey (3 : ZMod 7) toyH 0 1 2 3 5 6 ∧
      sharedKey (3 : ZMod 7) toyH 0 1 2 3 5 6 = (1 : ZMod 7) := by
  decide

theorem agreement_via_lemma_zmod11 (a x b y : ZMod 11) :
    initiatorKey (2 : ZMod 11) toyH 0 1 a x (b • (2 : ZMod 11)) (y • (2 : ZMod 11)) =
        responderKey (2 : ZMod 11) toyH 0 1 b y (a • (2 : ZMod 11)) (x • (2 : ZMod 11)) ∧
      responderKey (2 : ZMod 11) toyH 0 1 b y (a • (2 : ZMod 11)) (x • (2 : ZMod 11)) =
        sharedKey (2 : ZMod 11) toyH 0 1 a x b y :=
  ⟨initiatorKey_eq_responderKey 2 toyH 0 1 a x b y,
    responderKey_eq_sharedKey 2 toyH 0 1 a x b y⟩

theorem agreement_concrete_zmod11 :
    initiatorKey (2 : ZMod 11) toyH 0 1 3 5 ((4 : ZMod 11) • 2) ((7 : ZMod 11) • 2) =
      responderKey (2 : ZMod 11) toyH 0 1 4 7 ((3 : ZMod 11) • 2) ((5 : ZMod 11) • 2) := by
  decide

theorem dh_collapse_zmod7 :
    sharedKey (3 : ZMod 7) zeroH7 0 1 2 4 5 6 = ((4 * 6 : ZMod 7) • (3 : ZMod 7)) ∧
      ((4 * 6 : ZMod 7) • (3 : ZMod 7)) = (2 : ZMod 7) := by
  refine ⟨sharedKey_dh_collapse 3 zeroH7 0 1 2 4 5 6 rfl rfl, by decide⟩

/-! ### 2. Exact `PMF` ephemeral and static uniformity (`ZMod 7` and `ZMod 11`) -/

theorem ephemeral_uniform_zmod7 (k : ZMod 7) :
    ((PMF.uniformOfFintype (ZMod 7)).map
        (fixedChalKey 4 2 (((6 : ZMod 7) • (3 : ZMod 7)) +
          toyH ((6 : ZMod 7) • (3 : ZMod 7)) 0 • ((5 : ZMod 7) • (3 : ZMod 7)))))
        k = (7 : ℝ≥0∞)⁻¹ := by
  have hpeer : ((6 : ZMod 7) • (3 : ZMod 7)) +
      toyH ((6 : ZMod 7) • (3 : ZMod 7)) 0 • ((5 : ZMod 7) • (3 : ZMod 7)) ≠ 0 := by decide
  rw [map_fixedChalKey_ephemeral_uniform (ZMod.card 7) 4 2 _ hpeer,
    PMF.uniformOfFintype_apply, ZMod.card]
  norm_num

theorem static_uniform_zmod11 (k : ZMod 11) :
    ((PMF.uniformOfFintype (ZMod 11)).map
        (fun a => initiatorKey (2 : ZMod 11) toyH 0 1 a 5
          ((4 : ZMod 11) • (2 : ZMod 11)) ((7 : ZMod 11) • (2 : ZMod 11)))) k = (11 : ℝ≥0∞)⁻¹ := by
  have hd : toyH ((5 : ZMod 11) • (2 : ZMod 11)) 1 ≠ 0 := by decide
  have hpeer : ((7 : ZMod 11) • (2 : ZMod 11)) +
      toyH ((7 : ZMod 11) • (2 : ZMod 11)) 0 • ((4 : ZMod 11) • (2 : ZMod 11)) ≠ 0 := by decide
  rw [map_initiatorKey_static_uniform (ZMod.card 11) (2 : ZMod 11) toyH 0 1 5 _ _ hd hpeer,
    PMF.uniformOfFintype_apply, ZMod.card]
  norm_num

/-! ### 3. Negative boundary witnesses (`decide` + `ZMod 6` non-uniformity) -/

theorem neg_cancellation_zmod7 (a x : ZMod 7) :
    initiatorKey (3 : ZMod 7) constTwoH 0 1 2 4 ((5 : ZMod 7) • 3) malY7 = 0 ∧
      initiatorKey (3 : ZMod 7) constTwoH 0 1 a x ((5 : ZMod 7) • 3) malY7 = 0 := by
  have hCancel : malY7 + constTwoH malY7 0 • ((5 : ZMod 7) • (3 : ZMod 7)) = 0 := by decide
  exact ⟨by decide, initiatorKey_eq_zero_of_cancel 3 constTwoH 0 1 a x _ malY7 hCancel⟩

theorem neg_chal_zero_drops_static_zmod7 (a₁ a₂ : ZMod 7) :
    initiatorKey (3 : ZMod 7) zeroH7 0 1 2 4 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) =
        initiatorKey (3 : ZMod 7) zeroH7 0 1 6 4 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) ∧
      initiatorKey (3 : ZMod 7) zeroH7 0 1 a₁ 4 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) =
        initiatorKey (3 : ZMod 7) zeroH7 0 1 a₂ 4 ((5 : ZMod 7) • 3) ((6 : ZMod 7) • 3) :=
  ⟨by decide, initiatorKey_indep_static_of_chal_zero 3 zeroH7 0 1 a₁ a₂ 4 _ _ rfl⟩

theorem neg_reflection_blindH_zmod7 (a x : ZMod 7) :
    initiatorKey (3 : ZMod 7) blindH7 0 1 2 4 ((2 : ZMod 7) • 3) ((4 : ZMod 7) • 3) =
        ((effExp (3 : ZMod 7) blindH7 1 2 4) ^ 2) • (3 : ZMod 7) ∧
      responderKey (3 : ZMod 7) blindH7 0 1 a x (a • 3) (x • 3) =
        ((effExp (3 : ZMod 7) blindH7 1 a x) ^ 2) • (3 : ZMod 7) :=
  ⟨by decide, (reflection_eq_sq 3 blindH7 0 1 a x fun _ _ _ => rfl).right⟩

theorem neg_composite_zmod6_nonuniform :
    ((PMF.uniformOfFintype (ZMod 6)).map (fixedChalKey 2 0 (2 : ZMod 6))) 1 = 0 ∧
      (PMF.uniformOfFintype (ZMod 6)).map
          (fun a => initiatorKey (1 : ZMod 6) constTwoH 0 1 a 1 1 1) =
        PMF.pure (3 : ZMod 6) := by
  refine ⟨?_, ?_⟩
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨x, hmem, hx⟩
    clear hmem
    have hne : fixedChalKey 2 0 (2 : ZMod 6) x ≠ (1 : ZMod 6) := by
      clear hx
      revert x
      decide
    exact hne hx
  · have hconst :
        (fun a : ZMod 6 => initiatorKey (1 : ZMod 6) constTwoH 0 1 a 1 1 1) =
          fun _ => (3 : ZMod 6) := by
      funext a
      revert a
      decide
    rw [hconst]
    exact PMF.map_const _ _

end CslibFrontierTests.Crypto.HMQV
