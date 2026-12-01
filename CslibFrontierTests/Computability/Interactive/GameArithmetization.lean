/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Interactive.GameArithmetization
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for uniform-degree game arithmetization

Non-trivial concrete witness exercising
`CslibFrontier/Computability/Interactive/GameArithmetization.lean`:
* A 2-bit two-player Boolean game (`swapGame`) where move `false` keeps the state `(x 0, x 1)`
  and move `true` swaps `(x 0, x 1) ↦ (x 1, x 0)`, with an explicitly quadratic (`deg = 2` in `m`)
  transition polynomial `t(m, x, y) = (1 - m)^2 · eq(x, y) + m^2 · swapEq(x, y)` over `ZMod p`.
* Checks `valCfg_bool` at horizons `c = 0` and `c = 1` on both winning and losing configurations.
* Exercises `protocol_complete` and `protocol_sound` over `ZMod 31` at horizon `c = 2`, where
  the adaptive soundness bound is `28 / 31 < 1`.
-/

public section

namespace CslibFrontierTests.GameArithmetization

open Cslib Cslib.Interactive
open scoped ENNReal

/-- Equality indicator of two field elements on `{0, 1}`. -/
private def bitEq {F : Type} [CommRing F] (a b : F) : F :=
  a * b + (1 - a) * (1 - b)

private theorem bitEq_bool {F : Type} [CommRing F] (a b : Bool) :
    bitEq (if a then (1 : F) else 0) (if b then 1 else 0) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [bitEq]

private theorem bitEq_deg_left {F : Type} [CommRing F] (b : F) :
    HasUnivariateDegLe 1 (fun a => bitEq a b) :=
  ⟨Polynomial.C (2 * b - 1) * Polynomial.X + Polynomial.C (1 - b),
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      (by simp)),
    fun a => by simp [bitEq]; ring⟩

private theorem bitEq_deg_right {F : Type} [CommRing F] (a : F) :
    HasUnivariateDegLe 1 (fun b => bitEq a b) :=
  ⟨Polynomial.C (2 * a - 1) * Polynomial.X + Polynomial.C (1 - a),
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      (by simp)),
    fun b => by simp [bitEq]; ring⟩

/-- A 2-bit game where `false` stays put and `true` swaps the two bits, with a genuinely
degree-`2` transition polynomial in `m`. -/
def swapGame (F : Type) [Field F] : GameArithmetization F 2 where
  hs := by omega
  nextCfg m x i := if m then x ⟨1 - i.val, by omega⟩ else x i
  tPoly m x y :=
    (1 - m) * (1 - m) * (bitEq (x 0) (y 0) * bitEq (x 1) (y 1)) +
    m * m * (bitEq (x 1) (y 0) * bitEq (x 0) (y 1))
  tPoly_bool m x y := by
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one, zero_mul, add_zero, bitEq_bool]
      by_cases h : y = x
      · subst h; simp
      · have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
          by_contra hall
          push Not at hall
          apply h
          funext i
          fin_cases i
          · exact hall.1.symm
          · exact hall.2.symm
        rcases hne with h0 | h1
        · simp [h, h0]
        · simp [h, h1]
    · simp only [↓reduceIte, sub_self, zero_mul, one_mul, zero_add, bitEq_bool]
      by_cases h : y = fun i : Fin 2 => x ⟨1 - i.val, by omega⟩
      · subst h; simp
      · have hne : x 1 ≠ y 0 ∨ x 0 ≠ y 1 := by
          by_contra hall
          push Not at hall
          apply h
          funext i
          fin_cases i
          · exact hall.1.symm
          · exact hall.2.symm
        rcases hne with h0 | h1
        · simp [h, h0]
        · simp [h, h1]
  tPoly_deg_m x y := by
    let c₀ := bitEq (x 0) (y 0) * bitEq (x 1) (y 1)
    let c₁ := bitEq (x 1) (y 0) * bitEq (x 0) (y 1)
    refine ⟨Polynomial.C (c₀ + c₁) * Polynomial.X ^ 2 -
        Polynomial.C (2 * c₀) * Polynomial.X + Polynomial.C c₀, ?_, fun m => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
    · simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, c₀, c₁]
      ring
  tPoly_deg_x m x y i := by
    fin_cases i
    · refine HasUnivariateDegLe.add ?_ ?_
      · exact ((HasUnivariateDegLe.const 0 ((1 - m) * (1 - m))).mul
          (HasUnivariateDegLe.mul (by simpa using bitEq_deg_left (y 0))
            (HasUnivariateDegLe.const 0 (bitEq (x 1) (y 1))))).mono (by omega)
      · exact ((HasUnivariateDegLe.const 0 (m * m)).mul
          ((HasUnivariateDegLe.const 0 (bitEq (x 1) (y 0))).mul
            (by simpa using bitEq_deg_left (y 1)))).mono (by omega)
    · refine HasUnivariateDegLe.add ?_ ?_
      · exact ((HasUnivariateDegLe.const 0 ((1 - m) * (1 - m))).mul
          ((HasUnivariateDegLe.const 0 (bitEq (x 0) (y 0))).mul
            (by simpa using bitEq_deg_left (y 1)))).mono (by omega)
      · exact ((HasUnivariateDegLe.const 0 (m * m)).mul
          (HasUnivariateDegLe.mul (by simpa using bitEq_deg_left (y 0))
            (HasUnivariateDegLe.const 0 (bitEq (x 0) (y 1))))).mono (by omega)
  tPoly_deg_y m x y j := by
    fin_cases j
    · refine HasUnivariateDegLe.add ?_ ?_
      · exact ((HasUnivariateDegLe.const 0 ((1 - m) * (1 - m))).mul
          (HasUnivariateDegLe.mul (by simpa using bitEq_deg_right (x 0))
            (HasUnivariateDegLe.const 0 (bitEq (x 1) (y 1))))).mono (by omega)
      · exact ((HasUnivariateDegLe.const 0 (m * m)).mul
          (HasUnivariateDegLe.mul (by simpa using bitEq_deg_right (x 1))
            (HasUnivariateDegLe.const 0 (bitEq (x 0) (y 1))))).mono (by omega)
    · refine HasUnivariateDegLe.add ?_ ?_
      · exact ((HasUnivariateDegLe.const 0 ((1 - m) * (1 - m))).mul
          ((HasUnivariateDegLe.const 0 (bitEq (x 0) (y 0))).mul
            (by simpa using bitEq_deg_right (x 1)))).mono (by omega)
      · exact ((HasUnivariateDegLe.const 0 (m * m)).mul
          ((HasUnivariateDegLe.const 0 (bitEq (x 1) (y 0))).mul
            (by simpa using bitEq_deg_right (x 0)))).mono (by omega)

private instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- On `(false, true)`, the player loses at `c = 0` (`0`) and wins at `c = 1` (`1`) by keeping the
position so the opponent faces `(false, true)`. -/
example : (swapGame (ZMod 31)).valCfg 1 (fun i => if ![false, true] i then 1 else 0) = 1 := by
  rw [(swapGame (ZMod 31)).valCfg_bool]
  decide

/-- On `(true, true)`, both moves leave the opponent in `(true, true)`, so the active player loses
at `c = 1` (`0`). -/
example : (swapGame (ZMod 31)).valCfg 1 (fun i => if ![true, true] i then 1 else 0) = 0 := by
  rw [(swapGame (ZMod 31)).valCfg_bool]
  decide

/-- Completeness of the horizon-`2` protocol for `swapGame` over `ZMod 31`. -/
example :
    ((swapGame (ZMod 31)).protocol 2).Complete World.plain
      ((swapGame (ZMod 31)).cfgRel 2) Accept 0 :=
  (swapGame (ZMod 31)).protocol_complete 2

/-- Adaptive soundness of the horizon-`2` protocol for `swapGame` over `ZMod 31`: any false claim
is accepted with probability at most `28 / 31 < 1`. -/
example :
    ((swapGame (ZMod 31)).protocol 2).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language ((swapGame (ZMod 31)).cfgRel 2)) Set.univ
      ((28 : ℝ≥0∞) / 31) := by
  have h := (swapGame (ZMod 31)).protocol_sound 2
  have heq : ((2 * (6 * 2 + 2) : ℕ) : ℝ≥0∞) / (Fintype.card (ZMod 31) : ℝ≥0∞) =
      (28 : ℝ≥0∞) / 31 := by
    simp only [ZMod.card]
    norm_num
  exact heq ▸ h

end CslibFrontierTests.GameArithmetization
