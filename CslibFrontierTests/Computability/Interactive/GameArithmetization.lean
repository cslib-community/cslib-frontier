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
  transition polynomial `t(m, x, y) = (1 - m)^2 · eq(x, y) + m^2 · swapEq(x, y)` over a field `F`.
* Checks `valCfg_bool` at horizon `c = 1` over `ZMod 31` on both winning and losing configurations.
-/

public section

namespace CslibFrontierTests.GameArithmetization

open Cslib Cslib.Interactive

/-- Equality indicator of two field elements on `{0, 1}`. -/
private def bitEq {F : Type} [CommRing F] (a b : F) : F :=
  a * b + (1 - a) * (1 - b)

private theorem bitEq_bool {F : Type} [CommRing F] (a b : Bool) :
    bitEq (if a then (1 : F) else 0) (if b then 1 else 0) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [bitEq]

private theorem bitEq_pair_bool {F : Type} [CommRing F] (g y : Fin 2 → Bool) :
    bitEq (if g 0 then (1 : F) else 0) (if y 0 then 1 else 0) *
      bitEq (if g 1 then 1 else 0) (if y 1 then 1 else 0) =
      if y = g then 1 else 0 := by
  simp only [bitEq_bool]
  by_cases h : y = g
  · subst h; simp
  · have hne : g 0 ≠ y 0 ∨ g 1 ≠ y 1 := by
      by_contra hall
      push Not at hall
      exact h (funext fun i => by fin_cases i <;> simp [hall])
    rcases hne with hne | hne <;> simp [h, hne]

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

private theorem deg2_scale_mul_right {F : Type} [CommSemiring F] {f : F → F} (c d : F)
    (hf : HasUnivariateDegLe 1 f) : HasUnivariateDegLe 2 (fun u => c * (f u * d)) :=
  ((HasUnivariateDegLe.const 0 c).mul (hf.mul (HasUnivariateDegLe.const 0 d))).mono (by omega)

private theorem deg2_scale_mul_left {F : Type} [CommSemiring F] {f : F → F} (c d : F)
    (hf : HasUnivariateDegLe 1 f) : HasUnivariateDegLe 2 (fun u => c * (d * f u)) :=
  ((HasUnivariateDegLe.const 0 c).mul ((HasUnivariateDegLe.const 0 d).mul hf)).mono (by omega)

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
    · simpa [sub_zero, mul_one, zero_mul, add_zero] using bitEq_pair_bool (F := F) x y
    · simpa [sub_self, zero_mul, one_mul, zero_add] using
        bitEq_pair_bool (F := F) (fun i : Fin 2 => x ⟨1 - i.val, by omega⟩) y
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
    · simpa using (deg2_scale_mul_right ((1 - m) * (1 - m)) (bitEq (x 1) (y 1))
        (bitEq_deg_left (y 0))).add
        (deg2_scale_mul_left (m * m) (bitEq (x 1) (y 0)) (bitEq_deg_left (y 1)))
    · simpa using (deg2_scale_mul_left ((1 - m) * (1 - m)) (bitEq (x 0) (y 0))
        (bitEq_deg_left (y 1))).add
        (deg2_scale_mul_right (m * m) (bitEq (x 0) (y 1)) (bitEq_deg_left (y 0)))
  tPoly_deg_y m x y j := by
    fin_cases j
    · simpa using (deg2_scale_mul_right ((1 - m) * (1 - m)) (bitEq (x 1) (y 1))
        (bitEq_deg_right (x 0))).add
        (deg2_scale_mul_right (m * m) (bitEq (x 0) (y 1)) (bitEq_deg_right (x 1)))
    · simpa using (deg2_scale_mul_left ((1 - m) * (1 - m)) (bitEq (x 0) (y 0))
        (bitEq_deg_right (x 1))).add
        (deg2_scale_mul_left (m * m) (bitEq (x 1) (y 0)) (bitEq_deg_right (x 0)))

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

end CslibFrontierTests.GameArithmetization
