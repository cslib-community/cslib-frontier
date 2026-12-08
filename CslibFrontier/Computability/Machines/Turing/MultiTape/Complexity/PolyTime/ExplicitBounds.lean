/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt

/-!
# Explicit polynomial time and space bounds

This module extracts uniform `ComputableInTimeAndSpace` bounds of the form
`c * ((encIn a).length + 1) ^ d` from `ComputableInPolyTime` witnesses, provides an explicit
`1`-step `0`-space realization of `Bool.not` (`computableInTimeAndSpace_boolNot`), and packages
small natural-number envelope inequalities and 2D prefix suprema (`mono2D`) for combining
polynomial step schedules.

## Main definitions

* `Cslib.mono2D`: two-dimensional monotone prefix-supremum envelope.

## Main results

* `Turing.MultiTapeTM.computableInPolyTime_exists_timeAndSpace`: extract uniform
  `ComputableInTimeAndSpace` bounds from `ComputableInPolyTime`.
* `Turing.MultiTapeTM.computableInTimeAndSpace_boolNot`: `1`-step, `0`-space realization of
  `Bool.not`.
* `Cslib.mul_pow_le_scale`, `Cslib.mul_pow_le_lin`: lift scaled/linear bounds into homogeneous
  degree-`D` polynomial envelopes.
* `Cslib.le_mono2D`, `Cslib.mono2D_mono`: pointwise bound and monotonicity for `mono2D`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

/-- Unwrap a `ComputableInPolyTime` witness into a uniform `ComputableInTimeAndSpace` witness
with explicit polynomial constants `(c, d)` in `((encIn a).length + 1)`. -/
theorem computableInPolyTime_exists_timeAndSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (h : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((encIn a).length + 1) ^ d)
      (fun a => c * ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, hcomp⟩ := h.exists_bounds
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨max ct cs, max dt ds, hcomp.mono ?_ ?_⟩
  · intro a
    calc
      t ((encIn a).length) ≤ ct * ((encIn a).length + 1) ^ dt := hct _
      _ ≤ max ct cs * ((encIn a).length + 1) ^ max dt ds :=
        Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · intro a
    calc
      s ((encIn a).length) ≤ cs * ((encIn a).length + 1) ^ ds := hcs _
      _ ≤ max ct cs * ((encIn a).length + 1) ^ max dt ds :=
        Nat.mul_le_mul (le_max_right _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

private def boolNotTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some (!(sym.getD false)), state := none }

/-- Deterministic `1`-step, `0`-space realization of `Bool.not`. -/
theorem computableInTimeAndSpace_boolNot :
    ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, boolNotTM, fun b => ?_⟩
  have hsym : (boolNotTM.initCfg (encBool b)).inputSymbol = some b := by
    rw [Turing.Cfg.inputSymbol_eq_inputAt]
    cases b <;> rfl
  have h1 : boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1 =
      { boolNotTM.initCfg (encBool b) with state := none, output := encBool (!b) } := by
    change boolNotTM.step (boolNotTM.initCfg (encBool b)) = _
    rw [MultiTapeTM.step_of_state
      (show (boolNotTM.initCfg (encBool b)).state = some () from rfl), hsym]
    simp only [boolNotTM, MultiTapeTM.tr_ofTr]
    cases b <;> refine Turing.Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
      (by simp [Turing.Action.apply, encBool_apply])
  have hhalt : (boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1).Halted := by rw [h1]
  exact ⟨⟨1, hhalt, by rw [h1]⟩, MultiTapeTM.runsInTime_iff_halted.mpr hhalt, by simp⟩

end Turing.MultiTapeTM

namespace Cslib

/-- Lift a scaled power bound `x ≤ K * B ^ e` into a homogeneous degree-`D` bound
`c * x ^ d ≤ c * K ^ d * B ^ D` whenever `1 ≤ B` and `e * d ≤ D`. -/
theorem mul_pow_le_scale {B e D d x K c : ℕ} (hB : 1 ≤ B) (heD : e * d ≤ D)
    (hx : x ≤ K * B ^ e) : c * x ^ d ≤ c * K ^ d * B ^ D := by
  calc c * x ^ d ≤ c * (K * B ^ e) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hx d)
    _ = c * K ^ d * B ^ (e * d) := by rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]
    _ ≤ c * K ^ d * B ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB heD)

/-- Lift a linear bound `x ≤ K * B` into a homogeneous degree-`D` bound
`c * x ^ d ≤ c * K ^ d * B ^ D` whenever `1 ≤ B` and `d ≤ D`. -/
theorem mul_pow_le_lin {B D d x K c : ℕ} (hB : 1 ≤ B) (hd : d ≤ D)
    (hx : x ≤ K * B) : c * x ^ d ≤ c * K ^ d * B ^ D :=
  mul_pow_le_scale (e := 1) hB (by simpa using hd) (by simpa using hx)

/-- Two-dimensional monotone envelope of `f` in `(l₁, l₂)` via prefix supremum, keeping explicit
bounding schedules monotone. -/
@[expose] def mono2D (f : ℕ → ℕ → ℕ) (l₁ l₂ : ℕ) : ℕ :=
  (Finset.range (l₁ + 1)).sup fun i => (Finset.range (l₂ + 1)).sup fun j => f i j

/-- `f l₁ l₂` is bounded by `mono2D f l₁ l₂`. -/
theorem le_mono2D (f : ℕ → ℕ → ℕ) (l₁ l₂ : ℕ) : f l₁ l₂ ≤ mono2D f l₁ l₂ := by
  refine le_trans ?_ (Finset.le_sup (f := fun i => (Finset.range (l₂ + 1)).sup fun j => f i j)
    (Finset.mem_range.mpr (Nat.lt_succ_self l₁)))
  exact Finset.le_sup (f := fun j => f l₁ j) (Finset.mem_range.mpr (Nat.lt_succ_self l₂))

/-- `mono2D f` is monotone in both arguments. -/
theorem mono2D_mono (f : ℕ → ℕ → ℕ) {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    mono2D f a₁ a₂ ≤ mono2D f b₁ b₂ := by
  refine Finset.sup_le fun i hi => ?_
  have hi' : i ∈ Finset.range (b₁ + 1) :=
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ h₁))
  refine le_trans (Finset.sup_le fun j hj => Finset.le_sup (f := fun k => f i k)
    (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ h₂)))) ?_
  exact Finset.le_sup (f := fun i => (Finset.range (b₂ + 1)).sup fun j => f i j) hi'

end Cslib
