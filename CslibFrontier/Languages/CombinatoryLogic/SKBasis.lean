/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.CombinatoryLogic.Defs

/-!
# Eliminating `I` into the `{S, K}` basis

The identity combinator `I` is definable from `S` and `K` as `S ⬝ K ⬝ K`. This module defines the
computable projection `SKI.elimI` replacing every occurrence of `I` with `S ⬝ K ⬝ K` and proves
that it lands in the `I`-free fragment, fixes already `I`-free terms, and simulates `SKI`
reduction.

## Main definitions

* `SKI.isIFree`: Boolean check that an `SKI` term contains no `I`.
* `SKI.elimI`: replaces every `I` in an `SKI` term with `S ⬝ K ⬝ K`.

## Main results

* `SKI.skk_mRed`: `S ⬝ K ⬝ K ⬝ x` reduces to `x`.
* `SKI.isIFree_elimI`: `elimI` always produces an `I`-free term.
* `SKI.elimI_eq_self`: `elimI` is the identity on `I`-free terms.
* `SKI.Red.elimI`: every single `SKI` step is simulated by a nonempty reduction after `elimI`.
* `SKI.MRed.elimI`: multi-step `SKI` reduction is preserved by `elimI`.
-/

public section

namespace Cslib.SKI

/-- Returns `true` iff an `SKI` term contains only `S`, `K`, and application (no `I`). -/
@[expose] def isIFree : SKI → Bool
  | .S => true
  | .K => true
  | .I => false
  | .app x y => x.isIFree && y.isIFree

/-- Eliminate `I` from an `SKI` term by replacing every occurrence with `S ⬝ K ⬝ K`. -/
@[expose] def elimI : SKI → SKI
  | .S => .S
  | .K => .K
  | .I => S ⬝ K ⬝ K
  | .app x y => x.elimI ⬝ y.elimI

/-- The derived identity `S ⬝ K ⬝ K` reduces to its argument. -/
theorem skk_mRed (x : SKI) : (S ⬝ K ⬝ K ⬝ x) ↠ x :=
  (MRed.S K K x).trans (MRed.K x (K ⬝ x))

/-- `elimI` produces a term containing no `I`. -/
@[simp] theorem isIFree_elimI (t : SKI) : t.elimI.isIFree = true := by
  induction t <;> simp_all [elimI, isIFree]

/-- `elimI` leaves `I`-free terms unchanged. -/
theorem elimI_eq_self {t : SKI} (h : t.isIFree = true) : t.elimI = t := by
  induction t with
  | S | K => rfl
  | I => cases h
  | app x y ihx ihy =>
    simp only [isIFree, Bool.and_eq_true] at h
    simp [elimI, ihx h.1, ihy h.2]

/-- Every single `SKI` reduction step is simulated by a nonempty reduction after `elimI`. -/
theorem Red.elimI {t u : SKI} (h : t ⭢ u) : Relation.TransGen Red t.elimI u.elimI := by
  induction h with
  | red_S x y z => exact .single (.red_S x.elimI y.elimI z.elimI)
  | red_K x y => exact .single (.red_K x.elimI y.elimI)
  | red_I x => exact .head (.red_S K K x.elimI) (.single (.red_K x.elimI (K ⬝ x.elimI)))
  | red_head _ _ y _ ih =>
    exact ih.lift (p := Red) (· ⬝ y.elimI) fun _ _ hs => .red_head _ _ y.elimI hs
  | red_tail x _ _ _ ih =>
    exact ih.lift (p := Red) (x.elimI ⬝ ·) fun _ _ hs => .red_tail x.elimI _ _ hs

/-- Multi-step `SKI` reduction is preserved by `elimI`. -/
theorem MRed.elimI {t u : SKI} (h : t ↠ u) : t.elimI ↠ u.elimI :=
  h.lift' (p := Red) SKI.elimI fun _ _ hs => hs.elimI.to_reflTransGen

end Cslib.SKI
