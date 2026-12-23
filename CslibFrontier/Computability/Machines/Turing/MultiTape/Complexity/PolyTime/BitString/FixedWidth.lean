/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Polynomial-time fixed-width `BitString` operations at runtime widths

Uniform polynomial-time certificates for fixed-width `Cslib.BitString (n a)` operations where the
width `n a` varies at runtime in unary, encoded through `Turing.MultiTapeTM.encBitString`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.encBitString_ofList`: truncate or zero-pad a bit list
  to a runtime unary width.
* `Turing.MultiTapeTM.ComputableInPolyTime.encBitString_add`: coordinatewise XOR (`+`) on
  runtime-width bit strings.
* `Turing.MultiTapeTM.ComputableInPolyTime.encBitString_not`: coordinatewise Boolean negation on
  runtime-width bit strings.
* `Turing.MultiTapeTM.ComputableInPolyTime.encBitString_zero`: the all-`false` bit string at a
  runtime unary width.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Truncating or zero-padding a computed bit list to a runtime unary width `n a` is computable in
polynomial time. -/
theorem encBitString_ofList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (Cslib.BitString.ofList (n a) (w a)))
      enc encBits :=
  (bitsTakeWithInput (bitsAppend hw ((bitsReplicate false).comp hn)) hn).of_enc_eq fun a => by
    simp only [encBits_apply, encBitString_apply, Function.comp_apply,
      Cslib.BitString.ofFn_ofList_eq_take]

/-- Coordinatewise XOR (`+`) of two runtime-width bit strings is computable in polynomial time. -/
theorem encBitString_add {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u v : ∀ a, Cslib.BitString (n a)}
    (hu : ComputableInPolyTime (fun a => encBitString (n a) (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encBitString (n a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (u a + v a)) enc encBits :=
  (bitsZipWithInput Bool.xor hu hv).of_enc_eq fun a => by
    simp only [encBits_apply, encBitString_apply, Cslib.BitString.ofFn_add]

/-- Coordinatewise Boolean negation of a runtime-width bit string is computable in polynomial
time. -/
theorem encBitString_not {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : ∀ a, Cslib.BitString (n a)}
    (hu : ComputableInPolyTime (fun a => encBitString (n a) (u a)) enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (fun i => !(u a i))) enc encBits := by
  refine (bitsMapWithInput (f := fun _ b => !b) hu
    (bool_not.comp (snd enc encBool))).of_enc_eq fun a => ?_
  simp only [encBits_apply, encBitString_apply]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn]
  · intro i hi _
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_map, List.getElem_ofFn]

/-- The all-`false` (`0`) bit string of a runtime unary width is computable in polynomial time. -/
theorem encBitString_zero {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => encBitString (n a) (0 : Cslib.BitString (n a))) enc encBits :=
  ((bitsReplicate false).comp hn).of_enc_eq fun a => by
    change List.ofFn (fun _ : Fin (n a) => false) = List.replicate (n a) false
    exact List.ofFn_const _ _

end Turing.MultiTapeTM.ComputableInPolyTime
