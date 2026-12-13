/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.ZMod.NatCast

/-!
# Word-level group negation and subtraction over prime-order group families

Provides `PrimeOrderGroupFamily.encodeGroupNeg`, computing group negation `-x` on encoded words as
`(q - 1) • x`, and `PrimeOrderGroupFamily.wordSub`, computing group subtraction `x - y` as
`x + encodeGroupNeg y`, together with their correctness equations on encodings
(`encodeGroupNeg_encode`, `wordSub_encode`) and polynomial-time certificates
(`computableInPolyTime_encodeGroupNeg`, `computableInPolyTime_wordSub`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.encodeGroupNeg`: word-level group negation `(q - 1) • x`.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordSub`: word-level group subtraction
  `x + encodeGroupNeg y`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.encodeGroupNeg_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.wordSub_encode`: compatibility of `encodeGroupNeg` and
  `wordSub` with `encode`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeGroupNeg`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_wordSub`: polynomial-time certificates.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Encoded group negation `-x = (q - 1) • x` computed via `F.smul (d, F.order d - 1, z)`. -/
@[expose] def encodeGroupNeg (d : F.Desc) (z : List Bool) : List Bool :=
  F.smul (d, F.order d - 1, z)

/-- Encoded group negation `encodeGroupNeg` applied to an encoded element yields `encode (-x)`. -/
@[simp] theorem encodeGroupNeg_encode (d : F.Desc) (x : F.Carrier d) :
    F.encodeGroupNeg d (F.encode d x) = F.encode d (-x) := by
  simp only [encodeGroupNeg, F.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul]

/-- Encoded group negation `encodeGroupNeg` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encodeGroupNeg {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {z : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun a => F.encodeGroupNeg (d a) (z a)) enc encBits := by
  have hsub : ComputableInPolyTime (fun a => F.order (d a) - 1) enc encNat :=
    ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp hd) (.const 1)
  unfold encodeGroupNeg
  fun_prop

/-- Word-level group subtraction `x - y = x + (q - 1) • y` over `PrimeOrderGroupFamily`. -/
@[expose] def wordSub (d : F.Desc) (x y : List Bool) : List Bool :=
  F.add (d, x, F.encodeGroupNeg d y)

/-- Word subtraction `wordSub` applied to encoded elements yields `encode (a - b)`. -/
@[simp] theorem wordSub_encode (d : F.Desc) (a b : F.Carrier d) :
    F.wordSub d (F.encode d a) (F.encode d b) = F.encode d (a - b) := by
  simp only [wordSub, encodeGroupNeg_encode, F.add_encode, sub_eq_add_neg]

/-- Word subtraction `wordSub` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_wordSub {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x y : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => F.wordSub (d a) (x a) (y a)) enc encBits := by
  unfold wordSub
  fun_prop

end Cslib.Crypto.PrimeOrderGroupFamily
