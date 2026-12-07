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
# Word-level group subtraction over prime-order group families

Provides `PrimeOrderGroupFamily.wordSub`, computing group subtraction `x - y` on encoded words as
`x + (q - 1) • y`, together with its correctness equation on encodings (`wordSub_encode`) and
polynomial-time certificate (`computableInPolyTime_wordSub`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.wordSub`: word-level group subtraction `x + (q - 1) • y`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.wordSub_encode`: compatibility of `wordSub` with `encode`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_wordSub`: polynomial-time certificate.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Word-level group subtraction `x - y = x + (q - 1) • y` over `PrimeOrderGroupFamily`. -/
@[expose] def wordSub (d : F.Desc) (x y : List Bool) : List Bool :=
  F.add (d, x, F.smul (d, F.order d - 1, y))

/-- Word subtraction `wordSub` applied to encoded elements yields `encode (a - b)`. -/
theorem wordSub_encode (d : F.Desc) (a b : F.Carrier d) :
    F.wordSub d (F.encode d a) (F.encode d b) = F.encode d (a - b) := by
  simp only [wordSub, F.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, F.add_encode,
    sub_eq_add_neg]

/-- Word subtraction `wordSub` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_wordSub {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x y : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => F.wordSub (d a) (x a) (y a)) enc encBits := by
  have hsub : ComputableInPolyTime (fun a => F.order (d a) - 1) enc encNat :=
    ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp hd) (.const 1)
  unfold wordSub
  fun_prop

end Cslib.Crypto.PrimeOrderGroupFamily
