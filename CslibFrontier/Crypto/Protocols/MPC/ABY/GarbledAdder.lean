/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions
public import CslibFrontier.Foundations.Data.BitString.RippleCarry

/-!
# ABY arithmetic–Yao algebraic conversions (`A2Y`, `A2B`, `Y2A`)

Formalizes the algebraic arithmetic–Yao share conversions built on the verified `k`-bit
Kolesnikov–Schneider ripple-carry adder `rippleAdd` (the interactive garbled-circuit `A2Y`, `A2B`,
and `Y2A` protocols over `CslibFrontier.Crypto.Protocols.MPC.Yao` and
`CslibFrontier.Crypto.Protocols.MPC.Yao.ShareOutput` are in
`CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledConversions`):

1. **Algebraic Arithmetic-to-Yao (`a2y`, Section IV-C, p. 7):** given arithmetic shares
   `a : AShare k` and fresh garbler material `g : YGarblerShare k L`, evaluates `rippleAdd` on the
   bit decompositions `(BitString.equivZModPow2 k).symm a.share0` and
   `(BitString.equivZModPow2 k).symm a.share1` to form a valid `YShare k L` encoding
   `(BitString.equivZModPow2 k).symm a.secret` (`a2y_correct`).
2. **Algebraic Arithmetic-to-Boolean (`a2b = y2b ∘ a2y`, Section IV-D, p. 7):** extracts Boolean
   shares encoding `(BitString.equivZModPow2 k).symm a.secret` (`a2b_correct`).
3. **Algebraic sign-flipped garbled-adder `Y2A` (`y2a`, Section IV-F, p. 8):** given a Yao share
   `y : YShare k L` and mask `r : ZMod (2 ^ k)`, outputs `AShare k` with `P₀`'s share `-r` and
   `P₁`'s share
   `BitString.equivZModPow2 k (rippleAdd y.secret ((BitString.equivZModPow2 k).symm r))`
   (`y2a_correct`). Compared to the subtraction circuit `(r, x - r)` described in
   [DemmlerSchneiderZohner2015] Section IV-F (p. 8), negating `P₀`'s share reuses `rippleAdd`
   directly. (ABY's preferred OT-hybrid `Y2A = B2A ∘ Y2B` protocol is in
   `CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions`, and garbled-circuit `Y2A` over `MPC.Yao`
   is in `CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledConversions`.)

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.a2y`, `Cslib.Crypto.Protocols.MPC.ABY.a2b`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2a`: algebraic arithmetic–Yao conversions using `rippleAdd`.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.a2y_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2b_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2a_correct`: algebraic correctness of `a2y`, `a2b`, and `y2a`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D, and
  IV-F (pp. 7–8).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.BitString

/-! ### Algebraic Arithmetic–Yao Conversions (`a2y`, `a2b`, `y2a`) -/

/-- Algebraic ABY `A2Y` conversion ([DemmlerSchneiderZohner2015], Section IV-C, p. 7): evaluates
`rippleAdd` on the bit decompositions of `a.share0` and `a.share1` and assigns wire labels under
fresh garbler material `g`. -/
@[expose] def a2y {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active :=
    let sumBits :=
      rippleAdd ((BitString.equivZModPow2 k).symm a.share0)
        ((BitString.equivZModPow2 k).symm a.share1)
    fun j => g.label j (sumBits j)

/-- **ABY `A2Y` Algebraic Correctness**: `a2y a g` is a valid `YShare k L` encoding
`(BitString.equivZModPow2 k).symm a.secret`. -/
theorem a2y_correct {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) :
    (a2y a g).Valid ((BitString.equivZModPow2 k).symm a.secret) := by
  intro j
  simp only [a2y, AShare.secret, rippleAdd_equivZModPow2_symm]

/-- Algebraic ABY `A2B` conversion ([DemmlerSchneiderZohner2015], Section IV-D, p. 7):
`a2b a g = y2b (a2y a g)`. -/
@[expose] def a2b {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) : BShare k :=
  y2b (a2y a g)

/-- **ABY `A2B` Algebraic Correctness**: `(a2b a g).secret = (BitString.equivZModPow2 k).symm
a.secret`. -/
theorem a2b_correct {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) :
    (a2b a g).secret = (BitString.equivZModPow2 k).symm a.secret :=
  y2b_correct (a2y_correct a g)

/-- Algebraic sign-flipped garbled-adder `Y2A` conversion ([DemmlerSchneiderZohner2015],
Section IV-F, p. 8, using `(-r, x + r)` to reuse `rippleAdd` directly): `P₀` outputs `-r` and `P₁`
outputs `BitString.equivZModPow2 k (rippleAdd y.secret ((BitString.equivZModPow2 k).symm r))`. -/
@[expose] def y2a (k : ℕ) {L : Type} (y : YShare k L) (r : ZMod (2 ^ k)) : AShare k where
  share0 := -r
  share1 := BitString.equivZModPow2 k (rippleAdd y.secret ((BitString.equivZModPow2 k).symm r))

/-- **ABY `Y2A` Algebraic Correctness**: on any valid `YShare k L` encoding `x`,
`(y2a k y r).secret = BitString.equivZModPow2 k x`. -/
theorem y2a_correct (k : ℕ) {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) (r : ZMod (2 ^ k)) :
    (y2a k y r).secret = BitString.equivZModPow2 k x := by
  simp only [AShare.secret, y2a, y.secret_of_valid hv, equivZModPow2_rippleAdd,
    Equiv.apply_symm_apply, add_comm _ r, neg_add_cancel_left]

end Cslib.Crypto.Protocols.MPC.ABY
