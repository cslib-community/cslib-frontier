/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Fixed-width bit-string normalization (`padOrTake`)

Normalizes a bit word `w : List Bool` to exact length `n` by right-padding with `false` or
truncating (`(w ++ List.replicate n false).take n`), together with its basic length/identity lemmas
and polynomial-time computability certificates.

## Main definitions

* `Cslib.BitString.padOrTake`: fixed-width bit-string normalization to exact length `n`.

## Main results

* `Cslib.BitString.length_padOrTake`, `Cslib.BitString.padOrTake_eq_self`,
  `Cslib.BitString.padOrTake_eq_take_append_replicate`: length, identity on `n`-bit words, and
  `take ++ replicate` equivalence.
* `Cslib.BitString.computableInPolyTime_padOrTake_comp`,
  `Cslib.BitString.computableInPolyTime_padOrTake`: polynomial-time computability certificates.
-/

public section

namespace Cslib.BitString

open Turing.MultiTapeTM

/-- Normalize a bit string to exact length `n` by right-padding with `false` or truncating.
On words already of length `n`, this is the identity. -/
@[expose] def padOrTake (n : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate n false).take n

@[simp]
theorem length_padOrTake (n : ℕ) (w : List Bool) : (padOrTake n w).length = n := by
  enc_len [padOrTake, List.length_take]

@[simp]
theorem padOrTake_eq_self {n : ℕ} {w : List Bool} (hw : w.length = n) :
    padOrTake n w = w := by
  subst hw
  simp [padOrTake]

/-- Equivalent `take ++ replicate` characterization of `padOrTake`. -/
theorem padOrTake_eq_take_append_replicate (n : ℕ) (w : List Bool) :
    padOrTake n w = w.take n ++ List.replicate (n - w.length) false := by
  unfold padOrTake
  rw [List.take_append, List.take_replicate, Nat.min_eq_left (Nat.sub_le n w.length)]

/-- Normalizing a computed word to a computed unary length is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_padOrTake_comp
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {w : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => padOrTake (n a) (w a)) encIn encBits :=
  (hw.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hn)).bitsTakeWithInput hn

/-- Normalizing a word to unary length `n` is computable in plain polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_padOrTake :
    ComputableInPolyTime (fun p : ℕ × List Bool => padOrTake p.1 p.2)
      (encProd encUnary encBits) encBits :=
  computableInPolyTime_padOrTake_comp (.fst _ _) (.snd _ _)

end Cslib.BitString
