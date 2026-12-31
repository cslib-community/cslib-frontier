/-
Copyright (c) 2026 Edward Lockhart, Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Data.Nat.Primrec
import CslibFrontier.Tactic.PolyTime

/-!
# Encoding-Level `Computable → IsComputable` and `REPred → IsRE` Bridges

Shows that any function `f : α → β` whose action on arbitrary bitstring encodings `encA, encB`
is realized by a Mathlib-`Computable` function `g : List Bool → List Bool` is multi-tape
Turing-machine `IsComputable`, and any set `L : Set α` whose membership on an arbitrary bitstring
encoding `enc` is realized by a Mathlib-`REPred` predicate `P : List Bool → Prop` is multi-tape
Turing-machine `IsRE`.

## Main definitions

* `Turing.MultiTapeTM.bitsToNat`, `Turing.MultiTapeTM.natToBits`: bijective/surjective conversion
  between arbitrary bitstrings and natural numbers via a trailing sentinel `true` bit.

## Main results

* `Turing.MultiTapeTM.natToBits_bitsToNat`: `natToBits (bitsToNat w) = w`.
* `Turing.MultiTapeTM.computableInPolyTime_bitsToNat`,
  `Turing.MultiTapeTM.computableInPolyTime_natToBits`: polynomial-time computability of `bitsToNat`
  and `natToBits` between `encBits` and `encNat`.
* `Turing.MultiTapeTM.isComputable_of_computable_enc`: lifts `Computable g` on
  `List Bool → List Bool` with `g (encA a) = encB (f a)` to `IsComputable f encA encB`.
* `Turing.MultiTapeTM.isRE_of_rePred_enc`: lifts `REPred P` on `List Bool` with
  `a ∈ L ↔ P (enc a)` to `IsRE L enc`.
* `Turing.MultiTapeTM.isRE_bits_iff_rePred`: on `List Bool` under `encBits`, `IsRE L encBits`
  is equivalent to Mathlib's `REPred (· ∈ L)`.
-/

public section

namespace Turing.MultiTapeTM

/-- Encode a bitstring `w` as a natural number by appending a trailing sentinel `true` bit and
reading in binary (`ofBits (w ++ [true])`). -/
@[expose] def bitsToNat (w : List Bool) : ℕ :=
  ofBits (w ++ [true])

/-- Surjective map from natural numbers to arbitrary bitstrings obtained by dropping the trailing
most-significant bit of `n.bits`. -/
@[expose] def natToBits (n : ℕ) : List Bool :=
  n.bits.dropLast

/-- `natToBits` is a left inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat (w : List Bool) : natToBits (bitsToNat w) = w := by
  simp [natToBits, bitsToNat]

private lemma primrec_bitsToNat : Primrec bitsToNat :=
  Primrec.list_foldr_nat_bit.comp (Primrec.list_append.comp Primrec.id (Primrec.const [true]))

private lemma primrec_natToBits : Primrec natToBits :=
  ((Primrec.list_reverse.comp (Primrec.list_tail.comp Primrec.list_reverse)).comp
    Turing.PartrecToTM2.primrec_bits).of_eq fun n ↦ by
    simp [natToBits, List.tail_reverse]

/-- `bitsToNat` is computable in polynomial time from `encBits` to `encNat`. -/
theorem computableInPolyTime_bitsToNat : ComputableInPolyTime bitsToNat encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp (by polytime)

/-- `natToBits` is computable in polynomial time from `encNat` to `encBits`. -/
theorem computableInPolyTime_natToBits : ComputableInPolyTime natToBits encNat encBits :=
  (by polytime : ComputableInPolyTime (fun n : ℕ ↦ n.bits.reverse.tail.reverse)
    encNat encBits).of_enc_eq fun n ↦ by simp [natToBits, List.tail_reverse]

/-- Any function `f : α → β` whose encoded bitstring action is implemented by a Mathlib-`Computable`
function `g : List Bool → List Bool` is multi-tape Turing-machine `IsComputable`. -/
theorem isComputable_of_computable_enc {α β : Type} {f : α → β}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (g : List Bool → List Bool) (hg : Computable g) (hfg : ∀ a, g (encA a) = encB (f a)) :
    IsComputable f encA encB := by
  let h : ℕ → ℕ := fun n ↦ bitsToNat (g (natToBits n))
  have hh : Computable h := (primrec_bitsToNat.to_comp.comp hg).comp primrec_natToBits.to_comp
  have hEncNat : ((Encodable.encode' ℕ).trans encNat) = encNat := by ext n; rfl
  have hh_tm : IsComputable h encNat encNat := by
    simpa [hEncNat] using hh.isComputable
  obtain ⟨k, State, hfin, tm, htm⟩ :=
    isComputable_iff.mp
      (computableInPolyTime_natToBits.isComputable.comp
        (hh_tm.comp computableInPolyTime_bitsToNat.isComputable))
  exact isComputable_iff.mpr ⟨k, State, hfin, tm, fun a ↦ by
    simpa [Function.comp_def, h, natToBits_bitsToNat, encBits_apply, hfg a] using htm (encA a)⟩

/-- Any set `L : Set α` whose membership on an arbitrary bitstring encoding `enc` is realized by
a Mathlib-`REPred` predicate `P : List Bool → Prop` is multi-tape Turing-machine `IsRE`. -/
theorem isRE_of_rePred_enc {α : Type*} {L : Set α} {enc : α ↪ List Bool}
    (P : List Bool → Prop) (hP : REPred P) (hLP : ∀ a, a ∈ L ↔ P (enc a)) :
    IsRE L enc := by
  have hQ : REPred fun n : ℕ => P (natToBits n) := hP.comp primrec_natToBits.to_comp
  have hEncNat : ((Encodable.encode' ℕ).trans encNat) = encNat := by ext n; rfl
  have hbits : ComputableInPolyTime bitsToNat encBits ((Encodable.encode' ℕ).trans encNat) := by
    simpa [hEncNat] using computableInPolyTime_bitsToNat
  obtain ⟨k, State, hfin, tm, htm⟩ := hQ.isRE_comp hbits
  exact ⟨k, State, hfin, tm, fun a => by
    simpa [natToBits_bitsToNat, hLP a] using htm (enc a)⟩

/-- On bitstrings under `encBits`, native recursive enumerability `IsRE` is equivalent to
Mathlib's `REPred`. -/
theorem isRE_bits_iff_rePred {L : Set (List Bool)} :
    IsRE L encBits ↔ REPred (· ∈ L) :=
  ⟨IsRE.rePred_bits, fun h => isRE_of_rePred_enc (· ∈ L) h fun _ => Iff.rfl⟩

end Turing.MultiTapeTM
