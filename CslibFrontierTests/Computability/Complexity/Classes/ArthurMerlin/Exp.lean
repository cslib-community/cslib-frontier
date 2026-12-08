/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp

/-!
# Tests for time-bounded and exponential Merlin–Arthur classes (`MATIME` and `MAEXP`)

Concrete membership, padding, and boundary witnesses for
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp`:

* Non-vacuous `MAEXP` membership witnesses for `∅` and `Set.univ` via `EXP_subset_MAEXP` and
  `MA_subset_MAEXP`.
* Concrete positive and negative validation witnesses for `ArthurMerlin.expPadWord`,
  `ArthurMerlin.expPadDec`, `ArthurMerlin.length_expPadWord`, and `ArthurMerlin.isValidExpPad`.
* Instantiation of `EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA` and `PSPACE_subset_MAEXP`.
-/

namespace Cslib.Tests.ArthurMerlinExp

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- The empty language lies in `MAEXP encBits` via `P ⊆ EXP ⊆ MAEXP`. -/
example : (∅ : Set (List Bool)) ∈ MAEXP encBits :=
  EXP_subset_MAEXP (P_subset_EXP empty_mem_P)

/-- `Set.univ` lies in `MAEXP encBits` via `P ⊆ EXP ⊆ MAEXP`. -/
example : (Set.univ : Set (List Bool)) ∈ MAEXP encBits :=
  EXP_subset_MAEXP (P_subset_EXP univ_mem_P)

/-- `MA_subset_MAEXP` lifts `∅ ∈ MA encBits` into `MAEXP encBits`. -/
example : (∅ : Set (List Bool)) ∈ MAEXP encBits :=
  MA_subset_MAEXP (BPP_subset_MA (P_subset_BPP empty_mem_P))

/-- `PSPACE_subset_MAEXP` lifts `Set.univ ∈ PSPACE encBits` into `MAEXP encBits`. -/
example : (Set.univ : Set (List Bool)) ∈ MAEXP encBits :=
  PSPACE_subset_MAEXP (P_subset_PSPACE univ_mem_P)

/-- Concrete positive padding witness: `expPadWord 2 [true, false]` has length
`2 * 2 + 1 + 2 ^ 4 = 21`, decodes back to `([true, false], 16)`, and passes `isValidExpPad 2`. -/
example :
    (ArthurMerlin.expPadWord 2 [true, false]).length = 21 ∧
    ArthurMerlin.expPadDec.decode (ArthurMerlin.expPadWord 2 [true, false]) = ([true, false], 16) ∧
    ArthurMerlin.isValidExpPad 2 (ArthurMerlin.expPadWord 2 [true, false]) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using ArthurMerlin.length_expPadWord 2 [true, false]
  · simpa using ArthurMerlin.expPadDec_expPadWord 2 [true, false]
  · exact (ArthurMerlin.isValidExpPad_eq_true_iff 2 _).mpr ⟨[true, false], rfl⟩

/-- Concrete negative boundary witness: the empty bit string is not a valid `expPadWord 1` word
since every padded word has length `2 * |x| + 1 + 2 ^ |x| ≥ 2`. -/
example : ArthurMerlin.isValidExpPad 1 [] = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff 1 []).mp h
  have hlen := ArthurMerlin.length_expPadWord 1 x
  rw [← hx, List.length_nil] at hlen
  have := Nat.one_le_two_pow (n := x.length ^ 1)
  omega

/-- Exponential padding lifts `PSPACE ⊆ MA` to `EXPSPACE ⊆ MAEXP`. -/
example (h : PSPACE encBits ⊆ MA encBits) : EXPSPACE encBits ⊆ MAEXP encBits :=
  EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA h

end Cslib.Tests.ArthurMerlinExp
