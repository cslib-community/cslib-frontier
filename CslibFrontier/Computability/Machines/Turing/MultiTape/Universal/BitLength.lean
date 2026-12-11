/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (local addition beside the vendored `Turing.MultiTapeTM.Universal` files)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound

/-!
# The length of bits as universal-machine symbols

A word of bits handed to the universal machine is the framed list of its symbols
`x.map Turing.MultiTapeTM.Universal.eBit`, each written in unary. Every symbol is `0` or `1`, so
this encoding is at most three times as long as the word. The diagonal arguments of the
hierarchy theorems and the time-space speedup bound the universal machine's input this way.

## Main results

* `Turing.MultiTapeTM.Universal.length_encList_map_eBit_le`: the symbol encoding of `x` is at
  most `3 * x.length` long.
* `Turing.MultiTapeTM.Universal.length_eSym_map_eBit_le`: a blank or a bit, as a symbol, is
  encoded within two bits.
* `Turing.MultiTapeTM.Universal.length_eSym_inputSymbol_le`: so is every input symbol of a word of
  bits.
* `Turing.MultiTapeTM.Universal.length_encList_eSym_le`: a framed list of symbols bounded by `B`
  takes at most `l.length * (4 * B + 7)` bits.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- **A bit word as symbols is linear**: the unary symbols `0` and `1` of `x` take at most
`3 * x.length` bits as a framed list. -/
theorem length_encList_map_eBit_le (x : List Bool) :
    (encList encUnary (x.map eBit)).length ≤ 3 * x.length := by
  have h := length_encList_le encUnary (x.map eBit) (b := 1) fun s hs => by
    obtain ⟨(_ | _), -, rfl⟩ := List.mem_map.mp hs <;> decide
  rw [List.length_map] at h
  omega

/-- A blank or a bit, as a symbol, is encoded within two bits. -/
theorem length_eSym_map_eBit_le (o : Option Bool) : (eSym (o.map eBit)).length ≤ 2 :=
  length_eSym_le (getD_map_eBit_le o)

/-- An input symbol of a word of bits is encoded within two bits. -/
theorem length_eSym_inputSymbol_le (y : List Bool) (q : ℕ) :
    (eSym (inputSymbol (y.map eBit) q)).length ≤ 2 := by
  refine length_eSym_le (b := 1) ?_
  unfold inputSymbol
  split_ifs
  · exact Nat.zero_le _
  · rw [← List.map_drop, List.head?_map]
    exact getD_map_eBit_le _

/-- Encoded bit-length bound for a framed list of `eSym`-coded symbols bounded by `B`. -/
theorem length_encList_eSym_le {l : List (Option ℕ)} {B : ℕ}
    (h : ∀ o ∈ l, o.getD 0 ≤ B) : (encList eSym l).length ≤ l.length * (4 * B + 7) := by
  have h1 := length_encList_le eSym l (b := 2 * B + 3) fun o ho => by
    have ho' := h o ho
    cases o with
    | none => simp only [eSym, encOption_none, List.length_nil]; omega
    | some v =>
      simp only [Option.getD_some] at ho'
      simp only [eSym, encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

end Turing.MultiTapeTM.Universal
