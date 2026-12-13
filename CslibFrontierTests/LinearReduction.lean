/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module

import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# A concrete `LinearReduction`, its little-endian labels and the total parser

`LinearReduction` bundles linear bounds and polynomial-time computability, so this file builds an
instance: a reduction of the language of all words, whose decoder has no address bits and writes
one clause three times. Each literal names the two-bit label `[true, false]` with sign `true`.
Labels are little-endian, so that label is the variable `1`, not `2`; the written-out formula is
`x₁`, and the witness bit of variable `1` is forced to be `true`. Reading the label
most-significant bit first would number the variable `2`, which no clause forces, and would fail
the first example.

The witness language reads every word through the total functions `undelimit` and `dropDelimited`,
so malformed words get a query too: the empty word, the truncated frame `[true]` and `delimit []`
all denote the same one.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.LinearReduction

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Cslib.Complexity
  Cslib.Complexity.AlgorithmsToLowerBounds
open _root_.Turing.MultiTapeTM

/-- One clause, no address bits: all three literals have the label `[true, false]` and sign `true`
(output `i` of the decoder is `true` unless `i ≡ 1 (mod 3)`, the second bit of a label). -/
private def decoder : Circuit signature 0 (3 * (2 + 1)) :=
  Circuit.pi fun i => Circuit.oneGate (σ := signature)
    (Boolean.Op.const (decide (i.val % 3 ≠ 1))) Fin.elim0

private theorem eval_decoder (x : BitString 0) (i : Fin (3 * (2 + 1))) :
    decoder.eval interpretation x i = decide (i.val % 3 ≠ 1) := by
  simp [decoder, interpretation]

/-- A `LinearReduction` of the language of all words. -/
private def reduction : LinearReduction (Set.univ : Set (List Bool)) where
  addressBits := fun _ => 0
  variableBits := fun _ => 2
  decoder := fun _ => decoder
  lin := 9
  addressBits_polyTime := ComputableInPolyTime.const 0
  variableBits_polyTime := ComputableInPolyTime.const 2
  decoder_polyTime := ComputableInPolyTime.const decoder.code
  size_decoder_le := fun x => by simp [decoder]
  addressBits_le := fun x => Nat.zero_le _
  variableBits_le := fun x => by omega
  mem_iff := fun x => ⟨fun _ => ⟨fun _ => true, by
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
    intro y
    rw [SuccinctVerifier.eval_clause_eq_true_iff]
    exact ⟨0, by simp [eval_decoder, SuccinctVerifier.signWire]⟩⟩, fun _ => trivial⟩

/-- **Little-endian labels.** The written-out formula of every instance is `x₁`: the label
`[true, false]` numbers the variable `1`. The most-significant-bit-first reading would give `2`. -/
private theorem expand_reduction (x : List Bool) :
    reduction.expand x = [[(1, true), (1, true), (1, true)]] := by
  rw [reduction.expand_eq_relabel]
  change CNF.relabel (Fin.val ∘ Cslib.BitString.equivFin 2) (SuccinctVerifier.toCNF decoder) = _
  decide +kernel

/-- A forced variable at a nonsymmetric label: the word `delimit x ++ [true, false]` is in the
witness language, because the witness bit of variable `1` satisfies the unit clause `x₁`. -/
example (x : List Bool) : delimit x ++ [true, false] ∈ reduction.witnessLanguage := by
  have h : delimit x ++ List.ofFn (![true, false] : BitString 2) ∈ reduction.witnessLanguage ↔
      SAT.witnessBit (reduction.expand x, (Cslib.BitString.equivFin 2 ![true, false] : ℕ)) =
        true :=
    reduction.delimit_append_mem_witnessLanguage_iff x ![true, false]
  have hl : List.ofFn (![true, false] : BitString 2) = [true, false] := by decide
  have hv : (Cslib.BitString.equivFin 2 ![true, false] : ℕ) = 1 := by decide
  have hφ : ([[(1, true), (1, true), (1, true)]] : CNF ℕ) ∈ SAT :=
    ⟨fun _ => true, by simp [CNF.eval, Clause.eval]⟩
  have hw := SAT.eval_witnessBit hφ
  rw [hl] at h
  refine h.2 ?_
  rw [expand_reduction, hv]
  simpa [CNF.eval, Clause.eval] using hw

/-- The empty word, the truncated frame `[true]` and `delimit []` have the same witness query. -/
example {H : Set (List Bool)} (R : LinearReduction H) :
    ([] : List Bool) ∈ R.witnessLanguage ↔ [true] ∈ R.witnessLanguage := by
  rw [R.mem_witnessLanguage_iff, R.mem_witnessLanguage_iff]
  rfl

example {H : Set (List Bool)} (R : LinearReduction H) :
    ([] : List Bool) ∈ R.witnessLanguage ↔ delimit [] ∈ R.witnessLanguage := by
  rw [R.mem_witnessLanguage_iff, R.mem_witnessLanguage_iff]
  rfl

end CslibFrontierTests.LinearReduction
