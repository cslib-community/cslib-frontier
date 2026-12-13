/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id

/-! # Zero-degree, empty-domain, typeclass-negative and zero-workspace codec checks -/

set_option linter.privateModule false

open Turing.MultiTapeTM

namespace CslibFrontierTests.Internal.DegreePrimitives

private def word : List Bool ↪ List Bool := Function.Embedding.refl _

private def bit : Bool ↪ List Bool :=
  ⟨fun b => [b], by intro a b h; simpa using h⟩

private def emptyWord : Empty ↪ List Bool := ⟨Empty.elim, fun a => Empty.elim a⟩

private def unitWord : Unit ↪ List Bool := ⟨fun _ => [], by intro a b _; cases a; cases b; rfl⟩

private def liftedWord : ULift.{1} (List Bool) ↪ List Bool :=
  ⟨ULift.down, by intro a b h; cases a; cases b; cases h; rfl⟩

/-- An input-ignoring machine on arbitrary-length words has degree `(0, 0)`. -/
private theorem zeroDegree : ComputableInDegree (fun _ : List Bool => []) word word 0 0 := by
  obtain ⟨c, h⟩ := computableInTimeAndSpace_of_const (encIn := word) (encOut := word) []
  exact ⟨⟨fun _ => c, fun _ => 0, DegreeBounded.const c, DegreeBounded.const 0, h⟩,
    DegreeBounded.const 0⟩

-- Empty domains, Type 1 input domains, and zero-degree encoding transports.
example :
    ComputableInDegree Bool.not bit bit 1 0 ∧
    ComputableInDegree (Empty.elim : Empty → Empty) emptyWord emptyWord 1 0 ∧
    ComputableInDegree (fun _ : List Bool => ()) word unitWord 0 0 ∧
    ComputableInDegree (fun _ : ULift.{1} (List Bool) => []) liftedWord word 0 0 :=
  ⟨.of_finite Bool.not, .of_finite Empty.elim,
    zeroDegree.of_enc_eq fun _ => rfl, zeroDegree.of_encIn_eq ULift.down fun _ => rfl⟩

-- Extracted list rules register and synthesize without importing Quantitative.
example {α : Type*} (enc : α ↪ List Bool) (fallback : α) :
    ComputableInDegree List.tail (encList enc) (encList enc) 1 1 ∧
    ComputableInDegree (fun l => l.headD fallback) (encList enc) enc 1 1 :=
  ⟨by fun_prop, by fun_prop⟩

-- Unregistered arbitrary encodings do not synthesize codec capability instances.
section GenericNegative
universe u
variable {α β : Type u} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encL : List α ↪ List Bool} {encO : Option α ↪ List Bool} {encP : α × β ↪ List Bool}
example : True := by
  fail_if_success have : ListEncoding encA encL := inferInstance
  fail_if_success have : OptionEncoding encA encO := inferInstance
  fail_if_success have : PairEncoding encA encB encP := inferInstance
  trivial
end GenericNegative

-- Pair encoding allows zero-workspace callbacks with independent time/output charge,
-- and malformed frames follow the total parser convention.
example (enc : Empty ↪ List Bool) :
    (∃ c, ComputableInTimeAndSpace (fun w : List Bool => (w, w)) encBits
      (encProd encBits encBits) (fun w => c * (w.length + 2))
      (fun w => c * ((encProd encBits encBits (w, w)).length + 1))) ∧
    undelimit [true] = [] ∧
    dropDelimited [true] = [] ∧
    undelimit [true, false, true] = [false] ∧
    dropDelimited [true, false, true] = [] ∧
    ComputableInDegree (some (α := Empty)) enc (encSilentOption enc) 1 1 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ComputableInDegree.optionSome⟩
  obtain ⟨k, Q, hfin, tm, htm⟩ := computableInTimeAndSpace_id (enc := encBits)
  have hi : ComputableInTimeAndSpace id encBits encBits (fun w => w.length + 1) (fun _ => 0) :=
    ⟨k, Q, hfin, tm, htm⟩
  simpa [Nat.add_assoc] using PairEncoding.pair (enc := encProd encBits encBits) hi hi

end CslibFrontierTests.Internal.DegreePrimitives
