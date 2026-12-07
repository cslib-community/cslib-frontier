/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow

/-! # Tests for polynomial-exponent `ComputableInO` bounds -/

@[expose] public section

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow

open Turing.MultiTapeTM

/-- Minimal bit embedding for `Bool`. -/
def encBool : Bool ↪ List Bool where
  toFun b := [b]
  inj' _ _ h := by simpa using h

/-- Identity on raw bitlists admits a uniform polynomial-exponent `ComputableInO` bound. -/
theorem id_exists_computableInO_pow :
    ∃ d, ComputableInO (fun x : List Bool => x)
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool))
      (fun x => (x.length + 1) ^ d) (fun x => (x.length + 1) ^ d) :=
  (ComputableInPolyTime.id' (encIn := Function.Embedding.refl (List Bool))).exists_computableInO_pow

/-- A finite-domain boolean map admits a uniform polynomial-exponent `ComputableInO` bound. -/
theorem not_exists_computableInO_pow :
    ∃ d, ComputableInO Bool.not encBool encBool
      (fun b => ((encBool b).length + 1) ^ d) (fun b => ((encBool b).length + 1) ^ d) :=
  (ComputableInPolyTime.of_finite Bool.not).exists_computableInO_pow

/-- Constant functions admit a uniform polynomial-exponent `ComputableInO` bound. -/
theorem const_exists_computableInO_pow :
    ∃ d, ComputableInO (fun _ : List Bool => true)
      (Function.Embedding.refl (List Bool)) encBool
      (fun x => (x.length + 1) ^ d) (fun x => (x.length + 1) ^ d) :=
  (ComputableInPolyTime.const (encIn := Function.Embedding.refl (List Bool))
    (encOut := encBool) true).exists_computableInO_pow

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
