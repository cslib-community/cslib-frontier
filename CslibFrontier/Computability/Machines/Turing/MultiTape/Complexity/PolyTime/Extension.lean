/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun

/-!
# Extending polynomial-time functions to all bit words

Any polynomial-time function `f : α → β` whose target encoding `encOut` admits a total
polynomial-time `Turing.MultiTapeTM.Decoder` extends to a polynomial-time function on all raw bit
words `encBits` (`Turing.MultiTapeTM.ComputableInPolyTime.exists_extension_of_decoder`). The
extension runs the underlying machine for its polynomial step bound via
`Turing.MultiTapeTM.trackedRun` and decodes the tracked output.

Specializing to `Decoder.bool` yields `exists_bool_extension` and `exists_pair_bool_extension`
for Boolean functions and pair verifiers.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_extension_of_decoder`: extend a polynomial-time
  function with a total output decoder from `encIn` to `encBits`.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_bool_extension`: extend a polynomial-time Boolean
  function from `enc` to `encBits`.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_pair_bool_extension`: extend a polynomial-time
  pair verifier from `encPair enc encBits` to `encPair encBits encBits`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib

variable {α : Type} {enc : α ↪ List Bool}

/-- **Extension of a polynomial-time function with a total output decoder to all words.** Every
polynomial-time function `f : α → β` whose target encoding `encOut` admits a total polynomial-time
decoder `D : Decoder encOut` extends to a polynomial-time function `g : List Bool → β` on `encBits`
satisfying `g (encIn a) = f a` for all `a : α`. -/
theorem exists_extension_of_decoder {β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (D : Decoder encOut) {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ g : List Bool → β, ComputableInPolyTime g encBits encOut ∧ ∀ a, g (encIn a) = f a := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, ht⟩ := polynomiallyBounded_iff_le.mp ht
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp (w : List Bool) : t w.length ≤ p.eval w.length := by
    simpa [p] using ht w.length
  refine ⟨fun w => D.decode (trackedRun tm (w, p.eval w.length)).1.output, ?_, fun a => ?_⟩
  · have hsteps : ComputableInPolyTime (fun w : List Bool => p.eval w.length) encBits encUnary :=
      (unary_eval p).comp (encoding_length encBits)
    have hrun := (computableInPolyTime_trackedRun tm).comp (id'.prod hsteps)
    exact D.computableInPolyTime.comp (finiteCfg_output.comp (.fst' hrun))
  · dsimp only
    rw [(trackedAgrees_trackedRun tm (encIn a) (p.eval (encIn a).length)).output,
      ((htm a).runFrom_of_le (hp (encIn a))).2, D.decode_enc]

/-- **Extension of a polynomial-time Boolean function to all words.** A Boolean function computable
in polynomial time on `enc` extends to a Boolean function computable in polynomial time on `encBits`
that agrees with it on every codeword `enc a`. -/
theorem exists_bool_extension {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ∃ g : List Bool → Bool, ComputableInPolyTime g encBits encBool ∧ ∀ a, g (enc a) = f a :=
  exists_extension_of_decoder Decoder.bool hf

/-- **Extension of a pair verifier to raw bit words.** A Boolean function computable in polynomial
time on `encPair enc encBits` extends to one computable in polynomial time on
`encPair encBits encBits` that agrees with it on `(enc a, w)`. -/
theorem exists_pair_bool_extension {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool) :
    ∃ W : List Bool × List Bool → Bool,
      ComputableInPolyTime W (encPair encBits encBits) encBool ∧
        ∀ a w, W (enc a, w) = V (a, w) := by
  obtain ⟨g, hg, hagree⟩ := hV.exists_bool_extension
  exact ⟨fun x => g (encPair encBits encBits x),
    hg.comp (ComputableInPolyTime.of_eq fun _ => rfl), fun a w => hagree (a, w)⟩

end Turing.MultiTapeTM.ComputableInPolyTime
