/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Tactic.Ring

/-!
# Framed inputs and outputs of normalized callbacks

Streaming and multi-pass folds store state words with a delimiter. These adapters charge the cost
of writing or reading that delimiter to the unframed word length.

Both adapters state tidy computability, which is a proof device that public statements may not
mention (#862), so they are private: `Encodings.StreamFold` and `Encodings.MultiPass` read them
through `import all`.
-/

-- This proof-only companion is intentionally private; both fold encodings import all.
set_option linter.privateModule false

namespace Turing.MultiTapeTM.Internal

open Cslib.Encoding

/-- Frame the output of a tidily computable function with linear overhead in the output length. -/
private theorem delimitOutput {α σ : Type*} {f : α → σ}
    {encX : α ↪ List Bool} {encS : σ ↪ List Bool} {t s : α → ℕ}
    (h : ComputableTidilyInTimeAndSpace f encX encS t s) :
    ∃ c, ComputableTidilyInTimeAndSpace f encX (encDelimited encS)
      (fun a => t a + c * ((encS (f a)).length + 1))
      (fun a => s a + c * ((encS (f a)).length + 1)) := by
  obtain ⟨cfr, hfr⟩ := NormalForm.linear <|
    ComputableInDegree.of_delimit (f := id) (encIn := encS)
      (encMid := encDelimited encS) fun _ => rfl
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr h
  refine ⟨cfr + c, hc.mono (fun a => ?_) (fun a => ?_)⟩ <;>
    simp only [Nat.add_mul, Nat.add_assoc, le_rfl]

/-- Accept a framed input for a tidily computable function with linear overhead in its unframed
length. -/
private theorem undelimitInput {σ β : Type*} {f : σ → β}
    {encS : σ ↪ List Bool} {encY : β ↪ List Bool} {t s : σ → ℕ}
    (h : ComputableTidilyInTimeAndSpace f encS encY t s) :
    ∃ c, ComputableTidilyInTimeAndSpace f (encDelimited encS) encY
      (fun a => t a + c * ((encS a).length + 1))
      (fun a => s a + c * ((encS a).length + 1)) := by
  obtain ⟨cuf, huf⟩ := NormalForm.linear <|
    ComputableInDegree.of_undelimit (f := id) (encIn := encDelimited encS)
      (encMid := encS) fun s => by simp
  obtain ⟨c, hc⟩ := h.comp_linear huf
  refine ⟨2 * cuf + c, hc.mono (fun a => le_of_eq ?_) (fun a => le_of_eq ?_)⟩ <;>
  · simp only [id_eq, encDelimited_apply, length_delimit]
    ring

end Turing.MultiTapeTM.Internal
