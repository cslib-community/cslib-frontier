/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Tactic.Linarith

/-!
# Framed inputs and outputs of computable callbacks

Streaming and multi-pass folds store state words with a delimiter. These adapters charge the cost
of writing or reading that delimiter to the unframed word length, staying within plain
`Turing.MultiTapeTM.ComputableInTimeAndSpace`.

## Main results

* `Turing.MultiTapeTM.Internal.delimitOutput`: frame the output of a computable function with
  linear overhead in the output length.
* `Turing.MultiTapeTM.Internal.undelimitInput`: accept a framed input for a computable function
  with linear overhead in its unframed length.
-/

namespace Turing.MultiTapeTM.Internal

open Cslib.Encoding

/-- Frame the output of a computable function with linear overhead in the output length. -/
public theorem delimitOutput {α σ : Type*} {f : α → σ}
    {encX : α ↪ List Bool} {encS : σ ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encX encS t s) :
    ∃ c, ComputableInTimeAndSpace f encX (encDelimited encS)
      (fun a => c * (t a + (encS (f a)).length + 1))
      (fun a => c * (s a + (encS (f a)).length + 1)) := by
  obtain ⟨cf, _, hf⟩ := NormalForm.exactBounds h
  obtain ⟨cfr, hfr⟩ := NormalForm.linear <|
    ComputableInDegree.of_delimit (f := id) (encIn := encS)
      (encMid := encDelimited encS) fun _ => rfl
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hf
  refine ⟨cf + cfr + c, hc.computableInTimeAndSpace.mono (fun a => ?_) (fun a => ?_)⟩ <;>
    nlinarith

/-- Accept a framed input for a computable function with linear overhead in its unframed
length. -/
public theorem undelimitInput {σ β : Type*} {f : σ → β}
    {encS : σ ↪ List Bool} {encY : β ↪ List Bool} {t s : σ → ℕ}
    (h : ComputableInTimeAndSpace f encS encY t s) :
    ∃ c, ComputableInTimeAndSpace f (encDelimited encS) encY
      (fun a => c * (t a + (encS a).length + 1))
      (fun a => c * (s a + (encS a).length + 1)) := by
  obtain ⟨cf, _, hf⟩ := NormalForm.exactBounds h
  obtain ⟨cuf, huf⟩ := NormalForm.linear <|
    ComputableInDegree.of_undelimit (f := id) (encIn := encDelimited encS)
      (encMid := encS) fun s => by simp
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.comp_linear hf huf
  refine ⟨cf + 2 * cuf + c, hc.computableInTimeAndSpace.mono (fun a => ?_) (fun a => ?_)⟩ <;>
  · simp only [id_eq, encDelimited_apply, length_delimit]
    nlinarith

end Turing.MultiTapeTM.Internal
