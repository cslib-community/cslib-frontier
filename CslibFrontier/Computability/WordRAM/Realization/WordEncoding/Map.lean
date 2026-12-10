/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Absorb

/-!
# Static register-index wirings between `WordEncoding` types

Composable register-projection and tupling maps for pulling `Realizes` certificates back along
static parameter rearrangements without emitting runtime glue, together with sequencing when the
first client's answer is discarded.

## Main definitions

* `WordEncoding.Map`: a static register-index wiring between two `WordEncoding` types.
* `WordEncoding.Map.fst`, `WordEncoding.Map.snd`, `WordEncoding.Map.comp`, `WordEncoding.Map.pair`:
  projections, composition, and pairing of static register-index wirings.

## Main results

* `WordEncoding.Map.realizes`: pull a `Realizes` certificate back along a `WordEncoding.Map`.
* `Realizes.seq₀`: sequence two clients sharing an input environment while discarding the first
  answer, with control work absorbed.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-- A static register-index wiring between two `WordEncoding` types, certifying that `f` reads each
output word directly from a fixed input register without runtime glue. -/
structure WordEncoding.Map {α β : Type} [WordEncoding α] [WordEncoding β] (f : α → β) where
  /-- Source register index supplying each encoded word of `f a`. -/
  ix : Fin (WordEncoding.width β) → Fin (WordEncoding.width α)
  /-- Each encoded word of `f a` equals the selected input word of `a`. -/
  hw : ∀ a i, WordEncoding.encode (f a) i = WordEncoding.encode a (ix i)

/-- First projection of a word-encoded pair. -/
def WordEncoding.Map.fst {α β : Type} [WordEncoding α] [WordEncoding β] :
    WordEncoding.Map (Prod.fst : α × β → α) :=
  ⟨Fin.castAdd _, fun _ i => (Fin.append_left _ _ i).symm⟩

/-- Second projection of a word-encoded pair. -/
def WordEncoding.Map.snd {α β : Type} [WordEncoding α] [WordEncoding β] :
    WordEncoding.Map (Prod.snd : α × β → β) :=
  ⟨Fin.natAdd _, fun _ j => (Fin.append_right _ _ j).symm⟩

/-- Composition of static register-index wirings. -/
def WordEncoding.Map.comp {α β γ : Type} [WordEncoding α] [WordEncoding β] [WordEncoding γ]
    {g : β → γ} {f : α → β} (wg : WordEncoding.Map g) (wf : WordEncoding.Map f) :
    WordEncoding.Map (fun a => g (f a)) :=
  ⟨wf.ix ∘ wg.ix, fun a i => (wg.hw (f a) i).trans (wf.hw a (wg.ix i))⟩

/-- Pairing of two static register-index wirings out of the same source environment. -/
def WordEncoding.Map.pair {α β γ : Type} [WordEncoding α] [WordEncoding β] [WordEncoding γ]
    {f : α → β} {g : α → γ} (wf : WordEncoding.Map f) (wg : WordEncoding.Map g) :
    WordEncoding.Map (fun a => (f a, g a)) :=
  ⟨Fin.addCases wf.ix wg.ix, fun a =>
    Fin.addCases
      (fun i => (Fin.append_left _ _ i).trans ((wf.hw a i).trans (by rw [Fin.addCases_left])))
      (fun j => (Fin.append_right _ _ j).trans ((wg.hw a j).trans (by rw [Fin.addCases_right])))⟩

/-- Pull a `Realizes` certificate back along a static `WordEncoding.Map`. -/
theorem WordEncoding.Map.realizes {B : Basis} {α β γ : Type} [WordEncoding α] [WordEncoding β]
    {m : ℕ} {f : α → β} {p : β → Memory.Prog γ} {output : γ ↪ (Fin m → ℕ)}
    {safe : ℕ → β → Memory.State → Prop} {work : β → Memory.State → ℕ}
    (w : WordEncoding.Map f) (h : Realizes B p WordEncoding.encode output safe work) :
    Realizes B (fun a => p (f a)) WordEncoding.encode output
      (fun width a s => safe width (f a) s) (fun a s => work (f a) s) :=
  h.reindex f WordEncoding.encode w.ix w.hw

namespace Realizes

/-- Sequencing two clients that share an input environment, discarding the first answer, with
control work absorbed. -/
theorem seq₀ {B : Basis} {δ α β : Type} {k l m : ℕ}
    {p : δ → Memory.Prog α} {q : δ → Memory.Prog β}
    {input : δ ↪ (Fin k → ℕ)} {answer : α ↪ (Fin l → ℕ)} {output' : β ↪ (Fin m → ℕ)}
    {safeP : ℕ → δ → Memory.State → Prop} {safeQ : ℕ → δ → Memory.State → Prop}
    (hP : Realizes B p input answer safeP (fun _ _ => 0))
    (hQ : Realizes B q input output' safeQ (fun _ _ => 0)) :
    Realizes B (fun d => (p d).bind (fun _ => q d)) input output'
      (fun w d s => safeP w d s ∧ safeQ w d ((Memory.spec 0).clientState s (p d)))
      (fun _ _ => 0) :=
  hP.bind₀ (hQ.reindex Prod.fst _ (Fin.castAdd l) fun ⟨d, _⟩ i => by
    change input d i = Fin.append (input d) _ (Fin.castAdd l i)
    exact (Fin.append_left _ _ i).symm)

end Realizes

end Cslib.WordRAM.Realization
