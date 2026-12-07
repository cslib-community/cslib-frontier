/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter`

Concrete evaluation, negation-cost, and lower-bound witnesses for `windowedInverter`,
`berkowitz_slice_inverter`, `markovFischer_inverter`, and `clog_le_notCost_of_invertsOn`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.MarkovFischer

/-- Full `[0, 3)` Markov–Fischer inverter on `n = 2` uses 2 `NOT`s and inverts concrete inputs of
weights `0`, `1`, and `2`. -/
example :
    (windowedInverter 2 0 3).program.cost notCost = 2 ∧
    (windowedInverter 2 0 3).eval interpretation ![false, false] = ![true, true] ∧
    (windowedInverter 2 0 3).eval interpretation ![true, false] = ![false, true] ∧
    (windowedInverter 2 0 3).eval interpretation ![true, true] = ![false, false] := by
  have h := markovFischer_inverter 2
  refine ⟨h.1.trans (by decide), ?_, ?_, ?_⟩
  · rw [h.2.2.2.2]
    decide
  · rw [h.2.2.2.2]
    decide
  · rw [h.2.2.2.2]
    decide

/-- Zero-negation Berkowitz slice inverter at weight `0` on `n = 2`. -/
example :
    (windowedInverter 2 0 1).program.cost notCost = 0 ∧
    (windowedInverter 2 0 1).eval interpretation ![false, false] = ![true, true] := by
  have h := berkowitz_slice_inverter (n := 2) (t₁ := 0) (by decide)
  refine ⟨h.1, ?_⟩
  funext i
  rw [h.2 ![false, false] (by decide) i]
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

/-- Interior window `[1, 3)` inverter on `n = 3` uses 1 `NOT` and inverts weight-1 and weight-2
inputs. -/
example :
    (windowedInverter 3 1 3).program.cost notCost = 1 ∧
    (windowedInverter 3 1 3).eval interpretation ![true, false, false] = ![false, true, true] ∧
    (windowedInverter 3 1 3).eval interpretation ![true, true, false] = ![false, false, true] := by
  have h := windowedInverter_spec (n := 3) (t₁ := 1) (t₂ := 3) (by decide) (by decide)
  refine ⟨h.1.trans (by decide), ?_, ?_⟩
  · funext i
    rw [h.2.2.2.2 ![true, false, false] (by decide) (by decide) i]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  · funext i
    rw [h.2.2.2.2 ![true, true, false] (by decide) (by decide) i]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-- Sharpness witness: any canonical 3-bit circuit inverting weights `{0, 1, 2}` uses at least
`⌈log₂ 3⌉ = 2` negations. -/
example (c : Circuit signature 3 3)
    (hinv : ∀ x : BitString 3, weight x < 3 → ∀ i : Fin 3, c.eval interpretation x i = !(x i)) :
    2 ≤ c.program.cost notCost :=
  clog_le_notCost_of_invertsOn (n := 3) (t₁ := 0) (t₂ := 3) (by decide) (by decide) c
    (fun x _ hhi i => hinv x hhi i)

end CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter
