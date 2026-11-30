/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.CountdownLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamList

/-!
# BigO Multi-Tape TM Combinator Tests

Ordinary-import client checks exercising:
* a noncommuting countdown loop update (`natLoop` order of indices `N - 1, …, 0`);
* a framed membership query that is a proper prefix of a list element (`computableInO_memList`);
* a streaming fold with nonempty emissions (`computableInO_streamListPair`);
* `rootCeil_spec` and `computableInO_lexFirstWitness`.
-/

namespace Cslib.Computability.MultiTapeTM.Tests

open Cslib Cslib.Computability.MultiTapeTM Turing.MultiTapeTM

/-- Noncommuting countdown update: `natLoop` steps through `j = 2, 1, 0` in order, so
`s ↦ 2 * s + (j + 1)` on `N = 3` from `0` yields `((0*2+3)*2+2)*2+1 = 17` (distinct from the
reversed order `((0*2+1)*2+2)*2+3 = 11`). -/
example :
    natLoop (fun (_ : Unit) (j s : ℕ) => 2 * s + (j + 1)) () 3 0 = 17 := by
  simp

/-- Proper-prefix membership check: `[false]` is NOT a member of `[[false, true]]`, even though
`[false]` is a proper prefix of `[false, true]`. -/
example : decide (([false] : List Bool) ∈ ([[false, true]] : List (List Bool))) = false := by
  decide

/-- `computableInO_memList` certifies linear-time, query-space membership for any encoding. -/
example {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInO (fun p : α × List α => decide (p.1 ∈ p.2))
      (encPair enc (encList enc)) encBool
      (fun p => (encPair enc (encList enc) p).length)
      (fun p => (enc p.1).length + 2) :=
  computableInO_memList enc

/-- Streaming fold with nonempty emissions: emitting each bit twice (`[b, b]`) on `[true, false]`
produces `[true, true, false, false]`, and `computableInO_streamListPair` certifies the charged
single-pass fold. -/
example :
    streamEmit (fun (p : Unit × Bool) => p.1) (fun (p : Unit × Bool) => [p.2, p.2])
      () [true, false] = [true, true, false, false] := by
  rfl

example :
    let g : Unit × List Bool → List Bool := fun p => p.2.flatMap fun b => [b, b]
    let T (p : Unit × List Bool) : ℕ :=
      0 + 0 + (encPair encUnit (encList encBool) p).length +
        (∑ _j ∈ Finset.range p.2.length, 16) + 1
    ComputableInO g (encPair encUnit (encList encBool)) encBits T T := by
  intro g T
  let next : Unit × Bool → Unit := fun _ => ()
  let emit : Unit × Bool → List Bool := fun p => [p.2, p.2]
  let finish : Unit → List Bool := fun _ => []
  have hnext : ComputableInO next (encPair encUnit encBool) encUnit
      (fun p => (encPair encUnit encBool p).length)
      (fun p => (encPair encUnit encBool p).length) := ComputableInO.const ()
  have hemit : ComputableInO emit (encPair encUnit encBool) encBits
      (fun p => (encPair encUnit encBool p).length)
      (fun p => (encPair encUnit encBool p).length) :=
    ((ComputableInO.snd encUnit encBool).append (ComputableInO.snd encUnit encBool)
      (encOut := encBits) (fun _ => rfl)).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfinish : ComputableInO finish encUnit encBits (fun _ => 0) (fun _ => 0) := by
    simpa [encUnit_apply] using (ComputableInO.const (encIn := encUnit) (encMid := encBits) [])
  have hg : ∀ p : Unit × List Bool,
      encBits (g p) = streamEmit next (fun q => encBits (emit q)) p.1 p.2 ++
        encBits (finish (streamState p.1 next p.2 p.2.length)) := by
    rintro ⟨⟨⟩, l⟩
    simp only [encBits_apply, g]
    induction l with
    | nil => rfl
    | cons b l ih => simp [streamEmit, emit, ih]
  refine computableInO_streamListPair hnext hemit hfinish hg
    (roundCost := fun _ _ => 16) (lMax := fun _ => 1)
    (fun p j hj => by
      simp only [length_encPair, encUnit_apply, encBool_apply, List.length_nil,
        List.length_singleton]; omega)
    (fun _ _ _ => by simp [encUnit_apply])
    (fun _ _ _ => by simp [encBool_apply])

/-- Exact integer ceiling `r`-th root specification and `O(n)` numeric-value corollary. -/
example : rootCeil 2 10 = 4 ∧ (10 ≤ (rootCeil 2 10) ^ 2) := by
  refine ⟨by decide, (rootCeil_spec (by decide : 1 ≤ 2) 10).1⟩

/-- Concrete `lexFirstWitness` check at width `0`: empty witness `[]` accepted. -/
example : lexFirstWitness (fun _ => true) (fun _ => 0) [] = some [] :=
  lexFirstWitness_eq_some_iff.mpr ⟨rfl, rfl, fun w hw _ => by
    simp [List.eq_nil_of_length_eq_zero hw]⟩

end Cslib.Computability.MultiTapeTM.Tests
