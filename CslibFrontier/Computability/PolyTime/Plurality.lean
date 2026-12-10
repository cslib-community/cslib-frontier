/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Plurality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time plurality

The multitape certificate for `Cslib.ProbComp.plurality` works on framed lists.
The scan compares the frequencies of the current and next candidates, retaining the current
candidate on ties. The accumulator is empty or holds one input element.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Plurality of a framed list takes polynomial time in its encoded length. The first
most frequent element wins, with a fixed fallback for the empty list. -/
@[fun_prop]
theorem plurality {α : Type} [DecidableEq α] (enc : α ↪ List Bool) (fallback : α) :
    ComputableInPolyTime (Cslib.ProbComp.plurality fallback) (encList enc) enc := by
  let step (xs : List α) : Option α → α → Option α :=
    List.argAux (fun next best => xs.count best < xs.count next)
  let encStep := encProd (encProd (encList enc) (encSilentOption enc)) enc
  have hstep : ComputableInPolyTime (fun p : (List α × Option α) × α => step p.1.1 p.1.2 p.2)
      encStep (encSilentOption enc) := by
    have hrun : ComputableInPolyTime (fun p : (List α × Option α) × α => p.1.2.elim (some p.2)
        (fun best => if p.1.1.count best < p.1.1.count p.2 then some p.2 else some best))
        encStep (encSilentOption enc) := by polytime
    refine hrun.of_enc_eq fun p => ?_
    cases p.1.2 <;> simp [step, List.argAux]
  have hgrowth (xs : List α) (current : Option α) (next : α) (hn : next ∈ xs) :
      (encSilentOption enc (step xs current next)).length ≤
        (encSilentOption enc current).length + ((encList enc xs).length + 1) := by
    have hlen := SizedListEncoding.length_elem_le
      (encA := enc) (encL := encList enc) xs next hn
    cases current with
    | none => simp only [step, List.argAux, encSilentOption_some, List.length_cons]; omega
    | some best =>
      simp only [step, List.argAux]
      split <;> simp only [encSilentOption_some, List.length_cons] <;> omega
  have hfold := foldlWith_of_bounded_growth (encA := enc) (encL := encList enc)
    (par := id) (list := id) (init := fun _ => none) (step := step)
    (by polytime) (by polytime) (by polytime) hstep (PolyBounded.self.add (.const 1)) hgrowth
  polytime [Cslib.ProbComp.plurality]

end Turing.MultiTapeTM.ComputableInPolyTime
