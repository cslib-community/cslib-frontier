/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Circuit.Boolean.Combinators

/-!
# Repairing words produced by an indexed Boolean action

The same action circuit serves every output address. At each address it can either halt and
return a bit, or invoke an arbitrary continuation that has access to its action at that address.
For example, the continuation could read a fixed seed and query further actions on the evolving
transcript. We measure only the De Morgan gates of the action circuit.

The repair cost depends on the width of the address, independently of the remaining query
width. Test the addresses that must change to zero separately from those that must change to
one. At a marked address, force an immediate halt. Returning zero needs just one literal to
separate the halt query from the payload query. Unmarked addresses retain the entire action,
including all answers that the continuation might request.

## Main definitions

* `runIndexedAction` evaluates the output word with the continuation fixed.

## Main results

* `exists_runIndexedAction_eq` repairs any output word for at most `2 * w + 2` gates per
  disagreement plus eight gates, where `w` is the address width.

This is an original finite bound.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {ι : Type*} {w m : ℕ} (code : ι ↪ BitString w) (halt value : BitString m)
  (resume : ι → BooleanFunction m → Bool)

/-- The action at address `code i` answers queries on an `m`-bit suffix. A true halt bit
returns the payload bit immediately. Otherwise the continuation sees the whole local action. -/
@[expose] def runIndexedAction (f : BooleanFunction (w + m)) (i : ι) : Bool :=
  let act := fun z => f (Fin.append (code i) z)
  if act halt then act value else resume i act

private theorem exists_addressTest [DecidableEq ι] (s : Finset ι) :
    ∃ test : BooleanFunction (w + m),
      (∀ i (z : BitString m), test (Fin.append (code i) z) = decide (i ∈ s)) ∧
      complexity interpretation (single test) ≤ #s * (2 * w + 2) + 1 := by
  obtain ⟨test, htest, hcost⟩ := Synthesis.exists_exists_mem (s := inputs (w + m)) s
    (fun i x => decide ((fun j => x (Fin.castAdd m j)) = code i)) (le_refl #s)
    (fun i _ => synthesis_minterm (Fin.castAdd m) (code i))
  refine ⟨test, fun i z => Bool.eq_iff_iff.mpr ?_, hcost.complexity_le⟩
  rw [htest]
  simp

private theorem exists_haltLiteral (hne : halt ≠ value) :
    ∃ lit : BooleanFunction (w + m),
      (∀ x : BitString w, lit (Fin.append x halt) = true ∧ lit (Fin.append x value) = false) ∧
      complexity interpretation (single lit) ≤ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hin : (fun x : BitString (w + m) => x (Fin.natAdd w k)) ∈ inputs (w + m) :=
    ⟨Fin.natAdd w k, rfl⟩
  exact ⟨_, fun x => by simp [Ne.symm hk], (Synthesis.literal hin (halt k)).complexity_le⟩

variable [Fintype ι]

/-- Any target word can be produced by changing the action at the disagreeing addresses.
The cost counts the original circuit once, even for an adaptive continuation. -/
theorem exists_runIndexedAction_eq (hne : halt ≠ value) (f : BooleanFunction (w + m))
    (y : ι → Bool) :
    ∃ g : BooleanFunction (w + m), runIndexedAction code halt value resume g = y ∧
      complexity interpretation (single g) ≤ complexity interpretation (single f) +
        hammingDist (runIndexedAction code halt value resume f) y * (2 * w + 2) + 8 := by
  classical
  let E := univ.filter fun i => runIndexedAction code halt value resume f i ≠ y i
  obtain ⟨neg, hn, cn⟩ := exists_addressTest (m := m) code (E.filter fun i => y i = false)
  obtain ⟨pos, hp, cp⟩ := exists_addressTest (m := m) code (E.filter fun i => ¬ y i = false)
  obtain ⟨lit, hl, cl⟩ := exists_haltLiteral (w := w) halt value hne
  refine ⟨fun x => if neg x then lit x else f x || pos x, ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ E
    · cases hy : y i <;> simp [runIndexedAction, hn, hp, hi, hy, (hl _).1, (hl _).2]
    · have hf : runIndexedAction code halt value resume f i = y i := by simpa [E] using hi
      simpa [runIndexedAction, hn, hp, hi] using hf
  · have hcard := congrArg (fun k => k * (2 * w + 2))
      (card_filter_add_card_filter_not (s := E) fun i => y i = false)
    simp only [Nat.add_mul] at hcard
    refine (complexity_ite_le neg lit (fun x => f x || pos x)).trans ?_
    change _ ≤ complexity interpretation (single f) + #E * (2 * w + 2) + 8
    have := complexity_or_le f pos
    omega

-- With one address bit and one suffix bit, the two projections produce the two constant
-- words. One projection resumes on just one address and the other always resumes.
private example (f : BooleanFunction 2) (hf : complexity interpretation (single f) ≤ 0) :
    runIndexedAction (Function.Embedding.refl (BitString 1)) (fun _ : Fin 1 => false)
      (fun _ => true) (fun _ act => !act (fun _ => true)) f ≠ fun i => i 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, f = fun x => x j := by
    by_contra! h
    have : 1 ≤ complexity interpretation (single f) := one_le_complexity_single h
    omega
  intro heq
  by_cases hj : j = 0
  · subst j
    exact Bool.false_ne_true (congrFun heq (fun _ => false)).symm
  · obtain rfl : j = 1 := by omega
    exact Bool.false_ne_true (congrFun heq (fun _ => true))

end Cslib.Circuits.Boolean
