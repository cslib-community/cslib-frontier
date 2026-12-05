/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The step map of a netlist as a Boolean circuit

For fixed inputs `u`, the step map `N.step u : BitString regs → BitString regs` of a netlist is
computed by a circuit of CSLib's De Morgan basis (`Cslib.Circuits.Boolean.signature`: `NOT`,
`AND`, `OR` and the two constants) with at most `4 g + 2` gates, for `g` gates of the netlist
(`Cslib.Digital.Netlist.exists_circuit_step`): an `XOR` or `XNOR` gate takes four De Morgan
gates, any other gate one, and the inputs `u` and the reads beyond the last signal are the two
constants. This is the form of step map that the iteration library
`Cslib.Circuits.Boolean.Iteration` takes, so its results about iterates (such as
`Cslib.Circuits.Boolean.Iteration.fixed_power`) apply to `(N.step u)^[t]`.

The construction is by induction on the gates, through CSLib's `Cslib.Circuits.Synthesis`;
the netlist need not be well formed.

## Main results

* `Cslib.Digital.Netlist.exists_circuit_step`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

open Cslib.Circuits

variable {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}

private theorem synth_not (hf : f ∈ s) :
    Synthesis Boolean.interpretation s {fun x => !f x} 4 :=
  ((Synthesis.of_mem (I := Boolean.interpretation) hf).unary Boolean.Op.not).mono subset_rfl
    subset_rfl (by omega)

private theorem synth_and (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x && g x} 4 :=
  ((Synthesis.of_mem (I := Boolean.interpretation) hf).binary (Synthesis.of_mem hg)
    Boolean.Op.and).mono subset_rfl subset_rfl (by omega)

private theorem synth_or (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x || g x} 4 :=
  ((Synthesis.of_mem (I := Boolean.interpretation) hf).binary (Synthesis.of_mem hg)
    Boolean.Op.or).mono subset_rfl subset_rfl (by omega)

private theorem synth_xor (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x ^^ g x} 4 := by
  have hor := (Synthesis.of_mem (I := Boolean.interpretation) hf).binary (Synthesis.of_mem hg)
    Boolean.Op.or
  have hand := (Synthesis.of_mem (I := Boolean.interpretation) hf).binary (Synthesis.of_mem hg)
    Boolean.Op.and
  have h := hor.binary (hand.unary Boolean.Op.not) Boolean.Op.and
  refine h.mono subset_rfl (Set.singleton_subset_iff.2 (Set.mem_singleton_iff.2 ?_)) le_rfl
  funext x
  change (f x ^^ g x) = ((f x || g x) && !(f x && g x))
  cases f x <;> cases g x <;> rfl

private theorem synth_xnor (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => !(f x ^^ g x)} 4 := by
  have hor := (Synthesis.of_mem (I := Boolean.interpretation) hf).binary (Synthesis.of_mem hg)
    Boolean.Op.or
  have hand := (Synthesis.of_mem (I := Boolean.interpretation) hf).binary (Synthesis.of_mem hg)
    Boolean.Op.and
  have h := hand.binary (hor.unary Boolean.Op.not) Boolean.Op.or
  refine h.mono subset_rfl (Set.singleton_subset_iff.2 (Set.mem_singleton_iff.2 ?_)) le_rfl
  funext x
  change (!(f x ^^ g x)) = ((f x && g x) || !(f x || g x))
  cases f x <;> cases g x <;> rfl

/-- The functions of all signal numbers of `E`, as functions of the state; a number beyond the
end gives the constant `false`. -/
private def signalFns (E : (Fin n → Bool) → List Bool) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun j x => (E x).getD j false

private theorem synth_gate (E : (Fin n → Bool) → List Bool) (m : ℕ)
    (hlen : ∀ x, (E x).length = m) (op : Op) (args : List ℕ) :
    Synthesis Boolean.interpretation (signalFns E)
      {fun x => interpretation op fun a => args[a.val]?.elim false ((E x).getD · false)} 4 := by
  have h (i : ℕ) : (fun x => args[i]?.elim false ((E x).getD · false)) ∈ signalFns E := by
    cases args[i]? with
    | none =>
      exact ⟨m, funext fun x => List.getD_eq_default (E x) false (by rw [hlen x])⟩
    | some w => exact ⟨w, rfl⟩
  cases op with
  | not => exact synth_not (h 0)
  | and => exact synth_and (h 0) (h 1)
  | or => exact synth_or (h 0) (h 1)
  | xor => exact synth_xor (h 0) (h 1)
  | xnor => exact synth_xnor (h 0) (h 1)

private theorem synth_evalCode (gs : List (Op × List ℕ)) :
    ∀ (E : (Fin n → Bool) → List Bool) (m c : ℕ), (∀ x, (E x).length = m) →
      Synthesis Boolean.interpretation (Circuits.inputs n) (signalFns E) c →
      Synthesis Boolean.interpretation (Circuits.inputs n)
        (signalFns fun x => evalCode interpretation false (E x) gs) (c + 4 * gs.length) := by
  induction gs with
  | nil => exact fun _ _ _ _ h => h
  | cons g gs ih =>
    intro E m c hlen h
    obtain ⟨op, args⟩ := g
    have h' := h.comp ((synth_gate E m hlen op args).mono Set.subset_union_right subset_rfl le_rfl)
    have := ih (fun x => evalCodeStep interpretation false (E x, (op, args))) (m + 1) (c + 4)
      (fun x => by simp [evalCodeStep, hlen x]) (h'.mono subset_rfl ?_ le_rfl)
    · rw [List.length_cons, show c + 4 * (gs.length + 1) = c + 4 + 4 * gs.length by ring]
      exact this
    rintro _ ⟨j, rfl⟩
    by_cases h1 : j < m
    · refine Or.inl ⟨j, funext fun x => ?_⟩
      simp only [evalCodeStep, List.getD_append_singleton, hlen, h1, ↓reduceIte]
    by_cases h2 : j = m
    · refine Or.inr (funext fun x => ?_)
      subst h2
      simp only [evalCodeStep, List.getD_append_singleton, hlen, lt_irrefl, ↓reduceIte]
    · refine Or.inl ⟨m, funext fun x => ?_⟩
      simp only [evalCodeStep, List.getD_append_singleton, hlen, h1, h2, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by rw [hlen])]

/-- **The step map is a Boolean circuit**: for fixed inputs `u`, a De Morgan circuit with at
most `4 g + 2` gates computes `N.step u`, for `g` gates of the netlist. -/
theorem exists_circuit_step (N : Netlist) (u : BitString N.inputs) :
    ∃ c : Circuit Boolean.signature N.regs N.regs,
      c.Computes Boolean.interpretation (N.step u) ∧ c.size ≤ 4 * N.gates.length + 2 := by
  have hconst (b : Bool) :
      Synthesis Boolean.interpretation (Circuits.inputs N.regs) {fun _ => b} 1 :=
    Synthesis.nullary (I := Boolean.interpretation) (Boolean.Op.const b) rfl
  have h0 := ((Synthesis.of_subset (subset_refl (Circuits.inputs N.regs))).union
    ((hconst false).union (hconst true))).mono subset_rfl
      (t' := signalFns fun x => List.ofFn u ++ List.ofFn x) ?_ (le_refl 2)
  · obtain ⟨c, hc, hsize⟩ := (synth_evalCode N.gates _ (N.inputs + N.regs) _
      (fun x => by simp) h0).mono
      subset_rfl (t' := Set.range fun (i : Fin N.regs) x => N.step u x i)
      (by rintro _ ⟨i, rfl⟩; exact ⟨N.next.getD i 0, rfl⟩) le_rfl |>.exists_circuit_outputs
    exact ⟨c, hc, by omega⟩
  rintro _ ⟨j, rfl⟩
  simp only [List.getD_ofFn_append]
  split_ifs with h1 h2
  · cases u ⟨j, h1⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨⟨j - N.inputs, h2⟩, rfl⟩
  · exact Or.inr (Or.inl rfl)

end Cslib.Digital.Netlist
