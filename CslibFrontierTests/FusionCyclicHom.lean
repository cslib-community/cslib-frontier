/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Fusion.Composition
import CslibFrontier.Computability.Circuit.Fusion.Counting
import CslibFrontier.Computability.Circuit.Fusion.Cyclic
import CslibFrontier.Computability.Circuit.Fusion.Homomorphism
import CslibFrontier.Computability.Circuit.Fusion.Simulation
import CslibFrontier.Computability.Circuit.SumOfTerms.Basic
import Mathlib.Tactic.FinCases

/-!
# Cyclic circuit, homomorphism transport, and simulation Fusion tests

Consolidated executable and boundary tests covering:
* Cyclic circuits: unsupported feedback has empty least fixed point (even though `Set.univ` is a
  fixed point), supported feedback computes intersections while charging unused self-loops,
  unrepresentable negation has cyclic complexity `⊤`, and synchronous step evaluation.
* Homomorphism transport: source complexity strictly drops under a noninjective map, cover
  complexity strictly drops even under an injective map (`scale 2`), and repeated unused atoms stay
  charged under `Cover.map`.
* Composition and simulation transport: atom ordering, unused gadget atoms, local vs global gadget
  bounds, and model-mismatch counterexamples.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FusionCyclicHom

open Cslib.Circuits

/-! ### 1. Cyclic circuit semantics and fixed-point boundaries -/

section Cyclic

open Fusion

private abbrev unsupported : CyclicCircuit Monotone.signature 0 1 :=
  ⟨![⟨.or, ![.gate 0, .gate 0]⟩], ![.gate 0]⟩

-- Unsupported feedback has empty least solution, even though `Set.univ` is also a fixed point.
example {U : Type*} :
    unsupported.eval (Monotone.setInterpretation U) Monotone.setInterpretation_mono Fin.elim0 =
      ![∅] ∧
    unsupported.step (Monotone.setInterpretation U) Monotone.setInterpretation_mono Fin.elim0
      (fun _ => Set.univ) = fun _ => Set.univ := by
  refine ⟨?_, ?_⟩
  · have h := unsupported.evalGates_le (Monotone.setInterpretation U)
      Monotone.setInterpretation_mono Fin.elim0 (state := ⊥)
      (by intro i; fin_cases i; exact Set.union_subset Set.Subset.rfl Set.Subset.rfl)
    have heq := le_antisymm h bot_le
    simp only [CyclicCircuit.eval, heq]
    funext i; fin_cases i; rfl
  · funext i; fin_cases i; exact Set.union_self _

private abbrev feedback : CyclicCircuit Monotone.signature 2 4 :=
  ⟨![⟨.or, ![.input 0, .gate 1]⟩, ⟨.and, ![.input 1, .gate 0]⟩,
      ⟨.and, ![.gate 2, .gate 2]⟩],
    ![.gate 1, .gate 0, .gate 1, .input 1]⟩

private theorem feedback_values {U : Type*} (A B : Set U) :
    feedback.evalGates (Monotone.setInterpretation U) Monotone.setInterpretation_mono ![A, B] =
      ![A, B ∩ A, ∅] := by
  let values := feedback.evalGates (Monotone.setInterpretation U)
    Monotone.setInterpretation_mono ![A, B]
  have h0 : A ∪ values 1 = values 0 :=
    feedback.evalGates_fixed _ Monotone.setInterpretation_mono ![A, B] 0
  have h1 : B ∩ values 0 = values 1 :=
    feedback.evalGates_fixed _ Monotone.setInterpretation_mono ![A, B] 1
  have hA : A ⊆ values 0 := by rw [← h0]; exact Set.subset_union_left
  apply le_antisymm
  · apply feedback.evalGates_le
    intro i; fin_cases i
    · exact Set.union_subset Set.Subset.rfl Set.inter_subset_right
    · exact Set.Subset.rfl
    · exact Set.inter_subset_left
  · intro i; fin_cases i
    · exact hA
    · change B ∩ A ⊆ values 1; rw [← h1]; exact Set.inter_subset_inter Set.Subset.rfl hA
    · exact Set.empty_subset _

private theorem feedback_eval {U : Type*} (A B : Set U) :
    feedback.eval (Monotone.setInterpretation U) Monotone.setInterpretation_mono ![A, B] =
      ![B ∩ A, A, B ∩ A, B] := by
  simp only [CyclicCircuit.eval, feedback_values]
  funext i; fin_cases i <;> rfl

example {U : Type*} (A B : Set U) :
    feedback.cost Monotone.andCost = 2 ∧
      (PairCover.ofCyclicCircuit feedback ![A, B] 0
        (congrFun (feedback_eval A B) 0)).pairs.length = 2 := by
  refine ⟨by decide, ?_⟩
  rw [PairCover.length_ofCyclicCircuit]
  decide

private def negationWitness : SemifilterWitness {x : Bool | x = false}
    (fun _ : Fin 1 => {x | x = true}) where
  point := ⟨false, rfl⟩
  filter :=
    { toFun := fun s => (⟨true, by decide⟩ : ↥({x : Bool | x = false}ᶜ)) ∈ s
      monotone' := fun _ _ h hx => h hx
      map_top' := rfl
      map_bot' := rfl }
  admissible_filter := trivial
  above _ h := (Bool.false_ne_true h).elim

example : CyclicCircuit.ecomplexityFrom (Monotone.setInterpretation Bool)
    Monotone.setInterpretation_mono Monotone.andCost
      (fun _ : Unit => ![{x | x = false}]) (fun _ => ![{x | x = true}]) = ⊤ := by
  apply top_le_iff.mp
  apply le_trans _ (pairCoverComplexity_le_cyclic_ecomplexityFrom
    (fun _ : Unit => ![{x : Bool | x = true}]) (fun _ => ![{x | x = false}]) () 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_fin_one]
  refine le_pairCoverComplexity_iff.mpr fun c => (c.isCover negationWitness ?_).elim
  exact fun _ _ ha hb => ⟨ha, hb⟩

private theorem bool_mono (op : Monotone.Op) : Monotone (Monotone.interpretation op) :=
  fun _ _ h => Monotone.interpretation_mono op h

-- Three concrete synchronous steps on `feedback`.
example :
    (List.ofFn fun i : Fin 4 =>
      let x : Fin 2 → Bool := ![i.val / 2 == 1, i.val % 2 == 1]
      List.ofFn ((feedback.step Monotone.interpretation bool_mono x)^[3] (fun _ => false))) =
    [[false, false, false], [false, false, false], [true, false, false], [true, true, false]] := by
  decide

end Cyclic

/-! ### 2. Homomorphism transport separations -/

section Homomorphism

open SumOfTerms Fusion

private abbrev natAddition : Interpretation (signature Empty) ℕ := interpretation Empty.elim

private def scale (k : ℕ) : Homomorphism natAddition natAddition where
  map n := k * n
  homomorphic op args := by
    cases op with
    | add => exact Nat.mul_add k (args 0) (args 1)
    | term t => exact t.elim

private def missingTarget (b : Bool) : Fin 1 → ℕ := fun _ => if b then 1 else 0
private def zeroSources (_ : Bool) : Fin 1 → ℕ := fun _ => 0

private theorem missing_complexity :
    ecomplexityFrom natAddition addCost missingTarget zeroSources = ⊤ :=
  ecomplexityFrom_eq_top_of_fiber_collision (x := false) (y := true) rfl (by decide)

-- Noninjective `scale 0` collapses `⊤` to `0`; injective `scale 2` preserves `⊤`.
example :
    ecomplexityFrom natAddition addCost (fun x => (scale 0).map ∘ missingTarget x)
      (fun x => (scale 0).map ∘ zeroSources x) <
      ecomplexityFrom natAddition addCost missingTarget zeroSources ∧
    ecomplexityFrom natAddition addCost (fun x => (scale 2).map ∘ missingTarget x)
      (fun x => (scale 2).map ∘ zeroSources x) = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [missing_complexity]
    have h0 : ecomplexityFrom natAddition addCost (fun x => (scale 0).map ∘ missingTarget x)
        (fun x => (scale 0).map ∘ zeroSources x) = 0 := by
      simp only [scale, Function.comp_def, Nat.zero_mul]
      exact ecomplexityFrom_self (I := natAddition) (fun _ : Bool => fun _ : Fin 1 => 0)
    rw [h0]
    exact ENat.natCast_lt_top 0
  · rw [ecomplexityFrom_map_eq (scale 2) (by intro a b h; change 2 * a = 2 * b at h; lia)]
    exact missing_complexity

private def isOne (_ : Unit) (n : ℕ) : Prop := n = 1

private def oneCover : Cover natAddition isOne where
  size := 1
  atoms _ := ⟨.add, ![1, 1]⟩
  isCover _ h :=
    (by decide : (2 : ℕ) ≠ 1) (h 0 (by
      change ∀ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 1
      decide))

-- Cover complexity strictly increases on pullback along injective `scale 2` (`1 < ⊤`).
example : coverComplexity natAddition isOne addCost <
    coverComplexity natAddition (fun t => isOne t ∘ (scale 2).map) addCost := by
  have hpull : coverComplexity natAddition (fun t => isOne t ∘ (scale 2).map) addCost = ⊤ := by
    apply top_le_iff.mp
    refine le_coverComplexity_iff.mpr fun c => (c.isCover () fun i => ?_).elim
    rcases c.atoms i with ⟨op, args⟩
    cases op with
    | add => intro hargs; have h := hargs 0; change 2 * args 0 = 1 at h; lia
    | term t => exact t.elim
  rw [hpull]
  exact (coverComplexity_le oneCover addCost).trans_lt (ENat.natCast_lt_top 1)

private def integerImage : Homomorphism (interpretation (id : ℕ → ℕ))
    (interpretation (fun n : ℕ => (n : ℤ))) where
  map n := n
  homomorphic op args := by
    cases op with
    | add => exact Int.natCast_add (args 0) (args 1)
    | term _ => rfl

private def homShared : Circuit (signature ℕ) 0 3 :=
  ⟨(((Program.empty : Program (signature ℕ) 0 0).gate
    ⟨.term 2, Fin.elim0⟩ |>.gate ⟨.term 3, Fin.elim0⟩).gate
    ⟨.add, ![.gate 0, .gate 1]⟩).gate ⟨.term 2, Fin.elim0⟩,
    ![.gate 2, .gate 0, .gate 2]⟩

private def belowFive (_ : Unit) (z : ℤ) : Prop := z < 5

private def homSharedCover : Cover (interpretation id) (fun t => belowFive t ∘ integerImage.map) :=
  Cover.ofProgram homShared.program (interpretation id) _ Fin.elim0 (fun _ i => i.elim0)
    (fun _ => ⟨.gate (2 : Fin 4), by change ¬(5 : ℤ) < 5; decide⟩)

private def homMixedWeight : Op ℕ → ℕ
  | .add => 7
  | .term n => n + 1

example :
    (List.ofFn (homShared.eval (interpretation (fun n : ℕ => (n : ℤ))) Fin.elim0),
      List.ofFn (fun k => List.ofFn ((homSharedCover.map integerImage).atoms k).arguments),
      (homSharedCover.map integerImage).size,
      (homSharedCover.map integerImage).cost homMixedWeight) =
    ([5, 2, 5], [[], [], [2, 3], []], 4, 17) := by
  decide

end Homomorphism

/-! ### 3. Composition and simulation transport -/

section Transport

open SumOfTerms

private def inner : Circuit (signature ℕ) 2 3 :=
  ⟨((Program.empty : Program (signature ℕ) 2 0).gate ⟨.add, ![.input 0, .input 1]⟩).gate
    ⟨.term 9, Fin.elim0⟩, ![.gate 0, .input 0, .gate 0]⟩

private def outer : Circuit (signature ℕ) 3 3 :=
  ⟨((Program.empty : Program (signature ℕ) 3 0).gate ⟨.add, ![.input 0, .input 2]⟩).gate
    ⟨.add, ![.gate 0, .input 1]⟩, ![.gate 0, .gate 1, .gate 0]⟩

private def atomView (a : Fusion.Atom (signature ℕ) ℕ) : Option ℕ × List ℕ :=
  (match a.op with | .add => none | .term t => some t, List.ofFn a.arguments)

private def implementation (op : Op ℕ) : Circuit (signature ℕ) op.arity 1 :=
  ⟨((Program.empty : Program (signature ℕ) op.arity 0).gate ⟨op, Wire.input⟩).gate
    ⟨.term 99, Fin.elim0⟩, fun _ => .gate 0⟩

private theorem implementation_computes (op : Op ℕ) :
    (implementation op).Computes (interpretation id) (single (interpretation id op)) := by
  intro x; funext o; fin_cases o; rfl

private def smallInputs (a : Fusion.Atom (signature ℕ) ℕ) : Prop :=
  ∀ i, a.arguments i ≤ 10

private instance (a : Fusion.Atom (signature ℕ) ℕ) : Decidable (smallInputs a) :=
  inferInstanceAs (Decidable (∀ i, a.arguments i ≤ 10))

private def wrongModel : Circuit (signature ℕ) 0 1 :=
  ⟨((Program.empty : Program (signature ℕ) 0 0).gate ⟨.term 20, Fin.elim0⟩).gate
    ⟨.add, fun _ => .gate 0⟩, fun _ => .gate 1⟩

example :
    List.ofFn (fun k => atomView
      (Fusion.programAtoms (outer.comp inner).program (interpretation id) ![2, 3] k)) =
      [(none, [2, 3]), (some 9, []), (none, [5, 5]), (none, [10, 2])] ∧
    (outer.comp inner).eval (interpretation id) ![2, 3] = ![10, 12, 10] ∧
    ((outer.comp inner).simulate implementation).size = 8 ∧
    ((outer.comp inner).simulate implementation).program.cost termCost = 5 ∧
    ¬ smallInputs (Fusion.programAtoms (implementation .add).program
      (interpretation id) ![99, 99] (0 : Fin 2)) ∧
    -- Model mismatch counterexample: local bound fails to transfer when interpretations disagree.
    (∀ k,
      let a := Fusion.programAtoms wrongModel.program (interpretation (fun _ => (0 : ℕ)))
        Fin.elim0 k
      ∀ j, smallInputs (Fusion.programAtoms (implementation a.op).program
        (interpretation id) a.arguments j)) ∧
    ¬ ∀ j, smallInputs (Fusion.programAtoms (wrongModel.simulate implementation).program
      (interpretation id) Fin.elim0 j) := by
  decide

example :
    (∀ j, smallInputs (Fusion.programAtoms
      ((outer.comp inner).simulate implementation).program (interpretation id) ![2, 3] j)) ∧
    ¬ ∀ j, (Fusion.programAtoms
      ((Circuit.oneGate (σ := signature ℕ) .add id).simulate implementation).program
        (interpretation id) ![2, 3] j).op ≠ .term 99 := by
  refine ⟨?_, fun h => ?_⟩
  · apply Fusion.forall_programAtoms_simulate (outer.comp inner) implementation
      implementation_computes ![2, 3] smallInputs
    decide
  · exact (Fusion.forall_programAtoms_simulate_iff
      (Circuit.oneGate (σ := signature ℕ) .add id).program implementation
      implementation_computes ![2, 3] (fun a => a.op ≠ .term 99)).mp h (0 : Fin 1) (1 : Fin 2) rfl

end Transport

end CslibFrontierTests.FusionCyclicHom
