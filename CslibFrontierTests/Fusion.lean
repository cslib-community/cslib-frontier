/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Fusion.Boolean
import CslibFrontier.Computability.Circuit.Fusion.Consistency
import CslibFrontier.Computability.Circuit.Fusion.Semifilter
import CslibFrontier.Computability.Circuit.SumOfTerms.Coverage
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Fusion, support-coverage, semifilter, and Boolean-client tests

Consolidated executable and boundary tests covering:
* Support-coverage lower bounds, unused/reused gates, nonuniform witness masses, empty/universal
  cover boundaries (`0` vs `⊤`).
* Semifilter covers: ultra semifilters without intersection closure, empty/full targets, unopposed
  witnesses (`⊤`), and exact vs inexact consistency on three-bit conjunction.
* Boolean monotone complexity: conjunction (`1`), negative supplied literals (`⊤` vs `0`), shared
  outputs, and empty assignment domains requiring a syntactic output gate (`1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Fusion

open Cslib.Circuits

private def nonemptySets {U : Type*} [Nonempty U] : Fusion.Semifilter U where
  toFun s := s.Nonempty
  monotone' _ _ h hs := hs.mono h
  map_top' := by simp
  map_bot' := by simp

private def pointFilter {U : Type*} (x : U) : Fusion.Semifilter U where
  toFun s := x ∈ s
  monotone' _ _ h hx := h hx
  map_top' := rfl
  map_bot' := rfl

private theorem positive_cover {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {P : Fusion.Semifilter ↥(targetᶜ) → Prop}
    (w : Fusion.SemifilterWitness target input P) (c : Fusion.PairCover target input P) :
    1 ≤ c.pairs.length := by
  by_contra h
  have hempty : c.pairs = [] := List.length_eq_zero_iff.mp (by lia)
  exact c.isCover w (by simp [hempty])

/-! ### 1. Support-coverage and weighted witness bounds -/

section SupportCoverage

open SumOfTerms

private def pairs (t : ℕ) : Finset ℕ := {2 * t, 2 * t + 1}

private def shared : Circuit (signature ℕ) 1 4 :=
  ⟨(((((Program.empty : Program (signature ℕ) 1 0).gate ⟨.term 0, Fin.elim0⟩).gate
      ⟨.term 1, Fin.elim0⟩).gate ⟨.add, ![.gate 0, .gate 1]⟩).gate
      ⟨.add, ![.gate 2, .gate 0]⟩).gate ⟨.term 0, Fin.elim0⟩,
    ![.gate 3, .gate 0, .gate 3, .input 0]⟩

private def freeEmpty : Circuit (signature ℕ) 0 1 :=
  ⟨Program.empty.gate ⟨.term 0, Fin.elim0⟩, fun _ => .gate 0⟩

-- Reused/unused gates, free nullary empty range, and disjointness failure.
example :
    shared.size = 5 ∧
    shared.program.cost termCost = 3 ∧
    shared.program.cost addCost = 2 ∧
    shared.eval (supportInterpretation pairs) ![{99}] =
      ![{0, 1, 2, 3}, {0, 1}, {0, 1, 2, 3}, {99}] ∧
    freeEmpty.size = 1 ∧ freeEmpty.program.cost (dictionaryCost id) = 0 ∧
    freeEmpty.eval (supportInterpretation Finset.range) Fin.elim0 0 = ∅ ∧
    (Circuit.id (signature ℕ) 1).eval (supportInterpretation pairs) ![{0}] 0 = {0} ∧
    (Circuit.id (signature ℕ) 1).program.cost termCost = 0 := by
  decide

private def localSupports (t : Fin 3) : Finset ℕ :=
  if t = 2 then {0, 1} else {t.val}

private def localOnly : Circuit (signature (Fin 3)) 0 2 :=
  ⟨((Program.empty : Program (signature (Fin 3)) 0 0).gate ⟨.term 0, Fin.elim0⟩).gate
      ⟨.term 1, Fin.elim0⟩,
    ![.gate 0, .gate 1]⟩

example : ((⟨.term 2, Fin.elim0⟩ : Fusion.Atom (signature (Fin 3)) (Finset ℕ)).failures
    (supportInterpretation localSupports) (fun t s => t ∉ s) {0, 1}).card = 2 ∧
    2 ≤ localOnly.program.cost termCost := by
  refine ⟨by rw [failures_support_term]; decide, ?_⟩
  apply Fusion.ceilDiv_card_le_circuit_cost localOnly (supportInterpretation localSupports)
    (fun t s => t ∉ s) {0, 1} Fin.elim0 (fun _ _ i => i.elim0) ?_
    termCost (by decide : 0 < 1) ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · have hlocal (a : Fusion.Atom (signature (Fin 3)) (Finset ℕ))
        (h : a.op = .term 0 ∨ a.op = .term 1) :
        (a.failures (supportInterpretation localSupports) (fun t s => t ∉ s) {0, 1}).card ≤ 1 := by
      rcases a with ⟨op, args⟩
      rcases h with rfl | rfl <;> rw [failures_support_term] <;> decide
    intro k
    dsimp only [localOnly] at k ⊢
    fin_cases k <;> apply hlocal <;> decide

private def sharedCover : Fusion.Cover (supportInterpretation pairs)
    (fun t : Fin 4 => fun s => t.val ∉ s) :=
  Fusion.Cover.ofProgram shared.program (supportInterpretation pairs)
    (fun t : Fin 4 => fun s => t.val ∉ s) ![{99}] (by decide)
    (fun t => ⟨.gate (3 : Fin 5), by fin_cases t <;> decide⟩)

private def mixedWeight : Op ℕ → ℕ
  | .add => 17
  | .term t => t + 2

example :
    sharedCover.size = 5 ∧
    sharedCover.atoms (0 : Fin 5) = sharedCover.atoms (4 : Fin 5) ∧
    sharedCover.cost mixedWeight = 41 := by
  refine ⟨rfl, ?_, ?_⟩
  · apply congrArg (fun args => (⟨.term 0, args⟩ : Fusion.Atom (signature ℕ) (Finset ℕ)))
    exact Subsingleton.elim _ _
  · rw [sharedCover, Fusion.Cover.cost_ofProgram]
    decide

private def weightedSupports : Fin 4 → Finset (Fin 4) := ![{0, 1}, {2}, {0, 3}, {1, 3}]
private def witnessMass (t : Fin 4) : ℕ := if t = 2 then 2 else 1

private def threeTerms : Circuit (signature (Fin 4)) 0 1 :=
  ⟨(((((Program.empty : Program (signature (Fin 4)) 0 0).gate ⟨.term 0, Fin.elim0⟩).gate
      ⟨.term 1, Fin.elim0⟩).gate ⟨.term 2, Fin.elim0⟩).gate
      ⟨.add, ![.gate 0, .gate 1]⟩).gate ⟨.add, ![.gate 3, .gate 2]⟩,
    fun _ => .gate 4⟩

-- Weighted lower bound beats unweighted counting (3 vs 2).
example :
    ∑ t : Fin 4, witnessMass t = 5 ∧
    (∀ samples : Finset (Fin 4), ∃ t : Fin 4,
      samples.card ≤ 2 * (samples ∩ weightedSupports t).card) ∧
    threeTerms.eval (supportInterpretation weightedSupports) Fin.elim0 0 = Finset.univ ∧
    threeTerms.program.cost termCost = 3 := by
  decide

example (c : Circuit (signature (Fin 4)) 0 1)
    (hc : Finset.univ ⊆ c.eval (supportInterpretation weightedSupports) Fin.elim0 0) :
    3 ≤ c.program.cost termCost := by
  have h := ceilDiv_sum_le_termCost c weightedSupports Fin.elim0 Finset.univ witnessMass
    (fun i => i.elim0) 0 hc two_pos (fun t => by revert t; decide)
  change 3 ≤ _ at h
  exact h

-- Empty witness types admit an empty cover (`0`), and a universally true predicate has no cover.
example :
    Fusion.coverComplexity (supportInterpretation pairs) (fun t : Empty => t.elim) termCost = 0 ∧
    Fusion.coverComplexity (supportInterpretation pairs) (fun _ : Unit => fun _ => True)
      termCost = ⊤ := by
  refine ⟨nonpos_iff_eq_zero.mp (Fusion.coverComplexity_le
      (⟨0, Fin.elim0, fun t => t.elim⟩ : Fusion.Cover (supportInterpretation pairs)
        (fun t : Empty => t.elim)) termCost),
    top_le_iff.mp (Fusion.le_coverComplexity_iff.mpr fun c =>
      (c.isCover () (fun _ _ => trivial)).elim)⟩

end SupportCoverage

/-! ### 2. Semifilter covers and exact consistency -/

section Semifilter

open Fusion

private theorem nonemptySets_isUltra {U : Type*} [Nonempty U] :
    (nonemptySets : Semifilter U).IsUltra := by
  classical
  intro s
  by_cases h : s.Nonempty
  · exact Or.inl h
  · exact Or.inr ⟨Classical.arbitrary U, fun hx => h ⟨_, hx⟩⟩

private theorem no_semifilter {U : Type*} [IsEmpty U] (F : Semifilter U) : False :=
  F.not_apply_empty ((show (Set.univ : Set U) = ∅ from
    Set.univ_eq_empty_iff.mpr inferInstance) ▸ F.apply_univ)

private abbrev sfTarget : Set (Fin 3) := {0}
private abbrev sfInputs : Fin 2 → Set (Fin 3) := ![{0, 1}, {0, 2}]

private instance : Nonempty ↥(sfTargetᶜ) := ⟨⟨1, by decide⟩⟩

private def sfWitness : SemifilterWitness sfTarget sfInputs Semifilter.IsUltra where
  point := ⟨0, by decide⟩
  filter := nonemptySets
  admissible_filter := nonemptySets_isUltra
  above i _ := by
    fin_cases i
    · exact ⟨⟨1, by decide⟩, Or.inr rfl⟩
    · exact ⟨⟨2, by decide⟩, Or.inr rfl⟩

private def sfShared : Circuit Monotone.signature 2 4 :=
  ⟨((((((Program.empty : Program Monotone.signature 2 0).gate
    ⟨.const false, Fin.elim0⟩).gate ⟨.const true, Fin.elim0⟩).gate
    ⟨.or, ![.input 0, .gate 0]⟩).gate ⟨.and, ![.gate 2, .input 1]⟩).gate
    ⟨.or, ![.gate 3, .gate 0]⟩).gate ⟨.and, ![.gate 2, .input 1]⟩,
    ![.gate 4, .gate 4, .gate 3, .input 0]⟩

private theorem sfShared_eval : sfShared.eval (Monotone.setInterpretation (Fin 3)) sfInputs 0 =
    sfTarget := by
  change (sfInputs 0 ∪ ∅) ∩ sfInputs 1 ∪ ∅ = sfTarget
  ext x
  fin_cases x <;> simp

private def sfExtracted : PairCover sfTarget sfInputs :=
  PairCover.ofCircuit sfShared sfInputs 0 sfShared_eval

-- Cover extraction retains repeated unused AND gates (`length = 2`) and drops free constants/ORs.
example :
    sfShared.size = 6 ∧
    sfShared.program.cost Monotone.andCost = 2 ∧
    sfExtracted.pairs.length = 2 ∧
    pairCoverComplexity (∅ : Set (Fin 3)) sfInputs = 0 ∧
    pairCoverComplexity (Set.univ : Set (Fin 3)) sfInputs = 0 := by
  refine ⟨rfl, by decide, PairCover.length_ofCircuit _ _ _ _,
    le_antisymm (pairCoverComplexity_le (target := (∅ : Set (Fin 3))) (input := sfInputs)
      ⟨[], fun w _ => w.point.property.elim⟩) zero_le, ?_⟩
  let : IsEmpty ↥((Set.univ : Set (Fin 3))ᶜ) := ⟨fun x => x.property trivial⟩
  exact le_antisymm (pairCoverComplexity_le ⟨[], fun w _ => no_semifilter w.filter⟩) zero_le

private def unopposed : SemifilterWitness sfTarget (Fin.elim0 : Fin 0 → Set (Fin 3)) where
  point := ⟨0, by decide⟩
  filter := pointFilter ⟨1, by decide⟩
  admissible_filter := trivial
  above i := i.elim0

example :
    (1 : ℕ∞) ≤ pairCoverComplexity sfTarget sfInputs Semifilter.IsUltra ∧
    ecomplexityFrom (Monotone.setInterpretation (Fin 3)) Monotone.andCost
      (fun _ : Unit => ![sfTarget]) (fun _ : Unit => (Fin.elim0 : Fin 0 → Set (Fin 3))) = ⊤ := by
  refine ⟨le_pairCoverComplexity_iff.mpr fun c => by exact_mod_cast positive_cover sfWitness c,
    top_le_iff.mp ?_⟩
  refine le_trans ?_ (pairCoverComplexity_le_ecomplexityFrom
    (fun _ : Unit => (Fin.elim0 : Fin 0 → Set (Fin 3)))
    (fun _ : Unit => ![sfTarget]) () 0 (fun _ => True))
  exact le_pairCoverComplexity_iff.mpr fun c => (c.isCover unopposed fun _ _ ha hb => ⟨ha, hb⟩).elim

-- Exact vs inexact semifilter consistency on 3-bit conjunction.
private abbrev conj3Target : Set (Fin 3 → Bool) := {x | ∀ i, x i = true}
private abbrev conj3Point : conj3Target := ⟨fun _ => true, fun _ => rfl⟩
private abbrev conj3Inputs : Fin (3 + 3) → Set (Fin 3 → Bool) :=
  Fin.append (fun i => {x | x i = true}) (fun i => {x | x i = false})

private def generated : Semifilter ↥(conj3Targetᶜ) where
  toFun s := ∃ i : Fin 3, ∀ x : ↥(conj3Targetᶜ), x.val i = true → x ∈ s
  monotone' _ _ h hs := hs.imp fun _ hi x hx => h (hi x hx)
  map_top' := by simp
  map_bot' := propext (by
    change (∃ i : Fin 3, ∀ x : ↥(conj3Targetᶜ), x.val i = true → False) ↔ False
    decide)

private theorem generated_consistent :
    generated.IsConsistentWith Subtype.val conj3Point.val := by
  change ∀ (i : Fin 3) (b : Bool),
    (∃ j : Fin 3, ∀ x : ↥(conj3Targetᶜ), x.val j = true → x.val i = b) ↔ true = b
  decide

private def exactWitness : SemifilterWitness conj3Target conj3Inputs where
  point := conj3Point
  filter := generated
  admissible_filter := trivial
  above i h := by fin_cases i <;> exact (generated_consistent _ _).mpr h

private instance : Nonempty ↥(conj3Targetᶜ) := ⟨⟨fun _ => false, by decide⟩⟩

private def inexactWitness : SemifilterWitness conj3Target conj3Inputs where
  point := conj3Point
  filter := nonemptySets
  admissible_filter := trivial
  above i h := by
    change ∃ x : ↥(conj3Targetᶜ), x.val ∈ conj3Inputs i
    fin_cases i
    · exact ⟨⟨![true, false, false], by decide⟩, rfl⟩
    · exact ⟨⟨![false, true, false], by decide⟩, rfl⟩
    · exact ⟨⟨![false, false, true], by decide⟩, rfl⟩
    all_goals exact (Bool.noConfusion h)

example : exactWitness.IsExact ∧ ¬ inexactWitness.IsExact := by
  refine ⟨fun i => by fin_cases i <;> exact generated_consistent _ _, fun h => ?_⟩
  exact Bool.noConfusion ((h 3).mp ⟨⟨fun _ => false, by decide⟩, rfl⟩)

end Semifilter

/-! ### 3. Boolean monotone complexity boundaries -/

section BooleanClients

open Fusion

private abbrev literals (x : Fin 2 → Bool) : Fin (2 + 2) → Bool :=
  Fin.append x (fun i => !x i)

private def boolShared : Circuit Monotone.signature 4 4 :=
  ⟨((((((Program.empty : Program Monotone.signature 4 0).gate
    ⟨.const false, Fin.elim0⟩).gate ⟨.const true, Fin.elim0⟩).gate
    ⟨.or, ![.input 0, .gate 0]⟩).gate ⟨.and, ![.gate 2, .input 3]⟩).gate
    ⟨.or, ![.gate 3, .gate 0]⟩).gate ⟨.and, ![.gate 2, .input 3]⟩,
    ![.gate 4, .gate 4, .gate 3, .input 1]⟩

private def boolMixedWeight : Monotone.Op → ℕ
  | .const false => 2
  | .const true => 3
  | .or => 5
  | .and => 7

example :
    (([![false, false], ![false, true], ![true, false], ![true, true]] :
        List (Fin 2 → Bool)).map
          (fun x => List.ofFn (boolShared.eval Monotone.interpretation (literals x))),
      boolShared.size, boolShared.program.cost Monotone.andCost,
      boolShared.program.cost boolMixedWeight) =
    ([[false, false, false, false], [false, false, false, true],
      [true, true, true, false], [false, false, false, true]], 6, 2, 29) := by
  decide

private def negationWitness : SemifilterWitness {x : Bool | (!x) = true}
    (fun _ : Fin 1 => {x | x = true}) where
  point := ⟨false, rfl⟩
  filter := pointFilter ⟨true, by decide⟩
  admissible_filter := trivial
  above _ h := (Bool.false_ne_true h).elim

-- Raw positive inputs cannot compute negation (`⊤`), while supplying the negative literal is free.
example :
    ecomplexityFrom Monotone.interpretation Monotone.andCost
      (fun x : Bool => ![!x]) (fun x => ![x]) = ⊤ ∧
    ecomplexityFrom Monotone.interpretation Monotone.andCost
      (fun x : Bool => ![!x]) (fun x => ![x, !x]) = 0 := by
  refine ⟨top_le_iff.mp ?_, ?_⟩
  · refine le_trans ?_ (by simpa using
      pairCoverComplexity_le_ecomplexityFrom_bool (fun x : Bool => ![x]) (fun x => ![!x]) 0)
    exact le_pairCoverComplexity_iff.mpr fun c =>
      (c.isCover negationWitness fun _ _ ha hb => ⟨ha, hb⟩).elim
  · simpa only [Function.comp_def, Matrix.cons_fin_one, Matrix.cons_val_one] using
      ecomplexityFrom_wiring (I := Monotone.interpretation) (cost := Monotone.andCost)
        (fun x : Bool => ![x, !x]) (fun _ : Fin 1 => 1)

-- Empty assignment domains still require a circuit that has an output wire (`1`).
example : ecomplexityFrom Monotone.interpretation (fun _ => 1)
    (fun x : Empty => (x.elim : Fin 1 → Bool)) (fun x => (x.elim : Fin 0 → Bool)) = 1 := by
  apply le_antisymm (ecomplexityFrom_le_of_computesFrom
    (Circuit.oneGate (σ := Monotone.signature) (.const false) Fin.elim0) (fun x => x.elim))
  refine le_ecomplexityFrom_iff.mpr fun ⟨p, outputs⟩ _ => ?_
  cases p with
  | empty => cases outputs 0 with
    | input i => exact i.elim0
    | gate i => exact i.elim0
  | gate p _ => exact_mod_cast Nat.le_add_left 1 (p.cost fun _ => 1)

end BooleanClients

end CslibFrontierTests.Fusion
