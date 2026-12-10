/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.CSP.Affine
import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Problems.CSP.Constant
import CslibFrontier.Computability.Complexity.Problems.CSP.Horn
import CslibFrontier.Computability.Complexity.Problems.CSP.Majority
import CslibFrontier.Computability.Complexity.Problems.CSP.OneHot3
import CslibFrontier.Computability.Complexity.Problems.CSP.OneHot3.Hardness
import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT.Hardness
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSAT
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSAT.Tractable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.Table
import CslibFrontier.Logics.Propositional.CSP.Boolean.FiniteSignature
import CslibFrontier.Logics.Propositional.CSP.Table.CyclicDifference
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# CSP semantics, tractability, tables, and rotation SAT tests

Consolidated behavioral, boundary, encoding-layout, and tractability tests for fixed Boolean CSPs.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BooleanCSP

namespace CslibFrontierTests.BooleanCSP

open Cslib.Complexity Cslib.Logic.PL

private def unary : Bool → ℕ := fun _ => 1
private def pin (b : Bool) (vs : List Bool) : Bool := vs == [b]

-- Variable labels need not be dense or bounded by the number of constraints.
example : [⟨true, [2 ^ 80]⟩] ∈ CSPSAT unary pin := by
  refine ⟨by decide, fun _ => true, ?_⟩
  decide

-- Opposite unary pins on the same variable are inconsistent.
example : [⟨true, [37]⟩, ⟨false, [37]⟩] ∉ CSPSAT unary pin := by
  rintro ⟨_, σ, hσ⟩
  cases h : σ 37 <;> simp [CSP.eval, Constraint.eval, pin, h] at hσ

-- The arity guard rejects syntax even when an unconstrained list semantics would accept it.
example : [⟨true, [0, 1]⟩] ∉ CSPSAT unary (fun _ _ => true) := by
  rintro ⟨h, _⟩
  have hw := h ⟨true, [0, 1]⟩ (by simp)
  norm_num [unary] at hw

-- Repeated variables occupy multiple positions; no distinctness restriction is imposed.
example : [⟨(), [7, 7]⟩] ∈ CSPSAT (fun _ : Unit => 2)
    (fun _ vs => vs == [true, true]) := by
  refine ⟨by decide, fun _ => true, ?_⟩
  decide

-- A nullary true relation is satisfied; a nullary false relation makes an instance false.
example : [⟨(), []⟩] ∈ CSPSAT (fun _ : Unit => 0) (fun _ _ => true) := by
  exact ⟨by decide, fun _ => false, rfl⟩

example : [⟨(), []⟩] ∉ CSPSAT (fun _ : Unit => 0) (fun _ _ => false) := by
  rintro ⟨_, σ, hσ⟩
  exact Bool.false_ne_true hσ

-- An empty relation of positive arity is handled by its actual false semantics.
example : [⟨(), [0]⟩] ∉ CSPSAT (fun _ : Unit => 1) (fun _ _ => false) := by
  rintro ⟨_, σ, hσ⟩
  exact Bool.false_ne_true hσ

-- The empty conjunction is valid and satisfiable for every language.
example {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ([] : CSP Rel ℕ) ∈ CSPSAT arity sem := by
  exact ⟨by simp [CSP.WellFormed], fun _ => false, rfl⟩

-- Unary false does not preserve the true-pin relation.
example : ¬ CSP.HasPolymorphism unary pin (fun _ : Fin 1 → Bool => false) := by
  intro h
  have hp := h true (fun _ => fun _ => true) (by
    intro _
    change pin true (List.ofFn (fun _ : Fin 1 => true)) = true
    decide)
  change pin true (List.ofFn (fun _ : Fin 1 => false)) = true at hp
  norm_num [pin, List.ofFn_succ] at hp

-- Empty relations impose no condition on a unary constant polymorphism.
example : CSP.HasPolymorphism (fun _ : Unit => 1) (fun _ _ => false)
    (fun _ : Fin 1 → Bool => false) := by
  intro _ a ha
  exact (Bool.false_ne_true (ha 0)).elim

end CslibFrontierTests.BooleanCSP

end CslibFrontierTests.Merged.BooleanCSP

namespace CslibFrontierTests.Merged.CSPAffine

namespace CslibFrontierTests.CSPAffine

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

-- Even/odd binary parity, nullary true/false, and an empty binary relation.
private def arity : Fin 5 → ℕ := ![2, 2, 0, 0, 2]
private def sem : Fin 5 → List Bool → Bool :=
  fun R vs => match R.val with
  | 0 => vs.sum == false
  | 1 => vs.sum == true
  | 2 => true
  | _ => false

private def template : Fin 5 → AffineSystem ℕ :=
  ![[⟨[0, 1], false⟩], [⟨[0, 1], true⟩], [], [⟨[], true⟩], [⟨[], true⟩]]

private theorem templates : CSP.AffineTemplates arity sem template := by
  intro R a
  fin_cases R <;>
    simp [template, arity, sem, AffineSystem.Holds, AffineEquation.Holds,
      List.ofFn_succ, Bool.add_eq_xor, Bool.zero_eq_false]

private theorem preserved : CSP.HasPolymorphism arity sem (parity 3) := by
  intro R
  fin_cases R
  · change Cslib.Logic.IsPolymorphism (parity 3)
      {a : Fin 2 → Bool | sem 0 (List.ofFn a) = true}
    have heq : {a : Fin 2 → Bool | sem 0 (List.ofFn a) = true} =
        {a | AffineEquation.Holds ⟨[0, 1], false⟩ a} := by
      ext a
      simp [sem, List.ofFn_succ, AffineEquation.Holds, Bool.zero_eq_false]
    rw [heq]
    exact AffineEquation.isPolymorphism_parity _
  · change Cslib.Logic.IsPolymorphism (parity 3)
      {a : Fin 2 → Bool | sem 1 (List.ofFn a) = true}
    have heq : {a : Fin 2 → Bool | sem 1 (List.ofFn a) = true} =
        {a | AffineEquation.Holds ⟨[0, 1], true⟩ a} := by
      ext a
      simp [sem, List.ofFn_succ, AffineEquation.Holds, Bool.zero_eq_false]
    rw [heq]
    exact AffineEquation.isPolymorphism_parity _
  · intro a ha
    rfl
  · intro a ha
    exact (Bool.false_ne_true (ha 0)).elim
  · intro a ha
    exact (Bool.false_ne_true (ha 0)).elim

-- The language has satisfying and failing tuples for each nonconstant relation.
example : sem 0 [true, true] = true ∧ sem 0 [true, false] = false := by decide
example : sem 1 [true, false] = true ∧ sem 1 [true, true] = false := by decide

-- This endpoint has no solver, template or width hypothesis.
example : CSPSAT arity sem ∈ P (encCSP (encFinite (Fin 5)) encNat) :=
  CSPSAT.mem_P_of_parity (encFinite (Fin 5)) arity sem preserved

-- Different local positions may map to the same variable and cancel.
example (σ : ℕ → Bool) :
    (Constraint.instantiateAffine 0 template ⟨0, [17, 17]⟩).Holds σ := by
  simp [Constraint.instantiateAffine, template, AffineSystem.relabel, AffineEquation.relabel,
    AffineSystem.Holds, AffineEquation.Holds, Bool.add_eq_xor, Bool.zero_eq_false]

example : [⟨0, [2 ^ 100, 2 ^ 100]⟩, ⟨1, [2 ^ 100, 2 ^ 120]⟩, ⟨2, []⟩] ∈
    CSPSAT arity sem := by
  refine ⟨by decide, fun n => n == 2 ^ 120, ?_⟩
  decide

example : [⟨1, [2 ^ 100, 2 ^ 100]⟩] ∉ CSPSAT arity sem := by
  rintro ⟨_, σ, hσ⟩
  simp [CSP.eval, Constraint.eval, sem, Bool.add_eq_xor, Bool.zero_eq_false] at hσ

-- Compilation retains sparse binary labels rather than expanding their numerical range.
example : CSPSAT.toXORSAT arity template [⟨1, [2 ^ 100, 2 ^ 120]⟩] =
    [⟨[2 ^ 100, 2 ^ 120], true⟩] := by
  rw [CSPSAT.toXORSAT, ite_eq_left (by decide)]
  rfl

example : XORSAT.solve (CSPSAT.toXORSAT arity template
    [⟨0, [2 ^ 100, 2 ^ 100]⟩, ⟨1, [2 ^ 100, 2 ^ 120]⟩, ⟨2, []⟩]) = true := by decide
example : XORSAT.solve (CSPSAT.toXORSAT arity template
    [⟨1, [2 ^ 100, 2 ^ 100]⟩]) = false := by decide

-- Malformed scopes are rejected, even though sem 2 returns true on every list.
example : [⟨2, [7]⟩] ∉ CSPSAT arity sem := by
  rintro ⟨h, _⟩
  have := h ⟨2, [7]⟩ (by simp)
  simp [arity] at this

example : CSPSAT.toXORSAT arity template [⟨0, [7]⟩] = [⟨[], true⟩] := by
  rw [CSPSAT.toXORSAT, ite_eq_right (by decide)]
example : CSPSAT.toXORSAT arity template [⟨0, [7, 8, 9]⟩] = [⟨[], true⟩] := by
  rw [CSPSAT.toXORSAT, ite_eq_right (by decide)]
example : XORSAT.solve (CSPSAT.toXORSAT arity template [⟨0, [7]⟩]) = false := by decide
example : [⟨2, []⟩] ∈ CSPSAT arity sem := by
  exact ⟨by decide, fun _ => false, by decide⟩
example : [⟨3, []⟩] ∉ CSPSAT arity sem := by
  rintro ⟨_, σ, hσ⟩
  exact Bool.false_ne_true hσ
example : [⟨4, [9, 10]⟩] ∉ CSPSAT arity sem := by
  rintro ⟨_, σ, hσ⟩
  exact Bool.false_ne_true hσ
example : ([] : CSP (Fin 5) ℕ) ∈ CSPSAT arity sem := by
  exact ⟨by decide, fun _ => false, by decide⟩

-- Concrete templates exercise the native reduction certificate as well as its semantics.
example : PolyTimeReducible (encCSP (encFinite (Fin 5)) encNat) XORSAT.encoding (CSPSAT arity sem)
    XORSAT :=
  CSPSAT.polyTimeReducible_XORSAT_of_templates (encFinite (Fin 5)) arity sem template templates

end CslibFrontierTests.CSPAffine

end CslibFrontierTests.Merged.CSPAffine

namespace CslibFrontierTests.Merged.CSPHorn

namespace CslibFrontierTests.CSPHorn

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM

inductive Rel
  | gate | positive | negative | top | bottom | empty
  deriving DecidableEq

local instance : Fintype Rel where
  elems := {.gate, .positive, .negative, .top, .bottom, .empty}
  complete := by intro R; cases R <;> simp

private abbrev arity : Rel → ℕ
  | .gate => 3
  | .positive | .negative | .empty => 1
  | .top | .bottom => 0

-- The gate says x ∧ y → z. Both pins prevent either unary constant from trivializing SAT.
-- The last two false relations have different arities.
private def hornSem : Rel → List Bool → Bool
  | .gate, [x, y, z] => !x || !y || z
  | .positive, [x] => x
  | .negative, [x] => !x
  | .top, _ => true
  | _, _ => false

private def localFormula : (R : Rel) → CNF (Fin (arity R))
  | .gate => [[(0, false), (1, false), (2, true)]]
  | .positive => [[(0, true)]]
  | .negative => [[(0, false)]]
  | .top => []
  | .bottom | .empty => [[]]

private theorem models (R : Rel) : CSP.booleanRelation arity hornSem R =
    {a | (localFormula R).eval a = true} := by
  cases R <;> ext a <;>
    simp [CSP.booleanRelation, arity, hornSem, localFormula, List.ofFn_succ,
      CNF.eval, Clause.eval, or_assoc]

private theorem has_and :
    CSP.HasPolymorphism arity hornSem (fun a : Fin 2 → Bool => a 0 && a 1) := by
  intro R
  change IsPolymorphism _ (CSP.booleanRelation arity hornSem R)
  rw [models R]
  exact CNF.isPolymorphism_and (by cases R <;> simp [localFormula, CNF.IsHorn, Clause.IsHorn])

private def dualSem (R : Rel) (xs : List Bool) : Bool := hornSem R (xs.map Bool.not)

private theorem has_or :
    CSP.HasPolymorphism arity dualSem (fun a : Fin 2 → Bool => a 0 || a 1) := by
  intro R
  rw [isPolymorphism_or_iff_and_complement]
  have heq : {a : Fin (arity R) → Bool | (fun i => !a i) ∈
      CSP.booleanRelation arity dualSem R} = CSP.booleanRelation arity hornSem R := by
    ext a
    simp [CSP.booleanRelation, dualSem, List.map_ofFn, Function.comp_def]
  rw [heq]
  exact has_and R

-- These fixed languages exercise the two unconditional native endpoints.
example : CSPSAT arity hornSem ∈ P (encCSP (encFinite Rel) encNat) :=
  CSPSAT.mem_P_of_and (encFinite Rel) arity hornSem has_and

example : CSPSAT arity dualSem ∈ P (encCSP (encFinite Rel) encNat) :=
  CSPSAT.mem_P_of_or (encFinite Rel) arity dualSem has_or

-- AND-only: two gate models whose coordinatewise OR violates the gate.
example : ¬ CSP.HasPolymorphism arity hornSem (fun a : Fin 2 → Bool => a 0 || a 1) := by
  intro h
  have ht := h .gate (fun j => if j = 0 then ![true, false, false] else ![false, true, false])
    (by intro j; fin_cases j <;> simp only [CSP.mem_relation_iff] <;> decide)
  norm_num [CSP.booleanRelation, arity, hornSem, List.ofFn_succ] at ht

-- OR-only: complemented witnesses violate closure under AND.
example : ¬ CSP.HasPolymorphism arity dualSem (fun a : Fin 2 → Bool => a 0 && a 1) := by
  intro h
  have ht := (isPolymorphism_and_iff _).mp (h .gate)
    ![false, true, true] (by change dualSem _ _ = true; decide) ![true, false, true]
      (by change dualSem _ _ = true; decide)
  norm_num [CSP.booleanRelation, dualSem, arity, hornSem, List.ofFn_succ] at ht

-- Neither language falls into a constant case: both unary pins are present.
example (b : Bool) : ¬ CSP.HasPolymorphism arity hornSem (fun _ : Fin 1 → Bool => b) := by
  intro h
  cases b with
  | false =>
    exact Bool.false_ne_true (h .positive (fun _ => fun _ => true)
      (by intro _; change hornSem _ _ = true; decide))
  | true =>
    exact Bool.false_ne_true (h .negative (fun _ => fun _ => false)
      (by intro _; change hornSem _ _ = true; decide))

example (b : Bool) : ¬ CSP.HasPolymorphism arity dualSem (fun _ : Fin 1 → Bool => b) := by
  intro h
  cases b with
  | false =>
    exact Bool.false_ne_true (h .negative (fun _ => fun _ => true)
      (by intro _; change dualSem _ _ = true; decide))
  | true =>
    exact Bool.false_ne_true (h .positive (fun _ => fun _ => false)
      (by intro _; change dualSem _ _ = true; decide))

private def majorityWitness (j : Fin 3) : Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![true, true, true]] j

private def parityWitness (j : Fin 3) : Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![false, false, false]] j

-- The ternary gate also rules out the majority and affine branches.
example : ¬ CSP.HasPolymorphism arity hornSem (Cslib.majority 3) := by
  intro h
  have ht := h .gate majorityWitness
    (by intro j; fin_cases j <;> simp only [CSP.mem_relation_iff] <;> decide)
  have hf : hornSem .gate (List.ofFn fun i => Cslib.majority 3
      (fun j => majorityWitness j i)) = false := by decide
  exact Bool.false_ne_true (hf ▸ ht)

example : ¬ CSP.HasPolymorphism arity hornSem (Cslib.parity 3) := by
  intro h
  have ht := h .gate parityWitness
    (by intro j; fin_cases j <;> simp only [CSP.mem_relation_iff] <;> decide)
  have hf : hornSem .gate (List.ofFn fun i => Cslib.parity 3
      (fun j => parityWitness j i)) = false := by decide
  exact Bool.false_ne_true (hf ▸ ht)

example : ¬ CSP.HasPolymorphism arity dualSem (Cslib.majority 3) := by
  intro h
  have ht := h .gate (fun j i => !(majorityWitness j i))
    (by intro j; fin_cases j <;> simp only [CSP.mem_relation_iff] <;> decide)
  have hf : dualSem .gate (List.ofFn fun i => Cslib.majority 3
      (fun j => !(majorityWitness j i))) = false := by decide
  exact Bool.false_ne_true (hf ▸ ht)

example : ¬ CSP.HasPolymorphism arity dualSem (Cslib.parity 3) := by
  intro h
  have ht := h .gate (fun j i => !(parityWitness j i))
    (by intro j; fin_cases j <;> simp only [CSP.mem_relation_iff] <;> decide)
  have hf : dualSem .gate (List.ofFn fun i => Cslib.parity 3
      (fun j => !(parityWitness j i))) = false := by decide
  exact Bool.false_ne_true (hf ▸ ht)

-- Sparse binary labels and repeated scope positions; the same gate accepts x ∧ x → y.
example : [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩, ⟨.positive, [2 ^ 100]⟩, ⟨.positive, [7]⟩]
    ∈ CSPSAT arity hornSem := by
  exact ⟨by decide, fun _ => true, by decide⟩

example : [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩, ⟨.positive, [2 ^ 100]⟩, ⟨.negative, [7]⟩]
    ∉ CSPSAT arity hornSem := by
  rintro ⟨_, σ, hσ⟩
  cases hx : σ (2 ^ 100) <;> cases hy : σ 7 <;>
    simp [CSP.eval, Constraint.eval, hornSem, hy] at hσ

example : [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩, ⟨.positive, [2 ^ 100]⟩, ⟨.positive, [7]⟩]
    ∈ CSPSAT arity dualSem := by
  exact ⟨by decide, fun _ => false, by decide⟩

example : [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩, ⟨.positive, [2 ^ 100]⟩, ⟨.negative, [7]⟩]
    ∉ CSPSAT arity dualSem := by
  rintro ⟨_, σ, hσ⟩
  cases hx : σ (2 ^ 100) <;> cases hy : σ 7 <;>
    simp [CSP.eval, Constraint.eval, dualSem, hornSem, hy] at hσ

-- Malformed nullary scopes are semantically true, but CSPSAT rejects them on both branches.
example : CSP.Satisfiable hornSem ([⟨Rel.top, [7]⟩] : CSP Rel ℕ) ∧
    [⟨Rel.top, [7]⟩] ∉ CSPSAT arity hornSem := by
  refine ⟨⟨fun _ => false, rfl⟩, ?_⟩
  rintro ⟨hw, _⟩
  have h := hw ⟨.top, [7]⟩ (by simp)
  simp [arity] at h

example : CSP.Satisfiable dualSem ([⟨Rel.top, [7]⟩] : CSP Rel ℕ) ∧
    [⟨Rel.top, [7]⟩] ∉ CSPSAT arity dualSem := by
  refine ⟨⟨fun _ => false, rfl⟩, ?_⟩
  rintro ⟨hw, _⟩
  have h := hw ⟨.top, [7]⟩ (by simp)
  simp [arity] at h

example : [⟨Rel.top, []⟩] ∈ CSPSAT arity hornSem ∧
    [⟨Rel.top, []⟩] ∈ CSPSAT arity dualSem := by
  exact ⟨⟨by decide, fun _ => false, rfl⟩, ⟨by decide, fun _ => false, rfl⟩⟩

example : [⟨Rel.bottom, []⟩] ∉ CSPSAT arity hornSem ∧
    [⟨Rel.empty, [7]⟩] ∉ CSPSAT arity dualSem := by
  constructor <;> rintro ⟨_, σ, hσ⟩
  · exact Bool.false_ne_true hσ
  · simp [CSP.eval, Constraint.eval, dualSem, hornSem] at hσ

-- Empty alphabets satisfy both hypotheses, and their only instance is accepted.
example (arity : Empty → ℕ) (sem : Empty → List Bool → Bool) :
    CSPSAT arity sem ∈ P (encCSP (encFinite Empty) encNat) ∧
    ([] : CSP Empty ℕ) ∈ CSPSAT arity sem := by
  exact ⟨CSPSAT.mem_P_of_and (encFinite Empty) arity sem (fun R => nomatch R),
    by simp [CSPSAT.mem_iff, CSP.WellFormed, CSP.Satisfiable, CSP.eval]⟩

example (arity : Empty → ℕ) (sem : Empty → List Bool → Bool) :
    CSPSAT arity sem ∈ P (encCSP (encFinite Empty) encNat) :=
  CSPSAT.mem_P_of_or (encFinite Empty) arity sem (fun R => nomatch R)

-- Concrete certified reductions and the ordinary native solvers agree on repeated scopes.
private def template (R : Rel) : CNF ℕ := (localFormula R).relabel Fin.val

private theorem templates : CSP.CNFTemplates arity hornSem template :=
  CSP.cnfTemplates_relabel_fin (fun R a => Set.ext_iff.mp (models R) a)

private def dualTemplate (R : Rel) : CNF ℕ := (template R).flip

private theorem dualTemplates : CSP.CNFTemplates arity dualSem dualTemplate := by
  intro R a
  simpa [dualTemplate, CNF.eval_flip, dualSem, List.map_ofFn, Function.comp_def]
    using templates R (fun i => !a i)

example : PolyTimeReducible (encCSP (encFinite Rel) encNat) encCNF
    (CSPSAT arity hornSem) HornSAT :=
  CSPSAT.polyTimeReducible_HornSAT_of_templates (encFinite Rel) arity hornSem template templates
    (fun R => (CNF.isHorn_relabel _ _).mpr
      (by cases R <;> simp [localFormula, CNF.IsHorn, Clause.IsHorn]))

example : CSP.instantiateCNF 0 template [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩] =
    [[(2 ^ 100, false), (2 ^ 100, false), (7, true)]] := by decide

example : HornSAT.solve (CSP.instantiateCNF 0 template
    [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩, ⟨.positive, [2 ^ 100]⟩, ⟨.negative, [7]⟩]) = false := by
  decide

example : PolyTimeReducible (encCSP (encFinite Rel) encNat) encCNF
    (CSPSAT arity dualSem) DualHornSAT :=
  CSPSAT.polyTimeReducible_DualHornSAT_of_templates (encFinite Rel) arity dualSem dualTemplate
    dualTemplates (fun R => by
      simp only [dualTemplate, CNF.IsDualHorn, CNF.flip_flip, template, CNF.isHorn_relabel]
      cases R <;> simp [localFormula, CNF.IsHorn, Clause.IsHorn])

example : DualHornSAT.solve (CSP.instantiateCNF 0 dualTemplate
    [⟨Rel.gate, [2 ^ 100, 2 ^ 100, 7]⟩, ⟨.positive, [2 ^ 100]⟩, ⟨.negative, [7]⟩]) = false := by
  decide

example : CSP.validArity arity ([⟨Rel.gate, [2 ^ 100, 7]⟩, ⟨.gate, [0, 1, 2, 3]⟩] : CSP Rel ℕ) =
    false := by decide

-- Identifying variables never deduplicates literal occurrences or makes non-Horn syntax Horn.
example : ¬ Clause.IsHorn
    (Clause.relabel (fun _ => 7) ([(0, true), (1, true)] : Clause ℕ)) := by
  simp [Clause.IsHorn, Clause.relabel]
example : ¬ Clause.IsDualHorn
    (Clause.relabel (fun _ => 7) ([(0, false), (1, false)] : Clause ℕ)) := by
  simp [Clause.isDualHorn_iff, Clause.relabel]
example : Clause.IsHorn
    (Clause.relabel (fun _ => 7) ([(0, false), (1, false), (2, true)] : Clause ℕ)) := by
  simp [Clause.IsHorn, Clause.relabel]

end CslibFrontierTests.CSPHorn

end CslibFrontierTests.Merged.CSPHorn

namespace CslibFrontierTests.Merged.CSPTractability

-- The concrete language fixtures and their hypotheses intentionally remain private.

namespace CslibFrontierTests.CSPTractability

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private def unary : Bool → ℕ := fun _ => 1
private def pin (b : Bool) (vs : List Bool) : Bool := vs == [b]
private def maybePin (b : Bool) (vs : List Bool) : Bool := if b then false else vs == [true]

private theorem pins_majority : CSP.HasPolymorphism unary pin (majority 3) := by
  intro R
  change Cslib.Logic.IsPolymorphism (majority 3)
    {a : Fin 1 → Bool | pin R (List.ofFn a) = true}
  have heq : {a : Fin 1 → Bool | pin R (List.ofFn a) = true} =
      {a : Fin 1 → Bool | CNF.eval a [[(0, R)]] = true} := by
    ext a
    simp [pin, List.ofFn_succ, CNF.eval, Clause.eval]
  rw [heq]
  exact CNF.isPolymorphism_majority (by simp)

-- A single fixed language can express both true and false pins, hence inconsistent instances,
-- and is nevertheless tractable under the common majority operation.
example : CSPSAT unary pin ∈ P (encCSP encBool encNat) :=
  CSPSAT.mem_P_of_majority encBool unary pin pins_majority

example : [⟨true, [0]⟩, ⟨false, [1]⟩] ∈ CSPSAT unary pin := by
  refine ⟨by decide, fun n => n == 0, ?_⟩
  decide

example : [⟨true, [0]⟩, ⟨false, [0]⟩] ∉ CSPSAT unary pin := by
  rintro ⟨_, σ, hσ⟩
  cases h : σ 0 <;> simp [CSP.eval, Constraint.eval, pin, h] at hσ

private theorem maybePin_true :
    CSP.HasPolymorphism unary maybePin (fun _ : Fin 1 → Bool => true) := by
  intro R a ha
  cases R with
  | false =>
    change maybePin false (List.ofFn (fun _ : Fin 1 => true)) = true
    decide
  | true => exact (Bool.false_ne_true (ha 0)).elim

-- A common unary constant still gives P when the language also contains an empty relation.
example : CSPSAT unary maybePin ∈ P (encCSP encBool encNat) :=
  CSPSAT.mem_P_of_constant encBool unary maybePin true maybePin_true

example : [⟨false, [2 ^ 80]⟩] ∈ CSPSAT unary maybePin := by
  refine ⟨by decide, fun _ => true, ?_⟩
  decide

example : [⟨true, [0]⟩] ∉ CSPSAT unary maybePin := by
  rintro ⟨_, _, hσ⟩
  exact Bool.false_ne_true hσ

section RotationSATTractable

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Complexity Cslib.Complexity.CSP Turing.MultiTapeTM

private def naeArity (_ : Unit) : ℕ := 3
private def naeSem (_ : Unit) (row : List Bool) : Bool := row.any id && !row.all id
private theorem naeSelf (r : Unit) : IsSelfComplementary (booleanRelation naeArity naeSem r) := by
  unfold IsSelfComplementary booleanRelation relation naeArity naeSem
  decide
private theorem naeDelta (r : Unit) :
    IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation naeArity naeSem r)) := by
  cases r
  rw [← Table.booleanRelation_differenceTable]
  unfold booleanRelation relation
  exact ⟨⟨⟨![true, true, false], by decide⟩, by decide +kernel⟩, by decide +kernel⟩
private abbrev naeInput : CSP Unit ℕ := [⟨(), [0, 1, 2]⟩]
private abbrev naeCert : Graph.RotationCertificate := ⟨[0, 3, 2, 5, 4, 1]⟩
private abbrev naeRepeated : CSP Unit ℕ := [⟨(), [7, 7, 7]⟩]
private abbrev naeRepeatedCert : Graph.RotationCertificate := ⟨[4, 3, 0, 5, 2, 1]⟩

private def nullaryArity (_ : Bool) : ℕ := 0
private def nullarySem (b : Bool) (_ : List Bool) : Bool := b
private theorem nullarySelf (b : Bool) :
    IsSelfComplementary (booleanRelation nullaryArity nullarySem b) := fun _ => Iff.rfl
private theorem nullaryDelta (b : Bool)
    (hne : (booleanRelation nullaryArity nullarySem b).Nonempty) :
    IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation nullaryArity nullarySem b)) := by
  cases b
  · obtain ⟨_, hx⟩ := hne; contradiction
  · rw [← Table.booleanRelation_differenceTable]; unfold booleanRelation relation
    exact ⟨⟨⟨fun _ => false, by decide⟩, by decide⟩, by decide⟩

-- The additional branch provides a native decider separating an NAE constraint from the same
-- constraint with all three argument positions identified. Both supplied rotations are valid.
example : ∃ f : RotationInstance Unit → Bool,
    ComputableInPolyTime f (encRotationInstance encUnit) encBool ∧
      f ⟨naeInput, naeCert⟩ = true ∧ f ⟨naeRepeated, naeRepeatedCert⟩ = false := by
  obtain ⟨f, hf, hcorrect⟩ := RotationCSPSAT.mem_P_of_cyclicDifference
    encUnit naeArity naeSem (fun r _ => naeSelf r) (fun r _ => naeDelta r)
  refine ⟨f, hf, (hcorrect _).mp ?_, ?_⟩
  · exact ⟨by decide, by decide, fun v => decide (v = 0), by decide⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_, _, σ, hσ⟩ := (hcorrect _).mpr h
    cases hv : σ 7 <;> simp [naeRepeated, CSP.eval, Constraint.eval, naeSem, hv] at hσ

-- The compiled branch handles an empty relation without requiring it to be a delta-matroid.
example : ∃ f : RotationInstance Bool → Bool,
    ComputableInPolyTime f (encRotationInstance encBool) encBool ∧
      f ⟨[⟨true, []⟩], ⟨[]⟩⟩ = true ∧ f ⟨[⟨false, []⟩], ⟨[]⟩⟩ = false := by
  obtain ⟨f, hf, hcorrect⟩ := RotationCSPSAT.mem_P_of_cyclicDifference
    encBool nullaryArity nullarySem (fun r _ => nullarySelf r) nullaryDelta
  refine ⟨f, hf, (hcorrect _).mp ?_, ?_⟩
  · exact ⟨by decide, by decide, fun _ => false, by decide⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_, _, σ, hσ⟩ := (hcorrect _).mpr h
    simp [CSP.eval, Constraint.eval, nullarySem] at hσ

-- Ordinary majority tractability separates consistent and conflicting pins on a binary name.
-- Both successor tables pass the full check, so the negative answer is semantic.
example : ∃ f : RotationInstance Bool → Bool,
    ComputableInPolyTime f (encRotationInstance encBool) encBool ∧
      f ⟨[⟨true, [2 ^ 100]⟩], ⟨[0, 1]⟩⟩ = true ∧
        verifyRotationCertificate ([⟨true, [2 ^ 100]⟩, ⟨false, [2 ^ 100]⟩] : CSP Bool ℕ)
          ⟨[2, 1, 0, 3]⟩ = true ∧
        f ⟨[⟨true, [2 ^ 100]⟩, ⟨false, [2 ^ 100]⟩], ⟨[2, 1, 0, 3]⟩⟩ = false := by
  have h : HasSchaeferPolymorphism unary pin :=
    .inr (.inr (.inr (.inr (.inl pins_majority))))
  obtain ⟨f, hf, hcorrect⟩ := RotationCSPSAT.mem_P_of_hasSchaeferPolymorphism
    encBool unary pin h
  refine ⟨f, hf, (hcorrect _).mp ?_, by decide, ?_⟩
  · exact ⟨by decide, by decide, fun _ => true, by decide⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_, _, σ, hσ⟩ := (hcorrect _).mpr h
    cases hv : σ (2 ^ 100) <;> simp [CSP.eval, Constraint.eval, pin] at hσ

end RotationSATTractable

end CslibFrontierTests.CSPTractability

end CslibFrontierTests.Merged.CSPTractability

namespace CslibFrontierTests.Merged.CSPFiniteSignature

namespace CslibFrontierTests.CSPFiniteSignature

open Cslib.Logic Cslib.Logic.PL.CSP Cslib.Complexity.CSP

-- Each check uses exactly the unary, binary or ternary operation in the existing criterion.
private theorem oneHot_missing : ¬HasSchaeferPolymorphism OneHot3.arity OneHot3.sem := by
  unfold HasSchaeferPolymorphism HasPolymorphism IsPolymorphism relation OneHot3.arity
  simp only [Set.mem_ofPred_eq, not_or]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM in
example : NPComplete (encCSP encUnit encNat)
    (OrderedPolygonalCSPSAT OneHot3.arity OneHot3.sem) := by
  apply (OrderedPolygonalCSPSAT.dichotomy encUnit OneHot3.arity OneHot3.sem).2
  rintro (hs | hp)
  · exact oneHot_missing hs
  · let x : Fin 3 → Bool := fun i => decide (i = 0)
    have hx : x ∈ booleanRelation OneHot3.arity OneHot3.sem () := by
      unfold booleanRelation relation
      decide +kernel
    have hneg : (fun i => !x i) ∉ booleanRelation OneHot3.arity OneHot3.sem () := by
      unfold booleanRelation relation
      decide +kernel
    exact hneg (((hp () ⟨x, hx⟩).1 x).mp hx)

example : OneHot3.sem () [true, false, false] = true ∧
    OneHot3.sem () [false, false, false] = false := by decide

-- Fintype (Fin 6) is inferred for univ; no finiteness instance for Nat is introduced.
/-- Six symbols retain failure over an infinite alphabet, with at most six distinct values. -/
theorem infinite_target_selection : ∃ symbol : Fin 6 → ℕ,
    ¬HasSchaeferPolymorphism ((fun _ : ℕ => OneHot3.arity ()) ∘ symbol)
      ((fun _ : ℕ => OneHot3.sem ()) ∘ symbol) ∧ (Finset.univ.image symbol).card ≤ 6 := by
  have h : ¬HasSchaeferPolymorphism (fun _ : ℕ => OneHot3.arity ())
      (fun _ => OneHot3.sem ()) := by
    simpa only [HasSchaeferPolymorphism, HasPolymorphism, relation,
      OneHot3.arity, OneHot3.sem, forall_const] using oneHot_missing
  obtain ⟨symbol, hs⟩ := exists_sixSymbol_not_hasSchaeferPolymorphism
    (fun _ : ℕ => OneHot3.arity ()) (fun _ => OneHot3.sem ()) h
  exact ⟨symbol, hs, by simpa using (Finset.card_image_le (s := Finset.univ) (f := symbol))⟩

example : ∃ symbol : Fin 6 → Unit,
    ¬HasSchaeferPolymorphism (fun i => OneHot3.arity (symbol i))
      (fun i => OneHot3.sem (symbol i)) ∧ ¬Function.Injective symbol := by
  obtain ⟨symbol, hs⟩ := exists_sixSymbol_not_hasSchaeferPolymorphism
    OneHot3.arity OneHot3.sem oneHot_missing
  refine ⟨symbol, hs, ?_⟩
  intro hi
  have he : (0 : Fin 6) = 1 := hi (Subsingleton.elim _ _)
  exact (by decide : (0 : Fin 6) ≠ 1) he

example : HasSchaeferPolymorphism (fun r : Empty => r.elim) (fun r => r.elim) :=
  Or.inl (fun r => r.elim)

example : ¬∃ symbol : Fin 6 → Empty,
    ¬HasSchaeferPolymorphism (fun i => (symbol i).elim) (fun i => (symbol i).elim) := by
  rintro ⟨symbol, _⟩
  exact (symbol 0).elim

-- A unary constant preserves the empty relation even when its declared arity is zero.
example : HasSchaeferPolymorphism (fun _ : Unit => 0) (fun _ _ => false) :=
  Or.inl (fun _ _ ha => ha 0)

end CslibFrontierTests.CSPFiniteSignature

end CslibFrontierTests.Merged.CSPFiniteSignature

namespace CslibFrontierTests.Merged.CSPPositiveOneHot3

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP


namespace CslibFrontierTests.CSPPositiveOneHot3

/-- Two equal positive clauses, each retaining a repeated literal occurrence. -/
def positive : CNF ℕ :=
  [[(91, true), (91, true), (4, true)], [(91, true), (91, true), (4, true)]]

example : OneHot3.ofCNF positive =
    [⟨(), [91, 91, 4]⟩, ⟨(), [91, 91, 4]⟩] := rfl

example : incidenceGraph (OneHot3.ofCNF positive) = SAT.incidenceGraph positive := by
  apply OneHot3.incidenceGraph_ofCNF
  decide

example : (OneHot3.ofCNF positive).eval OneHot3.sem (fun v => v == 91) = false := by decide

example : (OneHot3.ofCNF positive).eval OneHot3.sem (fun v => v == 4) = true := by decide

example : OneHot3.sem () [true, false, false] = OneHot3.sem () [false, true, false] := by decide

example : (OneHot3.ofCNF [[]]).eval OneHot3.sem (fun _ => false) = false := by decide

example : (OneHot3.ofCNF []).eval OneHot3.sem (fun _ => false) = true := by decide

end CslibFrontierTests.CSPPositiveOneHot3

end CslibFrontierTests.Merged.CSPPositiveOneHot3

namespace CslibFrontierTests.Merged.CSPTable

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Table
open Cslib.Complexity Cslib.Complexity.CSP Turing.MultiTapeTM

private def sample : Table :=
  ⟨3, [[false, false, false], [false, false, false], [true, false, true],
    [false, true, true], [true, true, false]]⟩

-- Empty/nullary relations differ, and malformed rows reject even stored assignments.
example : (Table.mk 0 []).wellFormed = true := by decide
example : (Table.mk 0 []).sem [] = false := by decide
example : (Table.mk 0 [[]]).sem [] = true := by decide
example : (Table.mk 0 [[]]).sem [false] = false := by decide
example : (Table.mk 2 [[true]]).sem [true] = false := by decide
example : (Table.mk 2 []).wellFormed = true := by decide

-- A real CSP with explicit tables, repeated variables and ordinary Boolean assignments.
example : CSP.eval Table.sem (fun _ : ℕ => false)
    [⟨Table.mk 2 [[false, false]], [37, 37]⟩] = true := by decide
example : CSP.eval Table.sem (fun _ : ℕ => true)
    [⟨Table.mk 2 [[false, false]], [37, 37]⟩] = false := by decide

-- Zero, one and more than one deviation; duplicates remain duplicated and order is stable.
example : (sample.contract [false, false, false] [0, 1]).rows =
    [[false, false], [false, false], [true, true], [true, true]] := by decide
example : deviations [false, false, false] [false, false, false] [0, 1] = 0 := by decide
example : deviations [false, false, false] [true, false, true] [0, 1] = 1 := by decide
example : deviations [false, false, false] [true, true, false] [0, 1] = 2 := by decide
example : (sample.contract [false, false, false] [0, 1]).sem [false, true] = false := by decide
example : (sample.contract [false, false, false] [0, 1]).arity = 2 := by decide

-- Selection order does not reorder the outside coordinates; malformed selections reject.
example : outsidePositions 4 [2, 0] = [1, 3] := by decide
example : validPositions 3 [0, 0] = false := by decide
example : validPositions 3 [3] = false := by decide
example : (sample.contract [false, false, false] [0, 0]).rows = [] := by decide
example : (sample.contract [false, false, false] [1000000]).rows = [] := by decide
example : (sample.contract [true] [0]).rows = [] := by decide
example : ((Table.mk 2 [[false]]).contract [false] []).rows = [] := by decide
example : (sample.contract [true, true, true] []).rows = [] := by decide

-- All-outside, all-internal and nullary boundaries. Empty selection adds a zero connector.
example : (sample.contract [false, false, false] []).arity = 4 := by decide
example : (sample.contract [false, false, false] [0, 1, 2]).rows =
    [[false], [false]] := by decide
example : ((Table.mk 0 [[]]).contract [] []).rows = [[false]] := by decide
example : ((Table.mk 0 []).contract [] []).rows = [] := by decide

-- Exactly-one at 0/1/3 connectors, with positive and negative assignments.
example : (exactlyOne ([] : List ℕ)).rows = [] := by decide
example : (exactlyOne [1000000]).rows = [[true]] := by decide
example : (exactlyOne [5, 8, 13]).rows =
    [[true, false, false], [false, true, false], [false, false, true]] := by decide
example : (exactlyOne [5, 8, 13]).sem [false, true, false] = true := by decide
example : (exactlyOne [5, 8, 13]).sem [true, true, false] = false := by decide
example : (exactlyOne [5, 8, 13]).sem [false, false, false] = false := by decide
example : (exactlyOne [5, 8, 13]).sem [true] = false := by decide

-- Binary arity and names, with every framing layer charged (not unary name lengths).
example : (encTable (exactlyOne [5, 8, 13])).length = 62 := by decide
example : (encConstraint encTable encNat ⟨exactlyOne [5, 8, 13], [5, 8, 13]⟩).length =
    150 := by
  rw [length_encConstraint_exactlyOne]
  decide
example : (encTable (Table.mk 1024 [])).length = 23 := by decide
example : (encTable sample).length = 100 := by decide
example : (encTable (sample.contract [false, false, false] [0, 1])).length = 57 := by decide

-- Client use of the native certificates does not require a finite relation alphabet.
example : ComputableInPolyTime
    (fun p : Table × List Bool => p.1.sem p.2)
    (encProd encTable (encList encBool)) encBool := computableInPolyTime_tableSem
example : ComputableInPolyTime (exactlyOne (V := ℕ)) (encList encNat) encTable :=
  computableInPolyTime_tableExactlyOne

end CslibFrontierTests.Merged.CSPTable

namespace CslibFrontierTests.Merged.CSPDistinctVarsModule

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP Turing.MultiTapeTM

-- The moved rule composes with the existing occurrence rule through an ordinary import.
example : ComputableInPolyTime
    (fun F : CSP Bool ℕ => (F.distinctVars, F.vars))
    (encCSP encBool encNat) (encProd (encList encNat) (encList encNat)) := by
  fun_prop

-- Kernel computation checks first occurrence rather than sorting or retaining the last copy.
example : CSP.distinctVars
    ([⟨true, [2 ^ 100, 7, 2 ^ 100]⟩, ⟨false, []⟩, ⟨false, [9, 7, 0, 9]⟩] : CSP Bool ℕ) =
      [2 ^ 100, 7, 9, 0] := by
  decide

example : CSP.distinctVars ([] : CSP Bool ℕ) = [] := by decide

end CslibFrontierTests.Merged.CSPDistinctVarsModule

namespace CslibFrontierTests.Merged.CSPRotationSAT

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP Turing.MultiTapeTM


namespace CSPRotationSATTests

private abbrev ternary : RotationInstance Unit :=
  ⟨[⟨(), [2 ^ 100, 9, 7]⟩], ⟨[0, 3, 2, 5, 4, 1]⟩⟩

example : encRotationInstance encUnit ternary =
    encCSPRotationCertificate encUnit encNat (ternary.constraints, ternary.rotation) := rfl

/-- Generated projection and construction certificates compose across an ordinary import. -/
theorem polyTime_eraseRotation : ComputableInPolyTime
    (fun I : RotationInstance Unit => RotationInstance.mk I.constraints ⟨[]⟩)
    (encRotationInstance encUnit) (encRotationInstance encUnit) := by fun_prop

example : ComputableInPolyTime (RotationInstance.rotation : RotationInstance Unit → _)
    (encRotationInstance encUnit) Graph.encRotationCertificate := by fun_prop

example : ternary ∈ RotationCSPSAT (fun _ => 3) (fun _ _ => true) :=
  ⟨by decide, by decide, fun _ => false, by decide⟩

-- NP membership supplies an actual accepted polynomial-length witness for this raw record.
example : ∃ (p : Polynomial ℕ) (V : RotationInstance Unit × List Bool → Bool),
    ComputableInPolyTime V (encProd (encRotationInstance encUnit) encBits) encBool ∧
      ∃ w : List Bool, w.length = p.eval (encRotationInstance encUnit ternary).length ∧
        V (ternary, w) = true := by
  obtain ⟨p, V, hV, hcorrect⟩ := RotationCSPSAT.mem_NP encUnit (fun _ => 3) (fun _ _ => true)
  exact ⟨p, V, hV, (hcorrect ternary).mp
    ⟨by decide, by decide, fun _ => false, by decide⟩⟩

-- Mirroring a ternary order fails even though its underlying rotation has numerical genus zero.
example : (⟨ternary.constraints, ⟨[0, 5, 2, 1, 4, 3]⟩⟩ : RotationInstance Unit) ∉
    RotationCSPSAT (fun _ => 3) (fun _ _ => true) := by
  intro h
  have hbad : verifyRotationCertificate ternary.constraints ⟨[0, 5, 2, 1, 4, 3]⟩ = false :=
    by decide
  exact Bool.false_ne_true (hbad.symm.trans h.2.1)

example : (⟨ternary.constraints, ⟨[0, 3, 2, 5, 4, 2 ^ 100]⟩⟩ : RotationInstance Unit) ∉
    RotationCSPSAT (fun _ => 3) (fun _ _ => true) := by
  intro h
  have hbad : verifyRotationCertificate ternary.constraints ⟨[0, 3, 2, 5, 4, 2 ^ 100]⟩ = false :=
    by decide
  exact Bool.false_ne_true (hbad.symm.trans h.2.1)

example : ternary ∉ RotationCSPSAT (fun _ => 2) (fun _ _ => true) := by
  intro h
  have hw := h.1 ⟨(), [2 ^ 100, 9, 7]⟩ (by simp)
  contradiction

example : (⟨[⟨true, []⟩], ⟨[]⟩⟩ : RotationInstance Bool) ∈
    RotationCSPSAT (fun _ => 0) (fun b _ => b) :=
  ⟨by decide, by decide, fun _ => false, by decide⟩

example : (⟨[⟨false, []⟩], ⟨[]⟩⟩ : RotationInstance Bool) ∉
    RotationCSPSAT (fun _ => 0) (fun b _ => b) := by
  rintro ⟨_, _, σ, hσ⟩
  simp [CSP.eval, Constraint.eval] at hσ

example : (⟨[], ⟨[]⟩⟩ : RotationInstance Empty) ∈
    RotationCSPSAT (fun e => nomatch e) (fun e _ => nomatch e) :=
  ⟨by decide, by decide, fun _ => false, by decide⟩

end CSPRotationSATTests

end CslibFrontierTests.Merged.CSPRotationSAT

namespace CslibFrontierTests.Merged.CSPRotationOneHotHardness

namespace CslibFrontierTests.CSPRotationOneHotHardness

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP Cslib.Complexity.CSP.OneHot3

/-- A raw positive clause with one repeated large name and four actual argument positions. -/
def wide : CNF ℕ := [[(2 ^ 250, true), (2 ^ 250, true), (2 ^ 250, true), (2 ^ 250, true)]]

example : compileThreeSAT [] ∈ RotationCSPSAT arity sem := by
  apply (mem_compileThreeSAT_iff []).mpr
  exact ⟨by simp, ⟨fun _ => false, rfl⟩⟩

example : wide.Satisfiable ∧ verifyRotationCertificate (compileThreeSAT wide).constraints
      (compileThreeSAT wide).rotation = true ∧
    compileThreeSAT wide ∉ RotationCSPSAT arity sem := by
  refine ⟨⟨fun _ => true, rfl⟩, verifyRotationCertificate_compileThreeSAT wide, ?_⟩
  rw [mem_compileThreeSAT_iff]
  simp [ThreeSAT, wide]

end CslibFrontierTests.CSPRotationOneHotHardness

end CslibFrontierTests.Merged.CSPRotationOneHotHardness
