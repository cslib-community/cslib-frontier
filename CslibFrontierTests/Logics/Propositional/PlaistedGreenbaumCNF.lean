/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.MaxSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.MaxTwoSAT
import CslibFrontier.Logics.Propositional.MaxSAT
import CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF
import CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF.Numbered
import CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF.Refutation
import CslibFrontier.Logics.Propositional.TseitinCNF
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! # Tests for Plaisted–Greenbaum CNF, Tseitin CNF, and weighted MaxSAT -/

set_option linter.privateModule false

/-! ## Logics/Propositional/PlaistedGreenbaumCNF.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.PlaistedGreenbaumCNF

open Cslib.Logic.PL Cslib.Logic.PL.Proposition

private abbrev p : Proposition (Fin 2) := .atom 0
private abbrev q : Proposition (Fin 2) := .atom 1

/-- Negation, written with the constructors. -/
private abbrev neg (A : Proposition (Fin 2)) : Proposition (Fin 2) := .imp A .falsum

/-- Contraposition, `(p → q) → ¬q → ¬p`. -/
private abbrev contraposition : Proposition (Fin 2) := .imp (.imp p q) (.imp (neg q) (neg p))

example : (Proposition.and p q).plaistedGreenbaumCNF =
    [[(.inr (.and p q), true)],
      [(.inr (.and p q), false), (.inl 0, true)],
      [(.inr (.and p q), false), (.inl 1, true)]] := rfl

-- Twelve clauses against the Tseitin transformation's twenty-two.
example : (neg contraposition).plaistedGreenbaumCNF.length = 12 := by decide

-- The negation of a tautology still has an unsatisfiable transformation.
example : ¬ (neg contraposition).plaistedGreenbaumCNF.Satisfiable := by
  rw [satisfiable_plaistedGreenbaumCNF_iff]
  decide

/-- `(p ∧ q) ∨ p`, where `p ∧ q` occurs positively. -/
private abbrev disj : Proposition (Fin 2) := .or (.and p q) p

/-- The atoms and the disjunction are true, the conjunction's variable is false. -/
private def σ : Fin 2 ⊕ Proposition (Fin 2) → Bool
  | .inr (.and _ _) => false
  | _ => true

-- `σ` is a model of the Plaisted–Greenbaum transformation that differs from the extension of its
-- atoms on a variable of the formula, so it is not a model of the Tseitin transformation.
example : disj.plaistedGreenbaumCNF.eval σ = true := by decide

example : σ (.inr (.and p q)) ≠ tseitinExtend (σ ∘ Sum.inl) (.inr (.and p q)) := by decide

example : disj.tseitinCNF.eval σ = false := by decide

-- In general, models over a nonempty type of atoms are not determined by the atoms.
example : ¬ ∀ (A : Proposition (Fin 2)) (σ τ : Fin 2 ⊕ Proposition (Fin 2) → Bool),
    A.plaistedGreenbaumCNF.eval σ = true → A.plaistedGreenbaumCNF.eval τ = true →
      σ ∘ Sum.inl = τ ∘ Sum.inl → ∀ y ∈ A.plaistedGreenbaumCNF.vars, σ y = τ y :=
  not_forall_eq_of_eval_plaistedGreenbaumCNF

end CslibFrontierTests.Logics.Propositional.PlaistedGreenbaumCNF
end

/-! ## Logics/Propositional/PlaistedGreenbaumCNF/Numbered.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.PlaistedGreenbaumCNF.Numbered

open Cslib.Logic.PL Cslib.Logic.PL.Proposition

private abbrev p : Proposition (Fin 2) := .atom 0
private abbrev q : Proposition (Fin 2) := .atom 1

/-- Negation, written with the constructors. -/
private abbrev neg (A : Proposition (Fin 2)) : Proposition (Fin 2) := .imp A .falsum

/-- Contraposition, `(p → q) → ¬q → ¬p`. -/
private abbrev contraposition : Proposition (Fin 2) := .imp (.imp p q) (.imp (neg q) (neg p))

example : (Proposition.and p q).plaistedGreenbaumNumberedCNF =
    [[(2, true)], [(2, false), (0, true)], [(2, false), (1, true)]] := rfl

-- The antecedent `p ∧ q` is negative: it keeps the clause `p ∧ q → 2` only.
example : (Proposition.imp (.and p q) p).plaistedGreenbaumNumberedCNF =
    [[(3, true)], [(3, false), (2, false), (0, true)], [(2, true), (0, false), (1, false)]] := rfl

-- `⊥` at negative polarity has no clause; at positive polarity it has the unit clause `¬x`.
example : (neg (neg p)).plaistedGreenbaumNumberedCNF =
    [[(5, true)], [(5, false), (3, false), (4, true)], [(4, false)],
      [(3, true), (0, true)], [(3, true), (2, false)]] := by decide +kernel

-- Equal subformulas get different numbers, renamed to the same variable.
example : (Proposition.or (.and p p) (.and p p)).plaistedGreenbaumNumberedCNF.length = 6 := rfl

example : (Proposition.or (.and p p) (.and p p)).plaistedGreenbaumNumberedVar 2 =
    (Proposition.or (.and p p) (.and p p)).plaistedGreenbaumNumberedVar 3 := rfl

example : (neg contraposition).plaistedGreenbaumNumberedCNF.length = 12 ∧
    (neg contraposition).tseitinCNF.length = 22 := by decide +kernel

example : ¬ (neg contraposition).plaistedGreenbaumNumberedCNF.Satisfiable := by
  rw [satisfiable_plaistedGreenbaumNumberedCNF_iff]
  decide

example : (neg (.imp p q)).plaistedGreenbaumNumberedCNF.Satisfiable := by
  rw [satisfiable_plaistedGreenbaumNumberedCNF_iff]
  decide

example : (neg contraposition).plaistedGreenbaumNumberedCNF.length ≤
    2 * (neg contraposition).size + 1 :=
  length_plaistedGreenbaumNumberedCNF_le _

end CslibFrontierTests.Logics.Propositional.PlaistedGreenbaumCNF.Numbered
end

/-! ## Logics/Propositional/PlaistedGreenbaumCNF/Refutation.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.PlaistedGreenbaumCNF.Refutation

open Cslib.Logic.PL Cslib.Logic.PL.Proposition
open Std.Tactic.BVDecide (LRAT.IntAction)

private abbrev p : Proposition (Fin 2) := .atom 0
private abbrev q : Proposition (Fin 2) := .atom 1

/-- Negation, written with the constructors. -/
private abbrev neg (A : Proposition (Fin 2)) : Proposition (Fin 2) := .imp A .falsum

/-- Contraposition, `(p → q) → ¬q → ¬p`. -/
private abbrev contraposition : Proposition (Fin 2) := .imp (.imp p q) (.imp (neg q) (neg p))

/-- A refutation of the numbered Plaisted–Greenbaum transformation of `¬contraposition`. -/
private def cert : Array LRAT.IntAction := #[
  .addRup 13 #[-9, 10] #[1, 2],
  .addRup 14 #[-9] #[3, 13],
  .addRup 15 #[3] #[14, 4],
  .addRup 16 #[-8] #[14, 5],
  .addRup 17 #[5] #[16, 6],
  .addRup 18 #[-7] #[16, 7],
  .addRup 19 #[1] #[18, 8],
  .addRup 20 #[-6] #[18, 9],
  .addRup 21 #[-2, 4] #[17, 10],
  .addRup 22 #[-2] #[11, 21],
  .addEmpty 23 #[15, 19, 22, 12]]

private theorem cert_ok :
    (neg contraposition).plaistedGreenbaumNumberedCNF.checkLRUP cert = true := by
  decide

/-- Contraposition over `Prop`, from the certificate. -/
example (a b : Prop) : (a → b) → ¬b → ¬a := by
  simpa using eval_prop_of_checkLRATRat (CNF.checkLRATRat_of_checkLRUP cert_ok) ![a, b]

/-- The same certificate gives the truth-table statement. -/
example (v : Fin 2 → Bool) : contraposition.eval v = true :=
  eval_of_checkLRATRat (CNF.checkLRATRat_of_checkLRUP cert_ok) v

/-- The accepted certificate with one wrong hint, 3 for 2 in its first step, is rejected. -/
example : (neg contraposition).plaistedGreenbaumNumberedCNF.checkLRUP
    (cert.set! 0 (.addRup 13 #[-9, 10] #[1, 3])) = false := by
  decide

end CslibFrontierTests.Logics.Propositional.PlaistedGreenbaumCNF.Refutation
end

/-! ## Logics/Propositional/TseitinCNF.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.TseitinCNF

open Cslib.Logic.PL Cslib.Logic.PL.Proposition

private abbrev p : Proposition (Fin 2) := .atom 0
private abbrev q : Proposition (Fin 2) := .atom 1

/-- Negation, written with the constructors. -/
private abbrev neg (A : Proposition (Fin 2)) : Proposition (Fin 2) := .imp A .falsum

/-- Contraposition, `(p → q) → ¬q → ¬p`. -/
private abbrev contraposition : Proposition (Fin 2) := .imp (.imp p q) (.imp (neg q) (neg p))

example : (Proposition.and p q).tseitinCNF =
    [[(.inr (.and p q), true)],
      [(.inr (.and p q), false), (.inl 0, true)],
      [(.inr (.and p q), false), (.inl 1, true)],
      [(.inr (.and p q), true), (.inl 0, false), (.inl 1, false)]] := rfl

-- One unit clause, three clauses per binary connective and one per occurrence of `⊥`.
example : (neg contraposition).tseitinCNF.length = 22 := by decide

example : (neg contraposition).tseitinCNF.length ≤ 3 * (neg contraposition).size + 1 :=
  length_tseitinCNF_le _

-- The negation of a tautology has an unsatisfiable transformation.
example : ¬ (neg contraposition).tseitinCNF.Satisfiable := by
  rw [satisfiable_tseitinCNF_iff]
  decide

-- The negation of a non-tautology has a satisfiable transformation.
example : (neg (.imp p q)).tseitinCNF.Satisfiable := by
  rw [satisfiable_tseitinCNF_iff]
  decide

-- A model of the transformation restricts to a model of the proposition: `p ∧ q` holds at the
-- atoms of the extension of the valuation making both true.
example : (Proposition.and p q).tseitinCNF.eval (tseitinExtend fun _ => true) = true := by
  rw [eval_tseitinCNF_tseitinExtend]
  rfl

-- Two models of the transformation of `p ∧ q` that agree on the atoms agree on the variable of
-- the conjunction.
example {σ τ : Fin 2 ⊕ Proposition (Fin 2) → Bool} (hσ : (Proposition.and p q).tseitinCNF.eval σ)
    (hτ : (Proposition.and p q).tseitinCNF.eval τ) (hatoms : σ ∘ Sum.inl = τ ∘ Sum.inl) :
    σ (.inr (.and p q)) = τ (.inr (.and p q)) :=
  eq_of_eval_tseitinCNF hσ hτ hatoms
    (CNF.mem_vars.2 ⟨_, List.mem_cons_self, true, List.mem_singleton_self _⟩)

end CslibFrontierTests.Logics.Propositional.TseitinCNF
end

/-! ## Logics/Propositional/MaxSAT.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.MaxSAT

open Cslib.Logic.PL Cslib.Logic.PL.Proposition Cslib.Logic.PL.MaxSAT

/-! ### Clausal weighted partial instances -/

/-- Hard clause `x₀ ∨ x₁`, soft unit clauses `¬x₀` (weight `5`), `¬x₁` (weight `3`), and
`x₁` (weight `2`). Minimizing cost forces `x₀ = false, x₁ = true` for cost `3`. -/
private def sampleClausal : MaxSAT (Fin 2) where
  hard := [[(0, true), (1, true)]]
  soft := [([(0, false)], 5), ([(1, false)], 3), ([(1, true)], 2)]

example : sampleClausal.computeOptimum = ((3 : ℕ) : WithTop ℕ) := by decide

example : sampleClausal.optimum = ((3 : ℕ) : WithTop ℕ) := by
  rw [← sampleClausal.computeOptimum_eq_optimum]
  decide

example : sampleClausal.maxSatisfiedWeight = ((7 : ℕ) : WithBot ℕ) := by
  refine (maxSatisfiedWeight_eq_coe_iff (t := 7)).2 ⟨⟨fun i => decide (i = 1), ?_, ?_⟩, ?_⟩
  · unfold feasible; decide
  · decide
  · intro σ hσ
    have hle : sampleClausal.optimum ≤ (sampleClausal.cost σ : WithTop ℕ) :=
      optimum_le_cost hσ
    have hopt : sampleClausal.optimum = ((3 : ℕ) : WithTop ℕ) := by
      rw [← sampleClausal.computeOptimum_eq_optimum]
      decide
    rw [hopt] at hle
    have hc : 3 ≤ sampleClausal.cost σ := WithTop.coe_le_coe.1 hle
    have hsum := sampleClausal.cost_add_satisfiedWeight σ
    have htot : sampleClausal.totalWeight = 10 := rfl
    omega

/-- An infeasible weighted partial instance (`hard := [x₀, ¬x₀]`). -/
private def infeasibleClausal : MaxSAT (Fin 1) where
  hard := [[(0, true)], [(0, false)]]
  soft := [([(0, true)], 4)]

example : infeasibleClausal.computeOptimum = ⊤ := by decide

example : infeasibleClausal.optimum = ⊤ := by
  rw [← infeasibleClausal.computeOptimum_eq_optimum]
  decide

example : infeasibleClausal.maxSatisfiedWeight = ⊥ :=
  infeasibleClausal.maxSatisfiedWeight_eq_bot_iff.2 (by
    rw [← infeasibleClausal.optimum_eq_top_iff, ← infeasibleClausal.computeOptimum_eq_optimum]
    decide)

/-! ### Propositional MaxSAT with a non-clause soft proposition -/

private abbrev a : Proposition (Fin 3) := .atom 0
private abbrev b : Proposition (Fin 3) := .atom 1
private abbrev c : Proposition (Fin 3) := .atom 2

/-- Hard constraints force `a = true` and `b = true`; soft propositions are the non-clause
implication `(a ∧ b) → c` with weight `2`, and `¬c` with weight `5`. The optimum falsifies
`(a ∧ b) → c` and pays `2`. -/
private def sampleProp : PropMaxSAT (Fin 3) where
  hard := [a, b]
  soft := [(.imp (.and a b) c, 2), (.neg c, 5)]

example : sampleProp.computeOptimum = ((2 : ℕ) : WithTop ℕ) := by decide

example : sampleProp.toTseitin.computeOptimum = ((2 : ℕ) : WithTop ℕ) := by decide

example : sampleProp.toPlaistedGreenbaum.computeOptimum = ((2 : ℕ) : WithTop ℕ) := by decide

example : sampleProp.optimum = ((2 : ℕ) : WithTop ℕ) := by
  rw [← sampleProp.computeOptimum_eq_optimum]
  decide

example : sampleProp.toTseitin.optimum = ((2 : ℕ) : WithTop ℕ) := by
  rw [sampleProp.optimum_toTseitin, ← sampleProp.computeOptimum_eq_optimum]
  decide

example : sampleProp.toPlaistedGreenbaum.optimum = ((2 : ℕ) : WithTop ℕ) := by
  rw [sampleProp.optimum_toPlaistedGreenbaum, ← sampleProp.computeOptimum_eq_optimum]
  decide

-- Plaisted–Greenbaum has strictly fewer hard clauses than Tseitin while preserving the optimum.
example : sampleProp.toPlaistedGreenbaum.hard.length < sampleProp.toTseitin.hard.length := by
  decide

example : ∀ cl ∈ sampleProp.toTseitin.hard, cl.length ≤ 3 :=
  fun _ hcl => sampleProp.length_le_three_of_mem_toTseitin_hard hcl

example : ∀ cl ∈ sampleProp.toPlaistedGreenbaum.hard, cl.length ≤ 3 :=
  fun _ hcl => sampleProp.length_le_three_of_mem_toPlaistedGreenbaum_hard hcl

-- In Plaisted–Greenbaum, setting auxiliary subformula variables artificially false can make the
-- translation's cost strictly exceed the atom restriction's cost.
private def extraCostPGAssignment : Fin 3 ⊕ Proposition (Fin 3) → Bool
  | .inl 0 => true
  | .inl 1 => true
  | .inl 2 => false
  | .inr (.and (.atom 0) (.atom 1)) => true
  | .inr (.imp (.atom 2) .falsum) => false
  | .inr _ => false

example : sampleProp.toPlaistedGreenbaum.feasible extraCostPGAssignment := by
  unfold feasible
  decide

example : sampleProp.cost (extraCostPGAssignment ∘ Sum.inl) <
    sampleProp.toPlaistedGreenbaum.cost extraCostPGAssignment := by
  decide

/-! ### Complexity bridges -/

private def sampleFG : Cslib.Complexity.MaxSAT.Instance :=
  ⟨2, [[(0, true)], [(0, false)], [(1, true)]]⟩

example : Cslib.Complexity.MaxSAT.optimum sampleFG = 2 := by decide

example : (Cslib.Logic.PL.MaxSAT.unweighted sampleFG.clauses).optimum = ((1 : ℕ) : WithTop ℕ) := by
  rw [Cslib.Complexity.MaxSAT.logic_optimum_unweighted_eq sampleFG (by decide)]
  decide

private def sampleOutOfRangeFG : Cslib.Complexity.MaxSAT.Instance :=
  ⟨1, [[(1, true)]]⟩

example : (Cslib.Complexity.MaxSAT.toLogicMaxSAT sampleOutOfRangeFG).computeOptimum = 1 := by
  decide

example : (Cslib.Logic.PL.MaxSAT.unweighted sampleOutOfRangeFG.clauses).computeOptimum = 0 := by
  decide

private def sampleQueryInst : Cslib.Complexity.MaxSAT.Instance :=
  ⟨2, [[(0, true), (1, false)], [(0, false)], [(1, true)]]⟩

example : (⟨sampleQueryInst, 2⟩ : Cslib.Complexity.MaxSAT.Query) ∈
    Cslib.Complexity.MaxSAT.ThresholdLanguage := by
  rw [Cslib.Complexity.MaxSAT.mem_thresholdLanguage_iff_hasCostAtMost _ (by decide)]
  refine ⟨by decide, fun _ => true, feasible_unweighted _ _, by decide⟩

private def sampleTwoSAT : Cslib.Complexity.MaxTwoSATInstance :=
  ⟨[[(0, true)], [(0, false), (1, true)]], 2⟩

example : sampleTwoSAT ∈ Cslib.Complexity.MaxTwoSAT := by
  rw [Cslib.Complexity.mem_maxTwoSAT_iff_optimum]
  refine ⟨by decide, by decide, ?_⟩
  rw [← (unweighted sampleTwoSAT.formula).computeOptimum_eq_optimum]
  decide

end CslibFrontierTests.Logics.Propositional.MaxSAT
end
