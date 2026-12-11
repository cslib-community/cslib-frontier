/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.FourthRootHierarchyParams
public import CslibFrontier.Computability.StreamArithmetic.NumFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The functions of the hierarchy as normalized expressions

The functions of `Matrix.FourthRootHierarchyParams.concreteParams` have rational thresholds. So they
are computed by normalized expressions. The argument `t` is given by an expression with the value
`2 ^ (-s) * t`. The correction ramp is divided by `2 ^ s`.

## Main definitions

* `Matrix.FourthRootHierarchyParams.exprQ`, `Matrix.FourthRootHierarchyParams.exprχ`,
  `Matrix.FourthRootHierarchyParams.exprϕ`, `Matrix.FourthRootHierarchyParams.exprρ`,
  `Matrix.FourthRootHierarchyParams.exprγ`, `Matrix.FourthRootHierarchyParams.exprκ`: the
  expressions.

## Main results

* `Matrix.FourthRootHierarchyParams.exprQ_spec`, `Matrix.FourthRootHierarchyParams.exprχ_spec`,
  `Matrix.FourthRootHierarchyParams.exprϕ_spec`, `Matrix.FourthRootHierarchyParams.exprρ_spec`,
  `Matrix.FourthRootHierarchyParams.exprγ_spec`, `Matrix.FourthRootHierarchyParams.exprκ_spec`: they
  are normalized, and their values.
-/

public section

namespace Matrix.FourthRootHierarchyParams

open Cslib Cslib.StreamArithmetic

variable {ι : Type} {a : ι → ℝ} (s : ℕ) (x : NumExpr ι)

/-- The correction ramp, divided by `2 ^ s`. -/
def exprQ : NumExpr ι := .ramp (1 / 2048) (1 / 6144) s x

/-- The cutoff of copies. -/
def exprχ : NumExpr ι := .switch (1 / 128) (1 / 64) s x

/-- The cutoff of detectors. -/
def exprϕ : NumExpr ι := .switch (1 / 819200) (1 / 409600) s x

/-- The row gate. -/
def exprρ : NumExpr ι := .coSwitch (1 / 819200000) (1 / 409600000) s x

/-- The cutoff `γ`. -/
def exprγ : NumExpr ι := .coSwitch (1 / 2) (4 / 5) s x

/-- The cutoff `κ`. -/
def exprκ : NumExpr ι := .switch (1 / 4) (1 / 2) s x

/-- The copy cutoff adds only polynomial and clipping nodes. -/
theorem exprκ_noReciprocal (hx : x.NoReciprocal) : (exprκ s x).NoReciprocal :=
  hx.switch _ _ _

variable {x} (hx : x.Valid a)
include hx

private theorem valid_switch' {α β : ℚ} (h : α < β) (hα : 0 ≤ α) (hβ : β ≤ 1) :
    (NumExpr.switch α β s x).Valid a ∧ (NumExpr.coSwitch α β s x).Valid a := by
  have hs : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hs' : (1 : ℚ) ≤ 2 ^ (s + 1) := one_le_pow₀ (by norm_num)
  have h₁ : |α| ≤ 2 ^ s := by
    rw [abs_of_nonneg hα]
    linarith
  exact ⟨NumExpr.valid_switch hx h h₁ (by linarith), NumExpr.valid_coSwitch hx h h₁ (by linarith)⟩

theorem exprQ_spec : (exprQ s x).Valid a ∧
    (exprQ s x).eval a = concreteParams.Q (2 ^ s * x.eval a) / 2 ^ s := by
  have hs : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  refine ⟨NumExpr.valid_ramp hx (by norm_num) (by linarith) (by norm_num) (by linarith), ?_⟩
  rw [exprQ, NumExpr.eval_ramp hx (by norm_num) (by norm_num) (by linarith), concreteParams,
    concrete_Q]
  norm_num

theorem exprχ_spec : (exprχ s x).Valid a ∧
    (exprχ s x).eval a = concreteParams.χ (2 ^ s * x.eval a) := by
  refine ⟨(valid_switch' s hx (by norm_num) (by norm_num) (by norm_num)).1, ?_⟩
  rw [exprχ, NumExpr.eval_switch (by norm_num), concreteParams, concrete_χ]
  norm_num

theorem exprϕ_spec : (exprϕ s x).Valid a ∧
    (exprϕ s x).eval a = concreteParams.ϕ (2 ^ s * x.eval a) := by
  refine ⟨(valid_switch' s hx (by norm_num) (by norm_num) (by norm_num)).1, ?_⟩
  rw [exprϕ, NumExpr.eval_switch (by norm_num), concreteParams, concrete_ϕ]
  norm_num

theorem exprρ_spec : (exprρ s x).Valid a ∧
    (exprρ s x).eval a = concreteParams.ρ (2 ^ s * x.eval a) := by
  refine ⟨(valid_switch' s hx (by norm_num) (by norm_num) (by norm_num)).2, ?_⟩
  rw [exprρ, NumExpr.eval_coSwitch (by norm_num), concreteParams, concrete_ρ]
  norm_num

theorem exprγ_spec : (exprγ s x).Valid a ∧
    (exprγ s x).eval a = concreteParams.γ (2 ^ s * x.eval a) := by
  refine ⟨(valid_switch' s hx (by norm_num) (by norm_num) (by norm_num)).2, ?_⟩
  rw [exprγ, NumExpr.eval_coSwitch (by norm_num), concreteParams, concrete_γ]
  norm_num

theorem exprκ_spec : (exprκ s x).Valid a ∧
    (exprκ s x).eval a = concreteParams.κ (2 ^ s * x.eval a) := by
  refine ⟨(valid_switch' s hx (by norm_num) (by norm_num) (by norm_num)).1, ?_⟩
  rw [exprκ, NumExpr.eval_switch (by norm_num), concreteParams, concrete_κ]
  norm_num

end Matrix.FourthRootHierarchyParams
