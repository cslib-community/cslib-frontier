/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Canonical
-- `#guard` evaluates the canonical-form operations at compile time.
public meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Canonical

/-! Ordinary-import tests for `Elaborate.Canonical`
(`CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Canonical`).

Verifies that a `module` client importing `Elaborate.Canonical` without `import all` can construct
`Normal` hypotheses, unfold `Key.WF`, `Key.Rep`, and `ofKey`, compose the canonical-form agreement
theorems across kernel cutting-planes operations, and observe the boundary counterexamples that make
the remaining hypotheses (`Normal` on `fadd_keyOf` and `keyOfParsed_eq`, `0 < m` on `fdiv_keyOf`)
necessary. -/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.VeriPBCanonical

open Cslib.Logic.PL Cslib.Logic.PL.PBConstr Cslib.Logic.PL.VeriPB.Elab

/-- `2 x₂ + x₁ ≥ 2`: normal form with unsorted variables. -/
def c₁ : PBConstr := ⟨[(2, (2, true)), (1, (1, true))], 2⟩

/-- `2 ¬x₂ + x₁ ≥ 2`: normal form whose `x₂` literal cancels with `c₁`. -/
def c₂ : PBConstr := ⟨[(2, (2, false)), (1, (1, true))], 2⟩

/-- `x₁ + ¬x₁ ≥ 0`: non-normal constraint whose normalization clamps the degree at `0`. -/
def cNonNorm : PBConstr := ⟨[(1, (1, true)), (1, (1, false))], 0⟩

/-- `2 x₁ ≥ 2`: normal constraint demonstrating non-invariance of `add` under normalization. -/
def cTwo : PBConstr := ⟨[(2, (1, true))], 2⟩

/-- `x₁ ≥ 1`: unit constraint for boundary checks. -/
def cUnit : PBConstr := ⟨[(1, (1, true))], 1⟩

-- Boundary counterexamples showing why `Normal` on `fadd_keyOf`/`keyOfParsed_eq` and `0 < m` on
-- `fdiv_keyOf` cannot be dropped.
#guard fadd (keyOf cNonNorm) (keyOf cTwo) != keyOf (cNonNorm.add cTwo)
#guard fdiv (keyOf cUnit) 0 != keyOf (cUnit.div 0)
#guard keyOfParsed cNonNorm != keyOf cNonNorm

-- The four unconditional operations agree with the kernel even on non-normal `cNonNorm`.
#guard fmul (keyOf cNonNorm) 3 == keyOf (cNonNorm.mul 3)
#guard fdiv (keyOf cNonNorm) 2 == keyOf (cNonNorm.div 2)
#guard fsat (keyOf cNonNorm) == keyOf cNonNorm.saturate
#guard fweaken (keyOf cNonNorm) 1 == keyOf (cNonNorm.weaken 1)

-- Adding contradictory unit constraints produces a canonical contradiction.
#guard (fadd (keyOf cUnit) (keyOf ⟨[(1, (1, false))], 1⟩)).isContradiction
#guard !(fadd (keyOf c₁) (keyOf c₂)).isContradiction

/-- Composing `fadd`, `fmul`, `fdiv`, `fsat`, `fweaken`, and `Key.isContradiction` tracks the
kernel's cutting-planes rules through ordinary imports. -/
example :
    (fweaken (fsat (fdiv (fmul (fadd (keyOf c₁) (keyOf c₂)) 3) 2)) 1).isContradiction =
      decide ((((c₁.add c₂).mul 3).div 2).saturate.weaken 1).normalize.IsContradiction := by
  have h₁ : Normal c₁.terms := ⟨by decide, by decide⟩
  have h₂ : Normal c₂.terms := ⟨by decide, by decide⟩
  rw [fadd_keyOf h₁ h₂, fmul_keyOf, fdiv_keyOf _ (by decide), fsat_keyOf, fweaken_keyOf,
    isContradiction_keyOf]

/-- `normal_normalize` discharges `Normal` when chaining `fadd_keyOf` after a kernel operation. -/
example (l : Literal ℕ) :
    fadd (fadd (keyOf c₁) (keyOf c₂)) (litKey l) = keyOf ((c₁.add c₂).add (litAxiom l)) := by
  have h₁ : Normal c₁.terms := ⟨by decide, by decide⟩
  have h₂ : Normal c₂.terms := ⟨by decide, by decide⟩
  have hl : Normal (litAxiom l).terms := ⟨by simp [litAxiom], by simp [litAxiom]⟩
  rw [fadd_keyOf h₁ h₂, litKey_eq]
  exact fadd_keyOf (normal_normalize _) hl

/-- `Key.WF`, `Key.Rep`, and `ofKey` are usable under ordinary imports. -/
example (σ : ℕ → Bool) :
    keyOf (ofKey (keyOf c₁)) = keyOf c₁ ∧ ((ofKey (keyOf c₁)).Holds σ ↔ c₁.Holds σ) :=
  ⟨keyOf_ofKey (keyOf_spec c₁).1, holds_ofKey_keyOf σ c₁⟩

/-- The parsed-constraint fast paths agree with `keyOf`, `normalize`, and `negate` on `c₁`. -/
example :
    keyOfParsed c₁ = keyOf c₁ ∧ normalizeParsed c₁ = c₁.normalize ∧
      negateParsed c₁ = c₁.negate := by
  have h₁ : Normal c₁.terms := ⟨by decide, by decide⟩
  exact ⟨keyOfParsed_eq h₁, normalizeParsed_eq h₁, negateParsed_eq h₁⟩

end CslibFrontierTests.Logics.Propositional.VeriPBCanonical
