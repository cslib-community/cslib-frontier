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
`Normal` hypotheses, unfold `Key.WF`, `Key.Rep`, and `ofKey` on concrete `Key` values, compose the
canonical-form agreement theorems across kernel cutting-planes operations, apply `fadd_keyOf` to a
distinct-variable constraint with a zero-coefficient term, and observe the boundary counterexamples
showing why the remaining hypotheses cannot be dropped:
* distinct variables on `fadd_keyOf` (duplicate variable `x₁ + ¬x₁ ≥ 0`),
* both distinct variables and positive coefficients (`Normal`) on `keyOfParsed_eq`,
  `normalizeParsed_eq`, and `negateParsed_eq`,
* `0 < m` on `fdiv_keyOf`, and
* `k.WF` (both variable order and coefficient positivity) on `keyOf_ofKey` and `eq_keyOf`. -/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.VeriPBCanonical

open Cslib.Logic.PL Cslib.Logic.PL.PBConstr Cslib.Logic.PL.VeriPB.Elab

/-- `2 x₂ + x₁ ≥ 2`: normal form with unsorted variables. -/
def c₁ : PBConstr := ⟨[(2, (2, true)), (1, (1, true))], 2⟩

/-- `2 ¬x₂ + x₁ ≥ 2`: normal form whose `x₂` literal cancels with `c₁`. -/
def c₂ : PBConstr := ⟨[(2, (2, false)), (1, (1, true))], 2⟩

/-- `x₁ + ¬x₁ ≥ 0`: duplicate variable whose normalization clamps the degree at `0`. -/
def cDup : PBConstr := ⟨[(1, (1, true)), (1, (1, false))], 0⟩

/-- `0 ¬x₁ + 2 x₂ ≥ 1`: distinct variables, non-normal (zero-coefficient term). -/
def cZero : PBConstr := ⟨[(0, (1, false)), (2, (2, true))], 1⟩

/-- `2 x₁ ≥ 2`: normal constraint demonstrating non-invariance of `add` under normalization when a
variable repeats. -/
def cTwo : PBConstr := ⟨[(2, (1, true))], 2⟩

/-- `x₁ ≥ 1`: unit constraint for boundary checks. -/
def cUnit : PBConstr := ⟨[(1, (1, true))], 1⟩

/-- Concrete well-formed canonical form of `c₁`. -/
def k₁ : Key := { terms := #[⟨1, true, 1⟩, ⟨2, true, 2⟩], degree := 2 }

/-- Non-`WF` key representing `c₁` with unsorted variables (`2` before `1`). -/
def kBadOrder : Key := { terms := #[⟨2, true, 2⟩, ⟨1, true, 1⟩], degree := 2 }

/-- Non-`WF` key with a zero-coefficient term. -/
def kBadZero : Key := { terms := #[⟨1, true, 0⟩], degree := 0 }

-- Duplicate-variable counterexamples for `fadd_keyOf` and the parsed-constraint fast paths.
#guard fadd (keyOf cDup) (keyOf cTwo) != keyOf (cDup.add cTwo)
#guard keyOfParsed cDup != keyOf cDup
#guard normalizeParsed cDup != cDup.normalize
#guard negateParsed cDup != cDup.negate

-- Zero-coefficient counterexamples showing why `0 < t.1` in `Normal` is essential for all three
-- parsed-constraint fast paths.
#guard keyOfParsed cZero != keyOf cZero
#guard normalizeParsed cZero != cZero.normalize
#guard negateParsed cZero != cZero.negate

-- Divisor `0` counterexample for `fdiv_keyOf`.
#guard fdiv (keyOf cUnit) 0 != keyOf (cUnit.div 0)

-- Non-`WF` `Key` counterexamples for `keyOf_ofKey` and `eq_keyOf`.
#guard keyOf (ofKey kBadOrder) != kBadOrder
#guard kBadOrder != keyOf c₁
#guard keyOf (ofKey kBadZero) != kBadZero

-- Positive boundary checks: `fadd` agrees on distinct-variable constraints with a `0`-coeff term,
-- and the four unconditional operations agree even on `cDup`.
#guard fadd (keyOf cZero) (keyOf c₂) == keyOf (cZero.add c₂)
#guard fmul (keyOf cDup) 3 == keyOf (cDup.mul 3)
#guard fdiv (keyOf cDup) 2 == keyOf (cDup.div 2)
#guard fsat (keyOf cDup) == keyOf cDup.saturate
#guard fweaken (keyOf cDup) 1 == keyOf (cDup.weaken 1)

-- Adding contradictory unit constraints produces a canonical contradiction.
#guard (fadd (keyOf cUnit) (keyOf ⟨[(1, (1, false))], 1⟩)).isContradiction
#guard !(fadd (keyOf c₁) (keyOf c₂)).isContradiction

/-- Composing `fadd`, `fmul`, `fdiv`, `fsat`, `fweaken`, and `Key.isContradiction` tracks the
kernel's cutting-planes rules through ordinary imports. -/
example :
    (fweaken (fsat (fdiv (fmul (fadd (keyOf c₁) (keyOf c₂)) 3) 2)) 1).isContradiction =
      decide ((((c₁.add c₂).mul 3).div 2).saturate.weaken 1).normalize.IsContradiction := by
  have h₁ : (c₁.terms.map termVar).Nodup := by decide
  have h₂ : (c₂.terms.map termVar).Nodup := by decide
  rw [fadd_keyOf h₁ h₂, fmul_keyOf, fdiv_keyOf _ (by decide), fsat_keyOf, fweaken_keyOf,
    isContradiction_keyOf]

/-- `fadd_keyOf` applies directly to a distinct-variable constraint with a zero-coefficient term
(`¬ Normal cZero.terms`). -/
example : ¬ Normal cZero.terms ∧ fadd (keyOf cZero) (keyOf c₂) = keyOf (cZero.add c₂) := by
  refine ⟨?_, fadd_keyOf (by decide) (by decide)⟩
  intro h
  have h0 : 0 < (0, (1, false)).1 := h.2 _ (by simp [cZero])
  omega

/-- `normal_normalize` discharges distinctness of variables when chaining `fadd_keyOf` after a
kernel operation. -/
example (l : Literal ℕ) :
    fadd (fadd (keyOf c₁) (keyOf c₂)) (litKey l) = keyOf ((c₁.add c₂).add (litAxiom l)) := by
  have h₁ : (c₁.terms.map termVar).Nodup := by decide
  have h₂ : (c₂.terms.map termVar).Nodup := by decide
  have hl : ((litAxiom l).terms.map termVar).Nodup := by simp [litAxiom]
  rw [fadd_keyOf h₁ h₂, litKey_eq]
  exact fadd_keyOf (normal_normalize _).1 hl

/-- Unfolding `Key.WF`, `Key.Rep`, and `ofKey` directly on a concrete `Key` under ordinary imports
proves `k₁ = keyOf c₁` via `eq_keyOf`, `keyOf (ofKey k₁) = k₁` via `keyOf_ofKey`, and shows
`kBadOrder` satisfies `Key.Rep c₁` while failing `Key.WF`. -/
example (σ : ℕ → Bool) :
    k₁ = keyOf c₁ ∧ keyOf (ofKey k₁) = k₁ ∧ kBadOrder.Rep c₁ ∧ ¬ kBadOrder.WF ∧
      ((ofKey (keyOf c₁)).Holds σ ↔ c₁.Holds σ) := by
  have hwf : k₁.WF := by
    unfold Key.WF
    exact ⟨by decide, by decide⟩
  have hrep : k₁.Rep c₁ := by
    unfold Key.Rep ofKey
    exact ⟨List.Perm.swap _ _ [], rfl⟩
  have hbadRep : kBadOrder.Rep c₁ := by
    unfold Key.Rep ofKey
    exact ⟨List.Perm.refl _, rfl⟩
  have hbadWF : ¬ kBadOrder.WF := by
    unfold Key.WF
    decide
  exact ⟨eq_keyOf hwf hrep, keyOf_ofKey hwf, hbadRep, hbadWF, holds_ofKey_keyOf σ c₁⟩

/-- The parsed-constraint fast paths agree with `keyOf`, `normalize`, and `negate` on `c₁`, and
`keyOf_normalize` / `keyOf_eq_keyOf_iff` relate canonical forms to normalized constraints. -/
example :
    keyOfParsed c₁ = keyOf c₁ ∧ normalizeParsed c₁ = c₁.normalize ∧
      negateParsed c₁ = c₁.negate ∧ keyOf c₁.normalize = keyOf c₁ ∧
      (c₁.normalize.terms.Perm (ofKey k₁).normalize.terms ∧
        c₁.normalize.degree = (ofKey k₁).normalize.degree) := by
  have h₁ : Normal c₁.terms := ⟨by decide, by decide⟩
  have hwf : k₁.WF := ⟨by decide, by decide⟩
  have hrep : k₁.Rep c₁ := ⟨List.Perm.swap _ _ [], rfl⟩
  have heq : keyOf c₁ = keyOf (ofKey k₁) := by
    rw [keyOf_ofKey hwf]
    exact (eq_keyOf hwf hrep).symm
  exact ⟨keyOfParsed_eq h₁, normalizeParsed_eq h₁, negateParsed_eq h₁, keyOf_normalize c₁,
    keyOf_eq_keyOf_iff.1 heq⟩

end CslibFrontierTests.Logics.Propositional.VeriPBCanonical
