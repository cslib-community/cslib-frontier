/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR

/-!
# Client tests for `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR`

Non-vacuity and boundary witnesses covering:
* `MLPoly` idempotence and contradiction annihilation (`x² = x`, `x x̄ = 0`).
* Quotient projection `toMLPoly` killing `boolAxiom` and `X (v, true) * X (v, false)`, while
  leaving `X (v, true) + X (v, false) - 1` nonzero (`K_ml[x, x̄] ≃ₐ[K] K³`).
* Explicit 3-point evaluation `evalThreePointEquiv` at `(0, 0)`, `(1, 0)`, `(0, 1)`.
* Exact literal multiplication (`coeff_lit_mul`), variable renaming (`mapVarsHom`), splitting and
  joining (`MLMono.splitLeft`, `MLMono.splitRight`, `MLMono.join`), and restriction (`restrict`).
-/

public section

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR

open MvPolynomial Cslib.Logic.PL Cslib.Logic.PL.PCRML

/-- `MLPoly` satisfies literal idempotence (`x² = x`) and contradiction annihilation (`x x̄ = 0`),
and `toMLPoly` annihilates both Boolean and contradiction axioms. -/
theorem mlpoly_quotient_relations :
    (MLPoly.lit ((), true) : MLPoly Unit ℚ) * MLPoly.lit ((), true) = MLPoly.lit ((), true) ∧
      (MLPoly.lit ((), true) : MLPoly Unit ℚ) * MLPoly.lit ((), false) = 0 ∧
      MLPoly.toMLPoly (Algebraic.boolAxiom ((), true) : MvPolynomial (Literal Unit) ℚ) = 0 ∧
      MLPoly.toMLPoly
        (X ((), true) * X ((), false) : MvPolynomial (Literal Unit) ℚ) = 0 :=
  ⟨MLPoly.lit_mul_self ((), true), MLPoly.lit_mul_negate ((), true),
    MLPoly.toMLPoly_boolAxiom ((), true), MLPoly.toMLPoly_contradiction ()⟩

-- Boundary check: `K_ml[x, x̄]` does NOT quotient out `x + x̄ - 1`; `evalThreePointEquiv` maps
-- `x + x̄ - 1` to `(-1, 0, 0)`, witnessing `toMLPoly (X ((), true) + X ((), false) - 1) ≠ 0`.
example :
    let p : MLPoly Unit ℚ :=
      MLPoly.toMLPoly (X ((), true) + X ((), false) - 1 : MvPolynomial (Literal Unit) ℚ)
    MLPoly.evalThreePointEquiv p 0 = -1 ∧
      MLPoly.evalThreePointEquiv p 1 = 0 ∧
      MLPoly.evalThreePointEquiv p 2 = 0 ∧
      p ≠ 0 := by
  intro p
  have hp : p = MLPoly.lit ((), true) + MLPoly.lit ((), false) - 1 := by
    simp [p]
  have hT1 : MLMono.ofLit ((), true) ≠ (1 : MLMono Unit) := fun h => by
    have := congrArg (fun u => ((), true) ∈ u.lits) h
    simp at this
  have hF1 : MLMono.ofLit ((), false) ≠ (1 : MLMono Unit) := fun h => by
    have := congrArg (fun u => ((), false) ∈ u.lits) h
    simp at this
  have hTF : MLMono.ofLit ((), true) ≠ MLMono.ofLit ((), false) := fun h => by
    have := congrArg (fun u => ((), true) ∈ u.lits) h
    simp at this
  have h0 : MLPoly.evalThreePointEquiv p 0 = -1 := by
    simp [hp, MLPoly.lit, MLPoly.coeff_mono, hT1, hF1]
  have h1 : MLPoly.evalThreePointEquiv p 1 = 0 := by
    simp [hp, MLPoly.lit, MLPoly.coeff_mono, hT1, hF1, hT1.symm, hTF.symm]
  have h2 : MLPoly.evalThreePointEquiv p 2 = 0 := by
    simp [hp, MLPoly.lit, MLPoly.coeff_mono, hT1, hF1, hTF, hF1.symm]
  refine ⟨h0, h1, h2, fun hzero => ?_⟩
  rw [hzero, map_zero] at h0
  norm_num at h0

-- `toMLPoly_monomial` collapses higher powers to a squarefree `MLMono` and kills contradictory
-- monomials, while obeying `degree_toMLPoly_le`.
example :
    MLPoly.toMLPoly (X ((), true) ^ 3 : MvPolynomial (Literal Unit) ℚ) =
        MLPoly.lit ((), true) ∧
      MLPoly.degree (MLPoly.toMLPoly (X ((), true) ^ 3 : MvPolynomial (Literal Unit) ℚ)) ≤
        (X ((), true) ^ 3 : MvPolynomial (Literal Unit) ℚ).totalDegree := by
  refine ⟨?_, MLPoly.degree_toMLPoly_le _⟩
  rw [map_pow, MLPoly.toMLPoly_X, pow_succ, MLPoly.lit_sq, MLPoly.lit_mul_self]

-- Exact literal multiplication (`coeff_lit_mul`) checks both branches on `x * (1 + x)`:
-- coefficient at `x` is `p.coeff x + p.coeff 1 = 1 + 1 = 2`, while coefficient at `1` is `0`.
example :
    let l : Literal (Fin 2) := (0, true)
    let p : MLPoly (Fin 2) ℚ := 1 + MLPoly.lit l
    (MLPoly.lit l * p).coeff (MLMono.ofLit l) = 2 ∧
      (MLPoly.lit l * p).coeff 1 = 0 := by
  intro l p
  have hne : MLMono.ofLit l ≠ (1 : MLMono (Fin 2)) := fun h => by
    have := congrArg (fun u => l ∈ u.lits) h
    simp at this
  have herase : (MLMono.ofLit l).erase l = 1 := by
    ext x
    simp [MLMono.erase]
  constructor
  · rw [MLPoly.coeff_lit_mul]
    simp [p, MLPoly.lit, herase, hne, hne.symm]
    norm_num
  · rw [MLPoly.coeff_lit_mul]
    simp

-- Variable renaming (`mapVarsHom`) preserves literal products and degree, and `MLMono.join` /
-- `splitLeft` / `splitRight` round-trip with additive degree.
example :
    let m₁ : MLMono Unit := MLMono.ofLit ((), true)
    let m₂ : MLMono Unit := MLMono.ofLit ((), false)
    let j : MLMono (Unit ⊕ Unit) := MLMono.join m₁ m₂
    MLMono.splitLeft j = m₁ ∧
      MLMono.splitRight j = m₂ ∧
      j.deg = 2 ∧
      MLPoly.degree
        (MLPoly.mapVarsHom (Sum.inl : Unit → Unit ⊕ Unit) Sum.inl_injective
          (MLPoly.lit ((), true) : MLPoly Unit ℚ)) =
        MLPoly.degree (MLPoly.lit ((), true) : MLPoly Unit ℚ) := by
  refine ⟨MLMono.splitLeft_join _ _, MLMono.splitRight_join _ _, ?_,
    MLPoly.degree_mapVarsHom _ _ _⟩
  rw [MLMono.deg_join, MLMono.deg_ofLit, MLMono.deg_ofLit]

-- Boolean restriction `restrict` evaluates `x * y + x̄ * y` to `y` under both `x := true` and
-- `x := false`, while respecting `degree_restrict_le`.
example :
    let x : MLPoly (Fin 2) ℚ := MLPoly.lit (0, true)
    let xBar : MLPoly (Fin 2) ℚ := MLPoly.lit (0, false)
    let y : MLPoly (Fin 2) ℚ := MLPoly.lit (1, true)
    MLPoly.restrict (0, true) true (x * y + xBar * y) = y ∧
      MLPoly.restrict (0, true) false (x * y + xBar * y) = y ∧
      MLPoly.degree (MLPoly.restrict (0, true) true (x * y + xBar * y)) ≤
        MLPoly.degree (x * y + xBar * y) := by
  intro x xBar y
  have hne : ((1 : Fin 2), true).1 ≠ ((0 : Fin 2), true).1 := by decide
  have hneg : ((0 : Fin 2), false) = Std.Sat.Literal.negate ((0 : Fin 2), true) := rfl
  have hres (b : Bool) : MLPoly.restrict (0, true) b (x * y + xBar * y) = y := by
    dsimp only [x, xBar, y]
    rw [map_add, map_mul, map_mul, hneg, MLPoly.restrict_lit_self, MLPoly.restrict_lit_negate,
      MLPoly.restrict_lit_of_fst_ne _ _ hne]
    cases b <;> simp
  exact ⟨hres true, hres false, MLPoly.degree_restrict_le _ _ _⟩

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR
