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

Concrete computation and boundary witnesses covering:
* Non-collapse of complementarity (`X (v, true) + X (v, false) - 1 ≠ 0` in `K_ml[x, x̄]`) via the
  explicit 3-point isomorphism `evalThreePointEquiv` at `(0, 0)`, `(1, 0)`, `(0, 1)`.
* Monomial projection `toMLPoly_monomial` collapsing higher powers (`x³ ↦ x`) and annihilating
  contradictory exponent vectors (`x x̄ ↦ 0`).
* Exact literal multiplication (`coeff_lit_mul`) on both branches of `x * (1 + x)`.
* Boolean restriction (`restrict`) evaluating `x * y + x̄ * y` to `y` under both assignments.
-/

public section

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR

open MvPolynomial Cslib.Logic.PL Cslib.Logic.PL.PCRML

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

-- `toMLPoly_monomial` collapses a higher-power exponent vector `5 * x³` to `mono (ofLit x) 5`
-- and annihilates a contradictory exponent vector `5 * x * x̄`.
example :
    let m₁ : Literal Unit →₀ ℕ := Finsupp.single ((), true) 3
    let m₂ : Literal Unit →₀ ℕ := Finsupp.single ((), true) 1 + Finsupp.single ((), false) 1
    MLPoly.toMLPoly (monomial m₁ (5 : ℚ)) = MLPoly.mono (MLMono.ofLit ((), true)) 5 ∧
      MLPoly.toMLPoly (monomial m₂ (5 : ℚ)) = 0 := by
  intro m₁ m₂
  have hm₁ : MLPoly.mlMonoOfFinsupp m₁ = some (MLMono.ofLit ((), true)) := by
    classical
    have hsupp : m₁.support = {((), true)} := Finsupp.support_single _ (by decide)
    unfold MLPoly.mlMonoOfFinsupp
    split_ifs with hcons
    · refine congrArg some ?_
      ext l
      simp [hsupp]
    · exfalso
      apply hcons
      intro _ ⟨_, hf⟩
      rw [hsupp] at hf
      simp at hf
  have hm₂ : MLPoly.mlMonoOfFinsupp m₂ = none := by
    classical
    have ht : ((), true) ∈ m₂.support := by
      rw [Finsupp.mem_support_iff]
      simp [m₂]
    have hf : ((), false) ∈ m₂.support := by
      rw [Finsupp.mem_support_iff]
      simp [m₂]
    unfold MLPoly.mlMonoOfFinsupp
    split_ifs with hcons
    · exact absurd ⟨ht, hf⟩ (hcons ())
    · rfl
  rw [MLPoly.toMLPoly_monomial, MLPoly.toMLPoly_monomial, hm₁, hm₂]
  exact ⟨rfl, rfl⟩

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

-- Boolean restriction `restrict` evaluates `x * y + x̄ * y` to `y` under both `x := true` and
-- `x := false`.
example :
    let x : MLPoly (Fin 2) ℚ := MLPoly.lit (0, true)
    let xBar : MLPoly (Fin 2) ℚ := MLPoly.lit (0, false)
    let y : MLPoly (Fin 2) ℚ := MLPoly.lit (1, true)
    MLPoly.restrict (0, true) true (x * y + xBar * y) = y ∧
      MLPoly.restrict (0, true) false (x * y + xBar * y) = y := by
  intro x xBar y
  have hne : ((1 : Fin 2), true).1 ≠ ((0 : Fin 2), true).1 := by decide
  have hneg : ((0 : Fin 2), false) = Std.Sat.Literal.negate ((0 : Fin 2), true) := rfl
  have hres (b : Bool) : MLPoly.restrict (0, true) b (x * y + xBar * y) = y := by
    dsimp only [x, xBar, y]
    rw [map_add, map_mul, map_mul, hneg, MLPoly.restrict_lit_self, MLPoly.restrict_lit_negate,
      MLPoly.restrict_lit_of_fst_ne _ _ hne]
    cases b <;> simp
  exact ⟨hres true, hres false⟩

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR
