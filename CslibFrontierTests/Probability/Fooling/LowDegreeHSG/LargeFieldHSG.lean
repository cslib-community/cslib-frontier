/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.LowDegreeHSG.LargeFieldHSG
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Fooling.LowDegreeHSG.LargeFieldHSG`

Concrete checks on `largeFieldExtDeg`, `largeFieldStepBlock`, `largeFieldNumDirs`,
`largeFieldSeedExp`, `largeFieldLinearGen`, `exists_largeField_density_le`,
`largeFieldLinearGen_density_ge`, `exists_largeField_lowDegree_hsg`,
`exists_largeField_lowDegree_isHittingSet`, and `exists_n_largeField_beats_pow`.
-/

namespace CslibFrontierTests.Probability.Fooling.LowDegreeHSG.LargeFieldHSG

open Finset MvPolynomial Cslib.Circuits.Arithmetic

example : largeFieldExtDeg 5 2 = 1 := by decide

example : largeFieldExtDeg 3 2 = 2 := by decide

example : largeFieldStepBlock 5 1 = 6 := rfl

example : largeFieldNumDirs 5 1 1 = 12 := rfl

example : largeFieldSeedExp 5 2 1 1 = 36 := by decide

example :
    largeFieldLinearGen (F := ZMod 5) (K := ZMod 5) (n := 2) (k := 1)
      (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) (![(2, 3)], ![4]) = ![2, 4] := by
  ext i
  fin_cases i <;> decide

example :
    ∃ P : MvPolynomial (Fin 2) (ZMod 3), P.totalDegree ≤ 1 ∧ P ≠ 0 ∧
      (∑ x : Fin 2 → ZMod 3,
          if MvPolynomial.eval x P ≠ 0 then ((PMF.pure (0 : Fin 2 → ZMod 3)) x).toReal else 0) ≤
        2 / 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P, hdeg, hne, hle⟩ := exists_largeField_density_le (F := ZMod 3) (n := 2) (d := 1)
    (by decide) (by rw [ZMod.card]; decide) (PMF.pure 0)
  refine ⟨P, hdeg, hne, hle.trans_eq ?_⟩
  rw [ZMod.card]
  norm_num

example :
    (2 / 5 : ℝ) ≤
      (#{p : (Fin (largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1) → ZMod 5 × ZMod 5) ×
            (Fin (largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1) → ZMod 5) |
          MvPolynomial.eval
            (largeFieldLinearGen (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) p)
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) ≠ 0} : ℝ) /
        ((Fintype.card (ZMod 5 × ZMod 5) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1 *
          (Fintype.card (ZMod 5) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hτ : (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) ≠ 0 := fun h =>
    one_ne_zero (congrArg (fun f : ZMod 5 →ₗ[ZMod 5] ZMod 5 => f 1) h)
  have h := largeFieldLinearGen_density_ge (F := ZMod 5) (K := ZMod 5) (n := 2) (d := 1) (t := 1) hτ
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
    (MvPolynomial.totalDegree_X (0 : Fin 2)).le (MvPolynomial.X_ne_zero 0)
  refine le_trans ?_ h
  rw [ZMod.card]
  norm_num

example :
    ∃ G : (Fin (largeFieldSeedExp (Fintype.card (ZMod 5)) 2 1 1) → ZMod 5) → (Fin 2 → ZMod 5),
      ∀ P : MvPolynomial (Fin 2) (ZMod 5), P.totalDegree ≤ 1 → P ≠ 0 →
        (2 / 5 : ℝ) ≤
          (#{s : Fin (largeFieldSeedExp (Fintype.card (ZMod 5)) 2 1 1) → ZMod 5 |
              MvPolynomial.eval (G s) P ≠ 0} : ℝ) /
            (Fintype.card (ZMod 5) : ℝ) ^ largeFieldSeedExp (Fintype.card (ZMod 5)) 2 1 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨G, hG⟩ := exists_largeField_lowDegree_hsg (ZMod 5) 2 1 1 (by rw [ZMod.card]; decide)
  refine ⟨G, fun P hP hP0 => le_trans ?_ (hG P hP hP0)⟩
  rw [ZMod.card]
  norm_num

example :
    ∃ H : Finset (Fin 2 → ZMod 5),
      H.card ≤ 5 ^ 36 ∧
      IsHittingSet H {P : MvPolynomial (Fin 2) (ZMod 5) | P.totalDegree ≤ 1} ∧
      ∃ x ∈ H, MvPolynomial.eval x (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) ≠
        0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨H, hcard, hhit⟩ :=
    exists_largeField_lowDegree_isHittingSet (ZMod 5) 2 1 (by rw [ZMod.card]; decide)
  have hcard' : H.card ≤ 5 ^ 36 := by
    rw [ZMod.card] at hcard
    exact hcard.trans (by decide)
  exact ⟨H, hcard', hhit, hhit (MvPolynomial.X 0) (MvPolynomial.totalDegree_X 0).le
    (MvPolynomial.X_ne_zero 0)⟩

/-- Concrete compressing hitting-set witness at `q = 5, n = 253, d = 1, t = 1`:
`largeFieldSeedExp 5 253 1 1 = 108 < 253` and `5 ^ 108 < 2 ^ 253`, yielding an explicit hitting set
`H` for `253`-variate degree-`≤ 1` polynomials over `ZMod 5` of cardinality strictly below `2 ^ 253`
that hits `X 0`, alongside the asymptotic dominance theorem `exists_n_largeField_beats_pow`. -/
example :
    largeFieldSeedExp 5 253 1 1 = 108 ∧
      largeFieldSeedExp 5 253 1 1 < 253 ∧
      5 ^ largeFieldSeedExp 5 253 1 1 < 2 ^ 253 ∧
      (∃ H : Finset (Fin 253 → ZMod 5), H.card < 2 ^ 253 ∧
        IsHittingSet H {P : MvPolynomial (Fin 253) (ZMod 5) | P.totalDegree ≤ 1} ∧
        ∃ x ∈ H, MvPolynomial.eval x
          (MvPolynomial.X (0 : Fin 253) : MvPolynomial (Fin 253) (ZMod 5)) ≠ 0) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        largeFieldSeedExp 5 n 1 1 < n ∧ 5 ^ largeFieldSeedExp 5 n 1 1 < 2 ^ n) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hseed : largeFieldSeedExp 5 253 1 1 = 108 := by decide
  have hpow : 5 ^ 108 < 2 ^ 253 := by
    calc 5 ^ 108 = (5 ^ 3) ^ 36 := by rw [← pow_mul]
      _ < (2 ^ 7) ^ 36 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 252 := by rw [← pow_mul]
      _ < 2 ^ 253 := Nat.pow_lt_pow_right (by decide) (by decide)
  obtain ⟨H, hcard, hhit⟩ :=
    exists_largeField_lowDegree_isHittingSet (ZMod 5) 253 1 (by rw [ZMod.card]; decide)
  rw [ZMod.card, hseed] at hcard
  exact ⟨hseed, by omega, hseed ▸ hpow,
    ⟨H, hcard.trans_lt hpow, hhit,
      hhit (MvPolynomial.X 0) (MvPolynomial.totalDegree_X 0).le (MvPolynomial.X_ne_zero 0)⟩,
    exists_n_largeField_beats_pow (q := 5) (d := 1) (t := 1) (B := 2)
      (by decide) (by decide) (by decide)⟩

end CslibFrontierTests.Probability.Fooling.LowDegreeHSG.LargeFieldHSG
