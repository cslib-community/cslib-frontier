/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.CorrelationRobustConcrete
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete Sanity Tests for Correlation Robustness

Exercises `CslibFrontier.Crypto.Primitives.CorrelationRobustConcrete` on finite rings (`ZMod 5`,
`ZMod 7`, `ZMod 8`): domain/codomain transfers (`mapHash`, `mapAdversary`, `advantage_mapHash_eq`),
coordinate projection (`projAdversary`, `advantage_projAdversary`), key-shift invariance
(`realGame_add_const`, `indistinguishableWithin_add_const`), unconditional `0`-advantage
`1`-query bijective security, and exact `constDistinguisher`, `smallImageDistinguisher`,
`affineDiffDistinguisher`, and `sameInputEqOutputDistinguisher` separations.
-/

namespace CslibFrontierTests.Crypto.ConcreteCorrelationRobust

open Cslib Cslib.Crypto Cslib.Crypto.CorrelationRobust
open scoped NNReal

private def mulTwoZ5 : ZMod 5 ≃+ ZMod 5 where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv x := by
    dsimp only
    have h : (3 : ZMod 5) * 2 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    dsimp only
    have h : (2 : ZMod 5) * 3 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  map_add' x y := mul_add 2 x y

private def shiftZ7 (c : ZMod 7) : ZMod 7 ≃ ZMod 7 :=
  Equiv.addRight c

private def coinBudget {m : ℕ} {K L : Type} :
    ℕ → ℕ → (ℕ → Adversary m K L) → Prop :=
  fun _ r A => ∀ k p, (A k p).IsCostBounded (fun _ => 1) r

section OneQueryAndAffineSeparation

/-- Concrete `1`-query unconditional uniformity on `id : ZMod 5 → ZMod 5` and `m = 1` vs `m ≥ 2`
separation against `affineDiffDistinguisher`. -/
example :
    realGame (fun (_ : Fin 1) (x : ZMod 5) => x)
        (constDistinguisher (m := 0) (ZMod 5) (0 : ZMod 5)) =
      idealGame (constDistinguisher (m := 0) (ZMod 5) (0 : ZMod 5)) :=
  realGame_oneQuery_eq_idealGame_of_bijective (fun _ x => x) Function.bijective_id _

example :
    Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 1) (x : ZMod 5) => x) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 1) (K := ZMod 5) (L := ZMod 5)) (fun _ _ => 0) :=
  indistinguishableWithin_oneQuery_of_bijective (fun _ _ x => x)
    (fun _ => Function.bijective_id) _

example :
    advantage (fun (_ : Fin 2) (x : ZMod 5) => x)
      (affineDiffDistinguisher (m := 0) (K := ZMod 5) (L := ZMod 5) id 0) = 4 / 5 := by
  have h := advantage_affineDiff_eq (m := 0) (fun (_ : Fin 2) (x : ZMod 5) => x)
    (AddMonoidHom.id (ZMod 5)) 0 0 (fun _ => by simp) (fun _ => by simp)
  simp only [AddMonoidHom.coe_id, sub_zero] at h
  rw [h, ZMod.card,
    tsub_eq_iff_eq_add_of_le (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 2) (x : ZMod 8) => x) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 2) (K := ZMod 8) (L := ZMod 8)) (fun _ _ => 3 / 4) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => affineDiffDistinguisher (m := 0) (K := ZMod 8) (L := ZMod 8)
      (AddMonoidHom.id (ZMod 8)) 0) ?_ ?_
  · intro _ _
    exact OracleComp.IsCostBounded.pure _ 0
  · change (3 / 4 : ℝ≥0) < advantage _ _
    dsimp only
    rw [← sub_zero (0 : ZMod 8),
      advantage_affineDiff_eq (m := 0) (fun (_ : Fin 2) (x : ZMod 8) => x)
        (AddMonoidHom.id (ZMod 8)) 0 0 (fun _ => by simp) (fun _ => by simp),
      ZMod.card, lt_tsub_iff_right]
    norm_num

end OneQueryAndAffineSeparation

section TransfersAndProjections

private def modFiveConst : ZMod 5 → ZMod 7 :=
  fun _ => 2

/-- Concrete `mapHash` / `mapAdversary` advantage preservation and unconditional `1`-query transfer
on `mulTwoZ5 : ZMod 5 ≃+ ZMod 5` and `shiftZ7 1 : ZMod 7 ≃ ZMod 7`. -/
example :
    advantage (mapHash mulTwoZ5 (fun _ => shiftZ7 1) (fun (_ : Fin 1) => modFiveConst))
      (mapAdversary mulTwoZ5 (fun _ => shiftZ7 1)
        (constDistinguisher (m := 0) (ZMod 5) (2 : ZMod 7))) =
      6 / 7 := by
  rw [advantage_mapHash_eq, advantage_const_eq (H := fun _ => modFiveConst) 2 (fun _ => rfl),
    ZMod.card, tsub_eq_iff_eq_add_of_le (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  norm_num

example :
    realGame (mapHash mulTwoZ5 (fun _ => shiftZ7 1) (fun (_ : Fin 1) => modFiveConst))
        (mapAdversary mulTwoZ5 (fun _ => shiftZ7 1)
          (constDistinguisher (m := 0) (ZMod 5) (2 : ZMod 7))) =
      realGame (fun (_ : Fin 1) => modFiveConst)
        (constDistinguisher (m := 0) (ZMod 5) (2 : ZMod 7)) ∧
    idealGame (mapAdversary mulTwoZ5 (fun _ => shiftZ7 1)
        (constDistinguisher (m := 0) (ZMod 5) (2 : ZMod 7))) =
      idealGame (constDistinguisher (m := 0) (ZMod 5) (2 : ZMod 7)) :=
  ⟨realGame_mapHash _ _ _ _, idealGame_mapAdversary _ _ _⟩

example :
    Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 1) (x : ZMod 5) => x) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 1) (K := ZMod 5) (L := ZMod 5)) (fun _ _ => 0) := by
  have hmap : Game.IndistinguishableWithin
      (fun A k => realGame
        (mapHash mulTwoZ5 (fun _ => Equiv.refl (ZMod 5)) (fun _ x => x)) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 1) (K := ZMod 5) (L := ZMod 5)) (fun _ _ => 0) :=
    indistinguishableWithin_oneQuery_of_bijective _ (fun _ => mulTwoZ5.symm.bijective) _
  simpa using Game.IndistinguishableWithin.of_reduction hmap
    (fun A j => mapAdversary mulTwoZ5 (fun _ => Equiv.refl (ZMod 5)) (A j))
    (fun _ r => r) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ hA k p => hA k _)
    fun k _ A _ => by
      change advantage (fun (_ : Fin 1) (x : ZMod 5) => x) (A k) ≤
        1 * advantage (mapHash mulTwoZ5 (fun _ => Equiv.refl (ZMod 5)) (fun _ x => x))
          (mapAdversary mulTwoZ5 (fun _ => Equiv.refl (ZMod 5)) (A k)) + 0
      rw [advantage_mapHash_eq, one_mul, add_zero]

private def splitZ7 : Fin 2 → ZMod 7 → ZMod 7 :=
  fun j x => if j = 0 then x else 0

private def twoCoordWithin : ℕ → ℕ → (ℕ → Adversary 2 (ZMod 5) (ZMod 5)) → Prop :=
  fun _ r A => ∀ k,
    A k = projAdversary (Fin.castAddEmb 1)
        (constDistinguisher (m := 0) (ZMod 5) (0 : ZMod 5)) ∨
      (r ≥ 1 ∧ A k = sameInputEqOutputDistinguisher (m := 0) (K := ZMod 5) (L := ZMod 5))

/-- Concrete coordinate projections on `splitZ7` (`0` vs `6/7`) and `Game.IndistinguishableWithin`
transfer along `Fin.castAddEmb 1` via `advantage_projAdversary` from a proven `4/25` `2`-query bound
on `id : ZMod 5 → ZMod 5`. -/
example :
    realGame splitZ7
        (projAdversary (Fin.castAddEmb 1) (constDistinguisher (m := 0) (ZMod 7) (0 : ZMod 7))) =
      idealGame (projAdversary (Fin.castAddEmb 1)
        (constDistinguisher (m := 0) (ZMod 7) (0 : ZMod 7))) ∧
    advantage splitZ7 (projAdversary (Fin.castAddEmb 1)
        (constDistinguisher (m := 0) (ZMod 7) (0 : ZMod 7))) =
      0 ∧
    advantage splitZ7 (projAdversary (Fin.succEmb 1)
        (constDistinguisher (m := 0) (ZMod 7) (0 : ZMod 7))) =
      6 / 7 := by
  have h0 : (fun j => splitZ7 (Fin.castAddEmb 1 j)) = fun _ x => x := by
    funext j x
    fin_cases j
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [realGame_projAdversary, idealGame_projAdversary, h0]
    exact realGame_oneQuery_eq_idealGame_of_bijective (fun _ x => x) Function.bijective_id _
  · rw [advantage_projAdversary, h0, advantage,
      realGame_oneQuery_eq_idealGame_of_bijective (fun _ x => x) Function.bijective_id _,
      Game.advantage_self]
  · rw [advantage_projAdversary,
      advantage_const_eq (H := fun j => splitZ7 (Fin.succEmb 1 j)) 0 (fun _ => rfl),
      ZMod.card, tsub_eq_iff_eq_add_of_le (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num

example :
    Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 1) (x : ZMod 5) => x) (A k))
      (fun A k => idealGame (A k))
      (fun (_ _ : ℕ) (A : ℕ → Adversary 1 (ZMod 5) (ZMod 5)) =>
        ∀ k, A k = constDistinguisher (m := 0) (ZMod 5) (0 : ZMod 5))
      (fun _ _ => 4 / 25) := by
  have h2 : Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 2) (x : ZMod 5) => x) (A k))
      (fun A k => idealGame (A k)) twoCoordWithin (fun _ _ => 4 / 25) := by
    intro k _ A hA
    change advantage (fun (_ : Fin 2) (x : ZMod 5) => x) (A k) ≤ 4 / 25
    rcases hA k with h0 | ⟨_, hcol⟩
    · rw [h0, advantage_projAdversary, advantage,
        realGame_oneQuery_eq_idealGame_of_bijective (fun _ x => x) Function.bijective_id _,
        Game.advantage_self]
      norm_num
    · rw [hcol, advantage_sameHash_eq (m := 0) (fun (_ : Fin 2) (x : ZMod 5) => x) rfl, ZMod.card]
      have hsub : ((5 : ℕ) : ℝ≥0) - 1 = 4 := by
        rw [tsub_eq_iff_eq_add_of_le (by norm_num)]
        norm_num
      rw [hsub]
      norm_num
  simpa using Game.IndistinguishableWithin.of_reduction h2
    (fun A j => projAdversary (Fin.castAddEmb 1) (A j))
    (fun _ r => r) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ A hA k => Or.inl (congrArg (projAdversary (Fin.castAddEmb 1)) (hA k)))
    fun k _ A _ => by
      change advantage (fun (_ : Fin 1) (x : ZMod 5) => x) (A k) ≤
        1 * advantage (fun (_ : Fin 2) (x : ZMod 5) => x)
          (projAdversary (Fin.castAddEmb 1) (A k)) + 0
      rw [advantage_projAdversary, one_mul, add_zero]

/-- Key-shift invariance on `x ↦ x + 3` in `ZMod 7`: preserves `1`-query security (`0` loss). -/
example :
    realGame (fun (_ : Fin 1) (x : ZMod 7) => x + 3)
        (constDistinguisher (m := 0) (ZMod 7) (0 : ZMod 7)) =
      realGame (fun (_ : Fin 1) (x : ZMod 7) => x)
        (constDistinguisher (m := 0) (ZMod 7) (0 : ZMod 7)) :=
  realGame_add_const (fun (_ : Fin 1) (x : ZMod 7) => x) 3 _

example :
    Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 1) (x : ZMod 7) => x + 3) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 1) (K := ZMod 7) (L := ZMod 7)) (fun _ _ => 0) :=
  indistinguishableWithin_add_const (fun _ (_ : Fin 1) (x : ZMod 7) => x) (fun _ => 3)
    (coinBudget (m := 1) (K := ZMod 7) (L := ZMod 7)) (fun _ _ => 0) <|
    indistinguishableWithin_oneQuery_of_bijective (fun _ _ x => x)
      (fun _ => Function.bijective_id) _

end TransfersAndProjections

section ComputableSeparations

private def twoElemZ5 : Finset (ZMod 5) :=
  {0, 1}

example :
    advantage (fun (_ : Fin 2) (_ : ZMod 5) => (3 : ZMod 5))
      (constDistinguisher (m := 1) (ZMod 5) 3) = 4 / 5 := by
  rw [advantage_const_eq _ 3 (fun _ => rfl), ZMod.card,
    tsub_eq_iff_eq_add_of_le (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 2) (_ : ZMod 5) => (3 : ZMod 5)) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 2) (K := ZMod 5) (L := ZMod 5)) (fun _ _ => 3 / 4) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => constDistinguisher (m := 1) (ZMod 5) (3 : ZMod 5)) ?_ ?_
  · intro _ _
    exact OracleComp.IsCostBounded.pure _ 0
  · change (3 / 4 : ℝ≥0) < advantage _ _
    dsimp only
    rw [advantage_const_eq _ 3 (fun _ => rfl), ZMod.card, lt_tsub_iff_right]
    norm_num

example :
    advantage (fun (_ : Fin 2) (x : ZMod 5) => if x = 0 then (0 : ZMod 5) else 1)
      (smallImageDistinguisher (ZMod 5) twoElemZ5) = 3 / 5 := by
  have hcard : twoElemZ5.card = 2 := by decide
  rw [advantage_smallImage_eq (m := 1) _ twoElemZ5 fun x => by
      by_cases hx : x = 0 <;> simp [hx, twoElemZ5],
    hcard, ZMod.card,
    tsub_eq_iff_eq_add_of_le (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun A k => realGame
        (fun (_ : Fin 2) (x : ZMod 5) => if x = 0 then (0 : ZMod 5) else 1) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 2) (K := ZMod 5) (L := ZMod 5)) (fun _ _ => 1 / 2) := by
  have hcard : twoElemZ5.card = 2 := by decide
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => smallImageDistinguisher (m := 1) (ZMod 5) twoElemZ5) ?_ ?_
  · intro _ _
    exact OracleComp.IsCostBounded.pure _ 0
  · change (1 / 2 : ℝ≥0) < advantage _ _
    dsimp only
    rw [advantage_smallImage_eq (m := 1) _ twoElemZ5 fun x => by
        by_cases hx : x = 0 <;> simp [hx, twoElemZ5],
      hcard, ZMod.card, lt_tsub_iff_right]
    norm_num

example :
    advantage (fun (_ : Fin 2) (x : ZMod 5) => x)
      (sameInputEqOutputDistinguisher (m := 0) (K := ZMod 5) (L := ZMod 5)) = 4 / 25 := by
  rw [advantage_sameHash_eq (m := 0) (fun (_ : Fin 2) (x : ZMod 5) => x) rfl, ZMod.card]
  have hsub : ((5 : ℕ) : ℝ≥0) - 1 = 4 := by
    rw [tsub_eq_iff_eq_add_of_le (by norm_num)]
    norm_num
  rw [hsub]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun A k => realGame (fun (_ : Fin 2) (x : ZMod 7) => x) (A k))
      (fun A k => idealGame (A k))
      (coinBudget (m := 2) (K := ZMod 7) (L := ZMod 7)) (fun _ _ => 1 / 9) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => sameInputEqOutputDistinguisher (m := 0) (K := ZMod 7) (L := ZMod 7)) ?_ ?_
  · intro _ _
    exact OracleComp.IsCostBounded.pure _ 0
  · change (1 / 9 : ℝ≥0) < advantage _ _
    dsimp only
    have hsub : ((7 : ℕ) : ℝ≥0) - 1 = 6 := by
      rw [tsub_eq_iff_eq_add_of_le (by simp)]
      norm_num
    rw [advantage_sameHash_eq (m := 0) _ rfl, ZMod.card, hsub]
    norm_num

end ComputableSeparations

end CslibFrontierTests.Crypto.ConcreteCorrelationRobust
