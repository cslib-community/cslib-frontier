/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Concrete
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for concrete algebraic LinearHomomorphicSig games

Non-trivial finite instantiations (`ZMod 7` 1D colliding-`H`/zero-key/degenerate-pairing/`hashVec`-
collision boundaries, `Fin 2 ⊕ Fin 1 → ZMod 7` linearly-independent combine separation, and
composite `ZMod 6` zero-divisor cross-subspace and out-of-span breaks) with zero exported test
definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLinearHomomorphicSig

open Cslib.Crypto
open Cslib.Crypto.LinearHomomorphicSig
open Cslib.Probability
open scoped NNReal

private theorem prime7 : Nat.Prime 7 := by norm_num

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

private def lhsParams7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 1 ℕ where
  g := ![1, 3]
  g₂ := 2
  pair := LinearMap.lsmul (ZMod 7) (ZMod 7)
  H id _ := ((id + 1 : ℕ) : ZMod 7)

private abbrev lhsSetup7 : LinearHomomorphicSig.Setup 7 2 1 ℕ where
  G₁ := ZMod 7
  G₂ := ZMod 7
  GT := ZMod 7
  params := lhsParams7

private def lhsVecParams7 :
    Params (Fin 2 ⊕ Fin 1 → ZMod 7) (ZMod 7) (Fin 2 ⊕ Fin 1 → ZMod 7) 7 2 1 ℕ where
  g i := Pi.single (.inl i) 1
  g₂ := 3
  pair := (LinearMap.lsmul (ZMod 7) (Fin 2 ⊕ Fin 1 → ZMod 7)).flip
  H _ j := Pi.single (.inr j) 1

private abbrev lhsVecSetup7 : LinearHomomorphicSig.Setup 7 2 1 ℕ where
  G₁ := Fin 2 ⊕ Fin 1 → ZMod 7
  G₂ := ZMod 7
  GT := Fin 2 ⊕ Fin 1 → ZMod 7
  params := lhsVecParams7

private theorem lhsVecSetup7_hnd :
    ∀ a : lhsVecSetup7.G₁, lhsVecSetup7.params.pair a lhsVecSetup7.params.g₂ = 0 → a = 0 := by
  intro a ha
  ext x
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hx : (3 : ZMod 7) * a x = 0 := by
    have h0 := congrFun ha x
    simp only [lhsVecSetup7, lhsVecParams7, LinearMap.flip_apply, LinearMap.lsmul_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    exact h0
  exact (mul_eq_zero.mp hx).resolve_left h3

private theorem lhsVecSetup7_hgh (id : ℕ) :
    LinearIndependent (ZMod 7) (Sum.elim lhsVecSetup7.params.g (lhsVecSetup7.params.H id)) := by
  have heq : Sum.elim lhsVecSetup7.params.g (lhsVecSetup7.params.H id) =
      (Pi.basisFun (ZMod 7) (Fin 2 ⊕ Fin 1) : (Fin 2 ⊕ Fin 1) → _) := by
    ext x y
    simp only [Pi.basisFun_apply]
    cases x <;> rfl
  rw [heq]
  exact (Pi.basisFun (ZMod 7) (Fin 2 ⊕ Fin 1)).linearIndependent

private abbrev lhsDegenerateSetup7 : LinearHomomorphicSig.Setup 7 2 1 ℕ where
  G₁ := ZMod 7
  G₂ := ZMod 7
  GT := ZMod 7
  params := { lhsParams7 with g₂ := 0 }

private def lhsParams6 : Params (ZMod 6) (ZMod 6) (ZMod 6) 6 2 1 ℕ where
  g := ![1, 2]
  g₂ := 1
  pair := LinearMap.lsmul (ZMod 6) (ZMod 6)
  H id _ := if id = 1 then 0 else 3

private abbrev lhsSetup6 : LinearHomomorphicSig.Setup 6 2 1 ℕ where
  G₁ := ZMod 6
  G₂ := ZMod 6
  GT := ZMod 6
  params := lhsParams6

private def basisVec {q : ℕ} : Fin 1 → Fin 2 → ZMod q := fun _ => ![1, 0]

private theorem vecOut_not_mem_span {q : ℕ} {v : Fin 2 → ZMod q} (hv1 : v 1 ≠ 0) :
    v ∉ Submodule.span (ZMod q) (Set.range (basisVec (q := q))) := by
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 := congrFun hc 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Pi.smul_apply, smul_eq_mul, basisVec, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h1
  exact hv1 h1.symm

private theorem lhsCrossId7_zero :
    Game.SuccWithin (lhsCrossIdGame (fun _ => lhsSetup7)
      (fun _ => PMF.pure ⟨3, 0, 1, ⟨![1, 2], ![1]⟩⟩))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  lhsCrossId_succWithin _ _ _
    (fun _ inst hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; decide)
    (fun _ inst hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; decide)

private theorem lhsOutOfSpanCombine7_zero :
    Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsVecSetup7)
      (fun _ => PMF.pure ⟨3, 1, basisVec⟩))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  lhsOutOfSpanCombine_succWithin _ (fun _ => lhsVecSetup7_hnd) _ _
    (fun _ inst hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; decide)
    (fun _ inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem; exact lhsVecSetup7_hgh 1)

private theorem lhsOutOfSpan1D7_collides_breaks :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsSetup7)
        (fun _ => PMF.pure ⟨3, 1, basisVec⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsOutOfSpanCollisionAttacker (fun _ => lhsSetup7)
        (fun _ => ⟨![0, 1], ![0]⟩) (fun _ => ![1]))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsOutOfSpanCombine_collision_succWithin_of_admits (fun _ => lhsSetup7)
    (fun _ => PMF.pure ⟨3, 1, basisVec⟩) (fun _ => ⟨![0, 1], ![0]⟩) (fun _ => ![1])
    _ (n := 0) (r := ())
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      dsimp only [hashVec, combineVec, lhsSetup7, lhsParams7]
      decide)
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      exact vecOut_not_mem_span (by decide))
    rfl (by norm_num)

private theorem lhsOutOfSpanZeroKey7_breaks :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsSetup7)
        (fun _ => PMF.pure ⟨0, 1, basisVec⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsOutOfSpanCollisionAttacker (fun _ => lhsSetup7)
        (fun _ => ⟨![0, 1], ![1]⟩) (fun _ => 0))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsOutOfSpanCombine_collision_succWithin_of_admits (fun _ => lhsSetup7)
    (fun _ => PMF.pure ⟨0, 1, basisVec⟩) (fun _ => ⟨![0, 1], ![1]⟩) (fun _ => 0)
    _ (n := 0) (r := ())
    (fun inst hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; decide)
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      exact vecOut_not_mem_span (by decide))
    rfl (by norm_num)

private theorem lhsOutOfSpanDegeneratePair7_breaks :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsDegenerateSetup7)
        (fun _ => PMF.pure ⟨3, 1, basisVec⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsOutOfSpanCollisionAttacker
        (fun _ => lhsDegenerateSetup7) (fun _ => ⟨![0, 1], ![1]⟩) (fun _ => 0))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsOutOfSpanCombine_collision_succWithin_of_admits (fun _ => lhsDegenerateSetup7)
    (fun _ => PMF.pure ⟨3, 1, basisVec⟩) (fun _ => ⟨![0, 1], ![1]⟩) (fun _ => 0)
    _ (n := 0) (r := ())
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      dsimp only [lhsDegenerateSetup7, lhsParams7]
      rw [LinearMap.map_zero, smul_zero])
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      exact vecOut_not_mem_span (by decide))
    rfl (by norm_num)

private theorem lhsOutOfSpanZeroDiv6_zeroAlpha_breaks :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsSetup6)
        (fun _ => PMF.pure ⟨3, 1, basisVec⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsOutOfSpanCollisionAttacker (fun _ => lhsSetup6)
        (fun _ => ⟨![0, 1], ![1]⟩) (fun _ => 0))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsOutOfSpanCombine_collision_succWithin_of_admits (fun _ => lhsSetup6)
    (fun _ => PMF.pure ⟨3, 1, basisVec⟩) (fun _ => ⟨![0, 1], ![1]⟩) (fun _ => 0)
    _ (n := 0) (r := ())
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      dsimp only [hashVec, combineVec, lhsSetup6, lhsParams6]
      decide)
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      exact vecOut_not_mem_span (by decide))
    rfl (by norm_num)

private theorem lhsOutOfSpanZeroDiv6_nonzeroAlpha_breaks :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsSetup6)
        (fun _ => PMF.pure ⟨2, 1, basisVec⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsOutOfSpanCollisionAttacker (fun _ => lhsSetup6)
        (fun _ => ⟨![0, 2], ![1]⟩) (fun _ => ![1]))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsOutOfSpanCombine_collision_succWithin_of_admits (fun _ => lhsSetup6)
    (fun _ => PMF.pure ⟨2, 1, basisVec⟩) (fun _ => ⟨![0, 2], ![1]⟩) (fun _ => ![1])
    _ (n := 0) (r := ())
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      dsimp only [hashVec, combineVec, lhsSetup6, lhsParams6]
      decide)
    (fun inst hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem
      exact vecOut_not_mem_span (by decide))
    rfl (by norm_num)

private theorem lhsCrossId7_collides_breaks :
    ¬ Game.SuccWithin (lhsCrossIdGame (fun _ => lhsSetup7)
        (fun _ => PMF.pure ⟨3, 0, 7, ⟨![1, 2], ![1]⟩⟩))
      (fun n (_ : Unit) A => ∀ pk id₁ id₂ tv σ,
        A n pk id₁ id₂ tv σ = pure σ)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsCrossId_succWithin_of_admits (fun _ => lhsSetup7)
    (fun _ => PMF.pure ⟨3, 0, 7, ⟨![1, 2], ![1]⟩⟩)
    _ (n := 0) (r := ())
    (fun inst hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; decide)
    (fun _ _ _ _ _ => rfl) (by norm_num)

private theorem lhsCrossId6_zeroDiv_breaks :
    ¬ Game.SuccWithin (lhsCrossIdGame (fun _ => lhsSetup6)
        (fun _ => PMF.pure ⟨2, 1, 2, ⟨![1, 1], ![1]⟩⟩))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsWrongIdAttacker (fun _ => lhsSetup6))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsCrossId_succWithin_of_admits (fun _ => lhsSetup6)
    (fun _ => PMF.pure ⟨2, 1, 2, ⟨![1, 1], ![1]⟩⟩)
    _ (n := 0) (r := ())
    (fun inst hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; decide)
    rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcreteLinearHomomorphicSig
