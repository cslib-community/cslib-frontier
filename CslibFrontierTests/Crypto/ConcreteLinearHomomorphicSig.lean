/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Concrete
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for concrete LinearHomomorphicSig games

Non-trivial finite instantiations (`ZMod 7`, `d = 2, m = 1`) verifying `0`-error homomorphic
closure (`lhsClosure_succWithin`), cross-identity rejection (`lhsCrossId_succWithin`), out-of-span
combine separation (`lhsOutOfSpanCombine_succWithin`), and exact `= 1` linear-combination,
zero-key, colliding-identity, and degenerate-pairing breaks.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteLinearHomomorphicSig

open Cslib.Crypto
open Cslib.Crypto.LinearHomomorphicSig
open Cslib.Probability
open scoped NNReal

private theorem prime7 : Nat.Prime 7 := by norm_num

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

/-- Sample `ZMod 7` BFKW09 parameters (`d = 2, m = 1`). -/
@[expose] noncomputable def lhsParams7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 1 ℕ where
  g := ![1, 3]
  g₂ := 2
  pair := LinearMap.lsmul (ZMod 7) (ZMod 7)
  H := fun id _ => ((id + 1 : ℕ) : ZMod 7)

/-- `ZMod 7` linearly homomorphic signature setup. -/
noncomputable abbrev lhsSetup7 : LinearHomomorphicSig.Setup 7 2 1 ℕ where
  G₁ := ZMod 7
  G₂ := ZMod 7
  GT := ZMod 7
  params := lhsParams7

private theorem lhsSetup7_hnd :
    ∀ a : lhsSetup7.G₁, lhsSetup7.params.pair a lhsSetup7.params.g₂ = 0 → a = 0 := fun a ha => by
  simp only [lhsSetup7, lhsParams7, LinearMap.lsmul_apply, smul_eq_mul] at ha
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  exact (mul_eq_zero.mp ha).resolve_right h2

/-- Nontrivial `ZMod 7` setup with degenerate pairing (`g₂ = 0`). -/
noncomputable abbrev lhsDegenerateSetup7 : LinearHomomorphicSig.Setup 7 2 1 ℕ where
  G₁ := ZMod 7
  G₂ := ZMod 7
  GT := ZMod 7
  params := { lhsParams7 with g₂ := 0 }

/-- One-dimensional payload basis spanning `ZMod 7 × {0}`. -/
@[expose] def basis7 : Fin 1 → Fin 2 → ZMod 7 := fun _ => ![1, 0]

theorem vecOut7_not_mem_span :
    (![0, 1] : Fin 2 → ZMod 7) ∉ Submodule.span (ZMod 7) (Set.range basis7) := by
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 := congrFun hc 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Pi.smul_apply, smul_eq_mul, basis7, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem lhsClosure7_zero
    {Resource : Type} (Within : ℕ → Resource →
      ClosureAdversary (fun _ => lhsSetup7) → Prop) :
    Game.SuccWithin (lhsClosureGame (fun _ => lhsSetup7)
      (fun _ => PMF.pure (3, 1, basis7))) Within (fun _ _ => 0) :=
  lhsClosure_succWithin _ _ Within

theorem lhsCrossId7_zero
    {Resource : Type} (Within : ℕ → Resource →
      CrossIdAdversary (fun _ => lhsSetup7) → Prop) :
    Game.SuccWithin (lhsCrossIdGame (fun _ => lhsSetup7)
      (fun _ => PMF.pure (3, 0, 1, ⟨![1, 2], ![1]⟩))) Within (fun _ _ => 0) :=
  lhsCrossId_succWithin _ _ Within

theorem lhsZeroKey7_breaks :
    ¬ Game.SuccWithin (lhsSubspaceForgeGame (fun _ => lhsSetup7)
        (fun _ => PMF.pure (0, 1, basis7)))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsZeroSigAttacker (fun _ => lhsSetup7)
        (fun _ => ⟨![0, 1], ![1]⟩))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsSubspaceForge_zeroKey_succWithin_of_admits (fun _ => lhsSetup7)
    (fun _ => PMF.pure (0, 1, basis7)) (fun _ => ⟨![0, 1], ![1]⟩)
    (fun (_ : ℕ) (_ : Unit) A => A = lhsZeroSigAttacker (fun _ => lhsSetup7)
      (fun _ => ⟨![0, 1], ![1]⟩))
    (n := 0) (r := ())
    (fun _ hmem => by rw [PMF.mem_support_pure_iff] at hmem; subst hmem; rfl)
    (fun _ hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem; exact vecOut7_not_mem_span)
    rfl (by norm_num)

theorem lhsOutOfSpanCombine7_zero
    {Resource : Type} (Within : ℕ → Resource →
      OutOfSpanCombineAdversary (fun _ => lhsSetup7) → Prop) :
    Game.SuccWithin (lhsOutOfSpanCombineGame (fun _ => lhsSetup7)
      (fun _ => PMF.pure (3, 1, basis7))) Within (fun _ _ => 0) :=
  lhsOutOfSpanCombine_succWithin _ (fun _ => lhsSetup7_hnd) _ Within

theorem lhsBasisFreshForge7_breaks :
    ¬ Game.SuccWithin (lhsBasisFreshForgeGame (fun _ => lhsSetup7)
        (fun _ => PMF.pure (3, 1, basis7)))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsLinearCombAttacker (fun _ => lhsSetup7)
        (fun _ => ![2]))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsBasisFreshForge_succWithin_of_admits (fun _ => lhsSetup7)
    (fun _ => PMF.pure (3, 1, basis7)) (fun _ => ![2])
    (fun (_ : ℕ) (_ : Unit) A => A = lhsLinearCombAttacker (fun _ => lhsSetup7)
      (fun _ => ![2]))
    (n := 0) (r := ())
    (fun _ => by decide +revert)
    rfl (by norm_num)

theorem lhsWrongId7_breaks :
    ¬ Game.SuccWithin (lhsCrossIdUncheckedGame (fun _ => lhsSetup7)
        (fun _ => PMF.pure (3, 0, 7, ⟨![1, 2], ![1]⟩)))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsWrongIdAttacker (fun _ => lhsSetup7))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_lhsCrossIdUnchecked_succWithin_of_admits (fun _ => lhsSetup7)
    (fun _ => PMF.pure (3, 0, 7, ⟨![1, 2], ![1]⟩))
    (fun (_ : ℕ) (_ : Unit) A => A = lhsWrongIdAttacker (fun _ => lhsSetup7))
    (n := 0) (r := ()) ?_ rfl (by norm_num)
  intro inst hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  dsimp only
  decide

theorem lhsDegeneratePair7_breaks :
    ¬ Game.SuccWithin (lhsSubspaceForgeGame (fun _ => lhsDegenerateSetup7)
        (fun _ => PMF.pure (3, 1, basis7)))
      (fun (_ : ℕ) (_ : Unit) A => A = lhsZeroSigAttacker (fun _ => lhsDegenerateSetup7)
        (fun _ => ⟨![0, 1], ![1]⟩))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lhsSubspaceForge_degeneratePair_succWithin_of_admits (fun _ => lhsDegenerateSetup7)
    (fun _ => PMF.pure (3, 1, basis7)) (fun _ => ⟨![0, 1], ![1]⟩)
    (fun (_ : ℕ) (_ : Unit) A => A = lhsZeroSigAttacker (fun _ => lhsDegenerateSetup7)
      (fun _ => ⟨![0, 1], ![1]⟩))
    (n := 0) (r := ())
    (fun a => by simp [lhsDegenerateSetup7, lhsParams7])
    (fun _ hmem => by
      rw [PMF.mem_support_pure_iff] at hmem; subst hmem; exact vecOut7_not_mem_span)
    rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcreteLinearHomomorphicSig
