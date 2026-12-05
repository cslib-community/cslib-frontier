/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Languages.Probabilistic.QueryCount
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for PointchevalSandersSig

Finite non-trivial `ZMod 5` and `ZMod 2` witness tests exercising `psScheme_correct`, `0`-error
re-randomization unlinkability and commitment hiding (`Game.IndistinguishableWithin`), `1`-query
EUF/SUF separation (`psRerandSufForger`), `0`-query leaked-key and zero-pair breaks, and `q = 2`
EUF/SUF equality (`psSufCmaGame_eq_psEufCmaGame_of_q_eq_two`) from
`CslibFrontier.Crypto.Computational.PointchevalSandersSig.Concrete`.
-/

namespace CslibFrontierTests.Crypto.ConcretePointchevalSandersSig

open Cslib
open Cslib.Crypto
open Cslib.Crypto.PointchevalSandersSig
open Cslib.Probability
open scoped NNReal

private def psParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  g₂ := 1
  pair := LinearMap.mul (ZMod q) (ZMod q)

private def psZeroParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  g₂ := 1
  pair := 0

private theorem ps5_nd (a : ZMod 5) (ha : (psParams 5).pair a (psParams 5).g₂ = 0) : a = 0 := by
  dsimp [psParams] at ha
  simpa using ha

private theorem ps5_gen (a : ZMod 5) : ∃ u : ZMod 5, a = u • (1 : ZMod 5) :=
  ⟨a, by simp⟩

private theorem ps2_nd (a : ZMod 2) (ha : (psParams 2).pair a (psParams 2).g₂ = 0) : a = 0 := by
  dsimp [psParams] at ha
  simpa using ha

public section

/-- Primality witness for `ZMod 5` test fixtures. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality witness for `ZMod 2` test fixtures. -/
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem ps_scheme_correct_zmod5 :
    (psScheme (r := 1)
      (⟨(1 : ZMod 5), LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5))
      1).Correct :=
  psScheme_correct (psParams 5) (by decide)

theorem ps_rerand_unlinkability_zmod5 :
    Game.IndistinguishableWithin
      (psRerandUnlinkabilityGame (q := fun _ => 5) (G₁ := fun _ => ZMod 5)
        (fun _ => ⟨(1 : ZMod 5), (0 : ZMod 5)⟩))
      (psRerandUnlinkabilityGame (q := fun _ => 5) (G₁ := fun _ => ZMod 5)
        (fun _ => ⟨(2 : ZMod 5), (0 : ZMod 5)⟩))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  psRerandUnlinkability_indistinguishableWithin (r := fun _ => 1)
    (fun _ => psParams 5) (fun _ => 1)
    (fun _ => ps5_nd) (fun _ => ps5_gen)
    (fun _ => ⟨0, 0⟩) (fun _ => 0)
    (fun _ => ⟨1, 0⟩) (fun _ => ⟨2, 0⟩)
    (fun _ => ⟨by decide, by simp [psParams, Params.publicKey]⟩)
    (fun _ => ⟨by decide, by simp [psParams, Params.publicKey]⟩) _

theorem ps_commit_hiding_zmod5 :
    Game.IndistinguishableWithin
      (psCommitHidingGame (q := fun _ => 5) (r := fun _ => 1) (G₁ := fun _ => ZMod 5)
        (fun _ => 1) (fun _ => fun _ => 3) (fun _ => fun _ => 0))
      (psCommitHidingGame (q := fun _ => 5) (r := fun _ => 1) (G₁ := fun _ => ZMod 5)
        (fun _ => 1) (fun _ => fun _ => 3) (fun _ => fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  psCommitHiding_indistinguishableWithin _ _ _ _ _

theorem ps_euf_suf_separation_zmod5 :
    psEufCmaGame (q := fun _ => 5) (r := fun _ => 1)
      (fun _ => (⟨1, LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5)))
      (fun _ => 1) psRerandSufForger 0 = PMF.pure false ∧
    WithinFamilyQueries (fun _ => PublicKey (ZMod 5) 1) (fun _ => Fin 1 → ZMod 5)
      (fun _ => Sig (ZMod 5)) 0 1 psRerandSufForger ∧
    ¬ Game.SuccWithin
        (psSufCmaGame (q := fun _ => 5) (r := fun _ => 1)
          (fun _ => (⟨1, LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5)))
          (fun _ => 1))
        (fun n qMax F => WithinFamilyQueries _ _ _ n qMax F)
        (fun _ qMax => if qMax ≤ 1 then (1 / 2 : ℝ≥0) else 1) :=
  ⟨psEufCmaGame_psRerandSufForger_eq_pure_false (fun _ => psParams 5) (fun _ => 1) 0,
   withinFamilyQueries_psRerandSufForger 0,
   not_psSufCma_succWithin_of_rerand (fun _ => psParams 5) (fun _ => 1)
     ⟨0, 1, by decide, by decide, by norm_num, withinFamilyQueries_psRerandSufForger 0⟩⟩

theorem ps_leaked_key_break_zmod5 :
    ¬ Game.SuccWithin
        (psLeakedKeyEufCmaGame (q := fun _ => 5) (r := fun _ => 1)
          (fun _ => (⟨1, LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5)))
          (fun _ => 1))
        (fun n qMax F => WithinFamilyQueries _ _ _ n qMax F)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_psLeakedKeyEufCma_succWithin (fun _ => psParams 5) (fun _ => 1)
    ⟨0, 0, by decide, by norm_num, withinFamilyQueries_psKnownSecretForger (fun _ => 1) 0⟩

theorem ps_zero_pair_break_zmod5 :
    ¬ Game.SuccWithin
        (psEufCmaGame (q := fun _ => 5) (r := fun _ => 1)
          (fun _ => (⟨1, 0⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5))) (fun _ => 1))
        (fun n qMax F => WithinFamilyQueries _ _ _ n qMax F)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_psEufCma_succWithin_of_zeroPair (fun _ => psZeroParams 5) (fun _ => 1)
    ⟨0, 0, rfl, by decide, by norm_num, fun _ => OracleComp.IsCostBounded.pure _ 0⟩

theorem ps_suf_eq_euf_zmod2 :
    psSufCmaGame (q := fun _ => 2) (r := fun _ => 1)
      (fun _ => (⟨1, LinearMap.mul (ZMod 2) (ZMod 2)⟩ : Params 2 (ZMod 2) (ZMod 2) (ZMod 2)))
      (fun _ => 1) =
    psEufCmaGame (q := fun _ => 2) (r := fun _ => 1)
      (fun _ => (⟨1, LinearMap.mul (ZMod 2) (ZMod 2)⟩ : Params 2 (ZMod 2) (ZMod 2) (ZMod 2)))
      (fun _ => 1) :=
  funext fun A => funext fun n =>
    psSufCmaGame_eq_psEufCmaGame_of_q_eq_two (P := fun _ => psParams 2) (g₁ := fun _ => 1)
      (fun _ => rfl) (fun _ => ps2_nd) (fun _ a => ⟨a, by simp⟩) (fun _ => by decide) A n

end

end CslibFrontierTests.Crypto.ConcretePointchevalSandersSig
