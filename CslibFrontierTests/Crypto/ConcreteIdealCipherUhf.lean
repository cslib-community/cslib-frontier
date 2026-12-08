/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.IdealCipher.Concrete
import CslibFrontier.Crypto.Primitives.UHF.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Concrete Security Bounds and Boundary Refutations for IdealCipher and UHF

End-to-end checked instantiations and non-vacuity boundary refutations for:
1. `CslibFrontier/Crypto/Primitives/IdealCipher/Concrete.lean`: `ZMod 16` Davies–Meyer `q = 2`
   collision bound (`12 / 16`), `2`-query inverse attacks on `cipherOutput`, `keyMasked`, and
   `keyMaskedInput` over `ZMod 2`, and `0`-query `|Block| = 1` Davies–Meyer boundary break.
2. `CslibFrontier/Crypto/Primitives/UHF/Concrete.lean`: `ZMod 7` universal multiplication hash
   `k * m` (`1 / 7` pairwise, `6 / 7` for `Q = 4` queries via `succWithin_multiQueryExperiment`,
   and `2 / 7` for `Q = 2` queries via `succWithin_multiQueryGame_of_reduction_le` with `hsource`
   discharged from `isUniversalHash_iff_eval_collisionExperiment_le` and `isUniversalHash_mulMod7`),
   Exercise 7.3 `bestCollisionGuess` threshold refutation, `Bool` pigeonhole refutation (`3`
   messages), and Exercise 7.29 `xpolyHash` prediction break over `ZMod 7`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteIdealCipherUhf

open Cslib Cslib.Crypto Cslib.Crypto.BlockCipherCompression Cslib.Crypto.UHF Cslib.IdealCipher
  Cslib.Probability
open scoped ENNReal NNReal

section IdealCipherTests

/-- Concrete `ZMod 16` Davies–Meyer `q = 2` query bound: `2 * C(4, 2) / 16 = 12 / 16`. -/
private theorem idealCipher_daviesMeyer_concrete_bound :
    Game.SuccWithin
        (fun (A : ∀ _ : ℕ, CollisionFinder (ZMod 16) (ZMod 16)) n =>
          collisionGame (daviesMeyer (K := ZMod 16) (B := ZMod 16)) (A n))
        (fun n q A => (A n).IsQueryBounded q)
        (fun _ q => 2 * ((Nat.choose (q + 2) 2 : ℕ) : ℝ≥0) / 16) ∧
      Game.SuccWithin
        (fun (A : ∀ _ : ℕ, CollisionFinder (ZMod 16) (ZMod 16)) n =>
          collisionGame (daviesMeyer (K := ZMod 16) (B := ZMod 16)) (A n))
        (fun n q A => (A n).IsQueryBounded q ∧ q = 2)
        (fun _ _ => (12 / 16 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · simpa [ZMod.card] using
      (succWithin_daviesMeyerCollisionGame (Key := fun _ => ZMod 16)
        (Block := fun _ => ZMod 16))
  · intro n q A ⟨hQ, hq2⟩
    subst hq2
    refine (succWithin_daviesMeyerCollisionGame (Key := fun _ => ZMod 16)
      (Block := fun _ => ZMod 16) n 2 A hQ).trans ?_
    dsimp only
    rw [ZMod.card, show Nat.choose 4 2 = 6 by decide]
    norm_num

/-- Honest-game refutations for `cipherOutput`, `keyMasked`, `keyMaskedInput` (`q = 2` over
`ZMod 2`), and `|Block| = 1` Davies–Meyer (`Unit` block space, `Fin 2` keys). -/
private theorem idealCipher_variant_concrete_refutations :
    ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, CollisionFinder (ZMod 2) (ZMod 2)) n =>
          collisionGame (cipherOutput (B := ZMod 2)) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, CollisionFinder (ZMod 2) (ZMod 2)) n =>
          collisionGame (keyMasked (B := ZMod 2)) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, CollisionFinder (ZMod 2) (ZMod 2)) n =>
          collisionGame (keyMaskedInput (B := ZMod 2)) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, CollisionFinder (Fin 2) Unit) n =>
          collisionGame (daviesMeyer (K := Fin 2) (B := Unit)) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_succWithin_cipherOutputCollisionGame (Key := fun _ => ZMod 2)
      (Block := fun _ => ZMod 2) (n₀ := 0) (q₀ := 2) le_rfl (by norm_num)
  · exact not_succWithin_keyMaskedCollisionGame (Block := fun _ => ZMod 2) (n₀ := 0) (q₀ := 2)
      le_rfl (by norm_num)
  · exact not_succWithin_keyMaskedInputCollisionGame (Block := fun _ => ZMod 2) (n₀ := 0) (q₀ := 2)
      le_rfl (by norm_num)
  · intro hsucc
    let A : ∀ _ : ℕ, CollisionFinder (Fin 2) Unit := fun _ =>
      (pure (((0 : Fin 2), ()), ((1 : Fin 2), ())) : ProbOracleComp (Spec (Fin 2) Unit) _)
    have hQ : (A 0).IsQueryBounded 0 :=
      OracleComp.IsCostBounded.pure (((0 : Fin 2), ()), ((1 : Fin 2), ())) 0
    have h1 : Game.succProbability
        (collisionGame (daviesMeyer (K := Fin 2) (B := Unit)) (A 0)) = 1 := by
      have hwin : collisionGame (daviesMeyer (K := Fin 2) (B := Unit)) (A 0) = PMF.pure true := by
        have hne : ((0 : Fin 2), ()) ≠ ((1 : Fin 2), ()) := by decide
        simp only [A, IdealCipher.collisionGame, IdealCipher.complete_nil, interp_norm, pmf_norm,
          IdealCipher.collides, hne, ne_eq, not_false_eq_true]
        exact PMF.ext fun b => by cases b <;> simp
      rw [hwin, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
    exact not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0) < 1) (h1 ▸ hsucc 0 0 A hQ)

end IdealCipherTests

section UHFTests

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma isUniversalHash_mulMod7 :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 7)) (fun k m : ZMod 7 => k * m)
      ((1 / 7 : ℝ≥0) : ℝ≥0∞) := by
  intro m m' hne
  have hsub : m - m' ≠ 0 := sub_ne_zero.mpr hne
  have heq : {k : ZMod 7 | k * m = k * m'} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      have hm : k * (m - m') = 0 := by rw [mul_sub, hk, sub_self]
      exact (mul_eq_zero.mp hm).resolve_right hsub
    · rintro rfl
      simp
  rw [heq, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
  norm_num

/-- Concrete `Q = 4` (`6 / 7`) multi-query bound for `k * m` over `ZMod 7`, plus an
assumption-free `ZMod 7` instantiation of `succWithin_multiQueryGame_of_reduction_le` (`Q = 2`,
bound `2 / 7 < 1`). -/
private theorem uhf_concrete_bounds :
    Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbComp (List (ZMod 7))) n =>
          ProbComp.eval (multiQueryExperiment (fun k m : ZMod 7 => k * m) (A n)))
        (fun n (_ : Unit) A => ∀ ms ∈ (ProbComp.eval (A n)).support, ms.length ≤ 4)
        (fun _ _ => (6 / 7 : ℝ≥0)) ∧
      Game.SuccWithin
        (multiQueryGame (D := Unit) (fun _ => pure ()) (fun _ _ _ => true)
          (fun _ _ (k m : ZMod 7) => k * m))
        (fun n (_ : Unit) A => ∀ ms ∈ (ProbComp.eval (A (n, ()))).support, ms.length ≤ 2)
        (fun _ _ => (2 / 7 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · refine (succWithin_multiQueryExperiment (K := fun _ => ZMod 7) (M := fun _ => ZMod 7)
      (Y := fun _ => ZMod 7) (fun _ k m => k * m) (fun _ => 1 / 7)
      (fun _ => isUniversalHash_mulMod7)
      (Within := fun n (_ : Unit) A => ∀ ms ∈ (ProbComp.eval (A n)).support, ms.length ≤ 4)
      (fun _ _ => 4) (fun n _ A hw ms hms => hw ms hms)).mono fun _ _ => ?_
    rw [show Nat.choose 4 2 = 6 by decide]
    norm_num
  · have hsource :
        Game.SuccWithin
          (UHF.collisionGame (D := Unit) (fun _ => pure ()) (fun _ _ _ => true)
            (fun _ _ (k m : ZMod 7) => k * m))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) := by
      intro n _ B _
      have heval :
          UHF.collisionGame (D := Unit) (fun _ => pure ()) (fun _ _ _ => true)
            (fun _ _ (k m : ZMod 7) => k * m) B n =
            ProbComp.eval (collisionExperiment (fun k m : ZMod 7 => k * m) (B (n, ()))) := by
        simp only [UHF.collisionGame, Game.withSetup, collisionExperiment, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind]
        refine congrArg (PMF.bind (ProbComp.eval (B (n, ())))) (funext fun guess => ?_)
        refine congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (ZMod 7)))) (funext fun k => ?_)
        exact congrArg PMF.pure (decide_eq_decide.mpr (by simp only [true_and]))
      have hle :=
        (isUniversalHash_iff_eval_collisionExperiment_le (fun k m : ZMod 7 => k * m)
          ((1 / 7 : ℝ≥0) : ℝ≥0∞)).mp isUniversalHash_mulMod7 (B (n, ()))
      rw [heval, Game.succProbability]
      exact ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
    refine (succWithin_multiQueryGame_of_reduction_le hsource (0 : ZMod 7) (fun _ r => r)
      (fun _ _ => 2) (fun _ _ _ _ => trivial)
      (fun _ _ _ hw _ _ ms hms => hw ms hms)).mono fun _ _ => ?_
    norm_num

/-- Genuine concrete UHF refutations: Exercise 7.3 exhaustive search (`0` and `1` always collide
under `k * if m = 0 then 0 else if m = 1 then 0 else m`), `Bool` pigeonhole (`3` messages), and
Exercise 7.29 `xpolyHash` prediction over `ZMod 7`. -/
private theorem uhf_concrete_refutations :
    ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbComp (CollisionGuess (ZMod 7))) n =>
          ProbComp.eval (collisionExperiment (fun (k : ZMod 7) m =>
            k * if m = 0 then 0 else if m = 1 then 0 else m) (A n)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbComp (List (Fin 3))) n =>
          ProbComp.eval (multiQueryExperiment (fun (_ : Unit) (m : Fin 3) => decide (m.val < 2))
            (A n)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, PredictionAdversary {m : List (ZMod 7) // m.length ≤ 1} (ZMod 7) Unit)
            n =>
          ProbComp.eval
            (predictionExperiment (fun k m => xpolyHash k m.val) (A n)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine not_succWithin_collisionExperiment_of_exists_gt
      (fun _ (k : ZMod 7) (m : ZMod 7) => k * if m = 0 then 0 else if m = 1 then 0 else m)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) (n₀ := 0) (r₀ := ())
      (List.ofFn id) (fun m => List.mem_ofFn.mpr ⟨m, rfl⟩)
      (m := 0) (m' := 1) (by decide) ?_ (fun guess _ => ⟨fun _ => pure guess, rfl, trivial⟩)
    have heq :
        {k : ZMod 7 |
          (k * if (0 : ZMod 7) = 0 then 0 else if (0 : ZMod 7) = 1 then 0 else 0) =
            (k * if (1 : ZMod 7) = 0 then 0 else if (1 : ZMod 7) = 1 then 0 else 1)} =
          Set.univ := by
      ext k
      simp
    rw [heq, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    norm_num
  · exact not_succWithin_multiQueryExperiment_of_pigeonhole
      (fun _ (_ : Unit) (m : Fin 3) => decide (m.val < 2))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) (n₀ := 0) (r₀ := ())
      [0, 1, 2] (by decide) (by decide) (fun _ => pure [0, 1, 2]) rfl trivial (by norm_num)
  · exact not_succWithin_predictionExperiment_xpolyHash (F := fun _ => ZMod 7)
      (ℓ := 1) le_rfl (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))
      (n₀ := 0) (r₀ := ()) trivial (by norm_num)

end UHFTests

end CslibFrontierTests.Crypto.ConcreteIdealCipherUhf
