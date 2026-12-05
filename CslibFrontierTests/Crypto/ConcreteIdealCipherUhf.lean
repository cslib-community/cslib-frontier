/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
public import CslibFrontier.Crypto.Primitives.IdealCipher.Concrete
public import CslibFrontier.Crypto.Primitives.UHF.Concrete
public import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Concrete Security Bounds and Boundary Refutations for IdealCipher, UHF, CR, and SPR

End-to-end checked instantiations and non-vacuity boundary refutations for:
1. `CslibFrontier/Crypto/Primitives/IdealCipher/Concrete.lean`: `ZMod 16` Davies–Meyer `q = 2`
   collision bound (`12 / 16`), `2`-query inverse attacks on `cipherOutput`, `keyMasked`, and
   `keyMaskedInput` over `ZMod 2`, and `0`-query `|Block| = 1` Davies–Meyer boundary break.
2. `CslibFrontier/Crypto/Primitives/UHF/Concrete.lean`: `ZMod 7` universal multiplication hash
   `k * m` (`1 / 7` pairwise, `6 / 7` for `Q = 4` queries),
   `succWithin_multiQueryGame_of_reduction_le` step-helper client, Exercise 7.3
   `bestCollisionGuess` threshold refutation, `Bool` pigeonhole refutation (`3` messages), and
   Exercise 7.29 `xpolyHash` prediction break over `ZMod 7`.
3. `CslibFrontier/Crypto/Computational/CollisionResistant/Concrete.lean`: `2 → 1`-bit
   `bruteForceHashFinder` break (`3` queries), `Fin 4 → Bool` `bruteForceFinder` break, and
   Boneh–Shoup `100 * 2 ≤ 200` birthday impossibility at `1 / 4 < 1 / 2`.
4. `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean`: step-helper clients
   for SPR-to-OWF (`n = 4, outLen = 2`, `+ 1 / 4` guessing loss) and zero-loss SPR-to-TCR, plus
   `ignoreHeadBit` (`n₀ = 3`) and unpadded `xorTargetHash` (`n₀ = 2`) refutations.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteIdealCipherUhf

open Cslib Cslib.Crypto Cslib.Crypto.BlockCipherCompression Cslib.Crypto.UHF Cslib.IdealCipher
  Cslib.Probability
open scoped ENNReal NNReal

section IdealCipherTests

/-- Concrete `ZMod 16` Davies–Meyer `q = 2` query bound: `2 * C(4, 2) / 16 = 12 / 16`. -/
theorem idealCipher_daviesMeyer_concrete_bound :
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
theorem idealCipher_variant_concrete_refutations :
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
      (Block := fun _ => ZMod 2) (n₀ := 0) (q₀ := 2) le_rfl (k1 := 0) (k2 := 1) (by decide) 0
      (by norm_num)
  · exact not_succWithin_keyMaskedCollisionGame (Block := fun _ => ZMod 2) (n₀ := 0) (q₀ := 2)
      le_rfl (k1 := 0) (k2 := 1) (by decide) 0 (by norm_num)
  · exact not_succWithin_keyMaskedInputCollisionGame (Block := fun _ => ZMod 2) (n₀ := 0) (q₀ := 2)
      le_rfl (k1 := 0) (k2 := 1) (by decide) 0 (by norm_num)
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

/-- Concrete `Q = 4` multi-query bound `Nat.choose 4 2 * (1 / 7) = 6 / 7` for `k * m` over `ZMod 7`,
plus a parametric `succWithin_multiQueryGame_of_reduction_le` step-helper instantiation. -/
theorem uhf_concrete_bounds {D M : Type} {K Y : D → Type} {Resource : Type*}
    [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)] [DecidableEq M] [∀ d, DecidableEq (Y d)]
    {setup : ℕ → ProbComp D} {valid : ℕ → D → M → Bool} {H : ℕ → (d : D) → K d → M → Y d}
    (fallback : M)
    (SourceWithin : ℕ → Resource → (ℕ × D → ProbComp (CollisionGuess M)) → Prop)
    (TargetWithin : ℕ → Resource → (ℕ × D → ProbComp (List M)) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hsource : Game.SuccWithin (collisionGame setup valid H) SourceWithin ε)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n r fun p => collisionPairReduction fallback (A p))
    (hlen : ∀ n r A, TargetWithin n r A →
      ∀ d ∈ (ProbComp.eval (setup n)).support,
        ∀ ms ∈ (ProbComp.eval (A (n, d))).support, ms.length ≤ 4) :
    Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbComp (List (ZMod 7))) n =>
          ProbComp.eval (multiQueryExperiment (fun k m : ZMod 7 => k * m) (A n)))
        (fun n (_ : Unit) A => ∀ ms ∈ (ProbComp.eval (A n)).support, ms.length ≤ 4)
        (fun _ _ => (6 / 7 : ℝ≥0)) ∧
      Game.SuccWithin (multiQueryGame setup valid H) TargetWithin (fun n r => 8 * ε n r) := by
  refine ⟨?_, ?_⟩
  · refine (succWithin_multiQueryExperiment (K := fun _ => ZMod 7) (M := fun _ => ZMod 7)
      (Y := fun _ => ZMod 7) (fun _ k m => k * m) (fun _ => 1 / 7)
      (fun _ => isUniversalHash_mulMod7)
      (Within := fun n (_ : Unit) A => ∀ ms ∈ (ProbComp.eval (A n)).support, ms.length ≤ 4)
      (fun _ _ => 4) (fun n _ A hw ms hms => hw ms hms)).mono fun _ _ => ?_
    rw [show Nat.choose 4 2 = 6 by decide]
    norm_num
  · refine (succWithin_multiQueryGame_of_reduction_le hsource fallback (fun _ r => r)
      (fun _ _ => 4) hwithin hlen).mono fun _ _ => ?_
    norm_num

/-- Genuine concrete UHF refutations: Exercise 7.3 exhaustive search (`0` and `1` always collide
under `k * if m = 0 then 0 else if m = 1 then 0 else m`), `Bool` pigeonhole (`3` messages), and
Exercise 7.29 `xpolyHash` prediction over `ZMod 7`. -/
theorem uhf_concrete_refutations :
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
      (m := 0) (m' := 1) (by decide) ?_ (fun _ _ => trivial)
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
      [0, 1, 2] (by decide) (by decide) trivial (by norm_num)
  · exact not_succWithin_predictionExperiment_xpolyHash (F := fun _ => ZMod 7)
      (ℓ := 1) le_rfl (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))
      (n₀ := 0) (r₀ := ()) trivial (by norm_num)

end UHFTests

section CollisionAndSPRTests

/-- Concrete query-bounded collision impossibility checks: `2 → 1`-bit compressing brute force
(`3` queries), `Fin 4 → Bool` `bruteForceFinder` (`3` queries), and Boneh–Shoup `100 * 2 ≤ 200`
birthday impossibility at `1 / 4 < 1 / 2`. -/
theorem collision_concrete_refutations :
    ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbOracleComp (fun _ : List Bool => List Bool)
            (Option (List Bool × List Bool × List Bool))) n =>
          oracleCollisionGame (fun m : List Bool => [m.headD false])
            (fun m : List Bool => [m.headD false]) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbOracleComp (fun _ : Fin 4 => Bool)
            (Option (Fin 4 × Fin 4 × Bool))) n =>
          oracleCollisionGame (fun m : Fin 4 => decide (m.val < 2))
            (fun m : Fin 4 => decide (m.val < 2)) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun (A : ∀ _ : ℕ, ProbOracleComp (fun _ : Fin 200 => Bool)
            (Option (Fin 200 × Fin 200 × Bool))) n =>
          oracleCollisionGame (fun m : Fin 200 => decide (m.val < 100))
            (fun m : Fin 200 => decide (m.val < 100)) (A n))
        (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_succWithin_oracleCollision_of_bruteForceHash
      (fun _ (m : List Bool) => [m.headD false]) (fun _ _ => (1 / 2 : ℝ≥0))
      (n₀ := 0) (q₀ := 3) (ℓ := 1) (fun _ _ => rfl) (by decide) (by norm_num)
  · refine not_succWithin_oracleCollision_of_bruteForce
      (Query := fun _ => Fin 4) (M := fun _ => Fin 4) (T := fun _ => Bool)
      (spec := fun _ _ => Bool)
      (fun _ m => decide (m.val < 2)) (fun _ m => decide (m.val < 2))
      (fun _ m => ProbOracleComp.query m) (fun _ _ => (1 / 2 : ℝ≥0))
      (n₀ := 0) (q₀ := 3) (s := 3) (c := 1) (ms := ![0, 1, 2]) ?_
      (fun _ => ProbOracleComp.IsQueryBounded.query _)
      (fun _ => ProbOracleComp.run_query _ _)
      Finset.univ (fun _ => Finset.mem_univ _) (by decide) (by decide) (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · exact not_succWithin_oracleCollision_of_birthday_book
      (Query := fun _ => Fin 200) (M := fun _ => Fin 200) (T := fun _ => Bool)
      (spec := fun _ _ => Bool)
      (fun _ m => decide (m.val < 100)) (fun _ m => decide (m.val < 100))
      (fun _ m => ProbOracleComp.query m) (fun _ _ => (1 / 4 : ℝ≥0))
      (n₀ := 0) (q₀ := (⌈2 * Real.sqrt (2 : ℝ)⌉₊ + 1) * 1) (c := 1)
      (fun _ => ProbOracleComp.IsQueryBounded.query _)
      (fun _ => ProbOracleComp.run_query _ _)
      Finset.univ (fun _ => Finset.mem_univ _)
      (by rw [Finset.card_univ, Fintype.card_bool, Fintype.card_fin])
      (by rw [Finset.card_univ, Fintype.card_bool]; simp) (by norm_num)

/-- Parametric step-helper clients for SPR-to-OWF (`n = 4, outLen = 2`, additive `1 / 4` loss)
and zero-loss SPR-to-TCR, plus concrete `ignoreHeadBit` (`n₀ = 3`) and unpadded `xorTargetHash`
(`n₀ = 2`) refutations. -/
theorem spr_concrete_bounds_and_refutations {Resource : Type*}
    (SourceWithin : ℕ → Resource → SecondPreimageFinder → Prop)
    (InvWithin : ℕ → Resource → Inverter → Prop)
    (TcrWithin : ℕ → Resource → TargetCollisionFinder → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hsource : Game.SuccWithin
      (fun B n => ProbComp.eval (secondPreimageGameOn (fun w => w.take 2) (fun _ _ => true) B n))
      SourceWithin ε)
    (hinv : ∀ n r A, InvWithin n r A →
      SourceWithin n r (inverterToSecondPreimage (fun w => w.take 2) A))
    (htcr : ∀ n r A, TcrWithin n r A → SourceWithin n r (xorTargetToSecondPreimage A)) :
    (∀ r A, InvWithin 4 r A →
        Game.succProbability
          (ProbComp.eval (inversionGameOn (fun w => w.take 2) (fun _ _ => true) A 4)) ≤
          ε 4 r + 1 / 4) ∧
      Game.SuccWithin
        (fun A n =>
          ProbComp.eval (targetCollisionGame id (xorTargetHash (fun w => w.take 2))
            validFixedLengthInput A n))
        TcrWithin ε ∧
      ¬ Game.SuccWithin
        (fun A n => ProbComp.eval
          (secondPreimageGameOn (ignoreHeadBit id) (fun n w => decide (w.length = n)) A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun B n =>
          ProbComp.eval (targetCollisionGame id (xorTargetHash id) (fun _ _ => true) B n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r A hw
    have h := succWithin_inversionGameOn_of_reduction_le (f := fun w => w.take 2)
      (outLen := fun n => min n 2) (hsource := hsource)
      (fun n w hw' => by simp [hw', Nat.min_comm]) (fun _ r => r) hinv 4 r A hw
    refine h.trans_eq ?_
    norm_num
  · exact succWithin_targetCollisionGame_xorTargetHash_of_reduction_le hsource
      (fun _ _ _ => rfl) (fun _ r => r) htcr
  · exact not_succWithin_secondPreimageGameOn_ignoreHeadBit id (fun n w => decide (w.length = n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) (n₀ := 3) (r₀ := ())
      (fun x hx => by simp [flipHeadBit, hx]) trivial (by norm_num)
  · intro hsucc
    let A : TargetCollisionFinder := ⟨fun _ => pure ([], []), fun _ _ _ => pure [false]⟩
    have hxor : ∀ k : List Bool, BitString.listXor 2 [k, [false]] = BitString.listXor 2 [k, []] :=
      fun k => by
        simp only [BitString.listXor]
        congr 1
        funext i
        cases i <;> simp
    have h1 : Game.succProbability
        (ProbComp.eval (targetCollisionGame id (xorTargetHash id) (fun _ _ => true) A 2)) =
        1 := by
      have htrue : ProbComp.eval
          (targetCollisionGame id (xorTargetHash id) (fun _ _ => true) A 2) = PMF.pure true := by
        have hne : (([] : List Bool) != [false]) = true := by decide
        simp only [A, targetCollisionGame, isCollision, xorTargetHash, hxor, hne, Bool.and_self,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact PMF.ext fun b => by cases b <;> simp
      rw [htrue, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
    exact not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0) < 1) (h1 ▸ hsucc 2 () A trivial)

end CollisionAndSPRTests

end CslibFrontierTests.Crypto.ConcreteIdealCipherUhf
