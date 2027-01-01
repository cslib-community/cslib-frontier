/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Separation
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.NormNum

/-!
# Salted Fiat-Shamir NIZK: Closed Non-Vacuity Examples

Closed concrete (`T = 1`, `q = 1`, and `P = 0, q = 0, T = 0` / `q = 1, T = 0` boundary) and
asymptotic non-vacuity examples instantiating `Soundness`, `ZeroKnowledge`, `Asymptotic`, and
`Separation`:

* `toySigma_isComplete`, `toySigma_uniqueBadChallenge`, `toySigma_rom_sound_lt`: closed `T = 1`
  soundness example.
* `xorSigma_rom_zk_lt`, `xorSigma_rom_zk_exact_q1_t0`, `xorSigma_bfrom_zk_zero`: closed `T = 1`
  and sharp `q = 1, T = 0` / `P = 0, q = 0, T = 0` zero-knowledge examples.
* `xorSigma_airom_asymptotic_sound`, `xorSigma_airom_asymptotic_zk`: closed asymptotic `AI-ROM`
  soundness and zero-knowledge instantiations for `Salt n = BitString n`, `S n = n`, `q n = n`,
  `T n = n + 1`.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal

/-- Toy Sigma protocol: accept iff the statement is `true` or the challenge is all-zero. -/
@[expose] public def toySigma : SigmaProtocol Bool Unit Bool (BitString 8) Unit Unit where
  rel x _ := x = true
  commit _ _ _ := false
  respond _ _ _ _ := ()
  verify x _ c _ := x || decide (c = fun _ => false)

/-- The toy Sigma protocol is perfectly complete. -/
public theorem toySigma_isComplete : toySigma.IsComplete := by
  intro x w ρ c h
  simp only [toySigma] at h ⊢
  simp [h]

/-- The toy Sigma protocol has the unique bad challenge `0` on the false statement `false`. -/
public theorem toySigma_uniqueBadChallenge :
    toySigma.UniqueBadChallenge {x | x = true} fun _ _ => fun _ => false := by
  intro x com c resp hx h
  simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hx
  simpa [toySigma, hx] using h

/-- Closed `T = 1` non-vacuity example: every zero-advice `1`-query adaptive prover against the
salted Fiat-Shamir compilation of `toySigma` has soundness error below `1 / 4`. -/
public theorem toySigma_rom_sound_lt {Salt : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : AIROMAdversary (Salt × (Bool × Bool)) (BitString 8) 0 Salt (Bool × Bool × Unit))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (nizkSoundGame toySigma {x | x = true} A) : ℝ) < 1 / 4 := by
  refine (rom_nizkSound_le toySigma_uniqueBadChallenge A hA).trans_lt ?_
  rw [BitString.card]
  norm_num

/-- Closed `T = 1, q = 1` zero-knowledge example: every zero-advice `1`-RO-query, `1`-prove-query
distinguisher against salted `xorSigma 8` has advantage at most `2 / 256 < 1 / 4`. -/
public theorem xorSigma_rom_zk_lt {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt]
    (A : NizkZkAdversary Salt Bool Unit (BitString 8) (BitString 8) (BitString 8) State 0)
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (nizkZkRealGame (xorSigma 8) (fun x _ => x) 1 A)
      (nizkZkSimGame (fun x _ => x) (xorSim 8) 1 A) : ℝ) < 1 / 4 := by
  refine (rom_nizkZk_le (xorSigma 8) (fun x _ => x) (fun _ _ h => h) (xorSim 8)
    (xorSigma_specialHVZK 8) (xorSigma_unpredictableCommitments 8) A hA).trans_lt ?_
  rw [BitString.card]
  norm_num

/-- Sharp `q = 1, T = 0` pure-ROM exact zero-knowledge witness: even with `delta > 0`, making a
single prove query and zero direct RO queries gives exact `0` distinguishing advantage. -/
public theorem xorSigma_rom_zk_exact_q1_t0 {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt]
    (A : NizkZkAdversary Salt Bool Unit (BitString 8) (BitString 8) (BitString 8) State 0)
    (hA : A.IsQueryBounded 0) :
    Game.advantage (nizkZkRealGame (xorSigma 8) (fun x _ => x) 1 A)
      (nizkZkSimGame (fun x _ => x) (xorSim 8) 1 A) = 0 := by
  have h := rom_nizkZk_le (q := 1) (xorSigma 8) (fun x _ => x) (fun _ _ h => h) (xorSim 8)
    (xorSigma_specialHVZK 8) (xorSigma_unpredictableCommitments 8) A hA
  exact nonpos_iff_eq_zero.mp (NNReal.coe_le_coe.mp (by simpa using h))

/-- Boundary `P = 0, q = 0, T = 0` `BF-ROM` exact zero-knowledge witness. -/
public theorem xorSigma_bfrom_zk_zero {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt]
    (O : BitFixingOracle (Salt × (Bool × BitString 8)) (BitString 8) 0)
    (B : NizkZkOnline Salt Bool Unit (BitString 8) (BitString 8) (BitString 8) State)
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.advantage (bfromGame O (nizkZkRealExp (xorSigma 8) (fun x _ => x) 0) B)
      (bfromGame O (nizkZkSimExp (fun x _ => x) (xorSim 8) 0) B) = 0 := by
  have h := bfrom_nizkZk_le (q := 0) (xorSigma 8) (fun x _ => x) (fun _ _ h => h) (xorSim 8)
    (xorSigma_specialHVZK 8) (xorSigma_unpredictableCommitments 8) O B hB
  exact nonpos_iff_eq_zero.mp (NNReal.coe_le_coe.mp (by simpa using h))

/-- Closed asymptotic `AI-ROM` soundness instantiation for `xorSigma n` with `Salt n = BitString n`,
`S n = n`, and `T n = n + 1`. -/
public theorem xorSigma_airom_asymptotic_sound
    (A : ∀ n, AIROMAdversary (BitString n × (Bool × BitString n)) (BitString n) n (BitString n)
      (Bool × BitString n × BitString n))
    (hA : ∀ n, (A n).IsQueryBounded (n + 1)) :
    Negligible (fun n => Game.succProbability (nizkSoundGame (xorSigma n) {x | x = true} (A n))) :=
  negligible_airom_nizkSound xorSigma (fun _ => {x | x = true}) (fun _ _ _ => fun _ => false)
    (.of_forall fun n => xorSigma_uniqueBadChallenge n) (by fun_prop)
    (by
      have hcard : ∀ (n : ℕ), ((n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) =
          ((n : ℝ≥0) / (2 : ℝ≥0) ^ n) := fun n => by
        simp
      simp_rw [hcard]
      negligible)
    (.of_forall fun n => by simp) A (.of_forall hA)

/-- Closed asymptotic `AI-ROM` zero-knowledge instantiation for `xorSigma n` with
`Salt n = BitString n`, `S n = n`, `q n = n`, and `T n = n + 1`. -/
public theorem xorSigma_airom_asymptotic_zk {State : ℕ → Type}
    (A : ∀ n, NizkZkAdversary (BitString n) Bool Unit (BitString n) (BitString n) (BitString n)
      (State n) n)
    (hA : ∀ n, (A n).IsQueryBounded (n + 1)) :
    Negligible (fun n =>
      Game.advantage (nizkZkRealGame (xorSigma n) (fun x _ => x) n (A n))
        (nizkZkSimGame (fun x _ => x) (xorSim n) n (A n))) :=
  negligible_airom_nizkZk xorSigma (fun _ x _ => x) (.of_forall fun _ _ _ h => h) xorSim
    (.of_forall fun n => xorSigma_specialHVZK n)
    (.of_forall fun n => xorSigma_unpredictableCommitments n)
    (by
      have hinv : ∀ (n : ℕ), ((Fintype.card (BitString n) : ℝ≥0))⁻¹ = ((2 : ℝ≥0) ^ n)⁻¹ :=
        fun n => by simp
      simp_rw [hinv]
      negligible)
    PolynomiallyBounded.id (by fun_prop)
    (by
      have hcard : ∀ (n : ℕ), ((n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) =
          ((n : ℝ≥0) / (2 : ℝ≥0) ^ n) := fun n => by
        simp
      simp_rw [hcard]
      negligible)
    A (.of_forall hA)

end Cslib.Crypto.AIROM.SaltedNIZK
