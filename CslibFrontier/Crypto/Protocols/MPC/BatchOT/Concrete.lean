/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
import CslibFrontier.Crypto.Game.Order

/-!
# Concrete security and sequential composition bounds for batched oblivious transfer

This module lifts the per-instance semi-honest privacy and sequential-composition bounds of
`CslibFrontier/Crypto/Protocols/MPC/BatchOT/Sequential.lean` to resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin`:

1. **Unconditional hybrid-model privacy (`seqBatchOT_indistinguishableWithin`)**:
   `seqBatchOT (k n) M` achieves exact `0` distinguishing advantage against `batchOTFunctionality`
   and `seqBatchOTSim` over arbitrary `{Resource, Within}` in the ideal single-OT world `otWorld M`.
2. **Statistical substitution transfer
   (`seqBatchOTCompose_indistinguishableWithin_of_statistical`)**:
   When every single-OT test against `Sub n` has advantage at most `ε n`, substituting `Sub n`
   yields `Game.IndistinguishableWithin` advantage at most `(k n : ℝ≥0) * ε n` over arbitrary
   `{Resource, Within}`.
3. **Conditional round-game step helper
   (`seqBatchOTCompose_indistinguishableWithin_of_reduction_le`)**:
   Conditional reduction step helper transferring caller-supplied `Game.IndistinguishableWithin`
   bounds on `composeRoundEnv` to sequential `k n`-transfer composition of
   `(seqBatchOT (k n) M).compose fun _ => Sub n`. No runtime or environment efficiency is assumed
   outside `RoundWithin`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### 1. Ideal-world `seqBatchOT` privacy -/

/-- Real joint view-and-output distinguishing game of `seqBatchOT (k n) M` in `otWorld M`. -/
@[expose] noncomputable def seqBatchOTRealGame (k : ℕ → ℕ) (M : Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((batchOTSpec (k n) M).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule (k n) M) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((seqBatchOT (k n) M).realJoint (otWorld M) I (x n)).bind fun r => ProbComp.eval (D n r)

/-- Ideal joint view-and-output distinguishing game of `batchOTFunctionality (k n) M` with
`seqBatchOTSim (k n) M I`. -/
@[expose] noncomputable def seqBatchOTIdealGame (k : ℕ → ℕ) (M : Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((batchOTSpec (k n) M).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule (k n) M) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (batchOTFunctionality (k n) M) I (seqBatchOTSim (k n) M I)
    (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `seqBatchOT` privacy (`Game.IndistinguishableWithin`, `0` error)**: in the
single-transfer hybrid world `otWorld M`, `seqBatchOT (k n) M` is concretely `0`-indistinguishable
from `batchOTFunctionality (k n) M` with `seqBatchOTSim` over arbitrary `{Resource, Within}`. -/
theorem seqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (M : Type)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) M).Query ()) (fun _ => Unit)
          (seqBatchOTSchedule (k n) M) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTIdealGame k M I x) (seqBatchOTRealGame k M I x)
      Within (fun _ _ => 0) := by
  intro n _ D _
  rw [seqBatchOTIdealGame, seqBatchOTRealGame,
    perfectSemiHonestPrivate_seqBatchOT (k n) M I (x n), Game.advantage_self]

/-! ### 2. Statistical and round-game substitution bounds -/

/-- Real joint distinguishing game of `(seqBatchOT (k n) M).compose fun _ => Sub n`. -/
@[expose] noncomputable def seqBatchOTComposeRealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (D : (n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) M).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit) (seqBatchOTSchedule (k n) M))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) M)) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (((seqBatchOT (k n) M).compose fun _ => Sub n).realJoint (W₂ n) I (x n)).bind fun r =>
    ProbComp.eval (D n r)

/-- Ideal joint distinguishing game for `(seqBatchOT (k n) M).compose fun _ => Sub n` with
`composeSim`. -/
@[expose] noncomputable def seqBatchOTComposeIdealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : Type)
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (D : (n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) M).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit) (seqBatchOTSchedule (k n) M))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) M)) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (batchOTFunctionality (k n) M) I
    (composeSim (seqBatchOT (k n) M) (seqBatchOTSim (k n) M I) (fun _ => S₂ n))
    (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `k * ε` substitution for statistically secure single transfers**: when every
test against `Sub n` has semi-honest advantage at most `ε n`, `(seqBatchOT (k n) M).compose`
has `Game.IndistinguishableWithin` advantage at most `(k n : ℝ≥0) * ε n` over arbitrary
`{Resource, Within}`. -/
theorem seqBatchOTCompose_indistinguishableWithin_of_statistical
    {Resource : Type*} {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n q d,
      (semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality M) I (S₂ n I) q d : ℝ≥0∞) ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) M).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
            (seqBatchOTSchedule (k n) M))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) M)) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTComposeIdealGame k M S₂ I x)
      (seqBatchOTComposeRealGame k M W₂ Sub I x) Within (fun n _ => (k n : ℝ≥0) * ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_seqBatchOT_compose_le_mul (k n) M (W₂ n) (Sub n) (S₂ n) I
    (ε n) (hε n) (x n) (D n)
  rw [seqBatchOTComposeIdealGame, seqBatchOTComposeRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage ((seqBatchOT (k n) M).compose fun _ => Sub n) (W₂ n)
    (batchOTFunctionality (k n) M) I
    (composeSim (seqBatchOT (k n) M) (seqBatchOTSim (k n) M I) fun _ => S₂ n)
    (x n) (D n) ≤ (k n : ℝ≥0) * ε n
  rw [← ENNReal.coe_le_coe]
  push_cast
  exact hle

/-- Ideal-world single-transfer round game driven by environment `env n`. -/
@[expose] noncomputable def seqBatchOTRoundIdealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (M : Type) (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M) J)
    (env : (n : ℕ) → PMF (Bool ⊕ RoundChallenge (spec₁ := otSpec M)
      (fun _ => sc₂ n) (fun _ => Coins₂ n)))
    (n : ℕ) : Game :=
  (env n).bind
    (roundGame fun op J q => ProbComp.eval (idealJoint (otWorld M op) J (S₂ n J) q))

/-- Real-world single-transfer round game driven by environment `env n`. -/
@[expose] noncomputable def seqBatchOTRoundRealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (M : Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M))
    (env : (n : ℕ) → PMF (Bool ⊕ RoundChallenge (spec₁ := otSpec M)
      (fun _ => sc₂ n) (fun _ => Coins₂ n)))
    (n : ℕ) : Game :=
  (env n).bind (roundGame fun _ J q => (Sub n).realJoint (W₂ n) J q)

/-- Conditional reduction step helper: transfers a concrete `(RoundWithin, εRound)` bound between
`seqBatchOTRoundIdealGame` and `seqBatchOTRoundRealGame` across the `k n` `composeRoundEnv`
hybrids to `Game.IndistinguishableWithin` security of
`(seqBatchOT (k n) M).compose fun _ => Sub n` with additive sum bound
`∑ j ∈ Finset.range (k n), εRound n (mapRes n r j)`. -/
theorem seqBatchOTCompose_indistinguishableWithin_of_reduction_le
    {RoundResource TargetResource : Type*} {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn M) (Coins₂ n) (OTOut M) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) M).Query () i)
    (RoundWithin : ℕ → RoundResource →
      ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (spec₁ := otSpec M)
        (fun _ => sc₂ n) (fun _ => Coins₂ n))) →
      Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) M).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
            (seqBatchOTSchedule (k n) M))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) M)) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) M).Answer () i) → ProbComp Bool) → Prop)
    (εRound : ℕ → RoundResource → ℝ≥0)
    (hRound : Game.IndistinguishableWithin (seqBatchOTRoundIdealGame M S₂)
      (seqBatchOTRoundRealGame M W₂ Sub) RoundWithin εRound)
    (mapRes : ℕ → TargetResource → ℕ → RoundResource)
    (hwithin : ∀ n r D, TargetWithin n r D → ∀ j ∈ Finset.range (k n),
      RoundWithin n (mapRes n r j) fun m =>
        composeRoundEnv (seqBatchOT (k m) M) (otWorld M) (W₂ m) (fun _ => Sub m) (fun _ => S₂ m)
          I (x m) (D m) j) :
    Game.IndistinguishableWithin (seqBatchOTComposeIdealGame k M S₂ I x)
      (seqBatchOTComposeRealGame k M W₂ Sub I x) TargetWithin
      (fun n r => ∑ j ∈ Finset.range (k n), εRound n (mapRes n r j)) := by
  intro n r D hD
  rw [seqBatchOTComposeIdealGame, seqBatchOTComposeRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage ((seqBatchOT (k n) M).compose fun _ => Sub n) (W₂ n)
    (batchOTFunctionality (k n) M) I
    (composeSim (seqBatchOT (k n) M) (seqBatchOTSim (k n) M I) fun _ => S₂ n)
    (x n) (D n) ≤ ∑ j ∈ Finset.range (k n), εRound n (mapRes n r j)
  refine (semiHonestAdvantage_seqBatchOT_compose_le_sum_roundGame (k n) M (W₂ n) (Sub n) (S₂ n)
    I (x n) (D n)).trans (Finset.sum_le_sum fun j hj => ?_)
  exact hRound n (mapRes n r j)
    (fun m => composeRoundEnv (seqBatchOT (k m) M) (otWorld M) (W₂ m) (fun _ => Sub m)
      (fun _ => S₂ m) I (x m) (D m) j)
    (hwithin n r D hD j hj)

end Cslib.Crypto.Protocols.MPC
