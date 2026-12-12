/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential

/-!
# Concrete security and sequential composition bounds for batched oblivious transfer

This module lifts the per-instance semi-honest privacy and sequential-composition bounds of
`CslibFrontier/Crypto/Protocols/MPC/BatchOT/Sequential.lean` to resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin`:

## Main definitions

* `Cslib.Crypto.Protocols.MPC.seqBatchOTRealGame`,
  `Cslib.Crypto.Protocols.MPC.seqBatchOTIdealGame`: real and simulated distinguishing games for
  `seqBatchOT (k n) (M n)` in `otWorld (M n)`.
* `Cslib.Crypto.Protocols.MPC.seqBatchOTComposeRealGame`,
  `Cslib.Crypto.Protocols.MPC.seqBatchOTComposeIdealGame`: real and simulated distinguishing games
  for `(seqBatchOT (k n) (M n)).compose fun _ => Sub n`.

## Main results

* `Cslib.Crypto.Protocols.MPC.seqBatchOT_indistinguishableWithin`: `seqBatchOT (k n) (M n)`
  achieves exact `0` distinguishing advantage against `batchOTFunctionality` and `seqBatchOTSim`
  over arbitrary `{Resource, Within}` in the ideal single-OT world `otWorld (M n)`.
* `Cslib.Crypto.Protocols.MPC.seqBatchOTCompose_indistinguishableWithin_of_statistical`: when
  every single-OT test against `Sub n` has advantage at most `ε n`, substituting `Sub n` yields
  `Game.IndistinguishableWithin` advantage at most `(k n : ℝ≥0) * ε n` over arbitrary
  `{Resource, Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 1. Ideal-world `seqBatchOT` privacy -/

/-- Real joint view-and-output distinguishing game of `seqBatchOT (k n) (M n)` in
`otWorld (M n)`. -/
@[expose] noncomputable def seqBatchOTRealGame (k : ℕ → ℕ) (M : ℕ → Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule (k n) (M n)) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((seqBatchOT (k n) (M n)).realJoint (otWorld (M n)) I (x n)).bind fun r => ProbComp.eval (D n r)

/-- Ideal joint view-and-output distinguishing game of `batchOTFunctionality (k n) (M n)` with
`seqBatchOTSim (k n) (M n) I`. -/
@[expose] noncomputable def seqBatchOTIdealGame (k : ℕ → ℕ) (M : ℕ → Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule (k n) (M n)) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (batchOTFunctionality (k n) (M n)) I
    (seqBatchOTSim (k n) (M n) I) (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `seqBatchOT` privacy (`Game.IndistinguishableWithin`, `0` error)**: in the
single-transfer hybrid world `otWorld (M n)`, `seqBatchOT (k n) (M n)` is concretely
`0`-indistinguishable from `batchOTFunctionality (k n) (M n)` with `seqBatchOTSim` over arbitrary
`{Resource, Within}`. -/
theorem seqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (M : ℕ → Type)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ()) (fun _ => Unit)
          (seqBatchOTSchedule (k n) (M n)) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTIdealGame k M I x) (seqBatchOTRealGame k M I x)
      Within (fun _ _ => 0) := by
  intro n _ D _
  rw [seqBatchOTIdealGame, seqBatchOTRealGame,
    perfectSemiHonestPrivate_seqBatchOT (k n) (M n) I (x n), Game.advantage_self]

/-! ### 2. Statistical single-transfer substitution -/

/-- Real joint distinguishing game of `(seqBatchOT (k n) (M n)).compose fun _ => Sub n`. -/
@[expose] noncomputable def seqBatchOTComposeRealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
          (seqBatchOTSchedule (k n) (M n)))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) (M n))) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (((seqBatchOT (k n) (M n)).compose fun _ => Sub n).realJoint (W₂ n) I (x n)).bind fun r =>
    ProbComp.eval (D n r)

/-- Ideal joint distinguishing game for `(seqBatchOT (k n) (M n)).compose fun _ => Sub n` with
`composeSim`. -/
@[expose] noncomputable def seqBatchOTComposeIdealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type)
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
          (seqBatchOTSchedule (k n) (M n)))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) (M n))) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (batchOTFunctionality (k n) (M n)) I
    (composeSim (seqBatchOT (k n) (M n)) (seqBatchOTSim (k n) (M n) I) (fun _ => S₂ n))
    (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `k * ε` substitution for statistically secure single transfers**: when every
test against `Sub n` has semi-honest advantage at most `ε n`, `(seqBatchOT (k n) (M n)).compose`
has `Game.IndistinguishableWithin` advantage at most `(k n : ℝ≥0) * ε n` over arbitrary
`{Resource, Within}`. -/
theorem seqBatchOTCompose_indistinguishableWithin_of_statistical
    {Resource : Type*} {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (M n)) I (S₂ n I) q d ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
            (seqBatchOTSchedule (k n) (M n)))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) (M n))) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTComposeIdealGame k M S₂ I x)
      (seqBatchOTComposeRealGame k M W₂ Sub I x) Within (fun n _ => (k n : ℝ≥0) * ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_seqBatchOT_compose_le_mul (k n) (M n) (W₂ n) (Sub n) (S₂ n) I
    (ε n) (fun q d => ENNReal.coe_le_coe.mpr (hε n q d)) (x n) (D n)
  rw [seqBatchOTComposeIdealGame, seqBatchOTComposeRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage ((seqBatchOT (k n) (M n)).compose fun _ => Sub n) (W₂ n)
    (batchOTFunctionality (k n) (M n)) I
    (composeSim (seqBatchOT (k n) (M n)) (seqBatchOTSim (k n) (M n) I) fun _ => S₂ n)
    (x n) (D n) ≤ (k n : ℝ≥0) * ε n
  exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hle)

end Cslib.Crypto.Protocols.MPC
