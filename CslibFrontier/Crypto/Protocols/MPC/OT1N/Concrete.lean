/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.GMW.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OT1N
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT
public import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security, Perturbations, and Separations for 1-out-of-$N$ Oblivious Transfer

This module develops resource-indexed `Game.IndistinguishableWithin` bounds, plain-model
compilations, and tightness/necessity separations for the Brassard–Crépeau–Robert 1-out-of-`(k + 2)`
OT reduction `bcrOT1NProtocol k M` (`CslibFrontier/Crypto/Protocols/MPC/OT1N.lean`):

1. **Oracle-world perturbation and statistical `otSpec` compilation (`M` arbitrary):**
   * `bcrOT1N_worldPerturbation_indistinguishableWithin`: substituting any world `W n` within
     per-call `CloseTo` statistical distance `δ n` of `otWorld (M n)` yields concrete
     semi-honest advantage at most `(k n + 1) * δ n` against `ot1NFunctionality (k n + 2) (M n)`
     for every static coalition `I`.
   * `bcrOT1NCompose_indistinguishableWithin_of_statistical`: composing `bcrOT1NProtocol` with any
     statistically `ε n`-secure single-transfer protocol `Sub n` yields advantage at most
     `(k n + 1) * ε n` over arbitrary `{Resource, Within}`.
2. **Plain-model Rabin-OT compilation (`M = Bool`):**
   * `bcrOT1NRabinOTProtocol`, `bcrOT1NRabinOT_indistinguishableWithin`, and
     `negligible_bcrOT1NRabinOT_advantage`: replacing each `otSpec Bool` call with
     `crepeauOTProtocol r` compiles 1-out-of-`(k + 2)` bit OT to `3 * r * (k + 1)` Rabin-OT calls
     in `rabinOTWorld` with advantage at most `(k + 1) * (2 * exp (-r / 6))`, negligible in `r`.
3. **Plain-model Fair-Coin DDH-OT compilation (`M = Bool`, `noOracleWorld`):**
   * `bcrOT1NDDHProbProtocol` and `bcrOT1NDDHProbSim`: composes `bcrOT1NProtocol k Bool` with
     `bitOTOfGroupOT (F.generator d)` and `F.ddhOTProbProtocol nSec d` down to `noOracleWorld`.
   * `bcrOT1NDDHProb_of_ddhControlWithin`: concrete finite-control transfer from
     `F.WithinDDHControl` (`εDDH`) to `WithinOT1NDDHControl` with error
     `bcrOT1NDDHConcreteBound I k εDDH nSec (samplePrepareControlProfile ...)`, matching
     `0` at `I = ∅` and `I = Finset.univ`, `(k + 1) * (2 / 2 ^ nSec)` at `I = {0}`, and
     `(k + 1) * εDDH + (k + 1) * (14 / 2 ^ nSec)` at `I = {1}`.
   * `bcrOT1NDDHProb_sender_indistinguishableWithin`, `negligible_bcrOT1NDDHProb_sender`, and
     `bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin`: unconditional `{0}` statistical
     and `{∅, Finset.univ}` `0`-error bounds without `DDH`.
   * `bcrOT1NDDHProb_negligible_of_ddh` and `bcrOT1NDDHProb_negligible_of_ddhControlWithin`:
     asymptotic plain-model security under `F.DDH setup` and negligible finite-control `DDH`.
4. **Tightness and necessity separations:**
   * `bcrZeroMaskOT1NProtocol` and `not_bcrZeroMaskOT1N_indistinguishableWithin`: dropping the
     sender's random masks leaks `m 1` on `idx = 0` (`k ≥ 1`, `[Nontrivial M]`), giving advantage
     `≥ 1 / 2` against every simulator.
   * `advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one` and
     `not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin`: using zero generator `(0 : G)`
     gives exact advantage `1` against every simulator and coalition.
   * `otBiasedWorld` and `advantage_bcrOT1N_otBiasedWorld_eq`: an `otWorld Bool` perturbation of
     exact `CloseTo` distance `δ ∈ [0, 1]` yields exact advantage `δ`, matching the
     `(k + 1) * δ` perturbation bound tightly at `k = 0`.

## Scope and modeling boundaries

* Results in Sections 1, 2, and 4 quantify over unrestricted `noncomputable` `ProbComp`
  coalition simulators (`bcrOT1NSim`, `crepeauOTSim`). Section 3's computational bounds apply for
  fixed `k : ℕ` using finite-state step polynomial-time certificates for `bcrOT1NProtocol k Bool`,
  yielding `WithinOT1NDDHControl` concrete bounds and `setupSemiHonestAdvantage` negligibility.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.bcrOT1NRealGame`, `Cslib.Crypto.Protocols.MPC.bcrOT1NIdealGame`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NComposeRealGame`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NComposeIdealGame`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NRabinOTProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NRabinOTSim`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NInEnc`, `Cslib.Crypto.Protocols.MPC.bcrOT1NCoinsEnc`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NOutEnc`, `Cslib.Crypto.Protocols.MPC.bcrOT1NOuterMsgEnc`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProbProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProbSim`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHConcreteBound`,
  `Cslib.Crypto.Protocols.MPC.WithinOT1NDDHControl`
* `Cslib.Crypto.Protocols.MPC.bcrZeroMaskOT1NProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrZeroMaskTestDist`
* `Cslib.Crypto.Protocols.MPC.bcrZeroGenInput`, `Cslib.Crypto.Protocols.MPC.bcrZeroGenDist`
* `Cslib.Crypto.Protocols.MPC.otBiasedWorld`

## Main results

* `Cslib.Crypto.Protocols.MPC.bcrOT1N_worldPerturbation_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NCompose_indistinguishableWithin_of_statistical`
* `Cslib.Crypto.Protocols.MPC.oracleRounds_bcrOT1NRabinOTSchedule`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NRabinOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.negligible_bcrOT1NRabinOT_advantage`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_sender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.negligible_bcrOT1NDDHProb_sender`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_negligible_of_ddh`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_negligible_of_ddhControlWithin`
* `Cslib.Crypto.Protocols.MPC.not_bcrZeroMaskOT1N_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.closeTo_otWorld_otBiasedWorld`,
  `Cslib.Crypto.Protocols.MPC.advantage_bcrOT1N_otBiasedWorld_eq`,
  `Cslib.Crypto.Protocols.MPC.not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt`

## References

* [G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-nothing disclosure of
  secrets*][BrassardCrepeauRobert1987], CRYPTO '86, LNCS 263, 1987.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004, Sections 7.3 and 7.5.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 3.11.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM Probability.ControlTime
open scoped ENNReal NNReal

/-! ### 1. Oracle-world perturbation and statistical `otSpec` compilation -/

/-- Real joint distinguishing game for `bcrOT1NProtocol (k n) (M n)` in oracle world `W n`. -/
@[expose] noncomputable def bcrOT1NRealGame (k : ℕ → ℕ) (M : ℕ → Type)
    [∀ n, AddCommGroup (M n)] [∀ n, Fintype (M n)] (W : (n : ℕ) → MultiOracleWorld (otSpec (M n)))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ()) (BCRCoins (k n) (M n))
        (seqBatchOTSchedule (k n + 1) (M n)) i) ×
      ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((bcrOT1NProtocol (k n) (M n)).realJoint (W n) I (x n)).bind fun r => ProbComp.eval (D n r)

/-- Ideal joint distinguishing game for `ot1NFunctionality (k n + 2) (M n)` with `bcrOT1NSim`. -/
@[expose] noncomputable def bcrOT1NIdealGame (k : ℕ → ℕ) (M : ℕ → Type)
    [∀ n, AddCommGroup (M n)] [∀ n, Fintype (M n)] (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ()) (BCRCoins (k n) (M n))
        (seqBatchOTSchedule (k n + 1) (M n)) i) ×
      ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I)
    (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Oracle-world perturbation bound for `bcrOT1NProtocol`**: any world `W n` within `δ n`
statistical distance per OT call induces semi-honest advantage at most `(k n + 1) * δ n`. -/
theorem bcrOT1N_worldPerturbation_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Fintype (M n)]
    (W : (n : ℕ) → MultiOracleWorld (otSpec (M n))) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (otWorld (M n) op q))
      (ProbComp.eval (W n op q)) (δ n : ℝ≥0∞))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ()) (BCRCoins (k n) (M n))
          (seqBatchOTSchedule (k n + 1) (M n)) i) ×
        ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (bcrOT1NIdealGame k M I x) (bcrOT1NRealGame k M W I x)
      Within (fun n _ => ((k n + 1 : ℕ) : ℝ≥0) * δ n) := by
  intro n _ D _
  rw [bcrOT1NIdealGame, bcrOT1NRealGame, ← ProbComp.eval_bind]
  have h0 : semiHonestAdvantage (bcrOT1NProtocol (k n) (M n)) (otWorld (M n))
      (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I) (x n) (D n) = 0 :=
    (perfectSemiHonestPrivate_bcrOT1N (k n) (M n)).semiHonestAdvantage_eq_zero I (x n) (D n)
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (bcrOT1NProtocol (k n) (M n))
    (otWorld (M n)) (W n) (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I)
    (x n) (D n) (hclose n)
  rw [h0, zero_add, oracleRounds_seqBatchOTSchedule] at hle
  exact hle

/-- Real joint distinguishing game for `(bcrOT1NProtocol (k n) (M n)).compose fun _ => Sub n`. -/
@[expose] noncomputable def bcrOT1NComposeRealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Fintype (M n)]
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (BCRCoins (k n) (M n))
          (seqBatchOTSchedule (k n + 1) (M n)))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n + 1) (M n))) i) ×
      ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (((bcrOT1NProtocol (k n) (M n)).compose fun _ => Sub n).realJoint (W₂ n) I (x n)).bind fun r =>
    ProbComp.eval (D n r)

/-- Ideal joint distinguishing game for `(bcrOT1NProtocol (k n) (M n)).compose fun _ => Sub n`
with `composeSim`. -/
@[expose] noncomputable def bcrOT1NComposeIdealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Fintype (M n)]
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (BCRCoins (k n) (M n))
          (seqBatchOTSchedule (k n + 1) (M n)))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n + 1) (M n))) i) ×
      ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (ot1NFunctionality (k n + 2) (M n)) I
    (composeSim (bcrOT1NProtocol (k n) (M n)) (bcrOT1NSim (k n) (M n) I) (fun _ => S₂ n))
    (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Statistical single-transfer substitution for `bcrOT1NProtocol`**: when every test against
`Sub n` has semi-honest advantage at most `ε n`, substituting `Sub n` yields
`Game.IndistinguishableWithin` advantage at most `(k n + 1) * ε n`. -/
theorem bcrOT1NCompose_indistinguishableWithin_of_statistical {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type} (k : ℕ → ℕ) (M : ℕ → Type) [∀ n, AddCommGroup (M n)]
    [∀ n, Fintype (M n)] (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (M n)) J (S₂ n J) q d ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (BCRCoins (k n) (M n))
            (seqBatchOTSchedule (k n + 1) (M n)))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n + 1) (M n))) i) ×
        ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (bcrOT1NComposeIdealGame k M S₂ I x)
      (bcrOT1NComposeRealGame k M W₂ Sub I x) Within (fun n _ => ((k n + 1 : ℕ) : ℝ≥0) * ε n) := by
  intro n _ D _
  rw [bcrOT1NComposeIdealGame, bcrOT1NComposeRealGame, ← ProbComp.eval_bind]
  have hle := semiHonestAdvantage_compose_le_add_mul (bcrOT1NProtocol (k n) (M n)) (otWorld (M n))
    (W₂ n) (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I) (fun _ => Sub n)
    (fun _ => S₂ n) (ε n) (fun _ J q d => hε n J q d) (x n) (D n)
  have h0 : semiHonestAdvantage (bcrOT1NProtocol (k n) (M n)) (otWorld (M n))
      (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I) (x n)
      (composeDistinguisher (bcrOT1NProtocol (k n) (M n)) (fun _ => S₂ n) I (x n) (D n)) = 0 :=
    (perfectSemiHonestPrivate_bcrOT1N (k n) (M n)).semiHonestAdvantage_eq_zero I (x n) _
  rw [h0, zero_add, oracleRounds_seqBatchOTSchedule] at hle
  exact hle

/-! ### 2. Plain-model Rabin-OT instantiation (`M = Bool`) -/

/-- 1-out-of-`(k + 2)` bit OT compiled to `rabinOTWorld` via `crepeauOTProtocol r`. -/
@[expose] noncomputable def bcrOT1NRabinOTProtocol (k r : ℕ) :=
  (bcrOT1NProtocol k Bool).compose fun _ => crepeauOTProtocol r

/-- Composed coalition simulator for `bcrOT1NRabinOTProtocol k r`. -/
@[expose] noncomputable def bcrOT1NRabinOTSim (k r : ℕ) (I : Finset (Fin 2)) :=
  composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I) fun _ => crepeauOTSim r

/-- `bcrOT1NRabinOTProtocol k r` makes `3 * r * (k + 1)` Rabin-OT oracle calls. -/
@[simp] theorem oracleRounds_bcrOT1NRabinOTSchedule (k r : ℕ) :
    (Schedule.compose (fun _ => crepeauOTSchedule r) (seqBatchOTSchedule (k + 1) Bool)).oracleRounds
      = 3 * r * (k + 1) := by
  rw [Schedule.oracleRounds_compose_const _ _ (3 * r)
      (fun _ => oracleRounds_crepeauOTSchedule r),
    oracleRounds_seqBatchOTSchedule]

/-- Concrete statistical `Game.IndistinguishableWithin` bound for `bcrOT1NRabinOTProtocol` in
`rabinOTWorld`: `(k n + 1) * (2 * exp (-r n / 6))` over arbitrary `{Resource, Within}`. -/
theorem bcrOT1NRabinOT_indistinguishableWithin {Resource : Type*} (k r : ℕ → ℕ)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) Bool).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k n + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ => CrepeauCoins (r n)) (BCRCoins (k n) Bool)
            (seqBatchOTSchedule (k n + 1) Bool))
          (Schedule.compose (fun _ => crepeauOTSchedule (r n))
            (seqBatchOTSchedule (k n + 1) Bool)) i) ×
        ((i : Fin 2) → (ot1NSpec (k n + 2) Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (bcrOT1NComposeIdealGame k (fun _ => Bool) (fun n => crepeauOTSim (r n)) I x)
      (bcrOT1NComposeRealGame k (fun _ => Bool) (fun _ => rabinOTWorld)
        (fun n => crepeauOTProtocol (r n)) I x)
      Within
      (fun n _ => ((k n + 1 : ℕ) : ℝ≥0) * Real.toNNReal (2 * Real.exp (-(r n : ℝ) / 6))) := by
  refine bcrOT1NCompose_indistinguishableWithin_of_statistical k (fun _ => Bool)
    (fun _ => rabinOTWorld) (fun n => crepeauOTProtocol (r n)) (fun n => crepeauOTSim (r n)) I x
    (fun n => Real.toNNReal (2 * Real.exp (-(r n : ℝ) / 6))) (fun n J q d => ?_) Within
  exact NNReal.coe_le_coe.mp <|
    (semiHonestAdvantage_crepeauOT_le (r n) J q d).trans_eq
      (Real.coe_toNNReal _ (by positivity)).symm

/-- Asymptotic statistical negligibility in `r` for `bcrOT1NRabinOTProtocol k r` in `rabinOTWorld`,
for fixed `k` and arbitrary distinguisher family `D`. -/
theorem negligible_bcrOT1NRabinOT_advantage (k : ℕ) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (D : (r : ℕ) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => CrepeauCoins r) (BCRCoins k Bool)
          (seqBatchOTSchedule (k + 1) Bool))
        (Schedule.compose (fun _ => crepeauOTSchedule r) (seqBatchOTSchedule (k + 1) Bool)) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) :
    Negligible fun r =>
      semiHonestAdvantage (bcrOT1NRabinOTProtocol k r) rabinOTWorld (ot1NFunctionality (k + 2) Bool)
        I (bcrOT1NRabinOTSim k r I) x (D r) := by
  have hle : ∀ r,
      semiHonestAdvantage (bcrOT1NRabinOTProtocol k r) rabinOTWorld
        (ot1NFunctionality (k + 2) Bool) I (bcrOT1NRabinOTSim k r I) x (D r) ≤
      ((k + 1 : ℕ) : ℝ≥0) * Real.toNNReal (2 * Real.exp (-(r : ℝ) / 6)) := by
    intro r
    have hg := bcrOT1NRabinOT_indistinguishableWithin (fun _ => k) (fun m => m) I (fun _ => x)
      (fun _ (_ : Unit) _ => True) r () D trivial
    rwa [bcrOT1NComposeIdealGame, bcrOT1NComposeRealGame, ← ProbComp.eval_bind] at hg
  have hgeo : Negligible fun r : ℕ => (Real.toNNReal (Real.exp (-1 / 6))) ^ r :=
    negligible_geometric (Real.toNNReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hle' : ∀ r,
      semiHonestAdvantage (bcrOT1NRabinOTProtocol k r) rabinOTWorld
        (ot1NFunctionality (k + 2) Bool) I (bcrOT1NRabinOTSim k r I) x (D r) ≤
      (2 * ((k + 1 : ℕ) : ℝ≥0)) * (Real.toNNReal (Real.exp (-1 / 6))) ^ r := fun r => by
    refine (hle r).trans_eq ?_
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hr : Real.exp (-(r : ℝ) / 6) = Real.exp (-1 / 6) ^ r := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hr]
    ring
  negligible using hle'

/-! ### 3. Plain-model Fair-Coin DDH-OT compilation (`M = Bool`, `noOracleWorld`) -/

/-- Canonical word encodings for inputs of `bcrOT1NProtocol k Bool`: `Fin (k + 2) → Bool` at sender
party `0` and `Fin (k + 2)` at receiver party `1`. -/
@[expose] def bcrOT1NInEnc (k : ℕ) :
    (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i ↪ List Bool :=
  Fin.cases (motive := fun i => (ot1NSpec (k + 2) Bool).Query () i ↪ List Bool)
    (encFinFn (k + 2) encBool) (fun _ => encFinEnum (Fin (k + 2)))

/-- Canonical word encodings for private coins of `bcrOT1NProtocol k Bool`: `Fin k → Bool` at
sender party `0` and `Unit` at receiver party `1`. -/
@[expose] def bcrOT1NCoinsEnc (k : ℕ) : (i : Fin 2) → BCRCoins k Bool i ↪ List Bool :=
  Fin.cases (motive := fun i => BCRCoins k Bool i ↪ List Bool)
    (encFinFn k encBool) (fun _ => encUnit)

/-- Canonical word encodings for outputs of `bcrOT1NProtocol k Bool`: `Unit` at party `0` and
`Bool` at party `1`. -/
@[expose] def bcrOT1NOutEnc (k : ℕ) :
    (i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i ↪ List Bool :=
  Fin.cases (motive := fun i => (ot1NSpec (k + 2) Bool).Answer () i ↪ List Bool)
    encUnit (fun _ => encBool)

/-- Canonical empty outer-message encodings for `seqBatchOTSchedule (k + 1) Bool`. -/
@[expose] def bcrOT1NOuterMsgEnc (k : ℕ) :
    (seqBatchOTSchedule (k + 1) Bool).OuterMessageEncodings :=
  Schedule.OuterMessageEncodings.ofReplicateOracle (spec := otSpec Bool) ()
    (Function.Embedding.refl (Fin 2)) (k + 1)

private theorem isPPTOn_bcrSampleCoins (k : ℕ) (i : Fin 2) :
    IsPPTOn encUnit (bcrOT1NCoinsEnc k i) (fun _ => (bcrOT1NProtocol k Bool).sampleCoins i) := by
  fin_cases i
  · have hk : IsPPTOn encUnit (encBitString k) (fun _ : Unit => ProbComp.uniform (BitString k)) :=
      isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const k).uniformBitString
    refine (hk.map (ComputableInPolyTime.of_finite (encIn := encBitString k)
      (encOut := bcrOT1NCoinsEnc k 0) (fun f : BitString k => (f : BCRCoins k Bool 0)))).congr
      fun _ => ?_
    dsimp only [bcrOT1NProtocol, bcrSampleCoins]
    exact (ProbComp.eval_map _ _).trans (PMF.map_id _)
  · change IsPPTOn encUnit encUnit (fun _ : Unit => pure ())
    realize_ppt

private theorem finite_otOutBool (a : Fin 2) : Finite (OTOut Bool a) := by
  rcases a with ⟨_ | _ | a, ha⟩
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Bool)
  · omega

private theorem finite_bcrState (k : ℕ) (i : Fin 2) :
    Finite ((ot1NSpec (k + 2) Bool).Query () i × BCRCoins k Bool i) := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact inferInstanceAs (Finite ((Fin (k + 2) → Bool) × (Fin k → Bool)))
  · exact inferInstanceAs (Finite (Fin (k + 2) × Unit))
  · omega

private theorem otBoolStepsPolyTime_seqOTSteps {Out : Fin 2 → Type} (k : ℕ)
    {State : Fin 2 → Type} (hfin : ∀ i, Finite (State i))
    (encState : (i : Fin 2) → State i ↪ List Bool) (encOut : (i : Fin 2) → Out i ↪ List Bool)
    (query : Fin k → (s : Fin 2) → State s → OTIn Bool s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut Bool s) → Out s) :
    OTBoolStepsPolyTime encState encOut
      (Schedule.OuterMessageEncodings.ofReplicateOracle (spec := otSpec Bool) ()
        (Function.Embedding.refl (Fin 2)) k)
      (seqOTSteps k query output) := by
  induction k generalizing State with
  | zero => exact fun i => ComputableInPolyTime.of_finite _
  | succ k ih =>
    refine ⟨fun s => ComputableInPolyTime.of_finite _, ?_⟩
    refine ih (fun i => ?_) _ _ _
    have : Finite (State i) := hfin i
    have : ∀ a, Finite (OTOut Bool a) := finite_otOutBool
    exact inferInstance

/-- Plain-model fair-coin DDH compilation of `bcrOT1NProtocol k Bool` over `PrimeOrderGroupFamily`
`F`. -/
@[expose] noncomputable def bcrOT1NDDHProbProtocol (F : PrimeOrderGroupFamily) (nSec : ℕ)
    (d : F.Desc) (k : ℕ) :=
  ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d)).compose fun _ =>
    F.ddhOTProbProtocol nSec d

/-- Composed all-coalition simulator for `bcrOT1NDDHProbProtocol F nSec d k`. -/
@[expose] noncomputable def bcrOT1NDDHProbSim (F : PrimeOrderGroupFamily) (nSec : ℕ)
    (d : F.Desc) (k : ℕ) (I : Finset (Fin 2)) :=
  composeSim ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d))
    (composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
      fun _ => bitOTOfGroupOTSim (F.generator d))
    fun _ => F.ddhOTProbSimAll nSec d

/-- Exact coalition-dependent concrete error surface for `bcrOT1NDDHProbProtocol`. -/
@[expose] noncomputable def bcrOT1NDDHConcreteBound (I : Finset (Fin 2)) (k : ℕ)
    (εDDH : ℕ → ControlProfile → ℝ≥0) (nSec : ℕ) (B : ControlProfile) : ℝ≥0 :=
  if I = {1} then
    ((k + 1 : ℕ) : ℝ≥0) * εDDH nSec B + ((k + 1 : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
  else if I = {0} then
    ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)
  else
    0

/-- `seqBatchOTSchedule k M` preserves party slots in every oracle round. -/
theorem allReflOracleRounds_seqBatchOTSchedule (k : ℕ) (M : Type) :
    AllReflOracleRounds (seqBatchOTSchedule k M) :=
  allReflOracleRounds_replicate_refl (spec := otSpec M) k () (Function.Embedding.refl (Fin 2))
    fun _ => rfl

/-- Receiver-corrupted OT rounds of `seqBatchOTSchedule k Bool` against `{1}` have count `k`. -/
@[simp] theorem receiverOracleRounds_seqBatchOTSchedule_one (k : ℕ) :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (seqBatchOTSchedule k Bool)).card = k := by
  have h := receiverOracleRounds_of_allReflOracleRounds
    (allReflOracleRounds_seqBatchOTSchedule k Bool) ({1} : Finset (Fin 2))
  simp [h, oracleRounds_seqBatchOTSchedule]

/-- Sender-corrupted OT rounds of `seqBatchOTSchedule k Bool` against `{1}` equal `∅`. -/
@[simp] theorem senderOracleRounds_seqBatchOTSchedule_one (k : ℕ) :
    senderOracleRounds ({1} : Finset (Fin 2)) (seqBatchOTSchedule k Bool) = ∅ := by
  ext j
  simp only [senderOracleRounds, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
    iff_false, not_and]
  intro hj
  rw [nthOracleSubCoalition_of_allReflOracleRounds (allReflOracleRounds_seqBatchOTSchedule k Bool)
    ({1} : Finset (Fin 2)) j]
  simp only [hj, ↓reduceIte]
  decide

/-- Receiver-corrupted OT rounds of `seqBatchOTSchedule k Bool` against `{0}` equal `∅`. -/
@[simp] theorem receiverOracleRounds_seqBatchOTSchedule_zero (k : ℕ) :
    receiverOracleRounds ({0} : Finset (Fin 2)) (seqBatchOTSchedule k Bool) = ∅ := by
  rw [receiverOracleRounds_of_allReflOracleRounds (allReflOracleRounds_seqBatchOTSchedule k Bool)
    ({0} : Finset (Fin 2))]
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  simp [hne]

/-- Sender-corrupted OT rounds of `seqBatchOTSchedule k Bool` against `{0}` have count `k`. -/
@[simp] theorem senderOracleRounds_seqBatchOTSchedule_zero (k : ℕ) :
    (senderOracleRounds ({0} : Finset (Fin 2)) (seqBatchOTSchedule k Bool)).card = k := by
  have heq : senderOracleRounds ({0} : Finset (Fin 2)) (seqBatchOTSchedule k Bool) =
      Finset.range k := by
    ext j
    simp only [senderOracleRounds, Finset.mem_filter, Finset.mem_range,
      oracleRounds_seqBatchOTSchedule, and_iff_left_iff_imp]
    intro hj
    rw [nthOracleSubCoalition_of_allReflOracleRounds (allReflOracleRounds_seqBatchOTSchedule k Bool)
      ({0} : Finset (Fin 2)) j]
    simp [oracleRounds_seqBatchOTSchedule, hj]
  rw [heq, Finset.card_range]

/-- Finite-control adversary predicate for `bcrOT1NDDHProbProtocol` (`WithinGMWControl`). -/
abbrev WithinOT1NDDHControl (F : PrimeOrderGroupFamily) (k : ℕ) (I : Finset (Fin 2)) :=
  WithinGMWControl F (bcrOT1NInEnc k) (bcrOT1NCoinsEnc k) (bcrOT1NOutEnc k)
    (bcrOT1NOuterMsgEnc k) I

private theorem bcrOT1N_bitOT_ideal_eq_real (F : PrimeOrderGroupFamily) (k : ℕ)
    (I : Finset (Fin 2)) (d : F.Desc) (x : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i) :
    (idealJoint (ot1NFunctionality (k + 2) Bool) I
      (composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
        fun _ => bitOTOfGroupOTSim (F.generator d)) x).eval =
      ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d)).realJoint
        (otWorld (F.Carrier d)) I x :=
  (perfectSemiHonestPrivate_bcrOT1N k Bool).compose
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT (F.generator_ne_zero d)) I x

/-- **Finite-control concrete DDH transfer for `bcrOT1NDDHProbProtocol`**: lifts any
`WithinDDHControl F` bound `εDDH` to `WithinOT1NDDHControl F k I` across all four coalitions
`I ∈ {∅, {0}, {1}, Finset.univ}` with zero constructed-reduction premises. -/
theorem bcrOT1NDDHProb_of_ddhControlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (k : ℕ) (I : Finset (Fin 2))
    {x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi (bcrOT1NInEnc k))) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (gmwSetupIdealGame setup I (fun nSec d => bcrOT1NDDHProbSim F nSec d k I)
          (fun _ => ot1NFunctionality (k + 2) Bool) x)
        (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d k)
          (fun _ => noOracleWorld) I x)
        (WithinOT1NDDHControl F k I)
        (fun nSec B => bcrOT1NDDHConcreteBound I k εDDH nSec
          (samplePrepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hbase⟩ :=
    gmwDDHOTProb_compose_of_ddhControlWithin hDDH (bcrOT1NProtocol k Bool) (bcrOT1NInEnc k)
      (bcrOT1NCoinsEnc k) (bcrOT1NOutEnc k) (bcrOT1NOuterMsgEnc k)
      (isPPTOn_bcrSampleCoins k)
      (otBoolStepsPolyTime_seqOTSteps (k + 1) (finite_bcrState k) _ (bcrOT1NOutEnc k)
        bcrQuery bcrOutput)
      (ot1NFunctionality (k + 2) Bool) I
      (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
        fun _ => bitOTOfGroupOTSim (F.generator d))
      hx (fun nSec d => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d))
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun nSec B D hD => ?_⟩
  by_cases h1 : I = {1}
  · subst h1
    simpa [bcrOT1NDDHConcreteBound, bcrOT1NDDHProbProtocol, bcrOT1NDDHProbSim,
      receiverOracleRounds_seqBatchOTSchedule_one, senderOracleRounds_seqBatchOTSchedule_one,
      mul_div_assoc] using hbase nSec B D hD
  · have hbound := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (k + 1)
      (fun d => (bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d))
      (fun _ => ot1NFunctionality (k + 2) Bool) I
      (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
        fun _ => bitOTOfGroupOTSim (F.generator d))
      x (fun d _ => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d))
      (fun d => by
        rw [Schedule.oracleRounds_compose_const _ _ 1 fun _ => oracleRounds_seqBatchOTSchedule 1 _,
          oracleRounds_seqBatchOTSchedule, one_mul])
      (fun d => allReflOracleRounds_compose (allReflOracleRounds_seqBatchOTSchedule (k + 1) Bool)
        fun _ => allReflOracleRounds_seqBatchOTSchedule 1 (F.Carrier d)) D
    simp only [h1, ↓reduceIte] at hbound
    change setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
      (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
      (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) ≤ _
    simpa [bcrOT1NDDHConcreteBound, bcrOT1NDDHProbProtocol, bcrOT1NDDHProbSim, h1] using hbound

/-- **Unconditional corrupted-sender statistical security (`{0}`)** for
`bcrOT1NDDHProbProtocol`: advantage at most `(k + 1) * (2 / 2 ^ nSec)` against arbitrary
unbounded distinguishers (`Resource`, `Within`), with no `DDH` assumption. -/
theorem bcrOT1NDDHProb_sender_indistinguishableWithin {Resource : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (k : ℕ)
    (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (Within : ℕ → Resource →
      (ℕ → (d : F.Desc) →
        ((i : ({0} : Finset (Fin 2))) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
            (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
              (seqBatchOTSchedule (k + 1) Bool))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool))) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (gmwSetupIdealGame setup {0} (fun nSec d => bcrOT1NDDHProbSim F nSec d k {0})
        (fun _ => ot1NFunctionality (k + 2) Bool) x)
      (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) {0} x)
      Within (fun nSec _ => ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)) := by
  intro nSec _ D _
  have hbound := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (k + 1)
    (fun d => (bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d))
    (fun _ => ot1NFunctionality (k + 2) Bool) {0}
    (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool {0})
      fun _ => bitOTOfGroupOTSim (F.generator d))
    x (fun d _ => bcrOT1N_bitOT_ideal_eq_real F k {0} d (x nSec d))
    (fun d => by
      rw [Schedule.oracleRounds_compose_const _ _ 1 fun _ => oracleRounds_seqBatchOTSchedule 1 _,
        oracleRounds_seqBatchOTSchedule, one_mul])
    (fun d => allReflOracleRounds_compose (allReflOracleRounds_seqBatchOTSchedule (k + 1) Bool)
      fun _ => allReflOracleRounds_seqBatchOTSchedule 1 (F.Carrier d)) D
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  simp only [hne, ↓reduceIte] at hbound
  exact hbound

/-- Asymptotic `{0}` statistical negligibility of `bcrOT1NDDHProbProtocol` in `nSec`. -/
theorem negligible_bcrOT1NDDHProb_sender (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (k : ℕ) (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ((i : ({0} : Finset (Fin 2))) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) {0}
        (fun d => bcrOT1NDDHProbSim F nSec d k {0}) (x nSec) (D nSec) := by
  have hle : ∀ nSec,
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) {0}
        (fun d => bcrOT1NDDHProbSim F nSec d k {0}) (x nSec) (D nSec) ≤
      ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) :=
    fun nSec => bcrOT1NDDHProb_sender_indistinguishableWithin F setup k x
      (fun _ (_ : Unit) _ => True) nSec () D trivial
  negligible using hle

/-- **Unconditional `0`-error privacy at `I = ∅` and `I = Finset.univ`** for
`bcrOT1NDDHProbProtocol` over arbitrary distinguishers (`Resource`, `Within`), with no `DDH`
assumption. -/
theorem bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin {Resource : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (k : ℕ) {I : Finset (Fin 2)}
    (hI : I = ∅ ∨ I = Finset.univ)
    (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (Within : ℕ → Resource →
      (ℕ → (d : F.Desc) →
        ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
            (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
              (seqBatchOTSchedule (k + 1) Bool))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool))) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (gmwSetupIdealGame setup I (fun nSec d => bcrOT1NDDHProbSim F nSec d k I)
        (fun _ => ot1NFunctionality (k + 2) Bool) x)
      (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) I x)
      Within (fun _ _ => 0) := by
  intro nSec _ D _
  have hbound := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (k + 1)
    (fun d => (bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d))
    (fun _ => ot1NFunctionality (k + 2) Bool) I
    (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
      fun _ => bitOTOfGroupOTSim (F.generator d))
    x (fun d _ => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d))
    (fun d => by
      rw [Schedule.oracleRounds_compose_const _ _ 1 fun _ => oracleRounds_seqBatchOTSchedule 1 _,
        oracleRounds_seqBatchOTSchedule, one_mul])
    (fun d => allReflOracleRounds_compose (allReflOracleRounds_seqBatchOTSchedule (k + 1) Bool)
      fun _ => allReflOracleRounds_seqBatchOTSchedule 1 (F.Carrier d)) D
  have hne1 : I ≠ {1} := by rcases hI with rfl | rfl <;> decide
  have hne0 : I ≠ {0} := by rcases hI with rfl | rfl <;> decide
  simp only [hne1, hne0, ↓reduceIte] at hbound
  exact hbound

/-- **Asymptotic plain-model security under `F.DDH setup`**: for fixed `k` and any uniform
strict-PPT distinguisher on `encDDHOTComposedGuessInput`, `bcrOT1NDDHProbProtocol` has
`Negligible` setup-averaged semi-honest advantage for every static coalition `I`. -/
theorem bcrOT1NDDHProb_negligible_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) (k : ℕ) (I : Finset (Fin 2))
    {x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi (bcrOT1NInEnc k)))
    {D : ℕ → (d : F.Desc) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (fun _ => bcrOT1NInEnc k)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule (k + 1) Bool)
          (bcrOT1NCoinsEnc k))
        (fun _ => bcrOT1NOutEnc k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule (k + 1) Bool) (bcrOT1NOuterMsgEnc k)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
        (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) := by
  exact DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb hDDH
    (bcrOT1NProtocol k Bool) (bcrOT1NInEnc k) (bcrOT1NCoinsEnc k) (bcrOT1NOutEnc k)
    (bcrOT1NOuterMsgEnc k) (isPPTOn_bcrSampleCoins k)
    (otBoolStepsPolyTime_seqOTSteps (k + 1) (finite_bcrState k) _ (bcrOT1NOutEnc k)
      bcrQuery bcrOutput)
    (ot1NFunctionality (k + 2) Bool) I
    (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
      fun _ => bitOTOfGroupOTSim (F.generator d))
    hx (fun nSec d => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d)) hD

/-- Recover asymptotic security of `bcrOT1NDDHProbProtocol` from concrete `WithinDDHControl`
bounds that are negligible on every polynomial step schedule. -/
theorem bcrOT1NDDHProb_negligible_of_ddhControlWithin {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (k : ℕ) (I : Finset (Fin 2))
    {x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi (bcrOT1NInEnc k)))
    {D : ℕ → (d : F.Desc) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (fun _ => bcrOT1NInEnc k)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule (k + 1) Bool)
          (bcrOT1NCoinsEnc k))
        (fun _ => bcrOT1NOutEnc k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule (k + 1) Bool) (bcrOT1NOuterMsgEnc k)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
        (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) :=
  bcrOT1NDDHProb_negligible_of_ddh (F.ddh_of_controlWithin hDDH hneg) k I hx hD

/-! ### 4. Tightness and necessity separations -/

/-- Zero-randomness variant of `bcrOT1NProtocol k M`: the sender uses deterministic `0` masks
instead of uniform `Fin k → M`. -/
@[expose] noncomputable def bcrZeroMaskOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M]
    [Fintype M] :
    Protocol 2 (otSpec M) (seqBatchOTSchedule (k + 1) M) ((ot1NSpec (k + 2) M).Query ())
      (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) where
  sampleCoins i := pure (Fin.cases (motive := BCRCoins k M) (fun _ => (0 : M)) (fun _ => ()) i)
  steps := (bcrOT1NProtocol k M).steps

/-- Distinguisher against `{1}` reading the receiver's second OT answer (`round 1`) and testing
whether it equals `0`. -/
@[expose] def bcrZeroMaskTestDist (k : ℕ) (M : Type) [DecidableEq M] [Zero M] :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M)
        (seqBatchOTSchedule (k + 2) M) i) ×
    ((i : Fin 2) → (ot1NSpec (k + 3) M).Answer () i) → ProbComp Bool :=
  fun ⟨views, _⟩ =>
    let v1 : PartyView ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M)
        (seqBatchOTSchedule (k + 2) M) 1 := views ⟨1, by decide⟩
    let ⟨_r0, r1, _rest⟩ := v1.received
    pure (decide ((show M from r1 1 rfl) = 0))

private def bcrZeroMaskInput {k : ℕ} {M : Type} [Zero M] (v : M) :
    (i : Fin 2) → (ot1NSpec (k + 3) M).Query () i :=
  Fin.cases (motive := (ot1NSpec (k + 3) M).Query ())
    (fun j : Fin (k + 3) => if j.val = 1 then v else 0) (fun _ => (0 : Fin (k + 3)))

private theorem realJoint_bcrZeroMaskTestDist {k : ℕ} {M : Type} [AddCommGroup M] [Fintype M]
    [DecidableEq M] (v : M) :
    ((bcrZeroMaskOT1NProtocol (k + 1) M).realJoint (otWorld M) {1}
      (bcrZeroMaskInput v)).bind (fun r => ProbComp.eval (bcrZeroMaskTestDist k M r)) =
      PMF.pure (decide (v = 0)) := by
  let c0 : (i : Fin 2) → BCRCoins (k + 1) M i :=
    Fin.cases (motive := BCRCoins (k + 1) M) (fun _ => (0 : M)) (fun _ => ())
  let x := bcrZeroMaskInput (k := k) v
  rw [Protocol.realJoint, Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (bcrZeroMaskOT1NProtocol (k + 1) M).sampleCoins) =
      PMF.pure c0 := by
    dsimp only [bcrZeroMaskOT1NProtocol]
    exact ProbComp.eval_pi_pure c0
  have hsteps : (bcrZeroMaskOT1NProtocol (k + 1) M).steps =
      seqOTSteps (k + 2) bcrQuery bcrOutput := rfl
  rw [hpi, PMF.pure_bind, hsteps, evalWith_seqOTSteps, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  have hround : otOutputs (fun s => bcrQuery (k := k + 1) 1 s (x s, c0 s)) 1 = v := by
    have hx1 : x 1 = (0 : Fin (k + 3)) := rfl
    have hx0 : x 0 = fun j : Fin (k + 3) => if j.val = 1 then v else 0 := rfl
    have hc0 : c0 0 = fun _ : Fin (k + 1) => (0 : M) := rfl
    change (if bcrReceiverQuery 1 (x 1) then (bcrSenderQuery 1 (x 0) (c0 0)).2
      else (bcrSenderQuery 1 (x 0) (c0 0)).1) = v
    rw [hx1, hx0, hc0]
    simp [bcrReceiverQuery, bcrSenderQuery, bcrPrefixMask]
  change ProbComp.eval (pure (decide ((show M from otOutputs (fun s =>
      bcrQuery (k := k + 1) 1 s (x s, c0 s)) 1) = 0))) =
    PMF.pure (decide (v = 0))
  rw [ProbComp.eval_pure]
  exact congrArg (fun b : M => PMF.pure (decide (b = 0))) hround

/-- **Essentiality of fresh sender randomness (`bcrZeroMaskOT1NProtocol`)**: for `k + 1 ≥ 1` rounds
and any nontrivial `[AddCommGroup M]`, dropping the sender's random masks allows a single
`bcrZeroMaskTestDist` test against `{1}` to distinguish `0` from `c ≠ 0` at `idx = 0`, breaking
ideal simulation against every simulator `S` and every error `< 1 / 2`. -/
theorem not_bcrZeroMaskOT1N_indistinguishableWithin {Resource : Type*} (k : ℕ) (M : Type)
    [AddCommGroup M] [Fintype M] [DecidableEq M] {c : M} (hc : c ≠ 0)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : ({1} : Finset (Fin 2))) →
          PartyView ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M)
            (seqBatchOTSchedule (k + 2) M) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 3) M).Answer () i) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ (fun _ => bcrZeroMaskTestDist k M)) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : CoalitionSimulator (seqBatchOTSchedule (k + 2) M)
        ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M) ((ot1NSpec (k + 3) M).Answer ())
        {1}),
      ∀ x, Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality (k + 3) M) (fun _ => {1}) (fun _ => S)
          (fun _ => x))
        (composeOuterRealGame (fun _ => bcrZeroMaskOT1NProtocol (k + 1) M) (fun _ => otWorld M)
          (fun _ => {1}) (fun _ => x))
        Within ε := by
  rintro ⟨S, hS⟩
  let D : ℕ → _ → ProbComp Bool := fun _ => bcrZeroMaskTestDist k M
  have hideal :
      idealJoint (ot1NFunctionality (k + 3) M) {1} S (bcrZeroMaskInput (k := k) (0 : M)) =
        idealJoint (ot1NFunctionality (k + 3) M) {1} S (bcrZeroMaskInput (k := k) c) := by
    have hrest : ({1} : Finset (Fin 2)).restrict (bcrZeroMaskInput (k := k) (0 : M)) =
        ({1} : Finset (Fin 2)).restrict (bcrZeroMaskInput (k := k) c) := by
      funext i
      rcases i with ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    have hout : ot1NFunctionality (k + 3) M (bcrZeroMaskInput (k := k) (0 : M)) =
        ot1NFunctionality (k + 3) M (bcrZeroMaskInput (k := k) c) := by
      refine congrArg pure (funext fun i => ?_)
      fin_cases i
      · rfl
      · change (0 : M) = 0
        rfl
    dsimp only [idealJoint]
    rw [hrest, hout]
  have hreal0 := realJoint_bcrZeroMaskTestDist (k := k) (0 : M)
  have hrealc := realJoint_bcrZeroMaskTestDist (k := k) c
  have hadv0 := hS (bcrZeroMaskInput (0 : M)) n₀ r₀ D hadm
  have hadvc := hS (bcrZeroMaskInput c) n₀ r₀ D hadm
  dsimp only [composeOuterIdealGame, composeOuterRealGame] at hadv0 hadvc
  rw [ProbComp.eval_bind] at hadv0 hadvc
  have htri :
      Game.advantage
        (((bcrZeroMaskOT1NProtocol (k + 1) M).realJoint (otWorld M) {1}
          (bcrZeroMaskInput (0 : M))).bind fun r => ProbComp.eval (bcrZeroMaskTestDist k M r))
        (((bcrZeroMaskOT1NProtocol (k + 1) M).realJoint (otWorld M) {1}
          (bcrZeroMaskInput c)).bind fun r => ProbComp.eval (bcrZeroMaskTestDist k M r)) ≤
      ε n₀ r₀ + ε n₀ r₀ := by
    refine (Game.advantage_triangle _
      ((ProbComp.eval (idealJoint (ot1NFunctionality (k + 3) M) {1} S
        (bcrZeroMaskInput (0 : M)))).bind fun r => ProbComp.eval (bcrZeroMaskTestDist k M r))
      _).trans (add_le_add ?_ ?_)
    · dsimp only [Game.advantage] at hadv0 ⊢
      exact (nnDist_comm _ _).trans_le hadv0
    · rw [hideal]
      exact hadvc
  rw [hreal0, hrealc] at htri
  have heq1 : Game.advantage (PMF.pure (decide ((0 : M) = 0))) (PMF.pure (decide (c = 0))) = 1 := by
    simp only [Game.advantage, Game.succProbability, PMF.pure_apply]
    exact Subtype.ext (by simp [nnDist, NNReal.dist_eq, hc])
  rw [heq1] at htri
  have htriR := NNReal.coe_le_coe.mpr htri
  have hεR : (ε n₀ r₀ : ℝ) < 1 / 2 := by simpa using NNReal.coe_lt_coe.mpr hε
  simp only [NNReal.coe_add, NNReal.coe_one] at htriR
  linarith

/-- Constant test input `(m := fun _ => false, idx := 0)` for wrong-generator and biased-OT
separations. -/
@[expose] def bcrZeroGenInput (k : ℕ) : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i :=
  Fin.cases (motive := (ot1NSpec (k + 2) Bool).Query ())
    (fun _ => false) (fun _ => (0 : Fin (k + 2)))

/-- Constant-output distinguisher testing whether receiver output bit `r.2 1` is `true`. -/
@[expose] def bcrZeroGenDist {G : Type} (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
      (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool) (seqBatchOTSchedule (k + 1) Bool))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool)) i) ×
    ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool :=
  fun r => pure (r.2 1)

private def bitOTZeroIdealWorld : MultiOracleWorld (otSpec Bool) :=
  fun _ _ => pure (Fin.cases (motive := OTOut Bool) () fun _ => true)

private noncomputable def bitOTZeroIdealSim (G : Type) [Zero G] (J : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) J :=
  fun qI _ => pure fun i =>
    ⟨qI i, (), seqOTReceived 1 i.val fun _ =>
      Fin.cases (motive := OTOut G) () (fun _ => (0 : G)) i.val⟩

private abbrev bcrOutBit {k : ℕ} (y : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) :
    Bool :=
  y 1

private theorem realJoint_bitOTOfGroupOT_zero_eq_idealJoint {G : Type} [Zero G] [DecidableEq G]
    (J : Finset (Fin 2)) (q : (i : Fin 2) → OTIn Bool i) :
    (bitOTOfGroupOT (0 : G)).realJoint (otWorld G) J q =
      ProbComp.eval (idealJoint (bitOTZeroIdealWorld ()) J (bitOTZeroIdealSim G J) q) := by
  have hb : ∀ b : Bool, bitToGroup (0 : G) b = 0 := fun b => by cases b <;> rfl
  have hout : otOutputs (fun s => Fin.cases (motive := fun s => OTIn Bool s × Unit → OTIn G s)
      (fun ⟨(m₀, m₁), _⟩ => (bitToGroup (0 : G) m₀, bitToGroup (0 : G) m₁))
      (fun _ ⟨b, _⟩ => b) s (q s, ())) 1 = (0 : G) := by
    let b : Bool := q 1
    change (if b then bitToGroup (0 : G) (q 0).2 else bitToGroup (0 : G) (q 0).1) = 0
    cases b <;> simp [hb]
  have heval : (bitOTOfGroupOT (0 : G)).evalWith (otWorld G) q =
      PMF.pure
        (fun i => ⟨q i, (), seqOTReceived 1 i fun _ =>
          Fin.cases (motive := OTOut G) () (fun _ => (0 : G)) i⟩,
          Fin.cases (motive := OTOut Bool) () fun _ => true) := by
    rw [Protocol.evalWith_eq, bitOTOfGroupOT, mappedOT, ProbComp.eval_pi_pure, PMF.pure_bind,
      evalWith_seqOTSteps, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp only [PartyView.mk.injEq, true_and]
      congr 1
      funext j
      fin_cases j
      fin_cases i
      · rfl
      · exact hout
    · dsimp only [Protocol.outputOfView]
      rw [outputAt_seqOTSteps]
      fin_cases i
      · rfl
      · let b : Bool := q 1
        change groupToBit (0 : G)
          (if b then bitToGroup (0 : G) (q 0).2 else bitToGroup (0 : G) (q 0).1) = true
        cases b <;> simp [hb, groupToBit]
  rw [Protocol.realJoint, heval, PMF.pure_map, eval_idealJoint]
  simp only [bitOTZeroIdealWorld, bitOTZeroIdealSim, ProbComp.eval_pure, PMF.pure_bind,
    PMF.pure_map, Prod.map]
  rfl

private theorem evalWith_seqOTSteps_const {M : Type} {Out : Fin 2 → Type} (k : ℕ)
    {State : Fin 2 → Type} (query : Fin k → (s : Fin 2) → State s → OTIn M s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut M s) → Out s)
    (ansConst : (i : Fin 2) → OTOut M i) (st : (i : Fin 2) → State i) :
    (seqOTSteps k query output).evalWith (fun _ _ => pure ansConst) st =
      PMF.pure fun i => seqOTReceived k i fun _ => ansConst i := by
  induction k generalizing State with
  | zero => rfl
  | succ k ih =>
    rw [seqOTSteps, Steps.evalWith_oracle]
    simp only [ProbComp.eval_pure, PMF.pure_bind, ih, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i => Prod.ext (funext fun s => funext fun hs => ?_) rfl)
    subst hs
    rfl

private theorem realJoint_bcrZeroGen_snd {G : Type} [Zero G] [DecidableEq G] (k : ℕ)
    (I : Finset (Fin 2)) :
    (((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)).realJoint
      (otWorld G) I (bcrZeroGenInput k)).map (fun r => bcrOutBit r.2) = PMF.pure true := by
  rw [Protocol.realJoint_compose_eq_kernelRun]
  have hsub :
      (fun (_ : Unit) (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) =>
        (bitOTOfGroupOT (0 : G)).realJoint (otWorld G) J q) =
      fun (_ : Unit) (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) =>
        ProbComp.eval (idealJoint (bitOTZeroIdealWorld ()) J (bitOTZeroIdealSim G J) q) := by
    funext _ J q
    exact realJoint_bitOTOfGroupOT_zero_eq_idealJoint J q
  rw [hsub, ← Protocol.realJoint_bind_expandSimSteps_eq_kernelRun, PMF.map_bind]
  have hmc : ∀ {α β : Type} (p : PMF α) (b : β), PMF.map (fun _ => b) p = PMF.pure b :=
    fun p b => PMF.map_const p b
  simp_rw [PMF.map_comp, Function.comp_def, hmc]
  change ((bcrOT1NProtocol k Bool).realJoint bitOTZeroIdealWorld I
      (bcrZeroGenInput k)).bind (PMF.pure ∘ fun r => bcrOutBit r.2) = PMF.pure true
  rw [PMF.bind_pure_comp, Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.map_bind]
  trans ((ProbComp.eval (OracleComp.pi (bcrOT1NProtocol k Bool).sampleCoins)).bind
      fun _ => PMF.pure true)
  · refine congrArg _ (funext fun c₁ => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    have hev : (bcrOT1NProtocol k Bool).steps.evalWith bitOTZeroIdealWorld
        (fun i => (bcrZeroGenInput k i, c₁ i)) =
        PMF.pure fun i => seqOTReceived (k + 1) i fun _ =>
          Fin.cases (motive := OTOut Bool) () (fun _ => true) i :=
      evalWith_seqOTSteps_const (k + 1) bcrQuery bcrOutput
        (Fin.cases (motive := OTOut Bool) () fun _ => true) _
    rw [hev, PMF.pure_map]
    refine congrArg PMF.pure ?_
    change (seqOTSteps (k + 1) bcrQuery bcrOutput).outputAt 1 (bcrZeroGenInput k 1, c₁ 1)
        (seqOTReceived (k + 1) 1 fun _ =>
          Fin.cases (motive := OTOut Bool) () (fun _ => true) 1) =
      true
    rw [outputAt_seqOTSteps]
    have h00 : (∑ u : Fin k with u.val <
        (⟨min (bcrZeroGenInput k 1).val k, by omega⟩ : Fin (k + 1)).val,
        (true : Bool)) = (0 : Bool) :=
      Finset.sum_eq_zero fun u hu => False.elim <|
        Nat.not_lt_zero u.val (Finset.mem_filter.mp hu).2
    change bcrReceiverOutput (M := Bool) (bcrZeroGenInput k 1) (fun _ => true) = true
    dsimp only [bcrReceiverOutput]
    rw [h00, sub_zero]
  · exact PMF.bind_const _ _

/-- **Necessity of nonzero group generator (`g = 0` break)**: replacing `F.generator d ≠ 0` by
`(0 : G)` breaks `(bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)` with exact
semi-honest advantage `1` against every coalition `I` and every simulator `S`. -/
theorem advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one {G : Type} [Zero G] [DecidableEq G] (k : ℕ)
    (I : Finset (Fin 2))
    (S : CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool))
      ((ot1NSpec (k + 2) Bool).Query ())
      (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
        (seqBatchOTSchedule (k + 1) Bool))
      ((ot1NSpec (k + 2) Bool).Answer ()) I) :
    semiHonestAdvantage ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G))
      (otWorld G) (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k)
      (bcrZeroGenDist k I) = 1 := by
  have hideal :
      ProbComp.eval (idealJoint (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k) >>=
          bcrZeroGenDist k I) = PMF.pure false := by
    rw [ProbComp.eval_bind, eval_idealJoint]
    simp only [ot1NFunctionality, Functionality.ofDeterministic, ot1NAnswer, bcrZeroGenInput,
      bcrZeroGenDist, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def,
      PMF.bind_const]
    rfl
  have hreal :
      (((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)).realJoint (otWorld G)
        I (bcrZeroGenInput k)).bind (fun r => ProbComp.eval (bcrZeroGenDist k I r)) =
      PMF.pure true := by
    change (((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)).realJoint
        (otWorld G) I (bcrZeroGenInput k)).bind (PMF.pure ∘ fun r => bcrOutBit r.2) =
      PMF.pure true
    rw [PMF.bind_pure_comp, realJoint_bcrZeroGen_snd]
  rw [semiHonestAdvantage, hideal, hreal, Game.advantage, Game.succProbability,
    Game.succProbability]
  simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, ENNReal.toNNReal_one,
    ENNReal.toNNReal_zero]
  exact Subtype.ext (by simp [nnDist, NNReal.dist_eq])

/-- Concrete refutation of `Game.IndistinguishableWithin` below `1` for
`(bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)` against every simulator `S`. -/
theorem not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin {Resource : Type*} {G : Type}
    [Zero G] [DecidableEq G] (k : ℕ) (I : Finset (Fin 2))
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool))
          i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ (fun _ => bcrZeroGenDist k I)) (hε : ε n₀ r₀ < 1) :
    ¬ ∃ (S : CoalitionSimulator
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool))
        ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
          (seqBatchOTSchedule (k + 1) Bool))
        ((ot1NSpec (k + 2) Bool).Answer ()) I),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality (k + 2) Bool) (fun _ => I) (fun _ => S)
          (fun _ => bcrZeroGenInput k))
        (composeOuterRealGame (fun _ => (bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT 0)
          (fun _ => otWorld G) (fun _ => I) (fun _ => bcrZeroGenInput k))
        Within ε := by
  rintro ⟨S, hS⟩
  have hle := hS n₀ r₀ (fun _ => bcrZeroGenDist k I) hadm
  change semiHonestAdvantage ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G))
    (otWorld G) (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k)
    (bcrZeroGenDist k I) ≤ ε n₀ r₀ at hle
  rw [advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one] at hle
  exact not_lt_of_ge hle hε

/-- Biased `otSpec Bool` world flipping the receiver's output bit with clamped rational probability
`δ` (`ProbComp.bernoulliRat δ`). -/
@[expose] noncomputable def otBiasedWorld (δ : ℚ) : MultiOracleWorld (otSpec Bool) :=
  fun _ q => do
    let flip ← ProbComp.bernoulliRat δ
    return Fin.cases (motive := OTOut Bool) () fun _ => xor (otOutputs q 1) flip

/-- `otBiasedWorld δ` is within exact `CloseTo` statistical distance `Real.toNNReal δ` of
`otWorld Bool` whenever `0 ≤ δ ≤ 1`. -/
theorem closeTo_otWorld_otBiasedWorld {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ op q, CloseTo (ProbComp.eval (otWorld Bool op q))
      (ProbComp.eval (otBiasedWorld δ op q)) (Real.toNNReal δ : ℝ≥0∞) := by
  intro op q
  obtain rfl := PUnit.ext op ()
  dsimp only [otWorld, otFunctionality, Functionality.ofDeterministic, otBiasedWorld]
  rw [ProbComp.eval_pure, ProbComp.eval_bind]
  simp_rw [ProbComp.eval_pure]
  change CloseTo (PMF.pure (otOutputs q))
    ((ProbComp.eval (ProbComp.bernoulliRat δ)).bind
      (PMF.pure ∘ fun flip =>
        Fin.cases (motive := OTOut Bool) () fun _ => xor (otOutputs q 1) flip))
    (Real.toNNReal δ)
  rw [PMF.bind_pure_comp]
  refine CloseTo.symm ?_
  rw [closeTo_pure_iff, PMF.toOuterMeasure_map_apply]
  have hsub :
      ((fun flip : Bool =>
          Fin.cases (motive := OTOut Bool) () fun _ => xor (otOutputs q 1) flip) ⁻¹'
        {otOutputs q}ᶜ) ⊆ {true} := by
    intro flip hmem
    cases flip
    · exfalso
      apply hmem
      funext i
      fin_cases i
      · rfl
      · exact Bool.xor_false _
    · rfl
  refine ((ProbComp.eval (ProbComp.bernoulliRat δ)).toOuterMeasure.mono hsub).trans ?_
  change (ProbComp.eval (ProbComp.bernoulliRat δ)).toOuterMeasure {true} ≤
    (Real.toNNReal δ : ℝ≥0∞)
  rw [PMF.toOuterMeasure_apply_singleton, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc h0 h1]
  exact le_rfl

/-- Output distinguisher testing `r.2 1` for `bcrOT1NProtocol k Bool` in `otBiasedWorld δ`. -/
@[expose] def bcrBiasedWorldDist (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ()) (BCRCoins k Bool)
      (seqBatchOTSchedule (k + 1) Bool) i) ×
    ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool :=
  fun r => pure (r.2 1)

private theorem outputAt_seqOTSteps_pred {k : ℕ} {State Out : Fin 2 → Type}
    (P : State 1 → Prop)
    (query : Fin k → (s : Fin 2) → State s → OTIn Bool s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut Bool s) → Out s) (c : Out 1)
    (hc : ∀ st ans, P st → output 1 st ans = c) {st : State 1} (hst : P st)
    (rec : (seqBatchOTSchedule k Bool).Received 1) :
    (seqOTSteps k query output).outputAt 1 st rec = c := by
  induction k generalizing State with
  | zero => exact hc st _ hst
  | succ k ih =>
    rcases rec with ⟨a₀, rest⟩
    rw [seqOTSteps, Steps.outputAt]
    let State' : Fin 2 → Type := fun i =>
      State i × ((s : Fin 2) → Function.Embedding.refl (Fin 2) s = i → OTOut Bool s)
    exact @ih State' (fun st' => P st'.1) (fun j s st' => query j.succ s st'.1)
      (fun s st' ans => output s st'.1 (Fin.cons (st'.2 s rfl) ans))
      (fun st' ans h => hc st'.1 _ h) (st, a₀) hst rest

private theorem outputAt_oracle_step {m : ℕ} {spec : MultiOracleSpec}
    {State : Fin m → Type} {Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps
      (fun i => State i × ((s : Fin (spec.arity op)) → parties s = i → spec.Answer op s))
      Out sc)
    (i : Fin m) (st : State i) (r0 : (Round.oracle op parties).Received i)
    (rest : sc.Received i) :
    (Steps.oracle query next).outputAt i st (r0, rest) = next.outputAt i (st, r0) rest :=
  rfl

private theorem seqOTSteps_otBiasedWorld_round0 {k : ℕ} {State : Fin 2 → Type} (δ : ℚ)
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn Bool s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut Bool s) →
      (ot1NSpec (k + 2) Bool).Answer () s)
    (st : (i : Fin 2) → State i) (h0 : otOutputs (fun s => query 0 s (st s)) 1 = false)
    (Q : State 1 → Prop) (hQ : Q (st 1))
    (hrec : ∀ st' ans, Q st' → output 1 st' ans = ans 0) :
    ((seqOTSteps (k + 1) query output).evalWith (otBiasedWorld δ) st).map
      (fun rec => bcrOutBit fun i =>
        (seqOTSteps (k + 1) query output).outputAt i (st i) (rec i)) =
      ProbComp.eval (ProbComp.bernoulliRat δ) := by
  rw [seqOTSteps, Steps.evalWith_oracle]
  simp only [otBiasedWorld, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.bind_bind]
  simp_rw [PMF.pure_bind]
  trans (ProbComp.eval (ProbComp.bernoulliRat δ)).bind (fun flip => PMF.pure flip)
  · refine congrArg (ProbComp.eval (ProbComp.bernoulliRat δ)).bind (funext fun flip => ?_)
    rw [PMF.map_comp]
    refine (congrArg (PMF.map · _) (funext fun recTail => ?_)).trans (PMF.map_const _ flip)
    dsimp only [bcrOutBit, Function.comp_def, Function.const]
    rw [outputAt_oracle_step]
    let State' : Fin 2 → Type := fun i =>
      State i × ((s : Fin 2) → Function.Embedding.refl (Fin 2) s = i → OTOut Bool s)
    refine outputAt_seqOTSteps_pred (State := State')
      (fun st' : State' 1 => Q st'.1 ∧ st'.2 1 rfl = flip)
      (fun j s st' => query j.succ s st'.1)
      (fun s st' ans => output s st'.1 (Fin.cons (st'.2 s rfl) ans)) flip
      (fun st' ans ⟨hq, hflip⟩ => by rw [hrec _ _ hq]; simpa [Fin.cons_zero] using hflip)
      ⟨hQ, ?_⟩ (recTail 1)
    dsimp only [Round.deliverOracle]
    change Bool.xor (otOutputs (fun s => query 0 s (st s)) 1) flip = flip
    simp [h0]
  · exact PMF.bind_pure _

/-- **Sharpness of `bcrOT1N_worldPerturbation_indistinguishableWithin`**: in `otBiasedWorld δ`
(`δ ∈ [0, 1]`), `bcrOT1NProtocol k Bool` has exact distinguishing advantage `Real.toNNReal δ` on
`bcrZeroGenInput k` and `bcrBiasedWorldDist k I` against every coalition `I` and simulator `S`. -/
theorem advantage_bcrOT1N_otBiasedWorld_eq (k : ℕ) (I : Finset (Fin 2))
    (S : CoalitionSimulator (seqBatchOTSchedule (k + 1) Bool) ((ot1NSpec (k + 2) Bool).Query ())
      (BCRCoins k Bool) ((ot1NSpec (k + 2) Bool).Answer ()) I)
    {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    semiHonestAdvantage (bcrOT1NProtocol k Bool) (otBiasedWorld δ)
      (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k) (bcrBiasedWorldDist k I) =
      Real.toNNReal δ := by
  have hideal :
      ProbComp.eval (idealJoint (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k) >>=
          bcrBiasedWorldDist k I) = PMF.pure false := by
    rw [ProbComp.eval_bind, eval_idealJoint]
    simp only [ot1NFunctionality, Functionality.ofDeterministic, ot1NAnswer, bcrZeroGenInput,
      bcrBiasedWorldDist, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def,
      PMF.bind_const]
    rfl
  have hreal :
      ((bcrOT1NProtocol k Bool).realJoint (otBiasedWorld δ) I (bcrZeroGenInput k)).bind
        (fun r => ProbComp.eval (bcrBiasedWorldDist k I r)) =
        ProbComp.eval (ProbComp.bernoulliRat δ) := by
    have hmap :
        ((bcrOT1NProtocol k Bool).realJoint (otBiasedWorld δ) I (bcrZeroGenInput k)).bind
          (fun r => ProbComp.eval (bcrBiasedWorldDist k I r)) =
        ((bcrOT1NProtocol k Bool).realJoint (otBiasedWorld δ) I (bcrZeroGenInput k)).map
          (fun r => bcrOutBit r.2) := by
      rw [← PMF.bind_pure_comp]
      rfl
    rw [hmap, Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.map_bind]
    trans ((ProbComp.eval (OracleComp.pi (bcrOT1NProtocol k Bool).sampleCoins)).bind
        fun _ => ProbComp.eval (ProbComp.bernoulliRat δ))
    · refine congrArg _ (funext fun c₁ => ?_)
      rw [PMF.map_comp, PMF.map_comp]
      dsimp only [Function.comp_def, Prod.map]
      exact seqOTSteps_otBiasedWorld_round0 δ bcrQuery bcrOutput
        (fun i => (bcrZeroGenInput k i, c₁ i))
        (by
          have hx1 : bcrZeroGenInput k 1 = (0 : Fin (k + 2)) := rfl
          have hx0 : bcrZeroGenInput k 0 = fun _ : Fin (k + 2) => false := rfl
          have hpm : bcrPrefixMask (c₁ 0) 0 = (0 : Bool) :=
            Finset.sum_eq_zero fun u hu => by simp at hu
          change (if bcrReceiverQuery 0 (bcrZeroGenInput k 1) then
              (bcrSenderQuery 0 (bcrZeroGenInput k 0) (c₁ 0)).2
            else (bcrSenderQuery 0 (bcrZeroGenInput k 0) (c₁ 0)).1) = false
          rw [hx1, hx0]
          simp [bcrReceiverQuery, bcrSenderQuery, hpm])
        (fun st' => st'.1 = (0 : Fin (k + 2))) rfl
        (fun st' (ans : Fin (k + 1) → Bool) hq => by
          have h00 : (∑ u : Fin k with u.val <
              (⟨min st'.1.val k, by omega⟩ : Fin (k + 1)).val,
              ans u.castSucc) = (0 : Bool) :=
            Finset.sum_eq_zero fun u hu => by simp [hq] at hu
          change bcrReceiverOutput (M := Bool) st'.1 ans = ans 0
          dsimp only [bcrReceiverOutput]
          rw [h00, sub_zero, hq]
          rfl)
    · exact PMF.bind_const _ _
  rw [semiHonestAdvantage, hideal, hreal, Game.advantage, Game.succProbability,
    Game.succProbability]
  have hfalse : PMF.pure false true = 0 := (PMF.pure_apply false true).trans (by simp)
  rw [hfalse, ENNReal.toNNReal_zero]
  exact Subtype.ext (by
    simp only [NNReal.nnDist_zero_eq_val, NNReal.val_eq_coe, Game.coe_succProbability,
      Real.coe_toNNReal', ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc h0 h1,
      max_eq_left (Rat.cast_nonneg.mpr h0)])

/-- Concrete sharpness refutation at `k = 0`: no simulator `S` achieves `otBiasedWorld δ`
advantage strictly below `Real.toNNReal δ`. -/
theorem not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt {Resource : Type*}
    (I : Finset (Fin 2)) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec 2 Bool).Query ()) (BCRCoins 0 Bool)
          (seqBatchOTSchedule 1 Bool) i) ×
        ((i : Fin 2) → (ot1NSpec 2 Bool).Answer () i) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ (fun _ => bcrBiasedWorldDist 0 I)) (hε : ε n₀ r₀ < Real.toNNReal δ) :
    ¬ ∃ (S : CoalitionSimulator (seqBatchOTSchedule 1 Bool) ((ot1NSpec 2 Bool).Query ())
        (BCRCoins 0 Bool) ((ot1NSpec 2 Bool).Answer ()) I),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 2 Bool) (fun _ => I) (fun _ => S)
          (fun _ => bcrZeroGenInput 0))
        (bcrOT1NRealGame (fun _ => 0) (fun _ => Bool) (fun _ => otBiasedWorld δ) I
          (fun _ => bcrZeroGenInput 0))
        Within ε := by
  rintro ⟨S, hS⟩
  have hle := hS n₀ r₀ (fun _ => bcrBiasedWorldDist 0 I) hadm
  change semiHonestAdvantage (bcrOT1NProtocol 0 Bool) (otBiasedWorld δ) (ot1NFunctionality 2 Bool)
    I S (bcrZeroGenInput 0) (bcrBiasedWorldDist 0 I) ≤ ε n₀ r₀ at hle
  rw [advantage_bcrOT1N_otBiasedWorld_eq 0 I S h0 h1] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.MPC
