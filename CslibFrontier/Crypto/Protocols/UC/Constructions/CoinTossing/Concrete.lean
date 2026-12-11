/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Concrete

/-!
# Concrete UC composition and bounds for coin tossing

Original concrete-security infrastructure in this library's static-corruption, statistical,
call-bounded, pull-only UC port model (`#6043`, `#11047`):

* Generic vertical concrete composition through `coinTossHybrid`: lifting any dummy-adversary
  concrete `fcom`-realizing protocol `π` under `ucWithinCalls` to `compose coinTossHybrid π`
  realizing `fcoin`, with exact absorbed budget `ucAbsorbBound qZ 3 = 5 * qZ + 4` (`ucAbsorbBound`
  from `CslibFrontier/Crypto/Protocols/UC/ConcreteCalls.lean`) and zero composition error loss.
* End-to-end concrete composed coin tossing over `roCommitProtocol` (using
  `roCommitConcreteDummyError` and `roCommit_dummy_indistinguishableWithin` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/ROCommitment/Concrete.lean`) and over
  `crsCommitProtocol` (using `advantage_crsCommit_dummy_le` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Security.lean`).

All bounds count total oracle queries and private random samples via `ucWithinCalls` and
`Machine.IsBounded`; no ITM polynomial-time equivalence is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossComposedDummySim`: dummy-adversary simulator
  `compSim coinTossSim (hybridSim S_com)` for `compose coinTossHybrid π` realizing `fcoin`.

## Main results

* `Cslib.Crypto.Protocols.UC.coinToss_compose_dummy_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_sampled_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_indistinguishableWithin`: concrete vertical
  composition theorems for `compose coinTossHybrid π` realizing `fcoin`.
* `Cslib.Crypto.Protocols.UC.coinToss_roCommit_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.coinToss_roCommit_indistinguishableWithin`: end-to-end concrete
  `ROCommitment` -> `CoinTossing` UC bounds under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_dummy_advantage_le`,
  `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_advantage_le`,
  `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_corrupt_indistinguishableWithin`: end-to-end
  concrete `CRSCommitment` -> `CoinTossing` bounds from DDH and corrupt-committer reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Generic vertical concrete composition through `coinTossHybrid` -/

/-- Composed dummy-adversary simulator for `compose coinTossHybrid π` realizing `fcoin`, built from
a dummy-adversary simulator `S_com` for `π` realizing `fcom`. -/
abbrev coinTossComposedDummySim {NQ NR : Type}
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR)) :
    FcoinAdversary
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)) :=
  compSim coinTossSim (hybridSim S_com)

private theorem coinTossHybrid_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (coinTossHybrid κ C).IsBounded 3 := by
  simpa only [Polynomial.eval_ofNat] using coinTossHybrid_polyBounded κ C

private theorem eval_exec_coinToss_compSim_eq {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec coinTossProtocol A C Z κ z).eval =
      (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy coinTossProtocol A, exec_compSim]
  exact eval_exec_coinToss_eq C (absorbAdversary C A Z) κ z

private theorem eval_exec_fcoin_composedDummySim {NQ NR : Type}
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)))
    (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol (coinTossComposedDummySim S_com) C Z κ z).eval =
      (exec (compose coinTossHybrid fcom.toProtocol) (hybridSim S_com) C Z κ z).eval :=
  (eval_exec_coinToss_compSim_eq (hybridSim S_com) C Z κ z).symm

/-- Exact dummy-adversary vertical composition identity: the distinguishing advantage of `Z`
between `compose coinTossHybrid π` (with `dummyAdversary`) and `fcoin` (with
`coinTossComposedDummySim S_com`) equals the distinguishing advantage of
`absorbHybrid C coinTossHybrid Z` between `π` (with `dummyAdversary`) and `fcom` (with `S_com`). -/
theorem coinToss_compose_dummy_advantage_eq {NQ NR : Type}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)))
    (κ : ℕ) (z : List Bool) :
    advantage (compose coinTossHybrid π) fcoin.toProtocol (dummyAdversary 2 _ _)
      (coinTossComposedDummySim S_com) C Z κ z =
      advantage π fcom.toProtocol (dummyAdversary 2 _ _) S_com C
        (absorbHybrid C coinTossHybrid Z) κ z := by
  rw [advantage, advantage, exec_compose_dummy]
  have hid : (exec fcoin.toProtocol (coinTossComposedDummySim S_com) C Z κ z).eval =
      (exec fcom.toProtocol S_com C (absorbHybrid C coinTossHybrid Z) κ z).eval :=
    (eval_exec_fcoin_composedDummySim S_com C Z κ z).trans
      (eval_exec_compose_hybridSim coinTossHybrid fcom.toProtocol S_com C Z κ z)
  rw [hid]

/-- General-adversary vertical composition identity for `compose coinTossHybrid π` realizing
`fcoin` with outer adversary `A` and `compSim (coinTossComposedDummySim S_com) A`. -/
theorem coinToss_compose_advantage_eq {NQ NR AdvQ AdvR : Type}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (compose coinTossHybrid π) fcoin.toProtocol A
      (compSim (coinTossComposedDummySim S_com) A) C Z κ z =
      advantage π fcom.toProtocol (dummyAdversary 2 _ _) S_com C
        (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)) κ z := by
  rw [advantage_compSim, coinToss_compose_dummy_advantage_eq]

/-- Auxiliary-sampled vertical composition identity for `compose coinTossHybrid π` realizing
`fcoin`. -/
theorem coinToss_compose_sampled_advantage_eq {NQ NR AdvQ AdvR : Type}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (compose coinTossHybrid π) A C Z) draw κ)
      (Computational.sampled
        (exec fcoin.toProtocol (compSim (coinTossComposedDummySim S_com) A) C Z) draw κ) =
      Game.advantage
        (Computational.sampled
          (exec π (dummyAdversary 2 _ _) C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)))
          draw κ)
        (Computational.sampled
          (exec fcom.toProtocol S_com C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)))
          draw κ) := by
  have hr : Computational.sampled (exec (compose coinTossHybrid π) A C Z) draw κ =
      Computational.sampled
        (exec π (dummyAdversary 2 _ _) C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)))
        draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    rw [exec_eq_exec_dummy (compose coinTossHybrid π) A, exec_compose_dummy]
  have hi : Computational.sampled
        (exec fcoin.toProtocol (compSim (coinTossComposedDummySim S_com) A) C Z) draw κ =
      Computational.sampled
        (exec fcom.toProtocol S_com C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)))
        draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    rw [exec_compSim]
    exact (eval_exec_fcoin_composedDummySim S_com C (absorbAdversary C A Z) κ z).trans
      (eval_exec_compose_hybridSim coinTossHybrid fcom.toProtocol S_com C
        (absorbAdversary C A Z) κ z)
  rw [hr, hi]

/-- Generic `Game.IndistinguishableWithin` dummy-adversary composition step through
`coinTossHybrid`, mapping call budget `qZ κ r` to `ucAbsorbBound (qZ κ r) 3 = 5 * qZ κ r + 4`. -/
theorem coinToss_compose_dummy_indistinguishableWithin {NQ NR : Type} {Resource : Type*}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (ε : ℕ → ℕ → ℝ≥0)
    (hπ : Game.IndistinguishableWithin (ucDummyGame π) (ucGame fcom.toProtocol S_com)
      ucWithinCalls ε)
    (Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucDummyGame (compose coinTossHybrid π))
      (ucGame fcoin.toProtocol (coinTossComposedDummySim S_com))
      Within (fun κ r => ε κ (ucAbsorbBound (qZ κ r) 3)) := by
  intro κ r test htest
  have h1 := compose_dummy_indistinguishableWithin coinTossHybrid_isBounded hπ κ (qZ κ r) test
    (hW κ r test htest)
  dsimp only [ucDummyGame, ucGame] at h1 ⊢
  rwa [eval_exec_fcoin_composedDummySim]

/-- Generic `Game.IndistinguishableWithin` general-adversary composition step through
`coinTossHybrid` for any adversary `A` with per-activation call budget `qA κ`. -/
theorem coinToss_compose_indistinguishableWithin {NQ NR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (ε : ℕ → ℕ → ℝ≥0)
    (hπ : Game.IndistinguishableWithin (ucDummyGame π) (ucGame fcom.toProtocol S_com)
      ucWithinCalls ε)
    (Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid π) A)
      (ucGame fcoin.toProtocol (compSim (coinTossComposedDummySim S_com) A))
      Within (fun κ r => ε κ (ucAbsorbBound (ucAbsorbBound (qZ κ r) (qA κ)) 3)) :=
  (compSim_indistinguishableWithin_of_dummy
    (coinToss_compose_dummy_indistinguishableWithin π S_com ε hπ ucWithinCalls (fun _ q => q)
      (fun _ _ _ h => h)) A hA).of_within qZ hW

/-! ### End-to-end concrete composed `ROCommitment -> CoinTossing` -/

/-- Concrete `Game.IndistinguishableWithin` realization of `fcoin` by
`compose coinTossHybrid (roCommitProtocol saltBits outBits)` with `dummyAdversary`. -/
theorem coinToss_roCommit_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ))
      (RoutedNetR CoinTossOutput
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucDummyGame (compose coinTossHybrid (roCommitProtocol saltBits outBits)))
      (ucGame fcoin.toProtocol (coinTossComposedDummySim (roCommitSim saltBits outBits)))
      Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ (ucAbsorbBound (qZ κ r) 3)) :=
  coinToss_compose_dummy_indistinguishableWithin (roCommitProtocol saltBits outBits)
    (roCommitSim saltBits outBits) (roCommitConcreteDummyError saltBits outBits)
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls (fun _ q => q)
      (fun _ _ _ h => h))
    Within qZ hW

/-- Concrete `Game.IndistinguishableWithin` realization of `fcoin` by
`compose coinTossHybrid (roCommitProtocol saltBits outBits)` against any adversary `A` with
per-activation call budget `qA κ`. -/
theorem coinToss_roCommit_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (roCommitProtocol saltBits outBits)) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (roCommitSim saltBits outBits)) A))
      Within
      (fun κ r =>
        roCommitConcreteDummyError saltBits outBits κ
          (ucAbsorbBound (ucAbsorbBound (qZ κ r) (qA κ)) 3)) :=
  coinToss_compose_indistinguishableWithin (roCommitProtocol saltBits outBits)
    (roCommitSim saltBits outBits) A qA hA (roCommitConcreteDummyError saltBits outBits)
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls (fun _ q => q)
      (fun _ _ _ h => h))
    Within qZ hW

/-! ### End-to-end concrete composed `CRSCommitment -> CoinTossing` (`DDH -> CoinTossing`) -/

/-- Unconditional 4-case concrete dummy-adversary distinguishing bound for end-to-end composed
`CRSCommitment -> CoinTossing` (`compose coinTossHybrid (crsCommitProtocol F d)`) realizing
`fcoin`. -/
theorem coinToss_crsCommit_dummy_advantage_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR)))
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled
        (exec (compose coinTossHybrid (crsCommitProtocol F d)) (dummyAdversary 2 _ _) C Z)
        draw κ)
      (Computational.sampled
        (exec fcoin.toProtocol (coinTossComposedDummySim (crsCommitSim F d)) C Z) draw κ) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
      else
        Game.advantage
          (F.ddhRealGame (fun n => PMF.pure (d n))
            (fixedCRSRun F C (absorbHybrid C coinTossHybrid Z) draw) κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n))
            (fixedCRSRun F C (absorbHybrid C coinTossHybrid Z) draw) κ) +
        7 / (2 : ℝ≥0) ^ κ := by
  have heq := coinToss_compose_sampled_advantage_eq (crsCommitProtocol F d) (crsCommitSim F d)
    (dummyAdversary 2 _ _) C Z draw κ
  have hL : (exec fcoin.toProtocol
        (compSim (coinTossComposedDummySim (crsCommitSim F d)) (dummyAdversary 2 _ _))
        C Z κ) =
      (exec fcoin.toProtocol (coinTossComposedDummySim (crsCommitSim F d)) C Z κ) := by
    funext z
    rw [exec_compSim, absorbAdversary_dummy]
  simp only [Computational.sampled, hL] at heq
  rw [absorbAdversary_dummy] at heq
  exact heq.trans_le (advantage_crsCommit_dummy_le F d C (absorbHybrid C coinTossHybrid Z) draw κ)

/-- Unconditional 4-case concrete distinguishing bound for end-to-end composed
`CRSCommitment -> CoinTossing` with an arbitrary outer adversary `A`. -/
theorem coinToss_crsCommit_advantage_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (compose coinTossHybrid (crsCommitProtocol F d)) A C Z) draw κ)
      (Computational.sampled
        (exec fcoin.toProtocol (compSim (coinTossComposedDummySim (crsCommitSim F d)) A) C Z)
        draw κ) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
      else
        Game.advantage
          (F.ddhRealGame (fun n => PMF.pure (d n))
            (fixedCRSRun F C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)) draw) κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n))
            (fixedCRSRun F C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)) draw) κ) +
        7 / (2 : ℝ≥0) ^ κ := by
  have heq := coinToss_compose_sampled_advantage_eq (crsCommitProtocol F d) (crsCommitSim F d)
    A C Z draw κ
  exact heq.trans_le
    (advantage_crsCommit_dummy_le F d C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z))
      draw κ)

/-- Unconditional concrete `Game.IndistinguishableWithin` UC security for composed
`CRSCommitment -> CoinTossing` whenever committer `0 ∈ C`. -/
theorem coinToss_crsCommit_corrupt_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ C)
    (Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop)
    (hC : ∀ κ r test, Within κ r test → test.corrupted = C) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (crsCommitProtocol F d)) A)
      (ucGame fcoin.toProtocol (compSim (coinTossComposedDummySim (crsCommitSim F d)) A))
      Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ r test htest
  dsimp only [ucGame]
  rw [hC κ r test htest]
  have h := coinToss_crsCommit_advantage_le F d A C test.env (fun _ => pure test.aux) κ
  split_ifs at h ⊢
  · simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using h
  · simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using h

end Cslib.Crypto.Protocols.UC
