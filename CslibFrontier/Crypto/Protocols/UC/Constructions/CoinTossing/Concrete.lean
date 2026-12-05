/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Concrete
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.EncLen

/-!
# Concrete UC Security and End-to-End Composed Coin Tossing

Provides concrete `Game.IndistinguishableWithin` bounds for `coinTossProtocol`, generic vertical
concrete composition lifting any concrete `fcom`-realizing protocol `π` through `coinTossHybrid`
with exact `5 * q + 4` absorbed query overhead and zero composition error loss, and end-to-end
composed concrete coin-tossing instantiations over both `roCommitProtocol` and
`crsCommitProtocol` (`#11047`, `#8377`, `#6043`, `#4088`), built additively with zero edits to
existing UC files.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossComposedDummySim`: dummy-adversary simulator
  `compSim coinTossSim (hybridSim S_com)` for `compose coinTossHybrid π` realizing `fcoin`.
* `Cslib.Crypto.Protocols.UC.CoinTossDDHWithinTime`: concrete halting-time predicate on
  `F.DDHDistinguisher` relative to group description schedule `d`.

## Main results

* `Cslib.Crypto.Protocols.UC.coinToss_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.coinToss_sampled_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.coinToss_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.coinToss_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.coinToss_indistinguishableWithin_timeAndQueries`: exact `0`-error
  concrete UC security for `coinTossProtocol`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_absorbHybrid_coinToss`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_dummy_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_sampled_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_indistinguishableWithin_queries_of_dummy`,
  `Cslib.Crypto.Protocols.UC.coinToss_compose_indistinguishableWithin_queries`: exact generic
  concrete vertical composition theorems for `compose coinTossHybrid π`.
* `Cslib.Crypto.Protocols.UC.coinToss_roCommit_dummy_advantage_le`,
  `Cslib.Crypto.Protocols.UC.coinToss_roCommit_advantage_le`,
  `Cslib.Crypto.Protocols.UC.coinToss_roCommit_dummy_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.coinToss_roCommit_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.coinToss_roCommit_realizesWithin`,
  `Cslib.Crypto.Protocols.UC.coinToss_roCommit_realizes`: end-to-end concrete and asymptotic
  composed UC coin tossing over `roCommitProtocol`.
* `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_dummy_advantage_le`,
  `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_advantage_le`,
  `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_corrupt_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_advantage_le_of_ddhWithin`,
  `Cslib.Crypto.Protocols.UC.coinToss_crsCommit_close_of_ddhWithin`: end-to-end concrete and
  computational composed UC coin tossing over `crsCommitProtocol` from DDH.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Standalone `coinTossProtocol` zero-error concrete bounds -/

/-- Exact `0` distinguishing advantage for `coinTossProtocol` with arbitrary adversary `A` and
`compSim coinTossSim A`. -/
theorem coinToss_advantage_eq_zero {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A) C Z κ z = 0 := by
  rw [advantage, eval_exec_coinToss_compSim_eq, Game.advantage_self]

/-- Exact `0` distinguishing advantage for `coinTossProtocol` under arbitrary auxiliary-input
sampler `draw`. -/
theorem coinToss_sampled_advantage_eq_zero {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec coinTossProtocol A C Z) draw κ)
      (Computational.sampled (exec fcoin.toProtocol (compSim coinTossSim A) C Z) draw κ) = 0 := by
  have heq : Computational.sampled (exec coinTossProtocol A C Z) draw κ =
      Computational.sampled (exec fcoin.toProtocol (compSim coinTossSim A) C Z) draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    exact eval_exec_coinToss_compSim_eq A C Z κ z
  rw [heq, Game.advantage_self]

/-- Unconditional concrete `0`-error `Game.IndistinguishableWithin` UC security for
`coinTossProtocol` under any resource predicate `Within`. -/
theorem coinToss_indistinguishableWithin {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource → Environment 2 CoinTossInput CoinTossOutput Q R → Prop) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput Q R) κ =>
        (exec coinTossProtocol A C Z κ []).eval)
      (fun Z κ => (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ []).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => (coinToss_advantage_eq_zero A C Z κ []).le

/-- Concrete `Game.WithinQueries` zero-error UC security for `coinTossProtocol`. -/
theorem coinToss_indistinguishableWithin_queries {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput Q R) κ =>
        (exec coinTossProtocol A C Z κ []).eval)
      (fun Z κ => (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ []).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  coinToss_indistinguishableWithin A C Game.WithinQueries

/-- Concrete `(t, q)` `ComputesOracleInTimeOn` + `Game.WithinQueries` zero-error UC security for
`coinTossProtocol`. -/
theorem coinToss_indistinguishableWithin_timeAndQueries {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput Q R) κ =>
        (exec coinTossProtocol A C Z κ []).eval)
      (fun Z κ => (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec coinTossPartyPort control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        Game.WithinQueries κ r.2 Z)
      (fun _ _ => 0) :=
  coinToss_indistinguishableWithin A C _

/-! ### Generic vertical concrete composition through `coinTossHybrid` -/

/-- Composed dummy-adversary simulator for `compose coinTossHybrid π` realizing `fcoin`, built from
a dummy-adversary simulator `S_com` for `π` realizing `fcom`. -/
abbrev coinTossComposedDummySim {NQ NR : Type}
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR)) :
    FcoinAdversary
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)) :=
  compSim coinTossSim (hybridSim S_com)

/-- Absorbing `coinTossHybrid` (whose activation call bound is `3`) into an environment `Z` making
at most `qZ` queries/samples yields an inner `fcom`-hybrid environment making at most `5 * qZ + 4`
queries/samples. -/
theorem isQueryBounded_absorbHybrid_coinToss {NQ NR : Type} (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)))
    {κ : ℕ} {z : List Bool} {qZ : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbHybrid C coinTossHybrid Z κ z) (5 * qZ + 4) := by
  let Z' : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)) :=
    fun _ _ => Z κ z
  have hZ' : Z'.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have h := absorbHybrid_polyBounded C coinTossHybrid_polyBounded hZ' κ z
  rw [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_ofNat] at h
  exact h.mono (by omega)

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
    (eval_exec_coinToss_compSim_eq (hybridSim S_com) C Z κ z).symm.trans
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
    exact (eval_exec_coinToss_compSim_eq (hybridSim S_com) C (absorbAdversary C A Z) κ z).symm.trans
      (eval_exec_compose_hybridSim coinTossHybrid fcom.toProtocol S_com C
        (absorbAdversary C A Z) κ z)
  rw [hr, hi]

/-- Generic `Game.IndistinguishableWithin` transfer through `coinTossHybrid` for dummy
adversaries, mapping outer `OracleComp.IsQueryBounded (Z κ []) q` to inner `5 * q + 4`. -/
theorem coinToss_compose_indistinguishableWithin_queries_of_dummy {NQ NR : Type}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (C : Finset (Fin 2)) (ε : ℕ → ℕ → ℝ≥0)
    (hπ : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR)) κ =>
        (exec π (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ => (exec fcom.toProtocol S_com C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q) ε) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput
          (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
          (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR))) κ =>
        (exec (compose coinTossHybrid π) (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ => (exec fcoin.toProtocol (coinTossComposedDummySim S_com) C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q)
      (fun κ q => ε κ (5 * q + 4)) := by
  intro κ q Z hq
  change advantage (compose coinTossHybrid π) fcoin.toProtocol (dummyAdversary 2 _ _)
      (coinTossComposedDummySim S_com) C Z κ [] ≤ _
  rw [coinToss_compose_dummy_advantage_eq]
  exact hπ κ (5 * q + 4) (absorbHybrid C coinTossHybrid Z)
    (isQueryBounded_absorbHybrid_coinToss C Z hq)

/-- Generic `Game.IndistinguishableWithin` transfer through `coinTossHybrid` for any adversary
`A` with per-activation bound `qA κ`, mapping outer `qZ` to `5 * (qA κ + 1 + qZ * (qA κ + 2)) + 4`.
-/
theorem coinToss_compose_indistinguishableWithin_queries {NQ NR AdvQ AdvR : Type}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR)
    (C : Finset (Fin 2)) (qA : ℕ → ℕ) (hA : ∀ κ, (A κ C).IsBounded (qA κ))
    (ε : ℕ → ℕ → ℝ≥0)
    (hπ : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR)) κ =>
        (exec π (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ => (exec fcom.toProtocol S_com C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q) ε) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) κ =>
        (exec (compose coinTossHybrid π) A C Z κ []).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol (compSim (coinTossComposedDummySim S_com) A) C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q)
      (fun κ qZ => ε κ (5 * (qA κ + 1 + qZ * (qA κ + 2)) + 4)) := by
  intro κ qZ Z hqZ
  change advantage (compose coinTossHybrid π) fcoin.toProtocol A
      (compSim (coinTossComposedDummySim S_com) A) C Z κ [] ≤ _
  rw [coinToss_compose_advantage_eq]
  let A' : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR := fun _ _ => A κ C
  let Z' : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR := fun _ _ => Z κ []
  have hA' : A'.PolyBounded (Polynomial.C (qA κ)) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hA κ
  have hZ' : Z'.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hqZ
  have hAbs : OracleComp.IsQueryBounded (absorbAdversary C A' Z' κ [])
      (qA κ + 1 + qZ * (qA κ + 2)) := by
    have h := absorbAdversary_polyBounded C hA' hZ' κ []
    rw [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_C] at h
    exact h
  let Z_abs : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR) :=
    fun _ _ => absorbHybrid C coinTossHybrid (absorbAdversary C A' Z') κ []
  have hIn : OracleComp.IsQueryBounded (Z_abs κ [])
      (5 * (qA κ + 1 + qZ * (qA κ + 2)) + 4) :=
    isQueryBounded_absorbHybrid_coinToss C (absorbAdversary C A' Z') hAbs
  have hExec : exec π (dummyAdversary 2 _ _) C
      (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)) κ [] =
      exec π (dummyAdversary 2 _ _) C Z_abs κ [] := rfl
  have hExecI : exec fcom.toProtocol S_com C
      (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)) κ [] =
      exec fcom.toProtocol S_com C Z_abs κ [] := rfl
  rw [advantage, hExec, hExecI]
  exact hπ κ _ Z_abs hIn

/-! ### End-to-end concrete composed `ROCommitment -> CoinTossing` -/

/-- Pointwise concrete dummy-adversary distinguishing bound for end-to-end composed coin tossing
`compose coinTossHybrid (roCommitProtocol saltBits outBits)` realizing `fcoin`:
`roCommitDummyConcreteError saltBits outBits κ (5 * q + 4)`. -/
theorem coinToss_roCommit_dummy_advantage_le (saltBits outBits : ℕ → ℕ) (C : Finset (Fin 2))
    {Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ ROCommitRoutedQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ ROCommitRoutedR))}
    {κ : ℕ} {z : List Bool} {q : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (compose coinTossHybrid (roCommitProtocol saltBits outBits)) fcoin.toProtocol
      (dummyAdversary 2 _ _) (coinTossComposedDummySim (roCommitSim saltBits outBits)) C Z κ z ≤
      roCommitDummyConcreteError saltBits outBits κ (5 * q + 4) := by
  rw [coinToss_compose_dummy_advantage_eq]
  exact roCommitDummy_advantage_le_of_queryBounded saltBits outBits C
    (isQueryBounded_absorbHybrid_coinToss C Z hZ)

/-- General-adversary concrete distinguishing bound for end-to-end composed coin tossing
`compose coinTossHybrid (roCommitProtocol saltBits outBits)` realizing `fcoin`. -/
theorem coinToss_roCommit_advantage_le (saltBits outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput (CoinTossNetQ ⊕ ROCommitRoutedQ)
      (CoinTossNetR ⊕ ROCommitRoutedR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    {κ : ℕ} {z : List Bool} {qA qZ : ℕ}
    (hA : (A κ C).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    advantage (compose coinTossHybrid (roCommitProtocol saltBits outBits)) fcoin.toProtocol
      A (compSim (coinTossComposedDummySim (roCommitSim saltBits outBits)) A) C Z κ z ≤
      roCommitDummyConcreteError saltBits outBits κ (5 * (qA + 1 + qZ * (qA + 2)) + 4) := by
  rw [advantage_compSim]
  let A' : ExecAdversary 2 CoinTossInput CoinTossOutput (CoinTossNetQ ⊕ ROCommitRoutedQ)
      (CoinTossNetR ⊕ ROCommitRoutedR) AdvQ AdvR := fun _ _ => A κ C
  let Z' : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR := fun _ _ => Z κ z
  have hA' : A'.PolyBounded (Polynomial.C qA) := fun _ _ => by rw [Polynomial.eval_C]; exact hA
  have hZ' : Z'.PolyBounded (Polynomial.C qZ) := fun _ _ => by rw [Polynomial.eval_C]; exact hZ
  have hAbs := absorbAdversary_polyBounded C hA' hZ' κ z
  rw [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_C] at hAbs
  exact coinToss_roCommit_dummy_advantage_le saltBits outBits C hAbs

/-- Concrete `Game.IndistinguishableWithin` security for end-to-end composed
`ROCommitment -> CoinTossing` with `dummyAdversary`. -/
theorem coinToss_roCommit_dummy_indistinguishableWithin_queries (saltBits outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput
          (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ ROCommitRoutedQ))
          (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ ROCommitRoutedR))) κ =>
        (exec (compose coinTossHybrid (roCommitProtocol saltBits outBits))
          (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol (coinTossComposedDummySim (roCommitSim saltBits outBits))
          C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q)
      (fun κ q => roCommitDummyConcreteError saltBits outBits κ (5 * q + 4)) :=
  coinToss_compose_indistinguishableWithin_queries_of_dummy (roCommitProtocol saltBits outBits)
    (roCommitSim saltBits outBits) C (roCommitDummyConcreteError saltBits outBits)
    (roCommit_dummy_indistinguishableWithin_queries saltBits outBits C)

/-- Concrete `Game.IndistinguishableWithin` security for end-to-end composed
`ROCommitment -> CoinTossing` with any adversary `A` bounded by `qA κ`. -/
theorem coinToss_roCommit_indistinguishableWithin_queries (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput (CoinTossNetQ ⊕ ROCommitRoutedQ)
      (CoinTossNetR ⊕ ROCommitRoutedR) AdvQ AdvR)
    (C : Finset (Fin 2)) (qA : ℕ → ℕ) (hA : ∀ κ, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) κ =>
        (exec (compose coinTossHybrid (roCommitProtocol saltBits outBits)) A C Z κ []).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol (compSim (coinTossComposedDummySim (roCommitSim saltBits outBits)) A)
          C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q)
      (fun κ qZ =>
        roCommitDummyConcreteError saltBits outBits κ (5 * (qA κ + 1 + qZ * (qA κ + 2)) + 4)) :=
  coinToss_compose_indistinguishableWithin_queries (roCommitProtocol saltBits outBits)
    (roCommitSim saltBits outBits) A C qA hA (roCommitDummyConcreteError saltBits outBits)
    (roCommit_dummy_indistinguishableWithin_queries saltBits outBits C)

/-- Concrete `RealizesWithin` realization for end-to-end composed `ROCommitment -> CoinTossing`. -/
theorem coinToss_roCommit_realizesWithin (saltBits outBits : ℕ → ℕ) :
    RealizesWithin (compose coinTossHybrid (roCommitProtocol saltBits outBits)) fcoin
      ((compSimPoly 4).comp
        (Polynomial.X + compSimPoly ((compSimPoly 3).comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => roCommitError saltBits outBits 1 (absorbPoly (absorbPoly pZ pA) 3) κ) :=
  realizesWithin_compose_coinToss (realizesWithin_roCommit saltBits outBits)

/-- Asymptotic `Realizes` realization for end-to-end composed `ROCommitment -> CoinTossing`
whenever `saltBits κ ≥ κ` and `outBits κ ≥ κ` eventually. -/
theorem coinToss_roCommit_realizes {saltBits outBits : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Realizes (compose coinTossHybrid (roCommitProtocol saltBits outBits)) fcoin :=
  realizes_compose_coinToss (realizes_roCommit_of_concrete hSalt hOut)

/-! ### End-to-end concrete composed `CRSCommitment -> CoinTossing` (`DDH -> CoinTossing`) -/

/-- Concrete halting-time predicate for `F.DDHDistinguisher` relative to group description
schedule `d`: uniform halting `ComputesInTimeOn F.encDDHInput encBool` within `t` steps on every
`F.DDHInput` with `secParam = κ` and `groupParameters = d κ`. -/
@[expose] def CoinTossDDHWithinTime (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ t : ℕ) (D : F.DDHDistinguisher) : Prop :=
  ∃ T : F.DDHInput → ℕ,
    ComputesInTimeOn F.encDDHInput encBool T
      (fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
    ∀ x : F.DDHInput, x.secParam = κ → x.groupParameters = d κ → T x ≤ t

private theorem length_encDDHInput_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (x : F.DDHInput) (hk : x.secParam = κ) (hd : x.groupParameters = d κ) :
    (F.encDDHInput x).length ≤
      16 * κ + 16 * (F.encDesc (d κ)).length + 30 * elemLenBound F (d κ) + 30 := by
  have hx0 : (encUnary x.secParam).length = κ := by simp [hk]
  have hx1 : (F.encDesc x.groupParameters).length = (F.encDesc (d κ)).length := by simp [hd]
  have hle : ∀ y : F.Carrier x.groupParameters,
      (F.encode x.groupParameters y).length ≤ elemLenBound F (d κ) := fun y => by
    rw [← hd]
    exact length_encode_le_elemLenBound F x.groupParameters y
  have hx2 := hle x.leftPublic
  have hx3 := hle x.rightPublic
  have hx4 := hle x.candidateShared
  rw [F.encDDHInput_apply]
  enc_len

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
    (Within : ℕ → Resource → Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) κ =>
        (exec (compose coinTossHybrid (crsCommitProtocol F d)) A C Z κ []).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol (compSim (coinTossComposedDummySim (crsCommitSim F d)) A)
          C Z κ []).eval)
      Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ _ Z _
  dsimp only
  have h := coinToss_crsCommit_advantage_le F d A C Z (fun _ => pure []) κ
  split_ifs at h ⊢
  · simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using h
  · simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using h

/-- Concrete DDH-to-UC distinguishing bound for composed `CRSCommitment -> CoinTossing` under
concrete `Game.IndistinguishableWithin ... (CoinTossDDHWithinTime F d) ε`: certifies
`fixedCRSRun` at a polynomially bounded concrete step schedule `T` whenever the absorbed inner
environment `absorbHybrid C coinTossHybrid (absorbAdversary C A Z)` and sampler `draw` are strict
PPT. -/
theorem coinToss_crsCommit_advantage_le_of_ddhWithin (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {ε : ℕ → ℕ → ℝ≥0}
    (hddh : Game.IndistinguishableWithin
      (fun D κ => F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
      (fun D κ => F.ddhRandomGame (fun n => PMF.pure (d n)) D κ)
      (CoinTossDDHWithinTime F d) ε)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (draw : Computational.Sampler)
    (hZ : (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)).IsPPT
      fcomPartyPort crsCommitRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ κ,
      Game.advantage
        (Computational.sampled
          (exec (compose coinTossHybrid (crsCommitProtocol F d)) A C Z) draw κ)
        (Computational.sampled
          (exec fcoin.toProtocol (compSim (coinTossComposedDummySim (crsCommitSim F d)) A) C Z)
          draw κ) ≤
        if (0 : Fin 2) ∈ C then
          if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
        else
          ε κ (T κ) + 7 / (2 : ℝ≥0) ^ κ := by
  have hDDH := isPPT_fixedCRSRun F C hZ hdraw
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hDDH
  obtain ⟨c₀, d₀, hle₀⟩ := ht₀.exists_le
  have hdesc : PolynomiallyBounded (fun κ => (F.encDesc (d κ)).length) := by
    obtain ⟨c, k, hck⟩ := hd.polyBounded_length.exists_le
    exact PolynomiallyBounded.of_forall_le c k fun κ => by simpa using hck κ
  have hel : PolynomiallyBounded (fun κ => elemLenBound F (d κ)) := by
    obtain ⟨c, k, hck⟩ := (computableInPolyTime_elemLenBound F hd).polyBounded_length.exists_le
    exact PolynomiallyBounded.of_forall_le c k fun κ => by simpa using hck κ
  let L : ℕ → ℕ := fun κ =>
    16 * κ + 16 * (F.encDesc (d κ)).length + 30 * elemLenBound F (d κ) + 30
  have hL : PolynomiallyBounded L :=
    (((PolynomiallyBounded.const 16 |>.mul .id).add
      (PolynomiallyBounded.const 16 |>.mul hdesc)).add
      (PolynomiallyBounded.const 30 |>.mul hel)).add (.const 30)
  let T : ℕ → ℕ := fun κ => c₀ * (L κ + 1) ^ d₀
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c₀).mul ((hL.add (.const 1)).pow d₀)
  refine ⟨T, hT, fun κ => ?_⟩
  have hbound := coinToss_crsCommit_advantage_le F d A C Z draw κ
  by_cases h0 : (0 : Fin 2) ∈ C
  · split_ifs at hbound ⊢
    all_goals exact hbound
  · split_ifs at hbound ⊢
    have hD : CoinTossDDHWithinTime F d κ (T κ)
        (fixedCRSRun F C (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)) draw) :=
      ⟨t₀, hcomp, fun x hx hd' =>
        (hle₀ x).trans (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (length_encDDHInput_le F d κ x hx hd') 1) d₀))⟩
    exact hbound.trans (add_le_add (hddh κ (T κ) _ hD) le_rfl)

/-- Asymptotic computational DDH bridge for composed `CRSCommitment -> CoinTossing`: if
`ε κ (T κ)` is negligible along every polynomially bounded step schedule `T`, then any strict-PPT
absorbed inner tester achieves negligible distinguishing advantage for
`compose coinTossHybrid (crsCommitProtocol F d)` realizing `fcoin`. -/
theorem coinToss_crsCommit_close_of_ddhWithin (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {ε : ℕ → ℕ → ℝ≥0}
    (hddh : Game.IndistinguishableWithin
      (fun D κ => F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
      (fun D κ => F.ddhRandomGame (fun n => PMF.pure (d n)) D κ)
      (CoinTossDDHWithinTime F d) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun κ => ε κ (T κ)))
    (hddhAsymp : F.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (hZ : (absorbHybrid C coinTossHybrid (absorbAdversary C A Z)).IsPPT
      fcomPartyPort crsCommitRealNetPort) :
    Computational.Close
      (exec (compose coinTossHybrid (crsCommitProtocol F d)) A C Z)
      (exec fcoin.toProtocol (compSim (coinTossComposedDummySim (crsCommitSim F d)) A) C Z) := by
  intro draw hdraw
  obtain ⟨T, hT, hbound⟩ := coinToss_crsCommit_advantage_le_of_ddhWithin F hd hddh A C Z draw
    hZ hdraw
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact negligible_of_le negligible_zero fun κ => by
        have hk := hbound κ
        split_ifs at hk
        exact hk
    · have hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹) :=
        hddhAsymp.negligible_expected_inv_order.congr fun κ => by simp [PMF.pure_apply]
      exact negligible_of_le (hord.add (negligible_const_div_two_pow 1)) fun κ => by
        have hk := hbound κ
        split_ifs at hk
        simpa using hk
  · exact negligible_of_le ((hneg T hT).add (negligible_const_div_two_pow 7)) fun κ => by
      have hk := hbound κ
      split_ifs at hk
      simpa using hk

end Cslib.Crypto.Protocols.UC
