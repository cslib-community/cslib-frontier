/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.VSSConcrete
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcVss

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ## Concrete `(23, 11, 2)` Schnorr group, Shamir parameters, and share codec -/

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev F23 : Type := ZMod d23.order

private abbrev G23 : Type := SchnorrGroup.Carrier d23

private def g23 : G23 := SchnorrGroup.generator d23

private theorem hg23 : g23 ≠ 0 := SchnorrGroup.generator_ne_zero d23

private def params23 : Shamir.Params F23 (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : F23)
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  point_nonzero := by
    intro i
    fin_cases i <;> decide

private def codec23 : ShareCodec F23 where
  enc x := List.replicate x.val true
  dec w := if w.all id ∧ w.length < 11 then some (w.length : F23) else none
  dec_enc x := by
    have hlt : x.val < 11 := by
      change x.val < d23.order
      exact x.val_lt
    simp [List.all_replicate, hlt]

/-! ## Concrete deal-phase privacy and hiding-impossibility separation -/

private def leak23 (x : F23) : Bool := decide (x = 0)

private def envDeal23 {L : Type} :
    Environment 3 (VSSInput F23) (VSSOutput F23)
      (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
      (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 L)) := fun _ _ => do
  let _ ← queryParty 0 .openReq
  let r ← queryParty 1 .poll
  return decide (r = some .dealt)

private theorem envDeal23_queriesSatisfy {L : Type}
    {P : (Fin 3 × VSSInput F23) ⊕ (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23)) → Prop}
    (h0 : P (.inl (0, .openReq))) (h1 : P (.inl (1, .poll))) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy P (@envDeal23 L κ z) := by
  dsimp only [ProbOracleComp.QueriesSatisfy, envDeal23, queryParty]
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0)
    ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (0, VSSInput.openReq)))).mono
      (by simp [h0]))
    fun _ => ?_).mono (by simp)
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0)
    ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (1, VSSInput.poll)))).mono
      (by simp [h1]))
    fun r => ?_).mono (by simp)
  exact OracleComp.IsCostBounded.pure (decide (r = some VSSOutput.dealt)) 0

private abbrev testDeal23 {L : Type} :
    UCTest 3 (VSSInput F23) (VSSOutput F23)
      (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
      (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 L)) where
  corrupted := {0}
  env := envDeal23
  aux := [true]

private theorem fvss_dealPrivacy_eq_23 (κ : ℕ) (z : List Bool) :
    exec (fvssAfterDeal 3 0 F23 Bool leak23 1).toProtocol
        (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
          (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Bool)))
        {0} envDeal23 κ z =
      exec (fvssAfterDeal 3 0 F23 Bool leak23 2).toProtocol
        (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
          (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Bool)))
        {0} envDeal23 κ z :=
  fvss_dealPrivacy_eq 0 leak23
    (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
      (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Bool)))
    {0} envDeal23 κ z (s₁ := (1 : F23)) (s₂ := (2 : F23)) (by decide)
    (envDeal23_queriesSatisfy (P := EnvNoHonestOpenReq {0})
      (Finset.mem_singleton_self _) trivial κ z)

private theorem dealPrivacy_advantage_23 (κ : ℕ) :
    Game.advantage
      (ucGame (fvssAfterDeal 3 0 F23 Bool leak23 1).toProtocol
        (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
          (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Bool)))
        testDeal23 κ)
      (ucGame (fvssAfterDeal 3 0 F23 Bool leak23 2).toProtocol
        (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
          (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Bool)))
        testDeal23 κ) ≤ 0 ∧
    Game.advantage
      (ucGame (fvssAfterDeal 3 0 F23 Unit (fun _ => ()) 3).toProtocol
        (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
          (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Unit)))
        testDeal23 κ)
      (ucGame (fvssAfterDeal 3 0 F23 Unit (fun _ => ()) 7).toProtocol
        (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
          (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Unit)))
        testDeal23 κ) ≤ 0 :=
  ⟨fvssAfterDeal_indistinguishableWithin (Resource := Unit) 0 leak23
      (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
        (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Bool)))
      (s₁ := (1 : F23)) (s₂ := (2 : F23)) (by decide)
      κ () testDeal23 (envDeal23_queriesSatisfy (P := EnvNoHonestOpenReq {0})
        (Finset.mem_singleton_self _) trivial κ [true]),
    fvssAfterDeal_indistinguishableWithin (Resource := Unit) 0 (fun _ => ())
      (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
        (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Unit)))
      (s₁ := (3 : F23)) (s₂ := (7 : F23)) rfl
      κ () testDeal23 (envDeal23_queriesSatisfy (P := EnvNoHonestOpenReq {0})
        (Finset.mem_singleton_self _) trivial κ [true])⟩

private inductive HidingProbeState : Type
  | idle
  | dealerQueried

private def simHiding23 : Adversary 3
    (RoutedNetQ 3 (VSSInput F23) (VSSFullNetQ 3 F23 G23 params23.threshold))
    (RoutedNetR (VSSOutput F23) (VSSFullNetR 3 F23 G23 params23.threshold))
    (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
    (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Unit)) := fun _ _ =>
  { State := HidingProbeState
    init := pure .idle
    handle := fun q s => match q with
      | .inl _ => pure (.inr (.inl .ack), s)
      | .inr (.inl .stepDealer) => do
        let _ ← ProbOracleComp.query (.inr .poll)
        return (.inr (.inl .ack), .dealerQueried)
      | .inr (.inr (.inr (.commitB .poll))) =>
        let C_vec? := match s with
          | .dealerQueried => some (fun (_ : Fin (params23.threshold + 1)) => g23)
          | .idle => none
        return (.inr (.inr (.inr (.commitR (.status C_vec? C_vec? ∅)))), s)
      | .inr _ => return (.inr (.inl .ack), s) }

/-- End-to-end `1 / 2` separation at `(23, 11, 2)`: the commit-leak test succeeds with
probability `1` against `vssProtocol` and `1 / 2` against `fvssHiding` under `simHiding23`, so
the advantage is exactly `1 / 2` and every `1 / 4`-bounded or asymptotic realization fails. -/
private theorem hidingSeparation_23 (κ : ℕ) :
    Game.succProbability
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 F23 G23 params23.threshold g23) κ) = 1 ∧
      Game.succProbability
        (ucGame (fvssHiding 3 0 F23).toProtocol simHiding23
          (commitLeakTest 3 0 F23 G23 params23.threshold g23) κ) = 1 / 2 ∧
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 F23 G23 params23.threshold g23) κ)
        (ucGame (fvssHiding 3 0 F23).toProtocol simHiding23
          (commitLeakTest 3 0 F23 G23 params23.threshold g23) κ) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23))
        (ucGame (fvssHiding 3 0 F23).toProtocol simHiding23)
        ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (vssProtocol 3 0 F23 G23 params23 g23 codec23)
        (fvssHiding 3 0 F23).toProtocol 1 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ RealizesWithin (vssProtocol 3 0 F23 G23 params23 g23 codec23)
        (fvssHiding 3 0 F23) 1 (fun _ _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ Realizes (vssProtocol 3 0 F23 G23 params23 g23 codec23) (fvssHiding 3 0 F23) :=
  ⟨succProbability_vssProtocol_commitLeakTest 3 0 F23 G23 params23 hg23 codec23 κ,
    succProbability_fvssHiding_commitLeakTest 3 0 F23 G23 params23.threshold g23 simHiding23 κ,
    advantage_vssProtocol_fvssHiding_commitLeakTest 3 0 F23 G23 params23 hg23 codec23
      simHiding23 κ,
    not_vssProtocol_indistinguishableWithin_fvssHiding 3 0 F23 G23 params23 hg23 codec23
      simHiding23 (fun _ _ => (1 / 4 : ℝ≥0)) κ (by norm_num),
    not_vssProtocol_emulatesDummyWithin_fvssHiding 3 0 F23 G23 params23 hg23 codec23
      1 (fun _ _ => (1 / 4 : ℝ≥0)) κ (by norm_num),
    not_vssProtocol_realizesWithin_fvssHiding 3 0 F23 G23 params23 hg23 codec23
      1 (fun _ _ _ => (1 / 4 : ℝ≥0)) κ (by norm_num),
    not_vssProtocol_realizes_fvssHiding 3 0 F23 G23 params23 hg23 codec23⟩

/-! ## Concrete simulator, UC realization, and UC composition -/

private abbrev FullAdvQ23 : Type :=
  RoutedNetQ 3 (VSSInput F23) (VSSFullNetQ 3 F23 G23 params23.threshold)

private abbrev FullAdvR23 : Type :=
  RoutedNetR (VSSOutput F23) (VSSFullNetR 3 F23 G23 params23.threshold)

private abbrev envFull23 (C : Finset (Fin 3)) :
    UCTest 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23 where
  corrupted := C
  env _ _ := do
    let _ ← queryParty 0 (.deal 5)
    let _ ← queryAdv (.inr (.inl .stepDealer))
    let r ← queryParty 1 .poll
    return decide (r = some .dealt)
  aux := [false, true]

private theorem vssProtocol_dummy_23 (κ : ℕ) :
    Game.advantage
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) (envFull23 {0}) κ)
        (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
          (vssSim 3 0 F23 G23 params23 g23 codec23) (envFull23 {0}) κ) ≤ 0 ∧
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) (envFull23 {2}) κ)
        (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
          (vssSim 3 0 F23 G23 params23 g23 codec23) (envFull23 {2}) κ) ≤ 0 :=
  ⟨vssProtocol_dummy_indistinguishableWithin (Resource := ULift.{1} ℕ)
      3 0 F23 G23 params23 hg23 codec23 κ ⟨3⟩ (envFull23 {0})
      ⟨fun h => False.elim (h (by decide)), fun _ => by decide⟩,
    vssProtocol_dummy_indistinguishableWithin (Resource := ULift.{1} ℕ)
      3 0 F23 G23 params23 hg23 codec23 κ ⟨3⟩ (envFull23 {2})
      ⟨fun _ => by decide, fun h => by simp at h⟩⟩

private abbrev fullAdv23 : ExecAdversary 3 (VSSInput F23) (VSSOutput F23)
    (VSSFullNetQ 3 F23 G23 params23.threshold)
    (VSSFullNetR 3 F23 G23 params23.threshold) FullAdvQ23 FullAdvR23 :=
  dummyAdversary 3 FullAdvQ23 FullAdvR23

private theorem fullAdv23_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (fullAdv23 κ C).IsBounded 1 := by
  simpa using dummyAdversary_polyBounded 3 FullAdvQ23 FullAdvR23 κ C

private theorem vssProtocol_compSim_corrupt_23 (κ : ℕ) :
    Game.advantage
      (ucGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) fullAdv23 (envFull23 {0}) κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23)
        (envFull23 {0}) κ) ≤ 0 :=
  vssProtocol_compSim_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 fullAdv23 κ ⟨3⟩ (envFull23 {0})
    ⟨fun h => False.elim (h (by decide)), fun _ => by decide⟩

private theorem vssProtocol_threshold_23 (κ : ℕ) :
    Game.advantage
      (ucGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) fullAdv23 (envFull23 {2}) κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23)
        (envFull23 {2}) κ) ≤ 0 :=
  vssProtocol_threshold_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 (by decide) fullAdv23 κ ⟨3⟩ (envFull23 {2})
    (show ({2} : Finset (Fin 3)).card ≤ params23.threshold by decide)

private def rho23 : HybridProtocol 3 (VSSInput F23) (VSSOutput F23) Unit Unit
    (VSSInput F23) (VSSOutput F23) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q s => match q with
      | .inl (i, .deal x) => do
        let r ← ProbOracleComp.query (i, .deal (x + 1))
        return (r, s)
      | .inl (i, .openReq) => do
        let r ← ProbOracleComp.query (i, .openReq)
        return (r, s)
      | .inl (i, .poll) => do
        let r ← ProbOracleComp.query (i, .poll)
        return (r, s)
      | .inr () => return ((), s) }

private abbrev CompAdvQ23 : Type :=
  RoutedNetQ 3 (VSSInput F23) (Unit ⊕ FullAdvQ23)

private abbrev CompAdvR23 : Type :=
  RoutedNetR (VSSOutput F23) (Unit ⊕ FullAdvR23)

private abbrev compAdv23 : ExecAdversary 3 (VSSInput F23) (VSSOutput F23)
    (Unit ⊕ FullAdvQ23) (Unit ⊕ FullAdvR23) CompAdvQ23 CompAdvR23 :=
  dummyAdversary 3 CompAdvQ23 CompAdvR23

private theorem compAdv23_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (compAdv23 κ C).IsBounded 1 := by
  simpa using dummyAdversary_polyBounded 3 CompAdvQ23 CompAdvR23 κ C

private abbrev envComp23 (C : Finset (Fin 3)) :
    UCTest 3 (VSSInput F23) (VSSOutput F23) CompAdvQ23 CompAdvR23 where
  corrupted := C
  env _ _ := do
    let _ ← queryParty 0 (.deal 4)
    let _ ← queryAdv (.inr (.inr (.inr (.inl .stepDealer))))
    let r ← queryParty 1 .poll
    return decide (r = some (.reconstructed 5))
  aux := [true, false]

private theorem vssProtocol_compose_23 (κ : ℕ) :
    Game.advantage
      (ucGame (compose rho23 (vssProtocol 3 0 F23 G23 params23 g23 codec23)) compAdv23
        (envComp23 {2}) κ)
      (ucGame (compose rho23 (fvssCommitted 3 0 F23 G23 g23).toProtocol)
        (compSim (hybridSim (vssSim 3 0 F23 G23 params23 g23 codec23)) compAdv23)
        (envComp23 {2}) κ) ≤ 0 :=
  vssProtocol_compose_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 rho23 compAdv23 κ ⟨3⟩ (envComp23 {2})
    ⟨fun _ => by decide, fun h => by simp at h⟩

/-! ## Concrete call budgets -/

/-- Concrete call budgets at `(23, 11, 2)`: the commit-leak environment makes `4` calls (pointwise
and as a constant polynomial), `vssSim` makes `2`, and compiling the `1`-call dummy adversaries
through `vssSim` and `hybridSim vssSim` gives simulators of budgets `5 = ucCompSimBound 2 1` and
`7 = ucCompSimBound 3 1`. -/
private theorem budgets_23 (κ : ℕ) (C : Finset (Fin 3)) :
    OracleComp.IsQueryBounded (commitLeakEnv 3 0 F23 G23 params23.threshold g23 κ []) 4 ∧
      ucWithinCalls κ 4 (commitLeakTest 3 0 F23 G23 params23.threshold g23) ∧
      (commitLeakEnv 3 0 F23 G23 params23.threshold g23).PolyBounded (Polynomial.C 4) ∧
      (vssSim 3 0 F23 G23 params23 g23 codec23 κ C).IsBounded 2 ∧
      (vssSim 3 0 F23 G23 params23 g23 codec23).PolyBounded (Polynomial.C 2) ∧
      ((compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23) κ C).IsBounded 5 ∧
      ((compSim (hybridSim (vssSim 3 0 F23 G23 params23 g23 codec23)) compAdv23) κ C).IsBounded
        7 :=
  ⟨commitLeakEnv_isQueryBounded 3 0 F23 G23 params23.threshold g23 κ [],
    ucWithinCalls_commitLeakTest 3 0 F23 G23 params23.threshold g23 κ,
    commitLeakEnv_polyBounded 3 0 F23 G23 params23.threshold g23,
    vssSim_isBounded 3 0 F23 G23 params23 g23 codec23 κ C,
    vssSim_polyBounded 3 0 F23 G23 params23 g23 codec23,
    vssProtocol_compSim_isBounded 3 0 F23 G23 params23 g23 codec23 fullAdv23
      (fullAdv23_isBounded κ C),
    vssProtocol_compose_sim_isBounded 3 0 F23 G23 params23 g23 codec23 compAdv23
      (compAdv23_isBounded κ C)⟩

end CslibFrontierTests.Crypto.ConcreteUcVss
