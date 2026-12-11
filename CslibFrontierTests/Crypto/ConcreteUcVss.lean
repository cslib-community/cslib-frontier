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
    (envDeal23_queriesSatisfy (P := NoHonestOpenReq {0})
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
      κ () testDeal23 (envDeal23_queriesSatisfy (P := NoHonestOpenReq {0})
        (Finset.mem_singleton_self _) trivial κ [true]),
    fvssAfterDeal_indistinguishableWithin (Resource := Unit) 0 (fun _ => ())
      (dummyAdversary 3 (RoutedNetQ 3 (VSSInput F23) (VSSBackQ 3 F23))
        (RoutedNetR (VSSOutput F23) (VSSBackR 3 F23 Unit)))
      (s₁ := (3 : F23)) (s₂ := (7 : F23)) rfl
      κ () testDeal23 (envDeal23_queriesSatisfy (P := NoHonestOpenReq {0})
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

private abbrev FullNetQ23 : Type := VSSFullNetQ 3 F23 G23 params23.threshold

private abbrev CompAdvQ23 : Type :=
  RoutedNetQ 3 (VSSInput F23) (Unit ⊕ FullAdvQ23)

private abbrev CompAdvR23 : Type :=
  RoutedNetR (VSSOutput F23) (Unit ⊕ FullAdvR23)

private def fullStep23 (q : FullNetQ23) :
    ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) FullAdvR23 :=
  queryAdv (.inr q)

private def compStep23 (q : FullNetQ23) :
    ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) CompAdvQ23 CompAdvR23) CompAdvR23 :=
  queryAdv (.inr (.inr (.inr q)))

private def advBackList23 {Q R Ret : Type}
    (step : FullNetQ23 → ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) Ret) :
    List (VSSNetBackQ 3 F23 G23 params23.threshold) →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) Unit
  | [] => pure ()
  | q :: rest => do
    let _ ← step (.inr (.inr q))
    advBackList23 step rest

private def dealComplainQs23 (a b c : Fin 3) : List (VSSNetBackQ 3 F23 G23 params23.threshold) :=
  [ .complainB c (.corruptBroadcast (some false))
  , .complainB a .finalize, .complainB b .finalize
  , .complainB a (.deliver a), .complainB b (.deliver a), .complainB c (.deliver a)
  , .complainB a (.deliver b), .complainB b (.deliver b), .complainB c (.deliver b) ]

private def openDeliverQs23 (a b obs : Fin 3) : List (VSSNetBackQ 3 F23 G23 params23.threshold) :=
  [ .openB a .finalize, .openB b .finalize
  , .openB a (.deliver obs), .openB b (.deliver obs) ]

private def checkAndFinishDealProg {Q R Ret : Type}
    (step : FullNetQ23 → ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) Ret)
    (a b c : Fin 3) :
    ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) (Option (VSSOutput F23)) := do
  let _ ← step (.inl (.stepPartyCheck a))
  let _ ← step (.inl (.stepPartyCheck b))
  advBackList23 step (dealComplainQs23 a b c)
  let _ ← step (.inl (.stepFinishDeal a))
  let _ ← step (.inl (.stepFinishDeal b))
  queryParty a .poll

private def openAndFinishProg {Q R Ret : Type}
    (step : FullNetQ23 → ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) Ret)
    (a b obs : Fin 3) :
    ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) (Option (VSSOutput F23)) := do
  let _ ← queryParty a .openReq
  let _ ← queryParty b .openReq
  let _ ← step (.inl (.stepOpen a))
  let _ ← step (.inl (.stepOpen b))
  advBackList23 step (openDeliverQs23 a b obs)
  let _ ← step (.inl (.stepFinishOpen obs))
  queryParty obs .poll

private def honestE2EProg {Q R Ret : Type}
    (step : FullNetQ23 → ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) Ret)
    (dealSecret : F23) :
    ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) Q R) Bool := do
  advBackList23 step [.shareB 0 .arm, .shareB 1 .arm]
  let _ ← queryParty 0 (.deal dealSecret)
  let _ ← step (.inl .stepDealer)
  advBackList23 step
    [ .shareB 0 .deliver, .shareB 1 .deliver
    , .commitB .finalize, .commitB (.deliver 0), .commitB (.deliver 1) ]
  let da ← checkAndFinishDealProg step 0 1 2
  let ob ← openAndFinishProg step 0 1 1
  return decide (da = some .dealt ∧ ob = some (.reconstructed (5 : F23)))

private noncomputable def corruptRand23 : Shamir.Randomness params23 := fun _ => 2

private noncomputable def corruptE2EProg :
    ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) Bool := do
  let C_vec := Shamir.Feldman.commit params23 g23 corruptRand23 5
  advBackList23 fullStep23
    [ .shareB 1 .arm, .shareB 2 .arm
    , .commitB (.corruptBroadcast (some C_vec)) ]
  let _ ← fullStep23
    (.inr (.inl (0, .sendShare 1 (codec23.enc (Shamir.share params23 corruptRand23 5 1)))))
  let _ ← fullStep23
    (.inr (.inl (0, .sendShare 2 (codec23.enc (Shamir.share params23 corruptRand23 5 2)))))
  advBackList23 fullStep23
    [ .shareB 1 .deliver, .shareB 2 .deliver
    , .commitB (.deliver 1), .commitB (.deliver 2) ]
  let d1 ← checkAndFinishDealProg fullStep23 1 2 0
  let o2 ← openAndFinishProg fullStep23 1 2 2
  return decide (d1 = some .dealt ∧ o2 = some (.reconstructed (5 : F23)))

private def envHonest23 :
    UCTest 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23 where
  corrupted := {2}
  env _ _ := honestE2EProg fullStep23 5
  aux := [false, true]

private noncomputable def envCorrupt23 :
    UCTest 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23 where
  corrupted := {0}
  env _ _ := corruptE2EProg
  aux := [false, true]

private def mkSt23 (C : Finset (Fin 3)) (κ : ℕ)
    (stH : VSSHybridState 3 F23 G23 params23)
    (stN : VSSNetState 3 F23 G23 params23.threshold) :
    (corruptRouter C (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).State :=
  (stH, stN)

private theorem vssProtocol_init_eval_23 (C : Finset (Fin 3)) (κ : ℕ) :
    (corruptRouter C (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).init.eval =
      PMF.pure (mkSt23 C κ {} (UCVSS.VSSNetState.init 3 0 F23 G23 params23.threshold κ C)) := by
  dsimp only [mkSt23, corruptRouter, vssProtocol, compose, UCVSS.vssHybrid, UCVSS.fvssNet,
    IdealFunctionality.toProtocol, Machine.comp, hybridWrap, hybridWrapWith]
  erw [pure_bind, pure_bind, ProbComp.eval_pure]

private theorem stepQuery_bind_23 (C : Finset (Fin 3)) (κ : ℕ) {α : Type}
    (q : (Fin 3 × VSSInput F23) ⊕ FullAdvQ23)
    (s : (corruptRouter C (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).State)
    (cont : protocolSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23 q →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) α) :
    Machine.closeEval ((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
        (ProbOracleComp.query q >>= cont) s) =
      (Machine.closeEval (((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).handle q).run s)).bind
          fun p => Machine.closeEval ((corruptRouter C
            (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom (cont p.1) p.2) := by
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]

private theorem stepQuery_pure_23 (C : Finset (Fin 3)) (κ : ℕ) {α : Type}
    (q : (Fin 3 × VSSInput F23) ⊕ FullAdvQ23)
    {r : protocolSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23 q}
    (stH stH' : VSSHybridState 3 F23 G23 params23)
    (stN stN' : VSSNetState 3 F23 G23 params23.threshold)
    (cont : protocolSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23 q →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) α)
    (hstep : Machine.closeEval (((corruptRouter C
      (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).handle q).run (stH, stN)) =
        PMF.pure (r, (stH', stN'))) :
    Machine.closeEval ((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
        (ProbOracleComp.query q >>= cont) (mkSt23 C κ stH stN)) =
      Machine.closeEval ((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom (cont r)
        (mkSt23 C κ stH' stN')) := by
  rw [stepQuery_bind_23]
  erw [hstep, PMF.pure_bind]
  rfl

private theorem reconstructFromOpens_eq_some_23 (r : Shamir.Randomness params23) (s : F23)
    {S : Finset (Fin 3)} (hS : params23.threshold + 1 ≤ S.card)
    {shares : Fin 3 → Option F23}
    (hshares : ∀ j, shares j = if j ∈ S then some (Shamir.share params23 r s j) else none) :
    reconstructFromOpens params23 g23 (Shamir.Feldman.commit params23 g23 r s) shares =
      some s := by
  rw [funext hshares]
  dsimp only [reconstructFromOpens]
  have hJ_eq : ∀ {p : Fin 3 → Prop} [DecidablePred p],
      (∀ j, p j ↔ j ∈ S) → Finset.univ.filter p = S := fun {p} _ hp => by
    ext j; simp [hp j]
  rw [hJ_eq fun j => by by_cases hj : j ∈ S <;> simp [hj, Shamir.Feldman.verifyShare_commit]]
  simp only [hS, ↓reduceIte]
  refine congrArg some ((congrArg (Shamir.reconstruct params23 S) (funext fun j => ?_)).trans
    (Shamir.reconstruct_share_eq_secret params23 r s hS))
  simp [j.property, Shamir.Feldman.verifyShare_commit]

private theorem closeEval_runFrom_advBackList23 (C : Finset (Fin 3)) (κ : ℕ) {α : Type}
    (qs : List (VSSNetBackQ 3 F23 G23 params23.threshold))
    (stH : VSSHybridState 3 F23 G23 params23) (stN : VSSNetState 3 F23 G23 params23.threshold)
    (cont : Unit →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) α) :
    Machine.closeEval ((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
        (advBackList23 fullStep23 qs >>= cont) (mkSt23 C κ stH stN)) =
      Machine.closeEval ((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom (cont ())
        (mkSt23 C κ stH (qs.foldl (fun s q => (s.onBackdoor q).2) stN))) := by
  induction qs generalizing stN with
  | nil => simp [advBackList23, pure_bind]
  | cons q rest ih =>
    dsimp only [advBackList23, fullStep23, queryAdv, List.foldl_cons]
    rw [bind_assoc, stepQuery_pure_23 C κ (.inr (.inr (.inr (.inr q)))) stH stH stN
      (stN.stepRouted 0 codec23 C (.inr q)).2 _
      (UCVSS.closeEval_real_subNet 0 params23 g23 codec23 κ C (.inr q) stH stN)]
    exact ih (stN.onBackdoor q).2

private structure DealDelivered23 (C : Finset (Fin 3)) (r : Shamir.Randomness params23) (s : F23)
    (a b c : Fin 3) (stH : VSSHybridState 3 F23 G23 params23)
    (stN : VSSNetState 3 F23 G23 params23.threshold) : Prop where
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  cover : ∀ j : Fin 3, j = a ∨ j = b ∨ j = c
  corrupt_eq : C = {c}
  chkA : stH.checked a = false
  chkB : stH.checked b = false
  dealOutA : stH.dealOut a = none
  dealOutB : stH.dealOut b = none
  openReqA : stH.openReq a = false
  openReqB : stH.openReq b = false
  openSentA : stH.openSent a = false
  openSentB : stH.openSent b = false
  openOutB : stH.openOut b = none
  openOutA : stH.openOut a = none
  commitOutcome : stN.commitBcast.outcome = some (some (Shamir.Feldman.commit params23 g23 r s))
  commitDelA : a ∈ stN.commitBcast.delivered
  commitDelB : b ∈ stN.commitBcast.delivered
  shareDelA : (stN.shareChan a).delivered = true
  shareMsgA : (stN.shareChan a).msg = some (codec23.enc (Shamir.share params23 r s a))
  shareDelB : (stN.shareChan b).delivered = true
  shareMsgB : (stN.shareChan b).msg = some (codec23.enc (Shamir.share params23 r s b))
  complainInit : stN.complainBcast = fun k => { senderCorrupt := decide (k ∈ C) }
  openInit : stN.openBcast = fun k => { senderCorrupt := decide (k ∈ C) }

private structure DealtReady23 (C : Finset (Fin 3)) (r : Shamir.Randomness params23) (s : F23)
    (a b c : Fin 3) (stH : VSSHybridState 3 F23 G23 params23)
    (stN : VSSNetState 3 F23 G23 params23.threshold) : Prop where
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  corrupt_eq : C = {c}
  dealOutA : stH.dealOut a = some true
  dealOutB : stH.dealOut b = some true
  dealCommitA : stH.dealCommit a = some (Shamir.Feldman.commit params23 g23 r s)
  dealCommitB : stH.dealCommit b = some (Shamir.Feldman.commit params23 g23 r s)
  shareA : stH.partyShare a = some (Shamir.share params23 r s a)
  shareB : stH.partyShare b = some (Shamir.share params23 r s b)
  openReqA : stH.openReq a = false
  openReqB : stH.openReq b = false
  openSentA : stH.openSent a = false
  openSentB : stH.openSent b = false
  openOutA : stH.openOut a = none
  openOutB : stH.openOut b = none
  openInit : stN.openBcast = fun k => { senderCorrupt := decide (k ∈ C) }

private theorem stepPartyCheck_one_23 (j : Fin 3)
    {r : Shamir.Randomness params23} {s : F23}
    {stH : VSSHybridState 3 F23 G23 params23}
    {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hchk : stH.checked j = false)
    (hdel : j ∈ stN.commitBcast.delivered)
    (hcomm : stN.commitBcast.outcome = some (some (Shamir.Feldman.commit params23 g23 r s)))
    (hsdel : (stN.shareChan j).delivered = true)
    (hsmsg : (stN.shareChan j).msg = some (codec23.enc (Shamir.share params23 r s j)))
    (hcomp : stN.complainBcast j = { senderCorrupt := false }) :
    UCVSS.stepPartyCheckPure 0 params23 g23 codec23 j stH stN =
      ({ stH with
          checked := Function.update stH.checked j true
          partyShare := Function.update stH.partyShare j (some (Shamir.share params23 r s j)) },
       { stN with
          shareChan := Function.update stN.shareChan j
            { (stN.shareChan j) with receiverActive := true }
          complainBcast := Function.update stN.complainBcast j
            { senderCorrupt := false, submitted := some false } }) := by
  dsimp only [UCVSS.stepPartyCheckPure, VSSNetState.onInput, BroadcastState.onInput, SmtState.input]
  simp [hchk, hdel, hcomm, hsdel, hsmsg, codec23.dec_enc, Shamir.Feldman.verifyShare_commit, hcomp]

private theorem partyCheckPair_facts_23 {C : Finset (Fin 3)} {r : Shamir.Randomness params23}
    {s : F23} {a b c : Fin 3} {stH : VSSHybridState 3 F23 G23 params23}
    {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hinv : DealDelivered23 C r s a b c stH stN) :
    let p₁ := UCVSS.stepPartyCheckPure 0 params23 g23 codec23 a stH stN
    let p₂ := UCVSS.stepPartyCheckPure 0 params23 g23 codec23 b p₁.1 p₁.2
    p₂.1 = { stH with
        checked := Function.update (Function.update stH.checked a true) b true
        partyShare := Function.update
          (Function.update stH.partyShare a (some (Shamir.share params23 r s a)))
          b (some (Shamir.share params23 r s b)) } ∧
      p₂.2.commitBcast = stN.commitBcast ∧
      p₂.2.openBcast = stN.openBcast ∧
      ∀ k, p₂.2.complainBcast k =
        if k = b then { senderCorrupt := false, submitted := some false }
        else if k = a then { senderCorrupt := false, submitted := some false }
        else { senderCorrupt := decide (k ∈ C) } := by
  intro p₁ p₂
  have haC : a ∉ C := by simp [hinv.corrupt_eq, hinv.hac]
  have hbC : b ∉ C := by simp [hinv.corrupt_eq, hinv.hbc]
  have hp1 := stepPartyCheck_one_23 a hinv.chkA hinv.commitDelA hinv.commitOutcome
    hinv.shareDelA hinv.shareMsgA (by simp [hinv.complainInit, haC])
  have hp2 := stepPartyCheck_one_23 b (r := r) (s := s) (stH := p₁.1) (stN := p₁.2)
    (by simp [p₁, hp1, hinv.chkB, hinv.hab.symm])
    (by simp [p₁, hp1, hinv.commitDelB])
    (by simp [p₁, hp1, hinv.commitOutcome])
    (by simp [p₁, hp1, hinv.hab.symm, hinv.shareDelB])
    (by simp [p₁, hp1, hinv.hab.symm, hinv.shareMsgB])
    (by simp [p₁, hp1, hinv.hab.symm, hinv.complainInit, hbC])
  refine ⟨by simp [p₂, p₁, hp2, hp1], by simp [p₂, p₁, hp2, hp1], by simp [p₂, p₁, hp2, hp1],
    fun k => ?_⟩
  simp only [p₂, p₁, hp2, hp1, hinv.complainInit]
  by_cases hkb : k = b <;> by_cases hka : k = a <;> simp [Function.update, hkb, hka]

private theorem stepFinishDeal_one_23 (j : Fin 3)
    {r : Shamir.Randomness params23} {s : F23}
    {stH : VSSHybridState 3 F23 G23 params23}
    {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hdo : stH.dealOut j = none)
    (hdel : j ∈ stN.commitBcast.delivered)
    (hcomm : stN.commitBcast.outcome = some (some (Shamir.Feldman.commit params23 g23 r s)))
    (hpc : UCVSS.pollComplainMap j stN = some (fun _ => some false)) :
    UCVSS.stepFinishDealPure 0 params23 g23 codec23 j stH stN =
      ({ stH with
          dealOut := Function.update stH.dealOut j (some true)
          dealCommit := Function.update stH.dealCommit j
            (some (Shamir.Feldman.commit params23 g23 r s)) }, stN) := by
  dsimp only [UCVSS.stepFinishDealPure, VSSNetState.onInput, BroadcastState.onInput]
  simp [hdo, hdel, hcomm, hpc, UCVSS.hasComplaint]

private theorem finishDealPair_facts_23 {C : Finset (Fin 3)} {r : Shamir.Randomness params23}
    {s : F23} {a b c : Fin 3} {stH : VSSHybridState 3 F23 G23 params23}
    {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hinv : DealDelivered23 C r s a b c stH stN) :
    let p₁ := UCVSS.stepPartyCheckPure 0 params23 g23 codec23 a stH stN
    let p₂ := UCVSS.stepPartyCheckPure 0 params23 g23 codec23 b p₁.1 p₁.2
    let stN₃ := (dealComplainQs23 a b c).foldl (fun s q => (s.onBackdoor q).2) p₂.2
    let p₄ := UCVSS.stepFinishDealPure 0 params23 g23 codec23 a p₂.1 stN₃
    let p₅ := UCVSS.stepFinishDealPure 0 params23 g23 codec23 b p₄.1 p₄.2
    p₄ = ({ p₂.1 with
        dealOut := Function.update p₂.1.dealOut a (some true)
        dealCommit := Function.update p₂.1.dealCommit a
          (some (Shamir.Feldman.commit params23 g23 r s)) }, stN₃) ∧
      p₅ = ({ p₄.1 with
        dealOut := Function.update p₄.1.dealOut b (some true)
        dealCommit := Function.update p₄.1.dealCommit b
          (some (Shamir.Feldman.commit params23 g23 r s)) }, stN₃) ∧
      DealtReady23 C r s a b c p₅.1 p₅.2 := by
  intro p₁ p₂ stN₃ p₄ p₅
  obtain ⟨hp2H, hp2C, hp2O, hp2Comp⟩ := partyCheckPair_facts_23 hinv
  have hN3Comm : stN₃.commitBcast = stN.commitBcast := by
    simp [stN₃, dealComplainQs23, VSSNetState.onBackdoor, p₂, p₁, hp2C]
  have hcomp3 : ∀ k, a ∈ (stN₃.complainBcast k).delivered ∧ b ∈ (stN₃.complainBcast k).delivered ∧
      (stN₃.complainBcast k).outcome = some (some false) := fun k => by
    rcases hinv.cover k with rfl | rfl | rfl <;>
      simp [stN₃, dealComplainQs23, VSSNetState.onBackdoor, BroadcastState.onBackdoor, p₂, p₁,
        hp2Comp, hinv.hab, hinv.hac, hinv.hbc, hinv.hab.symm, hinv.hac.symm, hinv.hbc.symm,
        hinv.corrupt_eq]
  have hpc : ∀ x, x = a ∨ x = b → UCVSS.pollComplainMap x stN₃ = some (fun _ => some false) :=
    fun x hx => by
      have hall : ∀ j : Fin 3, x ∈ (stN₃.complainBcast j).delivered ∧
          (stN₃.complainBcast j).outcome.isSome := fun j =>
        ⟨hx.elim (fun h => h ▸ (hcomp3 j).1) (fun h => h ▸ (hcomp3 j).2.1),
          by simp [(hcomp3 j).2.2]⟩
      simp [UCVSS.pollComplainMap, hall, fun j => (hcomp3 j).2.2]
  have hp4 := stepFinishDeal_one_23 a (r := r) (s := s) (stH := p₂.1) (stN := stN₃)
    (by simp [p₂, p₁, hp2H, hinv.dealOutA])
    (hN3Comm ▸ hinv.commitDelA) (hN3Comm ▸ hinv.commitOutcome) (hpc a (.inl rfl))
  have hp5 := stepFinishDeal_one_23 b (r := r) (s := s) (stH := p₄.1) (stN := p₄.2)
    (by simp [p₄, hp4, p₂, p₁, hp2H, hinv.dealOutB, hinv.hab.symm])
    (by simp [p₄, hp4, hN3Comm, hinv.commitDelB])
    (by simp [p₄, hp4, hN3Comm, hinv.commitOutcome])
    (by simp [p₄, hp4, hpc b (.inr rfl)])
  have hp4_2 : p₄.2 = stN₃ := by simp [p₄, hp4]
  have hp5' : p₅ = ({ p₄.1 with
      dealOut := Function.update p₄.1.dealOut b (some true)
      dealCommit := Function.update p₄.1.dealCommit b
        (some (Shamir.Feldman.commit params23 g23 r s)) }, stN₃) := by
    dsimp only [p₅]
    rw [hp5, hp4_2]
  refine ⟨hp4, hp5', ⟨hinv.hab, hinv.hac, hinv.hbc, hinv.corrupt_eq,
    by simp [hp5', p₄, hp4, hinv.hab], by simp [hp5'],
    by simp [hp5', p₄, hp4, hinv.hab], by simp [hp5'],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.hab],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.openReqA],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.openReqB],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.openSentA],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.openSentB],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.openOutA],
    by simp [hp5', p₄, hp4, p₂, p₁, hp2H, hinv.openOutB],
    by simp [hp5', stN₃, dealComplainQs23, VSSNetState.onBackdoor, p₂, p₁, hp2O,
      hinv.openInit]⟩⟩

private theorem checkAndFinishDeal_closeEval_23 (C : Finset (Fin 3)) (κ : ℕ)
    {r : Shamir.Randomness params23} {s : F23} {a b c : Fin 3}
    {stH : VSSHybridState 3 F23 G23 params23} {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hinv : DealDelivered23 C r s a b c stH stN) {α : Type}
    (cont : Option (VSSOutput F23) →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) α) :
    ∃ stH' stN', DealtReady23 C r s a b c stH' stN' ∧
      Machine.closeEval ((corruptRouter C
          (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
          (checkAndFinishDealProg fullStep23 a b c >>= cont) (mkSt23 C κ stH stN)) =
        Machine.closeEval ((corruptRouter C
          (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
          (cont (some .dealt)) (mkSt23 C κ stH' stN')) := by
  have haC : a ∉ C := by simp [hinv.corrupt_eq, hinv.hac]
  have hbC : b ∉ C := by simp [hinv.corrupt_eq, hinv.hbc]
  let p₁ := UCVSS.stepPartyCheckPure 0 params23 g23 codec23 a stH stN
  let p₂ := UCVSS.stepPartyCheckPure 0 params23 g23 codec23 b p₁.1 p₁.2
  obtain ⟨hp2H, _, _, _⟩ := partyCheckPair_facts_23 hinv
  let stN₃ := (dealComplainQs23 a b c).foldl (fun s q => (s.onBackdoor q).2) p₂.2
  let p₄ := UCVSS.stepFinishDealPure 0 params23 g23 codec23 a p₂.1 stN₃
  let p₅ := UCVSS.stepFinishDealPure 0 params23 g23 codec23 b p₄.1 p₄.2
  obtain ⟨hp4, hp5, hdealt⟩ := finishDealPair_facts_23 hinv
  have hp5_out : p₅.1.dealOut a = some true ∧ p₅.1.openOut a = stH.openOut a := by
    dsimp only [p₅, p₄, p₂, p₁]
    rw [hp5, hp4, hp2H]
    simp [hinv.hab]
  refine ⟨p₅.1, p₅.2, hdealt, ?_⟩
  dsimp only [checkAndFinishDealProg, fullStep23, queryAdv, queryParty]
  simp only [bind_assoc]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepPartyCheck a)))) (r := .inr (.inl .ack))
    stH p₁.1 stN p₁.2 _ (by rw [UCVSS.closeEval_real_stepPartyCheck]; simp [haC, p₁]; rfl)]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepPartyCheck b)))) (r := .inr (.inl .ack))
    p₁.1 p₂.1 p₁.2 p₂.2 _ (by rw [UCVSS.closeEval_real_stepPartyCheck]; simp [hbC, p₂]; rfl)]
  rw [closeEval_runFrom_advBackList23 C κ (dealComplainQs23 a b c) p₂.1 p₂.2]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepFinishDeal a)))) (r := .inr (.inl .ack))
    p₂.1 p₄.1 stN₃ p₄.2 _ (by rw [UCVSS.closeEval_real_stepFinishDeal]; simp [haC, p₄]; rfl)]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepFinishDeal b)))) (r := .inr (.inl .ack))
    p₄.1 p₅.1 p₄.2 p₅.2 _ (by rw [UCVSS.closeEval_real_stepFinishDeal]; simp [hbC, p₅]; rfl)]
  exact stepQuery_pure_23 C κ (.inl (a, .poll)) (r := some .dealt) p₅.1 p₅.1 p₅.2 p₅.2 _
    (by rw [UCVSS.closeEval_real_party]
        simp [haC, UCVSS.VSSHybridState.partyView, hp5_out.1, hp5_out.2, hinv.openOutA]
        rfl)

private theorem stepOpen_one_23 (j : Fin 3)
    {r : Shamir.Randomness params23} {s : F23}
    {stH : VSSHybridState 3 F23 G23 params23}
    {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hreq : stH.openReq j = true) (hsent : stH.openSent j = false)
    (hdo : stH.dealOut j = some true)
    (hsh : stH.partyShare j = some (Shamir.share params23 r s j))
    (hopen : stN.openBcast j = { senderCorrupt := false }) :
    (UCVSS.stepOpenPure 0 params23 codec23 j stH stN).1 =
        { stH with openSent := Function.update stH.openSent j true } ∧
      (UCVSS.stepOpenPure 0 params23 codec23 j stH stN).2.openBcast =
        Function.update stN.openBcast j
          { senderCorrupt := false, submitted := some (Shamir.share params23 r s j) } := by
  dsimp only [UCVSS.stepOpenPure, VSSNetState.onInput, BroadcastState.onInput]
  simp [hreq, hsent, hdo, hsh, hopen]

private theorem openDeliver_facts_23 {C : Finset (Fin 3)} {r : Shamir.Randomness params23}
    {s : F23} {a b obs c : Fin 3} {stH stH₂ : VSSHybridState 3 F23 G23 params23}
    {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hinv : DealtReady23 C r s a b c stH stN)
    (hst2 : stH₂ = { stH with
      openReq := Function.update (Function.update stH.openReq a true) b true }) :
    let p₃ := UCVSS.stepOpenPure 0 params23 codec23 a stH₂ stN
    let p₄ := UCVSS.stepOpenPure 0 params23 codec23 b p₃.1 p₃.2
    let stN₅ := (openDeliverQs23 a b obs).foldl (fun u q => (u.onBackdoor q).2) p₄.2
    p₃.1 = { stH₂ with openSent := Function.update stH₂.openSent a true } ∧
      p₄.1 = { p₃.1 with openSent := Function.update p₃.1.openSent b true } ∧
      UCVSS.reconstructFromOpens params23 g23 (Shamir.Feldman.commit params23 g23 r s)
        (UCVSS.pollOpenMap obs stN₅) = some s := by
  intro p₃ p₄ stN₅
  have haC : a ∉ C := by simp [hinv.corrupt_eq, hinv.hac]
  have hbC : b ∉ C := by simp [hinv.corrupt_eq, hinv.hbc]
  have hp4 := stepOpen_one_23 a (r := r) (s := s) (stH := stH₂) (stN := stN)
    (by simp [hst2, hinv.hab]) (by simp [hst2, hinv.openSentA]) (by simp [hst2, hinv.dealOutA])
    (by simp [hst2, hinv.shareA]) (by simp [hinv.openInit, haC])
  have hp4b := stepOpen_one_23 b (r := r) (s := s) (stH := p₃.1) (stN := p₃.2)
    (by dsimp only [p₃]; rw [hp4.1, hst2]; simp)
    (by dsimp only [p₃]; rw [hp4.1, hst2]; simp [hinv.hab.symm, hinv.openSentB])
    (by dsimp only [p₃]; rw [hp4.1, hst2]; simp [hinv.dealOutB])
    (by dsimp only [p₃]; rw [hp4.1, hst2]; simp [hinv.shareB])
    (by dsimp only [p₃]; simp [hp4.2, hinv.hab.symm, hinv.openInit, hbC])
  have hpo : UCVSS.pollOpenMap obs stN₅ = fun j =>
      if j ∈ ({a, b} : Finset (Fin 3)) then some (Shamir.share params23 r s j) else none := by
    ext j
    by_cases hja : j = a
    · subst hja; simp [UCVSS.pollOpenMap, stN₅, openDeliverQs23, VSSNetState.onBackdoor,
        BroadcastState.onBackdoor, p₄, p₃, hp4b.2, hp4.2, hinv.hab]
    · by_cases hjb : j = b
      · subst hjb; simp [UCVSS.pollOpenMap, stN₅, openDeliverQs23, VSSNetState.onBackdoor,
          BroadcastState.onBackdoor, p₄, p₃, hp4b.2, hja]
      · simp [UCVSS.pollOpenMap, stN₅, openDeliverQs23, VSSNetState.onBackdoor,
          BroadcastState.onBackdoor, p₄, p₃, hp4b.2, hp4.2, hinv.openInit, hja, hjb]
  refine ⟨hp4.1, hp4b.1,
    reconstructFromOpens_eq_some_23 r s (S := {a, b})
      (by simp [params23, Finset.card_pair hinv.hab]) fun j => by rw [hpo]⟩

private theorem openAndFinish_closeEval_23 (C : Finset (Fin 3)) (κ : ℕ)
    {r : Shamir.Randomness params23} {s : F23} {a b obs c : Fin 3}
    (hobs : obs = a ∨ obs = b)
    {stH : VSSHybridState 3 F23 G23 params23} {stN : VSSNetState 3 F23 G23 params23.threshold}
    (hinv : DealtReady23 C r s a b c stH stN) {α : Type}
    (cont : Option (VSSOutput F23) →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) α) :
    ∃ stH' stN',
      Machine.closeEval ((corruptRouter C
          (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
          (openAndFinishProg fullStep23 a b obs >>= cont) (mkSt23 C κ stH stN)) =
        Machine.closeEval ((corruptRouter C
          (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
          (cont (some (.reconstructed s))) (mkSt23 C κ stH' stN')) := by
  have haC : a ∉ C := by simp [hinv.corrupt_eq, hinv.hac]
  have hbC : b ∉ C := by simp [hinv.corrupt_eq, hinv.hbc]
  have hobsC : obs ∉ C := hobs.elim (fun h => h ▸ haC) (fun h => h ▸ hbC)
  let stH₁ : VSSHybridState 3 F23 G23 params23 :=
    { stH with openReq := Function.update stH.openReq a true }
  let stH₂ : VSSHybridState 3 F23 G23 params23 :=
    { stH₁ with openReq := Function.update stH₁.openReq b true }
  let p₃ := UCVSS.stepOpenPure 0 params23 codec23 a stH₂ stN
  let p₄ := UCVSS.stepOpenPure 0 params23 codec23 b p₃.1 p₃.2
  let stN₅ := (openDeliverQs23 a b obs).foldl (fun u q => (u.onBackdoor q).2) p₄.2
  obtain ⟨hp3H, hp4H, hrec⟩ := openDeliver_facts_23 (obs := obs) hinv (stH₂ := stH₂) rfl
  let p₆ := UCVSS.stepFinishOpenPure params23 g23 obs p₄.1 stN₅
  have h4 : p₄.1.openReq obs = true ∧ p₄.1.dealOut obs = some true ∧
      p₄.1.dealCommit obs = some (Shamir.Feldman.commit params23 g23 r s) ∧
      p₄.1.openOut obs = none := by
    dsimp only [p₄, p₃]
    rw [hp4H, hp3H]
    rcases hobs with h | h
    · simp [h, stH₂, stH₁, hinv.hab, hinv.dealOutA, hinv.dealCommitA, hinv.openOutA]
    · simp [h, stH₂, stH₁, hinv.dealOutB, hinv.dealCommitB, hinv.openOutB]
  have hp6 : p₆.1 = { p₄.1 with openOut := Function.update p₄.1.openOut obs (some s) } := by
    have hrec' : UCVSS.reconstructFromOpens params23 g23 (Shamir.Feldman.commit params23 g23 r s)
        (UCVSS.pollOpenMap obs stN₅) = some s := hrec
    dsimp only [p₆, UCVSS.stepFinishOpenPure]
    simp [h4.1, h4.2.2.2, h4.2.1, h4.2.2.1, hrec']
  refine ⟨p₆.1, p₆.2, ?_⟩
  dsimp only [openAndFinishProg, fullStep23, queryAdv, queryParty]
  simp only [bind_assoc]
  rw [stepQuery_pure_23 C κ (.inl (a, .openReq)) (r := none) stH stH₁ stN stN _
    (by rw [UCVSS.closeEval_real_party]; simp [haC, hinv.dealOutA, stH₁]; rfl)]
  rw [stepQuery_pure_23 C κ (.inl (b, .openReq)) (r := none) stH₁ stH₂ stN stN _
    (by rw [UCVSS.closeEval_real_party]; simp [hbC, stH₁, hinv.dealOutB, stH₂]; rfl)]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepOpen a)))) (r := .inr (.inl .ack))
    stH₂ p₃.1 stN p₃.2 _ (by rw [UCVSS.closeEval_real_stepOpen]; simp [haC, p₃]; rfl)]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepOpen b)))) (r := .inr (.inl .ack))
    p₃.1 p₄.1 p₃.2 p₄.2 _ (by rw [UCVSS.closeEval_real_stepOpen]; simp [hbC, p₄]; rfl)]
  rw [closeEval_runFrom_advBackList23 C κ (openDeliverQs23 a b obs) p₄.1 p₄.2]
  rw [stepQuery_pure_23 C κ (.inr (.inr (.inl (.stepFinishOpen obs)))) (r := .inr (.inl .ack))
    p₄.1 p₆.1 stN₅ p₆.2 _ (by rw [UCVSS.closeEval_real_stepFinishOpen]; simp [hobsC, p₆]; rfl)]
  exact stepQuery_pure_23 C κ (.inl (obs, .poll)) (r := some (.reconstructed s))
    p₆.1 p₆.1 p₆.2 p₆.2 _
    (by rw [UCVSS.closeEval_real_party]
        rcases hobs with rfl | rfl <;> (simp [hobsC, UCVSS.VSSHybridState.partyView, hp6]; rfl))

private theorem stepDealer_eval_23 (C : Finset (Fin 3)) (κ : ℕ) (h0C : (0 : Fin 3) ∉ C)
    (stH : VSSHybridState 3 F23 G23 params23) (stN : VSSNetState 3 F23 G23 params23.threshold)
    (hin : stH.dealerInput = some 5) (hsent : stH.dealerSent = false)
    (cont : protocolSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23
      (.inr (.inr (.inl .stepDealer))) →
      ProbOracleComp (execSpec 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23) Bool) :
    (Machine.closeEval ((corruptRouter C
        (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
        (ProbOracleComp.query (.inr (.inr (.inl .stepDealer))) >>= cont)
        (mkSt23 C κ stH stN))).map Prod.fst =
      (ProbComp.uniform (Shamir.Randomness params23)).eval.bind fun r =>
        (Machine.closeEval ((corruptRouter C
          (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).runFrom
          (cont (.inr (.inl .ack)))
          (mkSt23 C κ (UCVSS.stepDealerWithRand 0 params23 g23 codec23 r 5 stH stN).1
            (UCVSS.stepDealerWithRand 0 params23 g23 codec23 r 5 stH stN).2))).map Prod.fst := by
  have hstep : Machine.closeEval (((corruptRouter C
      (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ C)).handle
      (.inr (.inr (.inl .stepDealer)))).run (stH, stN)) =
      (ProbComp.uniform (Shamir.Randomness params23)).eval.map fun r =>
        (.inr (.inl .ack), UCVSS.stepDealerWithRand 0 params23 g23 codec23 r 5 stH stN) := by
    erw [UCVSS.closeEval_real_stepDealer]
    simp [h0C, hin, hsent]
    rfl
  rw [stepQuery_bind_23]
  erw [hstep, PMF.map_bind, PMF.bind_map]
  rfl

private theorem succProbability_vssProtocol_honest_23 (κ : ℕ) :
    Game.succProbability
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) envHonest23 κ) = 1 := by
  let M := corruptRouter ({2} : Finset (Fin 3))
    (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ {2})
  have heval : ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) envHonest23 κ =
      PMF.pure true := by
    dsimp only [ucDummyGame, ucGame, envHonest23]
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, vssProtocol_init_eval_23,
      PMF.pure_bind]
    have hprog : (Machine.closeEval (M.runFrom (honestE2EProg fullStep23 5)
        (mkSt23 {2} κ {} (UCVSS.VSSNetState.init 3 0 F23 G23 params23.threshold κ {2})))).map
          Prod.fst = PMF.pure true := by
      dsimp only [honestE2EProg, fullStep23, queryAdv, queryParty, bind_assoc]
      let stN₀ := UCVSS.VSSNetState.init 3 0 F23 G23 params23.threshold κ {2}
      let qsArm : List (VSSNetBackQ 3 F23 G23 params23.threshold) :=
        [.shareB 0 .arm, .shareB 1 .arm]
      let stN₁ := qsArm.foldl (fun s q => (s.onBackdoor q).2) stN₀
      let stH₁ : VSSHybridState 3 F23 G23 params23 := { dealerInput := some 5 }
      let qsDel : List (VSSNetBackQ 3 F23 G23 params23.threshold) :=
        [.shareB 0 .deliver, .shareB 1 .deliver, .commitB .finalize,
          .commitB (.deliver 0), .commitB (.deliver 1)]
      rw [closeEval_runFrom_advBackList23 {2} κ qsArm {} stN₀]
      rw [stepQuery_pure_23 {2} κ (.inl (0, .deal 5)) (r := none) {} stH₁ stN₁ stN₁ _
        (by rw [UCVSS.closeEval_real_party]; simp [stH₁]; rfl)]
      rw [stepDealer_eval_23 {2} κ (by simp) stH₁ stN₁ rfl rfl]
      trans ((ProbComp.uniform (Shamir.Randomness params23)).eval.bind fun _ => PMF.pure true)
      · refine congrArg (PMF.bind _) (funext fun r => ?_)
        let stD := UCVSS.stepDealerWithRand 0 params23 g23 codec23 r 5 stH₁ stN₁
        let stN₂ := qsDel.foldl (fun s q => (s.onBackdoor q).2) stD.2
        rw [closeEval_runFrom_advBackList23 {2} κ qsDel stD.1 stD.2]
        have hfr : List.finRange 3 = [0, 1, 2] := rfl
        have hinv : DealDelivered23 {2} r 5 0 1 2 stD.1 stN₂ := by
          refine ⟨by decide, by decide, by decide, fun j => by fin_cases j <;> simp, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals
            dsimp only [stN₂, qsDel, stD, UCVSS.stepDealerWithRand, UCVSS.sendSharesNet]
            rw [hfr]
            simp [stN₁, qsArm, stN₀, UCVSS.VSSNetState.init, VSSNetState.onInput,
              VSSNetState.onBackdoor, BroadcastState.onInput, BroadcastState.onBackdoor,
              SmtState.input, SmtState.backdoor, UCVSS.shareDom, codec23.dec_enc]
        obtain ⟨stH', stN', hdealt, hchk⟩ := checkAndFinishDeal_closeEval_23 {2} κ hinv _
        rw [hchk]
        obtain ⟨stH'', stN'', hopen⟩ := openAndFinish_closeEval_23 {2} κ (.inr rfl) hdealt _
        rw [hopen, Machine.runFrom_pure, Machine.closeEval_pure]
        simp
      · simp [PMF.bind_const]
    rw [hprog]
  simp [heval, Game.succProbability]

private theorem succProbability_vssProtocol_corrupt_23 (κ : ℕ) :
    Game.succProbability
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) envCorrupt23 κ) = 1 := by
  let M := corruptRouter ({0} : Finset (Fin 3))
    (vssProtocol 3 0 F23 G23 params23 g23 codec23 κ {0})
  have heval : ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) envCorrupt23 κ =
      PMF.pure true := by
    dsimp only [ucDummyGame, ucGame, envCorrupt23]
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, vssProtocol_init_eval_23,
      PMF.pure_bind]
    have hprog : (Machine.closeEval (M.runFrom corruptE2EProg
        (mkSt23 {0} κ {} (UCVSS.VSSNetState.init 3 0 F23 G23 params23.threshold κ {0})))).map
          Prod.fst = PMF.pure true := by
      dsimp only [corruptE2EProg, fullStep23, queryAdv, bind_assoc]
      let C_vec := Shamir.Feldman.commit params23 g23 corruptRand23 5
      let stN₀ := UCVSS.VSSNetState.init 3 0 F23 G23 params23.threshold κ {0}
      let qs₁ : List (VSSNetBackQ 3 F23 G23 params23.threshold) :=
        [.shareB 1 .arm, .shareB 2 .arm, .commitB (.corruptBroadcast (some C_vec))]
      let stN₁ := qs₁.foldl (fun s q => (s.onBackdoor q).2) stN₀
      let subQ₁ : RoutedNetQ 3 (VSSSubIn 3 F23 G23 params23.threshold)
          (VSSNetBackQ 3 F23 G23 params23.threshold) :=
        .inl (0, .sendShare 1 (codec23.enc (Shamir.share params23 corruptRand23 5 1)))
      let subQ₂ : RoutedNetQ 3 (VSSSubIn 3 F23 G23 params23.threshold)
          (VSSNetBackQ 3 F23 G23 params23.threshold) :=
        .inl (0, .sendShare 2 (codec23.enc (Shamir.share params23 corruptRand23 5 2)))
      let stN₂ := (stN₁.stepRouted 0 codec23 {0} subQ₁).2
      let stN₃ := (stN₂.stepRouted 0 codec23 {0} subQ₂).2
      let qs₂ : List (VSSNetBackQ 3 F23 G23 params23.threshold) :=
        [.shareB 1 .deliver, .shareB 2 .deliver, .commitB (.deliver 1), .commitB (.deliver 2)]
      let stN₄ := qs₂.foldl (fun s q => (s.onBackdoor q).2) stN₃
      rw [closeEval_runFrom_advBackList23 {0} κ qs₁ {} stN₀]
      rw [stepQuery_pure_23 {0} κ (.inr (.inr (.inr subQ₁))) {} {} stN₁ stN₂ _
        (UCVSS.closeEval_real_subNet 0 params23 g23 codec23 κ {0} subQ₁ {} stN₁)]
      rw [stepQuery_pure_23 {0} κ (.inr (.inr (.inr subQ₂))) {} {} stN₂ stN₃ _
        (UCVSS.closeEval_real_subNet 0 params23 g23 codec23 κ {0} subQ₂ {} stN₂)]
      rw [closeEval_runFrom_advBackList23 {0} κ qs₂ {} stN₃]
      have hinv : DealDelivered23 {0} corruptRand23 5 1 2 0 {} stN₄ := by
        refine ⟨by decide, by decide, by decide, fun j => by fin_cases j <;> simp, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [stN₄, qs₂, stN₃, stN₂, subQ₁, subQ₂, VSSNetState.stepRouted, routedPure,
          stN₁, qs₁, stN₀, UCVSS.VSSNetState.init, VSSNetState.onInput, VSSNetState.onBackdoor,
          BroadcastState.onInput, BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor,
          UCVSS.shareDom, codec23.dec_enc, C_vec]
      obtain ⟨stH', stN', hdealt, hchk⟩ := checkAndFinishDeal_closeEval_23 {0} κ hinv _
      rw [hchk]
      obtain ⟨stH'', stN'', hopen⟩ := openAndFinish_closeEval_23 {0} κ (.inr rfl) hdealt _
      rw [hopen, Machine.runFrom_pure, Machine.closeEval_pure]
      simp
    rw [hprog]
  simp [heval, Game.succProbability]

private theorem advantage_dummy_23 (κ : ℕ)
    (test : UCTest 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23)
    (hcor : ((0 : Fin 3) ∉ test.corrupted → test.corrupted.card ≤ params23.threshold) ∧
      ((0 : Fin 3) ∈ test.corrupted → params23.threshold + test.corrupted.card < 3)) :
    Game.advantage
      (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) test κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (vssSim 3 0 F23 G23 params23 g23 codec23) test κ) ≤ 0 :=
  vssProtocol_dummy_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 κ ⟨3⟩ test hcor

private theorem vssProtocol_dummy_23 (κ : ℕ) :
    Game.advantage
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) envCorrupt23 κ)
        (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
          (vssSim 3 0 F23 G23 params23 g23 codec23) envCorrupt23 κ) ≤ 0 ∧
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) envHonest23 κ)
        (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
          (vssSim 3 0 F23 G23 params23 g23 codec23) envHonest23 κ) ≤ 0 :=
  ⟨advantage_dummy_23 κ envCorrupt23
      ⟨fun h => False.elim (h (by simp [envCorrupt23])), fun _ => by simp [envCorrupt23, params23]⟩,
    advantage_dummy_23 κ envHonest23
      ⟨fun _ => by simp [envHonest23, params23], fun h => by simp [envHonest23] at h⟩⟩

private abbrev fullAdv23 : ExecAdversary 3 (VSSInput F23) (VSSOutput F23)
    (VSSFullNetQ 3 F23 G23 params23.threshold)
    (VSSFullNetR 3 F23 G23 params23.threshold) FullAdvQ23 FullAdvR23 :=
  dummyAdversary 3 FullAdvQ23 FullAdvR23

private theorem fullAdv23_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (fullAdv23 κ C).IsBounded 1 := by
  simpa using dummyAdversary_polyBounded 3 FullAdvQ23 FullAdvR23 κ C

private theorem advantage_compSim_23 (κ : ℕ)
    (test : UCTest 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23)
    (hcor : ((0 : Fin 3) ∉ test.corrupted → test.corrupted.card ≤ params23.threshold) ∧
      ((0 : Fin 3) ∈ test.corrupted → params23.threshold + test.corrupted.card < 3)) :
    Game.advantage
      (ucGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) fullAdv23 test κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23) test κ) ≤ 0 :=
  vssProtocol_compSim_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 fullAdv23 κ ⟨3⟩ test hcor

private theorem vssProtocol_compSim_corrupt_23 (κ : ℕ) :
    Game.advantage
      (ucGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) fullAdv23 envCorrupt23 κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23)
        envCorrupt23 κ) ≤ 0 :=
  advantage_compSim_23 κ envCorrupt23
    ⟨fun h => False.elim (h (by simp [envCorrupt23])), fun _ => by simp [envCorrupt23, params23]⟩

private theorem advantage_threshold_23 (κ : ℕ)
    (test : UCTest 3 (VSSInput F23) (VSSOutput F23) FullAdvQ23 FullAdvR23)
    (hcor : test.corrupted.card ≤ params23.threshold) :
    Game.advantage
      (ucGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) fullAdv23 test κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23) test κ) ≤ 0 :=
  vssProtocol_threshold_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 (by decide) fullAdv23 κ ⟨3⟩ test hcor

private theorem vssProtocol_threshold_23 (κ : ℕ) :
    Game.advantage
      (ucGame (vssProtocol 3 0 F23 G23 params23 g23 codec23) fullAdv23 envHonest23 κ)
      (ucGame (fvssCommitted 3 0 F23 G23 g23).toProtocol
        (compSim (vssSim 3 0 F23 G23 params23 g23 codec23) fullAdv23)
        envHonest23 κ) ≤ 0 :=
  advantage_threshold_23 κ envHonest23 (by simp [envHonest23, params23])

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

private abbrev compAdv23 : ExecAdversary 3 (VSSInput F23) (VSSOutput F23)
    (Unit ⊕ FullAdvQ23) (Unit ⊕ FullAdvR23) CompAdvQ23 CompAdvR23 :=
  dummyAdversary 3 CompAdvQ23 CompAdvR23

private theorem compAdv23_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (compAdv23 κ C).IsBounded 1 := by
  simpa using dummyAdversary_polyBounded 3 CompAdvQ23 CompAdvR23 κ C

private def envComp23 :
    UCTest 3 (VSSInput F23) (VSSOutput F23) CompAdvQ23 CompAdvR23 where
  corrupted := {2}
  env _ _ := honestE2EProg compStep23 4
  aux := [true, false]

private theorem advantage_compose_23 (κ : ℕ)
    (test : UCTest 3 (VSSInput F23) (VSSOutput F23) CompAdvQ23 CompAdvR23)
    (hcor : ((0 : Fin 3) ∉ test.corrupted → test.corrupted.card ≤ params23.threshold) ∧
      ((0 : Fin 3) ∈ test.corrupted → params23.threshold + test.corrupted.card < 3)) :
    Game.advantage
      (ucGame (compose rho23 (vssProtocol 3 0 F23 G23 params23 g23 codec23)) compAdv23 test κ)
      (ucGame (compose rho23 (fvssCommitted 3 0 F23 G23 g23).toProtocol)
        (compSim (hybridSim (vssSim 3 0 F23 G23 params23 g23 codec23)) compAdv23) test κ) ≤ 0 :=
  vssProtocol_compose_indistinguishableWithin (Resource := ULift.{1} ℕ)
    3 0 F23 G23 params23 hg23 codec23 rho23 compAdv23 κ ⟨3⟩ test hcor

private theorem vssProtocol_compose_23 (κ : ℕ) :
    Game.advantage
      (ucGame (compose rho23 (vssProtocol 3 0 F23 G23 params23 g23 codec23)) compAdv23
        envComp23 κ)
      (ucGame (compose rho23 (fvssCommitted 3 0 F23 G23 g23).toProtocol)
        (compSim (hybridSim (vssSim 3 0 F23 G23 params23 g23 codec23)) compAdv23)
        envComp23 κ) ≤ 0 :=
  advantage_compose_23 κ envComp23
    ⟨fun _ => by simp [envComp23, params23], fun h => by simp [envComp23] at h⟩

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
