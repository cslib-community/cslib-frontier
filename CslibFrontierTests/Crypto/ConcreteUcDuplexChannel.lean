/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.FlipHeadBit
import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannelConcrete

set_option linter.privateModule false

/-!
# Concrete UC duplex channel security theorem tests

Concrete witnesses and boundary checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannelConcrete.lean`, covering
length-indexed domains, non-empty corrupted-peer support witnesses (`C = {1}` mutating `slot1`
while preserving honest `slot0`, and `C = {0}` keeping `some w` immutable vs forging `none`),
positive and negative `DuplexProgNoSend` checks, and `flipHeadBit` query-bounded malleability
separations.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcDuplexChannel

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC

private def lenDom : ℕ → List Bool → Bool :=
  fun κ w => decide (w.length = κ)

private def lenWord : ℕ → List Bool :=
  fun κ => List.replicate κ false

private theorem lenDom_lenWord (κ : ℕ) : lenDom κ (lenWord κ) = true := by
  simp [lenDom, lenWord]

private def sendParty1Body :
    ℕ → List Bool → ProbOracleComp (duplexExecSpec Unit Unit) Unit :=
  fun _ _ => do
    let _ ← queryParty 1 (.send [false])
    pure ()

private def corruptPeerProbeProg :
    ProbOracleComp (duplexExecSpec Unit (Option (List Bool))) Unit := do
  let _ ← queryAdv ()
  pure ()

private def corruptPeerProbeAdv :
    ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      Unit (Option (List Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift do
      let _ ← queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
        (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inl (1, .send [true]))
      let r ← queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
        (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inl (1, .recv))
      return r.elim id (fun _ => none) }

private def send0Adv :
    ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      Unit (Option (List Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift do
      let _ ← queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
        (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inl (0, .send [true]))
      return none }

-- Concrete non-empty support witness at `κ = 1`, `C = {1}`: corrupted peer `1` mutates `slot1`
-- to `some [true]`, while honest `slot0` remains intact via
-- `execMachine_fauthDuplex_mem_support_slot_msg`.
example :
    let s0 : DuplexState :=
      DuplexState.set { secParam := 1 } 0 { msg := some [false], released := false }
    ∃ a sA sD, (a, sA, sD) ∈ (Machine.closeEval ((execMachine (fauthDuplex lenDom).toProtocol
      corruptPeerProbeAdv 1 {1}).runFrom corruptPeerProbeProg ((), s0))).support ∧
      (sD.get 1).msg = some [true] ∧ (sD.get 0).msg = some [false] := by
  intro s0
  let s1 : DuplexState := DuplexState.set s0 1 { msg := some [true], released := false }
  have hrun :
      (execMachine (fauthDuplex lenDom).toProtocol corruptPeerProbeAdv 1 {1}).runFrom
        corruptPeerProbeProg ((), s0) = pure ((), ((), s1)) := by
    erw [corruptPeerProbeProg, Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inr]
    dsimp only [corruptPeerProbeAdv, liftNet, queryAdv, queryNet]
    erw [StateT.run_lift]
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inr_inl_of_mem _ _ (by simp), StateT.run_map]
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run, DuplexState.input,
      AuthSlot.submit]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Fin.isValue,
      ProbOracleComp.sample_pure, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
      Finset.mem_singleton, corruptRouter_handle_inr_inl_of_mem, sub_self, Machine.runFrom_pure,
      map_bind, Functor.map_map, Prod.map_fst, Prod.map_snd, id_eq]
    erw [map_pure, pure_bind, map_pure]
    rfl
  refine ⟨(), (), s1, ?_, rfl, ?_⟩
  · erw [hrun, Machine.mem_support_closeEval_pure]
    rfl
  · refine execMachine_fauthDuplex_mem_support_slot_msg (dom := lenDom) (C := {1})
      corruptPeerProbeAdv 1 (some [false]) corruptPeerProbeProg ((), s0) rfl
      (fun h => by cases h) () () s1 ?_
    erw [hrun, Machine.mem_support_closeEval_pure]
    rfl

-- Corrupted `0 ∈ {0}` keeps an already-populated `some [false]` immutable via
-- `execMachine_fauthDuplex_mem_support_slot_msg` (`w? = some _` needs no `i ∉ C`), whereas an
-- empty `none` slot can be populated by corrupted party `0` (`w? = none → i ∉ C` is tight).
example :
    (∀ a sA sD, (a, sA, sD) ∈ (Machine.closeEval ((execMachine (fauthDuplex lenDom).toProtocol
      send0Adv 1 {0}).runFrom corruptPeerProbeProg
      ((), DuplexState.set { secParam := 1 } 0
        { msg := some [false], released := false }))).support →
      (sD.get 0).msg = some [false]) ∧
    (∃ a sA sD, (a, sA, sD) ∈ (Machine.closeEval ((execMachine (fauthDuplex lenDom).toProtocol
      send0Adv 1 {0}).runFrom corruptPeerProbeProg ((), { secParam := 1 }))).support ∧
      (sD.get 0).msg = some [true]) := by
  refine ⟨fun a sA sD hp => execMachine_fauthDuplex_mem_support_slot_msg (dom := lenDom)
    send0Adv 1 (some [false]) corruptPeerProbeProg _ (by simp [DuplexState.get_set_self])
    (fun h => by cases h) a sA sD hp, ?_⟩
  let s1 : DuplexState :=
    DuplexState.set { secParam := 1 } 0 { msg := some [true], released := false }
  have hrun :
      (execMachine (fauthDuplex lenDom).toProtocol send0Adv 1 {0}).runFrom
        corruptPeerProbeProg ((), { secParam := 1 }) = pure ((), ((), s1)) := by
    erw [corruptPeerProbeProg, Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inr]
    dsimp only [send0Adv, liftNet, queryAdv, queryNet]
    erw [StateT.run_lift]
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inr_inl_of_mem _ _ (by simp), StateT.run_map]
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run, DuplexState.input,
      AuthSlot.submit]
    have hdom1 : lenDom 1 [true] = true := rfl
    simp [s1, hdom1, ProbOracleComp.sample_pure, Machine.runFrom_pure]
    rfl
  refine ⟨(), (), s1, ?_, rfl⟩
  erw [hrun, Machine.mem_support_closeEval_pure]
  rfl

-- `DuplexProgNoSend` admits `(duplexTamperWitness 0).body` and rejects `sendParty1Body`.
example (κ : ℕ) : DuplexProgNoSend 1 ((duplexTamperWitness 0).body κ []) := by
  simp only [DuplexProgNoSend, duplexTamperWitness, queryAdv]
  exact .bind (.query trivial) fun _ => .pure _

example (κ : ℕ) : ¬ DuplexProgNoSend 1 (sendParty1Body κ []) := by
  simp only [DuplexProgNoSend, sendParty1Body, queryParty]
  intro h
  have hq := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1
  exact hq rfl

-- Query-bounded separation on `lenDom` with `flipHeadBit`: `fauthDuplex` achieves error `0`
-- over `1`-query interactions, while `malleableDuplex lenDom flipHeadBit` preserves `lenDom`,
-- breaks with probability `1` via `duplexTamperWitness 0`, and refutes `Game.SuccWithin < 1/2`.
example :
    let Within : ℕ → Unit →
        DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) → Prop :=
      fun κ _ D => (D.adv κ ∅).IsBounded 1 ∧ (D.body κ []).IsQueryBounded 1
    Game.SuccWithin (duplexIntegrityGame (fauthDuplex lenDom).toProtocol 0 lenWord ∅ [])
      Within (fun _ _ => 0) ∧
    lenDom 2 (flipHeadBit (lenWord 2)) = true ∧
    Game.succProbability (duplexIntegrityGame (malleableDuplex lenDom flipHeadBit).toProtocol
      0 lenWord ∅ [] (duplexTamperWitness 0) 2) = 1 ∧
    ¬ Game.SuccWithin
        (duplexIntegrityGame (malleableDuplex lenDom flipHeadBit).toProtocol 0 lenWord ∅ [])
        Within (fun _ _ => 1 / 2) := by
  intro Within
  have hadm : Within 2 () (duplexTamperWitness 0) := by
    refine ⟨⟨OracleComp.IsCostBounded.pure () 1, fun _ s => ?_⟩, ?_⟩
    · dsimp only [duplexTamperWitness, StateT.run_lift, queryNet]
      exact .liftBind _ _ 0 fun _ => .pure _ 0
    · dsimp only [duplexTamperWitness, queryAdv]
      exact .liftBind _ _ 0 fun _ => .pure _ 0
  refine ⟨fauthDuplex_integrity_succWithin lenDom 0 lenWord ∅ [] Within (by simp) lenDom_lenWord,
    by decide,
    succProbability_duplexIntegrityGame_malleable_eq_one lenDom flipHeadBit 0 lenWord ∅ [] 2
      (by simp) (by decide) (lenDom_lenWord 2) (flipHeadBit_ne_self _),
    not_malleableDuplex_integrity_succWithin_lt lenDom flipHeadBit 0 lenWord ∅ [] 2 ()
      (by simp) (by decide) (lenDom_lenWord 2) (flipHeadBit_ne_self _) hadm (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcDuplexChannel
