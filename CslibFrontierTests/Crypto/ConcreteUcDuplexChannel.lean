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

Non-trivial concrete witnesses, boundary checks (`C = {1}` and forbidden-query rejections),
length-indexed domain checks, directional independence, and `flipHeadBit` tampering separations for
`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannelConcrete.lean`.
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

private def dir0Adv :
    ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      Unit (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift (queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
      (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inr (.release 0))) }

private def dir0DeliverEnv (w : List Bool) : Environment 2 AuthInput (List Bool)
    Unit (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send w)
    let _ ← queryAdv ()
    let out ← queryParty 1 .recv
    return decide (out = some w)

private def dir0WrongLeakAdv :
    ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      Unit (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift (queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
      (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inr (.leak 1))) }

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

-- Honest integrity on length-indexed domain with `C = ∅` and with corrupted peer `C = {1}`.
example :
    Game.SuccWithin
      (duplexIntegrityGame (fauthDuplex lenDom).toProtocol 0 lenWord ∅ [])
      (fun _ (_ : Unit) (_ : DuplexInteract Unit Unit) => True) (fun _ _ => 0) :=
  fauthDuplex_integrity_succWithin lenDom 0 lenWord ∅ [] _ (by simp) lenDom_lenWord

example :
    Game.SuccWithin
      (duplexIntegrityGame (fauthDuplex lenDom).toProtocol 0 lenWord {1} [])
      (fun _ (_ : Unit) (_ : DuplexInteract Unit Unit) => True) (fun _ _ => 0) :=
  fauthDuplex_integrity_succWithin lenDom 0 lenWord {1} [] _ (by simp) lenDom_lenWord

-- Corrupted peer `1 ∈ {1}` sending/receiving via `corruptRouter` leaves honest slot `0` untouched.
example (κ : ℕ) (a sA sD)
    (hp : (a, sA, sD) ∈ (Machine.closeEval ((execMachine (fauthDuplex lenDom).toProtocol
      corruptPeerProbeAdv κ {1}).runFrom corruptPeerProbeProg
      ((), DuplexState.set { secParam := κ } 0
        { msg := some (lenWord κ), released := false }))).support) :
    (sD.get 0).msg = some (lenWord κ) :=
  execMachine_fauthDuplex_mem_support_slot_msg (by simp) corruptPeerProbeAdv κ (some (lenWord κ))
    true corruptPeerProbeProg (fun h => by cases h) _ (by simp [DuplexState.get_set_self])
    (fun _ => rfl) a sA sD hp

-- `DuplexBodyNoSend` admits `(duplexTamperWitness 0).body` and rejects `sendParty1Body`.
example (κ : ℕ) : DuplexBodyNoSend 1 [] κ (duplexTamperWitness 0).body := by
  simp only [DuplexBodyNoSend, DuplexProgNoSend, duplexTamperWitness, queryAdv]
  exact .bind (.query trivial) fun _ => .pure _

example (κ : ℕ) : ¬ DuplexBodyNoSend 1 [] κ sendParty1Body := by
  simp only [DuplexBodyNoSend, DuplexProgNoSend, sendParty1Body, queryParty]
  intro h
  have hq := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1
  exact hq rfl

-- Unauthenticated forgery on `lenDom` with `C = ∅`, `C = {0}`, and `duplexTamperWitness`.
example :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex lenDom).toProtocol 1 ∅ [])
      (fun κ (_ : Unit) (D : DuplexInteract Unit Unit) => DuplexBodyNoSend 1 [] κ D.body)
      (fun _ _ => 0) :=
  fauthDuplex_unauthForge_succWithin lenDom 1 ∅ [] (by simp)

example :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex lenDom).toProtocol 1 {0} [])
      (fun κ (_ : Unit) (D : DuplexInteract Unit Unit) => DuplexBodyNoSend 1 [] κ D.body)
      (fun _ _ => 0) :=
  fauthDuplex_unauthForge_succWithin lenDom 1 {0} [] (by simp)

example (κ : ℕ) :
    Game.succProbability (duplexUnauthForgeGame (fauthDuplex lenDom).toProtocol 1 ∅ []
      (duplexTamperWitness 0) κ) ≤ 0 :=
  fauthDuplex_unauthForge_succWithin lenDom 1 ∅ [] (by simp) κ () (duplexTamperWitness 0) (by
    simp only [DuplexBodyNoSend, DuplexProgNoSend, duplexTamperWitness, queryAdv]
    exact .bind (.query trivial) fun _ => .pure _)

-- `WithinDuplexDir` admits non-trivial `(dir0Adv, dir0DeliverEnv)` and rejects `dir0WrongLeakAdv`.
example (κ : ℕ) : WithinDuplexDir 0 [] ∅ κ dir0Adv (dir0DeliverEnv (lenWord κ)) := by
  refine ⟨?_, ?_⟩
  · simp only [dir0DeliverEnv, queryParty, queryAdv]
    exact .bind (.query rfl) fun _ => .bind (.query trivial) fun _ => .bind (.query rfl) fun _ =>
      .pure _
  · intro _ _
    simp only [dir0Adv, queryNet]
    erw [StateT.run_lift]
    exact .bind (.query rfl) fun _ => .pure _

example (κ : ℕ) : ¬ WithinDuplexDir 0 [] ∅ κ dir0WrongLeakAdv (dir0DeliverEnv (lenWord κ)) := by
  intro ⟨_, hadv⟩
  have hq := hadv () ()
  simp only [dir0WrongLeakAdv, StateT.run_lift, queryNet] at hq
  have hleak : (1 : Fin 2) = 0 := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).1
  exact absurd hleak (by decide)

-- Non-trivial directional independence: both games evaluate identically (`0` advantage) while
-- delivering `lenWord 2` to receiver `1` with probability `1`.
example :
    Game.advantage
      (exec (fauthDuplex lenDom).toProtocol dir0Adv ∅ (dir0DeliverEnv (lenWord 2)) 2 []).eval
      (exec (singleDirDuplex lenDom 0).toProtocol dir0Adv ∅ (dir0DeliverEnv (lenWord 2)) 2 []).eval
      = 0 ∧
    Game.succProbability
      (exec (fauthDuplex lenDom).toProtocol dir0Adv ∅
        (dir0DeliverEnv (lenWord 2)) 2 []).eval = 1 := by
  have hadv := fauthDuplex_dirIndep_indistinguishableWithin lenDom 0 ∅ [] 2 ()
    (dir0Adv, dir0DeliverEnv (lenWord 2))
    (by
      refine ⟨?_, ?_⟩
      · simp only [dir0DeliverEnv, queryParty, queryAdv]
        exact .bind (.query rfl) fun _ => .bind (.query trivial) fun _ =>
          .bind (.query rfl) fun _ => .pure _
      · intro _ _
        simp only [dir0Adv, queryNet]
        erw [StateT.run_lift]
        exact .bind (.query rfl) fun _ => .pure _)
  have heval :
      (exec (fauthDuplex lenDom).toProtocol dir0Adv ∅ (dir0DeliverEnv (lenWord 2)) 2 []).eval =
        PMF.pure true := by
    have hem : (({ secParam := 2 } : DuplexState).get 0) = {} := rfl
    have hs1 : (DuplexState.input lenDom 0 (.send (lenWord 2)) { secParam := 2 }).2 =
        DuplexState.set { secParam := 2 } 0 { msg := some (lenWord 2), released := false } := by
      simp [DuplexState.input, AuthSlot.submit, hem, lenDom_lenWord 2]
    dsimp only [exec, Machine.run, Machine.link, dir0DeliverEnv]
    have hsamp :
        (ProbOracleComp.sample
            (execMachine (fauthDuplex lenDom).toProtocol dir0Adv 2 ∅).init :
          ProbOracleComp OracleSpec.empty
            (execMachine (fauthDuplex lenDom).toProtocol dir0Adv 2 ∅).State) =
          pure ((), ({ secParam := 2 } :
            (corruptRouter ∅ ((fauthDuplex lenDom).toProtocol 2 ∅)).State)) := by
      simp [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
        fauthDuplex, IdealFunctionality.toProtocol, dir0Adv]
    rw [hsamp]
    erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure, bind_map_left, pure_bind, hs1]
    erw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inr]
    dsimp only [dir0Adv, liftNet, queryAdv, queryNet]
    erw [StateT.run_lift, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
    simp only [Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run, DuplexState.backdoor,
      AuthSlot.release]
    simp only [ProbOracleComp.sample_pure, DuplexState.get_set_self, Option.isSome_some,
      ↓reduceIte]
    erw [map_pure]
    dsimp only [Equiv.prodAssoc, AuthSlot.read]
    simp only [sub_self, DuplexState.get_set_self, ↓reduceIte, Machine.closeProgram_pure,
      ProbComp.eval_pure]
    rfl
  refine ⟨le_antisymm hadv zero_le, ?_⟩
  rw [heval]
  simp [Game.succProbability, PMF.pure_apply]

-- Sharp `flipHeadBit` tampering separation (`= 1` success, refutes `< 1/2`) on length domain.
example :
    Game.succProbability (duplexIntegrityGame (malleableDuplex lenDom flipHeadBit).toProtocol
      0 lenWord ∅ [] (duplexTamperWitness 0) 2) = 1 :=
  succProbability_duplexIntegrityGame_malleable_eq_one lenDom flipHeadBit 0 lenWord ∅ [] 2
    (by simp) (by decide) (lenDom_lenWord 2) (flipHeadBit_ne_self _)

example :
    ¬ Game.SuccWithin
        (duplexIntegrityGame (malleableDuplex lenDom flipHeadBit).toProtocol 0 lenWord ∅ [])
        (fun _ (_ : Unit)
          (_ : DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool)))) => True)
        (fun _ _ => 1 / 2) :=
  not_malleableDuplex_integrity_succWithin_lt lenDom flipHeadBit 0 lenWord ∅ [] 2 ()
    (by simp) (by decide) (lenDom_lenWord 2) (flipHeadBit_ne_self _) trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcDuplexChannel
