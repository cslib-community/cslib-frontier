/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# UC channel functionalities and PPT tests
-/

/-! ## Tests for the channel and key exchange functionalities and the kernel lemma -/

section

namespace Cslib.Crypto.Protocols.UC.ChannelFunctionalitiesTests

variable (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) (κ : ℕ)
  (w w' m m' k k' : List Bool)

/-! ### The authenticated channel -/

/-- The first valid word is recorded. -/
example : ((fauth fun _ _ => true).onInput 0 (.send w)).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- A word outside the domain is ignored. -/
example : ((fauth fun _ _ => false).onInput 0 (.send w)).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ } : AuthState)) := rfl

/-- A second submission is ignored, whatever the domain. -/
example : ((fauth dom).onInput 0 (.send w')).run
      ({ secParam := κ, slot := { msg := some w } } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- A release before a submission does nothing. -/
example : ((fauth dom).onBackdoor .release).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ } : AuthState)) := rfl

/-- The receiver reads nothing before the release. -/
example : ((fauth dom).onInput 1 .recv).run
      ({ secParam := κ, slot := { msg := some w } } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- After the release the receiver reads the recorded word. -/
example : ((fauth dom).onInput 1 .recv).run
      ({ secParam := κ, slot := { msg := some w, released := true } } : AuthState) =
    pure (some w,
      ({ secParam := κ, slot := { msg := some w, released := true } } : AuthState)) := rfl

/-! ### Secure message transmission -/

/-- A second submission is ignored, whatever the domain. -/
example : ((fsmt dom).onInput 0 (.send m')).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m } : SmtState)) := rfl

/-- A delivery before a submission does nothing. -/
example : ((fsmt dom).onBackdoor .deliver).run ({ secParam := κ } : SmtState) =
    pure (({ submitted := false, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ } : SmtState)) := rfl

/-- Before the transmission is armed, an activation of the sender does not make the message
live. -/
example : ((fsmt dom).onInput 0 .recv).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m } : SmtState)) := rfl

/-- Arming alone does not make the message live. -/
example : ((fsmt dom).onBackdoor .arm).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (({ submitted := true, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, armed := true } : SmtState)) := rfl

/-- The message becomes live at the next activation of the sender after arming. -/
example : ((fsmt dom).onInput 0 .recv).run
      ({ secParam := κ, msg := some m, armed := true } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m, armed := true, live := true } : SmtState)) :=
  rfl

/-- A message that is not live is not delivered. -/
example : ((fsmt dom).onBackdoor .deliver).run
      ({ secParam := κ, msg := some m, armed := true } : SmtState) =
    pure (({ submitted := true, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, armed := true } : SmtState)) := rfl

/-- The receiver reads nothing before the delivery. -/
example : ((fsmt dom).onInput 1 .recv).run
      ({ secParam := κ, msg := some m, live := true } : SmtState) =
    pure (none,
      ({ secParam := κ, msg := some m, live := true, receiverActive := true } : SmtState)) :=
  rfl

/-- A live message is delivered. -/
example : ((fsmt dom).onBackdoor .deliver).run
      ({ secParam := κ, msg := some m, live := true } : SmtState) =
    pure (({ submitted := true, live := true, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, live := true, delivered := true } : SmtState)) := rfl

/-- After the delivery the receiver reads the message. -/
example : ((fsmt dom).onInput 1 .recv).run
      ({ secParam := κ, msg := some m, delivered := true } : SmtState) =
    pure (some m,
      ({ secParam := κ, msg := some m, receiverActive := true, delivered := true } :
        SmtState)) := rfl

/-! ### Key exchange -/

/-- With no corrupted party the key is drawn from `keyGen κ` when the functionality starts. -/
example : (fke keyGen dom).init κ ∅ =
    (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$>
      keyGen κ := by
  simp [fke]

/-- With a corrupted party no key is drawn. -/
example : (fke keyGen dom).init κ {0} =
    pure ({ secParam := κ, external := true, key := none } : KeState) := by
  simp [fke]

/-- With no corrupted party, `setKey` is ignored. -/
example : ((fke keyGen dom).onBackdoor (.setKey k')).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure ((false, false), ({ secParam := κ, external := false, key := some k } : KeState)) :=
  rfl

/-- With a corrupted party, `deliver` has no effect before the key is chosen. -/
example (i : Fin 2) : ((fke keyGen dom).onBackdoor (.deliver i)).run
      ({ secParam := κ, external := true, key := none } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := none } : KeState)) := rfl

/-- With a corrupted party, the first `setKey` in the key domain fixes the key. -/
example : ((fke keyGen fun _ _ => true).onBackdoor (.setKey k)).run
      ({ secParam := κ, external := true, key := none } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := some k } : KeState)) :=
  rfl

/-- A second `setKey` is ignored, whatever the domain. -/
example : ((fke keyGen dom).onBackdoor (.setKey k')).run
      ({ secParam := κ, external := true, key := some k } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := some k } : KeState)) :=
  rfl

/-- A party activated before its `deliver` gets no key, and its request is recorded. -/
example : ((fke keyGen dom).onInput 0 ()).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure (none,
      ({ secParam := κ, external := false, key := some k, req0 := true } : KeState)) := rfl

/-- The query `deliver 0` lets party `0` obtain the key. -/
example : ((fke keyGen dom).onBackdoor (.deliver 0)).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure ((false, false),
      ({ secParam := κ, external := false, key := some k, out0 := true } : KeState)) := rfl

/-- After `deliver 0`, party `0` obtains the key at its next activation. -/
example : ((fke keyGen dom).onInput 0 ()).run
      ({ secParam := κ, external := false, key := some k, out0 := true } : KeState) =
    pure (some k,
      ({ secParam := κ, external := false, key := some k, req0 := true, out0 := true } :
        KeState)) := rfl

/-! ### The kernel lemma on a coin drawn early and a coin drawn late -/

noncomputable section

/-- A machine that draws its coin when it starts and returns it at every call. -/
def eagerCoin (coin : ProbComp Bool) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := coin
  handle _ b := pure (b, b)

/-- A machine that draws its coin at the first call and returns it at every call. -/
def lazyCoin (coin : ProbComp Bool) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Option Bool
  init := pure none
  handle _ s :=
    match s with
    | some b => pure (b, some b)
    | none => do
      let b ← ProbOracleComp.sample coin
      pure (b, some b)

/-- The kernel from the late coin to the early one: a drawn coin is kept, and a coin not yet
drawn has the law of a fresh draw. -/
def coinKernel (coin : ProbComp Bool) : Option Bool → PMF Bool
  | some b => PMF.pure b
  | none => coin.eval

end

/-- Reading the kernel at a state in which the coin `c` is drawn returns `c`. -/
theorem pure_bind_coinKernel (coin : ProbComp Bool) (c : Bool) :
    ((PMF.pure (c, some c)).bind fun y : Bool × Option Bool =>
        (coinKernel coin y.2).map fun b => (y.1, b)) = PMF.pure (c, c) :=
  (PMF.pure_bind _ _).trans (PMF.pure_map _ _)

/-- The kernel commutes with the activation of the two machines. -/
theorem coinKernel_step (coin : ProbComp Bool) (q : Unit) (s : Option Bool) :
    (coinKernel coin s).bind
        (fun b => Machine.closeEval (((eagerCoin coin).handle q).run b)) =
      (Machine.closeEval (((lazyCoin coin).handle q).run s)).bind
        fun y => (coinKernel coin y.2).map fun b => (y.1, b) := by
  cases s with
  | none =>
    change coin.eval.bind (fun b => PMF.pure (b, b)) =
      (Machine.closeEval (ProbOracleComp.sample coin >>= fun b => pure (b, some b))).bind
        fun y => (coinKernel coin y.2).map fun b => (y.1, b)
    rw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.bind_bind]
    exact congrArg (PMF.bind coin.eval) (funext fun c => (pure_bind_coinKernel coin c).symm)
  | some c =>
    change (PMF.pure c).bind (fun b => PMF.pure (b, b)) =
      (PMF.pure (c, some c)).bind fun y => (coinKernel coin y.2).map fun b => (y.1, b)
    exact (PMF.pure_bind _ _).trans (pure_bind_coinKernel coin c).symm

/-- The two machines give every program the same outcome distribution, by the kernel
criterion. No relation between single states shows this: before its first call the late
machine holds no coin. -/
example (coin : ProbComp Bool) {α : Type} (program : ProbOracleComp (fun _ : Unit => Bool) α) :
    ((eagerCoin coin).run program).eval = ((lazyCoin coin).run program).eval := by
  refine Machine.eval_run_eq_of_kernel (eagerCoin coin) (lazyCoin coin) (fun _ => True)
    (coinKernel coin) (fun q s _ => coinKernel_step coin q s) (fun _ _ _ _ _ => trivial) ?_
    (fun _ _ => trivial) program
  change coin.eval = (PMF.pure none).bind (coinKernel coin)
  exact (PMF.pure_bind none (coinKernel coin)).symm

end Cslib.Crypto.Protocols.UC.ChannelFunctionalitiesTests

end

/-!
## Behavioral, codec, and efficiency tests for `fauth` (`Channel/Ports`, `Channel/PPT`)

Strict `module`-mode client exercising `fauth`, `authIn`, `authBack`, `encAuthSlot`,
`encAuthState`, and `fauth_isPPT` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/`) on
the bounded-length message domain `fun κ w => decide (w.length ≤ κ)`:
* initialization of `fauth` into `AuthState`, valid submission by party `0`, adversary `leak`,
  pre-release `recv` returning `none`, post-release `recv` returning the recorded word;
* empty-slot `release` being a no-op (and not exposing a subsequent submission), first-write-wins
  immutability (ignoring a second submission), wrong-party immunity (party `1` cannot send;
  party `0` cannot receive), and out-of-domain rejection;
* concrete `authIn` and `authBack` wire-encoding round-trips;
* `encAuthSlot` / `encAuthState` wire-layout preservation and total decoder round-trips;
* concrete non-vacuity of `fauth_isPPT` on a polytime domain.
-/

namespace CslibFrontierTests.Crypto.UCChannelPPT

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- End-to-end initialization, empty-slot release no-op, honest send, adversary leak,
pre/post-release receive, first-write-wins immutability, wrong-party immunity, and out-of-domain
rejection at `κ = 2`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let s0 : AuthState := { secParam := 2 }
    let sRel0 := (AuthState.backdoor .release s0).2
    let s1 := (AuthState.input lenDom 0 (.send [true]) s0).2
    let s2 := (AuthState.backdoor .release s1).2
    ((fauth lenDom).toProtocol 2 ∅).init = pure s0 ∧
      sRel0 = s0 ∧
      (AuthState.input lenDom 1 .recv
        (AuthState.input lenDom 0 (.send [true]) sRel0).2).1 = none ∧
      s1 = { secParam := 2, slot := { msg := some [true] } } ∧
      (AuthState.backdoor .leak s1).1 = some [true] ∧
      (AuthState.input lenDom 1 .recv s1).1 = none ∧
      (AuthState.input lenDom 1 .recv s2).1 = some [true] ∧
      (AuthState.input lenDom 0 .recv s2).1 = none ∧
      (AuthState.input lenDom 0 (.send [false]) s1).2 = s1 ∧
      (AuthState.input lenDom 1 (.send [false]) s0).2 = s0 ∧
      (AuthState.input lenDom 0 (.send [true, true, true]) s0).2 = s0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wire-encoding layout and total-decoder round-trips on `authIn` and `authBack`. -/
example :
    authIn.query .recv = [] ∧
      authIn.query (.send [true, false]) = [true, true, false] ∧
      authIn.queryDecoder.decode [true, true, false] = .send [true, false] ∧
      authBack.query .leak = [false] ∧
      authBack.query .release = [true] ∧
      authBack.queryDecoder.decode [true] = .release :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared `encAuthSlot` and `encAuthState` preserve the framed tuple layout
`(unary secParam, (option bits msg, bool released))` and round-trip via their total decoders. -/
example :
    let slot : AuthSlot := { msg := some [true, false], released := true }
    let st : AuthState := { secParam := 2, slot := slot }
    encAuthSlot slot = encProd (encSilentOption encBits) encBool (some [true, false], true) ∧
      encAuthState st = encProd encUnary (encProd (encSilentOption encBits) encBool)
        (2, (some [true, false], true)) ∧
      authSlotDecoder.decode (encAuthSlot slot) = slot ∧
      authStateDecoder.decode (encAuthState st) = st :=
  ⟨rfl, rfl, authSlotDecoder.decode_enc _, authStateDecoder.decode_enc _⟩

/-- Concrete non-vacuity of `fauth_isPPT` on bounded-length messages. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    (fauth lenDom).IsPPT (WordPort.party authIn) authBack :=
  fauth_isPPT (ComputableInPolyTime.unary_le' (by polytime) (by polytime))

end CslibFrontierTests.Crypto.UCChannelPPT

/-!
## Concrete channel security separations and `mapSmtEnv` non-triviality (`ChannelConcrete`)
-/

namespace CslibFrontierTests.Crypto.UCChannelConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def exactLenDom : ℕ → List Bool → Bool := fun κ w => w.length == κ

private def flipBits : List Bool → List Bool := List.map Bool.not

private def smtHonestDeliverEnv :
    Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send [true, false])
    let _ ← queryAdv (.inr SmtBackdoor.arm)
    let _ ← queryParty 0 .recv
    let _ ← queryAdv (.inr SmtBackdoor.deliver)
    let got ← queryParty 1 .recv
    return got == some [true, false]

/-- Under ordinary `import` (unfolding `@[expose] def mapSmtEnv`), transforming sender inputs via
`flipBits` with non-inverse decoding `_root_.id` shifts an honest `fsmt` run from `PMF.pure true`
to `PMF.pure false` (`≠`), whereas pairing `flipBits` with its left-inverse restores
`PMF.pure true`. -/
private theorem test_fsmt_mapSmtEnv_nontrivial_and_invariant :
    (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits _root_.id smtHonestDeliverEnv) 2 []).eval = PMF.pure false ∧
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        smtHonestDeliverEnv 2 []).eval = PMF.pure true ∧
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits flipBits smtHonestDeliverEnv) 2 []).eval = PMF.pure true ∧
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits _root_.id smtHonestDeliverEnv) 2 []).eval ≠
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        smtHonestDeliverEnv 2 []).eval := by
  have horig :
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        smtHonestDeliverEnv 2 []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [smtHonestDeliverEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsmt, SmtState.input, SmtState.backdoor, exactLenDom,
      Finset.notMem_empty, ↓reduceIte, StateT.run]
  have hflip :
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits _root_.id smtHonestDeliverEnv) 2 []).eval = PMF.pure false := by
    have hinter :
        mapSmtEnv flipBits _root_.id smtHonestDeliverEnv 2 [] =
          (do
            let _ ← queryParty 0 (.send (flipBits [true, false]))
            let _ ← queryAdv (.inr SmtBackdoor.arm)
            let _ ← queryParty 0 .recv
            let _ ← queryAdv (.inr SmtBackdoor.deliver)
            let got ← queryParty 1 .recv
            return got == some [true, false]) := by
      simp [mapSmtEnv, smtHonestDeliverEnv, queryParty, queryAdv, mapChannelQuery]
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl, hinter]
    uc_norm [queryParty, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fsmt,
      SmtState.input, SmtState.backdoor, exactLenDom, flipBits, Finset.notMem_empty, ↓reduceIte,
      StateT.run]
  have hinv :
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits flipBits smtHonestDeliverEnv) 2 []).eval = PMF.pure true := by
    rw [exec_fsmt_mapSmtEnv_eq exactLenDom flipBits flipBits _ ∅ (Finset.notMem_empty 0)
      (Finset.notMem_empty 1) smtHonestDeliverEnv 2 []
      (fun w => by simp [exactLenDom, flipBits])
      (fun w _ => by simp [flipBits, Function.comp_def]), horig]
  refine ⟨hflip, horig, hinv, ?_⟩
  rw [hflip, horig]
  intro h
  have hfalse := congrArg (fun p : PMF Bool => p false) h
  simp at hfalse

private theorem test_fauth_confidentiality_not_within_two :
    ¬ Game.IndistinguishableWithin
      (fun Z κ => (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapAuthEnv flipBits flipBits Z) κ []).eval)
      (fun Z κ => (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      (fun κ q Z => Game.WithinQueries κ q Z) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 2 2 (authLeakAttack [true, false])
    (authLeakAttack_isQueryBounded [true, false] 2 []) ?_
  rw [advantage_authLeakAttack_eq_one exactLenDom flipBits flipBits [true, false] 2 []
    (by simp [exactLenDom]) (by decide)]
  norm_num

private theorem test_spoofableAuth_not_within_two :
    ¬ Game.SuccWithin
      (fun Z κ => channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none)
        (dummyAdversary 2 _ _) ∅ Z κ [])
      (fun κ q Z => Game.WithinQueries κ q Z) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 2 2 authSpoofAttack (authSpoofAttack_isQueryBounded 2 []) ?_
  refine lt_of_lt_of_eq (by norm_num) (succProbability_authSpoofAttack_eq_one 2 []).symm

/-- External `module` unfolding of both `authLeakAttack` and `authSpoofAttack`. -/
example (w₀ : List Bool) (κ : ℕ) (z : List Bool) :
    authLeakAttack w₀ κ z = (do
      let _ ← queryParty 0 (.send w₀)
      let leaked ← queryAdv (.inr AuthBackdoor.leak)
      return match leaked with
        | .inr (some w) => decide (w = w₀)
        | _ => false) ∧
    authSpoofAttack κ z = (do
      let _ ← queryAdv (.inr (SpoofBackdoor.inject [true]))
      let _ ← queryParty 1 .recv
      return true) := by
  refine ⟨?_, rfl⟩
  unfold authLeakAttack
  congr 1

end CslibFrontierTests.Crypto.UCChannelConcrete
