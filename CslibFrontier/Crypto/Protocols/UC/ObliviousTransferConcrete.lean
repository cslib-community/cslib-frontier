/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Zero-Error Security Bounds for `fot`

This module provides **original library characterizations** (no cited quantitative theorem) over
`Game.IndistinguishableWithin` and `Game.SuccWithin` for the ideal two-party 1-out-of-2 oblivious
transfer functionality `fot M` (`CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean`), in the
**statistical, unbounded-local-computation, call-bounded, static-corruption, pull-based UC port
model** (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; oracle and coin call counts only,
leaving running time out of scope, `#6043`, `#11047`):

* **Sender privacy (`exec_fotSenderChallenge_eq_fot`, `exec_fotSenderChallenge_eq`,
  `fotSenderChallenge_indistinguishableWithin`):** `fotSenderChallenge M c₀ b` delegates party
  inputs directly to `(fot M).onInput` via `OTSenderChallengeInput.toOTInput?`, forwarding
  `.sendPair msgs₀ msgs₁` as `.send (if b then msgs₁ else msgs₀)` when
  `msgs₀.select c₀ = msgs₁.select c₀` and accepting `.choose c` only when `c = c₀`.
  `exec_fotSenderChallenge_eq_fot` proves exact `exec` equivalence between `fotSenderChallenge` and
  `fot M` under `translateOTAdv` / `translateOTEnv`. Across arbitrary adversary `A`, environment
  `Z`, static corruption set `C : Finset (Fin 2)`, `{Resource : Type*}`, `Within`, `κ`, and `z`,
  both challenge worlds produce identical execution distributions and `0`-error
  `Game.IndistinguishableWithin`. Boundary note: when `0 ∈ C`, `corruptRouter` discards party-`0`
  calls (`none`) while adversary-port `.inl (0, .sendPair ...)` still operates and stays
  identically distributed; when `1 ∈ C`, `.choose c` accepts only `c = c₀` (since unrestricted
  `.choose (!c₀)` leaks the unselected message).
* **Receiver privacy (`exec_fotReceiverChallenge_eq_fot`, `exec_fotReceiverChallenge_eq`,
  `fotReceiverChallenge_indistinguishableWithin`):** `fotReceiverChallenge M b` delegates party
  inputs directly to `(fot M).onInput` via `OTReceiverChallengeInput.toOTInput b` and masks
  delivered receiver poll payloads via `maskOTOutput` (`.delivered _` to `.delivered ()`, preserving
  `.aborted` vs `.delivered ()` vs `none`, since otherwise `Z` reads `b` directly from party `1`'s
  delivered message). `exec_fotReceiverChallenge_eq_fot` proves exact `exec` equivalence to `fot M`
  under `translateOTAdv` / `translateOTEnv`. Across arbitrary `A`, `Z`, `C : Finset (Fin 2)`
  (including corrupted sender `C = {0}`), `{Resource : Type*}`, `Within`, `κ`, and `z`, both
  challenge worlds induce identical executions and `0`-error `Game.IndistinguishableWithin`.
  Boundary note: when `1 ∈ C`, `corruptRouter` discards party-`1` inputs (`none`), while
  adversary-port `.inl (1, ...)` still forwards masked outputs.
* **State invariants and delivery soundness (`execMachine_fot_validState`,
  `execMachine_fot_monotone`, `fot_deliverySound_succWithin`):** `execMachine` executions over
  `fot M` preserve write-once monotonicity, never set both `delivered` and `aborted`, and exclude
  delivery before both `senderMsgs` and `receiverChoice` are recorded (`OTValidState`). In
  `otDeliveryGame`, whenever sender `0` is honest (`0 ∉ C`), polling receiver `1` after `.send` and
  `.choose` never yields `.delivered m` with `m ≠ msgs.select b` (`0`-error `Game.SuccWithin` over
  arbitrary `{Resource : Type*}`, `Within`, and three-stage `OTDeliveryAdv` whose stages interact
  on `netSpec` through `A`). Boundary note: `0 ∉ C` is required (when `0 ∈ C`, the adversary can
  submit a conflicting pair via `.inl (0, .send ...)` and break soundness); when `1 ∈ C`,
  `corruptRouter` returns `none` on party-`1` `.query` so `otDeliveryGame` returns `false`
  trivially (non-trivial delivery soundness occurs for `C = ∅`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OTSenderChallengeInput`,
  `Cslib.Crypto.Protocols.UC.OTSenderChallengeInput.toOTInput?`,
  `Cslib.Crypto.Protocols.UC.fotSenderChallenge`: left-or-right sender-privacy wrapper delegating to
  `fot`.
* `Cslib.Crypto.Protocols.UC.OTReceiverChallengeInput`,
  `Cslib.Crypto.Protocols.UC.OTReceiverChallengeInput.toOTInput`,
  `Cslib.Crypto.Protocols.UC.maskOTOutput`,
  `Cslib.Crypto.Protocols.UC.fotReceiverChallenge`: left-or-right receiver-privacy wrapper
  delegating to `fot`.
* `Cslib.Crypto.Protocols.UC.translateOTEnv`, `Cslib.Crypto.Protocols.UC.translateOTAdv`:
  environment and adversary translators linking challenge wrappers back to `fot`.
* `Cslib.Crypto.Protocols.UC.OTValidState`, `Cslib.Crypto.Protocols.UC.OTDeliveryAdv`,
  `Cslib.Crypto.Protocols.UC.otDeliveryProgram`, `Cslib.Crypto.Protocols.UC.otDeliveryGame`:
  validity invariant and UC OT delivery-soundness game.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fotSenderChallenge_eq_fot`,
  `Cslib.Crypto.Protocols.UC.exec_fotSenderChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fotSenderChallenge_indistinguishableWithin`: `fot` equivalence and
  unconditional `0`-error sender privacy of `fotSenderChallenge` for every `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.exec_fotReceiverChallenge_eq_fot`,
  `Cslib.Crypto.Protocols.UC.exec_fotReceiverChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fotReceiverChallenge_indistinguishableWithin`: `fot` equivalence and
  unconditional `0`-error receiver privacy of `fotReceiverChallenge` for every
  `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.execMachine_fot_validState`,
  `Cslib.Crypto.Protocols.UC.execMachine_fot_monotone`,
  `Cslib.Crypto.Protocols.UC.fot_deliverySound_succWithin`: reachable state validity, write-once
  monotonicity, and `0`-error delivery soundness for `fot` whenever `0 ∉ C`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  and §23.5.3: ideal 1-out-of-2 oblivious transfer background; all concrete bounds and separations
  here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Pure `fot` step functions and generic translation / bisimulation helpers -/

private def fotOnInputPure {M : Type} (i : Fin 2) (x : OTInput M) (s : OTState M) :
    Option (OTOutput M) × OTState M :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else
    match x with
    | .choose b =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
    | .query => (s.receiverOutput, s)
    | _ => (none, s)

private def fotOnBackdoorPure {M : Type} (q : OTBackdoor) (s : OTState M) :
    OTBackdoorReply × OTState M :=
  match q with
  | .query => (.status s.status, s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (.ack, { s with delivered := true })
    else (.ack, s)
  | .abort =>
    if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)

private theorem fot_onInput_eq_pure {M : Type} (i : Fin 2) (x : OTInput M) (s : OTState M) :
    ((fot M).onInput i x).run s = pure (fotOnInputPure i x s) := by
  dsimp only [fot, fotOnInputPure, StateT.run]
  by_cases hi : i = 0 <;> cases x <;> simp [hi, apply_ite pure]

private theorem fot_onBackdoor_eq_pure {M : Type} (q : OTBackdoor) (s : OTState M) :
    ((fot M).onBackdoor q).run s = pure (fotOnBackdoorPure q s) := by
  dsimp only [fot, fotOnBackdoorPure, StateT.run]
  cases q <;> simp [apply_ite pure]

private theorem fotOnBackdoorPure_rel {M : Type} (R : OTState M → OTState M → Prop)
    (hq : ∀ {s₀ s₁}, R s₀ s₁ → s₀.senderMsgs.isSome = s₁.senderMsgs.isSome ∧
      s₀.receiverChoice.isSome = s₁.receiverChoice.isSome ∧
      s₀.delivered = s₁.delivered ∧ s₀.aborted = s₁.aborted)
    (hd : ∀ {s₀ s₁}, R s₀ s₁ → R { s₀ with delivered := true } { s₁ with delivered := true })
    (ha : ∀ {s₀ s₁}, R s₀ s₁ → R { s₀ with aborted := true } { s₁ with aborted := true })
    {s₀ s₁ : OTState M} (h : R s₀ s₁) (q : OTBackdoor) :
    (fotOnBackdoorPure q s₀).1 = (fotOnBackdoorPure q s₁).1 ∧
      R (fotOnBackdoorPure q s₀).2 (fotOnBackdoorPure q s₁).2 := by
  obtain ⟨hs, hc, hdel, hab⟩ := hq h
  cases q with
  | query =>
    exact ⟨by simp [fotOnBackdoorPure, OTState.status, hs, hc, hdel, hab], h⟩
  | deliver =>
    have hcond : (s₀.senderMsgs.isSome && s₀.receiverChoice.isSome && !s₀.aborted) =
        (s₁.senderMsgs.isSome && s₁.receiverChoice.isSome && !s₁.aborted) := by
      simp [hs, hc, hab]
    dsimp only [fotOnBackdoorPure]
    rw [hcond]
    split_ifs <;> exact ⟨rfl, by first | exact hd h | exact h⟩
  | abort =>
    rcases hd0 : s₀.delivered with _ | _ <;> rcases hd1 : s₁.delivered with _ | _
    · dsimp only [fotOnBackdoorPure]
      split_ifs with h0 h1 <;> first | exact ⟨rfl, ha h⟩ | simp [hd0, hd1] at *
    · exact absurd (hd0.symm.trans (hdel.trans hd1)) Bool.false_ne_true
    · exact absurd (hd1.symm.trans (hdel.symm.trans hd0)) Bool.false_ne_true
    · dsimp only [fotOnBackdoorPure]
      split_ifs with h0 h1 <;> first | exact ⟨rfl, h⟩ | simp [hd0, hd1] at *

/-- Translate an environment over `(In₁, Out₁)` into one over `(In₂, Out₂)` via an optional input
map `mapIn` (short-circuiting rejected `none` inputs to `pure none`) and output mask `maskOut`. -/
@[expose] def translateOTEnv {In₁ Out₁ In₂ Out₂ AdvQ AdvR : Type}
    (mapIn : In₁ → Option In₂) (maskOut : Option Out₂ → Option Out₁)
    (Z : Environment 2 In₁ Out₁ AdvQ AdvR) : Environment 2 In₂ Out₂ AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k =>
          OracleComp.query (spec := probOracleSpec (execSpec 2 In₂ Out₂ AdvQ AdvR)) (.inl k))
        (fun
          | .inl (i, x) =>
            match mapIn x with
            | some x' => maskOut <$>
                ProbOracleComp.query (spec := execSpec 2 In₂ Out₂ AdvQ AdvR) (.inl (i, x'))
            | none => pure none
          | .inr a => ProbOracleComp.query (spec := execSpec 2 In₂ Out₂ AdvQ AdvR) (.inr a)))
      (Z κ z)

/-- Translate a UC adversary over `(In₁, Out₁)` into one over `(In₂, Out₂)` via `mapIn` and
`maskOut` on routed party-port queries. -/
@[expose] def translateOTAdv {In₁ Out₁ In₂ Out₂ BackQ BackR AdvQ AdvR : Type}
    (mapIn : In₁ → Option In₂) (maskOut : Option Out₂ → Option Out₁)
    (A : ExecAdversary 2 In₁ Out₁ BackQ BackR AdvQ AdvR) :
    ExecAdversary 2 In₂ Out₂ BackQ BackR AdvQ AdvR :=
  fun κ C =>
    { State := (A κ C).State
      init := (A κ C).init
      handle := fun q s =>
        OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => OracleComp.query (spec := probOracleSpec
              (netSpec (RoutedNetQ 2 In₂ BackQ) (RoutedNetR Out₂ BackR))) (.inl k))
            (fun
              | .inl (i, x) =>
                match mapIn x with
                | some x' => Sum.map maskOut _root_.id <$> ProbOracleComp.query
                    (spec := netSpec (RoutedNetQ 2 In₂ BackQ) (RoutedNetR Out₂ BackR))
                    (.inl (i, x'))
                | none => pure (.inl none)
              | .inr bq => Sum.map maskOut _root_.id <$> ProbOracleComp.query
                  (spec := netSpec (RoutedNetQ 2 In₂ BackQ) (RoutedNetR Out₂ BackR)) (.inr bq)))
          (((A κ C).handle q).run s) }

private def mkPureOT {M In Out : Type}
    (onIn : Fin 2 → In → OTState M → Option Out × OTState M) :
    IdealFunctionality 2 In Out OTBackdoor OTBackdoorReply :=
  ⟨OTState M, fun _ _ => pure {}, fun i x s => pure (onIn i x s),
    fun q s => pure (fotOnBackdoorPure q s)⟩

private def translateOTNetMap {In₁ Out₁ In₂ Out₂ BackQ BackR : Type}
    (mapIn : In₁ → Option In₂) (maskOut : Option Out₂ → Option Out₁) :
    (q : RoutedNetQ 2 In₁ BackQ) →
      ProbOracleComp (netSpec (RoutedNetQ 2 In₂ BackQ) (RoutedNetR Out₂ BackR))
        (netSpec (RoutedNetQ 2 In₁ BackQ) (RoutedNetR Out₁ BackR) q)
  | .inl (i, x) => match mapIn x with
    | some x' => Sum.map maskOut _root_.id <$> ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 In₂ BackQ) (RoutedNetR Out₂ BackR)) (.inl (i, x'))
    | none => pure (.inl none)
  | .inr bq => Sum.map maskOut _root_.id <$> ProbOracleComp.query
      (spec := netSpec (RoutedNetQ 2 In₂ BackQ) (RoutedNetR Out₂ BackR)) (.inr bq)

private theorem runFrom_liftNet_translate {M In₁ Out₁ In₂ Out₂ α β : Type}
    (mapIn : In₁ → Option In₂) (maskOut : Option Out₂ → Option Out₁)
    (hmask : maskOut none = none)
    (onIn₁ : Fin 2 → In₁ → OTState M → Option Out₁ × OTState M)
    (onIn₂ : Fin 2 → In₂ → OTState M → Option Out₂ × OTState M)
    (hin : ∀ i x s, onIn₁ i x s = match mapIn x with
      | some x' => let p := onIn₂ i x' s; (maskOut p.1, p.2)
      | none => (none, s))
    (C : Finset (Fin 2)) (κ : ℕ)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 In₁ OTBackdoor) (RoutedNetR Out₁ OTBackdoorReply)) α)
    (s₁ : (corruptRouter C ((mkPureOT onIn₁).toProtocol κ C)).State)
    (s₂ : (corruptRouter C ((mkPureOT onIn₂).toProtocol κ C)).State) (hs : s₁ = s₂)
    (f : α × (corruptRouter C ((mkPureOT onIn₁).toProtocol κ C)).State →
      ProbOracleComp OracleSpec.empty β)
    (g : α × (corruptRouter C ((mkPureOT onIn₂).toProtocol κ C)).State →
      ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ r s₁' s₂', s₁' = s₂' → f (r, s₁') = g (r, s₂')) :
    ((corruptRouter C ((mkPureOT onIn₁).toProtocol κ C)).runFrom (liftNet p) s₁ >>= f) =
      ((corruptRouter C ((mkPureOT onIn₂).toProtocol κ C)).runFrom
        (liftNet (OracleComp.interpret (OracleComp.sumHandler
          (fun k => OracleComp.query (spec := probOracleSpec
            (netSpec (RoutedNetQ 2 In₂ OTBackdoor) (RoutedNetR Out₂ OTBackdoorReply))) (.inl k))
          (translateOTNetMap mapIn maskOut)) p)) s₂ >>= g) := by
  dsimp only [liftNet, Machine.liftRightProgram]
  rw [OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
  simp only [OracleComp.interpret_query]
  rw [show (fun q => OracleComp.sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (protocolSpec 2 In₂ Out₂
        (RoutedNetQ 2 In₂ OTBackdoor) (RoutedNetR Out₂ OTBackdoorReply))) (.inl k))
      (fun q => ProbOracleComp.query (.inr q)) (.inl q)) = _ from rfl]
  refine Machine.runFrom_interpret_intertwine
    (O := netSpec (RoutedNetQ 2 In₁ OTBackdoor) (RoutedNetR Out₁ OTBackdoorReply))
    (corruptRouter C ((mkPureOT onIn₁).toProtocol κ C))
    (corruptRouter C ((mkPureOT onIn₂).toProtocol κ C))
    (fun q => ProbOracleComp.query (spec := protocolSpec 2 In₁ Out₁
      (RoutedNetQ 2 In₁ OTBackdoor) (RoutedNetR Out₁ OTBackdoorReply)) (.inr q))
    (fun q => Machine.liftRightProgram (partySpec 2 In₂ Out₂) (translateOTNetMap mapIn maskOut q))
    (fun _ => True) (fun a b => a = b) p
    (OracleComp.QueriesSatisfy.of_forall
      (fun q => match q with | .inl _ => trivial | .inr _ => trivial) _)
    s₁ s₂ hs f g hfg fun nq s₁' s₂' k₀ k₁ _ hrel hk => ?_
  have hr1 q' s :=
    (mkPureOT onIn₁).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl) q' s
  have hr2 q' s :=
    (mkPureOT onIn₂).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl) q' s
  rcases nq with ⟨i, x⟩ | bq
  · rw [Machine.runFrom_query]
    erw [hr1 (.inl (i, x)) s₁', pure_bind, routedPure_inl]
    dsimp only [translateOTNetMap]
    cases hm : mapIn x with
    | none =>
      dsimp only
      rw [Machine.liftRightProgram_pure, Machine.runFrom_pure, pure_bind]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        erw [hin i x s₁', hm]
        exact hk (.inl none) s₁' s₂' hrel
      · simp only [hi, ↓reduceIte]
        exact hk (.inl none) s₁' s₂' hrel
    | some x' =>
      erw [Machine.liftRightProgram_map, Machine.liftRightProgram_query,
        Machine.runFrom_map, Machine.runFrom_query, hr2 (.inl (i, x')) s₂', map_pure, pure_bind,
        routedPure_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, hrel]
        erw [hin i x s₂', hm]
        exact hk _ _ _ rfl
      · simp only [hi, ↓reduceIte]
        dsimp only [Prod.map, Sum.map, Sum.elim, Function.comp, _root_.id]
        rw [hmask]
        exact hk (.inl none) s₁' s₂' hrel
  · rw [Machine.runFrom_query]
    erw [hr1 (.inr bq) s₁', pure_bind, routedPure_inr]
    dsimp only [translateOTNetMap]
    erw [Machine.liftRightProgram_map, Machine.liftRightProgram_query,
      Machine.runFrom_map, Machine.runFrom_query, hr2 (.inr bq) s₂', map_pure, pure_bind,
      routedPure_inr, hrel]
    exact hk _ _ _ rfl

private def translateOTExecMap {In₁ Out₁ In₂ Out₂ AdvQ AdvR : Type}
    (mapIn : In₁ → Option In₂) (maskOut : Option Out₂ → Option Out₁) :
    (q : (Fin 2 × In₁) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 In₂ Out₂ AdvQ AdvR) (execSpec 2 In₁ Out₁ AdvQ AdvR q) :=
  fun
  | .inl (i, x) => match mapIn x with
    | some x' => maskOut <$>
        ProbOracleComp.query (spec := execSpec 2 In₂ Out₂ AdvQ AdvR) (.inl (i, x'))
    | none => pure none
  | .inr a => ProbOracleComp.query (spec := execSpec 2 In₂ Out₂ AdvQ AdvR) (.inr a)

private theorem exec_translateOT_eq {M In₁ Out₁ In₂ Out₂ AdvQ AdvR : Type}
    (mapIn : In₁ → Option In₂) (maskOut : Option Out₂ → Option Out₁)
    (hmask : maskOut none = none)
    (onIn₁ : Fin 2 → In₁ → OTState M → Option Out₁ × OTState M)
    (onIn₂ : Fin 2 → In₂ → OTState M → Option Out₂ × OTState M)
    (hin : ∀ i x s, onIn₁ i x s = match mapIn x with
      | some x' => let p := onIn₂ i x' s; (maskOut p.1, p.2)
      | none => (none, s))
    (A : ExecAdversary 2 In₁ Out₁ OTBackdoor OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 In₁ Out₁ AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (mkPureOT onIn₁).toProtocol A C Z κ z =
      exec (mkPureOT onIn₂).toProtocol (translateOTAdv mapIn maskOut A) C
        (translateOTEnv mapIn maskOut Z) κ z := by
  simp only [exec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram (bind_congr fun st₀ => ?_)
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  have hs : OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec
      (execSpec 2 In₁ Out₁ AdvQ AdvR)) (.inl k)) ProbOracleComp.query = OracleComp.query :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have hinter := Machine.runFrom_interpret_intertwine
    (execMachine (mkPureOT onIn₁).toProtocol A κ C)
    (execMachine (mkPureOT onIn₂).toProtocol (translateOTAdv mapIn maskOut A) κ C)
    ProbOracleComp.query (translateOTExecMap mapIn maskOut)
    (fun _ => True) (fun s₀ s₁ => s₀.1 = s₁.1 ∧ s₀.2 = s₁.2) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall
      (fun q => match q with | .inl _ => trivial | .inr _ => trivial) _)
    st₀ st₀ ⟨rfl, rfl⟩ (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  · have hmap : (fun
        | .inl (i, x) => match mapIn x with
          | some x' => maskOut <$>
              ProbOracleComp.query (spec := execSpec 2 In₂ Out₂ AdvQ AdvR) (.inl (i, x'))
          | none => pure none
        | .inr a => ProbOracleComp.query (spec := execSpec 2 In₂ Out₂ AdvQ AdvR) (.inr a)) =
        translateOTExecMap mapIn maskOut :=
      funext fun | .inl (_, _) => rfl | .inr _ => rfl
    simpa only [translateOTEnv, hmap, hs, OracleComp.interpret_query_eq_self] using hinter
  · rcases q with ⟨i, x⟩ | a
    · dsimp only [translateOTExecMap]
      rw [Machine.runFrom_query]
      cases hm : mapIn x with
      | none =>
        conv_rhs => rw [Machine.runFrom_pure, pure_bind]
        by_cases hi : i ∈ C
        · rw [execMachine_handle_inl_of_mem _ A κ C hi, StateT.run_pure, pure_bind]
          exact hk none s₀ s₁ hrel
        · rw [execMachine_handle_inl_of_notMem _ A κ C hi]
          dsimp only [IdealFunctionality.toProtocol, mkPureOT, StateT.run]
          erw [hin i x s₀.2, hm, ProbOracleComp.sample_pure, map_pure, pure_bind]
          exact hk none s₀ s₁ hrel
      | some x' =>
        conv_rhs => rw [Machine.runFrom_map, Machine.runFrom_query, bind_map_left]
        by_cases hi : i ∈ C
        · rw [execMachine_handle_inl_of_mem _ A κ C hi]
          conv_rhs => rw [execMachine_handle_inl_of_mem _ _ κ C hi]
          rw [StateT.run_pure, pure_bind]
          conv_rhs => rw [StateT.run_pure, pure_bind, Prod.map_apply, hmask]
          exact hk none s₀ s₁ hrel
        · rw [execMachine_handle_inl_of_notMem _ A κ C hi]
          conv_rhs => rw [execMachine_handle_inl_of_notMem _ _ κ C hi]
          dsimp only [IdealFunctionality.toProtocol, mkPureOT, StateT.run]
          erw [hin i x s₀.2, hm, ProbOracleComp.sample_pure, map_pure, pure_bind]
          conv_rhs => erw [ProbOracleComp.sample_pure, map_pure, pure_bind]
          dsimp only [Prod.map, _root_.id]
          erw [congrArg (fun s => maskOut (onIn₂ i x' s).1) hrel.2]
          refine hk _ _ _ ⟨hrel.1, congrArg (fun s => (onIn₂ i x' s).2) hrel.2⟩
    · dsimp only [translateOTExecMap]
      rw [Machine.runFrom_query, execMachine_handle_inr, bind_map_left]
      conv_rhs => rw [Machine.runFrom_query, execMachine_handle_inr, bind_map_left]
      dsimp only [translateOTAdv, StateT.run]
      erw [← hrel.1]
      exact runFrom_liftNet_translate mapIn maskOut hmask onIn₁ onIn₂ hin C κ
        (((A κ C).handle a).run s₀.1) s₀.2 s₁.2 hrel.2
        (fun ⟨⟨r, sA'⟩, sP'⟩ => k₀ (r, (sA', sP')))
        (fun ⟨⟨r, sA'⟩, sP'⟩ => k₁ (r, (sA', sP')))
        (fun ⟨r, sA'⟩ s₁' s₂' hs => hk r (sA', s₁') (sA', s₂') ⟨rfl, hs⟩)

private theorem exec_fot_challenge_eq {M In Out AdvQ AdvR : Type}
    (onIn : Bool → Fin 2 → In → OTState M → Option Out × OTState M)
    (R : OTState M → OTState M → Prop) (hR0 : R {} {})
    (hin : ∀ {s₀ s₁}, R s₀ s₁ → ∀ i x,
      (onIn false i x s₀).1 = (onIn true i x s₁).1 ∧ R (onIn false i x s₀).2 (onIn true i x s₁).2)
    (hbk : ∀ {s₀ s₁}, R s₀ s₁ → ∀ q,
      (fotOnBackdoorPure q s₀).1 = (fotOnBackdoorPure q s₁).1 ∧
      R (fotOnBackdoorPure q s₀).2 (fotOnBackdoorPure q s₁).2)
    (A : ExecAdversary 2 In Out OTBackdoor OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (mkPureOT (onIn false)).toProtocol A C Z κ z =
      exec (mkPureOT (onIn true)).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (mkPureOT (onIn false)).toProtocol,
    exec_eq_exec_dummy (mkPureOT (onIn true)).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, mkPureOT,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine _ _ (fun _ => True) R (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ hR0 _ _ (fun _ _ _ _ => rfl) fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  have step : ∀ {m₀ m₁ : ProbOracleComp OracleSpec.empty _} {p₀ p₁ : _ × OTState M},
      m₀ = pure p₀ → m₁ = pure p₁ → p₀.1 = p₁.1 ∧ R p₀.2 p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
    exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  have hl b i x s :=
    (mkPureOT (onIn b)).corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x s
  have hr b q' s :=
    (mkPureOT (onIn b)).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl)
      (fun _ _ => rfl) q' s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · exact step (hl false i x s₀) (hl true i x s₁) (by simp [hi, hrel])
    · have hi' := hin hrel i x
      exact step (hl false i x s₀) (hl true i x s₁) (by simp [hi, hi'.1, hi'.2])
  · by_cases hi : i ∈ C
    · have hi' := hin hrel i x
      exact step (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁)
        (by erw [routedPure_inl, routedPure_inl]; simp [hi, hi'.1, hi'.2])
    · exact step (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁)
        (by erw [routedPure_inl, routedPure_inl]; simp [hi, hrel])
  · have hb := hbk hrel q
    exact step (hr false (.inr q) s₀) (hr true (.inr q) s₁)
      (by erw [routedPure_inr, routedPure_inr]; exact ⟨congrArg Sum.inr hb.1, hb.2⟩)

/-! ### Sender privacy (`fotSenderChallenge`) -/

/-- Party inputs of `fotSenderChallenge`: mirrors `OTInput M`, adding `sendPair msgs₀ msgs₁` so
sender `0` can submit a left-or-right message pair agreeing on the receiver's target bit `c₀`. -/
inductive OTSenderChallengeInput (M : Type) : Type
  /-- Sender `0` submits a fixed message pair `msgs`. -/
  | send (msgs : OTMessages M)
  /-- Sender `0` offers challenge pairs `msgs₀` (`false`) and `msgs₁` (`true`). -/
  | sendPair (msgs₀ msgs₁ : OTMessages M)
  /-- Receiver `1` selects choice bit `b`. -/
  | choose (b : Bool)
  /-- Receiver `1` polls its observable output. -/
  | query
  deriving DecidableEq, Repr

/-- Translate an `OTSenderChallengeInput M` to the underlying `OTInput M` when admissible for
target choice bit `c₀` and challenge bit `b` (`sendPair` with `msgs₀.select c₀ = msgs₁.select c₀`,
and `.choose c` with `c = c₀`); inadmissible inputs map to `none` (no-op). -/
@[expose] def OTSenderChallengeInput.toOTInput? {M : Type} [DecidableEq M] (c₀ b : Bool) :
    OTSenderChallengeInput M → Option (OTInput M)
  | .send msgs => some (.send msgs)
  | .sendPair msgs₀ msgs₁ =>
    if msgs₀.select c₀ = msgs₁.select c₀ then some (.send (if b then msgs₁ else msgs₀)) else none
  | .choose c => if c == c₀ then some (.choose c) else none
  | .query => some .query

/-- Left-or-right sender-privacy challenge functionality delegating admissible party inputs directly
through `(fot M).onInput` via `OTSenderChallengeInput.toOTInput?` and sharing `(fot M).init` and
`(fot M).onBackdoor`. Works for all static corruptions `C : Finset (Fin 2)`: when `0 ∈ C`,
`corruptRouter` discards party-`0` calls while adversary-port `.inl (0, .sendPair ...)` remains
identically distributed; when `1 ∈ C`, `.choose c` accepts only `c = c₀` so a corrupted receiver
cannot query `!c₀`. -/
@[expose] def fotSenderChallenge (M : Type) [DecidableEq M] (c₀ b : Bool) :
    IdealFunctionality 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply where
  State := OTState M
  init := (fot M).init
  onInput i x s := match x.toOTInput? c₀ b with
    | some x' => (fot M).onInput i x' s
    | none => pure (none, s)
  onBackdoor := (fot M).onBackdoor

private def senderChallengeStep {M : Type} [DecidableEq M] (c₀ b : Bool)
    (i : Fin 2) (x : OTSenderChallengeInput M) (s : OTState M) : Option (OTOutput M) × OTState M :=
  match x.toOTInput? c₀ b with
  | some x' => fotOnInputPure i x' s
  | none => (none, s)

private theorem fot_eq_mk {M : Type} :
    fot M = mkPureOT fotOnInputPure :=
  congrArg₂ (fun f g => (⟨OTState M, fun _ _ => pure {}, f, g⟩ :
      IdealFunctionality 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply))
    (funext fun i => funext fun x => funext fun s => fot_onInput_eq_pure i x s)
    (funext fun q => funext fun s => fot_onBackdoor_eq_pure q s)

private theorem fotSenderChallenge_eq_mk {M : Type} [DecidableEq M] (c₀ b : Bool) :
    fotSenderChallenge M c₀ b = mkPureOT (senderChallengeStep c₀ b) := by
  refine congrArg₂ (fun f g => (⟨OTState M, fun _ _ => pure {}, f, g⟩ :
      IdealFunctionality 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply))
    ?_ (funext fun q => funext fun s => fot_onBackdoor_eq_pure q s)
  funext i x s
  dsimp only [fotSenderChallenge, senderChallengeStep]
  cases hx : x.toOTInput? c₀ b with
  | some x' => exact fot_onInput_eq_pure i x' s
  | none => rfl

/-- **Equivalence between `fotSenderChallenge` and `fot`:** executing
`fotSenderChallenge M c₀ b` against any `(A, C, Z)` has the exact same distribution as executing
`fot M` against the translated adversary `translateOTAdv` and environment `translateOTEnv`. -/
theorem exec_fotSenderChallenge_eq_fot {M : Type} [DecidableEq M] (c₀ b : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTSenderChallengeInput M) (OTOutput M) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fotSenderChallenge M c₀ b).toProtocol A C Z κ z =
      exec (fot M).toProtocol
        (translateOTAdv (OTSenderChallengeInput.toOTInput? c₀ b) _root_.id A) C
        (translateOTEnv (OTSenderChallengeInput.toOTInput? c₀ b) _root_.id Z) κ z := by
  rw [fotSenderChallenge_eq_mk c₀ b, fot_eq_mk]
  exact exec_translateOT_eq (OTSenderChallengeInput.toOTInput? c₀ b) _root_.id rfl
    (senderChallengeStep c₀ b) fotOnInputPure
    (fun i x s => by dsimp only [senderChallengeStep]; cases x.toOTInput? c₀ b <;> rfl)
    A C Z κ z

private def OTSenderRel {M : Type} (c₀ : Bool) (s₀ s₁ : OTState M) : Prop :=
  (match s₀.senderMsgs, s₁.senderMsgs with
   | none, none => True
   | some m₀, some m₁ => m₀.select c₀ = m₁.select c₀
   | _, _ => False) ∧
    s₀.receiverChoice = s₁.receiverChoice ∧
    s₀.receiverChoice.all (· == c₀) = true ∧
    s₀.delivered = s₁.delivered ∧
    s₀.aborted = s₁.aborted

private theorem OTSenderRel.query_output {M : Type} {c₀ : Bool} {s₀ s₁ : OTState M}
    (h : OTSenderRel c₀ s₀ s₁) : s₀.receiverOutput = s₁.receiverOutput := by
  rcases h with ⟨hm, hc, hall, hd, ha⟩
  simp only [OTState.receiverOutput, ha, hd, ← hc]
  rcases h0 : s₀.senderMsgs with _ | m₀ <;> rcases h1 : s₁.senderMsgs with _ | m₁
  · rfl
  · simp [h0, h1] at hm
  · simp [h0, h1] at hm
  · rw [h0, h1] at hm
    rcases hc0 : s₀.receiverChoice with _ | b'
    · rfl
    · simp only [hc0, Option.all_some, beq_iff_eq] at hall
      subst hall
      simp only [hm]

private theorem OTSenderRel.input {M : Type} [DecidableEq M] {c₀ : Bool}
    {s₀ s₁ : OTState M} (h : OTSenderRel c₀ s₀ s₁) (i : Fin 2) (x : OTSenderChallengeInput M) :
    (senderChallengeStep c₀ false i x s₀).1 = (senderChallengeStep c₀ true i x s₁).1 ∧
      OTSenderRel c₀ (senderChallengeStep c₀ false i x s₀).2
        (senderChallengeStep c₀ true i x s₁).2 := by
  rcases h with ⟨hm, hc, hall, hd, ha⟩
  have hsend : ∀ m₀ m₁, m₀.select c₀ = m₁.select c₀ →
      (fotOnInputPure 0 (.send m₀) s₀).1 = (fotOnInputPure 0 (.send m₁) s₁).1 ∧
        OTSenderRel c₀ (fotOnInputPure 0 (.send m₀) s₀).2 (fotOnInputPure 0 (.send m₁) s₁).2 := by
    intro m₀ m₁ hsel
    rcases h0 : s₀.senderMsgs with _ | a <;> rcases h1 : s₁.senderMsgs with _ | b <;>
      simp_all [OTSenderRel, fotOnInputPure]
  dsimp only [OTSenderRel] at hsend ⊢
  by_cases hi : i = 0
  · cases x with
    | send msgs =>
      simpa [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi] using
        hsend msgs msgs rfl
    | sendPair msgs₀ msgs₁ =>
      by_cases heq : msgs₀.select c₀ = msgs₁.select c₀
      · simpa [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi,
          heq] using hsend msgs₀ msgs₁ heq
      · simpa [senderChallengeStep, OTSenderChallengeInput.toOTInput?, heq] using
          ⟨hm, hc, hall, hd, ha⟩
    | choose c =>
      have hall' : s₁.receiverChoice.all (· == c₀) = true := hc ▸ hall
      by_cases hcc : c == c₀ <;>
        simp [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi, hcc, hm,
          hc, hd, ha, hall']
    | query =>
      simpa [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi] using
        ⟨hm, hc, hall, hd, ha⟩
  · cases x with
    | choose c =>
      dsimp only [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure]
      by_cases hcc : c == c₀
      · simp only [hcc, ↓reduceIte, hi]
        rcases hc0 : s₀.receiverChoice with _ | b'
        · have hc1 : s₁.receiverChoice = none := hc.symm.trans hc0
          simp only [hc1, Option.isNone_none, ↓reduceIte]
          exact ⟨trivial, hm, trivial, by simpa using hcc, hd, ha⟩
        · have hc1 : s₁.receiverChoice = some b' := hc.symm.trans hc0
          simp only [hc0, hc1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hm, trivial, hc0 ▸ hall, hd, ha⟩
      · simp only [hcc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, hm, hc, hall, hd, ha⟩
    | query =>
      have hout := OTSenderRel.query_output ⟨hm, hc, hall, hd, ha⟩
      simpa [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi,
        hout] using ⟨hm, hc, hall, hd, ha⟩
    | send _ =>
      simpa [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi] using
        ⟨hm, hc, hall, hd, ha⟩
    | sendPair msgs₀ msgs₁ =>
      have hall' : s₁.receiverChoice.all (· == c₀) = true := hc ▸ hall
      by_cases heq : msgs₀.select c₀ = msgs₁.select c₀ <;>
        simp [senderChallengeStep, OTSenderChallengeInput.toOTInput?, fotOnInputPure, hi, heq, hm,
          hc, hd, ha, hall']

private theorem OTSenderRel.backdoor {M : Type} {c₀ : Bool}
    {s₀ s₁ : OTState M} (h : OTSenderRel c₀ s₀ s₁) (q : OTBackdoor) :
    (fotOnBackdoorPure q s₀).1 = (fotOnBackdoorPure q s₁).1 ∧
    OTSenderRel c₀ (fotOnBackdoorPure q s₀).2 (fotOnBackdoorPure q s₁).2 :=
  fotOnBackdoorPure_rel (OTSenderRel c₀)
    (fun {s₀ s₁} ⟨hm, hc, _, hd, ha⟩ => ⟨by
      rcases h0 : s₀.senderMsgs with _ | _ <;> rcases h1 : s₁.senderMsgs with _ | _ <;>
        simp_all,
      congrArg Option.isSome hc, hd, ha⟩)
    (fun ⟨hm, hc, hall, _, ha⟩ => ⟨hm, hc, hall, rfl, ha⟩)
    (fun ⟨hm, hc, hall, hd, _⟩ => ⟨hm, hc, hall, hd, rfl⟩)
    h q

/-- **Unconditional sender privacy (`exec` equality):** for every adversary `A`, environment `Z`,
static corruption set `C : Finset (Fin 2)` (including `C = {1}`), `κ`, and `z`, the two worlds of
`fotSenderChallenge M c₀` produce identical execution distributions. -/
theorem exec_fotSenderChallenge_eq {M : Type} [DecidableEq M] (c₀ : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTSenderChallengeInput M) (OTOutput M) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fotSenderChallenge M c₀ false).toProtocol A C Z κ z =
      exec (fotSenderChallenge M c₀ true).toProtocol A C Z κ z := by
  rw [fotSenderChallenge_eq_mk c₀ false, fotSenderChallenge_eq_mk c₀ true]
  exact exec_fot_challenge_eq (senderChallengeStep c₀) (OTSenderRel c₀)
    ⟨trivial, rfl, rfl, rfl, rfl⟩ (fun h => h.input) (fun h => h.backdoor) A C Z κ z

/-- **Concrete `0`-error sender privacy (`Game.IndistinguishableWithin`):** for every adversary
`A`, corruption set `C : Finset (Fin 2)`, arbitrary `{Resource : Type*}`, `Within`, and `z`, the
two worlds of `fotSenderChallenge M c₀` are `Game.IndistinguishableWithin` with error `0`. -/
theorem fotSenderChallenge_indistinguishableWithin {M : Type} [DecidableEq M] {Resource : Type*}
    (c₀ : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource → Environment 2 (OTSenderChallengeInput M) (OTOutput M) AdvQ AdvR →
      Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fotSenderChallenge M c₀ false).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fotSenderChallenge M c₀ true).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fotSenderChallenge_eq c₀ A C Z κ z, Game.advantage_self]

/-! ### Receiver privacy (`fotReceiverChallenge`) -/

/-- Party inputs of `fotReceiverChallenge`: adds `choosePair c₀ c₁` at receiver `1` so the
challenge bit `b` selects between choice bits `c₀` and `c₁`. -/
inductive OTReceiverChallengeInput (M : Type) : Type
  /-- Sender `0` submits message pair `msgs`. -/
  | send (msgs : OTMessages M)
  /-- Receiver `1` submits choice bit `c`. -/
  | choose (c : Bool)
  /-- Receiver `1` offers challenge choice bits `c₀` (`false`) and `c₁` (`true`). -/
  | choosePair (c₀ c₁ : Bool)
  /-- Receiver `1` polls output status (with delivered message masked to `()`). -/
  | query
  deriving DecidableEq, Repr

/-- Translate an `OTReceiverChallengeInput M` to the underlying `OTInput M` using challenge bit
`b`. -/
@[expose] def OTReceiverChallengeInput.toOTInput {M : Type} (b : Bool) :
    OTReceiverChallengeInput M → OTInput M
  | .send msgs => .send msgs
  | .choose c => .choose c
  | .choosePair c₀ c₁ => .choose (if b then c₁ else c₀)
  | .query => .query

/-- Mask delivered payloads of `OTOutput M` to `PUnit` while preserving `.aborted` vs
`.delivered ()` vs `none`. -/
@[expose] def maskOTOutput {M : Type} : Option (OTOutput M) → Option (OTOutput PUnit)
  | some (.delivered _) => some (.delivered PUnit.unit)
  | some .aborted => some .aborted
  | none => none

/-- Left-or-right receiver-privacy challenge functionality delegating party inputs directly through
`(fot M).onInput` via `OTReceiverChallengeInput.toOTInput` and masking delivered outputs to
`.delivered ()` via `maskOTOutput` (preserving `.aborted` vs `.delivered ()` vs `none`). Works for
all `C : Finset (Fin 2)`: when `1 ∈ C`, party-`1` inputs are ignored by `corruptRouter` while
adversary-port `.inl (1, ...)` still forwards masked poll outputs. -/
@[expose] def fotReceiverChallenge (M : Type) (b : Bool) :
    IdealFunctionality 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor OTBackdoorReply
    where
  State := OTState M
  init := (fot M).init
  onInput i x s := Prod.map maskOTOutput _root_.id <$> (fot M).onInput i (x.toOTInput b) s
  onBackdoor := (fot M).onBackdoor

private def receiverChallengeStep {M : Type} (b : Bool)
    (i : Fin 2) (x : OTReceiverChallengeInput M) (s : OTState M) :
    Option (OTOutput PUnit) × OTState M :=
  let p := fotOnInputPure i (x.toOTInput b) s
  (maskOTOutput p.1, p.2)

private theorem fotReceiverChallenge_eq_mk {M : Type} (b : Bool) :
    fotReceiverChallenge M b = mkPureOT (receiverChallengeStep b) := by
  refine congrArg₂ (fun f g => (⟨OTState M, fun _ _ => pure {}, f, g⟩ :
      IdealFunctionality 2 (OTReceiverChallengeInput M) (OTOutput PUnit)
        OTBackdoor OTBackdoorReply))
    ?_ (funext fun q => funext fun s => fot_onBackdoor_eq_pure q s)
  funext i x s
  dsimp only [fotReceiverChallenge, receiverChallengeStep]
  change Prod.map maskOTOutput _root_.id <$> ((fot M).onInput i (x.toOTInput b)).run s = _
  erw [fot_onInput_eq_pure, map_pure]
  rfl

/-- **Equivalence between `fotReceiverChallenge` and `fot`:** executing `fotReceiverChallenge M b`
against any `(A, C, Z)` has the exact same distribution as executing `fot M` against the
translated adversary `translateOTAdv` and environment `translateOTEnv`. -/
theorem exec_fotReceiverChallenge_eq_fot {M : Type} (b : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (OTReceiverChallengeInput M) (OTOutput PUnit) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fotReceiverChallenge M b).toProtocol A C Z κ z =
      exec (fot M).toProtocol
        (translateOTAdv (some ∘ OTReceiverChallengeInput.toOTInput b) maskOTOutput A) C
        (translateOTEnv (some ∘ OTReceiverChallengeInput.toOTInput b) maskOTOutput Z) κ z := by
  rw [fotReceiverChallenge_eq_mk b, fot_eq_mk]
  exact exec_translateOT_eq (some ∘ OTReceiverChallengeInput.toOTInput b) maskOTOutput rfl
    (receiverChallengeStep b) fotOnInputPure (fun _ _ _ => rfl) A C Z κ z

private def OTReceiverRel {M : Type} (s₀ s₁ : OTState M) : Prop :=
  s₀.senderMsgs = s₁.senderMsgs ∧
    s₀.receiverChoice.isSome = s₁.receiverChoice.isSome ∧
    s₀.delivered = s₁.delivered ∧
    s₀.aborted = s₁.aborted

private theorem OTReceiverRel.input {M : Type} {s₀ s₁ : OTState M} (h : OTReceiverRel s₀ s₁)
    (i : Fin 2) (x : OTReceiverChallengeInput M) :
    (receiverChallengeStep false i x s₀).1 = (receiverChallengeStep true i x s₁).1 ∧
      OTReceiverRel (receiverChallengeStep false i x s₀).2
        (receiverChallengeStep true i x s₁).2 := by
  rcases h with ⟨hs, hc, hd, ha⟩
  dsimp only [OTReceiverRel, receiverChallengeStep, OTReceiverChallengeInput.toOTInput,
    fotOnInputPure]
  by_cases hi : i = 0
  · cases x with
    | send msgs =>
      by_cases hn : s₀.senderMsgs.isNone <;>
        simp [hi, ← hs, hn, hc, hd, ha, maskOTOutput]
    | choose _ | choosePair _ _ | query =>
      simpa [hi, maskOTOutput] using ⟨hs, hc, hd, ha⟩
  · cases x with
    | choose c =>
      rcases h0 : s₀.receiverChoice with _ | _ <;> rcases h1 : s₁.receiverChoice with _ | _ <;>
        simp_all [maskOTOutput]
    | choosePair c₀ c₁ =>
      rcases h0 : s₀.receiverChoice with _ | _ <;> rcases h1 : s₁.receiverChoice with _ | _ <;>
        simp_all [maskOTOutput]
    | query =>
      have hout : maskOTOutput s₀.receiverOutput = maskOTOutput s₁.receiverOutput := by
        simp only [OTState.receiverOutput, ha, hd, ← hs]
        rcases h0 : s₀.receiverChoice with _ | _ <;> rcases h1 : s₁.receiverChoice with _ | _
        · rfl
        · exact absurd hc (by simp [h0, h1])
        · exact absurd hc (by simp [h0, h1])
        · cases s₀.senderMsgs <;> split_ifs <;> rfl
      simpa [hi, hout] using ⟨hs, hc, hd, ha⟩
    | send _ =>
      simpa [hi, maskOTOutput] using ⟨hs, hc, hd, ha⟩

private theorem OTReceiverRel.backdoor {M : Type} {s₀ s₁ : OTState M} (h : OTReceiverRel s₀ s₁)
    (q : OTBackdoor) :
    (fotOnBackdoorPure q s₀).1 = (fotOnBackdoorPure q s₁).1 ∧
    OTReceiverRel (fotOnBackdoorPure q s₀).2 (fotOnBackdoorPure q s₁).2 :=
  fotOnBackdoorPure_rel OTReceiverRel
    (fun ⟨hs, hc, hd, ha⟩ => ⟨congrArg Option.isSome hs, hc, hd, ha⟩)
    (fun ⟨hs, hc, _, ha⟩ => ⟨hs, hc, rfl, ha⟩)
    (fun ⟨hs, hc, hd, _⟩ => ⟨hs, hc, hd, rfl⟩)
    h q

/-- **Unconditional receiver privacy (`exec` equality):** for every adversary `A`, environment `Z`,
static corruption set `C : Finset (Fin 2)` (including corrupted sender `C = {0}`), `κ`, and `z`,
both worlds of `fotReceiverChallenge M` produce identical execution distributions. -/
theorem exec_fotReceiverChallenge_eq {M : Type} {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (OTReceiverChallengeInput M) (OTOutput PUnit) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fotReceiverChallenge M false).toProtocol A C Z κ z =
      exec (fotReceiverChallenge M true).toProtocol A C Z κ z := by
  rw [fotReceiverChallenge_eq_mk false, fotReceiverChallenge_eq_mk true]
  exact exec_fot_challenge_eq receiverChallengeStep OTReceiverRel
    ⟨rfl, rfl, rfl, rfl⟩ (fun h => h.input) (fun h => h.backdoor) A C Z κ z

/-- **Concrete `0`-error receiver privacy (`Game.IndistinguishableWithin`):** for every adversary
`A`, corruption set `C : Finset (Fin 2)`, arbitrary `{Resource : Type*}`, `Within`, and `z`, the
two worlds of `fotReceiverChallenge M` are `Game.IndistinguishableWithin` with error `0`. -/
theorem fotReceiverChallenge_indistinguishableWithin {M : Type} {Resource : Type*}
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource →
      Environment 2 (OTReceiverChallengeInput M) (OTOutput PUnit) AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fotReceiverChallenge M false).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fotReceiverChallenge M true).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fotReceiverChallenge_eq A C Z κ z, Game.advantage_self]

/-! ### Reachable state invariants and delivery soundness for `fot` -/

/-- Reachable state consistency invariant of `fot`: `delivered` and `aborted` never both hold,
and `delivered = true` implies both inputs have been submitted. -/
structure OTValidState {M : Type} (s : OTState M) : Prop where
  /-- Delivery and abort are mutually exclusive. -/
  not_both : ¬ (s.delivered = true ∧ s.aborted = true)
  /-- Delivery requires sender messages. -/
  delivered_sender : s.delivered = true → s.senderMsgs.isSome = true
  /-- Delivery requires receiver choice. -/
  delivered_receiver : s.delivered = true → s.receiverChoice.isSome = true

private theorem fot_single_step_of_pure {M : Type} (R : OTState M → OTState M → Prop)
    (hin : ∀ i x s, R s (fotOnInputPure i x s).2)
    (hbk : ∀ bq s, R s (fotOnBackdoorPure bq s).2)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × OTInput M) ⊕ OTBackdoor) (s : OTState M)
    (r : protocolSpec 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply q × OTState M)
    (hr : r ∈ (Machine.closeEval (((fot M).toProtocol κ C).handle q |>.run s)).support) :
    R s r.2 := by
  rcases q with ⟨i, x⟩ | bq
  · erw [closeEval_toProtocol_inl, fot_onInput_eq_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hr
    exact hr ▸ hin i x s
  · erw [closeEval_toProtocol_inr, fot_onBackdoor_eq_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hr
    exact hr ▸ hbk bq s

/-- **Reachable state validity for `fot`:** every state visited during `execMachine` execution
of `fot M` from its initial state satisfies `OTValidState`. -/
theorem execMachine_fot_validState {M AdvQ AdvR α : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp (execSpec 2 (OTInput M) (OTOutput M)
      AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fot M).toProtocol A κ C).State}
    (hinit : st₀ ∈ (execMachine (fot M).toProtocol A κ C).init.eval.support)
    {a : α}
    (hx : (a, st₁) ∈
      (Machine.closeEval ((execMachine (fot M).toProtocol A κ C).runFrom prog st₀)).support) :
    OTValidState st₁.2 := by
  have hP0 := (mem_support_execMachine_init hinit).2
  dsimp only [IdealFunctionality.toProtocol, fot] at hP0
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP0
  have hvalid0 : OTValidState st₀.2 :=
    hP0 ▸ ⟨fun ⟨h, _⟩ => Bool.false_ne_true h, by simp, by simp⟩
  refine execMachine_invariant_of_mem_support_runFrom (fot M).toProtocol A κ C
    (fun s s' => OTValidState s → OTValidState s') (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fot_single_step_of_pure (fun s s' => OTValidState s → OTValidState s') ?_ ?_ κ C)
    prog st₀ hx hvalid0
  · intro i x s ⟨hnb, hds, hdr⟩
    by_cases hi : i = 0 <;> cases x <;> simp only [fotOnInputPure, hi, ↓reduceIte] <;>
      (try split_ifs) <;> exact ⟨hnb, by simp_all, by simp_all⟩
  · intro q s ⟨hnb, hds, hdr⟩
    cases q <;> simp only [fotOnBackdoorPure] <;> (try split_ifs) <;>
      exact ⟨by simp_all, by simp_all, by simp_all⟩

/-- **Write-once monotonicity across full `execMachine` executions:** across any `runFrom` run of
`execMachine (fot M).toProtocol A κ C` and any static corruption set `C`, inputs are locked
write-once and `delivered`/`aborted` are sticky. -/
theorem execMachine_fot_monotone {M AdvQ AdvR α : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp (execSpec 2 (OTInput M) (OTOutput M)
      AdvQ AdvR) α)
    (st₀ : (execMachine (fot M).toProtocol A κ C).State) {a : α}
    {st₁ : (execMachine (fot M).toProtocol A κ C).State}
    (hx : (a, st₁) ∈
      (Machine.closeEval ((execMachine (fot M).toProtocol A κ C).runFrom prog st₀)).support) :
    OTState.Monotone st₀.2 st₁.2 := by
  refine execMachine_invariant_of_mem_support_runFrom (fot M).toProtocol A κ C
    OTState.Monotone OTState.Monotone.refl (fun hab hbc => hab.trans hbc)
    (fot_single_step_of_pure OTState.Monotone ?_ ?_ κ C) prog st₀ hx
  · intro i x s
    by_cases hi : i = 0 <;> cases x <;> simp only [fotOnInputPure, hi, ↓reduceIte] <;>
      (try split_ifs with h) <;> first
      | exact OTState.Monotone.refl s
      | exact ⟨fun _ hm => (by rw [hm] at h; cases h), fun _ h => h, id, id⟩
      | exact ⟨fun _ h => h, fun _ hb => (by rw [hb] at h; cases h), id, id⟩
  · intro q s
    cases q <;> simp only [fotOnBackdoorPure] <;> (try split_ifs) <;> first
      | exact OTState.Monotone.refl s
      | exact ⟨fun _ h => h, fun _ h => h, fun _ => rfl, id⟩
      | exact ⟨fun _ h => h, fun _ h => h, id, fun _ => rfl⟩

/-- Three-stage adversary for the UC 1-out-of-2 OT delivery-soundness experiment; stages interact on
`netSpec AdvQ AdvR` through `A` (with no direct inter-stage state outside `A`). -/
structure OTDeliveryAdv (M AdvQ AdvR : Type) : Type where
  /-- Stage 1: choose sender `0`'s message pair `(m₀, m₁)`. -/
  chooseMsgs : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) (OTMessages M)
  /-- Stage 2: choose receiver `1`'s choice bit `b`. -/
  chooseBit : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Bool
  /-- Stage 3: schedule network/backdoor queries (delivery, abort, corrupt ports) before poll. -/
  deliverPhase : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit

/-- UC OT delivery-soundness program: submits `msgs` at sender `0`, submits `b` at receiver `1`,
lets `adv` drive `deliverPhase`, polls receiver `1`, and returns `true` iff receiver `1` outputs
`some (.delivered m)` with `m ≠ msgs.select b`. -/
@[expose] def otDeliveryProgram {M AdvQ AdvR : Type} [DecidableEq M]
    (κ : ℕ) (z : List Bool) (adv : OTDeliveryAdv M AdvQ AdvR) :
    ProbOracleComp (execSpec 2 (OTInput M) (OTOutput M) AdvQ AdvR) Bool := do
  let msgs ← liftNet (adv.chooseMsgs κ z)
  let _ ← queryParty 0 (.send msgs)
  let b ← liftNet (adv.chooseBit κ z)
  let _ ← queryParty 1 (.choose b)
  liftNet (adv.deliverPhase κ z)
  let out ← queryParty 1 .query
  match out with
  | some (.delivered m) => return decide (m ≠ msgs.select b)
  | _ => return false

/-- Evaluated UC OT delivery-soundness game for any OT-interface protocol `π`. -/
@[expose] noncomputable def otDeliveryGame {M NetQ NetR AdvQ AdvR : Type} [DecidableEq M]
    (π : Protocol 2 (OTInput M) (OTOutput M) NetQ NetR)
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) NetQ NetR AdvQ AdvR) (C : Finset (Fin 2))
    (z : List Bool) (adv : OTDeliveryAdv M AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (otDeliveryProgram κ z adv)).eval

private theorem queriesSatisfy_liftNet {n : ℕ} {In Out Q R α : Type}
    (p : ProbOracleComp (netSpec Q R) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True)
        (Sum.elim (fun (_ : Fin n × In) => False) (fun (_ : Q) => True)))
      (liftNet (n := n) (In := In) (Out := Out) p) := by
  induction p using OracleComp.induction with
  | pure _ =>
    rw [liftNet, Machine.liftRightProgram_pure]
    exact OracleComp.QueriesSatisfy.pure _
  | query_bind q _ ih =>
    simp only [liftNet, Machine.liftRightProgram, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query] at *
    rcases q with k | q <;>
      exact OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) ih

private theorem execMachine_fot_liftNet_preserve {M AdvQ AdvR α : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (P : OTState M → Prop)
    (hin : ∀ i ∈ C, ∀ x s, P s → P (fotOnInputPure i x s).2)
    (hbk : ∀ q s, P s → P (fotOnBackdoorPure q s).2)
    (p : ProbOracleComp (netSpec AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fot M).toProtocol A κ C).State} {a : α}
    (hP : P st₀.2)
    (hx : (a, st₁) ∈
      (Machine.closeEval
        ((execMachine (fot M).toProtocol A κ C).runFrom (liftNet p) st₀)).support) :
    P st₁.2 := by
  refine Machine.mem_support_closeEval_runFrom_invariant (execMachine (fot M).toProtocol A κ C)
    (Sum.elim (fun (_ : Fin 2 × OTInput M) => False) (fun (_ : AdvQ) => True))
    (fun s₀ s₁ => P s₀.2 → P s₁.2) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (liftNet p) (queriesSatisfy_liftNet p) st₀ hx (fun q st y hq hy => ?_) hP
  rcases q with ⟨i, inp⟩ | aq
  · exact False.elim hq
  · rw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨⟨⟨_, _⟩, sP''⟩, hz, rfl⟩
    refine Machine.mem_support_closeEval_runFrom_invariant
      (corruptRouter C ((fot M).toProtocol κ C))
      (Sum.elim (fun (_ : Fin 2 × OTInput M) => False) (fun _ => True))
      (fun s₀ s₁ => P s₀ → P s₁) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
      (liftNet (((A κ C).handle aq).run st.1))
      (queriesSatisfy_liftNet (((A κ C).handle aq).run st.1)) st.2 hz ?_
    intro q' s' r' hq' hr'
    rcases q' with ⟨i, x⟩ | q'
    · exact False.elim hq'
    · erw [(fot M).corruptRouter_handle_inr_run_pure κ C fot_onInput_eq_pure fot_onBackdoor_eq_pure,
        Machine.mem_support_closeEval_pure] at hr'
      subst hr'
      rcases q' with ⟨i, x⟩ | bq
      · by_cases hi : i ∈ C <;> simp only [routedPure, routeNet, hi, ↓reduceIte]
        · exact hin i hi x s'
        · exact fun h => h
      · exact hbk bq s'

private theorem execMachine_fot_liftNet_none {M AdvQ AdvR α : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} {party : Fin 2} (hparty : party ∉ C)
    (p : ProbOracleComp (netSpec AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fot M).toProtocol A κ C).State} {a : α}
    (hinit : (if party = 0 then st₀.2.senderMsgs.isNone else st₀.2.receiverChoice.isNone) = true)
    (hx : (a, st₁) ∈
      (Machine.closeEval
        ((execMachine (fot M).toProtocol A κ C).runFrom (liftNet p) st₀)).support) :
    (if party = 0 then st₁.2.senderMsgs.isNone else st₁.2.receiverChoice.isNone) = true := by
  refine execMachine_fot_liftNet_preserve A κ C
    (fun s => (if party = 0 then s.senderMsgs.isNone else s.receiverChoice.isNone) = true)
    ?_ ?_ p hinit hx
  · intro i hi x s hs
    have hne : i ≠ party := fun h => hparty (h ▸ hi)
    fin_cases party <;> fin_cases i <;> cases x <;>
      simp_all [fotOnInputPure] <;> split_ifs <;> simp_all
  · intro q s hs
    by_cases hp : party = 0 <;> cases q <;>
      simp only [hp, ↓reduceIte, fotOnBackdoorPure] at hs ⊢ <;> (try split_ifs) <;> exact hs

private theorem handle_inl_fot_eq {M AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : OTInput M)
    (st : (execMachine (fot M).toProtocol A κ C).State) :
    Machine.closeEval (((execMachine (fot M).toProtocol A κ C).handle (.inl (i, x))).run st) =
      PMF.pure ((fotOnInputPure i x st.2).1, (st.1, (fotOnInputPure i x st.2).2)) := by
  erw [execMachine_handle_inl_of_notMem _ A κ C hi, Machine.closeEval_map]
  change (Machine.closeEval (ProbOracleComp.sample (((fot M).onInput i x).run st.2))).map
      (fun p => (p.1, (st.1, p.2))) = _
  erw [fot_onInput_eq_pure, ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem otDeliveryProgram_support_false {M AdvQ AdvR : Type} [DecidableEq M]
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (adv : OTDeliveryAdv M AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (otDeliveryGame (fot M).toProtocol A C z adv κ).support) :
    b = false := by
  uc_norm [otDeliveryGame, Machine.run, Machine.link, otDeliveryProgram] at hb
  supp_cases hb with
    ⟨st₀, hst₀, ⟨msgs, st₁⟩, hcm, ⟨_, st₂⟩, hsend, ⟨bit, st₃⟩, hcb,
      ⟨_, st₄⟩, hch, ⟨_, st₅⟩, hdel, ⟨out, st₆⟩, hpoll, hret⟩
  dsimp only at hsend hcb hch hdel hpoll hret
  have hP0 := (mem_support_execMachine_init hst₀).2
  erw [show ((fot M).toProtocol κ C).init = pure {} from rfl, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hP0
  have hS1 : st₁.2.senderMsgs = none := Option.isNone_iff_eq_none.mp <|
    execMachine_fot_liftNet_none A κ h0 (adv.chooseMsgs κ z) (by simp [hP0]) hcm
  change (_, st₂) ∈ (Machine.closeEval _).support at hsend
  erw [handle_inl_fot_eq A κ h0 (.send msgs) st₁, PMF.mem_support_pure_iff] at hsend
  cases hsend
  have hS3 := (execMachine_fot_monotone A κ C _ _ hcb).senderMsgs_lock msgs
    (by simp [fotOnInputPure, hS1])
  by_cases h1 : (1 : Fin 2) ∈ C
  · change (out, st₆) ∈ (Machine.closeEval _).support at hpoll
    erw [execMachine_handle_inl_of_mem _ A κ C h1, StateT.run_pure, Machine.closeEval_pure,
      PMF.mem_support_pure_iff] at hpoll
    cases hpoll
    rcases hret with ⟨⟨a', st'⟩, ha', rfl⟩
    uc_norm at ha'
    supp_cases ha'
    rfl
  · have hR1 : st₁.2.receiverChoice = none := Option.isNone_iff_eq_none.mp <|
      execMachine_fot_liftNet_none A κ h1 (adv.chooseMsgs κ z) (by simp [hP0]) hcm
    have hR3 : st₃.2.receiverChoice = none := Option.isNone_iff_eq_none.mp <|
      execMachine_fot_liftNet_none A κ h1 (adv.chooseBit κ z)
        (by simp [fotOnInputPure, hS1, hR1]) hcb
    change (_, st₄) ∈ (Machine.closeEval _).support at hch
    erw [handle_inl_fot_eq A κ h1 (.choose bit) st₃, PMF.mem_support_pure_iff] at hch
    cases hch
    have hS5 := (execMachine_fot_monotone A κ C _ _ hdel).senderMsgs_lock msgs
      (by simp [fotOnInputPure, hS3, hR3])
    have hR5 := (execMachine_fot_monotone A κ C _ _ hdel).receiverChoice_lock bit
      (by simp [fotOnInputPure, hR3])
    change (out, st₆) ∈ (Machine.closeEval _).support at hpoll
    erw [handle_inl_fot_eq A κ h1 .query st₅, PMF.mem_support_pure_iff] at hpoll
    cases hpoll
    dsimp only [fotOnInputPure, OTState.receiverOutput] at hret
    simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hS5, hR5] at hret
    split_ifs at hret <;> rcases hret with ⟨⟨a', st'⟩, ha', rfl⟩ <;> uc_norm at ha' <;>
      supp_cases ha' <;> simp

/-- **Concrete `0`-error delivery soundness for `fot`:** for every adversary `A`, static
corruption set `C` with honest sender `0 ∉ C`, arbitrary `{Resource : Type*}`, `Within`, and
three-stage `OTDeliveryAdv` interacting on `netSpec` through `A`, polling receiver `1` in
`otDeliveryGame` after `.send` and `.choose` never delivers `m ≠ msgs.select b` (probability
`0`). Boundary note: `0 ∉ C` is required (`0 ∈ C` allows substituting `msgs'` on the network
port); when `1 ∈ C`, `corruptRouter` discards honest party-`1` `.query` calls (`none`), so
`otDeliveryGame` evaluates to `PMF.pure false` trivially. -/
theorem fot_deliverySound_succWithin {M AdvQ AdvR : Type} [DecidableEq M] {Resource : Type*}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → OTDeliveryAdv M AdvQ AdvR → Prop) :
    Game.SuccWithin (otDeliveryGame (fot M).toProtocol A C z) Within (fun _ _ => 0) := by
  intro κ _ adv _
  have hzero : (otDeliveryGame (fot M).toProtocol A C z adv κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (otDeliveryProgram_support_false A h0 z adv κ hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

end Cslib.Crypto.Protocols.UC
