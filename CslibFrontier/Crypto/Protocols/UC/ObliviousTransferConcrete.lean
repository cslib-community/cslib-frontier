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

/-!
# Concrete Zero-Error Security and Sharpness for `fot`

This module provides **original library characterizations** (no cited quantitative theorem) over
`Game.IndistinguishableWithin` and `Game.SuccWithin` for the ideal two-party 1-out-of-2 oblivious
transfer functionality `fot M` (`CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean`), in the
**statistical, unbounded-local-computation, call-bounded, static-corruption, pull-based UC port
model** (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; oracle and coin call counts only,
leaving running time out of scope, `#6043`, `#11047`):

* **Sender privacy (`exec_fotSenderChallenge_eq`, `fotSenderChallenge_indistinguishableWithin`):**
  `fotSenderChallenge M c₀ b` wraps `fot M` with a left-or-right `.sendPair msgs₀ msgs₁` input
  (accepted when `s.senderMsgs.isNone` and `msgs₀.select c₀ = msgs₁.select c₀`) and restricts
  receiver choice inputs to `c₀`. Across arbitrary adversary `A`, environment `Z`, static
  corruption set `C : Finset (Fin 2)` (including corrupted receiver `C = {1}`), `κ`, and `z`, both
  challenge worlds produce identical execution distributions and `0`-error
  `Game.IndistinguishableWithin` over arbitrary `{Resource : Type*}` and `Within`. (Permitting
  `.choose (!c₀)` on `1 ∈ C` would leak the other branch; locking `.choose` to `c₀` models the
  fixed extracted choice bit against corrupted receivers.)
* **Receiver privacy (`exec_fotReceiverChallenge_eq`,
  `fotReceiverChallenge_indistinguishableWithin`):** `fotReceiverChallenge M b` wraps `fot M` with
  a left-or-right `.choosePair c₀ c₁` input and masks delivered receiver poll payloads
  `.delivered _` to `.delivered ()` (otherwise the environment could read `b` directly from party
  `1`'s delivered message), preserving `.aborted` vs `.delivered ()`. Across arbitrary `A`, `Z`,
  `C : Finset (Fin 2)` (including corrupted sender `C = {0}`), `κ`, and `z`, both challenge worlds
  induce identical executions and `0`-error `Game.IndistinguishableWithin`.
* **Sharpness against leaky backdoors (`fotSenderLeakyChallenge`, `otSenderLeakAttack`,
  `fotReceiverLeakyChallenge`, `otChoiceLeakAttack`):** exposing `senderMsgs` or `receiverChoice`
  on backdoor `.query` yields explicit `2`-query distinguishers achieving exact advantage `1`,
  refuting `Game.IndistinguishableWithin` below `1` via `Game.IndistinguishableWithin.not_of_lt`.
* **State invariants and adaptive delivery soundness (`execMachine_fot_validState`,
  `execMachine_fot_monotone`, `fot_deliverySound_succWithin`):** `execMachine` executions over
  `fot M` preserve write-once monotonicity and never set both `delivered` and `aborted`; whenever
  sender `0` is honest (`0 ∉ C`, allowing `1 ∈ C`), an honest receiver polling `otDeliveryGame`
  never receives `.delivered m` with `m ≠ msgs.select b` (`0`-error `Game.SuccWithin` over
  arbitrary `{Resource : Type*}`, `Within`, and multi-stage adaptive `OTDeliveryAdv`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OTSenderChallengeInput`,
  `Cslib.Crypto.Protocols.UC.OTState.senderChallengeInput`,
  `Cslib.Crypto.Protocols.UC.fotSenderChallenge`: left-or-right sender-privacy wrapper around `fot`.
* `Cslib.Crypto.Protocols.UC.OTSenderLeakReply`,
  `Cslib.Crypto.Protocols.UC.fotSenderLeakyChallenge`,
  `Cslib.Crypto.Protocols.UC.otSenderLeakAttack`: sender-leaking variant and `2`-query attack.
* `Cslib.Crypto.Protocols.UC.OTReceiverChallengeInput`,
  `Cslib.Crypto.Protocols.UC.OTState.receiverChallengeInput`,
  `Cslib.Crypto.Protocols.UC.fotReceiverChallenge`: left-or-right receiver-privacy wrapper.
* `Cslib.Crypto.Protocols.UC.OTChoiceLeakReply`,
  `Cslib.Crypto.Protocols.UC.fotReceiverLeakyChallenge`,
  `Cslib.Crypto.Protocols.UC.otChoiceLeakAttack`: choice-leaking variant and `2`-query attack.
* `Cslib.Crypto.Protocols.UC.OTValidState`, `Cslib.Crypto.Protocols.UC.OTDeliveryAdv`,
  `Cslib.Crypto.Protocols.UC.otDeliveryProgram`, `Cslib.Crypto.Protocols.UC.otDeliveryGame`:
  validity invariant and adaptive OT delivery-soundness game.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fotSenderChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fotSenderChallenge_indistinguishableWithin`: unconditional `0`-error
  sender privacy of `fotSenderChallenge` for every `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.otSenderLeakAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_exec_otSenderLeakAttack_fotSenderLeaky`,
  `Cslib.Crypto.Protocols.UC.advantage_otSenderLeakAttack_fotSenderLeaky`: `2`-query sender-leak
  break with advantage `1` for any `C` with `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.exec_fotReceiverChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fotReceiverChallenge_indistinguishableWithin`: unconditional `0`-error
  receiver privacy of `fotReceiverChallenge` for every `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.otChoiceLeakAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_exec_otChoiceLeakAttack_fotReceiverLeaky`,
  `Cslib.Crypto.Protocols.UC.advantage_otChoiceLeakAttack_fotReceiverLeaky`: `2`-query choice-leak
  break with advantage `1` for any `C` with `1 ∉ C`.
* `Cslib.Crypto.Protocols.UC.execMachine_fot_validState`,
  `Cslib.Crypto.Protocols.UC.execMachine_fot_monotone`,
  `Cslib.Crypto.Protocols.UC.fot_deliverySound_succWithin`: reachable state validity, write-once
  monotonicity, and `0`-error adaptive delivery soundness for `fot` whenever `0 ∉ C`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  and §23.5.3: ideal 1-out-of-2 oblivious transfer background; all concrete bounds and separations
  here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Pure `fot` step functions and generic helpers -/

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

private theorem closeEval_runFrom_query_of_pure {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {q : ι} {s : M.State} {v : E q × M.State}
    (h : (M.handle q).run s = pure v) (cont : E q → ProbOracleComp E α) :
    Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval (M.runFrom (cont v.1) v.2) :=
  Machine.closeEval_runFrom_query_pure M q s v.1 v.2 cont (congrArg Machine.closeEval h)

private theorem mem_support_closeEval_pure_fst {ι α : Type} {E : ι → Type}
    {M : Machine OracleSpec.empty E} {a a' : α} {s s' : M.State}
    (h : (a', s') ∈ (Machine.closeEval (M.runFrom (pure a) s)).support) : a' = a := by
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

private theorem queriesSatisfy_liftNet {n : ℕ} {In Out Q R α : Type}
    (p : ProbOracleComp (netSpec Q R) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True)
        (Sum.elim (fun (_ : Fin n × In) => False) (fun (_ : Q) => True)))
      (liftNet (n := n) (In := In) (Out := Out) p) := by
  induction p using OracleComp.induction with
  | pure a =>
    rw [liftNet, Machine.liftRightProgram_pure]
    exact OracleComp.QueriesSatisfy.pure _
  | query_bind q _ ih =>
    simp only [liftNet, Machine.liftRightProgram, PFunctor.FreeM.bind_eq_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query] at *
    rcases q with k | q <;>
      exact OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial)) ih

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
    let mkF b : IdealFunctionality 2 In Out OTBackdoor OTBackdoorReply :=
      { State := OTState M, init := (fot M).init, onInput := fun i x s => pure (onIn b i x s),
        onBackdoor := (fot M).onBackdoor }
    exec (mkF false).toProtocol A C Z κ z = exec (mkF true).toProtocol A C Z κ z := by
  intro mkF
  rw [exec_eq_exec_dummy (mkF false).toProtocol, exec_eq_exec_dummy (mkF true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, mkF, fot,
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
    (mkF b).corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x s
  have hr b q' s :=
    (mkF b).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl)
      (fot_onBackdoor_eq_pure (M := M)) q' s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · exact step (hl false i x s₀) (hl true i x s₁) ⟨
        by simp only [hi, ↓reduceIte],
        by
          simp only [hi, ↓reduceIte]
          exact hrel⟩
    · have hi' := hin hrel i x
      exact step (hl false i x s₀) (hl true i x s₁) ⟨
        by simp only [hi, ↓reduceIte, hi'.1],
        by
          simp only [hi, ↓reduceIte]
          exact hi'.2⟩
  · by_cases hi : i ∈ C
    · have hi' := hin hrel i x
      exact step (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁) ⟨
        by
          dsimp only [routedPure, routeNet]
          simp only [hi, ↓reduceIte]
          exact congrArg Sum.inl hi'.1,
        by
          dsimp only [routedPure, routeNet]
          simp only [hi, ↓reduceIte]
          exact hi'.2⟩
    · exact step (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁) ⟨
        by
          dsimp only [routedPure, routeNet]
          simp only [hi, ↓reduceIte]
          rfl,
        by
          dsimp only [routedPure, routeNet]
          simp only [hi, ↓reduceIte]
          exact hrel⟩
  · have hb := hbk hrel q
    exact step (hr false (.inr q) s₀) (hr true (.inr q) s₁) ⟨
      by
        dsimp only [routedPure, routeNet]
        exact congrArg Sum.inr hb.1,
      by
        dsimp only [routedPure, routeNet]
        exact hb.2⟩

private theorem eval_exec_dummy_party_backdoor {In Out BackR : Type}
    (F : IdealFunctionality 2 In Out OTBackdoor BackR) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    {i : Fin 2} (hi : i ∉ C) (x : In)
    {onIn : Fin 2 → In → F.State → Option Out × F.State}
    {onBack : OTBackdoor → F.State → BackR × F.State}
    (hIn : ∀ j y s, (F.onInput j y).run s = pure (onIn j y s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (s₀ : F.State) (hinit : F.init κ C = pure s₀) (post : RoutedNetR Out BackR → Bool)
    (Z : Environment 2 In Out (RoutedNetQ 2 In OTBackdoor) (RoutedNetR Out BackR))
    (hZ : Z = (fun _ _ => do
      let _ ← queryParty i x
      let r ← queryAdv (.inr .query)
      return post r)) :
    (exec F.toProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
      PMF.pure (post (.inr (onBack .query (onIn i x s₀).2).1)) := by
  rw [hZ, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [corruptRouter, IdealFunctionality.toProtocol]
  rw [hinit, ProbComp.eval_pure, PMF.pure_bind]
  erw [closeEval_runFrom_query_of_pure _ (F.corruptRouter_handle_inl_run_pure κ C hIn i x s₀)]
  simp only [hi, ↓reduceIte]
  erw [closeEval_runFrom_query_of_pure _
    (F.corruptRouter_handle_inr_run_pure κ C hIn hBack (.inr .query) (onIn i x s₀).2)]
  simp only [routedPure_inr]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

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

/-- Party-port transition of `fotSenderChallenge M c₀ b`: `sendPair msgs₀ msgs₁` forwards `msgs₀`
or `msgs₁` when `s.senderMsgs.isNone` and `msgs₀.select c₀ = msgs₁.select c₀`; `choose c` accepts
only `c = c₀` so corrupted receivers cannot uncover the unselected branch. -/
@[expose] def OTState.senderChallengeInput {M : Type} [DecidableEq M] (c₀ b : Bool)
    (i : Fin 2) (x : OTSenderChallengeInput M) (s : OTState M) : Option (OTOutput M) × OTState M :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | .sendPair msgs₀ msgs₁ =>
      if s.senderMsgs.isNone && decide (msgs₀.select c₀ = msgs₁.select c₀) then
        (none, { s with senderMsgs := some (if b then msgs₁ else msgs₀) })
      else (none, s)
    | .choose _ | .query => (none, s)
  else
    match x with
    | .choose c =>
      if s.receiverChoice.isNone && (c == c₀) then
        (none, { s with receiverChoice := some c₀ })
      else (none, s)
    | .query => (s.receiverOutput, s)
    | .send _ | .sendPair _ _ => (none, s)

/-- Left-or-right sender-privacy challenge functionality around `fot M` for choice bit `c₀`. -/
@[expose] def fotSenderChallenge (M : Type) [DecidableEq M] (c₀ b : Bool) :
    IdealFunctionality 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply where
  State := OTState M
  init := (fot M).init
  onInput i x s := pure (OTState.senderChallengeInput c₀ b i x s)
  onBackdoor := (fot M).onBackdoor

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
    (OTState.senderChallengeInput c₀ false i x s₀).1 =
      (OTState.senderChallengeInput c₀ true i x s₁).1 ∧
    OTSenderRel c₀ (OTState.senderChallengeInput c₀ false i x s₀).2
      (OTState.senderChallengeInput c₀ true i x s₁).2 := by
  rcases h with ⟨hm, hc, hall, hd, ha⟩
  dsimp only [OTSenderRel]
  by_cases hi : i = 0
  · cases x with
    | send msgs =>
      dsimp only [OTState.senderChallengeInput]
      simp only [hi, ↓reduceIte]
      rcases h0 : s₀.senderMsgs with _ | m₀ <;> rcases h1 : s₁.senderMsgs with _ | m₁
      · simp only [Option.isNone_none, ↓reduceIte]
        exact ⟨True.intro, True.intro, hc, hall, hd, ha⟩
      · simp [h0, h1] at hm
      · simp [h0, h1] at hm
      · rw [h0, h1] at hm
        simp only [h0, h1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, hm, hc, hall, hd, ha⟩
    | sendPair msgs₀ msgs₁ =>
      dsimp only [OTState.senderChallengeInput]
      simp only [hi, ↓reduceIte]
      rcases h0 : s₀.senderMsgs with _ | m₀ <;> rcases h1 : s₁.senderMsgs with _ | m₁
      · simp only [Option.isNone_none, Bool.true_and, decide_eq_true_eq]
        by_cases heq : msgs₀.select c₀ = msgs₁.select c₀
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨True.intro, True.intro, hc, hall, hd, ha⟩
        · simp only [heq, ↓reduceIte, h0, h1]
          exact ⟨True.intro, True.intro, hc, hall, hd, ha⟩
      · simp [h0, h1] at hm
      · simp [h0, h1] at hm
      · rw [h0, h1] at hm
        simp only [h0, h1, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, hm, hc, hall, hd, ha⟩
    | choose _ | query =>
      simpa [OTState.senderChallengeInput, hi] using ⟨hm, hc, hall, hd, ha⟩
  · cases x with
    | choose c =>
      dsimp only [OTState.senderChallengeInput]
      simp only [hi, ↓reduceIte]
      rcases hc0 : s₀.receiverChoice with _ | b'
      · have hc1 : s₁.receiverChoice = none := hc.symm.trans hc0
        simp only [hc1, Option.isNone_none, Bool.true_and]
        cases (c == c₀)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨True.intro, hm, hc, hall, hd, ha⟩
        · simp only [↓reduceIte]
          exact ⟨True.intro, hm, True.intro, by simp, hd, ha⟩
      · have hc1 : s₁.receiverChoice = some b' := hc.symm.trans hc0
        simp only [hc0, hc1, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, hm, True.intro, hc0 ▸ hall, hd, ha⟩
    | query =>
      have hout := OTSenderRel.query_output ⟨hm, hc, hall, hd, ha⟩
      simpa [OTState.senderChallengeInput, hi, hout] using ⟨hm, hc, hall, hd, ha⟩
    | send _ | sendPair _ _ =>
      simpa [OTState.senderChallengeInput, hi] using ⟨hm, hc, hall, hd, ha⟩

private theorem OTSenderRel.backdoor {M : Type} {c₀ : Bool}
    {s₀ s₁ : OTState M} (h : OTSenderRel c₀ s₀ s₁) (q : OTBackdoor) :
    (fotOnBackdoorPure q s₀).1 = (fotOnBackdoorPure q s₁).1 ∧
    OTSenderRel c₀ (fotOnBackdoorPure q s₀).2 (fotOnBackdoorPure q s₁).2 := by
  rcases h with ⟨hm, hc, hall, hd, ha⟩
  dsimp only [OTSenderRel]
  have hsome : s₀.senderMsgs.isSome = s₁.senderMsgs.isSome := by
    rcases h0 : s₀.senderMsgs with _ | _ <;> rcases h1 : s₁.senderMsgs with _ | _ <;>
      simp [h0, h1] at hm ⊢
  cases q with
  | query =>
    exact ⟨by simp [fotOnBackdoorPure, OTState.status, hsome, hc, hd, ha], hm, hc, hall, hd, ha⟩
  | deliver =>
    have hcond : (s₀.senderMsgs.isSome && s₀.receiverChoice.isSome && !s₀.aborted) =
        (s₁.senderMsgs.isSome && s₁.receiverChoice.isSome && !s₁.aborted) := by
      simp [hsome, hc, ha]
    dsimp only [fotOnBackdoorPure]
    rw [hcond]
    split_ifs
    · exact ⟨rfl, hm, hc, hall, rfl, ha⟩
    · exact ⟨rfl, hm, hc, hall, hd, ha⟩
  | abort =>
    dsimp only [fotOnBackdoorPure]
    rw [← hd]
    split_ifs
    · exact ⟨rfl, hm, hc, hall, rfl, rfl⟩
    · exact ⟨rfl, hm, hc, hall, hd, ha⟩

/-- **Unconditional sender privacy (`exec` equality):** for every adversary `A`, environment `Z`,
static corruption set `C : Finset (Fin 2)` (including `C = {1}`), `κ`, and `z`, the two worlds of
`fotSenderChallenge M c₀` produce identical execution distributions. -/
theorem exec_fotSenderChallenge_eq {M : Type} [DecidableEq M] (c₀ : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTSenderChallengeInput M) (OTOutput M) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fotSenderChallenge M c₀ false).toProtocol A C Z κ z =
      exec (fotSenderChallenge M c₀ true).toProtocol A C Z κ z :=
  exec_fot_challenge_eq (OTState.senderChallengeInput c₀) (OTSenderRel c₀)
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

/-! ### Sender-privacy sharpness (`fotSenderLeakyChallenge`, `otSenderLeakAttack`) -/

/-- Leaky backdoor reply exposing `OTState.senderMsgs` alongside `OTStatus`. -/
structure OTSenderLeakReply (M : Type) : Type where
  /-- Standard public status flags. -/
  status : OTStatus
  /-- Leaked sender message pair, if submitted. -/
  senderMsgs : Option (OTMessages M)
  deriving DecidableEq, Repr

private def fotLeakyBackdoorPure {M L R : Type} (mk : OTStatus → Option L → R)
    (leak : OTState M → Option L) (q : OTBackdoor) (s : OTState M) : R × OTState M :=
  match q with
  | .query => (mk s.status (leak s), s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (mk s.status none, { s with delivered := true })
    else (mk s.status none, s)
  | .abort =>
    if !s.delivered then (mk s.status none, { s with aborted := true })
    else (mk s.status none, s)

private theorem fotLeakyBackdoor_eq_pure {M L R : Type} (mk : OTStatus → Option L → R)
    (leak : OTState M → Option L) (q : OTBackdoor) (s : OTState M) :
    (match q with
      | .query => (pure (mk s.status (leak s), s) : ProbComp (R × OTState M))
      | .deliver =>
        if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
          pure (mk s.status none, { s with delivered := true })
        else pure (mk s.status none, s)
      | .abort =>
        if !s.delivered then pure (mk s.status none, { s with aborted := true })
        else pure (mk s.status none, s)) =
      pure (fotLeakyBackdoorPure mk leak q s) := by
  dsimp only [fotLeakyBackdoorPure]
  cases q <;> simp [apply_ite pure]

/-- Broken variant of `fotSenderChallenge` whose `.query` backdoor leaks `s.senderMsgs`. -/
@[expose] def fotSenderLeakyChallenge (M : Type) [DecidableEq M] (c₀ b : Bool) :
    IdealFunctionality 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor
      (OTSenderLeakReply M) where
  State := OTState M
  init := (fot M).init
  onInput := (fotSenderChallenge M c₀ b).onInput
  onBackdoor q s :=
    match q with
    | .query => pure (⟨s.status, s.senderMsgs⟩, s)
    | .deliver =>
      if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
        pure (⟨s.status, none⟩, { s with delivered := true })
      else pure (⟨s.status, none⟩, s)
    | .abort =>
      if !s.delivered then pure (⟨s.status, none⟩, { s with aborted := true })
      else pure (⟨s.status, none⟩, s)

/-- Explicit `2`-query distinguisher against `fotSenderLeakyChallenge Bool c₀`: sender `0` submits
the challenge pair `(⟨false, false⟩, ⟨c₀, !c₀⟩)` agreeing at `c₀` and differing at `!c₀`, and
the adversary reads `senderMsgs` on backdoor `.query`. -/
@[expose] def otSenderLeakAttack (c₀ : Bool) :
    Environment 2 (OTSenderChallengeInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTSenderChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) (OTSenderLeakReply Bool)) := fun _ _ => do
  let _ ← queryParty 0 (.sendPair ⟨false, false⟩ ⟨c₀, !c₀⟩)
  let r ← queryAdv (.inr .query)
  return match r with
    | .inr rep => decide (rep.senderMsgs = some ⟨false, false⟩)
    | _ => false

/-- `otSenderLeakAttack c₀` makes at most `2` oracle queries. -/
theorem otSenderLeakAttack_isQueryBounded (c₀ : Bool) (κ : ℕ) (z : List Bool) :
    (otSenderLeakAttack c₀ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Exact evaluation of `otSenderLeakAttack c₀` against `fotSenderLeakyChallenge Bool c₀ b` for
any `C` with `0 ∉ C`: outputs `!b` with probability `1`. -/
theorem eval_exec_otSenderLeakAttack_fotSenderLeaky (c₀ b : Bool) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fotSenderLeakyChallenge Bool c₀ b).toProtocol (dummyAdversary 2 _ _) C
      (otSenderLeakAttack c₀) κ z).eval = PMF.pure (!b) := by
  have hbk : ∀ q s, ((fotSenderLeakyChallenge Bool c₀ b).onBackdoor q).run s =
      pure (fotLeakyBackdoorPure OTSenderLeakReply.mk (·.senderMsgs) q s) := fun q s => by
    dsimp only [fotSenderLeakyChallenge, StateT.run]
    exact fotLeakyBackdoor_eq_pure OTSenderLeakReply.mk (·.senderMsgs) q s
  have hsel : (⟨false, false⟩ : OTMessages Bool).select c₀ =
      (⟨c₀, !c₀⟩ : OTMessages Bool).select c₀ := by cases c₀ <;> rfl
  refine (eval_exec_dummy_party_backdoor (fotSenderLeakyChallenge Bool c₀ b) C κ z h0
    (.sendPair ⟨false, false⟩ ⟨c₀, !c₀⟩) (fun _ _ _ => rfl) hbk {} rfl
    (fun r => match r with | .inr rep => decide (rep.senderMsgs = some ⟨false, false⟩) | _ => false)
    (otSenderLeakAttack c₀) rfl).trans ?_
  cases b <;> cases c₀ <;> simp [fotLeakyBackdoorPure, OTState.senderChallengeInput, hsel]

/-- Against `fotSenderLeakyChallenge`, `otSenderLeakAttack c₀` achieves distinguishing advantage `1`
for every `c₀`, `κ`, `z`, and `C` with `0 ∉ C` (including `C = {1}`). -/
theorem advantage_otSenderLeakAttack_fotSenderLeaky (c₀ : Bool) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (fotSenderLeakyChallenge Bool c₀ false).toProtocol
      (fotSenderLeakyChallenge Bool c₀ true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C (otSenderLeakAttack c₀) κ z = 1 := by
  rw [advantage, eval_exec_otSenderLeakAttack_fotSenderLeaky c₀ false h0,
    eval_exec_otSenderLeakAttack_fotSenderLeaky c₀ true h0]
  simp [Game.advantage, Game.succProbability]

/-! ### Receiver privacy (`fotReceiverChallenge`) and sharpness (`fotReceiverLeakyChallenge`) -/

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

/-- Party-port transition of `fotReceiverChallenge M b`: forwards `choosePair c₀ c₁` to `c₀` or
`c₁` when `s.receiverChoice.isNone`, and masks delivered messages on `query` to `.delivered ()`
while preserving `.aborted` vs `.delivered ()` vs `none`. -/
@[expose] def OTState.receiverChallengeInput {M : Type} (b : Bool)
    (i : Fin 2) (x : OTReceiverChallengeInput M) (s : OTState M) :
    Option (OTOutput PUnit) × OTState M :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else
    match x with
    | .choose c =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some c }) else (none, s)
    | .choosePair c₀ c₁ =>
      if s.receiverChoice.isNone then
        (none, { s with receiverChoice := some (if b then c₁ else c₀) })
      else (none, s)
    | .query =>
      (s.receiverOutput.map fun | .delivered _ => .delivered PUnit.unit | .aborted => .aborted, s)
    | .send _ => (none, s)

/-- Left-or-right receiver-privacy challenge functionality around `fot M`. -/
@[expose] def fotReceiverChallenge (M : Type) (b : Bool) :
    IdealFunctionality 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor OTBackdoorReply
    where
  State := OTState M
  init := (fot M).init
  onInput i x s := pure (OTState.receiverChallengeInput b i x s)
  onBackdoor := (fot M).onBackdoor

private def OTReceiverRel {M : Type} (s₀ s₁ : OTState M) : Prop :=
  s₀.senderMsgs = s₁.senderMsgs ∧
    s₀.receiverChoice.isSome = s₁.receiverChoice.isSome ∧
    s₀.delivered = s₁.delivered ∧
    s₀.aborted = s₁.aborted

private theorem OTReceiverRel.input {M : Type} {s₀ s₁ : OTState M} (h : OTReceiverRel s₀ s₁)
    (i : Fin 2) (x : OTReceiverChallengeInput M) :
    (OTState.receiverChallengeInput false i x s₀).1 =
      (OTState.receiverChallengeInput true i x s₁).1 ∧
    OTReceiverRel (OTState.receiverChallengeInput false i x s₀).2
      (OTState.receiverChallengeInput true i x s₁).2 := by
  rcases h with ⟨hs, hc, hd, ha⟩
  dsimp only [OTReceiverRel]
  by_cases hi : i = 0
  · cases x with
    | send msgs =>
      by_cases hn : s₀.senderMsgs.isNone <;>
        simp [OTState.receiverChallengeInput, hi, ← hs, hn, hc, hd, ha]
    | choose _ | choosePair _ _ | query =>
      simpa [OTState.receiverChallengeInput, hi] using ⟨hs, hc, hd, ha⟩
  · cases x with
    | choose c =>
      rcases h0 : s₀.receiverChoice with _ | _ <;> rcases h1 : s₁.receiverChoice with _ | _ <;>
        simp_all [OTState.receiverChallengeInput]
    | choosePair c₀ c₁ =>
      rcases h0 : s₀.receiverChoice with _ | _ <;> rcases h1 : s₁.receiverChoice with _ | _ <;>
        simp_all [OTState.receiverChallengeInput]
    | query =>
      have hout :
          (s₀.receiverOutput.map fun
            | OTOutput.delivered _ => OTOutput.delivered PUnit.unit
            | OTOutput.aborted => OTOutput.aborted) =
            (s₁.receiverOutput.map fun
              | OTOutput.delivered _ => OTOutput.delivered PUnit.unit
              | OTOutput.aborted => OTOutput.aborted) := by
        simp only [OTState.receiverOutput, ha, hd, ← hs]
        rcases h0 : s₀.receiverChoice with _ | _ <;> rcases h1 : s₁.receiverChoice with _ | _
        · rfl
        · exact absurd hc (by simp only [h0, h1, Option.isSome_none, Option.isSome_some]; decide)
        · exact absurd hc (by simp only [h0, h1, Option.isSome_none, Option.isSome_some]; decide)
        · cases s₀.senderMsgs <;> split_ifs <;> rfl
      simpa [OTState.receiverChallengeInput, hi, hout] using ⟨hs, hc, hd, ha⟩
    | send _ =>
      simpa [OTState.receiverChallengeInput, hi] using ⟨hs, hc, hd, ha⟩

private theorem OTReceiverRel.backdoor {M : Type} {s₀ s₁ : OTState M} (h : OTReceiverRel s₀ s₁)
    (q : OTBackdoor) :
    (fotOnBackdoorPure q s₀).1 = (fotOnBackdoorPure q s₁).1 ∧
    OTReceiverRel (fotOnBackdoorPure q s₀).2 (fotOnBackdoorPure q s₁).2 := by
  rcases h with ⟨hs, hc, hd, ha⟩
  dsimp only [OTReceiverRel]
  cases q with
  | query =>
    exact ⟨by simp [fotOnBackdoorPure, OTState.status, hs, hc, hd, ha], hs, hc, hd, ha⟩
  | deliver =>
    have hcond : (s₀.senderMsgs.isSome && s₀.receiverChoice.isSome && !s₀.aborted) =
        (s₁.senderMsgs.isSome && s₁.receiverChoice.isSome && !s₁.aborted) := by
      simp [hs, hc, ha]
    dsimp only [fotOnBackdoorPure]
    rw [hcond]
    split_ifs
    · exact ⟨rfl, hs, hc, rfl, ha⟩
    · exact ⟨rfl, hs, hc, hd, ha⟩
  | abort =>
    dsimp only [fotOnBackdoorPure]
    rw [← hd]
    split_ifs
    · exact ⟨rfl, hs, hc, rfl, rfl⟩
    · exact ⟨rfl, hs, hc, hd, ha⟩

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
      exec (fotReceiverChallenge M true).toProtocol A C Z κ z :=
  exec_fot_challenge_eq OTState.receiverChallengeInput OTReceiverRel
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

/-- Leaky backdoor reply exposing `OTState.receiverChoice` alongside `OTStatus`. -/
structure OTChoiceLeakReply : Type where
  /-- Standard public status flags. -/
  status : OTStatus
  /-- Leaked receiver choice bit, if submitted. -/
  receiverChoice : Option Bool
  deriving DecidableEq, Repr

/-- Broken variant of `fotReceiverChallenge` whose `.query` backdoor leaks `s.receiverChoice`. -/
@[expose] def fotReceiverLeakyChallenge (M : Type) (b : Bool) :
    IdealFunctionality 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor
      OTChoiceLeakReply where
  State := OTState M
  init := (fot M).init
  onInput := (fotReceiverChallenge M b).onInput
  onBackdoor q s :=
    match q with
    | .query => pure (⟨s.status, s.receiverChoice⟩, s)
    | .deliver =>
      if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
        pure (⟨s.status, none⟩, { s with delivered := true })
      else pure (⟨s.status, none⟩, s)
    | .abort =>
      if !s.delivered then pure (⟨s.status, none⟩, { s with aborted := true })
      else pure (⟨s.status, none⟩, s)

/-- Explicit `2`-query distinguisher against `fotReceiverLeakyChallenge M`: receiver `1` submits
`choosePair false true`, and the adversary reads `receiverChoice` on backdoor `.query`. -/
@[expose] def otChoiceLeakAttack (M : Type) :
    Environment 2 (OTReceiverChallengeInput M) (OTOutput PUnit)
      (RoutedNetQ 2 (OTReceiverChallengeInput M) OTBackdoor)
      (RoutedNetR (OTOutput PUnit) OTChoiceLeakReply) := fun _ _ => do
  let _ ← queryParty 1 (.choosePair false true)
  let r ← queryAdv (.inr .query)
  return match r with
    | .inr rep => decide (rep.receiverChoice = some false)
    | _ => false

/-- `otChoiceLeakAttack M` makes at most `2` oracle queries. -/
theorem otChoiceLeakAttack_isQueryBounded (M : Type) (κ : ℕ) (z : List Bool) :
    (otChoiceLeakAttack M κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Exact evaluation of `otChoiceLeakAttack M` against `fotReceiverLeakyChallenge M b` for any
`C` with `1 ∉ C`: outputs `!b` with probability `1`. -/
theorem eval_exec_otChoiceLeakAttack_fotReceiverLeaky (M : Type) (b : Bool) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fotReceiverLeakyChallenge M b).toProtocol (dummyAdversary 2 _ _) C
      (otChoiceLeakAttack M) κ z).eval = PMF.pure (!b) := by
  have hbk : ∀ q s, ((fotReceiverLeakyChallenge M b).onBackdoor q).run s =
      pure (fotLeakyBackdoorPure OTChoiceLeakReply.mk (·.receiverChoice) q s) := fun q s => by
    dsimp only [fotReceiverLeakyChallenge, StateT.run]
    exact fotLeakyBackdoor_eq_pure OTChoiceLeakReply.mk (·.receiverChoice) q s
  refine (eval_exec_dummy_party_backdoor (fotReceiverLeakyChallenge M b) C κ z h1
    (.choosePair false true) (fun _ _ _ => rfl) hbk {} rfl
    (fun r => match r with | .inr rep => decide (rep.receiverChoice = some false) | _ => false)
    (otChoiceLeakAttack M) rfl).trans ?_
  cases b <;> simp [fotLeakyBackdoorPure, OTState.receiverChallengeInput]

/-- Against `fotReceiverLeakyChallenge`, `otChoiceLeakAttack M` achieves distinguishing advantage
`1` for every `M`, `κ`, `z`, and `C` with `1 ∉ C` (including `C = {0}`). -/
theorem advantage_otChoiceLeakAttack_fotReceiverLeaky (M : Type) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (fotReceiverLeakyChallenge M false).toProtocol
      (fotReceiverLeakyChallenge M true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C (otChoiceLeakAttack M) κ z = 1 := by
  rw [advantage, eval_exec_otChoiceLeakAttack_fotReceiverLeaky M false h1,
    eval_exec_otChoiceLeakAttack_fotReceiverLeaky M true h1]
  simp [Game.advantage, Game.succProbability]

/-! ### Reachable state invariants and adaptive delivery soundness for `fot` -/

/-- Reachable state consistency invariant of `fot`: `delivered` and `aborted` never both hold,
and `delivered = true` implies both inputs have been submitted. -/
structure OTValidState {M : Type} (s : OTState M) : Prop where
  /-- Delivery and abort are mutually exclusive. -/
  not_both : ¬ (s.delivered = true ∧ s.aborted = true)
  /-- Delivery requires sender messages. -/
  delivered_sender : s.delivered = true → s.senderMsgs.isSome = true
  /-- Delivery requires receiver choice. -/
  delivered_receiver : s.delivered = true → s.receiverChoice.isSome = true

private theorem fot_single_step_validState {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput M) ⊕ OTBackdoor) (s : OTState M)
    (r : protocolSpec 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply q × OTState M)
    (hr : r ∈ (Machine.closeEval (((fot M).toProtocol κ C).handle q |>.run s)).support) :
    OTValidState s → OTValidState r.2 := by
  intro hs
  rcases q with ⟨i, x⟩ | bq
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (((fot M).onInput i x).run s))).support
      at hr
    erw [fot_onInput_eq_pure, ProbOracleComp.sample_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    cases hr
    rcases hs with ⟨hnb, hds, hdr⟩
    by_cases hi : i = 0 <;> cases x <;> simp only [fotOnInputPure, hi, ↓reduceIte] <;>
      (try split_ifs) <;> try exact ⟨hnb, hds, hdr⟩
    · exact ⟨hnb, fun _ => rfl, hdr⟩
    · exact ⟨hnb, hds, fun _ => rfl⟩
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (((fot M).onBackdoor bq).run s))).support
      at hr
    erw [fot_onBackdoor_eq_pure, ProbOracleComp.sample_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    cases hr
    rcases hs with ⟨hnb, hds, hdr⟩
    cases bq <;> simp only [fotOnBackdoorPure] <;> (try split_ifs with hg)
    · exact ⟨hnb, hds, hdr⟩
    · refine ⟨fun ⟨_, ha⟩ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp_all
    · exact ⟨hnb, hds, hdr⟩
    · refine ⟨fun ⟨hd, _⟩ => ?_, fun hd => ?_, fun hd => ?_⟩ <;> simp_all
    · exact ⟨hnb, hds, hdr⟩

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
  have hvalid0 : OTValidState st₀.2 := by
    rw [hP0]
    exact ⟨fun ⟨h, _⟩ => Bool.false_ne_true h, fun h => absurd h Bool.false_ne_true,
      fun h => absurd h Bool.false_ne_true⟩
  exact execMachine_invariant_of_mem_support_runFrom (fot M).toProtocol A κ C
    (fun s s' => OTValidState s → OTValidState s')
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (fot_single_step_validState κ C) prog st₀ hx
    hvalid0

private theorem fot_single_step_monotone {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput M) ⊕ OTBackdoor) (s : OTState M)
    (r : protocolSpec 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply q × OTState M)
    (hr : r ∈ (Machine.closeEval (((fot M).toProtocol κ C).handle q |>.run s)).support) :
    OTState.Monotone s r.2 := by
  rcases q with ⟨i, x⟩ | bq
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (((fot M).onInput i x).run s))).support
      at hr
    erw [fot_onInput_eq_pure, ProbOracleComp.sample_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    cases hr
    by_cases hi : i = 0 <;> cases x <;> dsimp only [fotOnInputPure] <;>
      simp only [hi, ↓reduceIte] <;> (try split_ifs with h) <;> try exact OTState.Monotone.refl s
    · exact ⟨(fun _ hm => by rw [hm] at h; cases h), (fun _ hm => hm), id, id⟩
    · exact ⟨(fun _ hm => hm), (fun _ hc => by rw [hc] at h; cases h), id, id⟩
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (((fot M).onBackdoor bq).run s))).support
      at hr
    erw [fot_onBackdoor_eq_pure, ProbOracleComp.sample_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    cases hr
    cases bq <;> dsimp only [fotOnBackdoorPure] <;> (try split_ifs) <;>
      try exact OTState.Monotone.refl s
    · exact ⟨fun _ hm => hm, fun _ hc => hc, fun _ => rfl, id⟩
    · exact ⟨fun _ hm => hm, fun _ hc => hc, id, fun _ => rfl⟩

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
    OTState.Monotone st₀.2 st₁.2 :=
  execMachine_invariant_of_mem_support_runFrom (fot M).toProtocol A κ C
    OTState.Monotone OTState.Monotone.refl (fun hab hbc => hab.trans hbc)
    (fot_single_step_monotone κ C) prog st₀ hx

/-- Multi-stage adversary for the UC 1-out-of-2 OT delivery-soundness experiment, interacting
solely on the adversary/network port `netSpec AdvQ AdvR`. -/
structure OTDeliveryAdv (M AdvQ AdvR : Type) : Type where
  /-- Stage 1: adaptively choose sender `0`'s message pair `(m₀, m₁)`. -/
  chooseMsgs : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) (OTMessages M)
  /-- Stage 2: adaptively choose receiver `1`'s choice bit `b`. -/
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
  let M' := execMachine (fot M).toProtocol A κ C
  refine Machine.mem_support_closeEval_runFrom_invariant M'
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
    rcases q' with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
    · exact False.elim hq'
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at hr'
        erw [StateT.run_map, Machine.mem_support_closeEval_map] at hr'
        rcases hr' with ⟨r'', hr'', rfl⟩
        change r'' ∈
            (Machine.closeEval (ProbOracleComp.sample (((fot M).onInput i x).run s'))).support
          at hr''
        erw [fot_onInput_eq_pure, ProbOracleComp.sample_pure,
          Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr''
        cases hr''
        exact hin i hi x s'
      · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hr'
        erw [StateT.run_pure, Machine.mem_support_closeEval_pure] at hr'
        cases hr'
        exact fun h => h
    · rw [corruptRouter_handle_inr_inr] at hr'
      erw [StateT.run_map, Machine.mem_support_closeEval_map] at hr'
      rcases hr' with ⟨r'', hr'', rfl⟩
      change r'' ∈
          (Machine.closeEval (ProbOracleComp.sample (((fot M).onBackdoor bq).run s'))).support
        at hr''
      erw [fot_onBackdoor_eq_pure, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr''
      cases hr''
      exact hbk bq s'

private theorem runFrom_queryParty_fot {M AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : OTInput M)
    (st : (execMachine (fot M).toProtocol A κ C).State) :
    ((execMachine (fot M).toProtocol A κ C).runFrom (queryParty i x) st) =
      pure ((fotOnInputPure i x st.2).1, (st.1, (fotOnInputPure i x st.2).2)) := by
  change (execMachine (fot M).toProtocol A κ C).runFrom (ProbOracleComp.query (.inl (i, x))) st = _
  rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ A κ C hi]
  change (fun p => (p.1, st.1, p.2)) <$>
      ProbOracleComp.sample (((fot M).onInput i x).run st.2) = _
  erw [fot_onInput_eq_pure, ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem execMachine_fot_liftNet_receiverChoice {M AdvQ AdvR α : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (p : ProbOracleComp (netSpec AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fot M).toProtocol A κ C).State} {a : α}
    (hinit : st₀.2.receiverChoice = none)
    (hx : (a, st₁) ∈
      (Machine.closeEval
        ((execMachine (fot M).toProtocol A κ C).runFrom (liftNet p) st₀)).support) :
    st₁.2.receiverChoice = none := by
  refine execMachine_fot_liftNet_preserve A κ C (·.receiverChoice = none) ?_ ?_ p hinit hx
  · intro i hi x s hc
    have hi0 : i = 0 := by
      have hne : i ≠ 1 := fun h => h1 (h ▸ hi)
      omega
    cases x <;> dsimp only [fotOnInputPure] <;> simp only [hi0, ↓reduceIte] <;>
      (try split_ifs) <;> exact hc
  · intro q s hc
    cases q <;> dsimp only [fotOnBackdoorPure] <;> (try split_ifs) <;> exact hc

private theorem otDeliveryProgram_support_false {M AdvQ AdvR : Type} [DecidableEq M]
    (A : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (adv : OTDeliveryAdv M AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (otDeliveryGame (fot M).toProtocol A C z adv κ).support) :
    b = false := by
  change b ∈ (Machine.closeEval ((execMachine _ A κ C).link _)).support at hb
  erw [Machine.link, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hmap⟩
  rw [Machine.closeEval_map, PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨⟨b', stFin⟩, hprog, rfl⟩
  erw [Machine.closeEval_sample] at hst₀
  have hP0 := (mem_support_execMachine_init hst₀).2
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP0
  simp only [otDeliveryProgram, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨msgs, st₁⟩, hcm, ⟨_, st₂⟩, hsend, ⟨bit, st₃⟩, hcb,
    ⟨_, st₄⟩, hch, ⟨_, st₅⟩, hdel, ⟨out, st₆⟩, hpoll, hret⟩
  have hS1 : st₁.2.senderMsgs = none :=
    execMachine_fot_liftNet_preserve A κ C (·.senderMsgs = none)
      (fun i hi x s hs => by
        have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
        cases x <;> dsimp only [fotOnInputPure] <;> simp only [hne, ↓reduceIte] <;>
          (try split_ifs) <;> exact hs)
      (fun q s hs => by cases q <;> dsimp only [fotOnBackdoorPure] <;> (try split_ifs) <;> exact hs)
      (adv.chooseMsgs κ z) (by rw [hP0]) hcm
  erw [runFrom_queryParty_fot A κ h0 (.send msgs) st₁, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at hsend
  cases hsend
  have hS2 : (fotOnInputPure 0 (.send msgs) st₁.2).2.senderMsgs = some msgs := by
    simp [fotOnInputPure, hS1]
  have hS3 := (execMachine_fot_monotone A κ C _ _ hcb).senderMsgs_lock msgs hS2
  by_cases h1 : (1 : Fin 2) ∈ C
  · erw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C h1, StateT.run_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hpoll
    cases hpoll
    exact mem_support_closeEval_pure_fst hret
  · have hR1 := execMachine_fot_liftNet_receiverChoice A κ h1 (adv.chooseMsgs κ z) (by rw [hP0]) hcm
    have hR2 : (fotOnInputPure 0 (.send msgs) st₁.2).2.receiverChoice = none := by
      dsimp only [fotOnInputPure]
      split_ifs <;> simp [hR1]
    have hR3 := execMachine_fot_liftNet_receiverChoice A κ h1 (adv.chooseBit κ z) hR2 hcb
    erw [runFrom_queryParty_fot A κ h1 (.choose bit) st₃, Machine.closeEval_pure,
      PMF.mem_support_pure_iff] at hch
    cases hch
    have hS4 : (fotOnInputPure 1 (.choose bit) st₃.2).2.senderMsgs = some msgs := by
      dsimp only [fotOnInputPure]
      split_ifs <;> simp [hS3]
    have hR4 : (fotOnInputPure 1 (.choose bit) st₃.2).2.receiverChoice = some bit := by
      simp [fotOnInputPure, hR3]
    have hS5 := (execMachine_fot_monotone A κ C _ _ hdel).senderMsgs_lock msgs hS4
    have hR5 := (execMachine_fot_monotone A κ C _ _ hdel).receiverChoice_lock bit hR4
    erw [runFrom_queryParty_fot A κ h1 .query st₅, Machine.closeEval_pure,
      PMF.mem_support_pure_iff] at hpoll
    cases hpoll
    dsimp only [fotOnInputPure, OTState.receiverOutput] at hret
    simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hS5, hR5] at hret
    split_ifs at hret <;> try exact mem_support_closeEval_pure_fst hret
    simp only [ne_eq, not_true_eq_false, decide_false] at hret
    exact mem_support_closeEval_pure_fst hret

/-- **Concrete `0`-error adaptive delivery soundness for `fot`:** for every adversary `A`,
static corruption set `C` with honest sender `0 ∉ C` (allowing corrupt receiver `1 ∈ C`),
arbitrary `{Resource : Type*}`, `Within`, and multi-stage adaptive `OTDeliveryAdv`, `otDeliveryGame`
against `fot M` fails with probability `0`. -/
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
