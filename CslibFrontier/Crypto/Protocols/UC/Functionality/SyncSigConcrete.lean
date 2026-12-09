/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete zero-error bounds for the ideal synchronous PKI hybrid `fsyncSig`

This module gives **original library characterizations** (no cited theorem) over `Game.SuccWithin`
and distribution equality for the `n`-party synchronous multi-signer PKI hybrid functionality
`fsyncSig` (`CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig`), instantiated in the
**statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

* **Non-interfering event monitor (`fsyncSigMonitor`, `exec_fsyncSigMonitor_false_eq`).**
  `fsyncSigMonitor n sender rounds M false` instruments `fsyncSig` with ghost flags tracking four
  failure events upon party `readInbox`: delivering a round-invalid chain
  (`SyncSigSecurityEvent.invalidChain`), delivering a chain longer than `C.card` without any
  authentic honest signer (`SyncSigSecurityEvent.missingHonestSigner`), delivering a chain whose
  message `sender` never signed (`SyncSigSecurityEvent.senderForgery`), or violating round bounds,
  same-round inbox stability, or honest-outbox delivery (`SyncSigSecurityEvent.roundInconsistency`).
  Its observable party and backdoor execution is identical to `fsyncSig` for every adversary,
  corruption set, and environment.
* **Concrete `0`-error security bounds (`Game.SuccWithin`).**
  `fsyncSig_validChain_succWithin`, `fsyncSig_honestSigner_succWithin`, and
  `fsyncSig_roundConsistent_succWithin` prove unconditional `0`-error security for every corruption
  set `C : Finset (Fin n)`, and `fsyncSig_unforgeable_succWithin` proves `0`-error unforgeability
  whenever `sender ∉ C` (lifting `SyncSigChain.sender_signed_of_isValid` and
  `SyncSigChain.exists_honest_signer_of_card_le`). All four bounds hold over arbitrary
  `{Resource : Type*}` and `Within` predicates with zero call-budget or `IsPPT` hypotheses.
* **Sharpness (`allowForged = true`, `syncSigForgeAttack`).** Once backdoor `.inject` skips chain
  validity (`fsyncSigMonitor n sender rounds M true`), the four-query environment
  `syncSigForgeAttack` triggers `.invalidChain`, `.senderForgery`, and (for `n ≤ 2`)
  `.missingHonestSigner` with probability `1` (`succProbability_syncSigForgeAttack_allowForged`),
  allowing callers to refute any bound below `1` via `Game.SuccWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigSecurityEvent`, `Cslib.Crypto.Protocols.UC.SyncSigMonitorState`,
  `Cslib.Crypto.Protocols.UC.SyncSigMonitorState.event`,
  `Cslib.Crypto.Protocols.UC.SyncSigMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.SyncSigMonitorState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fsyncSigMonitor`: event-monitored `fsyncSig` wrapper and its
  `allowForged` unsound variant.
* `Cslib.Crypto.Protocols.UC.syncSigEventGame`: concrete game running `execMachine` on
  `fsyncSigMonitor` and reading the selected `SyncSigSecurityEvent` flag.
* `Cslib.Crypto.Protocols.UC.syncSigForgeAttack`: four-query forgery environment against
  `fsyncSigMonitor ... true`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fsyncSigMonitor_false_eq`: `fsyncSigMonitor ... false` has the
  exact same `exec` distribution as `fsyncSig` for every adversary, corruption set, and environment.
* `Cslib.Crypto.Protocols.UC.syncSigEventGame_dummyAdversary`: simplifies `syncSigEventGame` under
  `dummyAdversary` to running the environment directly against `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.syncSigEventGame_eq_pure_false`: every monitored failure event has
  exact distribution `PMF.pure false` against `fsyncSigMonitor ... false` (assuming `sender ∉ C`
  for `.senderForgery`).
* `Cslib.Crypto.Protocols.UC.fsyncSig_validChain_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_honestSigner_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_roundConsistent_succWithin`: unconditional `0`-error concrete
  bounds over arbitrary `C`, `{Resource : Type*}`, and `Within`.
* `Cslib.Crypto.Protocols.UC.fsyncSig_unforgeable_succWithin`: unconditional `0`-error concrete
  unforgeability whenever `sender ∉ C`, over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.syncSigForgeAttack_isQueryBounded` and
  `Cslib.Crypto.Protocols.UC.succProbability_syncSigForgeAttack_allowForged`: four queries and exact
  success probability `1` against `fsyncSigMonitor ... true`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4 (pp. 661–663), synchronous authenticated signature-chain model.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions; the concrete UC characterizations here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Monitored `fsyncSig` functionality and concrete security games -/

/-- Security and consistency failure events monitored on `fsyncSigMonitor`: delivering a chain that
fails `SyncSigChain.isValid` (`invalidChain`), delivering a chain of length `> C.card` lacking an
honest signer (`missingHonestSigner`), delivering a chain whose message `sender` never signed
(`senderForgery`), or violating round bounds, same-round inbox stability, or honest-outbox delivery
(`roundInconsistency`). -/
inductive SyncSigSecurityEvent : Type
  | invalidChain
  | missingHonestSigner
  | senderForgery
  | roundInconsistency
  deriving DecidableEq, Repr

/-- State of `fsyncSigMonitor`: the underlying `SyncSigState` together with observed `readInbox`
snapshots, recorded valid honest outbox batches per round, and sticky failure flags. -/
structure SyncSigMonitorState (n : ℕ) (M : Type) : Type where
  /-- The underlying `fsyncSig` state. -/
  sig : SyncSigState n M
  /-- Previous `(round, party, prev)` responses observed via `readInbox`. -/
  seenInboxes : List (ℕ × Fin n × List (SyncSigChain n M)) := []
  /-- Valid chains submitted by honest parties during each round. -/
  honestSent : ℕ → List (SyncSigChain n M) := fun _ => []
  /-- Whether `readInbox` observed a round-invalid chain. -/
  invalidChain : Bool := false
  /-- Whether `readInbox` observed a chain longer than `C.card` with no honest signer. -/
  missingHonestSigner : Bool := false
  /-- Whether `readInbox` observed a chain whose payload `sender` never signed. -/
  senderForgery : Bool := false
  /-- Whether `readInbox` violated round bounds, inbox stability, or honest-outbox inclusion. -/
  roundInconsistency : Bool := false

/-- Read the Boolean failure flag selected by `ev` from `SyncSigMonitorState`. -/
@[expose] def SyncSigMonitorState.event {n : ℕ} {M : Type} (s : SyncSigMonitorState n M) :
    SyncSigSecurityEvent → Bool
  | .invalidChain => s.invalidChain
  | .missingHonestSigner => s.missingHonestSigner
  | .senderForgery => s.senderForgery
  | .roundInconsistency => s.roundInconsistency

/-- Party-port transition of `fsyncSigMonitor`: outputs match `SyncSigState.onInput`, `readInbox`
checks the four invariants against the current ledger and records `(r, i, prev)`, and `sendRound`
logs newly accepted honest outbox chains for round `s.sig.currentRound`. -/
@[expose] def SyncSigMonitorState.input {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (i : Fin n) (x : SyncSigIn n M)
    (s : SyncSigMonitorState n M) : Option (SyncSigOut n M) × SyncSigMonitorState n M :=
  let step := s.sig.onInput sender rounds i x
  match x with
  | .readInbox =>
    let r := s.sig.currentRound
    let prev := if r = 0 then [] else s.sig.delivered (r - 1) i
    let inv' := s.invalidChain ||
      (0 < r && prev.any fun ch => !ch.isValid sender s.sig.corrupt s.sig.signed (r - 1))
    let miss' := s.missingHonestSigner || (0 < r && prev.any fun ch =>
      decide (s.sig.corrupt.card < ch.signers.length) &&
        !(ch.signers.any fun p => decide (p ∉ s.sig.corrupt) && decide (ch.msg ∈ s.sig.signed p)))
    let forg' := s.senderForgery ||
      (0 < r && prev.any fun ch => !decide (ch.msg ∈ s.sig.signed sender))
    let round' := s.roundInconsistency || !(decide (r ≤ rounds)) ||
      (r == 0 && !prev.isEmpty) ||
      (s.seenInboxes.any fun (r₀, i₀, prev₀) => r₀ == r && i₀ == i && prev₀ != prev) ||
      (0 < r && !(s.honestSent (r - 1)).all fun ch => decide (ch ∈ prev))
    (step.1, { s with
      sig := step.2
      seenInboxes := (r, i, prev) :: s.seenInboxes
      invalidChain := inv'
      missingHonestSigner := miss'
      senderForgery := forg'
      roundInconsistency := round' })
  | .sendRound r _ =>
    let sent' :=
      if i ∉ s.sig.corrupt ∧ r = s.sig.currentRound ∧ s.sig.currentRound < rounds ∧
          s.sig.ready i = false then
        Function.update s.honestSent s.sig.currentRound
          (step.2.outbox i ++ s.honestSent s.sig.currentRound)
      else s.honestSent
    (step.1, { s with sig := step.2, honestSent := sent' })

/-- Backdoor transition of `fsyncSigMonitor`: with `allowForged = false` it delegates directly to
`SyncSigState.onBackdoor`; with `allowForged = true`, `.inject` skips `SyncSigChain.isValid`. -/
@[expose] def SyncSigMonitorState.backdoor {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (allowForged : Bool) (q : SyncSigBackQ n M)
    (s : SyncSigMonitorState n M) : SyncSigBackR n M × SyncSigMonitorState n M :=
  match allowForged, q with
  | true, .inject recipient ch =>
    if s.sig.currentRound < rounds then
      (.injected true, { s with
        sig := { s.sig with
          injected := Function.update s.sig.injected recipient (ch :: s.sig.injected recipient) } })
    else (.injected false, s)
  | _, q =>
    let step := s.sig.onBackdoor sender rounds q
    (step.1, { s with sig := step.2 })

/-- Instrumented version of `fsyncSig`: for `allowForged = false`, all outputs and state
transitions on `sig` match `fsyncSig`; `allowForged = true` drops `SyncSigChain.isValid` in
`.inject` for the sharpness witness. -/
@[expose] def fsyncSigMonitor (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M]
    (allowForged : Bool) :
    IdealFunctionality n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) where
  State := SyncSigMonitorState n M
  init _ C := pure { sig := { corrupt := C } }
  onInput i x s := pure (SyncSigMonitorState.input sender rounds i x s)
  onBackdoor q s := pure (SyncSigMonitorState.backdoor sender rounds allowForged q s)

/-- Concrete security game running `execMachine (fsyncSigMonitor ...).toProtocol A κ C` on
environment `Z` and evaluating the Boolean failure flag `ev`. -/
@[expose] noncomputable def syncSigEventGame {n : ℕ} {M : Type} [DecidableEq M]
    {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ) (allowForged : Bool)
    (ev : SyncSigSecurityEvent)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) : Game :=
  let F := fsyncSigMonitor n sender rounds M allowForged
  ((ProbComp.eval (execMachine F.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => s.event ev)

/-! ### Observational equivalence with `fsyncSig` -/

/-- `fsyncSigMonitor ... false` has the exact same `exec` distribution as `fsyncSig` for every
adversary `A`, corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`.
-/
theorem exec_fsyncSigMonitor_false_eq {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fsyncSigMonitor n sender rounds M false).toProtocol A C Z κ z =
      exec (fsyncSig n sender rounds M).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fsyncSigMonitor n sender rounds M false).toProtocol,
    exec_eq_exec_dummy (fsyncSig n sender rounds M).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fsyncSigMonitor, fsyncSig,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fsyncSigMonitor n sender rounds M false).toProtocol κ C))
    (corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C))
    (fun _ => True) (fun s₀ s₁ => s₀.sig = s₁) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ rfl _ _ (fun a _ _ _ => rfl) fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  subst hrel
  have hlM := (fsyncSigMonitor n sender rounds M false).corruptRouter_handle_inl_run_pure κ C
    (onIn := SyncSigMonitorState.input sender rounds) fun _ _ _ => rfl
  have hlF := (fsyncSig n sender rounds M).corruptRouter_handle_inl_run_pure κ C
    (onIn := SyncSigState.onInput sender rounds) fun _ _ _ => rfl
  have hrM := (fsyncSigMonitor n sender rounds M false).corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigMonitorState.input sender rounds)
    (onBack := SyncSigMonitorState.backdoor sender rounds false)
    (fun _ _ _ => rfl) fun _ _ => rfl
  have hrF := (fsyncSig n sender rounds M).corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigState.onInput sender rounds)
    (onBack := SyncSigState.onBackdoor sender rounds)
    (fun _ _ _ => rfl) fun _ _ => rfl
  have hin : ∀ i x, (SyncSigMonitorState.input sender rounds i x s₀).1 =
        (s₀.sig.onInput sender rounds i x).1 ∧
      (SyncSigMonitorState.input sender rounds i x s₀).2.sig =
        (s₀.sig.onInput sender rounds i x).2 := fun i x => by
    cases x <;> exact ⟨rfl, rfl⟩
  have step : ∀ (m₀ : ProbOracleComp OracleSpec.empty _) (m₁ : ProbOracleComp OracleSpec.empty _)
      (p₀ : _ × SyncSigMonitorState n M) (p₁ : _ × SyncSigState n M),
      m₀ = pure p₀ → m₁ = pure p₁ → p₀.1 = p₁.1 ∧ p₀.2.sig = p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) :=
    by
      rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
      exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | qb
  · refine step _ _ _ _ (hlM i x s₀) (hlF i x s₀.sig) ?_
    by_cases hi : i ∈ C
    · simp [hi]
    · simp [hi, hin i x]
  · refine step _ _ _ _ (hrM (.inl (i, x)) s₀) (hrF (.inl (i, x)) s₀.sig) ?_
    erw [routedPure_inl, routedPure_inl]
    by_cases hi : i ∈ C
    · simp [hi, hin i x]
    · simp [hi]
  · refine step _ _ _ _ (hrM (.inr qb) s₀) (hrF (.inr qb) s₀.sig) ?_
    erw [routedPure_inr, routedPure_inr]
    exact ⟨rfl, rfl⟩

/-! ### Invariant lifting and unconditional zero-error bounds -/

private structure SyncSigMonitorInv {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (checkSender : Bool)
    (s : SyncSigMonitorState n M) : Prop where
  rounds_le : s.sig.currentRound ≤ rounds
  corrupt_sender : checkSender = true → sender ∉ s.sig.corrupt
  ready_false_outbox : ∀ p, s.sig.ready p = false → s.sig.outbox p = []
  delivered_valid : ∀ ⦃r j ch⦄, r < s.sig.currentRound → ch ∈ s.sig.delivered r j →
    ch.isValid sender s.sig.corrupt s.sig.signed r = true
  outbox_valid : ∀ ⦃p ch⦄, p ∉ s.sig.corrupt → ch ∈ s.sig.outbox p →
    ch.isValid sender s.sig.corrupt s.sig.signed s.sig.currentRound = true
  injected_valid : ∀ ⦃j ch⦄, ch ∈ s.sig.injected j →
    ch.isValid sender s.sig.corrupt s.sig.signed s.sig.currentRound = true
  seen_eq : ∀ ⦃r i prev⦄, (r, i, prev) ∈ s.seenInboxes →
    r ≤ s.sig.currentRound ∧ prev = (if r = 0 then [] else s.sig.delivered (r - 1) i)
  honestSent_cur : ∀ ⦃ch⦄, ch ∈ s.honestSent s.sig.currentRound →
    ∃ p ∉ s.sig.corrupt, ch ∈ s.sig.outbox p
  honestSent_deliv : ∀ ⦃r j ch⦄, r < s.sig.currentRound → ch ∈ s.honestSent r →
    ch ∈ s.sig.delivered r j
  honestSent_above : ∀ ⦃r⦄, s.sig.currentRound < r → s.honestSent r = []
  invalid_false : s.invalidChain = false
  missing_false : s.missingHonestSigner = false
  forged_false : checkSender = true → s.senderForgery = false
  round_false : s.roundInconsistency = false

private theorem readInbox_flags_false {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ} {checkSender : Bool} {s : SyncSigMonitorState n M}
    (hs : SyncSigMonitorInv sender rounds checkSender s) (i : Fin n) :
    let r := s.sig.currentRound
    let prev := if r = 0 then [] else s.sig.delivered (r - 1) i
    (s.invalidChain ||
      (0 < r && prev.any fun ch => !ch.isValid sender s.sig.corrupt s.sig.signed (r - 1))) = false ∧
    (s.missingHonestSigner || (0 < r && prev.any fun ch =>
      decide (s.sig.corrupt.card < ch.signers.length) &&
        !(ch.signers.any fun p => decide (p ∉ s.sig.corrupt) &&
          decide (ch.msg ∈ s.sig.signed p)))) = false ∧
    (checkSender = true →
      (s.senderForgery ||
        (0 < r && prev.any fun ch => !decide (ch.msg ∈ s.sig.signed sender))) = false) ∧
    (s.roundInconsistency || !(decide (r ≤ rounds)) || (r == 0 && !prev.isEmpty) ||
      (s.seenInboxes.any fun (r₀, i₀, prev₀) => r₀ == r && i₀ == i && prev₀ != prev) ||
      (0 < r && !(s.honestSent (r - 1)).all fun ch => decide (ch ∈ prev))) = false := by
  intro r prev
  have hdeliv : 0 < r → ∀ ch ∈ prev,
      ch.isValid sender s.sig.corrupt s.sig.signed (r - 1) = true := fun hr ch hmem =>
    hs.delivered_valid (Nat.sub_lt hr Nat.zero_lt_one)
      (by simpa [prev, Nat.pos_iff_ne_zero.mp hr] using hmem)
  have band : ∀ {a : Bool} {p : SyncSigChain n M → Bool}, a = false →
      (0 < r → ∀ ch ∈ prev, p ch = false) → (a || (decide (0 < r) && prev.any p)) = false :=
    fun ha hp => by
      by_cases hr : 0 < r
      · simpa [ha, hr] using hp hr
      · simp [ha, hr]
  refine ⟨band hs.invalid_false fun hr ch hm => by simp [hdeliv hr ch hm],
    band hs.missing_false fun hr ch hm => by
      by_cases hlt : s.sig.corrupt.card < ch.signers.length
      · obtain ⟨p, hp, hpC, hpsig⟩ := SyncSigChain.exists_honest_signer_of_card_le (hdeliv hr ch hm)
          (by have := (SyncSigChain.isValid_iff.mp (hdeliv hr ch hm)).2.2.1; omega)
        simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_false', List.any_eq_true]
        exact ⟨p, hp, by simp [hpC, hpsig]⟩
      · simp [hlt],
    fun hc1 => band (hs.forged_false hc1) fun hr ch hm => by
      simp [SyncSigChain.sender_signed_of_isValid (hdeliv hr ch hm) (hs.corrupt_sender hc1)], ?_⟩
  · rw [hs.round_false, Bool.false_or]
    simp only [Bool.or_eq_false_iff]
    refine ⟨⟨⟨by simpa using hs.rounds_le, by by_cases hr0 : r = 0 <;> simp [hr0, prev]⟩, ?_⟩, ?_⟩
    · simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne]
      rintro ⟨⟨_, _, _⟩, hm, ⟨rfl, rfl⟩, hne⟩
      exact hne (hs.seen_eq hm).2
    · rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, not_and]
      intro hr hnot
      obtain ⟨ch, hcm, hnout⟩ : ∃ x ∈ s.honestSent (r - 1), x ∉ prev := by simpa using hnot
      exact hnout (by simpa [prev, Nat.pos_iff_ne_zero.mp (of_decide_eq_true hr)] using
        hs.honestSent_deliv (Nat.sub_lt (of_decide_eq_true hr) Nat.zero_lt_one) hcm (j := i))

private theorem syncSigMonitorInv_onInput {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ} {checkSender : Bool} (i : Fin n) (x : SyncSigIn n M)
    {s : SyncSigMonitorState n M} (hs : SyncSigMonitorInv sender rounds checkSender s) :
    SyncSigMonitorInv sender rounds checkSender
      (SyncSigMonitorState.input sender rounds i x s).2 := by
  cases x with
  | readInbox =>
    have hf := readInbox_flags_false hs i
    exact ⟨hs.rounds_le, hs.corrupt_sender, hs.ready_false_outbox, hs.delivered_valid,
      hs.outbox_valid, hs.injected_valid, fun _ _ _ hm => (List.mem_cons.1 hm).elim
        (fun heq => by
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨le_rfl, rfl⟩)
        (hs.seen_eq ·),
      hs.honestSent_cur, hs.honestSent_deliv, hs.honestSent_above, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  | sendRound r chains =>
    simp only [SyncSigMonitorState.input, SyncSigState.onInput]
    split_ifs with hcond
    · obtain ⟨hiC, _, _, hready⟩ := hcond
      have hsub : ∀ p m, m ∈ s.sig.signed p →
          m ∈ Function.update s.sig.signed i (chains.map SyncSigChain.msg ++ s.sig.signed i) p :=
        fun p m hm => by rcases eq_or_ne p i with rfl | hp <;> simp_all
      exact ⟨hs.rounds_le, hs.corrupt_sender,
        fun p hp => by rcases eq_or_ne p i with rfl | hpi <;>
          [simp at hp; simpa [hpi] using hs.ready_false_outbox p (by simpa [hpi] using hp)],
        fun _ _ _ hr₀ hm => SyncSigChain.isValid_mono hsub (hs.delivered_valid hr₀ hm),
        fun p ch hp hm => by rcases eq_or_ne p i with rfl | hpi <;>
          [exact (List.mem_filter.mp (by simpa using hm)).2;
           exact SyncSigChain.isValid_mono hsub (hs.outbox_valid hp (by simpa [hpi] using hm))],
        fun _ _ hm => SyncSigChain.isValid_mono hsub (hs.injected_valid hm), hs.seen_eq,
        fun ch hch => by
          simp only [Function.update_self, List.mem_append, List.mem_filter] at hch
          rcases hch with hc | hc
          · exact ⟨i, hiC, by simp [hc]⟩
          · obtain ⟨p, hpC, hpout⟩ := hs.honestSent_cur hc
            exact ⟨p, hpC, by simpa [Function.update_of_ne (show p ≠ i from fun h =>
              absurd (h ▸ hpout) (by simp [hs.ready_false_outbox i hready]))] using hpout⟩,
        fun _ _ _ hr₀ hch => hs.honestSent_deliv hr₀ (by simpa [Nat.ne_of_lt hr₀] using hch),
        fun _ hr₀ => by simpa [Nat.ne_of_gt hr₀] using hs.honestSent_above hr₀,
        hs.invalid_false, hs.missing_false, hs.forged_false, hs.round_false⟩
    · exact hs

private theorem syncSigMonitorInv_onBackdoor {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ} {checkSender : Bool} (q : SyncSigBackQ n M)
    {s : SyncSigMonitorState n M} (hs : SyncSigMonitorInv sender rounds checkSender s) :
    SyncSigMonitorInv sender rounds checkSender
      (SyncSigMonitorState.backdoor sender rounds false q s).2 := by
  cases q with
  | inspectParty _ => exact hs
  | inject recipient ch =>
    simp only [SyncSigMonitorState.backdoor, SyncSigState.onBackdoor]
    split_ifs with hc
    · refine ⟨hs.rounds_le, hs.corrupt_sender, hs.ready_false_outbox, hs.delivered_valid,
        hs.outbox_valid, fun j _ hj => ?_, hs.seen_eq, hs.honestSent_cur, hs.honestSent_deliv,
        hs.honestSent_above, hs.invalid_false, hs.missing_false, hs.forged_false, hs.round_false⟩
      rcases eq_or_ne j recipient with rfl | hjr
      · rcases List.mem_cons.mp (by simpa using hj) with rfl | hold
        · exact hc.2
        · exact hs.injected_valid hold
      · exact hs.injected_valid (by simpa [hjr] using hj)
    · exact hs
  | advanceRound =>
    simp only [SyncSigMonitorState.backdoor, SyncSigState.onBackdoor]
    split_ifs with hc
    · exact ⟨hc.1, hs.corrupt_sender, fun _ _ => rfl,
        fun r j ch hr hm => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
          (fun hlt => hs.delivered_valid hlt (by simpa [Nat.ne_of_lt hlt] using hm))
          (fun heq => by
            subst heq
            simp only [Function.update_self, List.mem_append, mem_honestOutboxChains_iff] at hm
            exact hm.elim (fun ⟨_, hpC, hpout⟩ => hs.outbox_valid hpC hpout)
              (fun hinj => hs.injected_valid hinj)),
        (fun _ _ _ h => by cases h), (fun _ _ h => by cases h),
        fun r _ _ hm => ⟨Nat.le_succ_of_le (hs.seen_eq hm).1, by
          by_cases hr0 : r = 0
          · simpa [hr0] using (hs.seen_eq hm).2
          · have := (hs.seen_eq hm).1
            simpa [hr0, Function.update_of_ne (by omega : r - 1 ≠ s.sig.currentRound)] using
              (hs.seen_eq hm).2⟩,
        (fun _ hch => absurd hch (by simp [hs.honestSent_above (Nat.lt_succ_self _)])),
        fun r j ch hr hch => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
          (fun hlt => by
            simpa [Nat.ne_of_lt hlt] using
              hs.honestSent_deliv hlt (by simpa [Nat.ne_of_lt hlt] using hch) (j := j))
          (fun heq => by
            subst heq
            obtain ⟨_, hpC, hpout⟩ := hs.honestSent_cur hch
            simpa [mem_honestOutboxChains_iff] using Or.inl ⟨_, hpC, hpout⟩),
        fun _ hr => hs.honestSent_above (Nat.lt_trans (Nat.lt_succ_self _) hr),
        hs.invalid_false, hs.missing_false, hs.forged_false, hs.round_false⟩
    · exact hs

/-- Simplifying `syncSigEventGame` against the dummy adversary collapses `execMachine` directly to
running `Z` against `corruptRouter C ((fsyncSigMonitor ... allowForged).toProtocol κ C)`. -/
theorem syncSigEventGame_dummyAdversary {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (allowForged : Bool) (ev : SyncSigSecurityEvent)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) (κ : ℕ) :
    syncSigEventGame sender rounds allowForged ev (dummyAdversary n _ _) C z Z κ =
      (Machine.closeEval
        ((corruptRouter C ((fsyncSigMonitor n sender rounds M allowForged).toProtocol κ C)).runFrom
          (Z κ z) { sig := { corrupt := C } })).map
        fun res => res.2.event ev := by
  dsimp only [syncSigEventGame]
  let F := fsyncSigMonitor n sender rounds M allowForged
  let M₁ := execMachine F.toProtocol (dummyAdversary n _ _) κ C
  let s₀ : SyncSigMonitorState n M := { sig := { corrupt := C } }
  let st₀ : M₁.State := (PUnit.unit, s₀)
  have hinit : ProbComp.eval M₁.init = PMF.pure st₀ := by
    simp [M₁, execMachine, Machine.comp, dummyAdversary, liftAdversary, Machine.liftRight,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, F, fsyncSigMonitor, st₀, s₀]
  have hinter :
      (M₁.runFrom (Z κ z) st₀ >>= fun x => pure (SyncSigMonitorState.event x.2.2 ev)) =
        ((corruptRouter C (F.toProtocol κ C)).runFrom (Z κ z) s₀ >>=
          fun res => pure (SyncSigMonitorState.event res.2 ev)) := by
    refine Machine.runFrom_intertwine M₁ (corruptRouter C (F.toProtocol κ C))
      (fun _ => True) (fun st₁ st₂ => st₁.2 = st₂) (Z κ z)
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      st₀ s₀ rfl
      (fun x => pure (SyncSigMonitorState.event x.2.2 ev))
      (fun res => pure (SyncSigMonitorState.event res.2 ev))
      (fun _ _ _ h => h ▸ rfl) fun q s₁' s₂' k₁ k₂ _ hR hk => ?_
    rcases q with ⟨i, x⟩ | q'
    · by_cases hi : i ∈ C
      · rw [execMachine_handle_inl_of_mem _ _ _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
        simp [StateT.run_pure, hk _ _ _ hR]
      · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi,
          corruptRouter_handle_inl_of_notMem _ _ hi, bind_map_left, hR]
        exact bind_congr fun (p : Option (SyncSigOut n M) × SyncSigMonitorState n M) =>
          hk p.1 (s₁'.1, p.2) p.2 rfl
    · have hhand : (M₁.handle (.inr q')).run s₁' =
          (fun (p : RoutedNetR (SyncSigOut n M) (SyncSigBackR n M) × SyncSigMonitorState n M) =>
              (p.1, (s₁'.1, p.2))) <$>
            ((corruptRouter C (F.toProtocol κ C)).handle (.inr q')).run s₂' := by
        rw [execMachine_handle_inr]
        change _ <$> (corruptRouter C (F.toProtocol κ C)).runFrom
            (Machine.liftRightProgram (partySpec n (SyncSigIn n M) (SyncSigOut n M))
              ((fun a => (a, s₁'.1)) <$> ProbOracleComp.query q')) s₁'.2 = _
        erw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
          Machine.runFrom_query, Functor.map_map, hR]
        rfl
      erw [hhand, bind_map_left]
      exact bind_congr fun
          (p : RoutedNetR (SyncSigOut n M) (SyncSigBackR n M) × SyncSigMonitorState n M) =>
        hk p.1 (s₁'.1, p.2) p.2 rfl
  change ((ProbComp.eval M₁.init).bind fun st =>
      (Machine.closeEval (M₁.runFrom (Z κ z) st)).map fun x => x.2.2.event ev) =
    (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (Z κ z) s₀)).map
      fun res => res.2.event ev
  rw [hinit, PMF.pure_bind, ← Machine.closeEval_map, ← Machine.closeEval_map]
  exact (congrArg Machine.closeEval (bind_pure_comp _ _).symm).trans
    ((congrArg Machine.closeEval hinter).trans (congrArg Machine.closeEval (bind_pure_comp _ _)))

/-- Every monitored failure event under `fsyncSigMonitor ... false` has exact distribution
`PMF.pure false` (assuming `sender ∉ C` for `.senderForgery`). -/
theorem syncSigEventGame_eq_pure_false {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    (sender : Fin n) (rounds : ℕ) (ev : SyncSigSecurityEvent)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    {C : Finset (Fin n)} (hev : ev = .senderForgery → sender ∉ C)
    (z : List Bool) (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) :
    syncSigEventGame sender rounds false ev A C z Z κ = PMF.pure false := by
  have hfalse : ∀ {b : Bool},
      b ∈ (syncSigEventGame sender rounds false ev A C z Z κ).support → b = false := by
    intro b hb
    dsimp only [syncSigEventGame] at hb
    supp_cases hb with ⟨st₀, hst₀, ⟨_, ⟨_, s₁⟩⟩, hrun, rfl⟩
    have hP₀ := (mem_support_execMachine_init hst₀).2
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP₀
    have hInitInv : SyncSigMonitorInv sender rounds (decide (ev = .senderForgery)) st₀.2 :=
      hP₀ ▸ ⟨Nat.zero_le _, fun hc => hev (of_decide_eq_true hc), fun _ _ => rfl,
        (fun _ _ _ h => absurd h (Nat.not_lt_zero _)), (fun _ _ _ h => by cases h),
        (fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ h => by cases h),
        (fun _ _ _ h => absurd h (Nat.not_lt_zero _)), (fun _ _ => rfl),
        rfl, rfl, fun _ => rfl, rfl⟩
    have hFinInv := execMachine_invariant_of_mem_support_runFrom
      (fsyncSigMonitor n sender rounds M false).toProtocol A κ C
      (fun a b => SyncSigMonitorInv sender rounds _ a → SyncSigMonitorInv sender rounds _ b)
      (fun _ h => h) (fun hab hbc h => hbc (hab h))
      (fun q₀ s₀ r' hr => by
        rcases q₀ with ⟨i, x⟩ | q₀ <;>
          dsimp only [IdealFunctionality.toProtocol, fsyncSigMonitor, StateT.run,
            ProbOracleComp.sample_pure] at hr <;>
          rw [Machine.closeEval_pure] at hr <;> erw [PMF.mem_support_pure_iff] at hr <;> subst hr
        · exact syncSigMonitorInv_onInput i x
        · exact syncSigMonitorInv_onBackdoor q₀)
      (Z κ z) st₀ hrun hInitInv
    cases ev <;> first | exact hFinInv.invalid_false | exact hFinInv.missing_false |
      exact hFinInv.forged_false rfl | exact hFinInv.round_false
  have ht : syncSigEventGame sender rounds false ev A C z Z κ true = 0 :=
    (PMF.apply_eq_zero_iff _ true).2 fun hb => Bool.false_ne_true (hfalse hb).symm
  have hf : syncSigEventGame sender rounds false ev A C z Z κ false = 1 := by
    simpa [ht] using (syncSigEventGame sender rounds false ev A C z Z κ).tsum_coe
  ext b
  cases b <;> simp [ht, hf]

/-- **Concrete `0`-error valid-chain delivery of `fsyncSig`.** Every chain delivered to a party via
`readInbox` satisfies `SyncSigChain.isValid` for its round, across arbitrary `A`, `C`, `z`, `Z`,
`Resource`, and `Within`. -/
theorem fsyncSig_validChain_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds false .invalidChain A C z) Within
      (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [syncSigEventGame_eq_pure_false sender rounds .invalidChain A (fun h => by cases h) z Z κ,
      Game.succProbability]

/-- **Concrete `0`-error threshold honest-signer authenticity of `fsyncSig`.** Every delivered chain
with length exceeding `C.card` carries at least one authentic signature from an honest `p ∉ C`,
across arbitrary `A`, `C`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fsyncSig_honestSigner_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds false .missingHonestSigner A C z) Within
      (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [syncSigEventGame_eq_pure_false sender rounds .missingHonestSigner A (fun h => by cases h)
      z Z κ, Game.succProbability]

/-- **Concrete `0`-error sender unforgeability of `fsyncSig`.** Whenever `sender ∉ C`, no party ever
receives a chain carrying a message that `sender` did not authentically sign, across arbitrary `A`,
`z`, `Z`, `Resource`, and `Within`. -/
theorem fsyncSig_unforgeable_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    {C : Finset (Fin n)} (hs : sender ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds false .senderForgery A C z) Within
      (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [syncSigEventGame_eq_pure_false sender rounds .senderForgery A (fun _ => hs) z Z κ,
      Game.succProbability]

/-- **Concrete `0`-error round and inbox consistency of `fsyncSig`.** Round indices remain bounded
by `rounds`, round-`0` inboxes stay empty, repeated `readInbox` calls in the same round agree, and
every valid chain sent by an honest party in round `r` is delivered in `readInbox` at round `r + 1`,
across arbitrary `A`, `C`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fsyncSig_roundConsistent_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds false .roundInconsistency A C z) Within
      (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [syncSigEventGame_eq_pure_false sender rounds .roundInconsistency A
      (fun h => by cases h) z Z κ, Game.succProbability]

/-! ### Sharpness: omitting injection validity (`allowForged = true`, `syncSigForgeAttack`) -/

/-- Four-query environment against `fsyncSigMonitor ... true`: has honest `sender` mark round `0`
ready with `[]`, injects the unauthenticated duplicate-signer chain `⟨m₀, [sender, sender]⟩`,
advances to round `1`, and reads `sender`'s inbox. -/
@[expose] def syncSigForgeAttack {n : ℕ} {M : Type} (sender : Fin n) (m₀ : M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) :=
  fun _ _ => do
    let _ ← queryParty sender (.sendRound 0 [])
    let _ ← queryAdv (.inr (.inject sender ⟨m₀, [sender, sender]⟩))
    let _ ← queryAdv (.inr .advanceRound)
    let _ ← queryParty sender .readInbox
    pure true

/-- `syncSigForgeAttack` makes at most `4` oracle queries. -/
theorem syncSigForgeAttack_isQueryBounded {n : ℕ} {M : Type} (sender : Fin n) (m₀ : M)
    (κ : ℕ) (z : List Bool) :
    (syncSigForgeAttack sender m₀ κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Against the unsound variant `allowForged = true` (at `C = Finset.univ.erase sender`, with
`1 ≤ rounds`), `syncSigForgeAttack` triggers `.invalidChain`, `.senderForgery`, and (when `n ≤ 2`)
`.missingHonestSigner` with probability `1`. -/
theorem succProbability_syncSigForgeAttack_allowForged {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (hrounds : 1 ≤ rounds) (m₀ : M)
    (ev : SyncSigSecurityEvent)
    (hev : ev = .invalidChain ∨ ev = .senderForgery ∨ (ev = .missingHonestSigner ∧ n ≤ 2))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (syncSigEventGame sender rounds true ev (dummyAdversary n _ _)
        (Finset.univ.erase sender) z (syncSigForgeAttack sender m₀) κ) = 1 := by
  let F := fsyncSigMonitor n sender rounds M true
  let C : Finset (Fin n) := Finset.univ.erase sender
  have hnotC : sender ∉ C := Finset.notMem_erase sender Finset.univ
  have h0 : 0 < rounds := hrounds
  have hallReady : ∀ i, i ∉ C → Function.update (fun _ => false) sender true i = true :=
    fun i hi => by
      simp [show i = sender from
        not_not.mp fun h => hi (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)]
  have step {α : Type} {q s v}
      (h : ((corruptRouter C (F.toProtocol κ C)).handle q).run s = pure v)
      (cont : protocolSpec n _ _ _ _ q → ProbOracleComp _ α) :=
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ cont (congrArg Machine.closeEval h)
  have hl := F.corruptRouter_handle_inl_run_pure κ C
    (onIn := SyncSigMonitorState.input sender rounds) fun _ _ _ => rfl
  have hr := F.corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigMonitorState.input sender rounds)
    (onBack := SyncSigMonitorState.backdoor sender rounds true) (fun _ _ _ => rfl) fun _ _ => rfl
  let s₀ : SyncSigMonitorState n M := { sig := { corrupt := C } }
  let ch : SyncSigChain n M := ⟨m₀, [sender, sender]⟩
  let s₁ := (SyncSigMonitorState.input sender rounds sender (.sendRound 0 []) s₀).2
  let s₂ := (SyncSigMonitorState.backdoor sender rounds true (.inject sender ch) s₁).2
  let s₃ := (SyncSigMonitorState.backdoor sender rounds true .advanceRound s₂).2
  have h1 : ((corruptRouter C (F.toProtocol κ C)).handle
      (.inl (sender, .sendRound 0 []))).run s₀ = pure (some .ack, s₁) := by
    rw [hl sender (.sendRound 0 []) s₀]
    exact congrArg pure (Prod.ext
      (by simp [s₀, SyncSigMonitorState.input, SyncSigState.onInput, hnotC, h0])
      (by simp [s₁, hnotC]))
  have h2 : ((corruptRouter C (F.toProtocol κ C)).handle (.inr (.inr (.inject sender ch)))).run
      s₁ = pure (.inr (.injected true), s₂) := by
    rw [hr (.inr (.inject sender ch)) s₁]
    erw [routedPure_inr]
    exact congrArg pure (Prod.ext (congrArg Sum.inr (by simp [SyncSigMonitorState.backdoor,
      SyncSigMonitorState.input, SyncSigState.onInput, s₁, s₀, hnotC, h0])) rfl)
  have h3 : ((corruptRouter C (F.toProtocol κ C)).handle (.inr (.inr .advanceRound))).run s₂ =
      pure (.inr (.advanced true), s₃) := by
    rw [hr (.inr .advanceRound) s₂]
    erw [routedPure_inr]
    exact congrArg pure (Prod.ext (congrArg Sum.inr (by simp [SyncSigMonitorState.backdoor,
      SyncSigState.onBackdoor, SyncSigMonitorState.input, SyncSigState.onInput, s₂, s₁, s₀, hnotC,
      h0, eq_true hallReady])) rfl)
  rw [Game.succProbability, show syncSigEventGame sender rounds true ev (dummyAdversary n _ _)
      (Finset.univ.erase sender) z (syncSigForgeAttack sender m₀) κ = PMF.pure true from ?_]
  · simp
  · rw [syncSigEventGame_dummyAdversary]
    dsimp only [syncSigForgeAttack]
    erw [step h1 _, step h2 _, step h3 _, step (hl sender .readInbox s₃) _,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp only [s₃, s₂, s₁, s₀, ch, SyncSigMonitorState.backdoor, SyncSigState.onBackdoor,
      SyncSigMonitorState.input, SyncSigState.onInput, hnotC, not_false_eq_true, h0, ↓reduceIte,
      and_self, Function.update_self, eq_true hallReady, honestOutboxChains]
    rcases hev with rfl | rfl | ⟨rfl, hn⟩
    · simp [SyncSigMonitorState.event, SyncSigChain.isValid]
    · simp [SyncSigMonitorState.event]
    · have hcard : C.card < 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      simp [SyncSigMonitorState.event, hcard]

end Cslib.Crypto.Protocols.UC
