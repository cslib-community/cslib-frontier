/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete zero-error bounds for the ideal UC signature functionality `fsig`

This module gives **original library characterizations** (no cited theorem) over `Game.SuccWithin`
and distribution equality for the ideal signature functionality `fsig`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Signature`), instantiated in the **statistical,
unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

* **Non-interfering event monitor (`fsigMonitor`, `exec_fsigMonitor_false_eq`).**
  `fsigMonitor false` instruments `fsig` with ghost flags tracking three bad events upon
  verifier `1` polling (`pollVerify`): accepting an unsigned message under the registered key
  (`SigSecurityEvent.forgery`), returning conflicting verdicts on the same `(pk, msg, sig)`
  triple (`SigSecurityEvent.inconsistency`), or rejecting a previously delivered `(sig, msg)` under
  the registered key (`SigSecurityEvent.incompleteness`). Its observable party and backdoor
  execution is identical to `fsig` for every adversary, corruption set, and environment.
* **Concrete `0`-error unforgeability, consistency, and completeness (`Game.SuccWithin`).**
  `fsig_unforgeable_succWithin` lifts `SigState.Inv` and `SigState.verdict_of_unsigned` to
  unconditional `0`-error `Game.SuccWithin` unforgeability whenever signer `0 ∉ C`.
  `fsig_consistent_succWithin` and `fsig_complete_succWithin` lift
  `SigState.Inv.settled_onBackdoor`, `SigState.Inv.verdict_of_settled`, and `SigState.Inv.rejected`
  to unconditional `0`-error `Game.SuccWithin` consistency and completeness for every corruption set
  `C`. All three bounds hold over arbitrary `{Resource : Type*}` predicates `Within`.
* **Sharpness (`acceptAll = true`, `sigForgeAttack`).** Once the backdoor omits the unforgeability
  rule (`fsigMonitor true`), the five-query environment `sigForgeAttack` forges with probability `1`
  (`succProbability_sigForgeAttack_acceptAll`). Callers refute any bound below `1` via
  `Game.SuccWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigSecurityEvent`, `Cslib.Crypto.Protocols.UC.SigMonitorState`,
  `Cslib.Crypto.Protocols.UC.SigMonitorState.event`,
  `Cslib.Crypto.Protocols.UC.SigMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.SigMonitorState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fsigMonitor`: event-monitored `fsig` wrapper and its `acceptAll`
  unsound variant.
* `Cslib.Crypto.Protocols.UC.sigEventGame`: concrete game running `execMachine` on `fsigMonitor` and
  evaluating the chosen `SigSecurityEvent` flag.
* `Cslib.Crypto.Protocols.UC.sigForgeAttack`: five-query forgery environment against
  `fsigMonitor true`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fsigMonitor_false_eq`: `fsigMonitor false` has the exact same
  `exec` distribution as `fsig` for every adversary, corruption set, and environment.
* `Cslib.Crypto.Protocols.UC.sigEventGame_dummyAdversary`: simplifies `sigEventGame` under
  `dummyAdversary` to running the environment directly against `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.sigEventGame_eq_pure_false`: every monitored security event has exact
  distribution `PMF.pure false` against `fsigMonitor false` (assuming `0 ∉ C` for `.forgery`).
* `Cslib.Crypto.Protocols.UC.fsig_unforgeable_succWithin`: unconditional `0`-error concrete
  unforgeability whenever `0 ∉ C`, over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.fsig_consistent_succWithin` and
  `Cslib.Crypto.Protocols.UC.fsig_complete_succWithin`: unconditional `0`-error concrete verdict
  consistency and honest-signature completeness for arbitrary `C`, `{Resource : Type*}`, and
  `Within`.
* `Cslib.Crypto.Protocols.UC.sigForgeAttack_isQueryBounded` and
  `Cslib.Crypto.Protocols.UC.succProbability_sigForgeAttack_acceptAll`: five queries and exact
  forgery probability `1` against `fsigMonitor true`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), Section 3: ideal signature functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions; the concrete UC characterizations here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Monitored ideal functionality and concrete security games -/

/-- Security failure events monitored on `fsigMonitor`: accepting a signature on an unsigned message
under the registered key (`forgery`), returning conflicting verdicts on a `(pk, msg, sig)` triple
(`inconsistency`), or rejecting a previously delivered signature under the registered key
(`incompleteness`). -/
inductive SigSecurityEvent : Type
  | forgery
  | inconsistency
  | incompleteness
  deriving DecidableEq, Repr

/-- State of `fsigMonitor`: the underlying `SigState` together with the most recently answered
verification request, all verdicts observed by verifier `1` via `pollVerify`, and sticky flags for
the three monitored events. -/
structure SigMonitorState : Type where
  /-- The underlying `fsig` ledger and slot state. -/
  sig : SigState
  /-- Request `(pk, msg, sig)` whose verdict currently sits in `sig.verifyOut`, if any. -/
  lastVerify : Option (List Bool × List Bool × List Bool) := none
  /-- Verdicts `(pk, msg, sig, b)` already observed via `pollVerify`. -/
  seenVerdicts : List (List Bool × List Bool × List Bool × Bool) := []
  /-- Whether verifier `1` accepted an unsigned message under `sig.vk`. -/
  forged : Bool := false
  /-- Whether verifier `1` observed two conflicting verdicts for one `(pk, msg, sig)`. -/
  inconsistent : Bool := false
  /-- Whether verifier `1` rejected a pair `(sig, msg)` recorded under `sig.vk`. -/
  incomplete : Bool := false
  deriving DecidableEq, Repr

/-- Read the Boolean failure flag selected by `ev` from `SigMonitorState`. -/
@[expose] def SigMonitorState.event (s : SigMonitorState) : SigSecurityEvent → Bool
  | .forgery => s.forged
  | .inconsistency => s.inconsistent
  | .incompleteness => s.incomplete

/-- Party-port transition of `fsigMonitor`: replies match `fsigOnInput`, `verify` clears
`lastVerify` when accepted into `pendingVerify`, and `pollVerify` updates the ghost failure flags
when `sig.verifyOut` and `lastVerify` hold an answered request. -/
@[expose] def SigMonitorState.input (i : Fin 2) (x : SigInput) (s : SigMonitorState) :
    Option SigOutput × SigMonitorState :=
  let step := fsigOnInput i x s.sig
  if i = 1 then
    match x with
    | .verify _ _ _ =>
      if s.sig.pendingVerify.isNone then
        (step.1, { s with sig := step.2, lastVerify := none })
      else
        (step.1, { s with sig := step.2 })
    | .pollVerify =>
      match s.sig.verifyOut, s.lastVerify with
      | some b, some (pk, msg, sig) =>
        let forged' := s.forged || (b && (s.sig.vk == some pk) &&
          !hasSignedMsg s.sig.signedPairs msg)
        let inconsistent' := s.inconsistent ||
          s.seenVerdicts.any fun (pk₀, msg₀, sig₀, b₀) =>
            pk₀ == pk && msg₀ == msg && sig₀ == sig && b₀ != b
        let incomplete' := s.incomplete ||
          (!b && (s.sig.vk == some pk) && hasSignedPair s.sig.signedPairs msg sig)
        (step.1, { s with
          sig := step.2
          seenVerdicts := (pk, msg, sig, b) :: s.seenVerdicts
          forged := forged'
          inconsistent := inconsistent'
          incomplete := incomplete' })
      | _, _ => (step.1, { s with sig := step.2 })
    | _ => (step.1, { s with sig := step.2 })
  else
    (step.1, { s with sig := step.2 })

/-- Backdoor transition of `fsigMonitor`: with `acceptAll = false` it runs `fsigOnBackdoor` and
records the answered request `(pk, msg, sig)` into `lastVerify` on `deliverVerify`; with
`acceptAll = true`, `deliverVerify ok` uses `ok` directly without the unforgeability rule. -/
@[expose] def SigMonitorState.backdoor (acceptAll : Bool) (q : SigBackQ) (s : SigMonitorState) :
    SigBackR × SigMonitorState :=
  match acceptAll, q with
  | true, .deliverVerify ok =>
    match s.sig.pendingVerify with
    | some (pk, msg, sig) =>
      let sig' := { s.sig with
        pendingVerify := none
        verifyOut := some ok
        verifyTable := (ok, pk, msg, sig) :: s.sig.verifyTable }
      (.ack, { s with sig := sig', lastVerify := some (pk, msg, sig) })
    | none => (.ack, s)
  | _, q =>
    let step := fsigOnBackdoor q s.sig
    let last' := match q with
      | .deliverVerify _ =>
        match s.sig.pendingVerify with
        | some req => some req
        | none => s.lastVerify
      | _ => s.lastVerify
    (step.1, { s with sig := step.2, lastVerify := last' })

/-- Instrumented version of `fsig`: for `acceptAll = false` all replies and ledger updates are
identical to `fsig`; `acceptAll = true` drops Rule 2 (unforgeability) for the sharpness witness. -/
@[expose] def fsigMonitor (acceptAll : Bool) :
    IdealFunctionality 2 SigInput SigOutput SigBackQ SigBackR where
  State := SigMonitorState
  init _ C := pure { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x s := pure (SigMonitorState.input i x s)
  onBackdoor q s := pure (SigMonitorState.backdoor acceptAll q s)

/-- Concrete security game running `execMachine (fsigMonitor acceptAll).toProtocol A κ C` on
environment `Z` and evaluating the Boolean flag `ev`. -/
@[expose] noncomputable def sigEventGame {AdvQ AdvR : Type} (acceptAll : Bool)
    (ev : SigSecurityEvent)
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ) : Game :=
  ((ProbComp.eval (execMachine (fsigMonitor acceptAll).toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval
      ((execMachine (fsigMonitor acceptAll).toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => s.event ev)

/-! ### Observational equivalence with `fsig` -/

/-- `fsigMonitor false` has the exact same `exec` distribution as `fsig` for every adversary `A`,
corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem exec_fsigMonitor_false_eq {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 SigInput SigOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fsigMonitor false).toProtocol A C Z κ z = exec fsig.toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fsigMonitor false).toProtocol, exec_eq_exec_dummy fsig.toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fsigMonitor, fsig,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fsigMonitor false).toProtocol κ C))
    (corruptRouter C (fsig.toProtocol κ C))
    (fun _ => True) (fun s₀ s₁ => s₀.sig = s₁) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ rfl _ _ (fun a _ _ _ => rfl) fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  subst hrel
  have hlM := (fsigMonitor false).corruptRouter_handle_inl_run_pure κ C
    (onIn := SigMonitorState.input) fun _ _ _ => rfl
  have hlF := fsig.corruptRouter_handle_inl_run_pure κ C (onIn := fsigOnInput) fun _ _ _ => rfl
  have hrM := (fsigMonitor false).corruptRouter_handle_inr_run_pure κ C
    (onIn := SigMonitorState.input) (onBack := SigMonitorState.backdoor false)
    (fun _ _ _ => rfl) fun _ _ => rfl
  have hrF := fsig.corruptRouter_handle_inr_run_pure κ C (onIn := fsigOnInput)
    (onBack := fsigOnBackdoor) (fun _ _ _ => rfl) fun _ _ => rfl
  have hin : ∀ i x, (SigMonitorState.input i x s₀).1 = (fsigOnInput i x s₀.sig).1 ∧
      (SigMonitorState.input i x s₀).2.sig = (fsigOnInput i x s₀.sig).2 := fun i x => by
    fin_cases i <;> cases x <;> dsimp only [SigMonitorState.input] <;>
      cases s₀.sig.verifyOut <;> cases s₀.lastVerify <;>
      first | exact ⟨rfl, rfl⟩ | (split_ifs <;> exact ⟨rfl, rfl⟩)
  have hb : ∀ qb, (SigMonitorState.backdoor false qb s₀).1 = (fsigOnBackdoor qb s₀.sig).1 ∧
      (SigMonitorState.backdoor false qb s₀).2.sig = (fsigOnBackdoor qb s₀.sig).2 := fun qb => by
    cases qb <;> exact ⟨rfl, rfl⟩
  have step : ∀ (m₀ : ProbOracleComp OracleSpec.empty _) (m₁ : ProbOracleComp OracleSpec.empty _)
      (p₀ : _ × SigMonitorState) (p₁ : _ × SigState), m₀ = pure p₀ → m₁ = pure p₁ →
      p₀.1 = p₁.1 ∧ p₀.2.sig = p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) := by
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
    simp [hb qb]

/-! ### Invariant lifting and unconditional zero-error bounds -/

private structure SigMonitorInv (checkSigner : Bool) (s : SigMonitorState) : Prop where
  sig : s.sig.Inv
  corrupt : checkSigner = true → s.sig.signerCorrupt = false
  last : ∀ ⦃pk msg sig b⦄, s.lastVerify = some (pk, msg, sig) → s.sig.verifyOut = some b →
    s.sig.Settled pk msg sig b
  seen : ∀ ⦃pk msg sig b⦄, (pk, msg, sig, b) ∈ s.seenVerdicts → s.sig.Settled pk msg sig b
  forged : checkSigner = true → s.forged = false
  inconsistent : s.inconsistent = false
  incomplete : s.incomplete = false

private theorem sigSlots_onInput_verifyOut_of_ne (s : SigState) (i : Fin 2) (x : SigInput)
    (h : i ≠ 1 ∨ ∀ pk msg sig, x ≠ .verify pk msg sig) :
    (fsigOnInput i x s).2.verifyOut = s.verifyOut := by
  fin_cases i
  · cases x <;> dsimp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner] <;>
      first | rfl | (split_ifs <;> rfl)
  · cases x with
    | verify pk msg sig => cases h with
      | inl hne => exact absurd rfl hne
      | inr hx => exact absurd rfl (hx pk msg sig)
    | keyGen | pollKey | sign _ | pollSign | pollVerify => rfl

private theorem fsigOnBackdoor_verifyOut (q : SigBackQ) (hq : ∀ ok, q ≠ .deliverVerify ok)
    (s : SigState) : (fsigOnBackdoor q s).2.verifyOut = s.verifyOut := by
  cases q with
  | deliverVerify ok => exact absurd rfl (hq ok)
  | pollKeyGen | pollSign | pollVerify => rfl
  | deliverKeyGen _ => dsimp only [fsigOnBackdoor]; split_ifs <;> rfl
  | deliverSign _ =>
    dsimp only [fsigOnBackdoor]
    cases s.pendingSign with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

private theorem sigMonitorInv_keep {checkSigner : Bool} {s : SigMonitorState}
    (hs : SigMonitorInv checkSigner s) {sig' : SigState}
    (hInv' : sig'.Inv) (hcor' : checkSigner = true → sig'.signerCorrupt = false)
    (hvo : sig'.verifyOut = s.sig.verifyOut)
    (hSet : ∀ ⦃pk msg sig b⦄, s.sig.Settled pk msg sig b → sig'.Settled pk msg sig b := by
      exact fun _ _ _ _ h => h) :
    SigMonitorInv checkSigner { s with sig := sig' } :=
  ⟨hInv', hcor', fun _ _ _ _ hL hV => hSet (hs.last hL (hvo.symm.trans hV)),
    fun _ _ _ _ hm => hSet (hs.seen hm), hs.forged, hs.inconsistent, hs.incomplete⟩

private theorem pollVerify_flags_false {checkSigner : Bool} {s : SigMonitorState}
    (hs : SigMonitorInv checkSigner s) {pk msg sig : List Bool} {b : Bool}
    (hSet : s.sig.Settled pk msg sig b) :
    (checkSigner = true → (s.forged || (b && (s.sig.vk == some pk) &&
      !hasSignedMsg s.sig.signedPairs msg)) = false) ∧
    (s.inconsistent || s.seenVerdicts.any fun (pk₀, msg₀, sig₀, b₀) =>
      pk₀ == pk && msg₀ == msg && sig₀ == sig && b₀ != b) = false ∧
    (s.incomplete || (!b && (s.sig.vk == some pk) &&
      hasSignedPair s.sig.signedPairs msg sig)) = false := by
  refine ⟨fun hc1 => ?_, ?_, ?_⟩
  · rw [hs.forged hc1, Bool.false_or]
    cases hb : b
    · rfl
    · by_cases hvk : s.sig.vk = some pk
      · obtain ⟨sig', hmem⟩ : ∃ sig', (sig', msg) ∈ s.sig.signedPairs := (hb ▸ hSet).elim
          (fun h => ⟨sig, h.2.2⟩) (fun h => hs.sig.accepted pk msg sig (hs.corrupt hc1) hvk h)
        simpa [hb, hvk, hasSignedMsg] using ⟨sig', hmem⟩
      · simp [hvk]
  · rw [hs.inconsistent, Bool.false_or, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨⟨pk₀, msg₀, sig₀, b₀⟩, hm, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp
    rcases hp with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩
    exact hne ((hs.sig.verdict_of_settled (hs.seen hm) true).symm.trans
      (hs.sig.verdict_of_settled hSet true))
  · rw [hs.incomplete, Bool.false_or]
    cases hb : b
    · by_cases hvk : s.sig.vk = some pk
      · have hnot : (sig, msg) ∉ s.sig.signedPairs :=
          (hb ▸ hSet).elim (fun h => nomatch h.1) (fun h => hs.sig.rejected pk msg sig hvk h)
        simpa [hasSignedPair, hvk, Bool.eq_false_iff] using hnot
      · simp [hvk]
    · rfl

private theorem sigMonitorInv_onInput_pollVerify {checkSigner : Bool} {s : SigMonitorState}
    (hs : SigMonitorInv checkSigner s) :
    SigMonitorInv checkSigner (SigMonitorState.input 1 .pollVerify s).2 := by
  have hk := sigMonitorInv_keep hs (hs.sig.onInput 1 .pollVerify) hs.corrupt rfl
  simp only [SigMonitorState.input, ↓reduceIte]
  cases hv : s.sig.verifyOut with
  | none => exact hk
  | some b =>
    cases hl : s.lastVerify with
    | none => rw [hl] at hk; exact hk
    | some req =>
      rcases req with ⟨pk, msg, sig⟩
      obtain ⟨hf', hi', hc'⟩ := pollVerify_flags_false hs (hs.last hl hv)
      refine ⟨hs.sig.onInput 1 _, hs.corrupt, fun _ _ _ _ hL hV =>
        hs.last (hl.trans (by simpa using hL)) hV, fun _ _ _ _ hm => ?_, hf', hi', hc'⟩
      rcases List.mem_cons.1 hm with heq | hold
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj heq; exact hs.last hl hv
      · exact hs.seen hold

private theorem sigMonitorInv_onInput {checkSigner : Bool} (i : Fin 2) (x : SigInput)
    {s : SigMonitorState} (hs : SigMonitorInv checkSigner s) :
    SigMonitorInv checkSigner (SigMonitorState.input i x s).2 := by
  by_cases hi : i = 0
  · subst hi
    exact sigMonitorInv_keep hs (hs.sig.onInput 0 x) hs.corrupt
      (sigSlots_onInput_verifyOut_of_ne s.sig 0 x (Or.inl (by decide)))
  · have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    cases x with
    | pollVerify => exact sigMonitorInv_onInput_pollVerify hs
    | verify pk' msg' sig' =>
      simp only [SigMonitorState.input, ↓reduceIte]
      split_ifs with hp
      · exact ⟨hs.sig.onInput 1 _, hs.corrupt, fun _ _ _ _ hL => by simp at hL,
          hs.seen, hs.forged, hs.inconsistent, hs.incomplete⟩
      · exact sigMonitorInv_keep hs (hs.sig.onInput 1 _) hs.corrupt
          (by simp [fsigOnInput, SigSlots.onInput, SigSlots.onVerifier,
            show s.sig.pendingVerify ≠ none by simpa using hp])
    | keyGen | pollKey | sign _ | pollSign =>
      exact sigMonitorInv_keep hs (hs.sig.onInput 1 _) hs.corrupt (sigSlots_onInput_verifyOut_of_ne
        s.sig 1 _ (Or.inr fun _ _ _ h => by cases h))

private theorem sigMonitorInv_onBackdoor {checkSigner : Bool} (q : SigBackQ)
    {s : SigMonitorState} (hs : SigMonitorInv checkSigner s) :
    SigMonitorInv checkSigner (SigMonitorState.backdoor false q s).2 := by
  cases q with
  | deliverVerify ok =>
    cases hp : s.sig.pendingVerify with
    | none => simpa [SigMonitorState.backdoor, fsigOnBackdoor, hp] using hs
    | some req =>
      rcases req with ⟨pk', msg', sig'⟩
      refine ⟨hs.sig.onBackdoor _, fun hc1 => (fsigOnBackdoor_signerCorrupt _ s.sig).trans
        (hs.corrupt hc1), fun pk msg sig b hL hV => ?_, fun _ _ _ _ hm =>
        hs.sig.settled_onBackdoor (hs.seen hm) _, hs.forged, hs.inconsistent, hs.incomplete⟩
      simp only [SigMonitorState.backdoor, Option.some.injEq, Prod.mk.injEq,
        fsigOnBackdoor, hp] at hL hV
      rcases hL with ⟨rfl, rfl, rfl⟩
      subst hV; exact SigState.settled_deliverVerify hp ok
  | pollKeyGen | deliverKeyGen _ | pollSign | deliverSign _ | pollVerify =>
    exact sigMonitorInv_keep hs (hs.sig.onBackdoor _)
      (fun hc1 => (fsigOnBackdoor_signerCorrupt _ s.sig).trans (hs.corrupt hc1))
      (fsigOnBackdoor_verifyOut _ (fun _ h => by cases h) s.sig)
      fun _ _ _ _ hm => hs.sig.settled_onBackdoor hm _

private theorem sigMonitorInv_execMachine {AdvQ AdvR : Type} (ev : SigSecurityEvent)
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hev : ev = .forgery → (0 : Fin 2) ∉ C)
    (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {b : Bool} (hb : b ∈ (sigEventGame false ev A C z Z κ).support) :
    b = false := by
  dsimp only [sigEventGame] at hb
  supp_cases hb with ⟨st₀, hst₀, ⟨out, ⟨stA₁, s₁⟩⟩, hrun, rfl⟩
  have hP₀ := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, fsigMonitor] at hP₀
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP₀
  have hInitInv : SigMonitorInv (decide (ev = .forgery)) st₀.2 := ⟨hP₀ ▸ SigState.inv_init _,
    fun hcs => by rw [hP₀]; simp [hev (of_decide_eq_true hcs)], fun _ _ _ _ h => by simp [hP₀] at h,
    fun _ _ _ _ h => by simp [hP₀] at h, fun _ => by simp [hP₀], by simp [hP₀], by simp [hP₀]⟩
  have hFinInv : SigMonitorInv (decide (ev = .forgery)) s₁ := by
    refine execMachine_invariant_of_mem_support_runFrom (fsigMonitor false).toProtocol A κ C
      (fun a b => SigMonitorInv _ a → SigMonitorInv _ b) (fun _ h => h)
      (fun hab hbc h => hbc (hab h)) (fun q₀ s₀ r hr => ?_) (Z κ z) st₀ hrun hInitInv
    rcases q₀ with ⟨i, x⟩ | q₀ <;> dsimp only [IdealFunctionality.toProtocol, fsigMonitor,
        StateT.run, ProbOracleComp.sample_pure] at hr <;>
      rw [Machine.closeEval_pure] at hr <;> erw [PMF.mem_support_pure_iff] at hr <;> subst hr
    · exact fun h => sigMonitorInv_onInput i x h
    · exact fun h => sigMonitorInv_onBackdoor q₀ h
  cases ev <;>
    first | exact hFinInv.forged rfl | exact hFinInv.inconsistent | exact hFinInv.incomplete

/-- Every monitored failure event under `fsigMonitor false` has exact distribution `PMF.pure false`
(assuming honest signer `0 ∉ C` for `.forgery`). -/
theorem sigEventGame_eq_pure_false {AdvQ AdvR : Type} (ev : SigSecurityEvent)
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hev : ev = .forgery → (0 : Fin 2) ∉ C)
    (z : List Bool) (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ) :
    sigEventGame false ev A C z Z κ = PMF.pure false := by
  have ht : sigEventGame false ev A C z Z κ true = 0 :=
    (PMF.apply_eq_zero_iff _ true).2 fun hb =>
      Bool.false_ne_true (sigMonitorInv_execMachine ev A hev Z κ z hb).symm
  have hf : sigEventGame false ev A C z Z κ false = 1 := by
    simpa [ht] using (sigEventGame false ev A C z Z κ).tsum_coe
  ext b; cases b <;> simp [ht, hf]

/-- **Concrete `0`-error unforgeability of `fsig`.** Whenever signer `0 ∉ C`, verifier `1` never
accepts an unsigned message under `fsig`'s registered key, for every adversary `A`, environment `Z`,
and resource predicate `Within`. -/
theorem fsig_unforgeable_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 SigInput SigOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (sigEventGame false .forgery A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [sigEventGame_eq_pure_false .forgery A (fun _ => h0) z Z κ, Game.succProbability]

/-- **Concrete `0`-error verdict consistency of `fsig`.** For every adversary `A`, corruption set
`C`, environment `Z`, and resource predicate `Within`, two `pollVerify` observations on the same
`(pk, msg, sig)` triple never disagree. -/
theorem fsig_consistent_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 SigInput SigOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (sigEventGame false .inconsistency A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [sigEventGame_eq_pure_false .inconsistency A (fun h => by cases h) z Z κ,
      Game.succProbability]

/-- **Concrete `0`-error completeness of `fsig`.** For every adversary `A`, corruption set `C`,
environment `Z`, and resource predicate `Within`, verifier `1` never rejects a delivered signature
`(sig, msg)` under the registered key. -/
theorem fsig_complete_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 SigInput SigOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (sigEventGame false .incompleteness A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    simp [sigEventGame_eq_pure_false .incompleteness A (fun h => by cases h) z Z κ,
      Game.succProbability]

/-! ### Sharpness: omitting unforgeability (`acceptAll = true`, `sigForgeAttack`) -/

/-- Five-query environment against `fsigMonitor true` at `C = ∅`: triggers `keyGen`, delivers
`[false]` on the backdoor, submits `.verify [false] [true] []`, delivers verdict `true`, and
polls `pollVerify`. -/
def sigForgeAttack :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.verify [false] [true] [])
    let _ ← queryAdv (.inr (.deliverVerify true))
    let _ ← queryParty 1 .pollVerify
    pure true

/-- `sigForgeAttack` makes at most `5` oracle queries. -/
theorem sigForgeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (sigForgeAttack κ z).IsQueryBounded 5 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Evaluating `sigEventGame` against the dummy adversary collapses `execMachine` directly to
running `Z` against `corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C)`. -/
theorem sigEventGame_dummyAdversary (acceptAll : Bool) (ev : SigSecurityEvent)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR)) (κ : ℕ) :
    sigEventGame acceptAll ev (dummyAdversary 2 _ _) C z Z κ =
      (Machine.closeEval ((corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C)).runFrom
        (Z κ z) { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } })).map
        fun res => res.2.event ev := by
  dsimp only [sigEventGame]
  let M₁ := execMachine (fsigMonitor acceptAll).toProtocol (dummyAdversary 2 _ _) κ C
  let s₀ : SigMonitorState := { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } }
  let st₀ : M₁.State := (PUnit.unit, s₀)
  have hinit : ProbComp.eval M₁.init = PMF.pure st₀ := by
    simp [M₁, execMachine, Machine.comp, dummyAdversary, liftAdversary, Machine.liftRight,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, fsigMonitor, st₀, s₀]
  have hinter :
      (M₁.runFrom (Z κ z) st₀ >>= fun x => pure (SigMonitorState.event x.2.2 ev)) =
        ((corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C)).runFrom (Z κ z) s₀ >>=
          fun res => pure (SigMonitorState.event res.2 ev)) := by
    refine Machine.runFrom_intertwine M₁
      (corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C))
      (fun _ => True) (fun st₁ st₂ => st₁.2 = st₂) (Z κ z)
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      st₀ s₀ rfl
      (fun x => pure (SigMonitorState.event x.2.2 ev))
      (fun res => pure (SigMonitorState.event res.2 ev))
      (fun _ _ _ h => h ▸ rfl) fun q s₁' s₂' k₁ k₂ _ hR hk => ?_
    rcases q with ⟨i, x⟩ | q'
    · by_cases hi : i ∈ C
      · rw [execMachine_handle_inl_of_mem _ _ _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
        simp [StateT.run_pure, hk _ _ _ hR]
      · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi,
          corruptRouter_handle_inl_of_notMem _ _ hi, bind_map_left, hR]
        exact bind_congr fun (p : Option SigOutput × SigMonitorState) =>
          hk p.1 (s₁'.1, p.2) p.2 rfl
    · have hhand : (M₁.handle (.inr q')).run s₁' =
          (fun (p : RoutedNetR SigOutput SigBackR × SigMonitorState) => (p.1, (s₁'.1, p.2))) <$>
            ((corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C)).handle
              (.inr q')).run s₂' := by
        rw [execMachine_handle_inr]
        change _ <$> (corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C)).runFrom
            (Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
              ((fun a => (a, s₁'.1)) <$> ProbOracleComp.query q')) s₁'.2 = _
        erw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
          Machine.runFrom_query, Functor.map_map, hR]
        rfl
      erw [hhand, bind_map_left]
      exact bind_congr fun (p : RoutedNetR SigOutput SigBackR × SigMonitorState) =>
        hk p.1 (s₁'.1, p.2) p.2 rfl
  change ((ProbComp.eval M₁.init).bind fun st =>
      (Machine.closeEval (M₁.runFrom (Z κ z) st)).map fun x => x.2.2.event ev) =
    (Machine.closeEval ((corruptRouter C ((fsigMonitor acceptAll).toProtocol κ C)).runFrom
      (Z κ z) s₀)).map fun res => res.2.event ev
  rw [hinit, PMF.pure_bind, ← Machine.closeEval_map, ← Machine.closeEval_map]
  exact (congrArg Machine.closeEval (bind_pure_comp _ _).symm).trans
    ((congrArg Machine.closeEval hinter).trans (congrArg Machine.closeEval (bind_pure_comp _ _)))

/-- Against the unsound variant `acceptAll = true` (at `C = ∅`), `sigForgeAttack` succeeds with
probability `1`. -/
theorem succProbability_sigForgeAttack_acceptAll (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (sigEventGame true .forgery (dummyAdversary 2 _ _) ∅ z sigForgeAttack κ) = 1 := by
  let F := fsigMonitor true
  have step : ∀ {α : Type} {q} {s : SigMonitorState}
      {v : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR) q × SigMonitorState}
      (h : ((corruptRouter (∅ : Finset (Fin 2)) (F.toProtocol κ ∅)).handle q).run s = pure v)
      (cont : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR) q → ProbOracleComp _ α),
      Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
        (ProbOracleComp.query q >>= cont) s) =
        Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom (cont v.1) v.2) :=
    fun h cont => Machine.closeEval_runFrom_query_pure _ _ _ _ _ cont (congrArg Machine.closeEval h)
  have hl := F.corruptRouter_handle_inl_run_pure κ (∅ : Finset (Fin 2))
    (onIn := SigMonitorState.input) fun _ _ _ => rfl
  have hr := F.corruptRouter_handle_inr_run_pure κ (∅ : Finset (Fin 2))
    (onIn := SigMonitorState.input) (onBack := SigMonitorState.backdoor true)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  have hgame : sigEventGame true .forgery (dummyAdversary 2 _ _) ∅ z sigForgeAttack κ =
      PMF.pure true := by
    rw [sigEventGame_dummyAdversary]
    dsimp only [sigForgeAttack]
    erw [step (hl 0 .keyGen _) _,
      step (hr (.inr (.deliverKeyGen [false])) _) _,
      step (hl 1 (.verify [false] [true] []) _) _,
      step (hr (.inr (.deliverVerify true)) _) _,
      step (hl 1 .pollVerify _) _,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [F, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor, SigMonitorState.event,
      fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier,
      fsigOnBackdoor, SigState.acceptsKey, hasAcceptedPk, hasSignedMsg, routedPure_inr]
  simp [hgame, Game.succProbability]

end Cslib.Crypto.Protocols.UC
