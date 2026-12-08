/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete zero-error bounds for the ideal authenticated-encryption functionality `fae`

This module is **original library infrastructure** (no cited theorem): two characterizations of the
ideal functionality `fae`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption`) with no corrupted party
(`C = ∅`), stated as resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds
with error `0`, each with a two-query sharpness witness against a broken variant. Nothing here
concerns a real protocol; the computational realization of `faeFixedLen` is in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE`.

* **Length-only adversary view (`exec_faeChallenge_eq`).** `faeChallenge validMsg b` is a
  left-or-right wrapper around `fae validMsg`, and it is *not* `fae`: sender `0` offers a pair of
  valid equal-length messages of which the one selected by `b` is sent, and a plaintext delivered
  to receiver `1` is replaced by the all-`false` word of the same length. Without that
  replacement the environment reads the challenge bit off the receiver's output. The theorem says
  that the backdoor of `fae` and the lengths seen by the parties do not depend on the message
  contents; it is not a confidentiality statement about an encryption scheme.
* **Plaintext integrity (`aeForgeGame_eq_pure_false`).** `faeForge validMsg false` is `fae validMsg`
  instrumented with the list of plaintexts accepted from sender `0` and a flag raised when
  receiver `1` outputs a plaintext outside that list. The flag is never raised.
* **Sharpness.** `aeConfAttack` has advantage `1` (for `1 ≤ κ`) once the backdoor returns the
  pending plaintext (`faeLeakyChallenge`), and `aeForgeAttack` raises the flag with probability `1`
  once `deliverRecv` hands its payload to the receiver unchecked (`faeForge validMsg true`).
  Callers refute a bound below `1` with `Game.IndistinguishableWithin.not_of_lt` and
  `Game.SuccWithin.not_of_lt`.

## Scope and model conventions

The statements live in the static-corruption, pull-port typed execution model of
`CslibFrontier.Crypto.Protocols.UC.Execution`. The zero-error bounds hold for every adversary and
environment, so they hold for every resource predicate `Within`; they carry no running-time
content. The query bounds on the two attacks are `ProbOracleComp.IsQueryBounded`, which counts
oracle queries and leaves local computation unbounded (#6043). `aeForgeGame` takes an environment
that talks to the routed network port directly; an adversary in front of that port is modelled as
part of the environment (`absorbAdversary`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEChallengeInput`, `Cslib.Crypto.Protocols.UC.AEState.challengeInput`,
  `Cslib.Crypto.Protocols.UC.faeChallenge`: the left-or-right wrapper around `fae`.
* `Cslib.Crypto.Protocols.UC.faeLeakyChallenge`, `Cslib.Crypto.Protocols.UC.aeConfAttack`: the
  plaintext-leaking variant and its two-query distinguisher.
* `Cslib.Crypto.Protocols.UC.AEForgeState`, `Cslib.Crypto.Protocols.UC.faeForge`,
  `Cslib.Crypto.Protocols.UC.aeForgeGame`: `fae` instrumented with accepted plaintexts, and its
  forgery game.
* `Cslib.Crypto.Protocols.UC.aeForgeAttack`: the two-query forger against unauthenticated delivery.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_faeChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_faeChallenge`: the two worlds of `faeChallenge`
  have equal executions at `C = ∅`, hence error `0` for every `Within`.
* `Cslib.Crypto.Protocols.UC.aeForgeGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.succWithin_aeForgeGame`: no forgery against `fae` at `C = ∅`, hence
  error `0` for every `Within`.
* `Cslib.Crypto.Protocols.UC.aeConfAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_aeConfAttack_faeLeaky`: two queries, advantage `1` for
  `1 ≤ κ`.
* `Cslib.Crypto.Protocols.UC.aeForgeAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_aeForgeAttack_acceptAll`: two queries, forgery
  probability `1`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Length-only adversary view of `fae` (`faeChallenge`) -/

/-- Party inputs of `faeChallenge`: sender `0` submits a challenge pair `(m₀, m₁)` and receiver `1`
polls. -/
inductive AEChallengeInput : Type
  /-- Sender `0` offers `m₀` (sent in world `false`) and `m₁` (sent in world `true`). -/
  | sendPair (m₀ m₁ : List Bool)
  /-- Receiver `1` polls its ready slot. -/
  | poll
  deriving DecidableEq, Repr

/-- Party-port transition of `faeChallenge validMsg b`, built from `AEState.input`: a pair of valid
equal-length messages is forwarded as `AEInput.send` of the message selected by `b` (any other pair
is ignored), and a `poll` reply `received m?` is replaced by `received` of the all-`false` word of
the same length. -/
@[expose] def AEState.challengeInput (validMsg : ℕ → List Bool → Bool) (b : Bool) (i : Fin 2)
    (x : AEChallengeInput) (s : AEState) : Option AEOutput × AEState :=
  match x with
  | .sendPair m₀ m₁ =>
    if validMsg s.secParam m₀ && validMsg s.secParam m₁ && m₀.length == m₁.length then
      AEState.input validMsg i (.send (if b then m₁ else m₀)) s
    else (none, s)
  | .poll =>
    ((AEState.input validMsg i .poll s).1.map fun
      | .received m? => .received ((m?.map List.length).map (List.replicate · false)),
      (AEState.input validMsg i .poll s).2)

/-- Left-or-right wrapper around `fae validMsg` with challenge bit `b`: the state, initial state
and backdoor are those of `fae`, and party inputs go through `AEState.challengeInput`. It is *not*
`fae`: receiver `1` learns only the length of a delivered plaintext. -/
@[expose] def faeChallenge (validMsg : ℕ → List Bool → Bool) (b : Bool) :
    IdealFunctionality 2 AEChallengeInput AEOutput AEBackQ AEBackR where
  State := AEState
  init := (fae validMsg).init
  onInput i x s := pure (AEState.challengeInput validMsg b i x s)
  onBackdoor := (fae validMsg).onBackdoor

/-- States of the two worlds of `faeChallenge` at `C = ∅`: equal up to the contents (but not the
lengths) of the pending and recorded plaintexts. -/
private def AEChallengeRel (s₀ s₁ : AEState) : Prop :=
  s₀.secParam = s₁.secParam ∧ s₀.anyCorrupt = false ∧ s₁.anyCorrupt = false ∧
    s₀.pending0.map List.length = s₁.pending0.map List.length ∧ s₀.ready1 = s₁.ready1 ∧
    ∀ c, (s₀.table.lookup c).map List.length = (s₁.table.lookup c).map List.length

private theorem AEChallengeRel.input (validMsg : ℕ → List Bool → Bool) (i : Fin 2)
    (x : AEChallengeInput) {s₀ s₁ : AEState} (h : AEChallengeRel s₀ s₁) :
    (s₀.challengeInput validMsg false i x).1 = (s₁.challengeInput validMsg true i x).1 ∧
      AEChallengeRel (s₀.challengeInput validMsg false i x).2
        (s₁.challengeInput validMsg true i x).2 := by
  obtain ⟨κ, _, p₀, r, t₀⟩ := s₀
  obtain ⟨_, _, p₁, _, t₁⟩ := s₁
  obtain ⟨rfl, rfl, rfl, hpend, rfl, htbl⟩ := h
  cases x with
  | sendPair m₀ m₁ =>
    fin_cases i <;> rcases p₀ with _ | a <;> rcases p₁ with _ | b <;>
      simp only [AEState.challengeInput, AEState.input] <;> split_ifs <;> simp_all [AEChallengeRel]
  | poll =>
    fin_cases i <;> rcases r with _ | c | m? <;>
      simp_all [AEState.challengeInput, AEState.input, AEChallengeRel, AEReady1.resolve,
        -Option.map_map]

private theorem AEChallengeRel.backdoor (validMsg : ℕ → List Bool → Bool) (q : AEBackQ)
    {s₀ s₁ : AEState} (h : AEChallengeRel s₀ s₁) :
    (s₀.backdoor validMsg q).1 = (s₁.backdoor validMsg q).1 ∧
      AEChallengeRel (s₀.backdoor validMsg q).2 (s₁.backdoor validMsg q).2 := by
  obtain ⟨κ, _, p₀, r, t₀⟩ := s₀
  obtain ⟨_, _, p₁, _, t₁⟩ := s₁
  obtain ⟨rfl, rfl, rfl, hpend, rfl, htbl⟩ := h
  have hins : ∀ a b : List Bool, a.length = b.length → ∀ c c',
      ((insertTableIfAbsent t₀ c a).lookup c').map List.length =
        ((insertTableIfAbsent t₁ c b).lookup c').map List.length := fun a b hab c c' => by
    have hsome : (t₀.lookup c).isSome = (t₁.lookup c).isSome := by
      simpa using congrArg Option.isSome (htbl c)
    rw [lookup_insertTableIfAbsent, lookup_insertTableIfAbsent, hsome]
    split_ifs <;> simp [htbl c', hab]
  cases q with
  | deliverSend c =>
    rcases p₀ with _ | a <;> rcases p₁ with _ | b <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hpend
    exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, htbl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hins a b hpend c⟩]
  | _ =>
    rcases p₀ with _ | a <;> rcases p₁ with _ | b <;> simp_all [AEState.backdoor, AEChallengeRel]

/-- **Length-only adversary view.** At `C = ∅`, every adversary `A` and environment `Z` produce
the same execution against `faeChallenge validMsg false` and `faeChallenge validMsg true`. -/
theorem exec_faeChallenge_eq (validMsg : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEChallengeInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (Z : Environment 2 AEChallengeInput AEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (faeChallenge validMsg false).toProtocol A ∅ Z κ z =
      exec (faeChallenge validMsg true).toProtocol A ∅ Z κ z := by
  rw [exec_eq_exec_dummy (faeChallenge validMsg false).toProtocol,
    exec_eq_exec_dummy (faeChallenge validMsg true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, faeChallenge, fae,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter ∅ ((faeChallenge validMsg false).toProtocol κ ∅))
    (corruptRouter ∅ ((faeChallenge validMsg true).toProtocol κ ∅))
    (fun _ => True) AEChallengeRel (absorbAdversary ∅ A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ _ _ (fun a _ _ _ => rfl)
    fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  have step : ∀ (m₀ : ProbOracleComp OracleSpec.empty _) (m₁ : ProbOracleComp OracleSpec.empty _)
      (p₀ p₁ : _ × AEState), m₀ = pure p₀ → m₁ = pure p₁ →
      p₀.1 = p₁.1 ∧ AEChallengeRel p₀.2 p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
    exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  have hl := fun b => (faeChallenge validMsg b).corruptRouter_handle_inl_run_pure κ ∅
    (onIn := AEState.challengeInput validMsg b) fun _ _ _ => rfl
  have hr := fun b => (faeChallenge validMsg b).corruptRouter_handle_inr_run_pure κ ∅
    (onIn := AEState.challengeInput validMsg b) (onBack := AEState.backdoor validMsg)
    (fun _ _ _ => rfl) fun _ _ => rfl
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · exact step _ _ _ _ (hl false i x s₀) (hl true i x s₁) (hrel.input validMsg i x)
  · exact step _ _ _ _ (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁) ⟨rfl, hrel⟩
  · exact step _ _ _ _ (hr false (.inr q) s₀) (hr true (.inr q) s₁)
      ⟨congrArg Sum.inr (hrel.backdoor validMsg q).1, (hrel.backdoor validMsg q).2⟩

/-- **Concrete `0`-error bound for `faeChallenge`.** For every adversary `A`, the two worlds of
`faeChallenge validMsg` at `C = ∅` are `Game.IndistinguishableWithin` with error `0`, for every
resource predicate `Within` on environments. -/
theorem indistinguishableWithin_faeChallenge {Resource : Type*} (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 AEChallengeInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (Within : ℕ → Resource → Environment 2 AEChallengeInput AEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (faeChallenge validMsg false).toProtocol A ∅ Z κ z).eval)
      (fun Z κ => (exec (faeChallenge validMsg true).toProtocol A ∅ Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_faeChallenge_eq validMsg A Z κ z, Game.advantage_self]

/-! ### Sharpness: a plaintext-leaking backdoor (`faeLeakyChallenge`, `aeConfAttack`) -/

/-- `Machine.closeEval_runFrom_query_pure` for an activation given as `pure v`. -/
private theorem closeEval_runFrom_query_of_pure {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {q : ι} {s : M.State} {v : E q × M.State}
    (h : (M.handle q).run s = pure v) (cont : E q → ProbOracleComp E α) :
    Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval (M.runFrom (cont v.1) v.2) :=
  Machine.closeEval_runFrom_query_pure M q s v.1 v.2 cont (congrArg Machine.closeEval h)

/-- `faeChallenge validMsg b` with a broken backdoor: `readPendingSend` returns the pending
plaintext itself even when no party is corrupted. -/
@[expose] def faeLeakyChallenge (validMsg : ℕ → List Bool → Bool) (b : Bool) :
    IdealFunctionality 2 AEChallengeInput AEOutput AEBackQ AEBackR where
  State := AEState
  init := (fae validMsg).init
  onInput := (faeChallenge validMsg b).onInput
  onBackdoor q s := pure <| match q with
    | .readPendingSend => (.pendingSend (s.pending0.map .plaintext), s)
    | q => AEState.backdoor validMsg q s

/-- Two-query environment against `faeLeakyChallenge`: sender `0` offers `(0^κ, 1^κ)`, then the
backdoor query `readPendingSend` is compared with `0^κ`. -/
def aeConfAttack :
    Environment 2 AEChallengeInput AEOutput (RoutedNetQ 2 AEChallengeInput AEBackQ)
      (RoutedNetR AEOutput AEBackR) :=
  fun κ _ => do
    let _ ← queryParty 0 (.sendPair (List.replicate κ false) (List.replicate κ true))
    let r ← queryAdv (.inr .readPendingSend)
    pure <| decide (r = .inr (.pendingSend (some (.plaintext (List.replicate κ false)))))

/-- `aeConfAttack` makes at most `2` oracle queries. -/
theorem aeConfAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (aeConfAttack κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Against the dummy adversary at `C = ∅`, `aeConfAttack` outputs `true` in world `false`, and in
world `true` it outputs `true` only at `κ = 0`, where `0^κ = 1^κ = []`. -/
theorem eval_exec_aeConfAttack_faeLeaky (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (faeLeakyChallenge (fun κ m => m.length == κ) b).toProtocol (dummyAdversary 2 _ _) ∅
      aeConfAttack κ z).eval = PMF.pure (!b || decide (κ = 0)) := by
  let F := faeLeakyChallenge (fun κ m => m.length == κ) b
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  erw [ProbComp.eval_pure, PMF.pure_bind,
    closeEval_runFrom_query_of_pure _
      (F.corruptRouter_handle_inl_run_pure κ ∅ (fun _ _ _ => rfl) _ _ _),
    closeEval_runFrom_query_of_pure _
      (F.corruptRouter_handle_inr_run_pure κ ∅ (fun _ _ _ => rfl) (fun _ _ => rfl) _ _),
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  cases b <;>
    simp [F, faeLeakyChallenge, faeChallenge, AEState.challengeInput, AEState.input, routedPure_inr,
      List.replicate_inj]

/-- For `1 ≤ κ`, `aeConfAttack` distinguishes the two worlds of
`faeLeakyChallenge (fun κ m => m.length == κ)` with advantage exactly `1`. -/
theorem advantage_aeConfAttack_faeLeaky {κ : ℕ} (hκ : 1 ≤ κ) (z : List Bool) :
    advantage (faeLeakyChallenge (fun κ m => m.length == κ) false).toProtocol
      (faeLeakyChallenge (fun κ m => m.length == κ) true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ aeConfAttack κ z = 1 := by
  rw [advantage, eval_exec_aeConfAttack_faeLeaky, eval_exec_aeConfAttack_faeLeaky]
  simp [Game.advantage, Game.succProbability, Nat.ne_of_gt hκ]

/-! ### Plaintext integrity of `fae` (`faeForge`, `aeForgeGame`) -/

/-- State of `faeForge`: an `AEState` together with the plaintexts accepted from sender `0` and a
flag recording whether receiver `1` ever output a plaintext outside that list. -/
structure AEForgeState : Type where
  /-- The underlying state of `fae`. -/
  ae : AEState
  /-- Plaintexts accepted from sender `0` so far. -/
  sent : List (List Bool) := []
  /-- Whether receiver `1` has output a plaintext not in `sent`. -/
  forged : Bool := false

/-- Party-port transition of `faeForge`: run `AEState.input`, record a plaintext accepted from
sender `0`, and raise `forged` when the reply is a plaintext that was never accepted. -/
@[expose] def AEForgeState.input (validMsg : ℕ → List Bool → Bool) (i : Fin 2) (x : AEInput)
    (s : AEForgeState) : Option AEOutput × AEForgeState :=
  let sent' := match i, x with
    | 0, .send m =>
      if s.ae.pending0.isNone && validMsg s.ae.secParam m then m :: s.sent else s.sent
    | _, _ => s.sent
  let forged' := match (AEState.input validMsg i x s.ae).1 with
    | some (.received (some m)) => s.forged || !sent'.contains m
    | _ => s.forged
  ((AEState.input validMsg i x s.ae).1,
    { ae := (AEState.input validMsg i x s.ae).2, sent := sent', forged := forged' })

/-- Backdoor transition of `faeForge`: run `AEState.backdoor`, except that with `acceptAll = true`
the query `deliverRecv c m?` hands `m?` to receiver `1` unchecked. -/
@[expose] def AEForgeState.backdoor (validMsg : ℕ → List Bool → Bool) (acceptAll : Bool)
    (q : AEBackQ) (s : AEForgeState) : AEBackR × AEForgeState :=
  match acceptAll, q with
  | true, .deliverRecv _ m? => (.ack, { s with ae := { s.ae with ready1 := some (.plaintext m?) } })
  | _, q =>
    ((AEState.backdoor validMsg q s.ae).1, { s with ae := (AEState.backdoor validMsg q s.ae).2 })

/-- `fae validMsg` instrumented with `AEForgeState`. With `acceptAll = false` its replies are those
of `fae validMsg`; `acceptAll = true` is the unauthenticated variant used for the sharpness
witness. -/
@[expose] def faeForge (validMsg : ℕ → List Bool → Bool) (acceptAll : Bool) :
    IdealFunctionality 2 AEInput AEOutput AEBackQ AEBackR where
  State := AEForgeState
  init κ C := pure { ae := { secParam := κ, anyCorrupt := decide C.Nonempty } }
  onInput i x s := pure (s.input validMsg i x)
  onBackdoor q s := pure (s.backdoor validMsg acceptAll q)

/-- Forgery game for `faeForge validMsg acceptAll` at `C = ∅`: the environment `Z` drives the party
ports and the routed network port directly, and the game outputs the final `forged` flag. By
`exec_eq_exec_dummy`, an adversary `A` with environment `Z'` is the environment
`absorbAdversary ∅ A Z'`. -/
@[expose] noncomputable def aeForgeGame (validMsg : ℕ → List Bool → Bool) (acceptAll : Bool)
    (z : List Bool)
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ)
      (RoutedNetR AEOutput AEBackR)) (κ : ℕ) : Game :=
  (Machine.closeEval
    ((corruptRouter ∅ ((faeForge validMsg acceptAll).toProtocol κ ∅)).runFrom (Z κ z)
      { ae := { secParam := κ, anyCorrupt := false } })).map fun res => res.2.forged

/-- Invariant of `faeForge validMsg false` at `C = ∅`: nothing is forged, and every pending or
recorded plaintext was accepted from sender `0`. -/
private def AEForgeInv (s : AEForgeState) : Prop :=
  s.ae.anyCorrupt = false ∧ s.forged = false ∧ (∀ m, s.ae.pending0 = some m → m ∈ s.sent) ∧
    (∀ m?, s.ae.ready1 ≠ some (.plaintext m?)) ∧ ∀ c m, s.ae.table.lookup c = some m → m ∈ s.sent

private theorem AEForgeInv.input (validMsg : ℕ → List Bool → Bool) (i : Fin 2) (x : AEInput)
    {s : AEForgeState} (h : AEForgeInv s) : AEForgeInv (s.input validMsg i x).2 := by
  obtain ⟨⟨κ, _, p, r, t⟩, sent, _⟩ := s
  obtain ⟨rfl, rfl, hp, hr, ht⟩ := h
  rcases x with m | _ <;> fin_cases i <;> rcases r with _ | c | m? <;>
    simp_all [AEForgeInv, AEForgeState.input, AEState.input, AEReady1.resolve] <;> grind

private theorem AEForgeInv.backdoor (validMsg : ℕ → List Bool → Bool) (q : AEBackQ)
    {s : AEForgeState} (h : AEForgeInv s) : AEForgeInv (s.backdoor validMsg false q).2 := by
  obtain ⟨⟨κ, _, p, r, t⟩, sent, _⟩ := s
  obtain ⟨rfl, rfl, hp, hr, ht⟩ := h
  rcases q with _ | c | ⟨c, m?⟩ <;> rcases p with _ | m <;>
    simp_all [AEForgeInv, AEForgeState.backdoor, AEState.backdoor, lookup_insertTableIfAbsent] <;>
    grind

/-- **Plaintext integrity of `fae`.** At `C = ∅`, `aeForgeGame validMsg false` is `PMF.pure false`
for every environment: receiver `1` only outputs plaintexts accepted from sender `0`. -/
theorem aeForgeGame_eq_pure_false (validMsg : ℕ → List Bool → Bool) (z : List Bool)
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ)
      (RoutedNetR AEOutput AEBackR)) (κ : ℕ) :
    aeForgeGame validMsg false z Z κ = PMF.pure false := by
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  refine (corruptRouter_invariant_of_mem_support_runFrom ∅
    ((faeForge validMsg false).toProtocol κ ∅)
    (fun a b : AEForgeState => AEForgeInv a → AEForgeInv b) (fun _ h => h)
    (fun hab hbc h => hbc (hab h)) (fun q s r hr hs => ?_) (Z κ z) _ hres
    ⟨rfl, rfl, by simp, by simp, by simp⟩).2.1
  rcases q with ⟨i, x⟩ | q
  · erw [closeEval_toProtocol_inl, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    exact hr ▸ hs.input validMsg i x
  · erw [closeEval_toProtocol_inr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    exact hr ▸ hs.backdoor validMsg q

/-- **Concrete `0`-error plaintext integrity of `fae`.** `aeForgeGame validMsg false` satisfies
`Game.SuccWithin` with error `0` for every resource predicate `Within` on environments. -/
theorem succWithin_aeForgeGame {Resource : Type*} (validMsg : ℕ → List Bool → Bool)
    (Within : ℕ → Resource → Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ)
      (RoutedNetR AEOutput AEBackR) → Prop) (z : List Bool) :
    Game.SuccWithin (aeForgeGame validMsg false z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [aeForgeGame_eq_pure_false, Game.succProbability]

/-! ### Sharpness: unauthenticated delivery (`aeForgeAttack`) -/

/-- Two-query environment against `faeForge validMsg true`: inject `deliverRecv [] (some [true])`
on the backdoor and poll receiver `1`. -/
def aeForgeAttack :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.deliverRecv [] (some [true])))
    let _ ← queryParty 1 .poll
    pure true

/-- `aeForgeAttack` makes at most `2` oracle queries. -/
theorem aeForgeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (aeForgeAttack κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Against the unauthenticated variant `acceptAll = true`, `aeForgeAttack` forges with
probability `1`. -/
theorem succProbability_aeForgeAttack_acceptAll (validMsg : ℕ → List Bool → Bool) (κ : ℕ)
    (z : List Bool) :
    Game.succProbability (aeForgeGame validMsg true z aeForgeAttack κ) = 1 := by
  let F := faeForge validMsg true
  have h : aeForgeGame validMsg true z aeForgeAttack κ = PMF.pure true := by
    dsimp only [aeForgeGame, aeForgeAttack]
    erw [closeEval_runFrom_query_of_pure _
        (F.corruptRouter_handle_inr_run_pure κ ∅ (fun _ _ _ => rfl) (fun _ _ => rfl) _ _),
      closeEval_runFrom_query_of_pure _
        (F.corruptRouter_handle_inl_run_pure κ ∅ (fun _ _ _ => rfl) _ _ _),
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [F, faeForge, AEForgeState.input, AEForgeState.backdoor, AEState.input, AEReady1.resolve,
      routedPure_inr]
  simp [h, Game.succProbability]

end Cslib.Crypto.Protocols.UC
