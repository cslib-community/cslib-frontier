/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Zero-Error Security and Decryption Correctness for `fpke`

This module provides **original library characterizations** (no cited theorem) over
`Game.IndistinguishableWithin` and `Game.SuccWithin` for the ideal two-party public-key encryption
functionality `fpke validMsg dummy`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/PKE.lean`), in the **statistical,
unbounded-local-computation, call-bounded, static-corruption, pull-based UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; oracle and coin call counts only, leaving
running time out of scope, `#6043`, `#11047`):

* **Plaintext hiding against arbitrary `1`-corruptions (`exec_fpkeChallenge_eq`,
  `fpkeChallenge_indistinguishableWithin`):** `fpkeChallenge validMsg dummy b` wraps `fpke` with a
  left-or-right `.encryptPair pk m₀ m₁` input (admitting requests when `s.pk == some pk`,
  `validMsg s.secParam m₀ = true`, `validMsg s.secParam m₁ = true`, and
  `dummy s.secParam m₀ = dummy s.secParam m₁`) and masks `.decryptTable c` poll outputs through
  `dummy`. Whenever decryptor `0` is honest (`0 ∉ C`, allowing `1 ∈ C`), both challenge worlds have
  identical execution distributions and `Game.IndistinguishableWithin` error `0` over arbitrary
  `{Resource : Type*}` and `Within`.
* **First-write-wins table immutability and decryption correctness
  (`execMachine_fpke_mem_support_table_lookup`, `fpke_decCorrect_succWithin`):** recorded entries
  `table.lookup c = some m` are preserved across `fpke` execution steps for any `C`, and in the
  honest-party decryption experiment `pkeDecCorrectGame` (for any static corruption set `C`),
  encrypting an adversary-chosen valid plaintext `m` under `pk` and decrypting the delivered
  ciphertext `c` never returns `.plaintext m?` with `m? ≠ some m` (`0`-error `Game.SuccWithin` over
  arbitrary `{Resource : Type*}` and `Within`; honest-port short-circuiting handles `0 ∈ C` or
  `1 ∈ C`, and table preservation + honest decryption handle `0 ∉ C`, `1 ∉ C`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PKEChallengeInput`,
  `Cslib.Crypto.Protocols.UC.PKEState.challengeInput`, `Cslib.Crypto.Protocols.UC.fpkeChallenge`:
  left-or-right challenge wrapper around `fpke`.
* `Cslib.Crypto.Protocols.UC.PKECorrectAdv`, `Cslib.Crypto.Protocols.UC.pkeDecCorrectProgram`,
  `Cslib.Crypto.Protocols.UC.pkeDecCorrectGame`: adaptive UC PKE decryption-correctness game.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fpkeChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fpkeChallenge_indistinguishableWithin`: zero-error plaintext hiding
  of `fpkeChallenge` whenever `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.execMachine_fpke_mem_support_table_lookup`,
  `Cslib.Crypto.Protocols.UC.fpke_decCorrect_succWithin`: first-write-wins table preservation and
  unconditional zero-error decryption correctness of `fpke` for any static corruption set `C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*, J. Cryptol.
  24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14): background for `fpke`; all
  concrete bounds here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Typed step helpers for `fpke` -/

private def fpkeOnInputPure (validMsg : ℕ → List Bool → Bool) (i : Fin 2) (x : PKEInput)
    (s : PKEState) : Option PKEOutput × PKEState :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.pk.isNone && s.pending0.isNone then (none, { s with pending0 := some .keyGen })
      else (none, s)
    | .decrypt c =>
      if s.pk.isSome && s.pending0.isNone then (none, { s with pending0 := some (.decrypt c) })
      else (none, s)
    | .poll =>
      match s.ready0 with
      | none => (none, s)
      | some (.publicKey pk) => (some (.publicKey pk), s)
      | some (.decryptTable c) => (some (.plaintext (s.table.lookup c)), s)
      | some (.plaintext m?) => (some (.plaintext m?), s)
    | .encrypt _ _ => (none, s)
  else
    match x with
    | .encrypt pk' m =>
      if s.pending1.isNone && validMsg s.secParam m then
        (none, { s with pending1 := some (pk', m) })
      else (none, s)
    | .poll => (s.ready1, s)
    | _ => (none, s)

private def fpkeOnBackdoorPure (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ)
    (s : PKEState) : PKEBackR × PKEState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decrypt c) =>
      if !s.decryptorCorrupt && (s.table.lookup c).isSome then
        (.pending0 (some .decryptRecorded), s)
      else (.pending0 (some (.decrypt c)), s)
  | .readPending1 =>
    match s.pending1 with
    | none => (.pending1 none, s)
    | some (pk', m) =>
      if !s.decryptorCorrupt && s.pk == some pk' then
        (.pending1 (some (pk', dummy s.secParam m)), s)
      else (.pending1 (some (pk', m)), s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncrypt c =>
    match s.pending1 with
    | none => (.ack, s)
    | some (pk', m) =>
      let tbl' := if !s.decryptorCorrupt && s.pk == some pk'
                  then insertTableIfAbsent s.table c m else s.table
      (.ack, { s with pending1 := none, ready1 := some (.ciphertext c), table := tbl' })
  | .deliverDecrypt m? =>
    match s.pending0 with
    | some (.decrypt c) =>
      let r0' := if !s.decryptorCorrupt && (s.table.lookup c).isSome
                 then PKEReady0.decryptTable c else PKEReady0.plaintext m?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private theorem fpke_onInput_eq_pure (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (i : Fin 2) (x : PKEInput) (s : PKEState) :
    ((fpke validMsg dummy).onInput i x).run s = pure (fpkeOnInputPure validMsg i x s) := by
  by_cases hi : i = 0 <;> cases x <;> dsimp only [fpke, fpkeOnInputPure, StateT.run] <;>
    simp only [hi, ↓reduceIte]
  all_goals first
    | (rcases s.ready0 with _ | (_ | _ | _) <;> rfl)
    | (split_ifs <;> rfl)

private theorem fpke_onBackdoor_eq_pure (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) (s : PKEState) :
    ((fpke validMsg dummy).onBackdoor q).run s = pure (fpkeOnBackdoorPure dummy q s) := by
  cases q with
  | readPending0 =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]
    rcases s.pending0 with _ | (_ | _) <;> [rfl; rfl; (dsimp only; split_ifs <;> rfl)]
  | readPending1 =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]
    rcases s.pending1 with _ | ⟨_, _⟩ <;> [rfl; (dsimp only; split_ifs <;> rfl)]
  | deliverKeyGen _ => dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]; split_ifs <;> rfl
  | deliverEncrypt _ =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]; rcases s.pending1 with _ | ⟨_, _⟩ <;> rfl
  | deliverDecrypt _ =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]; rcases s.pending0 with _ | (_ | _) <;> rfl

/-! ### Left-or-right challenge view (`fpkeChallenge`) -/

/-- Party inputs of `fpkeChallenge`: mirrors `PKEInput`, adding `encryptPair pk m₀ m₁` so
encryptor `1` can submit challenge pairs alongside regular `encrypt` requests. -/
inductive PKEChallengeInput : Type
  /-- Decryptor `0` requests key generation. -/
  | keyGen
  /-- Encryptor `1` requests a non-challenge encryption under `pk`. -/
  | encrypt (pk m : List Bool)
  /-- Encryptor `1` offers challenge plaintexts `m₀` (`false`) and `m₁` (`true`) under `pk`. -/
  | encryptPair (pk m₀ m₁ : List Bool)
  /-- Decryptor `0` requests decryption of ciphertext `c`. -/
  | decrypt (c : List Bool)
  /-- Party `0` or `1` polls its ready output slot. -/
  | poll
  deriving DecidableEq, Repr

/-- Party-port transition of `fpkeChallenge validMsg dummy b`: `encryptPair pk m₀ m₁` forwards
`m₀` or `m₁` when `s.pk == some pk`, both messages satisfy `validMsg`, and they share the same
`dummy` image; on party `0`'s `poll`, `.decryptTable c` plaintexts are masked via `dummy` so
honest decryption does not expose the challenge bit directly. -/
@[expose] def PKEState.challengeInput (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) (i : Fin 2) (x : PKEChallengeInput)
    (s : PKEState) : Option PKEOutput × PKEState :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.pk.isNone && s.pending0.isNone then (none, { s with pending0 := some .keyGen })
      else (none, s)
    | .decrypt c =>
      if s.pk.isSome && s.pending0.isNone then (none, { s with pending0 := some (.decrypt c) })
      else (none, s)
    | .poll =>
      match s.ready0 with
      | none => (none, s)
      | some (.publicKey pk) => (some (.publicKey pk), s)
      | some (.decryptTable c) =>
        (some (.plaintext ((s.table.lookup c).map (dummy s.secParam))), s)
      | some (.plaintext m?) => (some (.plaintext m?), s)
    | .encrypt _ _ | .encryptPair _ _ _ => (none, s)
  else
    match x with
    | .encrypt pk' m =>
      if s.pending1.isNone && validMsg s.secParam m then
        (none, { s with pending1 := some (pk', m) })
      else (none, s)
    | .encryptPair pk' m₀ m₁ =>
      if s.pending1.isNone && s.pk == some pk' &&
          validMsg s.secParam m₀ && validMsg s.secParam m₁ &&
          dummy s.secParam m₀ == dummy s.secParam m₁ then
        (none, { s with pending1 := some (pk', if b then m₁ else m₀) })
      else (none, s)
    | .poll => (s.ready1, s)
    | .keyGen | .decrypt _ => (none, s)

/-- Left-or-right challenge functionality around `fpke validMsg dummy` with bit `b`. -/
@[expose] def fpkeChallenge (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (b : Bool) : IdealFunctionality 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpke validMsg dummy).init
  onInput i x s := pure (PKEState.challengeInput validMsg dummy b i x s)
  onBackdoor := (fpke validMsg dummy).onBackdoor

private structure PKEChallengeRel (dummy : ℕ → List Bool → List Bool) (s₀ s₁ : PKEState) : Prop
    where
  sec : s₀.secParam = s₁.secParam
  cor₀ : s₀.decryptorCorrupt = false
  cor₁ : s₁.decryptorCorrupt = false
  pk : s₀.pk = s₁.pk
  p0 : s₀.pending0 = s₁.pending0
  r0 : s₀.ready0 = s₁.ready0
  r1 : s₀.ready1 = s₁.ready1
  p1 : match s₀.pending1, s₁.pending1 with
    | none, none => True
    | some (pk₀, m₀), some (pk₁, m₁) =>
      pk₀ = pk₁ ∧ (m₀ = m₁ ∨ (s₀.pk = some pk₀ ∧ dummy s₀.secParam m₀ = dummy s₀.secParam m₁))
    | _, _ => False
  tbl : ∀ c, (s₀.table.lookup c).map (dummy s₀.secParam) =
    (s₁.table.lookup c).map (dummy s₀.secParam)

private theorem PKEChallengeRel.input (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (i : Fin 2) (x : PKEChallengeInput) {s₀ s₁ : PKEState}
    (h : PKEChallengeRel dummy s₀ s₁) :
    (s₀.challengeInput validMsg dummy false i x).1 =
        (s₁.challengeInput validMsg dummy true i x).1 ∧
      PKEChallengeRel dummy (s₀.challengeInput validMsg dummy false i x).2
        (s₁.challengeInput validMsg dummy true i x).2 := by
  obtain ⟨κ, c₀, pk₀, p0₀, r0₀, p1₀, r1₀, t₀⟩ := s₀
  obtain ⟨κ₁, c₁, pk₁, p0₁, r0₁, p1₁, r1₁, t₁⟩ := s₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩ := h
  by_cases hi : i = 0 <;> cases x <;> dsimp only [PKEState.challengeInput] <;>
    simp only [hi, ↓reduceIte]
  case pos.poll =>
    rcases r0₀ with _ | (_ | c | _)
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
    · exact ⟨congrArg (fun x => some (PKEOutput.plaintext x)) (htbl c),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
  case neg.encrypt pk' m =>
    rcases p1₀ with _ | _ <;> rcases p1₁ with _ | _ <;> (try exact False.elim hp1)
    · split_ifs <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, htbl⟩⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
  case neg.encryptPair pk' m₀ m₁ =>
    rcases p1₀ with _ | _ <;> rcases p1₁ with _ | _ <;> (try exact False.elim hp1)
    · simp only [Option.isNone, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, .inr ⟨hc.1.1.1, by simp [hc.2]⟩⟩, htbl⟩⟩
      · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
  all_goals try split_ifs
  all_goals exact ⟨by simp, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩

private theorem PKEChallengeRel.backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ)
    {s₀ s₁ : PKEState} (h : PKEChallengeRel dummy s₀ s₁) :
    (fpkeOnBackdoorPure dummy q s₀).1 = (fpkeOnBackdoorPure dummy q s₁).1 ∧
      PKEChallengeRel dummy (fpkeOnBackdoorPure dummy q s₀).2
        (fpkeOnBackdoorPure dummy q s₁).2 := by
  obtain ⟨κ, c₀, pk₀, p0₀, r0₀, p1₀, r1₀, t₀⟩ := s₀
  obtain ⟨κ₁, c₁, pk₁, p0₁, r0₁, p1₁, r1₁, t₁⟩ := s₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩ := h
  have hsome : ∀ c, (t₀.lookup c).isSome = (t₁.lookup c).isSome := fun c => by
    simpa using congrArg Option.isSome (htbl c)
  have hins : ∀ a b : List Bool, a = b ∨ dummy κ a = dummy κ b → ∀ c c',
      ((insertTableIfAbsent t₀ c a).lookup c').map (dummy κ) =
        ((insertTableIfAbsent t₁ c b).lookup c').map (dummy κ) := fun a b hab c c' => by
    rw [lookup_insertTableIfAbsent, lookup_insertTableIfAbsent, hsome c]
    rcases hab with rfl | hd <;> (split_ifs <;> simp [htbl c', *])
  cases q with
  | readPending0 | deliverDecrypt _ =>
    rcases p0₀ with _ | (_ | c) <;> dsimp only [fpkeOnBackdoorPure] <;>
      simp only [hsome] <;> (try split_ifs) <;>
      exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
  | deliverKeyGen pk' =>
    dsimp only [fpkeOnBackdoorPure]
    split_ifs with hkd
    · refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, htbl⟩⟩
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hkd
      rcases p1₀ with _ | ⟨_, _⟩ <;> rcases p1₁ with _ | ⟨_, _⟩ <;> simp_all
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩⟩
  | readPending1 =>
    rcases p1₀ with _ | ⟨pkₐ, a⟩ <;> rcases p1₁ with _ | ⟨pk_b, b⟩ <;> (try exact False.elim hp1)
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩⟩
    · dsimp only at hp1
      rcases hp1 with ⟨rfl, rfl | ⟨hpk', hd⟩⟩ <;> dsimp only [fpkeOnBackdoorPure]
      · split_ifs <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, .inl rfl⟩, htbl⟩⟩
      · simp only [hpk', beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, hd]
        exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, .inr ⟨rfl, hd⟩⟩, htbl⟩⟩
  | deliverEncrypt c =>
    rcases p1₀ with _ | ⟨pkₐ, a⟩ <;> rcases p1₁ with _ | ⟨pk_b, b⟩ <;> (try exact False.elim hp1)
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩⟩
    · dsimp only at hp1
      rcases hp1 with ⟨rfl, rfl | ⟨hpk', hd⟩⟩ <;> dsimp only [fpkeOnBackdoorPure]
      · split_ifs
        · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, hins a a (.inl rfl) c⟩⟩
        · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩⟩
      · simp only [hpk', beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
        exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, hins a b (.inr hd) c⟩⟩

/-- **Plaintext hiding against arbitrary `1`-corruptions.** Whenever decryptor `0` is honest
(`0 ∉ C`, permitting `1 ∈ C`), every adversary `A` and environment `Z` induce identical execution
distributions against `fpkeChallenge validMsg dummy false` and `true`. -/
theorem exec_fpkeChallenge_eq (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z =
      exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fpkeChallenge validMsg dummy false).toProtocol,
    exec_eq_exec_dummy (fpkeChallenge validMsg dummy true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fpkeChallenge, fpke,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind, decide_eq_false h0]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine _ _ (fun _ => True) (PKEChallengeRel dummy)
    (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, fun _ => rfl⟩ _ _ (fun _ _ _ _ => rfl)
    fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  dsimp only [corruptRouter, IdealFunctionality.toProtocol, fpkeChallenge] at s₀ s₁
  have step {m₀ m₁ : ProbOracleComp OracleSpec.empty _} {p₀ p₁ : _ × PKEState}
      (hm₀ : m₀ = pure p₀) (hm₁ : m₁ = pure p₁)
      (hp : p₀.1 = p₁.1 ∧ PKEChallengeRel dummy p₀.2 p₁.2) : (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rcases p₀ with ⟨r, a⟩
    rcases p₁ with ⟨_, b⟩
    subst hm₀ hm₁
    have h₁ : r = _ := hp.1
    subst h₁
    exact (pure_bind _ _).trans ((hk r a b hp.2).trans (pure_bind _ _).symm)
  have hInr (b : Bool) (q : RoutedNetQ 2 PKEChallengeInput PKEBackQ) (s : PKEState) :
      ((corruptRouter C ((fpkeChallenge validMsg dummy b).toProtocol κ C)).handle (.inr q)).run s =
        pure (routedPure C (PKEState.challengeInput validMsg dummy b)
          (fpkeOnBackdoorPure dummy) q s) :=
    (fpkeChallenge validMsg dummy b).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fpke_onBackdoor_eq_pure validMsg dummy) q s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · refine step
      ((fpkeChallenge validMsg dummy false).corruptRouter_handle_inl_run_pure
        κ C (fun _ _ _ => rfl) i x s₀)
      ((fpkeChallenge validMsg dummy true).corruptRouter_handle_inl_run_pure
        κ C (fun _ _ _ => rfl) i x s₁) ?_
    dsimp only [fpkeChallenge]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact ⟨trivial, hrel⟩
    · simp only [hi, ↓reduceIte]
      exact hrel.input validMsg dummy i x
  · refine step (hInr false (.inl (i, x)) s₀) (hInr true (.inl (i, x)) s₁) ?_
    by_cases hi : i ∈ C
    · simp only [routedPure_inl, hi, ↓reduceIte]
      have hin := hrel.input validMsg dummy i x
      exact ⟨congrArg Sum.inl hin.1, hin.2⟩
    · simp only [routedPure_inl, hi, ↓reduceIte]
      exact ⟨trivial, hrel⟩
  · refine step (hInr false (.inr q) s₀) (hInr true (.inr q) s₁) ?_
    simp only [routedPure_inr]
    have hbk := hrel.backdoor dummy q
    exact ⟨congrArg Sum.inr hbk.1, hbk.2⟩

/-- **Concrete `0`-error plaintext hiding for `fpkeChallenge`.** Whenever decryptor `0 ∉ C`, the
two worlds of `fpkeChallenge validMsg dummy` are `Game.IndistinguishableWithin` with error `0`
over arbitrary `{Resource : Type*}` and `Within`. -/
theorem fpkeChallenge_indistinguishableWithin {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Within : ℕ → Resource → Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fpkeChallenge_eq validMsg dummy A h0 Z κ z, Game.advantage_self]

/-! ### Table immutability and unconditional decryption correctness for `fpke` -/

/-- **First-write-wins table preservation for `fpke`.** Across any execution of `execMachine`
for `fpke validMsg dummy` and any static corruption set `C`, a recorded entry
`table.lookup c = some m` remains `some m` on every reachable state. -/
theorem execMachine_fpke_mem_support_table_lookup (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (c m : List Bool)
    (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput AdvQ AdvR) α)
    (st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State)
    (htbl : st₀.2.table.lookup c = some m)
    {a : α} {st₁ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hx : (a, st₁) ∈
      (Machine.closeEval ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
        prog st₀)).support) :
    st₁.2.table.lookup c = some m := by
  refine execMachine_invariant_of_mem_support_runFrom (fpke validMsg dummy).toProtocol A κ C
    (fun s s' => s.table.lookup c = some m → s'.table.lookup c = some m)
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) (fun q₀ s₀ r hr => ?_) prog st₀ hx htbl
  rcases q₀ with ⟨i, x⟩ | q
  · have hce := closeEval_toProtocol_inl (fpke validMsg dummy) κ C i x s₀
    rw [fpke_onInput_eq_pure validMsg dummy i x s₀] at hce
    rw [hce] at hr
    uc_norm at hr
    supp_cases hr
    by_cases hi : i = 0 <;> cases x <;> dsimp only [fpkeOnInputPure] <;>
      simp only [hi, ↓reduceIte] <;> (try split_ifs) <;> try exact fun h => h
    rcases s₀.ready0 with _ | (_ | _ | _) <;> exact fun h => h
  · have hce := closeEval_toProtocol_inr (fpke validMsg dummy) κ C q s₀
    rw [fpke_onBackdoor_eq_pure validMsg dummy q s₀] at hce
    rw [hce] at hr
    uc_norm at hr
    supp_cases hr
    cases q with
    | readPending0 =>
      dsimp only [fpkeOnBackdoorPure]
      rcases s₀.pending0 with _ | (_ | _) <;> dsimp only <;> (try split_ifs) <;> exact fun h => h
    | readPending1 =>
      dsimp only [fpkeOnBackdoorPure]
      rcases s₀.pending1 with _ | ⟨_, _⟩ <;> dsimp only <;> (try split_ifs) <;> exact fun h => h
    | deliverKeyGen _ => dsimp only [fpkeOnBackdoorPure]; split_ifs <;> exact fun h => h
    | deliverEncrypt c' =>
      dsimp only [fpkeOnBackdoorPure]
      rcases s₀.pending1 with _ | ⟨pk', m'⟩ <;> dsimp only <;> (try split_ifs) <;>
        first | exact fun h => h | exact fun h => lookup_insertTableIfAbsent_of_some h c' m'
    | deliverDecrypt _ =>
      dsimp only [fpkeOnBackdoorPure]
      rcases s₀.pending0 with _ | (_ | _) <;> dsimp only <;> exact fun h => h

/-- Multi-stage adversary for the UC PKE decryption-correctness experiment, interacting solely on
the adversary/network port `netSpec AdvQ AdvR`. -/
structure PKECorrectAdv (AdvQ AdvR : Type) : Type where
  /-- Stage 1: deliver or interact after decryptor `0` calls `.keyGen`. -/
  deliverKeyGen : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit
  /-- Stage 2: adaptively select plaintext `m` given generated public key `pk`. -/
  chooseMsg : ℕ → List Bool → List Bool → ProbOracleComp (netSpec AdvQ AdvR) (List Bool)
  /-- Stage 3: deliver encryption after encryptor `1` submits `.encrypt pk m`. -/
  deliverEncrypt : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit
  /-- Stage 4: deliver decryption after decryptor `0` submits `.decrypt c`. -/
  deliverDecrypt : ℕ → List Bool → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit

/-- UC PKE decryption-correctness experiment: generates `pk`, has `adv` select a valid plaintext
`m`, encrypts `m` under `pk` to obtain `c`, decrypts `c` at party `0`, and returns `true` iff party
`0` outputs `.plaintext m?` with `m? ≠ some m`. -/
@[expose] def pkeDecCorrectProgram {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (adv : PKECorrectAdv AdvQ AdvR) :
    ProbOracleComp (execSpec 2 PKEInput PKEOutput AdvQ AdvR) Bool := do
  let _ ← queryParty 0 .keyGen
  liftNet (adv.deliverKeyGen κ z)
  let pkOut ← queryParty 0 .poll
  match pkOut with
  | some (.publicKey pk) =>
    let m ← liftNet (adv.chooseMsg κ z pk)
    if !validMsg κ m then return false
    let _ ← queryParty 1 (.encrypt pk m)
    liftNet (adv.deliverEncrypt κ z)
    let ctOut ← queryParty 1 .poll
    match ctOut with
    | some (.ciphertext c) =>
      let _ ← queryParty 0 (.decrypt c)
      liftNet (adv.deliverDecrypt κ z c)
      let decOut ← queryParty 0 .poll
      match decOut with
      | some (.plaintext m?) => return decide (m? ≠ some m)
      | _ => return false
    | _ => return false
  | _ => return false

/-- Evaluated UC PKE decryption-correctness game for any PKE-interface protocol `π`. -/
@[expose] noncomputable def pkeDecCorrectGame {NetQ NetR AdvQ AdvR : Type}
    (π : Protocol 2 PKEInput PKEOutput NetQ NetR) (validMsg : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput NetQ NetR AdvQ AdvR) (C : Finset (Fin 2))
    (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (pkeDecCorrectProgram validMsg κ z adv)).eval

private theorem mem_support_execMachine_fpke_liftNet {AdvQ AdvR α : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR) (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (Q : PKEState → Prop)
    (hBack : ∀ q s, Q s → Q (fpkeOnBackdoorPure dummy q s).2)
    (p : ProbOracleComp (netSpec AdvQ AdvR) α)
    {st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State} (hs : Q st₀.2)
    {x : α × (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom (liftNet p) st₀)).support) :
    Q x.2.2 := by
  have hqs {Q R β : Type} (r : ProbOracleComp (netSpec Q R) β) :
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) (Sum.elim (fun (_ : Fin 2 × PKEInput) => False) fun _ => True))
        (liftNet (n := 2) (In := PKEInput) (Out := PKEOutput) r) := by
    induction r using OracleComp.induction with
    | pure => uc_norm [liftNet]; exact .pure _
    | query_bind q _ ih =>
      rcases q with k | q <;> uc_norm [liftNet, PFunctor.FreeM.bind_eq_bind] <;>
        exact (OracleComp.QueriesSatisfy.query trivial).bind ih
  refine Machine.mem_support_closeEval_runFrom_invariant
    (execMachine (fpke validMsg dummy).toProtocol A κ C)
    (Sum.elim (fun _ => False) (fun _ => True)) (fun a b => Q a.2 → Q b.2)
    (fun _ h => h) (fun h₁₂ h₂₃ h => h₂₃ (h₁₂ h)) (liftNet p) (hqs p)
    st₀ hx (fun q st y hq hy hQ => ?_) hs
  rcases q with ⟨i, inp⟩ | a
  · exact False.elim hq
  · rw [execMachine_handle_inr (fpke validMsg dummy).toProtocol A κ C a st] at hy
    uc_norm at hy
    supp_cases hy with ⟨⟨⟨r, sA''⟩, sP''⟩, hz, rfl⟩
    refine Machine.mem_support_closeEval_runFrom_invariant
      (corruptRouter C ((fpke validMsg dummy).toProtocol κ C))
      (Sum.elim (fun _ => False) (fun _ => True))
      (fun a b => Q a → Q b) (fun _ h => h) (fun h₁₂ h₂₃ h => h₂₃ (h₁₂ h))
      (liftNet (((A κ C).handle a).run st.1)) (hqs _) st.2 hz (fun q s₀ r₀ hq hr₀ => ?_) hQ
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | bq⟩
    · exact False.elim hq
    · by_cases hi : i ∈ C
      · fin_cases i <;> [exact absurd hi h0; exact absurd hi h1]
      · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hr₀
        uc_norm at hr₀
        supp_cases hr₀
        exact fun h => h
    · rw [(fpke validMsg dummy).corruptRouter_handle_inr_run_pure κ C
        (fpke_onInput_eq_pure validMsg dummy) (fpke_onBackdoor_eq_pure validMsg dummy)
        (.inr bq) s₀] at hr₀
      uc_norm at hr₀
      supp_cases hr₀
      exact fun h => hBack bq s₀ h

private theorem mem_support_execMachine_fpke_inl_of_notMem {AdvQ AdvR : Type}
    {validMsg : ℕ → List Bool → Bool} {dummy : ℕ → List Bool → List Bool}
    {A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR} {κ : ℕ}
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : PKEInput)
    (st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State)
    {st₁ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    {out : Option PKEOutput}
    (h : (out, st₁) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
        (queryParty i x) st₀)).support) :
    out = (fpkeOnInputPure validMsg i x st₀.2).1 ∧
      st₁.2 = (fpkeOnInputPure validMsg i x st₀.2).2 := by
  uc_norm [queryParty] at h
  have heq : Machine.closeEval
      (((execMachine (fpke validMsg dummy).toProtocol A κ C).handle (.inl (i, x))).run st₀) =
      (PMF.pure ((fpkeOnInputPure validMsg i x st₀.2).1,
        (st₀.1, (fpkeOnInputPure validMsg i x st₀.2).2)) :
        PMF (Option PKEOutput × (execMachine (fpke validMsg dummy).toProtocol A κ C).State)) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fpke validMsg dummy) A κ hi x st₀).trans ?_
    rw [fpke_onInput_eq_pure validMsg dummy i x st₀.2]
    uc_norm
  have hp : (out, st₁) = ((fpkeOnInputPure validMsg i x st₀.2).1,
      (st₀.1, (fpkeOnInputPure validMsg i x st₀.2).2)) := by
    have h' := congrArg PMF.support heq ▸ h
    rw [PMF.mem_support_pure_iff] at h'
    exact h'
  exact ⟨congrArg Prod.fst hp,
    congrArg (fun p : Option PKEOutput × ((A κ C).State × PKEState) => p.2.2) hp⟩

private theorem mem_support_execMachine_fpke_inl_of_mem {AdvQ AdvR : Type}
    {validMsg : ℕ → List Bool → Bool} {dummy : ℕ → List Bool → List Bool}
    {A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR} {κ : ℕ}
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (x : PKEInput)
    (st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State)
    {st₁ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    {out : Option PKEOutput}
    (h : (out, st₁) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
        (queryParty i x) st₀)).support) :
    out = none := by
  uc_norm [queryParty] at h
  have heq : Machine.closeEval
      (((execMachine (fpke validMsg dummy).toProtocol A κ C).handle (.inl (i, x))).run st₀) =
      (PMF.pure (none, st₀) :
        PMF (Option PKEOutput × (execMachine (fpke validMsg dummy).toProtocol A κ C).State)) :=
    closeEval_execMachine_ideal_inl_of_mem (fpke validMsg dummy) A κ hi x st₀
  have h' := congrArg PMF.support heq ▸ h
  rw [PMF.mem_support_pure_iff] at h'
  exact congrArg Prod.fst h'

private def PKEKeyInv (κ : ℕ) (s : PKEState) : Prop :=
  s.secParam = κ ∧ s.decryptorCorrupt = false ∧ s.pending1 = none ∧ s.ready1 = none ∧
    s.table = [] ∧ ((s.pk = none ∧ s.ready0 = none ∧ s.pending0 = some .keyGen) ∨
      (∃ pk, s.pk = some pk ∧ s.ready0 = some (.publicKey pk) ∧ s.pending0 = none))

private def PKEEncInv (κ : ℕ) (pk m : List Bool) (s : PKEState) : Prop :=
  s.secParam = κ ∧ s.decryptorCorrupt = false ∧ s.pk = some pk ∧ s.pending0 = none ∧
    s.ready0 = some (.publicKey pk) ∧
    ((s.pending1 = some (pk, m) ∧ s.ready1 = none ∧ s.table = []) ∨
      (∃ c, s.pending1 = none ∧ s.ready1 = some (.ciphertext c) ∧ s.table.lookup c = some m))

private def PKEDecInv (pk c m : List Bool) (s : PKEState) : Prop :=
  s.decryptorCorrupt = false ∧ s.table.lookup c = some m ∧
    ((s.pending0 = some (.decrypt c) ∧ s.ready0 = some (.publicKey pk)) ∨
      (s.pending0 = none ∧ s.ready0 = some (.decryptTable c)))

private theorem fpkeOnBackdoorPure_keyInv (dummy : ℕ → List Bool → List Bool) {κ : ℕ}
    (q : PKEBackQ) {s : PKEState} (hs : PKEKeyInv κ s) :
    PKEKeyInv κ (fpkeOnBackdoorPure dummy q s).2 := by
  rcases hs with ⟨hsec, hcor, hp1, hr1, htb, ⟨hpk, hr0, hp0⟩ | ⟨pk, hpk, hr0, hp0⟩⟩ <;>
    cases q <;> simp [PKEKeyInv, fpkeOnBackdoorPure, hsec, hcor, hp1, hr1, htb, hpk, hr0, hp0]

private theorem fpkeOnBackdoorPure_encInv (dummy : ℕ → List Bool → List Bool) {κ : ℕ}
    {pk m : List Bool} (q : PKEBackQ) {s : PKEState} (hs : PKEEncInv κ pk m s) :
    PKEEncInv κ pk m (fpkeOnBackdoorPure dummy q s).2 := by
  rcases hs with ⟨hsec, hcor, hpk, hp0, hr0, ⟨hp1, hr1, htb⟩ | ⟨c, hp1, hr1, htb⟩⟩ <;>
    cases q <;>
    simp [PKEEncInv, fpkeOnBackdoorPure, hsec, hcor, hpk, hp0, hr0, hp1, hr1, htb,
      insertTableIfAbsent]

private theorem fpkeOnBackdoorPure_decInv (dummy : ℕ → List Bool → List Bool)
    {pk c m : List Bool} (q : PKEBackQ) {s : PKEState} (hs : PKEDecInv pk c m s) :
    PKEDecInv pk c m (fpkeOnBackdoorPure dummy q s).2 := by
  rcases hs with ⟨hcor, htb, harm⟩
  cases q with
  | readPending0 | deliverKeyGen _ | deliverDecrypt _ =>
    rcases harm with ⟨hp0, hr0⟩ | ⟨hp0, hr0⟩ <;>
      simp [PKEDecInv, fpkeOnBackdoorPure, hcor, htb, hp0, hr0]
  | readPending1 =>
    rcases h1 : s.pending1 with _ | ⟨_, _⟩ <;> simp only [fpkeOnBackdoorPure, h1] <;>
      (try split_ifs) <;> exact ⟨hcor, htb, harm⟩
  | deliverEncrypt c' =>
    rcases h1 : s.pending1 with _ | ⟨pk', m'⟩ <;> simp only [fpkeOnBackdoorPure, h1] <;>
      (try split_ifs) <;>
      first
        | exact ⟨hcor, htb, harm⟩
        | exact ⟨hcor, lookup_insertTableIfAbsent_of_some htb c' m', harm⟩

private theorem pkeDecCorrectProgram_support_false_honest {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR) {κ : ℕ}
    {st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hP0 : (st₀.2 : PKEState) = ⟨κ, false, none, none, none, none, none, []⟩)
    {b : Bool} {stFin : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hprog : (b, stFin) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
        (pkeDecCorrectProgram validMsg κ z adv) st₀)).support) :
    b = false := by
  have closePure {s} (h : (b, stFin) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom (pure false) s)).support) :
      b = false := by
    uc_norm at h
    supp_cases h
    rfl
  dsimp only [pkeDecCorrectProgram] at hprog
  supp_cases hprog [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨_, st₁⟩, hkg, ⟨_, st₂⟩, hdelKg, ⟨pkOut, st₃⟩, hpkPoll, hafter⟩
  obtain ⟨_, hP1⟩ := mem_support_execMachine_fpke_inl_of_notMem h0 .keyGen st₀ hkg
  have hKey2 : PKEKeyInv κ st₂.2 := mem_support_execMachine_fpke_liftNet validMsg dummy A κ h0 h1
    (PKEKeyInv κ) (fun q _ hs => fpkeOnBackdoorPure_keyInv dummy q hs)
    (adv.deliverKeyGen κ z) (by simp [PKEKeyInv, hP0, hP1, fpkeOnInputPure]) hdelKg
  obtain ⟨rfl, hP3⟩ := mem_support_execMachine_fpke_inl_of_notMem h0 .poll st₂ hpkPoll
  rcases hKey2 with ⟨hsec2, hcor2, hp1_2, hr1_2, htb2, ⟨_, hr0_2, _⟩ | ⟨pk, hpk2, hr0_2, hp0_2⟩⟩
  · simp only [fpkeOnInputPure, ↓reduceIte, hr0_2] at hafter
    exact closePure hafter
  · simp only [fpkeOnInputPure, ↓reduceIte, hr0_2] at hafter
    supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind] with ⟨⟨m, st₄⟩, hmsg, hafter⟩
    have hCh4 : PKEKeyInv κ st₄.2 ∧ st₄.2.pk = some pk :=
      mem_support_execMachine_fpke_liftNet validMsg dummy A κ h0 h1
        (fun s => PKEKeyInv κ s ∧ s.pk = some pk)
        (fun q _ ⟨hk, hp⟩ => ⟨fpkeOnBackdoorPure_keyInv dummy q hk, by
          rcases hk with ⟨_, _, hp1, _, _, _⟩
          cases q <;> simp_all [fpkeOnBackdoorPure]⟩)
        (adv.chooseMsg κ z pk) (by simp_all [PKEKeyInv, fpkeOnInputPure]) hmsg
    dsimp only at hafter
    split_ifs at hafter with hval
    · exact closePure hafter
    · supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
        with ⟨⟨_, st₅⟩, henc, ⟨_, st₆⟩, hdelEnc, ⟨ctOut, st₇⟩, hctPoll, hafter⟩
      obtain ⟨_, hP5⟩ := mem_support_execMachine_fpke_inl_of_notMem h1 (.encrypt pk m) st₄ henc
      have hEnc6 : PKEEncInv κ pk m st₆.2 := mem_support_execMachine_fpke_liftNet validMsg dummy A κ
        h0 h1 (PKEEncInv κ pk m) (fun q _ hs => fpkeOnBackdoorPure_encInv dummy q hs)
        (adv.deliverEncrypt κ z) (by
          rcases hCh4 with ⟨⟨_, _, _, _, _, ⟨_, _⟩ | ⟨_, _, _, _⟩⟩, _⟩ <;>
            simp_all [PKEEncInv, fpkeOnInputPure]) hdelEnc
      obtain ⟨rfl, hP7⟩ := mem_support_execMachine_fpke_inl_of_notMem h1 .poll st₆ hctPoll
      rcases hEnc6 with ⟨_, hcor6, hpk6, hp0_6, hr0_6, ⟨_, hr1_6, _⟩ | ⟨c, hp1_6, hr1_6, htb6⟩⟩
      · simp only [fpkeOnInputPure, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hr1_6] at hafter
        exact closePure hafter
      · simp only [fpkeOnInputPure, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hr1_6] at hafter
        supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
          with ⟨⟨_, st₈⟩, hdec, ⟨_, st₉⟩, hdelDec, ⟨decOut, st₁₀⟩, hdecPoll, hfin⟩
        obtain ⟨_, hP8⟩ := mem_support_execMachine_fpke_inl_of_notMem h0 (.decrypt c) st₇ hdec
        have hDec : PKEDecInv pk c m st₉.2 := mem_support_execMachine_fpke_liftNet validMsg dummy A
          κ h0 h1 (PKEDecInv pk c m) (fun q _ hs => fpkeOnBackdoorPure_decInv dummy q hs)
          (adv.deliverDecrypt κ z c) (by simp_all [PKEDecInv, fpkeOnInputPure]) hdelDec
        obtain ⟨rfl, _⟩ := mem_support_execMachine_fpke_inl_of_notMem h0 .poll st₉ hdecPoll
        rcases hDec with ⟨_, htb, ⟨_, hr0⟩ | ⟨_, hr0⟩⟩
        · simp only [fpkeOnInputPure, ↓reduceIte, hr0] at hfin
          exact closePure hfin
        · simp only [fpkeOnInputPure, ↓reduceIte, hr0, htb] at hfin
          uc_norm at hfin
          supp_cases hfin
          simp

private theorem pkeDecCorrectProgram_support_false_corrupt {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C)
    (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR) {κ : ℕ}
    {st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State} {b : Bool}
    {stFin : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hprog : (b, stFin) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
        (pkeDecCorrectProgram validMsg κ z adv) st₀)).support) :
    b = false := by
  have closePure {s} (h : (b, stFin) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom (pure false) s)).support) :
      b = false := by
    uc_norm at h
    supp_cases h
    rfl
  dsimp only [pkeDecCorrectProgram] at hprog
  supp_cases hprog [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨_, st₁⟩, _, ⟨_, st₂⟩, _, ⟨pkOut, st₃⟩, hpkPoll, hafter⟩
  rcases hC with h0 | h1
  · obtain rfl := mem_support_execMachine_fpke_inl_of_mem h0 .poll st₂ hpkPoll
    exact closePure hafter
  · rcases pkOut with _ | (_ | pk | _) <;> try exact closePure hafter
    supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind] with ⟨⟨m, st₄⟩, _, hafter⟩
    dsimp only at hafter
    split_ifs at hafter
    · exact closePure hafter
    · supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
        with ⟨⟨_, _⟩, _, ⟨_, st₆⟩, _, ⟨ctOut, _⟩, hctPoll, hafter⟩
      obtain rfl := mem_support_execMachine_fpke_inl_of_mem h1 .poll st₆ hctPoll
      exact closePure hafter

/-- **Concrete `0`-error decryption correctness for `fpke`.** For every adversary `A`, static
corruption set `C`, `PKECorrectAdv`, and arbitrary `{Resource : Type*}` and `Within`,
`pkeDecCorrectGame` against `fpke validMsg dummy` has violation probability `0`. -/
theorem fpke_decCorrect_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → PKECorrectAdv AdvQ AdvR → Prop) :
    Game.SuccWithin (pkeDecCorrectGame (fpke validMsg dummy).toProtocol validMsg A C z) Within
      (fun _ _ => 0) := by
  intro κ _ adv _
  suffices hzero : (pkeDecCorrectGame (fpke validMsg dummy).toProtocol validMsg A C z adv κ) true =
      0 by
    simp [Game.succProbability, hzero]
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  change true ∈ (Machine.closeEval ((execMachine _ A κ C).link _)).support at hmem
  supp_cases hmem [Machine.link, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_sample] with ⟨st₀, hst₀, ⟨b', stFin⟩, hprog, hb⟩
  have hP0 := (mem_support_execMachine_init hst₀).2
  uc_norm [IdealFunctionality.toProtocol, fpke] at hP0
  supp_cases hP0
  rcases hb with rfl
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact Bool.false_ne_true
      (pkeDecCorrectProgram_support_false_corrupt validMsg dummy A (.inl h0) z adv hprog).symm
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact Bool.false_ne_true
        (pkeDecCorrectProgram_support_false_corrupt validMsg dummy A (.inr h1) z adv hprog).symm
    · exact Bool.false_ne_true
        (pkeDecCorrectProgram_support_false_honest validMsg dummy A h0 h1 z adv
          (by rw [hP0, decide_eq_false h0]) hprog).symm

end Cslib.Crypto.Protocols.UC
