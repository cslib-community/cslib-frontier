/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Concrete Zero-Error Security and Sharpness for `fpke`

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
* **Sharpness against a plaintext-leaking backdoor (`fpkeLeakyChallenge`, `pkeConfAttack`):**
  exposing raw `pending1` on `.readPending1` yields a `4`-query distinguisher `pkeConfAttack`
  achieving advantage `1` for `1 ≤ κ`, refuting `Game.IndistinguishableWithin` below `1` for any
  `Within` admitting `pkeConfAttack`.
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
* `Cslib.Crypto.Protocols.UC.fpkeLeakyChallenge`, `Cslib.Crypto.Protocols.UC.pkeConfAttack`:
  plaintext-leaking backdoor variant and explicit `4`-query distinguisher.
* `Cslib.Crypto.Protocols.UC.PKECorrectAdv`, `Cslib.Crypto.Protocols.UC.pkeDecCorrectProgram`,
  `Cslib.Crypto.Protocols.UC.pkeDecCorrectGame`: adaptive UC PKE decryption-correctness game.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fpkeChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fpkeChallenge_indistinguishableWithin`: zero-error plaintext hiding
  of `fpkeChallenge` whenever `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.pkeConfAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pkeConfAttack_fpkeLeaky`,
  `Cslib.Crypto.Protocols.UC.advantage_pkeConfAttack_fpkeLeaky`: sharpness break with advantage `1`
  (composing directly with `Game.IndistinguishableWithin.not_of_lt`).
* `Cslib.Crypto.Protocols.UC.execMachine_fpke_mem_support_table_lookup`,
  `Cslib.Crypto.Protocols.UC.fpke_decCorrect_succWithin`: first-write-wins table preservation and
  unconditional zero-error decryption correctness of `fpke` for any static corruption set `C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*, J. Cryptol.
  24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14): background for `fpke`; all
  concrete bounds and separations here are original to this library.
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
    rcases s.pending0 with _ | (_ | _)
    · rfl
    · rfl
    · dsimp only; split_ifs <;> rfl
  | readPending1 =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]
    rcases s.pending1 with _ | ⟨_, _⟩
    · rfl
    · dsimp only; split_ifs <;> rfl
  | deliverKeyGen _ =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]; split_ifs <;> rfl
  | deliverEncrypt _ =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]
    rcases s.pending1 with _ | ⟨_, _⟩ <;> rfl
  | deliverDecrypt _ =>
    dsimp only [fpke, fpkeOnBackdoorPure, StateT.run]
    rcases s.pending0 with _ | (_ | _) <;> rfl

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

private def PKEChallengeRel (dummy : ℕ → List Bool → List Bool) (s₀ s₁ : PKEState) : Prop :=
  s₀.secParam = s₁.secParam ∧ s₀.decryptorCorrupt = false ∧ s₁.decryptorCorrupt = false ∧
    s₀.pk = s₁.pk ∧ s₀.pending0 = s₁.pending0 ∧ s₀.ready0 = s₁.ready0 ∧
    s₀.ready1 = s₁.ready1 ∧
    (match s₀.pending1, s₁.pending1 with
     | none, none => True
     | some (pk₀, m₀), some (pk₁, m₁) =>
       pk₀ = pk₁ ∧ (m₀ = m₁ ∨ (s₀.pk = some pk₀ ∧ dummy s₀.secParam m₀ = dummy s₀.secParam m₁))
     | _, _ => False) ∧
    ∀ c, (s₀.table.lookup c).map (dummy s₀.secParam) =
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
  · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · rcases r0₀ with _ | (_ | c | _)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
    · exact ⟨congrArg (fun x => some (PKEOutput.plaintext x)) (htbl c),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · rcases p1₀ with _ | _ <;> rcases p1₁ with _ | _ <;> (try exact False.elim hp1)
    · split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, .inl rfl⟩, htbl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · rcases p1₀ with _ | _ <;> rcases p1₁ with _ | _ <;> (try exact False.elim hp1)
    · rename_i pk' m₀ m₁
      rw [Option.isNone_none, Bool.true_and]
      cases hc : (pk₀ == some pk' && validMsg κ m₀ && validMsg κ m₁ &&
          dummy κ m₀ == dummy κ m₁)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩
      · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc ⊢
        exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, .inr ⟨hc.1.1.1, by dsimp only; exact hc.2⟩⟩, htbl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  · exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩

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
  | readPending0 =>
    rcases p0₀ with _ | (_ | c) <;> dsimp only [fpkeOnBackdoorPure] <;> first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
      | (simp only [hsome c]; split_ifs <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩)
  | deliverDecrypt _ =>
    rcases p0₀ with _ | (_ | c) <;> dsimp only [fpkeOnBackdoorPure] <;> first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
      | (rw [hsome c]; split_ifs <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩)
  | readPending1 =>
    rcases p1₀ with _ | ⟨pkₐ, a⟩ <;> rcases p1₁ with _ | ⟨pk_b, b⟩ <;> (try exact False.elim hp1)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩
    · dsimp only [PKEChallengeRel] at hp1
      rcases hp1 with ⟨rfl, rfl | ⟨hpk, hd⟩⟩ <;> dsimp only [fpkeOnBackdoorPure]
      · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, .inl rfl⟩, htbl⟩
      · split_ifs with h1
        · exact ⟨congrArg (fun m => PKEBackR.pending1 (some (pkₐ, m))) hd,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, .inr ⟨hpk, hd⟩⟩, htbl⟩
        · exact False.elim (h1 (by simp [hpk]))
  | deliverKeyGen pk =>
    dsimp only [fpkeOnBackdoorPure]
    split_ifs with hk
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by rcases p1₀ with _ | ⟨_, _⟩ <;> rcases p1₁ with _ | ⟨_, _⟩ <;> simp_all, htbl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩
  | deliverEncrypt c =>
    rcases p1₀ with _ | ⟨pkₐ, a⟩ <;> rcases p1₁ with _ | ⟨pk_b, b⟩ <;> (try exact False.elim hp1)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩
    · dsimp only [PKEChallengeRel] at hp1
      rcases hp1 with ⟨rfl, rfl | ⟨hpk, hd⟩⟩ <;> dsimp only [fpkeOnBackdoorPure]
      · split_ifs <;> first
          | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, hins a a (.inl rfl) c⟩
          | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, htbl⟩
      · split_ifs with h1
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, hins a b (.inr hd) c⟩
        · exact False.elim (h1 (by simp [hpk]))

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
  have step : ∀ {m₀ m₁ : ProbOracleComp OracleSpec.empty _}
      {p₀ p₁ : _ × PKEState}, m₀ = pure p₀ → m₁ = pure p₁ →
      p₀.1 = p₁.1 ∧ PKEChallengeRel dummy p₀.2 p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
    exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  have hl b i x s :
      ((corruptRouter C ((fpkeChallenge validMsg dummy b).toProtocol κ C)).handle
        (.inl (i, x))).run s =
        pure (if i ∈ C then (none, s) else PKEState.challengeInput validMsg dummy b i x s) :=
    (fpkeChallenge validMsg dummy b).corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x s
  have hr b q' s :
      ((corruptRouter C ((fpkeChallenge validMsg dummy b).toProtocol κ C)).handle
        (.inr q')).run s =
        pure (routedPure C (PKEState.challengeInput validMsg dummy b) (fpkeOnBackdoorPure dummy)
          q' s) :=
    (fpkeChallenge validMsg dummy b).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fpke_onBackdoor_eq_pure validMsg dummy) q' s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · exact step (hl false i x s₀) (hl true i x s₁)
        ⟨by simp only [hi, ↓reduceIte], by simp only [hi, ↓reduceIte]; exact hrel⟩
    · have hin := hrel.input validMsg dummy i x
      exact step (hl false i x s₀) (hl true i x s₁)
        ⟨by simp only [hi, ↓reduceIte, hin.1], by simp only [hi, ↓reduceIte]; exact hin.2⟩
  · by_cases hi : i ∈ C
    · have hin := hrel.input validMsg dummy i x
      exact step (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁)
        ⟨by simp only [routedPure_inl, hi, ↓reduceIte, hin.1],
          by simp only [routedPure_inl, hi, ↓reduceIte]; exact hin.2⟩
    · exact step (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁)
        ⟨by simp only [routedPure_inl, hi, ↓reduceIte],
          by simp only [routedPure_inl, hi, ↓reduceIte]; exact hrel⟩
  · have hbk := hrel.backdoor dummy q
    exact step (hr false (.inr q) s₀) (hr true (.inr q) s₁)
      ⟨by simp only [routedPure_inr, hbk.1], by simp only [routedPure_inr]; exact hbk.2⟩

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

/-! ### Sharpness against a plaintext-leaking backdoor (`fpkeLeakyChallenge`, `pkeConfAttack`) -/

/-- `Machine.closeEval_runFrom_query_pure` for a deterministic machine step. -/
private theorem closeEval_runFrom_query_of_pure {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {q : ι} {s : M.State} {v : E q × M.State}
    (h : (M.handle q).run s = pure v) (cont : E q → ProbOracleComp E α) :
    Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval (M.runFrom (cont v.1) v.2) :=
  Machine.closeEval_runFrom_query_pure M q s v.1 v.2 cont (congrArg Machine.closeEval h)

/-- Broken variant of `fpkeChallenge` whose `.readPending1` backdoor exposes the full pending
plaintext in `pending1` instead of applying `dummy`. -/
@[expose] def fpkeLeakyChallenge (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) :
    IdealFunctionality 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpke validMsg dummy).init
  onInput := (fpkeChallenge validMsg dummy b).onInput
  onBackdoor q s :=
    match q with
    | .readPending1 => pure (.pending1 s.pending1, s)
    | _ => (fpke validMsg dummy).onBackdoor q s

/-- Explicit `4`-query distinguisher against `fpkeLeakyChallenge`: triggers key generation,
delivers key `[]`, submits challenge pair `(0^κ, 1^κ)` under `[]`, reads `pending1`, and compares
the leaked plaintext against `0^κ`. -/
@[expose] def pkeConfAttack :
    Environment 2 PKEChallengeInput PKEOutput (RoutedNetQ 2 PKEChallengeInput PKEBackQ)
      (RoutedNetR PKEOutput PKEBackR) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen []))
    let _ ← queryParty 1 (.encryptPair [] (List.replicate κ false) (List.replicate κ true))
    let r ← queryAdv (.inr .readPending1)
    pure <| decide (r = .inr (.pending1 (some ([], List.replicate κ false))))

/-- `pkeConfAttack` makes at most `4` oracle queries per execution. -/
theorem pkeConfAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (pkeConfAttack κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Exact evaluation of `pkeConfAttack` against `fpkeLeakyChallenge` and the dummy adversary at
`C = ∅`: outputs `true` in world `false`, and in world `true` outputs `true` iff `κ = 0`. -/
theorem eval_exec_pkeConfAttack_fpkeLeaky {validMsg : ℕ → List Bool → Bool}
    {dummy : ℕ → List Bool → List Bool} {κ : ℕ}
    (hv0 : validMsg κ (List.replicate κ false) = true)
    (hv1 : validMsg κ (List.replicate κ true) = true)
    (hdum : dummy κ (List.replicate κ false) = dummy κ (List.replicate κ true))
    (b : Bool) (z : List Bool) :
    (exec (fpkeLeakyChallenge validMsg dummy b).toProtocol (dummyAdversary 2 _ _) ∅
      pkeConfAttack κ z).eval = PMF.pure (!b || decide (κ = 0)) := by
  let F := fpkeLeakyChallenge validMsg dummy b
  let onBack : PKEBackQ → PKEState → PKEBackR × PKEState := fun q s =>
    match q with
    | .readPending1 => (.pending1 s.pending1, s)
    | _ => fpkeOnBackdoorPure dummy q s
  have hbk : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s) := fun q s => by
    cases q with
    | readPending1 => rfl
    | _ =>
      dsimp only [F, fpkeLeakyChallenge]
      exact fpke_onBackdoor_eq_pure validMsg dummy _ s
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  erw [ProbComp.eval_pure, PMF.pure_bind,
    closeEval_runFrom_query_of_pure _
      (F.corruptRouter_handle_inl_run_pure κ ∅ (fun _ _ _ => rfl) _ _ _),
    closeEval_runFrom_query_of_pure _
      (F.corruptRouter_handle_inr_run_pure κ ∅ (fun _ _ _ => rfl) hbk _ _),
    closeEval_runFrom_query_of_pure _
      (F.corruptRouter_handle_inl_run_pure κ ∅ (fun _ _ _ => rfl) _ _ _),
    closeEval_runFrom_query_of_pure _
      (F.corruptRouter_handle_inr_run_pure κ ∅ (fun _ _ _ => rfl) hbk _ _),
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  cases b <;>
    simp [F, onBack, fpkeLeakyChallenge, fpkeChallenge, PKEState.challengeInput,
      fpkeOnBackdoorPure, routedPure_inr, hv0, hv1, hdum, List.replicate_inj]

/-- For `1 ≤ κ`, `pkeConfAttack` distinguishes `fpkeLeakyChallenge` worlds with advantage `1`. -/
theorem advantage_pkeConfAttack_fpkeLeaky {validMsg : ℕ → List Bool → Bool}
    {dummy : ℕ → List Bool → List Bool} {κ : ℕ} (hκ : 1 ≤ κ)
    (hv0 : validMsg κ (List.replicate κ false) = true)
    (hv1 : validMsg κ (List.replicate κ true) = true)
    (hdum : dummy κ (List.replicate κ false) = dummy κ (List.replicate κ true))
    (z : List Bool) :
    advantage (fpkeLeakyChallenge validMsg dummy false).toProtocol
      (fpkeLeakyChallenge validMsg dummy true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ pkeConfAttack κ z = 1 := by
  rw [advantage, eval_exec_pkeConfAttack_fpkeLeaky hv0 hv1 hdum,
    eval_exec_pkeConfAttack_fpkeLeaky hv0 hv1 hdum]
  simp [Game.advantage, Game.succProbability, Nat.ne_of_gt hκ]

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
  · have hstep : (((fpke validMsg dummy).toProtocol κ C).handle (.inl (i, x))).run s₀ =
        pure (fpkeOnInputPure validMsg i x s₀) :=
      (congrArg ProbOracleComp.sample (fpke_onInput_eq_pure validMsg dummy i x s₀)).trans
        (ProbOracleComp.sample_pure _)
    rw [hstep] at hr
    erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    cases hr
    by_cases hi : i = 0 <;> cases x <;> dsimp only [fpkeOnInputPure] <;>
      simp only [hi, ↓reduceIte] <;> (try split_ifs) <;> try exact fun h => h
    rcases s₀.ready0 with _ | (_ | _ | _) <;> exact fun h => h
  · have hstep : (((fpke validMsg dummy).toProtocol κ C).handle (.inr q)).run s₀ =
        pure (fpkeOnBackdoorPure dummy q s₀) :=
      (congrArg ProbOracleComp.sample (fpke_onBackdoor_eq_pure validMsg dummy q s₀)).trans
        (ProbOracleComp.sample_pure _)
    rw [hstep] at hr
    erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    cases hr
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
      rcases s₀.pending1 with _ | ⟨pk', m'⟩
      · exact fun h => h
      · dsimp only
        split_ifs
        · exact fun h => lookup_insertTableIfAbsent_of_some h c' m'
        · exact fun h => h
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

private theorem queriesSatisfy_liftNet {n : ℕ} {In Out Q R α : Type}
    (p : ProbOracleComp (netSpec Q R) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun (_ : Fin n × In) => False) (fun (_ : Q) => True)))
      (liftNet (n := n) (In := In) (Out := Out) p) := by
  induction p using OracleComp.induction with
  | pure a =>
    rw [liftNet, Machine.liftRightProgram_pure]
    exact OracleComp.QueriesSatisfy.pure _
  | query_bind q _ ih =>
    rcases q with k | q <;>
    · dsimp only [liftNet, Machine.liftRightProgram]
      erw [OracleComp.interpret_bind, OracleComp.interpret_query]
      exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih _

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
  let M := execMachine (fpke validMsg dummy).toProtocol A κ C
  let P := (fpke validMsg dummy).toProtocol κ C
  refine Machine.mem_support_closeEval_runFrom_invariant M
    (Sum.elim (fun _ => False) (fun _ => True)) (fun a b => Q a.2 → Q b.2)
    (fun _ h => h) (fun h₁₂ h₂₃ h => h₂₃ (h₁₂ h)) (liftNet p)
    (queriesSatisfy_liftNet p)
    st₀ hx (fun q st y hq hy hQ => ?_) hs
  rcases q with ⟨i, inp⟩ | a
  · exact False.elim hq
  · erw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨⟨⟨r, sA''⟩, sP''⟩, hz, hy⟩
    have hp := congrArg Prod.snd hy
    dsimp only at hp
    rw [← hp]
    refine Machine.mem_support_closeEval_runFrom_invariant (corruptRouter C P)
      (Sum.elim (fun _ => False) (fun _ => True))
      (fun a b => Q a → Q b) (fun _ h => h) (fun h₁₂ h₂₃ h => h₂₃ (h₁₂ h))
      (liftNet (((A κ C).handle a).run st.1))
      (queriesSatisfy_liftNet _) st.2 hz ?_ hQ
    intro q s₀ r₀ hq hr₀
    rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | bq⟩
    · exact False.elim hq
    · by_cases hi : i ∈ C
      · exfalso; fin_cases i <;> [exact h0 hi; exact h1 hi]
      · rw [corruptRouter_handle_inr_inl_of_notMem C P hi, StateT.run_pure,
          Machine.mem_support_closeEval_pure] at hr₀
        subst hr₀
        exact fun h => h
    · rw [corruptRouter_handle_inr_inr] at hr₀
      erw [StateT.run_map, Machine.mem_support_closeEval_map] at hr₀
      rcases hr₀ with ⟨r₁, hr₁, rfl⟩
      dsimp only [corruptRouter] at s₀ r₁ hr₁
      have hstep : (P.handle (.inr bq)).run s₀ = pure (fpkeOnBackdoorPure dummy bq s₀) :=
        (congrArg ProbOracleComp.sample (fpke_onBackdoor_eq_pure validMsg dummy bq s₀)).trans
          (ProbOracleComp.sample_pure _)
      rw [hstep] at hr₁
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr₁
      cases hr₁
      exact fun h => hBack bq s₀ h

private theorem runFrom_queryParty_fpke {AdvQ AdvR : Type}
    {validMsg : ℕ → List Bool → Bool} {dummy : ℕ → List Bool → List Bool}
    {A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : PKEInput)
    (st : (execMachine (fpke validMsg dummy).toProtocol A κ C).State) :
    (execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom (queryParty i x) st =
      pure ((fpkeOnInputPure validMsg i x st.2).1,
        (st.1, (fpkeOnInputPure validMsg i x st.2).2)) := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ A κ C hi]
  exact congrArg (Functor.map fun p => (p.1, st.1, p.2))
    ((congrArg ProbOracleComp.sample (fpke_onInput_eq_pure validMsg dummy i x st.2)).trans
      (ProbOracleComp.sample_pure _))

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
  rcases hs with ⟨hsec, hcor, hp1, hr1, htb, ⟨hpk, hr0, hp0⟩ | ⟨pk, hpk, hr0, hp0⟩⟩
  · cases q with
    | readPending0 | readPending1 | deliverEncrypt _ | deliverDecrypt _ =>
      simp [PKEKeyInv, fpkeOnBackdoorPure, hsec, hcor, hp1, hr1, htb, hpk, hr0, hp0]
    | deliverKeyGen pk' =>
      simp only [fpkeOnBackdoorPure, hpk, hp0, Option.isNone_none, beq_self_eq_true,
        Bool.and_self, ↓reduceIte]
      exact ⟨hsec, hcor, hp1, hr1, htb, .inr ⟨pk', rfl, rfl, rfl⟩⟩
  · cases q with
    | deliverKeyGen _ =>
      simp [PKEKeyInv, fpkeOnBackdoorPure, hsec, hcor, hp1, hr1, htb, hpk, hr0, hp0]
    | readPending0 | readPending1 | deliverEncrypt _ | deliverDecrypt _ =>
      simp [PKEKeyInv, fpkeOnBackdoorPure, hsec, hcor, hp1, hr1, htb, hpk, hr0, hp0]

private theorem fpkeOnBackdoorPure_encInv (dummy : ℕ → List Bool → List Bool) {κ : ℕ}
    {pk m : List Bool} (q : PKEBackQ) {s : PKEState} (hs : PKEEncInv κ pk m s) :
    PKEEncInv κ pk m (fpkeOnBackdoorPure dummy q s).2 := by
  rcases hs with ⟨hsec, hcor, hpk, hp0, hr0, ⟨hp1, hr1, htb⟩ | ⟨c, hp1, hr1, htb⟩⟩
  · cases q with
    | readPending0 | readPending1 | deliverKeyGen _ | deliverDecrypt _ =>
      simp [PKEEncInv, fpkeOnBackdoorPure, hsec, hcor, hpk, hp0, hr0, hp1, hr1, htb]
    | deliverEncrypt c' =>
      have ht : (!s.decryptorCorrupt && (s.pk == some pk)) = true := by simp [hcor, hpk]
      simp only [fpkeOnBackdoorPure, hp1, ht, ↓reduceIte]
      exact ⟨hsec, hcor, hpk, hp0, hr0,
        .inr ⟨c', rfl, rfl, by simp [htb, insertTableIfAbsent]⟩⟩
  · cases q with
    | deliverKeyGen _ =>
      simp [PKEEncInv, fpkeOnBackdoorPure, hsec, hcor, hpk, hp0, hr0, hp1, hr1, htb]
    | readPending0 | readPending1 | deliverEncrypt _ | deliverDecrypt _ =>
      simp [PKEEncInv, fpkeOnBackdoorPure, hsec, hcor, hpk, hp0, hr0, hp1, hr1, htb]

private theorem fpkeOnBackdoorPure_decInv (dummy : ℕ → List Bool → List Bool)
    {pk c m : List Bool} (q : PKEBackQ) {s : PKEState} (hs : PKEDecInv pk c m s) :
    PKEDecInv pk c m (fpkeOnBackdoorPure dummy q s).2 := by
  cases q with
  | readPending0 | deliverKeyGen _ | deliverDecrypt _ =>
    rcases hs with ⟨hcor, htb, ⟨hp0, hr0⟩ | ⟨hp0, hr0⟩⟩ <;>
      simp [PKEDecInv, fpkeOnBackdoorPure, hcor, htb, hp0, hr0]
  | readPending1 =>
    rcases h1 : s.pending1 with _ | ⟨_, _⟩ <;> simp only [fpkeOnBackdoorPure, h1] <;>
      (try split_ifs) <;> exact hs
  | deliverEncrypt c' =>
    rcases hs with ⟨hcor, htb, harm⟩
    rcases h1 : s.pending1 with _ | ⟨pk', m'⟩ <;> simp only [fpkeOnBackdoorPure, h1] <;>
      (try split_ifs) <;>
      first
      | exact ⟨hcor, htb, harm⟩
      | exact ⟨hcor, lookup_insertTableIfAbsent_of_some htb c' m', harm⟩

private theorem mem_support_closeEval_pure_fst {ι α : Type} {E : ι → Type}
    {M : Machine OracleSpec.empty E} {a a' : α} {s s' : M.State}
    (h : (a', s') ∈ (Machine.closeEval (M.runFrom (pure a) s)).support) : a' = a := by
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

private theorem pkeDecCorrect_decrypt_false {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR)
    (pk m c : List Bool) (st : (execMachine (fpke validMsg dummy).toProtocol A κ C).State)
    (hst : PKEDecInv pk c m (fpkeOnInputPure validMsg 0 (.decrypt c) st.2).2)
    {b : Bool} {stFin : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hb : (b, stFin) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
      (do
        let _ ← queryParty 0 (.decrypt c)
        liftNet (adv.deliverDecrypt κ z c)
        let decOut ← queryParty 0 .poll
        match decOut with
        | some (.plaintext m?) => return decide (m? ≠ some m)
        | _ => return false) st)).support) :
    b = false := by
  simp only [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨⟨_, st₁⟩, hdec, ⟨_, st₂⟩, hdelDec, ⟨decOut, st₃⟩, hdecPoll, hfin⟩
  erw [runFrom_queryParty_fpke h0 (.decrypt c) st, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at hdec; cases hdec
  have hDec : PKEDecInv pk c m st₂.2 :=
    mem_support_execMachine_fpke_liftNet validMsg dummy A κ h0 h1 (PKEDecInv pk c m)
      (fun q _ hs => fpkeOnBackdoorPure_decInv dummy q hs) (adv.deliverDecrypt κ z c) hst hdelDec
  erw [runFrom_queryParty_fpke h0 .poll st₂, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at hdecPoll; cases hdecPoll
  rcases hDec with ⟨_, htb, ⟨_, hr0⟩ | ⟨_, hr0⟩⟩
  · simp only [fpkeOnInputPure, hr0] at hfin; exact mem_support_closeEval_pure_fst hfin
  · simp only [fpkeOnInputPure, hr0, htb] at hfin
    simpa using mem_support_closeEval_pure_fst hfin

private theorem pkeDecCorrect_enc_false {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR)
    (pk m : List Bool) (hmval : validMsg κ m = true)
    (st : (execMachine (fpke validMsg dummy).toProtocol A κ C).State)
    (hCh4 : PKEKeyInv κ st.2 ∧ st.2.pk = some pk ∧ st.2.pending0 = none)
    {b : Bool} {stFin : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hb : (b, stFin) ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
      (do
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
        | _ => return false) st)).support) :
    b = false := by
  simp only [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨⟨_, st₅⟩, henc, ⟨_, st₆⟩, hdelEnc, ⟨ctOut, st₇⟩, hctPoll, hafter⟩
  erw [runFrom_queryParty_fpke h1 (.encrypt pk m) st, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at henc
  cases henc
  have hEnc6 : PKEEncInv κ pk m st₆.2 := by
    refine mem_support_execMachine_fpke_liftNet validMsg dummy A κ h0 h1 (PKEEncInv κ pk m)
      (fun q _ hs => fpkeOnBackdoorPure_encInv dummy q hs) (adv.deliverEncrypt κ z) ?_ hdelEnc
    rcases hCh4 with ⟨⟨hsec4, hcor4, hp1', hr1', htb', ⟨hpk', _⟩ | ⟨w, hleft, hr0', _⟩⟩, hpk4, hp0'⟩
    · simp [hpk4] at hpk'
    · have hweq : w = pk := Option.some.inj (hleft.symm.trans hpk4)
      subst hweq
      simp [PKEEncInv, fpkeOnInputPure, hsec4, hcor4, hpk4, hp0', hr0', hp1', hr1', htb', hmval]
  erw [runFrom_queryParty_fpke h1 .poll st₆, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at hctPoll
  cases hctPoll
  rcases hEnc6 with ⟨_, hcor6, hpk6, hp0_6, hr0_6, ⟨_, hr1_6, _⟩ | ⟨c, hp1_6, hr1_6, htb6⟩⟩
  · simp only [fpkeOnInputPure, hr1_6] at hafter; exact mem_support_closeEval_pure_fst hafter
  · simp only [fpkeOnInputPure, hr1_6] at hafter
    exact pkeDecCorrect_decrypt_false validMsg dummy A h0 h1 z adv pk m c _
      (by simp [PKEDecInv, fpkeOnInputPure, hcor6, hpk6, hp0_6, hr0_6, htb6]) hafter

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
  simp only [pkeDecCorrectProgram, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨_, st₁⟩, hkg, ⟨_, st₂⟩, hdelKg, ⟨pkOut, st₃⟩, hpkPoll, hafter⟩
  erw [runFrom_queryParty_fpke h0 .keyGen st₀, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at hkg
  cases hkg
  have hKey2 : PKEKeyInv κ st₂.2 :=
    mem_support_execMachine_fpke_liftNet validMsg dummy A κ h0 h1 (PKEKeyInv κ)
      (fun q _ hs => fpkeOnBackdoorPure_keyInv dummy q hs) (adv.deliverKeyGen κ z)
      (by simp [PKEKeyInv, hP0, fpkeOnInputPure]) hdelKg
  erw [runFrom_queryParty_fpke h0 .poll st₂, Machine.closeEval_pure,
    PMF.mem_support_pure_iff] at hpkPoll
  cases hpkPoll
  rcases hKey2 with ⟨hsec2, hcor2, hp1_2, hr1_2, htb2, ⟨_, hr0_2, _⟩ | ⟨pk, hpk2, hr0_2, hp0_2⟩⟩
  · simp only [fpkeOnInputPure, hr0_2] at hafter; exact mem_support_closeEval_pure_fst hafter
  · simp only [fpkeOnInputPure, hr0_2] at hafter
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hafter
    rcases hafter with ⟨⟨m, st₄⟩, hmsg, hafter⟩
    have hCh4 : PKEKeyInv κ st₄.2 ∧ st₄.2.pk = some pk ∧ st₄.2.pending0 = none :=
      mem_support_execMachine_fpke_liftNet validMsg dummy A κ h0 h1
        (fun s => PKEKeyInv κ s ∧ s.pk = some pk ∧ s.pending0 = none)
        (fun q _ ⟨hk, hp, hp0⟩ =>
          ⟨fpkeOnBackdoorPure_keyInv dummy q hk,
            by rcases hk with ⟨_, _, hp1, _, _, _⟩; cases q <;> simp_all [fpkeOnBackdoorPure],
            by rcases hk with ⟨_, _, hp1, _, _, _⟩; cases q <;> simp_all [fpkeOnBackdoorPure]⟩)
        (adv.chooseMsg κ z pk) ⟨⟨hsec2, hcor2, hp1_2, hr1_2, htb2, .inr ⟨pk, hpk2, hr0_2, hp0_2⟩⟩,
          hpk2, hp0_2⟩ hmsg
    dsimp only at hafter
    split_ifs at hafter with hval
    · exact mem_support_closeEval_pure_fst hafter
    · exact pkeDecCorrect_enc_false validMsg dummy A h0 h1 z adv pk m
        (Bool.eq_true_of_not_eq_false (by simpa using hval)) st₄ hCh4 hafter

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
  simp only [pkeDecCorrectProgram, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨_, st₁⟩, _, ⟨_, st₂⟩, _, ⟨pkOut, st₃⟩, hpkPoll, hafter⟩
  rcases hC with h0 | h1
  · erw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C h0, StateT.run_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hpkPoll
    cases hpkPoll; exact mem_support_closeEval_pure_fst hafter
  · cases pkOut with
    | none => exact mem_support_closeEval_pure_fst hafter
    | some out =>
      cases out with
      | ciphertext _ | plaintext _ => exact mem_support_closeEval_pure_fst hafter
      | publicKey pk =>
        erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hafter
        rcases hafter with ⟨⟨m, st₄⟩, _, hafter⟩
        dsimp only at hafter
        split_ifs at hafter
        · exact mem_support_closeEval_pure_fst hafter
        · simp only [Machine.runFrom_bind, Machine.closeEval_bind,
            PMF.mem_support_bind_iff] at hafter
          rcases hafter with ⟨⟨_, _⟩, _, ⟨_, st₆⟩, _, ⟨ctOut, _⟩, hctPoll, hafter⟩
          erw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C h1, StateT.run_pure,
            Machine.closeEval_pure, PMF.mem_support_pure_iff] at hctPoll
          cases hctPoll; exact mem_support_closeEval_pure_fst hafter

private theorem pkeDecCorrectProgram_support_false {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (pkeDecCorrectGame (fpke validMsg dummy).toProtocol validMsg A C z adv κ).support) :
    b = false := by
  change b ∈ (Machine.closeEval ((execMachine _ A κ C).link _)).support at hb
  erw [Machine.link, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hmap⟩
  rw [Machine.closeEval_map, PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨⟨b', stFin⟩, hprog, rfl⟩
  erw [Machine.closeEval_sample] at hst₀
  have hP0 := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, fpke] at hP0
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP0
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact pkeDecCorrectProgram_support_false_corrupt validMsg dummy A (.inl h0) z adv hprog
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact pkeDecCorrectProgram_support_false_corrupt validMsg dummy A (.inr h1) z adv hprog
    · exact pkeDecCorrectProgram_support_false_honest validMsg dummy A h0 h1 z adv
        (by rwa [decide_eq_false h0] at hP0) hprog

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
  have hzero :
      (pkeDecCorrectGame (fpke validMsg dummy).toProtocol validMsg A C z adv κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (pkeDecCorrectProgram_support_false validMsg dummy A C z adv κ hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

end Cslib.Crypto.Protocols.UC
