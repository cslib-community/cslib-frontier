/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# UC Public-Key Encryption: Scheme Interface, Protocol, and Simulator

This module defines the asymptotic word-level public-key encryption interface `WordPKEScheme`, the
two-party protocol `pkeProtocol` and black-box simulator `pkeSim` for `fpke` (the `cslib-frontier`
single-session, pull-port variant of plain $\mathcal{F}_{\mathrm{pke}}$), query-budget bounds for
`pkeSim`, and exact real/ideal execution equality when the decryptor `0 : Fin 2` is statically
corrupted (`eval_exec_pkeProtocol_of_mem`).

## Scope and design notes

* **Variant fidelity vs. Canetti–Herzog (Appendix B.2, Figure 14)**: `fpke` follows the UC
  framework and delayed-output conventions of [Canetti2020] (Section 7.2, p. 28:74), while
  differing observably from Canetti–Herzog Figure 14 in three respects (detailed in
  `CslibFrontier.Crypto.Protocols.UC.Functionality.PKE`): (1) first-write-wins ciphertext
  collisions retain the first plaintext instead of returning an ambiguity error; (2) `(c, m)` is
  recorded only for honest-owner (`0 ∉ C`) encryptions matching the *current* registered key
  (`pk = some pk'` at read/delivery time), while pre-registration, wrong-key, and corrupt-owner
  requests reveal `(pk', m)` on `readPending1` without recording; and (3) the backdoor answers
  pending requests individually rather than fixing formal algorithms once (arbitrary answers on
  unrecorded decryption misses, whereas `pkeSim` decrypts misses with its saved secret key).
* `WordPKEScheme` is an asymptotic (`ℕ`-indexed) bit-word interface carrying `validMsg` and `dummy`
  (matching `fpke` and `Encryption.INDCCA2On`), unlike single-parameter `Cslib.Crypto.PKE`.
* Pull-based delayed delivery (`PKENetQ` / `PKEInput.poll`) fits
  `Cslib.Crypto.Protocols.UC.Execution`. Party `0` runs `E.keyGen`, stores the marker
  `RealReady0.keyReady` (so `.deliver0` moves `keys` without copying `pk`, and `.poll` reads `pk`
  from `keys`), and defers `E.decrypt` to `.poll`; party `1` runs `E.encrypt`.
* `eval_exec_pkeProtocol_of_mem` holds for `C = {0}` and `C = {0, 1}` (the router moves party-`0`
  port access to the adversary without exposing secret keys or coins) for arbitrary `E`, needing
  neither IND-CCA nor correctness. Honest-decryptor realization (`0 ∉ C`) is left to follow-up
  work. Strict-PPT certificates for `pkeSim` and `compSim (pkeSim E) A` (with a `κ`-only state cap
  on reachable states and `max(old_len, keyGen_cap)` on all states) and a global reply bound for
  `pkeSim` only live in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Certificates`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPKEScheme`, `Cslib.Crypto.Protocols.UC.WordPKEScheme.validPair`,
  `Cslib.Crypto.Protocols.UC.WordPKEScheme.IsPPT`,
  `Cslib.Crypto.Protocols.UC.WordPKEScheme.Correct`: word-level PKE family, challenge-pair
  admissibility, uniform strict-PPT efficiency, and perfect decryption correctness.
* `Cslib.Crypto.Protocols.UC.RealPending0`, `Cslib.Crypto.Protocols.UC.RealReady0`,
  `Cslib.Crypto.Protocols.UC.RealPKEState`, `Cslib.Crypto.Protocols.UC.pkeProtocol`: two-party UC
  public-key encryption protocol for the pull-port variant.
* `Cslib.Crypto.Protocols.UC.pkeSim`: canonical black-box ideal-world simulator for `fpke`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeSim_isQueryBounded`, `Cslib.Crypto.Protocols.UC.pkeSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.pkeSim_polyBounded`: external (`≤ 2`) and total call budgets for
  `pkeSim E`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pkeProtocol_of_mem`: exact distribution equality between
  `exec (pkeProtocol E) A C Z` and
  `exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z` whenever `(0 : Fin 2) ∈ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Word-level public-key encryption scheme interface -/

/-- An asymptotic public-key encryption scheme operating on binary words (`List Bool`), bundled
with message validity `validMsg` and leakage representative `dummy` matching `fpke`. -/
structure WordPKEScheme : Type where
  /-- Probabilistic key generation `(pk, sk) ← keyGen κ`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Probabilistic encryption `c ← encrypt κ pk m`. -/
  encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic decryption `decrypt κ sk c : Option (List Bool)`. -/
  decrypt : ℕ → List Bool → List Bool → Option (List Bool)
  /-- Predicate selecting valid messages accepted by `pkeProtocol` and `fpke`. -/
  validMsg : ℕ → List Bool → Bool := fun _ _ => true
  /-- Leakage representative exposed by `fpke` for honest-key encryptions when `0 ∉ C`. -/
  dummy : ℕ → List Bool → List Bool := fun _ m => List.replicate m.length false

/-- Challenge-pair admissibility induced by `E.validMsg` and `E.dummy`: a pair `(m₀, m₁)` is
admissible when both messages are valid and share the same leakage representative `E.dummy κ`. -/
@[expose] def WordPKEScheme.validPair (E : WordPKEScheme) (κ : ℕ) (_pk m₀ m₁ : List Bool) : Bool :=
  E.validMsg κ m₀ && E.validMsg κ m₁ && decide (E.dummy κ m₀ = E.dummy κ m₁)

/-- Uniform strict-PPT efficiency and leakage-consistency properties for a `WordPKEScheme`. -/
structure WordPKEScheme.IsPPT (E : WordPKEScheme) : Prop where
  /-- `E.keyGen` is uniform strict PPT on unary `κ`. -/
  keyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen
  /-- `E.encrypt` is uniform strict PPT on `(κ, pk, m)`. -/
  encrypt : IsPPTOn (encKeyedInput encBits) encBits (fun p => E.encrypt p.1 p.2.1 p.2.2)
  /-- `E.decrypt` is computable in polynomial time on `(κ, sk, c)`. -/
  decrypt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => E.decrypt p.1 p.2.1 p.2.2)
    (encKeyedInput encBits) (encOption encBits)
  /-- `E.validMsg` is computable in polynomial time on `(κ, m)`. -/
  validMsg : ComputableInPolyTime (fun p : ℕ × List Bool => E.validMsg p.1 p.2)
    (encPair encUnary encBits) encBool
  /-- `E.dummy` is computable in polynomial time on `(κ, m)`. -/
  dummy : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
    (encPair encUnary encBits) encBits
  /-- Every valid message maps to a valid dummy representative. -/
  dummy_valid : ∀ κ m, E.validMsg κ m = true → E.validMsg κ (E.dummy κ m) = true
  /-- `E.dummy` is idempotent on valid messages. -/
  dummy_idem : ∀ κ m, E.validMsg κ m = true → E.dummy κ (E.dummy κ m) = E.dummy κ m

/-- Perfect decryption correctness of `E` on valid messages: for every key pair `(pk, sk)` in the
support of `E.keyGen κ`, every valid message `m`, and every ciphertext `c` in the support of
`E.encrypt κ pk m`, `E.decrypt κ sk c = some m`. -/
@[expose] def WordPKEScheme.Correct (E : WordPKEScheme) : Prop :=
  ∀ κ pk sk m c,
    (pk, sk) ∈ (E.keyGen κ).eval.support →
    E.validMsg κ m = true →
    c ∈ (E.encrypt κ pk m).eval.support →
    E.decrypt κ sk c = some m

/-! ### Canonical UC public-key encryption protocol -/

/-- Pending activation buffered at the decryptor (party `0`) in `pkeProtocol`. -/
inductive RealPending0 : Type
  /-- Key generation has run `(pk, sk) ← E.keyGen κ` and awaits `.deliver0`. -/
  | keyGen (keys : List Bool × List Bool)
  /-- A decryption request for ciphertext `c` awaits `.deliver0`. -/
  | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Delivered result stored at the decryptor (party `0`) in `pkeProtocol`. Storing the marker
`keyReady` instead of copying `pk` lets `.deliver0` move `keys` without duplicating `pk`. -/
inductive RealReady0 : Type
  /-- Key generation has been delivered; `.poll` reads `pk` from `RealPKEState.keys`. -/
  | keyReady
  /-- A decryption request for `c` has been delivered; `.poll` computes `E.decrypt κ sk c`. -/
  | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Private state of `pkeProtocol E`. -/
structure RealPKEState : Type where
  /-- Installed key pair `(pk, sk)` once key generation has been delivered. -/
  keys : Option (List Bool × List Bool)
  /-- Pending decryptor request awaiting `.deliver0`. -/
  pending0 : Option RealPending0
  /-- Delivered decryptor result readable via `.poll`. -/
  ready0 : Option RealReady0
  /-- Pending ciphertext produced by party `1` awaiting `.deliver1`. -/
  pending1 : Option (List Bool)
  /-- Delivered encryptor output readable via `.poll`. -/
  ready1 : Option PKEOutput
  deriving DecidableEq, Repr

/-- Two-party pull-port UC public-key encryption protocol built from `E`, targeting the
`cslib-frontier` variant `fpke` ([Canetti2020], Section 7.2, p. 28:74). Party `0` runs `E.keyGen`
and `E.decrypt`; party `1` runs `E.encrypt`. Results wait until delivery via `PKENetQ`. -/
@[expose] def pkeProtocol (E : WordPKEScheme) : Protocol 2 PKEInput PKEOutput PKENetQ Unit :=
  fun κ _ =>
  { State := RealPKEState
    init := pure ⟨none, none, none, none, none⟩
    handle := fun q s =>
      match q with
      | .inl (i, x) =>
        if i = 0 then
          match x with
          | .keyGen =>
            if s.keys.isNone && s.pending0.isNone then do
              let keys ← ProbOracleComp.sample (E.keyGen κ)
              pure (none, { s with pending0 := some (.keyGen keys) })
            else pure (none, s)
          | .decrypt c =>
            if s.keys.isSome && s.pending0.isNone then
              pure (none, { s with pending0 := some (.decrypt c) })
            else pure (none, s)
          | .poll =>
            match s.ready0 with
            | none => pure (none, s)
            | some .keyReady => pure ((s.keys.map Prod.fst).map .publicKey, s)
            | some (.decrypt c) =>
              match s.keys with
              | some (_, sk) => pure (some (.plaintext (E.decrypt κ sk c)), s)
              | none => pure (none, s)
          | .encrypt _ _ => pure (none, s)
        else
          match x with
          | .encrypt pk' m =>
            if s.pending1.isNone && E.validMsg κ m then do
              let c ← ProbOracleComp.sample (E.encrypt κ pk' m)
              pure (none, { s with pending1 := some c })
            else pure (none, s)
          | .poll => pure (s.ready1, s)
          | _ => pure (none, s)
      | .inr .deliver0 =>
        match s.pending0 with
        | some (.keyGen keys) =>
          pure ((), { s with keys := some keys, pending0 := none, ready0 := some .keyReady })
        | some (.decrypt c) =>
          pure ((), { s with pending0 := none, ready0 := some (.decrypt c) })
        | none => pure ((), s)
      | .inr .deliver1 =>
        match s.pending1 with
        | some c =>
          pure ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
        | none => pure ((), s) }

/-! ### Canonical ideal-world simulator and call budgets -/

/-- Canonical black-box ideal-world simulator for the `cslib-frontier` pull-port functionality
`fpke` ([Canetti2020], Section 7.2, p. 28:74). Holds at most one sampled key pair
`Option (List Bool × List Bool)` and answers unrecorded decryption misses using its saved secret
key. -/
@[expose] def pkeSim (E : WordPKEScheme) :
    ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) := fun κ _ =>
  { State := Option (List Bool × List Bool)
    init := pure none
    handle := fun q s =>
      match q with
      | .inl (i, x) => do
        let r ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inl (i, x))
        match r with
        | .inl o? => pure (.inl o?, s)
        | .inr _ => pure (.inl none, s)
      | .inr .deliver0 => do
        let r ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr .readPending0)
        match r with
        | .inr (.pending0 (some .keyGen)) => do
          let keys ← ProbOracleComp.sample (E.keyGen κ)
          let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
            (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverKeyGen keys.1))
          pure (.inr (), some keys)
        | .inr (.pending0 (some .decryptRecorded)) => do
          let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
            (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt none))
          pure (.inr (), s)
        | .inr (.pending0 (some (.decrypt c))) =>
          let m? := match s with | some (_, sk) => E.decrypt κ sk c | none => none
          do
            let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
              (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt m?))
            pure (.inr (), s)
        | _ => pure (.inr (), s)
      | .inr .deliver1 => do
        let r ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr .readPending1)
        match r with
        | .inr (.pending1 (some (pk', m'))) => do
          let c ← ProbOracleComp.sample (E.encrypt κ pk' m')
          let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
            (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverEncrypt c))
          pure (.inr (), s)
        | _ => pure (.inr (), s) }

/-- Every activation of `pkeSim E` makes at most `2` external calls to the ideal routed network,
regardless of how many private coins `E.keyGen` and `E.encrypt` draw. -/
theorem pkeSim_isQueryBounded (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 PKEInput PKENetQ) (s : Option (List Bool × List Bool)) :
    ProbOracleComp.IsQueryBounded (((pkeSim E κ C).handle q).run s) 2 := by
  have hq (x : RoutedNetQ 2 PKEInput PKEBackQ) :
      ProbOracleComp.IsQueryBounded
        (queryNet (NetR := RoutedNetR PKEOutput PKEBackR) x) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr x)
  rcases q with ⟨i, x⟩ | (_ | _) <;> dsimp only [pkeSim, StateT.run]
  · refine ((hq _).bind (m := 0) fun r => ?_).mono (by decide)
    rcases r with o? | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  · refine ((hq _).bind (m := 1) fun r => ?_).mono (by decide)
    rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
    · refine ((ProbOracleComp.isCostBounded_sample (fun _ => 1) _).bind (m := 1) fun keys =>
        ?_).mono (by decide)
      exact ((hq _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
    · exact ((hq _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
    · exact ((hq _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  · refine ((hq _).bind (m := 1) fun r => ?_).mono (by decide)
    rcases r with _ | (_ | (_ | ⟨_, _⟩) | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
    refine ((ProbOracleComp.isCostBounded_sample (fun _ => 1) _).bind (m := 1) fun c => ?_).mono
      (by decide)
    exact ((hq _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- Total call budget (private coins plus external queries) of `pkeSim E` given coin-draw budgets
for `E.keyGen κ` and `E.encrypt κ`. -/
theorem pkeSim_isBounded {E : WordPKEScheme} {κ tK tE : ℕ}
    (hK : (E.keyGen κ).IsQueryBounded tK)
    (hEnc : ∀ pk m, (E.encrypt κ pk m).IsQueryBounded tE) (C : Finset (Fin 2)) :
    (pkeSim E κ C).IsBounded (max tK tE + 2) := by
  have hq (x : RoutedNetQ 2 PKEInput PKEBackQ) :
      OracleComp.IsQueryBounded (queryNet (NetR := RoutedNetR PKEOutput PKEBackR) x) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr x)
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | (_ | _) <;> dsimp only [pkeSim, StateT.run]
  · refine OracleComp.IsCostBounded.mono (n := 1 + 0) ?_ (by omega)
    exact (hq _).bind fun r => by rcases r with o? | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.mono (n := 1 + (max tK tE + 1)) ?_ (by omega)
    refine (hq _).bind fun r => ?_
    rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;>
      try exact OracleComp.IsCostBounded.pure _ _
    · refine OracleComp.IsCostBounded.mono (n := tK + (1 + 0)) ?_ (by omega)
      exact (Machine.isQueryBounded_sample hK).bind fun _ =>
        (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · refine OracleComp.IsCostBounded.mono (n := 1 + 0) ?_ (by omega)
      exact (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · refine OracleComp.IsCostBounded.mono (n := 1 + 0) ?_ (by omega)
      exact (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.mono (n := 1 + (max tK tE + 1)) ?_ (by omega)
    refine (hq _).bind fun r => ?_
    rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;> try exact OracleComp.IsCostBounded.pure _ _
    refine OracleComp.IsCostBounded.mono (n := tE + (1 + 0)) ?_ (by omega)
    exact (Machine.isQueryBounded_sample (hEnc pk' m')).bind fun _ =>
      (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Polynomial total call budget for `pkeSim E` given polynomial coin-draw budgets for `E.keyGen`
and `E.encrypt`. -/
theorem pkeSim_polyBounded {E : WordPKEScheme} {pK pE : Polynomial ℕ}
    (hK : ∀ κ, (E.keyGen κ).IsQueryBounded (pK.eval κ))
    (hEnc : ∀ κ pk m, (E.encrypt κ pk m).IsQueryBounded (pE.eval κ)) :
    Adversary.PolyBounded (pkeSim E) (pK + pE + Polynomial.C 2) := fun κ C => by
  refine (pkeSim_isBounded (hK κ) (hEnc κ) C).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

/-! ### Corrupted-decryptor exact execution equality (`0 ∈ C`) -/

private theorem closeEval_runFrom_eq_runWith {ιE : Type} {S : ιE → Type} {α : Type}
    (M : Machine OracleSpec.empty S) (prog : ProbOracleComp S α) (s : M.State) :
    Machine.closeEval (M.runFrom prog s) =
      ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with k | q
    · change Machine.closeEval (M.runFrom (OracleComp.query (.inl k) >>= cont) s) =
        ProbOracleComp.runWith _ (OracleComp.query (.inl k) >>= cont) s
      rw [Machine.runFrom_bind, Machine.closeEval_bind, ProbOracleComp.runWith_bind]
      have hrw : ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
          (OracleComp.query (Sum.inl k)) s = (ProbComp.unifOracle k).map (·, s) := by
        change OracleComp.runWith _ (OracleComp.query (Sum.inl k)) s = _
        rw [OracleComp.runWith_query]
      have hstep : Machine.closeEval (M.runFrom (OracleComp.query (Sum.inl k)) s) =
          (ProbComp.unifOracle k).map (·, s) := by
        change Machine.closeEval ((M.handler (.inl k)).run s) = _
        simp only [Machine.handler, StateT.run_lift, bind_pure_comp, Machine.closeEval_map,
          Machine.closeEval_sample, ProbComp.unifFin, ProbComp.eval, OracleComp.evalWith_query]
      rw [hstep, hrw, PMF.bind_map, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun a => ih a s)
    · change Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
        ProbOracleComp.runWith _ (ProbOracleComp.query q >>= cont) s
      rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

private theorem eval_machine_run {ιE : Type} {S : ιE → Type} {α : Type}
    (M : Machine OracleSpec.empty S) (prog : ProbOracleComp S α) :
    (M.run prog).eval = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) prog s).map
        Prod.fst := by
  change Machine.closeEval (M.link prog) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    closeEval_runFrom_eq_runWith]

/-- Intermediate state deferring `E.keyGen` and `E.encrypt` coin draws to delivery time. -/
private structure DeferredPKEState : Type where
  keys : Option (List Bool × List Bool)
  pending0 : Option PKEPending0
  ready0 : Option RealReady0
  pending1 : Option (List Bool × List Bool)
  ready1 : Option PKEOutput

/-- Intermediate protocol machine deferring sampling to `deliver0` and `deliver1`. -/
private abbrev deferredPkeMachine (E : WordPKEScheme) (κ : ℕ) :
    Machine OracleSpec.empty (protocolSpec 2 PKEInput PKEOutput PKENetQ Unit) where
  State := DeferredPKEState
  init := pure ⟨none, none, none, none, none⟩
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        match x with
        | .keyGen =>
          if s.keys.isNone && s.pending0.isNone then
            pure (none, { s with pending0 := some .keyGen })
          else pure (none, s)
        | .decrypt c =>
          if s.keys.isSome && s.pending0.isNone then
            pure (none, { s with pending0 := some (.decrypt c) })
          else pure (none, s)
        | .poll =>
          match s.ready0 with
          | none => pure (none, s)
          | some .keyReady => pure ((s.keys.map Prod.fst).map .publicKey, s)
          | some (.decrypt c) =>
            match s.keys with
            | some (_, sk) => pure (some (.plaintext (E.decrypt κ sk c)), s)
            | none => pure (none, s)
        | .encrypt _ _ => pure (none, s)
      else
        match x with
        | .encrypt pk' m =>
          if s.pending1.isNone && E.validMsg κ m then
            pure (none, { s with pending1 := some (pk', m) })
          else pure (none, s)
        | .poll => pure (s.ready1, s)
        | _ => pure (none, s)
    | .inr .deliver0 =>
      match s.pending0 with
      | some .keyGen => do
        let keys ← ProbOracleComp.sample (E.keyGen κ)
        pure ((), { s with keys := some keys, pending0 := none, ready0 := some .keyReady })
      | some (.decrypt c) =>
        pure ((), { s with pending0 := none, ready0 := some (.decrypt c) })
      | none => pure ((), s)
    | .inr .deliver1 =>
      match s.pending1 with
      | some (pk', m) => do
        let c ← ProbOracleComp.sample (E.encrypt κ pk' m)
        pure ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
      | none => pure ((), s)

private noncomputable def pending0Dist (E : WordPKEScheme) (κ : ℕ) :
    Option PKEPending0 → PMF (Option RealPending0)
  | none => PMF.pure none
  | some .keyGen => (E.keyGen κ).eval.map (fun keys => some (.keyGen keys))
  | some (.decrypt c) => PMF.pure (some (.decrypt c))

private noncomputable def pending1Dist (E : WordPKEScheme) (κ : ℕ) :
    Option (List Bool × List Bool) → PMF (Option (List Bool))
  | none => PMF.pure none
  | some (pk', m) => (E.encrypt κ pk' m).eval.map some

private noncomputable def relateDeferred (E : WordPKEScheme) (κ : ℕ) (d : DeferredPKEState) :
    PMF RealPKEState :=
  (pending0Dist E κ d.pending0).bind fun p0 =>
    (pending1Dist E κ d.pending1).map fun p1 => ⟨d.keys, p0, d.ready0, p1, d.ready1⟩

private theorem deferred_to_real_protocol_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (d : DeferredPKEState) :
    (Machine.closeEval (((deferredPkeMachine E κ).handle q).run d)).bind
      (fun p => (relateDeferred E κ p.2).map (p.1, ·)) =
      (relateDeferred E κ d).bind
        (fun r => Machine.closeEval (((pkeProtocol E κ C).handle q).run r)) := by
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | keyGen =>
        rcases d with ⟨keys, p0, r0, p1, r1⟩
        cases keys with
        | none =>
          rcases p0 with _ | (_ | c)
          · simp only [deferredPkeMachine, pkeProtocol, relateDeferred, pending0Dist, StateT.run,
              Option.isNone_none, Bool.and_true, ↓reduceIte, Machine.closeEval_pure,
              Machine.closeEval_bind, Machine.closeEval_sample, PMF.map, PMF.pure_bind,
              PMF.bind_bind, Function.comp_def]
            exact PMF.bind_comm _ _ _
          · simp [deferredPkeMachine, pkeProtocol, relateDeferred, pending0Dist, StateT.run,
              PMF.map]
          · simp [deferredPkeMachine, pkeProtocol, relateDeferred, pending0Dist, StateT.run,
              PMF.map]
        | some _ =>
          rcases p0 with _ | (_ | c) <;> simp [deferredPkeMachine, pkeProtocol, relateDeferred,
            pending0Dist, StateT.run, PMF.map]
      | decrypt c =>
        rcases d with ⟨keys, p0, r0, p1, r1⟩
        cases keys <;> rcases p0 with _ | (_ | _) <;> simp [deferredPkeMachine, pkeProtocol,
          relateDeferred, pending0Dist, StateT.run, PMF.map]
      | poll =>
        rcases d with ⟨keys, p0, r0, p1, r1⟩
        rcases r0 with _ | (_ | _) <;> cases keys <;> simp [deferredPkeMachine, pkeProtocol,
          relateDeferred, StateT.run, PMF.map]
      | encrypt _ _ =>
        simp [deferredPkeMachine, pkeProtocol, relateDeferred, StateT.run, PMF.map]
    · cases x with
      | encrypt pk' m =>
        rcases d with ⟨keys, p0, r0, p1, r1⟩
        cases p1 <;> cases hv : E.validMsg κ m <;> simp [deferredPkeMachine, pkeProtocol,
          relateDeferred, pending1Dist, StateT.run, hv, PMF.map, Function.comp_def]
      | poll =>
        simp [deferredPkeMachine, pkeProtocol, relateDeferred, StateT.run, PMF.map]
      | keyGen | decrypt _ =>
        simp [deferredPkeMachine, pkeProtocol, relateDeferred, StateT.run, PMF.map]
  · rcases d with ⟨keys, p0, r0, p1, r1⟩
    rcases p0 with _ | (_ | _) <;> simp [deferredPkeMachine, pkeProtocol, relateDeferred,
      pending0Dist, StateT.run, PMF.map]
  · rcases d with ⟨keys, p0, r0, p1, r1⟩
    rcases p1 with _ | ⟨pk', m⟩ <;> simp only [deferredPkeMachine, pkeProtocol, relateDeferred,
      pending1Dist, StateT.run, Machine.closeEval_pure, Machine.closeEval_bind,
      Machine.closeEval_sample, PMF.map, PMF.pure_bind, PMF.bind_bind, Function.comp_def]
    exact PMF.bind_comm _ _ _

private theorem closeEval_corruptRouter_inr_inl_mem {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∈ C) (x : In) (s : P.State) :
    Machine.closeEval (((corruptRouter C P).handle (.inr (.inl (i, x)))).run s) =
      (Machine.closeEval ((P.handle (.inl (i, x))).run s)).map
        (fun p => (Sum.inl (β := NetR) p.1, p.2)) := by
  simp only [corruptRouter, hi, ↓reduceIte, StateT.run_map, Machine.closeEval_map]

private theorem closeEval_corruptRouter_inr_inl_notMem {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : P.State) :
    Machine.closeEval (((corruptRouter C P).handle (.inr (.inl (i, x)))).run s) =
      PMF.pure (.inl none, s) := by
  simp only [corruptRouter, hi, ↓reduceIte]
  exact Machine.closeEval_pure _

private theorem closeEval_corruptRouter_inr_inr {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (s : P.State) :
    Machine.closeEval (((corruptRouter C P).handle (.inr (.inr q))).run s) =
      (Machine.closeEval ((P.handle (.inr q)).run s)).map
        (fun p => (Sum.inr (α := Option Out) p.1, p.2)) := by
  dsimp only [corruptRouter]
  rw [StateT.run_map, Machine.closeEval_map]

private theorem deferred_to_real_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (d : DeferredPKEState) :
    (Machine.closeEval (((corruptRouter C (deferredPkeMachine E κ)).handle q).run d)).bind
      (fun p => (relateDeferred E κ p.2).map (p.1, ·)) =
      (relateDeferred E κ d).bind
        (fun r => Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run r)) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, corruptRouter_handle_inl_of_mem C _ hi]
      change (Machine.closeEval (pure (none, d))).bind _ =
        (relateDeferred E κ d).bind fun r => Machine.closeEval (pure (none, r))
      simp only [Machine.closeEval_pure, PMF.map, Function.comp_def]
      exact PMF.pure_bind _ _
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact deferred_to_real_protocol_step E κ C (.inl (i, x)) d
  · by_cases hi : i ∈ C
    · refine (congrArg (fun μ => PMF.bind μ (fun p : RoutedNetR PKEOutput Unit × DeferredPKEState =>
          (relateDeferred E κ p.2).map (p.1, ·)))
          (closeEval_corruptRouter_inr_inl_mem C (deferredPkeMachine E κ) hi x d)).trans
        (Eq.trans ?_ (congrArg (PMF.bind (relateDeferred E κ d)) (funext fun r : RealPKEState =>
          (closeEval_corruptRouter_inr_inl_mem C (pkeProtocol E κ C) hi x r).symm)))
      have h := congrArg (PMF.map (fun p => (Sum.inl (β := Unit) p.1, p.2)))
        (deferred_to_real_protocol_step E κ C (.inl (i, x)) d)
      refine (PMF.bind_map _ _ _).trans ((Eq.trans ?_ (PMF.map_bind _ _ _).symm).trans
        (h.trans (PMF.map_bind _ _ _)))
      congr 1; funext p; simp only [Function.comp_def, PMF.map_comp]
    · refine (congrArg (fun μ => PMF.bind μ (fun p : RoutedNetR PKEOutput Unit × DeferredPKEState =>
          (relateDeferred E κ p.2).map (p.1, ·)))
          (closeEval_corruptRouter_inr_inl_notMem C (deferredPkeMachine E κ) hi x d)).trans
        (Eq.trans ?_ (congrArg (PMF.bind (relateDeferred E κ d)) (funext fun r : RealPKEState =>
          (closeEval_corruptRouter_inr_inl_notMem C (pkeProtocol E κ C) hi x r).symm)))
      rw [PMF.pure_bind]
      rfl
  · refine (congrArg (fun μ => PMF.bind μ (fun p : RoutedNetR PKEOutput Unit × DeferredPKEState =>
        (relateDeferred E κ p.2).map (p.1, ·)))
        (closeEval_corruptRouter_inr_inr C (deferredPkeMachine E κ) nq d)).trans
      (Eq.trans ?_ (congrArg (PMF.bind (relateDeferred E κ d)) (funext fun r : RealPKEState =>
        (closeEval_corruptRouter_inr_inr C (pkeProtocol E κ C) nq r).symm)))
    have h := congrArg (PMF.map (fun p => (Sum.inr (α := Option PKEOutput) p.1, p.2)))
      (deferred_to_real_protocol_step E κ C (.inr nq) d)
    refine (PMF.bind_map _ _ _).trans ((Eq.trans ?_ (PMF.map_bind _ _ _).symm).trans
      (h.trans (PMF.map_bind _ _ _)))
    congr 1; funext p; simp only [Function.comp_def, PMF.map_comp]

private def deferredInv (d : DeferredPKEState) : Prop :=
  (d.pending0 = some .keyGen → d.keys = none) ∧
    (∀ c, d.pending0 = some (.decrypt c) → d.keys.isSome = true)

private def deferredReady0ToIdeal (E : WordPKEScheme) (κ : ℕ)
    (keys : Option (List Bool × List Bool)) : Option RealReady0 → Option PKEReady0
  | none => none
  | some .keyReady => (keys.map Prod.fst).map .publicKey
  | some (.decrypt c) =>
    match keys with
    | some (_, sk) => some (.plaintext (E.decrypt κ sk c))
    | none => none

private def deferredToIdeal (E : WordPKEScheme) (κ : ℕ) (d : DeferredPKEState) :
    Option (List Bool × List Bool) × PKEState :=
  (d.keys,
    { secParam := κ
      decryptorCorrupt := true
      pk := d.keys.map Prod.fst
      pending0 := d.pending0
      ready0 := deferredReady0ToIdeal E κ d.keys d.ready0
      pending1 := d.pending1
      ready1 := d.ready1
      table := [] })

private theorem deferredInv_preserve (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (d : DeferredPKEState)
    (hd : deferredInv d) (a : execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit) q)
    (d' : DeferredPKEState)
    (hmem : (a, d') ∈ (Machine.closeEval
      (((corruptRouter C (deferredPkeMachine E κ)).handle q).run d)).support) :
    deferredInv d' := by
  rcases d with ⟨keys, p0, r0, p1, r1⟩
  have hprot : ∀ (pq : (Fin 2 × PKEInput) ⊕ PKENetQ) (r : protocolSpec 2 PKEInput PKEOutput
      PKENetQ Unit pq) (t : DeferredPKEState),
      (r, t) ∈ (Machine.closeEval (((deferredPkeMachine E κ).handle pq).run
        ⟨keys, p0, r0, p1, r1⟩)).support →
      deferredInv t := by
    intro pq r t ht
    rcases pq with ⟨i, x⟩ | (_ | _)
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · cases x with
        | keyGen =>
          simp only [deferredPkeMachine, StateT.run, ↓reduceIte] at ht
          split_ifs at ht with hcond
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
            have hk : keys = none :=
              Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hcond).1
            exact ⟨fun _ => hk, fun _ h => (by cases h)⟩
          · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
        | decrypt c =>
          simp only [deferredPkeMachine, StateT.run, ↓reduceIte] at ht
          split_ifs at ht with hcond
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
            exact ⟨fun h => (by cases h), fun _ _ => (Bool.and_eq_true_iff.mp hcond).1⟩
          · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
        | poll =>
          simp only [deferredPkeMachine, StateT.run, ↓reduceIte] at ht
          rcases r0 with _ | (_ | c) <;> cases keys
          all_goals exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
        | encrypt _ _ =>
          simp only [deferredPkeMachine, StateT.run, ↓reduceIte] at ht
          exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
      · cases x with
        | encrypt pk' m =>
          simp only [deferredPkeMachine, StateT.run, one_ne_zero, ↓reduceIte] at ht
          split_ifs at ht
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
            exact hd
          · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
        | poll | keyGen | decrypt _ =>
          simp only [deferredPkeMachine, StateT.run, one_ne_zero, ↓reduceIte] at ht
          exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
    · dsimp only [deferredPkeMachine, StateT.run] at ht
      rcases p0 with _ | (_ | c)
      · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
      · obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
    · dsimp only [deferredPkeMachine, StateT.run] at ht
      rcases p1 with _ | ⟨pk', m⟩
      · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
      · obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        exact hd
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi] at hmem
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)).2 ▸ hd
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi] at hmem
      exact hprot (.inl (i, x)) a d' hmem
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hi] at hmem
      erw [StateT.run_map] at hmem
      obtain ⟨⟨r, t⟩, ht, hEq⟩ := Machine.mem_support_closeEval_map.mp hmem
      exact (Prod.mk.inj hEq).2 ▸ hprot (.inl (i, x)) r t ht
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hmem
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)).2 ▸ hd
  · simp only [corruptRouter_handle_inr_inr] at hmem
    erw [StateT.run_map] at hmem
    obtain ⟨⟨r, t⟩, ht, hEq⟩ := Machine.mem_support_closeEval_map.mp hmem
    exact (Prod.mk.inj hEq).2 ▸ hprot (.inr nq) r t ht

private theorem deferred_to_ideal_party_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : PKEInput) (d : DeferredPKEState) :
    (Machine.closeEval (((deferredPkeMachine E κ).handle (.inl (i, x))).run d)).map
      (fun p => (p.1, (deferredToIdeal E κ p.2).2)) =
      Machine.closeEval ((((fpke E.validMsg E.dummy).toProtocol κ C).handle (.inl (i, x))).run
        (deferredToIdeal E κ d).2) := by
  fin_cases i
  · cases x with
    | keyGen =>
      rcases d with ⟨keys, p0, r0, p1, r1⟩
      cases keys <;> cases p0 <;> simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke,
        deferredToIdeal, StateT.run]
    | decrypt c =>
      rcases d with ⟨keys, p0, r0, p1, r1⟩
      cases keys <;> cases p0 <;> simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke,
        deferredToIdeal, StateT.run]
    | poll =>
      rcases d with ⟨keys, p0, r0, p1, r1⟩
      rcases r0 with _ | (_ | c) <;> cases keys <;> simp [deferredPkeMachine,
        IdealFunctionality.toProtocol, fpke, deferredToIdeal, deferredReady0ToIdeal, StateT.run]
    | encrypt _ _ =>
      simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke, deferredToIdeal, StateT.run]
  · cases x with
    | encrypt pk' m =>
      rcases d with ⟨keys, p0, r0, p1, r1⟩
      cases p1 <;> cases hv : E.validMsg κ m <;> simp [deferredPkeMachine,
        IdealFunctionality.toProtocol, fpke, deferredToIdeal, StateT.run, hv]
    | poll | keyGen | decrypt _ =>
      simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke, deferredToIdeal, StateT.run]

private theorem closeEval_runFrom_liftNet {Q R α : Type}
    (M : Machine OracleSpec.empty (execSpec 2 PKEInput PKEOutput Q R))
    (prog : ProbOracleComp (netSpec Q R) α) (s : M.State) :
    Machine.closeEval (M.runFrom (liftNet prog) s) =
      ProbOracleComp.runWith
        (fun q t => Machine.closeEval ((M.handle (.inr q)).run t)) prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    change Machine.closeEval (M.runFrom (Machine.liftRightProgram _ (pure a)) s) = PMF.pure (a, s)
    rw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
  | query_bind q cont ih =>
    rcases q with k | q
    · have h1 : Machine.liftRightProgram (partySpec 2 PKEInput PKEOutput)
          (OracleComp.query (spec := probOracleSpec (netSpec Q R)) (Sum.inl k)) =
          ProbOracleComp.sample (ProbComp.unifFin k) :=
        Machine.liftRightProgram_sample _ (ProbComp.unifFin k)
      change Machine.closeEval (M.runFrom (Machine.liftRightProgram _
          (OracleComp.query (Sum.inl k) >>= cont)) s) =
        ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s
      rw [Machine.liftRightProgram_bind, h1, Machine.runFrom_bind, Machine.runFrom_sample,
        Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
        ProbOracleComp.runWith_sample_bind]
      exact bind_congr fun a => ih a s
    · change Machine.closeEval (M.runFrom (Machine.liftRightProgram _
          (ProbOracleComp.query (spec := netSpec Q R) q >>= cont)) s) =
        ProbOracleComp.runWith _ (ProbOracleComp.query (spec := netSpec Q R) q >>= cont) s
      rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
        Machine.runFrom_query, Machine.closeEval_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query]
      congr 1; funext ⟨r, t⟩; exact ih r t

private theorem pmf_map_congr_on_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  refine PMF.ext fun b => ?_
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have h0 : p a = 0 := Classical.byContradiction fun hne => ha ((PMF.mem_support_iff p a).mpr hne)
    simp [h0]

private noncomputable def fpkeNetOracle (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (C : Finset (Fin 2))
    (nq : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState) :
    PMF (RoutedNetR PKEOutput PKEBackR × PKEState) :=
  match nq with
  | .inl (i, x) =>
    if i ∈ C then
      PMF.map (fun p : Option PKEOutput × PKEState => (Sum.inl p.1, p.2))
        ((fpke validMsg dummy).onInput i x s).eval
    else PMF.pure (.inl none, s)
  | .inr q =>
    PMF.map (fun p : PKEBackR × PKEState => (Sum.inr p.1, p.2))
      ((fpke validMsg dummy).onBackdoor q s).eval

private theorem closeEval_execMachine_fpke_inr (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 PKEInput PKENetQ) (sA : Option (List Bool × List Bool)) (sP : PKEState) :
    Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle
        (.inr q)).run (sA, sP)) =
      (ProbOracleComp.runWith (fpkeNetOracle E.validMsg E.dummy C)
        (((pkeSim E κ C).handle q).run sA) sP).map (fun x => (x.1.1, x.1.2, x.2)) := by
  have h := congrArg Machine.closeEval (execMachine_handle_inr
    (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C q (sA, sP))
  refine h.trans ?_
  rw [Machine.closeEval_map, closeEval_runFrom_liftNet]
  congr 1
  have horacle : (fun nq (t : PKEState) =>
      Machine.closeEval
        (((corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).handle (.inr nq)).run t)) =
      fpkeNetOracle E.validMsg E.dummy C := by
    funext nq t
    rcases nq with ⟨i, x⟩ | q'
    · by_cases hi : i ∈ C
      · rw [closeEval_corruptRouter_inr_inl_mem C ((fpke E.validMsg E.dummy).toProtocol κ C) hi x t]
        simp only [fpkeNetOracle, hi, ↓reduceIte, IdealFunctionality.toProtocol, StateT.run,
          Machine.closeEval_sample]
        rfl
      · rw [closeEval_corruptRouter_inr_inl_notMem C
          ((fpke E.validMsg E.dummy).toProtocol κ C) hi x t]
        simp only [fpkeNetOracle, hi, ↓reduceIte]
        rfl
    · rw [closeEval_corruptRouter_inr_inr C ((fpke E.validMsg E.dummy).toProtocol κ C) q' t]
      simp only [fpkeNetOracle, IdealFunctionality.toProtocol, StateT.run,
        Machine.closeEval_sample]
      rfl
  exact congrFun (congrFun (congrArg ProbOracleComp.runWith horacle) _) sP

private theorem deferred_to_ideal_step (E : WordPKEScheme) (κ : ℕ) {C : Finset (Fin 2)}
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (d : DeferredPKEState)
    (hd : deferredInv d) :
    (Machine.closeEval (((corruptRouter C (deferredPkeMachine E κ)).handle q).run d)).map
      (fun p => (p.1, deferredToIdeal E κ p.2)) =
      Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle
        q).run (deferredToIdeal E κ d)) := by
  have hkeys : ∀ i x r t,
      (r, t) ∈ (Machine.closeEval (((deferredPkeMachine E κ).handle (.inl (i, x))).run d)).support →
      t.keys = d.keys := by
    intro i x r t ht
    rcases d with ⟨keys, p0, r0, p1, r1⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      cases x <;>
      simp only [deferredPkeMachine, StateT.run, ↓reduceIte, one_ne_zero] at ht
    all_goals try split_ifs at ht
    all_goals first
      | exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ rfl
      | (rcases r0 with _ | (_ | c) <;> cases keys <;>
          exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ rfl)
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi]
      change (Machine.closeEval (pure (none, d))).map (fun p => (p.1, deferredToIdeal E κ p.2)) =
        Machine.closeEval (pure (none, deferredToIdeal E κ d))
      simp
    · have hR := execMachine_handle_inl_of_notMem (fpke E.validMsg E.dummy).toProtocol (pkeSim E)
        κ C hi x (deferredToIdeal E κ d)
      have hL : ((corruptRouter C (deferredPkeMachine E κ)).handle (.inl (i, x))).run d =
          ((deferredPkeMachine E κ).handle (.inl (i, x))).run d :=
        congrFun (corruptRouter_handle_inl_of_notMem C (deferredPkeMachine E κ) hi x) d
      rw [hL, hR, Machine.closeEval_map, ← deferred_to_ideal_party_step E κ C i x d]
      change (Machine.closeEval (((deferredPkeMachine E κ).handle (.inl (i, x))).run d)).map
          (fun p : Option PKEOutput × DeferredPKEState => (p.1, deferredToIdeal E κ p.2)) =
        ((Machine.closeEval (((deferredPkeMachine E κ).handle (.inl (i, x))).run d)).map
          (fun p => (p.1, (deferredToIdeal E κ p.2).2))).map
          (fun p => (p.1, (deferredToIdeal E κ d).1, p.2))
      rw [PMF.map_comp]
      refine pmf_map_congr_on_support _ _ _ fun ⟨r, t⟩ ht => ?_
      simp only [Function.comp_def, deferredToIdeal, hkeys i x r t ht]
  · by_cases hi : i ∈ C
    · refine (congrArg (PMF.map (fun p : RoutedNetR PKEOutput Unit × DeferredPKEState =>
          (p.1, deferredToIdeal E κ p.2)))
          (closeEval_corruptRouter_inr_inl_mem C (deferredPkeMachine E κ) hi x d)).trans
        (Eq.trans ?_ (closeEval_execMachine_fpke_inr E κ C (.inl (i, x))
          (deferredToIdeal E κ d).1 (deferredToIdeal E κ d).2).symm)
      dsimp only [pkeSim, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      have hStep : ((fpke E.validMsg E.dummy).onInput i x (deferredToIdeal E κ d).2).eval =
          (Machine.closeEval (((deferredPkeMachine E κ).handle (.inl (i, x))).run d)).map
            (fun p => (p.1, (deferredToIdeal E κ p.2).2)) :=
        (Machine.closeEval_sample _).symm.trans (deferred_to_ideal_party_step E κ C i x d).symm
      simp only [fpkeNetOracle, hi, ↓reduceIte, hStep, PMF.map_bind, PMF.bind_map,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine pmf_map_congr_on_support _ _ _ fun ⟨r, t⟩ ht => ?_
      simp only [deferredToIdeal, hkeys i x r t ht]
    · refine (congrArg (PMF.map (fun p : RoutedNetR PKEOutput Unit × DeferredPKEState =>
          (p.1, deferredToIdeal E κ p.2)))
          (closeEval_corruptRouter_inr_inl_notMem C (deferredPkeMachine E κ) hi x d)).trans
        (Eq.trans ?_ (closeEval_execMachine_fpke_inr E κ C (.inl (i, x))
          (deferredToIdeal E κ d).1 (deferredToIdeal E κ d).2).symm)
      dsimp only [pkeSim, queryNet, StateT.run]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpkeNetOracle, hi,
        ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  · refine (congrArg (PMF.map (fun p : RoutedNetR PKEOutput Unit × DeferredPKEState =>
        (p.1, deferredToIdeal E κ p.2)))
        (closeEval_corruptRouter_inr_inr C (deferredPkeMachine E κ) q d)).trans
      (Eq.trans ?_ (closeEval_execMachine_fpke_inr E κ C (.inr q)
        (deferredToIdeal E κ d).1 (deferredToIdeal E κ d).2).symm)
    rcases q with _ | _
    · dsimp only [pkeSim, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rcases d with ⟨keys, p0, r0, p1, r1⟩
      rcases p0 with _ | (_ | c)
      · dsimp only [deferredPkeMachine, fpkeNetOracle, fpke, deferredToIdeal, StateT.run]
        simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure,
          Machine.closeEval_pure]
      · have hk : keys = none := hd.1 rfl
        subst hk
        dsimp only [deferredPkeMachine, fpkeNetOracle, fpke, deferredToIdeal, deferredReady0ToIdeal,
          StateT.run]
        simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpkeNetOracle, fpke,
          Option.isNone_none, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none,
          ProbOracleComp.runWith_pure, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, PMF.bind_map, PMF.map_bind, Function.comp_def, Option.map_some]
      · obtain ⟨⟨pk, sk⟩, rfl⟩ := Option.isSome_iff_exists.mp (hd.2 c rfl)
        dsimp only [deferredPkeMachine, fpkeNetOracle, fpke, deferredToIdeal, deferredReady0ToIdeal,
          StateT.run]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, fpkeNetOracle, fpke, ProbOracleComp.runWith_pure,
          Machine.closeEval_pure]
    · dsimp only [pkeSim, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rcases d with ⟨keys, p0, r0, p1, r1⟩
      rcases p1 with _ | ⟨pk', m⟩
      · dsimp only [deferredPkeMachine, fpkeNetOracle, fpke, deferredToIdeal, StateT.run]
        simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure,
          Machine.closeEval_pure]
      · dsimp only [deferredPkeMachine, fpkeNetOracle, fpke, deferredToIdeal, StateT.run]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpkeNetOracle, fpke,
          ProbOracleComp.runWith_pure, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, PMF.bind_map, PMF.map_bind, Function.comp_def]

/-- Exact real/ideal execution equality when decryptor `0 : Fin 2` is statically corrupted:
`pkeProtocol E` with any adversary `A` induces the exact same output distribution as `fpke` with
`compSim (pkeSim E) A` for every environment `Z`, security parameter `κ`, and auxiliary input. -/
theorem eval_exec_pkeProtocol_of_mem {Q R : Type} (E : WordPKEScheme)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 PKEInput PKEOutput Q R) (κ : ℕ) (aux : List Bool) :
    (exec (pkeProtocol E) A C Z κ aux).eval =
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z κ aux).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
  set Z' := absorbAdversary C A Z κ aux
  change ((corruptRouter C (pkeProtocol E κ C)).run Z').eval =
    ((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).run Z').eval
  let oReal : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT RealPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run s)
  let oDef : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT DeferredPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (deferredPkeMachine E κ)).handle q).run s)
  let oIdeal : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT (Option (List Bool × List Bool) × PKEState) PMF _ := fun q s =>
    Machine.closeEval
      (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle q).run s)
  have hreal : ((corruptRouter C (pkeProtocol E κ C)).run Z').eval =
      (ProbOracleComp.runWith oReal Z' ⟨none, none, none, none, none⟩).map Prod.fst := by
    have hinit : (corruptRouter C (pkeProtocol E κ C)).init.eval =
        PMF.pure ⟨none, none, none, none, none⟩ := by
      simp [corruptRouter, pkeProtocol]
    have hev := eval_machine_run (corruptRouter C (pkeProtocol E κ C)) Z'
    rw [hev, hinit]
    exact PMF.pure_bind _ _
  have hideal : ((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).run Z').eval =
      (ProbOracleComp.runWith oIdeal Z'
        (deferredToIdeal E κ ⟨none, none, none, none, none⟩)).map Prod.fst := by
    have hinit : (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).init.eval =
        PMF.pure (deferredToIdeal E κ ⟨none, none, none, none, none⟩) := by
      simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, h0,
        deferredToIdeal, deferredReady0ToIdeal]
    have hev := eval_machine_run
      (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C) Z'
    rw [hev, hinit]
    exact PMF.pure_bind _ _
  rw [hreal, hideal]
  have hhop1 : (ProbOracleComp.runWith oDef Z' ⟨none, none, none, none, none⟩).map Prod.fst =
      (ProbOracleComp.runWith oReal Z' ⟨none, none, none, none, none⟩).map Prod.fst := by
    have hrel0 : relateDeferred E κ ⟨none, none, none, none, none⟩ =
        PMF.pure ⟨none, none, none, none, none⟩ := by
      simp [relateDeferred, pending0Dist, pending1Dist]
    have hsim := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_simulation oDef oReal
      (relateDeferred E κ) (deferred_to_real_step E κ C) Z' ⟨none, none, none, none, none⟩)
    rw [hrel0, PMF.pure_bind] at hsim
    simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] using
      hsim
  have hhop2 : (ProbOracleComp.runWith oDef Z' ⟨none, none, none, none, none⟩).map Prod.fst =
      (ProbOracleComp.runWith oIdeal Z'
        (deferredToIdeal E κ ⟨none, none, none, none, none⟩)).map Prod.fst := by
    have hmap := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state_of_invariant
      oDef oIdeal (deferredToIdeal E κ) deferredInv (deferredInv_preserve E κ C)
      (fun q s hs => deferred_to_ideal_step E κ q s hs) Z' ⟨none, none, none, none, none⟩
      ⟨fun h => (by cases h), fun _ h => (by cases h)⟩)
    simpa only [PMF.map_comp, Function.comp_def] using hmap
  exact hhop1.symm.trans hhop2

end Cslib.Crypto.Protocols.UC
