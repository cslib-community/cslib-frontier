/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE.Protocol
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Unauthenticated MITM Impossibility for UC Public-Key Encryption

Proves an original plain-model man-in-the-middle (MITM) impossibility theorem and concrete
quantitative trade-off against `fpke validMsg dummy`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.PKE`), the library's single-session pull-port
variant of plain ideal public-key encryption, when parties communicate over an unauthenticated
network without authenticated channels or a PKI.

In `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize`, `pkeProtocol E` realizes
`fpke E.validMsg E.dummy` (under `INDCCA2On`) because party `1` encrypts directly under the
public key `pk'` supplied by the environment `Z` in `PKEInput.encrypt pk' m`, so `Z` serves as an
out-of-band authenticated channel from party `0` to party `1`.

Here, `PlainUnauthPKE SK` (in `CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE.Protocol`) runs
over an unauthenticated network (`UnauthPKENetQ` / `UnauthPKENetR`) with no authenticated channel or
PKI: `deliver0` delivers party `0`'s own generated `pk0` to `0.poll` (never overwriting honest party
`0`'s local output), party `0` exposes `pk0` on `readKey`, while party `1` encrypts under `netPK`
delivered via `deliverKey` (ignoring the untrusted `pk'` hint in `PKEInput.encrypt pk' m`) and
exposes its ciphertext on `readCiphertext`.

At `C = empty` with `dummyAdversary`:
* `mitmEnv P m0 m1 b` lets party `0` output `pk0`, draws a fresh `(pkA, skA) <- P.keyGen kappa`,
  delivers `pkA` to party `1` over the unauthenticated network, invokes
  `encrypt pk0 (if b then m1 else m0)` on party `1`, reads `c` via `readCiphertext`, decrypts
  `m? <- P.decrypt kappa skA c`, and returns `decide (m? = some m1)`.
* In the real world, `b = true` succeeds with probability `P.decryptProb kappa m1`, while
  `b = false` with `m0 != m1` succeeds with probability at most `1 - P.decryptProb kappa m0`.
* In the ideal world against `fpke P.validMsg P.dummy` and any simulator `S`, once party `0` polls
  `some (.publicKey pk0)`, `fpke`'s state has `s.pk = some pk0`, `s.pending0 = none`,
  `s.pending1 = none`, and `s.decryptorCorrupt = false`. Party `1`'s encryption is masked as
  `P.dummy kappa m` on `readPending1`, and while `s.pending0 = none`, no backdoor query reads
  `s.table` or `s.ready1`. Thus equal-leakage valid messages yield identical ideal distributions
  for every simulator `S` (`eval_exec_fpke_mitmEnv_eq`).

Scope and caveats:
* Original library formalization (no external theorem transcription).
* Does not contradict `UCPKE.Realize` (where `Z` transports `pk` authentically to party `1`).
* `EmulatesWithin`, `RealizesWithin`, and `Realizes` are statistical call-bounded UC notions
  (unbounded local computation, static corruptions, fixed two-party session). Because the ideal
  equality holds against every simulator `S`, the concrete bound transfers to `UC.TypedPush` in
  `CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE.TypedPush`.
* `eval_exec_honestDecryptEnv` verifies that `P.decryptProb kappa m` equals the honest-relay
  end-to-end decryption probability of `P.toProtocol` at `C = empty`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UnauthPKENetQ`, `Cslib.Crypto.Protocols.UC.UnauthPKENetR`,
  `Cslib.Crypto.Protocols.UC.UnauthPending0`, `Cslib.Crypto.Protocols.UC.UnauthReady0`,
  `Cslib.Crypto.Protocols.UC.UnauthPKEState`.
* `Cslib.Crypto.Protocols.UC.PlainUnauthPKE`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.ofWordPKEScheme`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.decryptGame`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.decryptProb`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.PerfectlyCorrect`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol`.
* `Cslib.Crypto.Protocols.UC.fpkeHonestPending1View`,
  `Cslib.Crypto.Protocols.UC.honestDecryptEnv`, `Cslib.Crypto.Protocols.UC.mitmEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol_polyBounded`.
* `Cslib.Crypto.Protocols.UC.eval_exec_honestDecryptEnv`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_mitmEnv`,
  `Cslib.Crypto.Protocols.UC.mitmEnv_polyBounded`.
* `Cslib.Crypto.Protocols.UC.eval_exec_real_mitmEnv_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_mitmEnv_true`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fpke_mitmEnv_eq`.
* `Cslib.Crypto.Protocols.UC.decryptProb_add_le_one_add_advantage`,
  `Cslib.Crypto.Protocols.UC.decryptProb_add_le_of_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fpke`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fpke`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fpke`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fpke_of_perfectlyCorrect`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Section 7.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Unauthenticated protocol step lemmas and honest-relay equality -/

private theorem handle_unauth_keyGen {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ) :
    ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle (Sum.inl (0, .keyGen))).run
      {} = (fun ⟨pk, sk⟩ => (none, { pending0 := some (.keyGen pk sk) })) <$>
        ProbOracleComp.sample (P.keyGen κ) := by
  simp only [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0),
    PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleInput, ↓reduceIte, Option.isNone_none,
    Bool.and_self, StateT.run, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    map_eq_bind_pure_comp, Function.comp_def]
  rfl

private theorem handle_unauth_deliver0 {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (pk : List Bool) (sk : SK) :
    ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
      (Sum.inr (.inr .deliver0))).run { pending0 := some (.keyGen pk sk) } =
      pure (.inr .ack, { keys := some (pk, sk), ready0 := some (.publicKey pk) }) := by
  rw [corruptRouter_handle_inr_inr]
  change (Prod.map (Sum.inr : UnauthPKENetR → RoutedNetR PKEOutput UnauthPKENetR) id <$>
    ProbOracleComp.sample (pure (UnauthPKENetR.ack,
      ({ keys := some (pk, sk), ready0 := some (.publicKey pk) } : UnauthPKEState SK)))) = _
  simp only [ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem handle_unauth_poll_pk {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (pk : List Bool) (sk : SK) :
    ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle (Sum.inl (0, .poll))).run
      { keys := some (pk, sk), ready0 := some (.publicKey pk) } =
      pure (some (.publicKey pk), { keys := some (pk, sk), ready0 := some (.publicKey pk) }) := by
  simp only [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0),
    PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleInput, ↓reduceIte, StateT.run,
    Option.map_some, UnauthReady0.toOutput, ProbOracleComp.sample_pure]
  rfl

private theorem handle_unauth_deliverKey {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (s : UnauthPKEState SK) (pkA : List Bool) :
    ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
      (Sum.inr (.inr (.deliverKey pkA)))).run s =
      pure (.inr .ack, { s with netPK := some pkA }) := by
  rw [corruptRouter_handle_inr_inr]
  change Prod.map Sum.inr id <$> ProbOracleComp.sample
    (pure (UnauthPKENetR.ack, { s with netPK := some pkA })) = _
  simp only [ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem handle_unauth_encrypt {SK : Type} (P : PlainUnauthPKE SK) {κ : ℕ}
    (s : UnauthPKEState SK) (pkA pk0 m : List Bool)
    (hp1 : s.pending1 = none) (hnet : s.netPK = some pkA) (hm : P.validMsg κ m = true) :
    ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
      (Sum.inl (1, .encrypt pk0 m))).run s =
      (fun c => (none, { s with pending1 := some c })) <$>
        ProbOracleComp.sample (P.encrypt κ pkA m) := by
  simp only [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1),
    PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleInput, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, hnet, hp1, hm, Option.isNone_none, Bool.and_self, StateT.run,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, map_eq_bind_pure_comp,
    Function.comp_def]
  rfl

private theorem handle_unauth_readCT {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (s : UnauthPKEState SK) :
    ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
      (Sum.inr (.inr .readCiphertext))).run s =
      pure (.inr (.ciphertext s.pending1), s) := by
  rw [corruptRouter_handle_inr_inr]
  change Prod.map Sum.inr id <$> ProbOracleComp.sample
    (pure (UnauthPKENetR.ciphertext s.pending1, s)) = _
  simp only [ProbOracleComp.sample_pure, map_pure]
  rfl

/-- Under `C = empty` and `dummyAdversary`, running `honestDecryptEnv m` on `P.toProtocol` for a
valid message `m` matches `P.decryptGame kappa m` exactly. -/
theorem eval_exec_honestDecryptEnv {SK : Type} (P : PlainUnauthPKE SK)
    {κ : ℕ} {m : List Bool} (hm : P.validMsg κ m = true) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (honestDecryptEnv m) κ z).eval =
      (P.decryptGame κ m).eval := by
  have hdec (pk : List Bool) (sk : SK) (c : List Bool) :
      ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
        (Sum.inl (0, .decrypt c))).run
          { keys := some (pk, sk), ready0 := some (.publicKey pk), netPK := some pk,
            pending1 := some c } =
        pure (none, { keys := some (pk, sk), pending0 := some (.decrypt c),
                      ready0 := some (.publicKey pk), netPK := some pk,
                      pending1 := some c }) := by
    simp only [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0),
      PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleInput, ↓reduceIte, Option.isSome_some,
      Option.isNone_none, Bool.and_self, StateT.run, ProbOracleComp.sample_pure]
    rfl
  have hdd (pk : List Bool) (sk : SK) (c : List Bool) :
      ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
        (Sum.inr (.inr .deliverDecrypt))).run
          { keys := some (pk, sk), pending0 := some (.decrypt c),
            ready0 := some (.publicKey pk), netPK := some pk, pending1 := some c } =
        ProbOracleComp.sample (P.decrypt κ sk c) >>= fun m? =>
          pure (.inr .ack, { keys := some (pk, sk), ready0 := some (.plaintext m?),
                             netPK := some pk, pending1 := some c }) := by
    simp only [corruptRouter_handle_inr_inr, Functor.map, StateT.map, StateT.run,
      PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleNet, ProbOracleComp.sample_bind,
      ProbOracleComp.sample_pure, bind_assoc, pure_bind]
    rfl
  have hpoll (pk : List Bool) (sk : SK) (c : List Bool) (m? : Option (List Bool)) :
      ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle (Sum.inl (0, .poll))).run
        { keys := some (pk, sk), ready0 := some (.plaintext m?), netPK := some pk,
          pending1 := some c } =
        pure (some (.plaintext m?), { keys := some (pk, sk), ready0 := some (.plaintext m?),
                                      netPK := some pk, pending1 := some c }) := by
    simp only [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0),
      PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleInput, ↓reduceIte, StateT.run,
      Option.map_some, UnauthReady0.toOutput, ProbOracleComp.sample_pure]
    rfl
  have hinit : (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init = pure {} := rfl
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestDecryptEnv,
    PlainUnauthPKE.decryptGame, hinit, handle_unauth_keyGen P κ]
  refine congrArg (PMF.bind _) (funext fun x0 => ?_)
  rcases x0 with ⟨pk, sk⟩
  uc_norm [handle_unauth_deliver0 P κ pk sk, handle_unauth_poll_pk P κ pk sk,
    handle_unauth_deliverKey P κ _ pk,
    handle_unauth_encrypt P
      { keys := some (pk, sk), ready0 := some (.publicKey pk), netPK := some pk }
      pk pk m rfl rfl hm]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  uc_norm [handle_unauth_readCT P κ, hdec pk sk c, hdd pk sk c]
  refine congrArg (PMF.bind _) (funext fun m? => ?_)
  uc_norm [hpoll pk sk c m?]

/-! ### Ideal-world honest-owner hiding view of `fpke` at `C = empty` -/

/-- Deterministic backdoor step of `corruptRouter empty (fpke validMsg dummy).toProtocol` once
`s.pk = some pk`, `s.pending0 = none`, `s.decryptorCorrupt = false`, and `s.pending1` is either
`none` (`false`) or `some (pk, m)` with `dummy kappa m = d` (`true`). -/
@[expose] def fpkeHonestPending1Step (pk d : List Bool)
    (q : RoutedNetQ 2 PKEInput PKEBackQ) (hasPending1 : Bool) :
    RoutedNetR PKEOutput PKEBackR × Bool :=
  match q with
  | .inl _ => (.inl none, hasPending1)
  | .inr .readPending0 => (.inr (.pending0 none), hasPending1)
  | .inr .readPending1 =>
    (.inr (.pending1 (if hasPending1 then some (pk, d) else none)), hasPending1)
  | .inr (.deliverKeyGen _) => (.inr .ack, hasPending1)
  | .inr (.deliverEncrypt _) => (.inr .ack, false)
  | .inr (.deliverDecrypt _) => (.inr .ack, hasPending1)

/-- Single-bit machine capturing the adversary's entire view of `fpke` after party `0` registers
`pk` and party `1` submits an encryption with leakage `d` (at `C = empty`). -/
@[expose] def fpkeHonestPending1View (pk d : List Bool) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) where
  State := Bool
  init := pure false
  handle q b := pure (fpkeHonestPending1Step pk d q b)

private def FPKEHonestRel (dummy : ℕ → List Bool → List Bool) (κ : ℕ)
    (pk d : List Bool) (s : PKEState) (b : Bool) : Prop :=
  s.secParam = κ ∧ s.decryptorCorrupt = false ∧ s.pk = some pk ∧ s.pending0 = none ∧
    match b with
    | false => s.pending1 = none
    | true => ∃ m, s.pending1 = some (pk, m) ∧ dummy κ m = d

private theorem fpke_empty_handle_backdoor
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (bq : PKEBackQ) (s : PKEState) :
    ((corruptRouter (∅ : Finset (Fin 2)) ((fpke validMsg dummy).toProtocol κ ∅)).handle
      (.inr (.inr bq))).run s =
      pure (.inr (PKEState.backdoor dummy bq s).1, (PKEState.backdoor dummy bq s).2) := by
  rw [corruptRouter_handle_inr_inr]
  change (Prod.map Sum.inr id <$>
    ProbOracleComp.sample (pure (PKEState.backdoor dummy bq s))) = _
  simp only [ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem handle_corruptRouter_fpke_honestPending1
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (pk d : List Bool)
    (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState) (b : Bool)
    (hrel : FPKEHonestRel dummy κ pk d s b) :
    ∃ s',
      ((corruptRouter (∅ : Finset (Fin 2)) ((fpke validMsg dummy).toProtocol κ ∅)).handle
        (.inr q)).run s = pure ((fpkeHonestPending1Step pk d q b).1, s') ∧
      FPKEHonestRel dummy κ pk d s' (fpkeHonestPending1Step pk d q b).2 := by
  obtain ⟨hκ, hcor, hpk, hp0, hp1⟩ := hrel
  rcases q with ⟨i, x⟩ | bq
  · exact ⟨s, by rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i) x]; rfl,
      hκ, hcor, hpk, hp0, hp1⟩
  · cases bq with
    | readPending0 =>
      exact ⟨s, by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hp0,
        fpkeHonestPending1Step]; rfl, hκ, hcor, hpk, hp0, hp1⟩
    | readPending1 =>
      cases b with
      | false =>
        exact ⟨s, by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hp1,
          fpkeHonestPending1Step]; rfl, hκ, hcor, hpk, hp0, hp1⟩
      | true =>
        obtain ⟨m, hm, hd⟩ := hp1
        exact ⟨s, by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hm, hcor, hpk,
          hκ, hd, fpkeHonestPending1Step, Bool.not_false, beq_self_eq_true, Bool.and_self,
          ↓reduceIte]; rfl, hκ, hcor, hpk, hp0, ⟨m, hm, hd⟩⟩
    | deliverKeyGen _ =>
      exact ⟨s, by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hpk,
        fpkeHonestPending1Step, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]; rfl, hκ, hcor, hpk, hp0, hp1⟩
    | deliverEncrypt c =>
      cases b with
      | false =>
        exact ⟨s, by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hp1,
          fpkeHonestPending1Step]; rfl, hκ, hcor, hpk, hp0, hp1⟩
      | true =>
        obtain ⟨m, hm, _⟩ := hp1
        exact ⟨{ s with
            pending1 := none, ready1 := some (.ciphertext c),
            table := if !s.decryptorCorrupt && s.pk == some pk
                     then insertTableIfAbsent s.table c m else s.table },
          by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hm,
            fpkeHonestPending1Step]; rfl, hκ, hcor, hpk, hp0, rfl⟩
    | deliverDecrypt _ =>
      exact ⟨s, by rw [fpke_empty_handle_backdoor]; simp only [PKEState.backdoor, hp0,
        fpkeHonestPending1Step]; rfl, hκ, hcor, hpk, hp0, hp1⟩

private theorem eval_bind_runFrom_corruptRouter_fpke
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (pk d : List Bool) {α β : Type}
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) α)
    (s : PKEState) (b : Bool) (hrel : FPKEHonestRel dummy κ pk d s b)
    (cont₁ : α × PKEState → PMF β) (cont₂ : α × Bool → PMF β)
    (hcont : ∀ a s' b', FPKEHonestRel dummy κ pk d s' b' → cont₁ (a, s') = cont₂ (a, b')) :
    (Machine.closeProgram
      ((corruptRouter (∅ : Finset (Fin 2)) ((fpke validMsg dummy).toProtocol κ ∅)).runFrom
        (liftNet program) s)).eval.bind cont₁ =
    (Machine.closeProgram
      ((fpkeHonestPending1View pk d).runFrom program b)).eval.bind cont₂ := by
  induction program generalizing s b with
  | pure a =>
    change (PMF.pure (a, s)).bind cont₁ = (PMF.pure (a, b)).bind cont₂
    rw [PMF.pure_bind, PMF.pure_bind]
    exact hcont a s b hrel
  | liftBind q k ih =>
    rcases q with u | nq
    · change (Machine.closeProgram ((corruptRouter ∅ ((fpke validMsg dummy).toProtocol κ ∅)).runFrom
        (ProbOracleComp.sample (OracleComp.query u) >>= fun r => liftNet (k r)) s)).eval.bind
          cont₁ =
        (Machine.closeProgram ((fpkeHonestPending1View pk d).runFrom
          (ProbOracleComp.sample (OracleComp.query u) >>= k) b)).eval.bind cont₂
      uc_norm [Machine.runFrom_sample_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
        exact ih r s b hrel
    · obtain ⟨s', hs', hrel'⟩ :=
        handle_corruptRouter_fpke_honestPending1 validMsg dummy κ pk d nq s b hrel
      change (Machine.closeProgram ((corruptRouter ∅ ((fpke validMsg dummy).toProtocol κ ∅)).runFrom
        (OracleComp.query (Sum.inr (Sum.inr nq)) >>= fun r => liftNet (k r)) s)).eval.bind
          cont₁ =
        (Machine.closeProgram ((fpkeHonestPending1View pk d).runFrom
          (OracleComp.query (Sum.inr nq) >>= k) b)).eval.bind cont₂
      uc_norm [Machine.runFrom_bind, hs']
      refine (ih (fpkeHonestPending1Step pk d nq b).1 s'
        (fpkeHonestPending1Step pk d nq b).2 hrel').trans ?_
      change _ = (Machine.closeProgram
        (pure (fpkeHonestPending1Step pk d nq b) :
          ProbOracleComp OracleSpec.empty (RoutedNetR PKEOutput PKEBackR × Bool))).eval.bind
        (fun a : RoutedNetR PKEOutput PKEBackR × Bool =>
          (Machine.closeProgram ((fpkeHonestPending1View pk d).runFrom (k a.1) a.2)).eval.bind
            cont₂)
      rw [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind]

private def FPKEKeyInv (κ : ℕ) (s : PKEState) : Prop :=
  s.secParam = κ ∧ s.decryptorCorrupt = false ∧
    (∀ pk, s.ready0 = some (.publicKey pk) → s.pk = some pk ∧ s.pending0 = none) ∧
    s.pending1 = none ∧ (∀ c, s.pending0 ≠ some (.decrypt c))

private theorem fpke_keyInv_step_backdoor (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (q : PKEBackQ) (s : PKEState) (hinv : FPKEKeyInv κ s) :
    FPKEKeyInv κ (PKEState.backdoor dummy q s).2 := by
  obtain ⟨hκ, hcor, hready, hp1, hdec⟩ := hinv
  cases q with
  | readPending0 =>
    cases hp0 : s.pending0 with
    | none => simpa [PKEState.backdoor, hp0] using ⟨hκ, hcor, hready, hp1, hdec⟩
    | some p =>
      cases p with
      | keyGen => simpa [PKEState.backdoor, hp0] using ⟨hκ, hcor, hready, hp1, hdec⟩
      | decrypt c => exact (hdec c hp0).elim
  | readPending1 =>
    simpa [PKEState.backdoor, hp1] using ⟨hκ, hcor, hready, hp1, hdec⟩
  | deliverKeyGen pk' =>
    dsimp only [PKEState.backdoor]
    split_ifs
    · refine ⟨hκ, hcor, fun pk hpk => ?_, hp1, fun _ hc => by cases hc⟩
      have heq : pk' = pk := by simpa using hpk
      exact ⟨by simp [heq], rfl⟩
    · exact ⟨hκ, hcor, hready, hp1, hdec⟩
  | deliverEncrypt _ =>
    simpa [PKEState.backdoor, hp1] using ⟨hκ, hcor, hready, hp1, hdec⟩
  | deliverDecrypt _ =>
    cases hp0 : s.pending0 with
    | none => simpa [PKEState.backdoor, hp0] using ⟨hκ, hcor, hready, hp1, hdec⟩
    | some p =>
      cases p with
      | keyGen => simpa [PKEState.backdoor, hp0] using ⟨hκ, hcor, hready, hp1, hdec⟩
      | decrypt c => exact (hdec c hp0).elim

private theorem fpke_keyInv_step_input_zero_keyGen (validMsg : ℕ → List Bool → Bool)
    (κ : ℕ) (s : PKEState) (hinv : FPKEKeyInv κ s) :
    FPKEKeyInv κ (PKEState.input validMsg 0 .keyGen s).2 := by
  obtain ⟨hκ, hcor, hready, hp1, hdec⟩ := hinv
  dsimp only [PKEState.input]
  simp only [↓reduceIte]
  split_ifs with hcond
  · refine ⟨hκ, hcor, fun pk hpk => ?_, hp1, fun _ hc => by cases hc⟩
    obtain ⟨hpkEq, _⟩ := hready pk hpk
    have hnone : s.pk.isNone = true := (Bool.and_eq_true_iff.mp hcond).1
    simp [hpkEq] at hnone
  · exact ⟨hκ, hcor, hready, hp1, hdec⟩

private def FPKEPostKeyInv (κ : ℕ) (pk0 : List Bool) (s : PKEState) : Prop :=
  s.secParam = κ ∧ s.decryptorCorrupt = false ∧ s.pk = some pk0 ∧
    s.pending0 = none ∧ s.pending1 = none

private theorem fpke_empty_liftNet_inv
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) (κ : ℕ)
    (Inv : PKEState → Prop) (hstep : ∀ bq s, Inv s → Inv (PKEState.backdoor dummy bq s).2)
    {α : Type}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) α)
    (s₀ : PKEState) (hinv : Inv s₀) (a : α) (s₁ : PKEState)
    (hmem : (a, s₁) ∈ (Machine.closeProgram
      ((corruptRouter (∅ : Finset (Fin 2)) ((fpke validMsg dummy).toProtocol κ ∅)).runFrom
        (liftNet prog) s₀)).eval.support) : Inv s₁ := by
  induction prog generalizing s₀ with
  | pure x =>
    change (a, s₁) ∈ (PMF.pure (x, s₀)).support at hmem
    rw [PMF.mem_support_pure_iff] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact hinv
  | liftBind q k ih =>
    rcases q with u | nq
    · change (a, s₁) ∈ (Machine.closeProgram ((corruptRouter ∅ ((fpke validMsg dummy).toProtocol
        κ ∅)).runFrom (ProbOracleComp.sample (OracleComp.query u) >>= fun r =>
          liftNet (k r)) s₀)).eval.support at hmem
      uc_norm [Machine.runFrom_sample_bind] at hmem
      obtain ⟨r, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      exact ih r s₀ hinv hr
    · change (a, s₁) ∈ (Machine.closeProgram ((corruptRouter ∅ ((fpke validMsg dummy).toProtocol
        κ ∅)).runFrom (OracleComp.query (Sum.inr (Sum.inr nq)) >>= fun r =>
          liftNet (k r)) s₀)).eval.support at hmem
      uc_norm [Machine.runFrom_bind, runFrom_query_inr] at hmem
      rcases nq with ⟨i, x⟩ | bq
      · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i) x] at hmem
        uc_norm at hmem
        exact ih (.inl none) s₀ hinv hmem
      · rw [fpke_empty_handle_backdoor validMsg dummy κ bq s₀] at hmem
        uc_norm at hmem
        exact ih (.inr (PKEState.backdoor dummy bq s₀).1) _ (hstep bq s₀ hinv) hmem

private theorem execMachine_fpke_keyInv_inr
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (S : UnauthPKESim) (κ : ℕ) (q : RoutedNetQ 2 PKEInput UnauthPKENetQ)
    (st₀ : (S κ ∅).State) (s₀ : PKEState) (Inv : PKEState → Prop) (hinv : Inv s₀)
    (hstep : ∀ bq s, Inv s → Inv (PKEState.backdoor dummy bq s).2)
    (st₁ : (S κ ∅).State) (s₁ : PKEState) (r : RoutedNetR PKEOutput UnauthPKENetR)
    (hmem : (r, (st₁, s₁)) ∈
      (Machine.closeProgram (((execMachine (fpke validMsg dummy).toProtocol S κ ∅).handle
        (.inr q)).run (st₀, s₀))).eval.support) : Inv s₁ := by
  have hstep' := execMachine_handle_inr (fpke validMsg dummy).toProtocol S κ ∅ q (st₀, s₀)
  rw [hstep', Machine.closeProgram_map, ProbComp.eval_map] at hmem
  obtain ⟨⟨⟨r', st1'⟩, s1'⟩, hsupp, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have hs : s1' = s₁ := by injection heq with _ hp; injection hp
  subst hs
  exact fpke_empty_liftNet_inv validMsg dummy κ Inv hstep _ s₀ hinv (r', st1') s1' hsupp

private theorem fpke_postKeyInv_step_backdoor (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (pk0 : List Bool) (q : PKEBackQ) (s : PKEState)
    (hinv : FPKEPostKeyInv κ pk0 s) :
    FPKEPostKeyInv κ pk0 (PKEState.backdoor dummy q s).2 := by
  obtain ⟨hκ, hcor, hpk, hp0, hp1⟩ := hinv
  cases q with
  | readPending0 => simpa [PKEState.backdoor, hp0] using ⟨hκ, hcor, hpk, hp0, hp1⟩
  | readPending1 => simpa [PKEState.backdoor, hp1] using ⟨hκ, hcor, hpk, hp0, hp1⟩
  | deliverKeyGen _ => simpa [PKEState.backdoor, hpk] using ⟨hκ, hcor, hpk, hp0, hp1⟩
  | deliverEncrypt _ => simpa [PKEState.backdoor, hp1] using ⟨hκ, hcor, hpk, hp0, hp1⟩
  | deliverDecrypt _ => simpa [PKEState.backdoor, hp0] using ⟨hκ, hcor, hpk, hp0, hp1⟩

private theorem fpke_empty_init_state
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (S : UnauthPKESim) (κ : ℕ) (st0 : (S κ ∅).State) (s0 : PKEState)
    (hs0 : (st0, s0) ∈ (execMachine (fpke validMsg dummy).toProtocol S κ ∅).init.eval.support) :
    s0 = { secParam := κ, decryptorCorrupt := false } := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, fpke,
    IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    Finset.notMem_empty] at hs0
  obtain ⟨_, _, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs0
  have h2 : s0 = { secParam := κ, decryptorCorrupt := decide False } :=
    (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).2
  simpa only [decide_false] using h2

private theorem fpke_empty_handle_poll0
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (S : UnauthPKESim) (κ : ℕ) (st : (S κ ∅).State) (s : PKEState) :
    ((execMachine (fpke validMsg dummy).toProtocol S κ ∅).handle
      (Sum.inl (0, .poll))).run (st, s) =
      pure ((PKEState.input validMsg 0 .poll s).1, (st, s)) := by
  rw [execMachine_handle_inl_of_notMem (fpke validMsg dummy).toProtocol S κ ∅
    (Finset.notMem_empty 0) .poll (st, s)]
  change (fun p => (p.1, st, p.2)) <$>
    ProbOracleComp.sample (pure (PKEState.input validMsg 0 .poll s)) = _
  simp only [ProbOracleComp.sample_pure, map_pure, PKEState.input, ↓reduceIte]
  cases s.ready0 with
  | none => rfl
  | some rd => cases rd <;> rfl

private theorem execMachine_fpke_postKey_mem
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (S : UnauthPKESim) (κ : ℕ) (pk0 : List Bool)
    (st1 : (S κ ∅).State) (s1 : PKEState)
    (hx : (some (.publicKey pk0), (st1, s1)) ∈
      ((execMachine (fpke validMsg dummy).toProtocol S κ ∅).init >>= fun s0 =>
        Machine.closeProgram ((execMachine (fpke validMsg dummy).toProtocol S κ ∅).runFrom
          (do
            let _ ← queryParty 0 .keyGen
            let _ ← queryAdv (.inr .deliver0)
            queryParty 0 .poll) s0)).eval.support) :
    FPKEPostKeyInv κ pk0 s1 := by
  rw [ProbComp.eval_bind] at hx
  obtain ⟨⟨st0, s0⟩, hs0, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  have hinv0 : FPKEKeyInv κ s0 := by
    rw [fpke_empty_init_state validMsg dummy S κ st0 s0 hs0]
    exact ⟨rfl, rfl, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩
  have hk0 : ((execMachine (fpke validMsg dummy).toProtocol S κ ∅).handle
      (Sum.inl (0, .keyGen))).run (st0, s0) =
      pure (none, (st0, (PKEState.input validMsg 0 .keyGen s0).2)) := by
    rw [execMachine_handle_inl_of_notMem _ S κ ∅ (Finset.notMem_empty 0) .keyGen (st0, s0)]
    change (fun p => (p.1, st0, p.2)) <$>
      ProbOracleComp.sample (pure (PKEState.input validMsg 0 .keyGen s0)) = _
    simp only [ProbOracleComp.sample_pure, map_pure, PKEState.input, ↓reduceIte]
    split_ifs <;> rfl
  uc_norm [Machine.runFrom_bind, hk0] at hx
  obtain ⟨⟨r1, ⟨st1', s1'⟩⟩, hs1, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  have hinv1 : FPKEKeyInv κ s1' :=
    execMachine_fpke_keyInv_inr validMsg dummy S κ (.inr .deliver0) st0 _ (FPKEKeyInv κ)
      (fpke_keyInv_step_input_zero_keyGen validMsg κ s0 hinv0)
      (fpke_keyInv_step_backdoor dummy κ) st1' s1' r1 hs1
  dsimp only at hx
  rw [fpke_empty_handle_poll0 validMsg dummy S κ st1' s1'] at hx
  obtain ⟨hres, hst⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)
  have hsEq : s1 = s1' := (Prod.mk.inj hst).2
  subst hsEq
  obtain ⟨hκ, hcor, hready, hp1, _⟩ := hinv1
  have hr0 : s1.ready0 = some (.publicKey pk0) := by
    dsimp only [PKEState.input] at hres
    simp only [↓reduceIte] at hres
    cases h : s1.ready0 with
    | none => simp [h] at hres
    | some rd =>
      cases rd <;> simp [h] at hres
      exact congrArg (some ∘ PKEReady0.publicKey) hres.symm
  obtain ⟨hpk, hp0⟩ := hready pk0 hr0
  exact ⟨hκ, hcor, hpk, hp0, hp1⟩

/-! ### MITM distinguishing environment and exact real/ideal laws -/

/-- Plain-model MITM environment at `C = empty`: party `0` outputs `pk0`; the attacker draws
`(pkA, skA) <- P.keyGen kappa`, delivers `pkA` to party `1` over the unauthenticated network,
sends `encrypt pk0 (if b then m1 else m0)` to party `1`, reads `c`, decrypts with `skA`, and
returns `decide (m? = some m1)`. -/
@[expose] def mitmEnv {SK : Type} (P : PlainUnauthPKE SK) (m0 m1 : List Bool) (b : Bool) :
    Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput UnauthPKENetQ)
      (RoutedNetR PKEOutput UnauthPKENetR) := fun κ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let rpk ← queryParty 0 .poll
  match rpk with
  | some (.publicKey pk0) =>
    let ⟨pkA, skA⟩ ← ProbOracleComp.sample (P.keyGen κ)
    let _ ← queryAdv (.inr (.deliverKey pkA))
    let _ ← queryParty 1 (.encrypt pk0 (if b then m1 else m0))
    let rc ← queryAdv (.inr .readCiphertext)
    match rc with
    | .inr (.ciphertext (some c)) =>
      let m? ← ProbOracleComp.sample (P.decrypt κ skA c)
      return decide (m? = some m1)
    | _ => return false
  | _ => return false

/-- Pointwise call budget for `mitmEnv`: `tK + tD + 6` total calls (`6` external queries). -/
theorem isQueryBounded_mitmEnv {SK : Type} {P : PlainUnauthPKE SK} {κ tK tD : ℕ}
    (hK : (P.keyGen κ).IsQueryBounded tK)
    (hD : ∀ sk c, (P.decrypt κ sk c).IsQueryBounded tD)
    (m0 m1 : List Bool) (b : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (mitmEnv P m0 m1 b κ z) (tK + tD + 6) := by
  simp only [mitmEnv]
  have hbud : tK + tD + 6 = 1 + (1 + (1 + (tK + (1 + (1 + (1 + tD)))))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun rpk => ?_
  rcases rpk with _ | ⟨pk0 | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (Machine.isQueryBounded_sample hK).bind fun ⟨pkA, skA⟩ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun rc => ?_
  rcases rc with _ | ⟨_ | (_ | c) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  exact (Machine.isQueryBounded_sample (hD skA c)).bind_pure

/-- Polynomial call budget for `mitmEnv`. -/
theorem mitmEnv_polyBounded {SK : Type} {P : PlainUnauthPKE SK} {pK pD : Polynomial ℕ}
    (hK : ∀ κ, (P.keyGen κ).IsQueryBounded (pK.eval κ))
    (hD : ∀ κ sk c, (P.decrypt κ sk c).IsQueryBounded (pD.eval κ))
    (m0 m1 : List Bool) (b : Bool) :
    (mitmEnv P m0 m1 b).PolyBounded (pK + pD + 6) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_mitmEnv (hK κ) (hD κ) m0 m1 b z

/-- Exact real-world output distribution of `mitmEnv P m0 m1 b`. -/
theorem eval_exec_real_mitmEnv_eq {SK : Type} (P : PlainUnauthPKE SK)
    {κ : ℕ} {m0 m1 : List Bool} (b : Bool)
    (hm : P.validMsg κ (if b then m1 else m0) = true) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 b) κ z).eval =
      (do
        let ⟨pkA, skA⟩ ← P.keyGen κ
        let c ← P.encrypt κ pkA (if b then m1 else m0)
        let m? ← P.decrypt κ skA c
        return decide (m? = some m1)).eval := by
  have hinit : (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init = pure {} := rfl
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, mitmEnv, hinit,
    handle_unauth_keyGen P κ]
  let rhs : PMF Bool :=
    (P.keyGen κ >>= fun ⟨pkA, skA⟩ =>
      P.encrypt κ pkA (if b then m1 else m0) >>= fun c =>
      P.decrypt κ skA c >>= fun m? => pure (decide (m? = some m1))).eval
  have hrhs : rhs = (P.keyGen κ).eval.bind fun a =>
      (P.encrypt κ a.1 (if b then m1 else m0)).eval.bind fun c =>
      (P.decrypt κ a.2 c).eval.bind fun m? => PMF.pure (decide (m? = some m1)) := by
    simp only [rhs, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (Probability.PMF.bind_congr_on_support (P.keyGen κ).eval _ (fun _ => rhs)
    fun x0 _ => ?_).trans ((PMF.bind_const (P.keyGen κ).eval rhs).trans hrhs)
  rcases x0 with ⟨pk0, sk0⟩
  uc_norm [handle_unauth_deliver0 P κ pk0 sk0, handle_unauth_poll_pk P κ pk0 sk0]
  rw [hrhs]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun xA _ => ?_
  rcases xA with ⟨pkA, skA⟩
  uc_norm [handle_unauth_deliverKey P κ _ pkA,
    handle_unauth_encrypt P
      { keys := some (pk0, sk0), ready0 := some (.publicKey pk0), netPK := some pkA }
      pkA pk0 (if b then m1 else m0) rfl rfl hm,
    handle_unauth_readCT P κ]

/-- On `b = true`, the real-world MITM execution equals `P.decryptGame kappa m1`. -/
theorem eval_exec_real_mitmEnv_true {SK : Type} (P : PlainUnauthPKE SK)
    {κ : ℕ} {m0 m1 : List Bool} (hm1 : P.validMsg κ m1 = true) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 true) κ z).eval =
      (P.decryptGame κ m1).eval :=
  eval_exec_real_mitmEnv_eq P true hm1 z

private theorem eval_exec_fpke_mitmEnv_suffix {SK : Type} (P : PlainUnauthPKE SK)
    (S : UnauthPKESim) {κ : ℕ} {m1 m : List Bool}
    (hm : P.validMsg κ m = true) (pk0 : List Bool) (skA : SK)
    (st1 : (S κ ∅).State) (s1 : PKEState) (hinv : FPKEPostKeyInv κ pk0 s1) :
    (Prod.fst <$> Machine.closeProgram
      ((execMachine (fpke P.validMsg P.dummy).toProtocol S κ ∅).runFrom
        (do
          let _ ← queryParty 1 (.encrypt pk0 m)
          let rc ← queryAdv (.inr .readCiphertext)
          match rc with
          | .inr (.ciphertext (some c)) =>
            let m? ← ProbOracleComp.sample (P.decrypt κ skA c)
            return decide (m? = some m1)
          | _ => return false) (st1, s1))).eval =
    (Machine.closeProgram
      ((fpkeHonestPending1View pk0 (P.dummy κ m)).runFrom
        (((S κ ∅).handle (.inr .readCiphertext)).run st1) true)).eval.bind fun y =>
      let ⟨⟨rc, _⟩, _⟩ := y
      match rc with
      | .inr (.ciphertext (some c)) =>
        (P.decrypt κ skA c).eval.map fun m? => decide (m? = some m1)
      | _ => PMF.pure false := by
  obtain ⟨hκ, hcor, hpk, hp0, hp1⟩ := hinv
  have hrel : FPKEHonestRel P.dummy κ pk0 (P.dummy κ m)
      { s1 with pending1 := some (pk0, m) } true := ⟨hκ, hcor, hpk, hp0, ⟨m, rfl, rfl⟩⟩
  have hstep1 :
      ((execMachine (fpke P.validMsg P.dummy).toProtocol S κ ∅).handle
        (Sum.inl (1, .encrypt pk0 m))).run (st1, s1) =
        pure (none, (st1, { s1 with pending1 := some (pk0, m) })) := by
    rw [execMachine_handle_inl_of_notMem (fpke P.validMsg P.dummy).toProtocol S κ ∅
      (Finset.notMem_empty 1) (.encrypt pk0 m) (st1, s1)]
    change (fun p => (p.1, st1, p.2)) <$>
      ProbOracleComp.sample (pure (PKEState.input P.validMsg 1 (.encrypt pk0 m) s1)) = _
    simp only [ProbOracleComp.sample_pure, map_pure, PKEState.input, hp1, hκ, hm,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Option.isNone_none, Bool.and_self]
    rfl
  uc_norm [Machine.runFrom_bind, hstep1,
    execMachine_handle_inr (fpke P.validMsg P.dummy).toProtocol S κ ∅]
  exact eval_bind_runFrom_corruptRouter_fpke P.validMsg P.dummy κ pk0 (P.dummy κ m)
    (((S κ ∅).handle (.inr .readCiphertext)).run st1) { s1 with pending1 := some (pk0, m) }
    true hrel _ _ fun ⟨rc, st2⟩ s2 b2 _ => by
      rcases rc with _ | ⟨_ | (_ | c) | _⟩ <;> uc_norm [map_eq_bind_pure_comp]

/-- Exact ideal-world message-hiding identity against `fpke P.validMsg P.dummy` and every
simulator `S`: valid messages with equal leakage yield identically distributed executions of
`mitmEnv P m0 m1 false` and `mitmEnv P m0 m1 true`. -/
theorem eval_exec_fpke_mitmEnv_eq {SK : Type} (P : PlainUnauthPKE SK)
    (S : UnauthPKESim) {κ : ℕ} {m0 m1 : List Bool}
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hd : P.dummy κ m0 = P.dummy κ m1) (z : List Bool) :
    (exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 false) κ z).eval =
      (exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 true) κ z).eval := by
  let M := execMachine (fpke P.validMsg P.dummy).toProtocol S κ ∅
  let pre : ProbOracleComp
      (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ) (RoutedNetR PKEOutput UnauthPKENetR))
      (Option PKEOutput) := do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .deliver0)
    queryParty 0 .poll
  let suf (b : Bool) (x : Option PKEOutput × M.State) : PMF Bool :=
    match x.1 with
    | some (.publicKey pk0) =>
      (P.keyGen κ).eval.bind fun ⟨pkA, skA⟩ =>
        (Machine.closeProgram (M.runFrom (queryAdv (.inr (.deliverKey pkA))) x.2)).eval.bind
          fun y =>
            (Prod.fst <$> Machine.closeProgram
              (M.runFrom (do
                let _ ← queryParty 1 (.encrypt pk0 (if b then m1 else m0))
                let rc ← queryAdv (.inr .readCiphertext)
                match rc with
                | .inr (.ciphertext (some c)) =>
                  let m? ← ProbOracleComp.sample (P.decrypt κ skA c)
                  return decide (m? = some m1)
                | _ => return false) y.2)).eval
    | _ => PMF.pure false
  have hsplit (b : Bool) :
      (exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 b) κ z).eval =
        (M.init >>= fun s0 => Machine.closeProgram (M.runFrom pre s0)).eval.bind (suf b) := by
    rw [exec, Machine.run, Machine.link]
    change (Machine.closeProgram (ProbOracleComp.sample M.init >>= fun s0 =>
      Prod.fst <$> M.runFrom (pre >>= fun rpk =>
        match rpk with
        | some (.publicKey pk0) => do
          let ⟨pkA, skA⟩ ← ProbOracleComp.sample (P.keyGen κ)
          let _ ← queryAdv (.inr (.deliverKey pkA))
          let _ ← queryParty 1 (.encrypt pk0 (if b then m1 else m0))
          let rc ← queryAdv (.inr .readCiphertext)
          match rc with
          | .inr (.ciphertext (some c)) =>
            let m? ← ProbOracleComp.sample (P.decrypt κ skA c)
            return decide (m? = some m1)
          | _ => return false
        | _ => return false) s0)).eval = _
    simp only [Machine.runFrom_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_map, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rpk, st⟩ _ => ?_
    rcases rpk with _ | ⟨pk0 | _ | _⟩
    · simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, suf,
        PMF.pure_map]
    · simp only [Machine.runFrom_sample_bind, Machine.closeProgram_bind,
        Machine.closeProgram_sample, ProbComp.eval_bind, suf, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pkA, skA⟩ _ => ?_
      simp only [Machine.runFrom_bind, Machine.closeProgram_bind, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.map_bind]
    · simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, suf,
        PMF.pure_map]
    · simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, suf,
        PMF.pure_map]
  rw [hsplit false, hsplit true]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rpk, st0, s0⟩ hx => ?_
  rcases rpk with _ | ⟨pk0 | _ | _⟩ <;> try rfl
  have hinv0 := execMachine_fpke_postKey_mem P.validMsg P.dummy S κ pk0 st0 s0 hx
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pkA, skA⟩ _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rdel, st1, s1⟩ hy => ?_
  have hy' : (rdel, (st1, s1)) ∈
      (Machine.closeProgram (((execMachine (fpke P.validMsg P.dummy).toProtocol S κ ∅).handle
        (.inr (.inr (.deliverKey pkA)))).run (st0, s0))).eval.support := by
    have hq := Machine.runFrom_query (execMachine (fpke P.validMsg P.dummy).toProtocol S κ ∅)
      (.inr (.inr (.deliverKey pkA))) (st0, s0)
    rw [← hq]
    exact hy
  have hinv1 := execMachine_fpke_keyInv_inr P.validMsg P.dummy S κ (.inr (.deliverKey pkA))
    st0 s0 (FPKEPostKeyInv κ pk0) hinv0 (fpke_postKeyInv_step_backdoor P.dummy κ pk0)
    st1 s1 rdel hy'
  have hs0 := eval_exec_fpke_mitmEnv_suffix P S (m1 := m1) hm0 pk0 skA st1 s1 hinv1
  have hs1 := eval_exec_fpke_mitmEnv_suffix P S (m1 := m1) hm1 pk0 skA st1 s1 hinv1
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hs0.trans ((by rw [hd] : _ = _).trans hs1.symm)

/-! ### Quantitative trade-off and impossibility theorems -/

private theorem succProb_decide_add_le_one {α : Type*} [DecidableEq α]
    (p : PMF α) {a b : α} (hab : a ≠ b) :
    Game.succProbability (p.map fun x => decide (x = a)) +
      Game.succProbability (p.map fun x => decide (x = b)) ≤ 1 := by
  have hterm (x : α) :
      (if decide (x = a) = true then p x else 0) +
        (if decide (x = b) = true then p x else 0) ≤ p x := by
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  have hsum :
      (p.map fun x => decide (x = a)) true + (p.map fun x => decide (x = b)) true ≤ 1 := by
    calc (p.map fun x => decide (x = a)) true + (p.map fun x => decide (x = b)) true
        = (∑' x, if true = decide (x = a) then p x else 0) +
            (∑' x, if true = decide (x = b) then p x else 0) := by simp [PMF.map_apply]
      _ = ∑' x, ((if decide (x = a) = true then p x else 0) +
            (if decide (x = b) = true then p x else 0)) := by
          rw [← tsum_add]; exact tsum_congr fun x => by simp [eq_comm]
      _ ≤ ∑' x, p x := tsum_le_tsum hterm
      _ = 1 := PMF.tsum_coe p
  rw [← ENNReal.coe_le_coe]
  simpa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hsum

private theorem succProb_real_mitmEnv_false_add_decryptProb_le_one {SK : Type}
    (P : PlainUnauthPKE SK) {κ : ℕ} {m0 m1 : List Bool}
    (hm0 : P.validMsg κ m0 = true) (hne : m0 ≠ m1) (z : List Bool) :
    P.decryptProb κ m0 +
      Game.succProbability
        (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 false) κ z).eval ≤ 1 := by
  let q : PMF (Option (List Bool)) :=
    (P.keyGen κ >>= fun ⟨pk, sk⟩ => P.encrypt κ pk m0 >>= fun c => P.decrypt κ sk c).eval
  have h0 : P.decryptProb κ m0 = Game.succProbability (q.map fun x => decide (x = some m0)) := by
    simp [PlainUnauthPKE.decryptProb, PlainUnauthPKE.decryptGame, q, ProbComp.eval_bind,
      PMF.map_bind]
  have h1 : Game.succProbability
      (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 false) κ z).eval =
      Game.succProbability (q.map fun x => decide (x = some m1)) := by
    rw [eval_exec_real_mitmEnv_eq P false hm0 z]
    simp [q, ProbComp.eval_bind, PMF.map_bind]
  rw [h0, h1]
  exact succProb_decide_add_le_one q (fun h => hne (Option.some.inj h))

/-- **Quantitative Plain-Model MITM Trade-off:** for distinct valid messages `m0, m1` with equal
leakage and every simulator `S`, `P.decryptProb kappa m0 + P.decryptProb kappa m1` is at most `1`
plus the
sum of `S`'s distinguishing advantages on `mitmEnv P m0 m1 false` and `mitmEnv P m0 m1 true`. -/
theorem decryptProb_add_le_one_add_advantage {SK : Type} (P : PlainUnauthPKE SK)
    (S : UnauthPKESim) {κ : ℕ} {m0 m1 : List Bool}
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hne : m0 ≠ m1) (hd : P.dummy κ m0 = P.dummy κ m1) (z : List Bool) :
    P.decryptProb κ m0 + P.decryptProb κ m1 ≤
      1 + advantage P.toProtocol (fpke P.validMsg P.dummy).toProtocol
            (dummyAdversary 2 _ _) S ∅ (mitmEnv P m0 m1 false) κ z +
          advantage P.toProtocol (fpke P.validMsg P.dummy).toProtocol
            (dummyAdversary 2 _ _) S ∅ (mitmEnv P m0 m1 true) κ z := by
  let rF := (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 false) κ z).eval
  let rT := (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 true) κ z).eval
  let iF := (exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 false) κ z).eval
  let iT := (exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 true) κ z).eval
  have hi : iF = iT := eval_exec_fpke_mitmEnv_eq P S hm0 hm1 hd z
  have hsum : P.decryptProb κ m0 + Game.succProbability rF ≤ 1 :=
    succProb_real_mitmEnv_false_add_decryptProb_le_one P hm0 hne z
  have htrue : Game.succProbability rT = P.decryptProb κ m1 := by
    simp [rT, PlainUnauthPKE.decryptProb, eval_exec_real_mitmEnv_true P hm1 z]
  have htri : Game.advantage rF rT ≤ Game.advantage rF iF + Game.advantage rT iT := by
    calc Game.advantage rF rT
        ≤ Game.advantage rF iF + Game.advantage iF rT := Game.advantage_triangle rF iF rT
      _ = Game.advantage rF iF + Game.advantage iT rT := by rw [hi]
      _ = Game.advantage rF iF + Game.advantage rT iT := by rw [Game.advantage_comm iT rT]
  have hdiff : (Game.succProbability rT : ℝ) - Game.succProbability rF ≤ Game.advantage rF rT := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, abs_sub_comm]
    exact le_abs_self _
  have hsumR : (P.decryptProb κ m0 : ℝ) + Game.succProbability rF ≤ 1 := by exact_mod_cast hsum
  have htriR : (Game.advantage rF rT : ℝ) ≤ Game.advantage rF iF + Game.advantage rT iT := by
    exact_mod_cast htri
  have htrueR : (Game.succProbability rT : ℝ) = P.decryptProb κ m1 := by exact_mod_cast htrue
  change P.decryptProb κ m0 + P.decryptProb κ m1 ≤
    1 + Game.advantage rF iF + Game.advantage rT iT
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_one]
  linarith

/-- Concrete single-parameter `Game.IndistinguishableWithin` lower bound for plain-model
unauthenticated PKE against `fpke`. -/
theorem decryptProb_add_le_of_indistinguishableWithin {SK : Type} (P : PlainUnauthPKE SK)
    (S : UnauthPKESim) {κ tK tD : ℕ} {m0 m1 : List Bool}
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hne : m0 ≠ m1) (hd : P.dummy κ m0 = P.dummy κ m1) (z : List Bool)
    (hK : (P.keyGen κ).IsQueryBounded tK)
    (hD : ∀ sk c, (P.decrypt κ sk c).IsQueryBounded tD)
    {ε : ℕ → ℕ → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun (Z : Environment 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ)
        (RoutedNetR PKEOutput UnauthPKENetR)) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) ∅ Z κ' z).eval)
      (fun Z κ' => (exec (fpke P.validMsg P.dummy).toProtocol S ∅ Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε) :
    P.decryptProb κ m0 + P.decryptProb κ m1 ≤ 1 + 2 * ε κ (tK + tD + 6) := by
  have htr := decryptProb_add_le_one_add_advantage P S hm0 hm1 hne hd z
  have hF := hind κ (tK + tD + 6) _ (isQueryBounded_mitmEnv hK hD m0 m1 false z)
  have hT := hind κ (tK + tD + 6) _ (isQueryBounded_mitmEnv hK hD m0 m1 true z)
  calc P.decryptProb κ m0 + P.decryptProb κ m1
      ≤ 1 + ε κ (tK + tD + 6) + ε κ (tK + tD + 6) :=
        htr.trans (add_le_add (add_le_add le_rfl hF) hT)
    _ = 1 + 2 * ε κ (tK + tD + 6) := by ring

/-- **Concrete Impossibility (`EmulatesDummyWithin`):** no `PlainUnauthPKE` exceeding the
`1 + 2 * eps` threshold emulates `fpke P.validMsg P.dummy` against `dummyAdversary`. -/
theorem not_emulatesDummyWithin_fpke {SK : Type} (P : PlainUnauthPKE SK)
    {pK pD : Polynomial ℕ}
    (hK : ∀ κ, (P.keyGen κ).IsQueryBounded (pK.eval κ))
    (hD : ∀ κ sk c, (P.decrypt κ sk c).IsQueryBounded (pD.eval κ))
    (pSim : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {m0 m1 : List Bool}
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hne : m0 ≠ m1) (hd : P.dummy κ m0 = P.dummy κ m1)
    (hgap : 1 + 2 * ε (pK + pD + 6) κ < P.decryptProb κ m0 + P.decryptProb κ m1) :
    ¬ EmulatesDummyWithin P.toProtocol (fpke P.validMsg P.dummy).toProtocol pSim ε := by
  rintro ⟨S, _, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [decryptProb_add_le_one_add_advantage P S hm0 hm1 hne hd [],
    hadv ∅ _ _ (mitmEnv_polyBounded hK hD m0 m1 false) κ [],
    hadv ∅ _ _ (mitmEnv_polyBounded hK hD m0 m1 true) κ []]
  exact le_of_eq (by ring)

/-- **Concrete Impossibility (`RealizesWithin`):** no `PlainUnauthPKE` exceeding the `1 + 2 * eps`
threshold UC-realizes `fpke P.validMsg P.dummy` within `(g, eps)`. -/
theorem not_realizesWithin_fpke {SK : Type} (P : PlainUnauthPKE SK)
    {pK pD : Polynomial ℕ}
    (hK : ∀ κ, (P.keyGen κ).IsQueryBounded (pK.eval κ))
    (hD : ∀ κ sk c, (P.decrypt κ sk c).IsQueryBounded (pD.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {m0 m1 : List Bool}
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hne : m0 ≠ m1) (hd : P.dummy κ m0 = P.dummy κ m1)
    (hgap : 1 + 2 * ε 1 (pK + pD + 6) κ < P.decryptProb κ m0 + P.decryptProb κ m1) :
    ¬ RealizesWithin P.toProtocol (fpke P.validMsg P.dummy) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pSim ⟨_, hadv⟩ =>
    not_emulatesDummyWithin_fpke P hK hD pSim (ε 1) κ hm0 hm1 hne hd hgap hadv

/-- **Asymptotic Plain-Model Impossibility (`Realizes`):** no `PlainUnauthPKE` with
polynomial-call-bounded `keyGen` and `decrypt` eventually admitting distinct equal-leakage valid
messages with decryption probabilities summing to at least `1 + c` (`c > 0`) UC-realizes `fpke`. -/
theorem not_realizes_fpke {SK : Type} (P : PlainUnauthPKE SK)
    {pK pD : Polynomial ℕ}
    (hK : ∀ κ, (P.keyGen κ).IsQueryBounded (pK.eval κ))
    (hD : ∀ κ sk c, (P.decrypt κ sk c).IsQueryBounded (pD.eval κ))
    {c : ℝ≥0} (hc : 0 < c) {m0 m1 : ℕ → List Bool}
    (hvalid : ∀ᶠ κ in Filter.atTop,
      P.validMsg κ (m0 κ) = true ∧ P.validMsg κ (m1 κ) = true ∧
      m0 κ ≠ m1 κ ∧ P.dummy κ (m0 κ) = P.dummy κ (m1 κ) ∧
      1 + c ≤ P.decryptProb κ (m0 κ) + P.decryptProb κ (m1 κ)) :
    ¬ Realizes P.toProtocol (fpke P.validMsg P.dummy) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pK + pD + 6)
  have ht : Filter.Tendsto (fun κ => 2 * ε κ) Filter.atTop (nhds 0) := by
    simpa using (hε_neg.const_mul 2) 0
  obtain ⟨κ, ⟨hm0, hm1, hne, hd, hcorr⟩, hlt⟩ := (hvalid.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_right hlt 1)
  grw [hcorr, decryptProb_add_le_one_add_advantage P S hm0 hm1 hne hd [],
    hε ∅ _ (mitmEnv_polyBounded hK hD (m0 κ) (m1 κ) false) κ [],
    hε ∅ _ (mitmEnv_polyBounded hK hD (m0 κ) (m1 κ) true) κ []]
  exact le_of_eq (by ring)

/-- **Asymptotic Impossibility for Perfectly Correct Schemes:** no perfectly correct
`PlainUnauthPKE` with polynomial-call-bounded `keyGen` and `decrypt` admitting distinct
equal-leakage valid messages eventually UC-realizes `fpke P.validMsg P.dummy`. -/
theorem not_realizes_fpke_of_perfectlyCorrect {SK : Type} (P : PlainUnauthPKE SK)
    {pK pD : Polynomial ℕ}
    (hK : ∀ κ, (P.keyGen κ).IsQueryBounded (pK.eval κ))
    (hD : ∀ κ sk c, (P.decrypt κ sk c).IsQueryBounded (pD.eval κ))
    (hcorr : P.PerfectlyCorrect) {m0 m1 : ℕ → List Bool}
    (hpairs : ∀ᶠ κ in Filter.atTop,
      P.validMsg κ (m0 κ) = true ∧ P.validMsg κ (m1 κ) = true ∧
      m0 κ ≠ m1 κ ∧ P.dummy κ (m0 κ) = P.dummy κ (m1 κ)) :
    ¬ Realizes P.toProtocol (fpke P.validMsg P.dummy) := by
  refine not_realizes_fpke P hK hD (c := 1) (m0 := m0) (m1 := m1) zero_lt_one ?_
  filter_upwards [hpairs] with κ ⟨hm0, hm1, hne, hd⟩
  exact ⟨hm0, hm1, hne, hd, by rw [hcorr κ (m0 κ) hm0, hcorr κ (m1 κ) hm1]⟩

/-! ### Non-vacuity and boundary witnesses -/

private def otp1Bit : PlainUnauthPKE Bool where
  keyGen _ := ProbComp.unifFin 1 >>= fun k => let b := decide (k = 1); pure ([b], b)
  encrypt _ pk m := match pk, m with | [k], [b] => pure [xor k b] | _, _ => pure []
  decrypt _ sk c := match c with | [b] => pure (some [xor sk b]) | _ => pure none
  validMsg _ m := m.length == 1
  dummy _ m := List.replicate m.length false

private theorem otp1Bit_decryptProb (κ : ℕ) (b : Bool) : otp1Bit.decryptProb κ [b] = 1 := by
  have heq : (otp1Bit.decryptGame κ [b]).eval = PMF.pure true := by
    simp only [PlainUnauthPKE.decryptGame, otp1Bit, ProbComp.eval_bind, ProbComp.eval_unifFin,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ← Bool.xor_assoc, Bool.xor_self,
      Bool.false_xor, decide_true, PMF.bind_const]
  simp only [PlainUnauthPKE.decryptProb, heq, Game.succProbability_pure_true]

private example : ¬ Realizes otp1Bit.toProtocol (fpke otp1Bit.validMsg otp1Bit.dummy) := by
  refine not_realizes_fpke_of_perfectlyCorrect otp1Bit (pK := 1) (pD := 0)
    (m0 := fun _ => [false]) (m1 := fun _ => [true]) ?_ ?_ ?_ ?_
  · intro κ
    simp only [otp1Bit, ProbComp.unifFin, Polynomial.eval_one]
    exact (OracleComp.IsCostBounded.query _).bind_pure
  · intro κ sk c
    rcases c with _ | ⟨_, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ _
  · intro κ m hm
    match m, hm with
    | [b], _ => exact otp1Bit_decryptProb κ b
    | [], hm => simp [otp1Bit] at hm
    | _ :: _ :: _, hm => simp [otp1Bit] at hm
  · exact Filter.Eventually.of_forall fun _ => ⟨rfl, rfl, by decide, rfl⟩

private def noisyOtp1Bit : PlainUnauthPKE Bool where
  keyGen _ := otp1Bit.keyGen 0
  encrypt _ pk m := ProbComp.unifFin 3 >>= fun r =>
    match pk, m with | [k], [b] => pure [xor (xor k b) (decide (r = 0))] | _, _ => pure []
  decrypt _ sk c := otp1Bit.decrypt 0 sk c
  validMsg _ m := m.length == 1
  dummy _ m := List.replicate m.length false

private theorem noisyOtp1Bit_decryptProb (κ : ℕ) (b : Bool) :
    noisyOtp1Bit.decryptProb κ [b] = 3 / 4 := by
  have heq : (noisyOtp1Bit.decryptGame κ [b]).eval true = (3 : ℝ≥0∞) / 4 := by
    simp only [PlainUnauthPKE.decryptGame, noisyOtp1Bit, otp1Bit, ProbComp.eval_bind,
      ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_apply, tsum_fintype, PMF.pure_apply]
    have h4 : ∀ x : Fin 4, (Probability.PMF.uniformOfFintype (Fin 4)) x = (4 : ℝ≥0∞)⁻¹ :=
      fun _ => by simp [Probability.PMF.uniformOfFintype, Fintype.card_fin]
    have h2 : ∀ x : Fin 2, (Probability.PMF.uniformOfFintype (Fin 2)) x = (2 : ℝ≥0∞)⁻¹ :=
      fun _ => by simp [Probability.PMF.uniformOfFintype, Fintype.card_fin]
    have h4s : (∑ y : Fin 4, (4 : ℝ≥0∞)⁻¹ * if decide (y = 0) = false then 1 else 0) = 3 / 4 := by
      rw [Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.reduceEq, decide_true, decide_false, Bool.true_eq_false,
        ↓reduceIte, mul_zero, mul_one, zero_add]
      rw [show (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ = 3 * 4⁻¹ by ring, div_eq_mul_inv]
    have hbit (k : Fin 2) (r : Fin 4) :
        (true = decide ((decide (k = 1) ^^ (decide (k = 1) ^^ b ^^ decide (r = 0))) = b)) ↔
          decide (r = 0) = false := by
      cases b <;> fin_cases k <;> fin_cases r <;> decide
    simp only [Option.some.injEq, List.cons.injEq, and_true]
    change (∑ x : Fin 2, (Probability.PMF.uniformOfFintype (Fin 2)) x *
      ∑ y : Fin 4, (Probability.PMF.uniformOfFintype (Fin 4)) y *
        if true = decide ((decide (x = 1) ^^ (decide (x = 1) ^^ b ^^ decide (y = 0))) = b)
        then 1 else 0) = 3 / 4
    simp only [h2, h4, hbit, h4s, Fin.sum_univ_two, ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]
  rw [PlainUnauthPKE.decryptProb, Game.succProbability, heq, ENNReal.toNNReal_div]
  simp only [ENNReal.toNNReal_ofNat]

private example : 0 < (1 / 4 : ℝ≥0) ∧ (1 / 4 : ℝ≥0) < 1 := by norm_num

private example (S : UnauthPKESim) {ε : ℕ → ℕ → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun (Z : Environment 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ)
        (RoutedNetR PKEOutput UnauthPKENetR)) κ' =>
        (exec noisyOtp1Bit.toProtocol (dummyAdversary 2 _ _) ∅ Z κ' []).eval)
      (fun Z κ' => (exec (fpke noisyOtp1Bit.validMsg noisyOtp1Bit.dummy).toProtocol
        S ∅ Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε) :
    1 / 4 ≤ ε 0 7 := by
  have hK : (noisyOtp1Bit.keyGen 0).IsQueryBounded 1 := by
    simp only [noisyOtp1Bit, otp1Bit, ProbComp.unifFin]
    exact (OracleComp.IsCostBounded.query _).bind_pure
  have hD : ∀ sk c, (noisyOtp1Bit.decrypt 0 sk c).IsQueryBounded 0 := fun _ c => by
    rcases c with _ | ⟨_, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ _
  have h := decryptProb_add_le_of_indistinguishableWithin noisyOtp1Bit S (κ := 0)
    (tK := 1) (tD := 0) (m0 := [false]) (m1 := [true]) rfl rfl (by decide) rfl [] hK hD hind
  rw [noisyOtp1Bit_decryptProb, noisyOtp1Bit_decryptProb] at h
  have hR : (3 / 4 : ℝ) + 3 / 4 ≤ 1 + 2 * (ε 0 7 : ℝ) := by exact_mod_cast h
  exact_mod_cast (by linarith : (1 / 4 : ℝ) ≤ (ε 0 7 : ℝ))

end Cslib.Crypto.Protocols.UC
