/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE.Protocol
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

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
delivered via `deliverKey` (ignoring the `pk'` parameter in `PKEInput.encrypt pk' m` that `fpke`
treats as authoritative) and exposes its ciphertext on `readCiphertext`.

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
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.decryptGame`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.decryptProb`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.PerfectlyCorrect`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol`.
* `Cslib.Crypto.Protocols.UC.honestDecryptEnv`, `Cslib.Crypto.Protocols.UC.mitmEnv`.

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
private def fpkeHonestPending1Step (pk d : List Bool)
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
private def fpkeHonestPending1View (pk d : List Bool) :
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

private theorem handle_corruptRouter_fpke_honestPending1
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (pk d : List Bool)
    (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState) (b : Bool)
    (hrel : FPKEHonestRel dummy κ pk d s b) :
    ∃ s',
      ((corruptRouter (∅ : Finset (Fin 2)) ((fpke validMsg dummy).toProtocol κ ∅)).handle
        (.inr q)).run s = pure ((fpkeHonestPending1Step pk d q b).1, s') ∧
      FPKEHonestRel dummy κ pk d s' (fpkeHonestPending1Step pk d q b).2 := by
  rw [(fpke validMsg dummy).corruptRouter_handle_inr_run_pure κ ∅
    (onIn := PKEState.input validMsg) (onBack := PKEState.backdoor dummy)
    (fun _ _ _ => rfl) (fun _ _ => rfl) q s]
  obtain ⟨hκ, hcor, hpk, hp0, hp1⟩ := hrel
  rcases q with ⟨i, x⟩ | bq
  · refine ⟨s, ?_, hκ, hcor, hpk, hp0, hp1⟩
    erw [routedPure_inl_of_notMem _ _ (Finset.notMem_empty i)]
    rfl
  · refine ⟨(PKEState.backdoor dummy bq s).2, ?_, ?_⟩
    · erw [routedPure_inr]
      refine congrArg (fun r : RoutedNetR PKEOutput PKEBackR => pure (r, _)) ?_
      cases b
      · cases bq <;> simp [PKEState.backdoor, fpkeHonestPending1Step, hpk, hp0, hp1]
      · obtain ⟨m, hm, hd⟩ := hp1
        cases bq <;> simp [PKEState.backdoor, fpkeHonestPending1Step, hκ, hcor, hpk, hp0, hm, hd]
    · cases b
      · cases bq <;> simp [PKEState.backdoor, fpkeHonestPending1Step, FPKEHonestRel,
          hκ, hcor, hpk, hp0, hp1]
      · obtain ⟨m, hm, hd⟩ := hp1
        cases bq
        · simp [PKEState.backdoor, fpkeHonestPending1Step, FPKEHonestRel, hκ, hcor, hpk, hp0,
            hm, hd]
        · simp [PKEState.backdoor, fpkeHonestPending1Step, FPKEHonestRel, hκ, hcor, hpk, hp0,
            hm, hd]
        · simp [PKEState.backdoor, fpkeHonestPending1Step, FPKEHonestRel, hκ, hcor, hpk, hp0,
            hm, hd]
        · simp [PKEState.backdoor, fpkeHonestPending1Step, FPKEHonestRel, hκ, hcor, hpk, hp0, hm]
        · simp [PKEState.backdoor, fpkeHonestPending1Step, FPKEHonestRel, hκ, hcor, hpk, hp0,
            hm, hd]

private def fpkeKeyed (κ : ℕ) (pk : List Bool) : PKEState :=
  { secParam := κ, decryptorCorrupt := false, pk := some pk, ready0 := some (.publicKey pk) }

private def fpkeKeyInv (κ : ℕ) (s : PKEState) : Prop :=
  s = { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen } ∨
    ∃ pk, s = fpkeKeyed κ pk

private theorem fpkeKeyInv_backdoor (dummy : ℕ → List Bool → List Bool) {κ : ℕ}
    (q : PKEBackQ) {s : PKEState} (h : fpkeKeyInv κ s) :
    fpkeKeyInv κ (s.backdoor dummy q).2 := by
  rcases h with rfl | ⟨pk, rfl⟩ <;> cases q <;> simp [fpkeKeyInv, PKEState.backdoor, fpkeKeyed]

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
    s1 = fpkeKeyed κ pk0 := by
  rw [ProbComp.eval_bind] at hx
  obtain ⟨st0, hst0, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  have hs0 : st0.2 = { secParam := κ, decryptorCorrupt := false } :=
    mem_support_execMachine_ideal_init_of_pure (F := fpke validMsg dummy) rfl hst0
  have hk0 : ((fpke validMsg dummy).onInput 0 .keyGen).run st0.2 =
      pure (none, { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen }) := by
    simp [fpke, PKEState.input, hs0, StateT.run]
  uc_norm [Machine.runFrom_bind,
    execMachine_ideal_handle_inl_of_pure (fpke validMsg dummy) S κ ∅ (Finset.notMem_empty 0)
      .keyGen st0 hk0] at hx
  obtain ⟨⟨r1, st1'⟩, hs1, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  have hs1' : (r1, st1') ∈
      (Machine.closeEval ((execMachine (fpke validMsg dummy).toProtocol S κ ∅).runFrom
        (queryAdv (.inr .deliver0))
        (st0.1, { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen }))).support :=
    (Machine.runFrom_query (execMachine (fpke validMsg dummy).toProtocol S κ ∅)
      (.inr (.inr .deliver0)) _).symm ▸ hs1
  have hinv1 : fpkeKeyInv κ st1'.2 :=
    execMachine_ideal_invariant_of_mem_support_runFrom (fpke validMsg dummy) S κ ∅
      (Sum.elim (fun _ => False) (fun _ => True)) (fpkeKeyInv κ)
      (fun _ _ _ h => h.elim) (fun i _ _ hi => (Finset.notMem_empty i hi).elim)
      (fun bq s hs _ hr => by
        erw [show ((fpke validMsg dummy).onBackdoor bq).run s =
            pure (PKEState.backdoor dummy bq s) from rfl,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        exact hr ▸ fpkeKeyInv_backdoor dummy bq hs)
      (queryAdv (.inr .deliver0)) (.query trivial) (Or.inl rfl) hs1'
  have hpoll := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fpke validMsg dummy) (A := S) (κ := κ) (C := ∅) (Finset.notMem_empty 0)
    (x := .poll) (st := st1') (r := (PKEState.input validMsg 0 .poll st1'.2).1)
    (s' := st1'.2) (by
      simp only [fpke, PKEState.input, ↓reduceIte, StateT.run]
      rcases st1'.2.ready0 with _ | (_ | _ | _) <;> rfl) hx
  rcases hinv1 with hnone | ⟨pk, hpk⟩
  · simp [hnone, PKEState.input] at hpoll
  · simp only [hpk, fpkeKeyed, PKEState.input, ↓reduceIte, Option.some.injEq,
      PKEOutput.publicKey.injEq] at hpoll
    exact hpoll.2.2.trans (hpoll.1 ▸ rfl)

/-! ### MITM distinguishing environment and exact real/ideal laws -/

/-- Plain-model MITM environment at `C = empty`: party `0` outputs `pk0`; the attacker draws
`(pkA, skA) <- P.keyGen kappa`, delivers `pkA` to party `1` over the unauthenticated network,
sends `encrypt pk0 (if b then m1 else m0)` to party `1`, reads `c`, decrypts with `skA`, and
returns `decide (m? = some m1)`. Passing `pk0` exercises `fpke`'s honest-key branch in the ideal
world, while `PlainUnauthPKE.toProtocol` ignores the `pk0` parameter and encrypts under the
network-delivered `pkA`. -/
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

private def mitmEnvSuffix {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (pk0 : List Bool) (skA : SK) (m1 m : List Bool) :
    ProbOracleComp
      (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ) (RoutedNetR PKEOutput UnauthPKENetR)) Bool := do
  let _ ← queryParty 1 (.encrypt pk0 m)
  let rc ← queryAdv (.inr .readCiphertext)
  match rc with
  | .inr (.ciphertext (some c)) =>
    let m? ← ProbOracleComp.sample (P.decrypt κ skA c)
    return decide (m? = some m1)
  | _ => return false

private theorem eval_exec_fpke_mitmEnv_suffix {SK : Type} (P : PlainUnauthPKE SK)
    (S : UnauthPKESim) {κ : ℕ} {m1 m : List Bool}
    (hm : P.validMsg κ m = true) (pk0 : List Bool) (skA : SK)
    (st1 : (S κ ∅).State) (s1 : PKEState) (hs1 : s1 = fpkeKeyed κ pk0) :
    (Prod.fst <$> Machine.closeProgram
      ((execMachine (fpke P.validMsg P.dummy).toProtocol S κ ∅).runFrom
        (mitmEnvSuffix P κ pk0 skA m1 m) (st1, s1))).eval =
    (Machine.closeProgram
      ((fpkeHonestPending1View pk0 (P.dummy κ m)).runFrom
        (((S κ ∅).handle (.inr .readCiphertext)).run st1) true)).eval.bind fun y =>
      let ⟨⟨rc, _⟩, _⟩ := y
      match rc with
      | .inr (.ciphertext (some c)) =>
        (P.decrypt κ skA c).eval.map fun m? => decide (m? = some m1)
      | _ => PMF.pure false := by
  subst hs1
  have hstep1 : ((fpke P.validMsg P.dummy).onInput 1 (.encrypt pk0 m)).run (fpkeKeyed κ pk0) =
      pure (none, { fpkeKeyed κ pk0 with pending1 := some (pk0, m) }) := by
    simp [fpke, PKEState.input, fpkeKeyed, hm, StateT.run]
  uc_norm [mitmEnvSuffix, Machine.runFrom_bind,
    execMachine_ideal_handle_inl_of_pure (fpke P.validMsg P.dummy) S κ ∅ (Finset.notMem_empty 1)
      (.encrypt pk0 m) (st1, fpkeKeyed κ pk0) hstep1,
    execMachine_handle_inr (fpke P.validMsg P.dummy).toProtocol S κ ∅]
  let post : RoutedNetR PKEOutput UnauthPKENetR → ProbOracleComp OracleSpec.empty Bool := fun
    | .inr (.ciphertext (some c)) =>
      ProbOracleComp.sample (P.decrypt κ skA c) >>= fun m? => pure (decide (m? = some m1))
    | _ => pure false
  have hinter := Machine.runFrom_interpret_intertwine
    (corruptRouter (∅ : Finset (Fin 2)) ((fpke P.validMsg P.dummy).toProtocol κ ∅))
    (fpkeHonestPending1View pk0 (P.dummy κ m))
    (fun q => ProbOracleComp.query (.inr q)) ProbOracleComp.query (fun _ => True)
    (FPKEHonestRel P.dummy κ pk0 (P.dummy κ m))
    (((S κ ∅).handle (.inr .readCiphertext)).run st1)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    { fpkeKeyed κ pk0 with pending1 := some (pk0, m) } true
    ⟨rfl, rfl, rfl, rfl, ⟨m, rfl, rfl⟩⟩ (fun y => post y.1.1) (fun y => post y.1.1)
    (fun _ _ _ _ => rfl) fun q s' b' k₁ k₂ _ hrel hk => by
      obtain ⟨s'', hs'', hrel''⟩ :=
        handle_corruptRouter_fpke_honestPending1 P.validMsg P.dummy κ pk0 (P.dummy κ m) q s' b' hrel
      uc_norm [Machine.runFrom_query, hs'', fpkeHonestPending1View]
      exact hk _ s'' _ hrel''
  have hsum : (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec
      (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR))) (.inl k))
      ProbOracleComp.query) = OracleComp.query := by
    funext q; cases q <;> rfl
  rw [hsum, OracleComp.interpret_query_eq_self] at hinter
  have heval := congrArg (fun p => (Machine.closeProgram p).eval) hinter
  simp only [Machine.closeProgram_bind, ProbComp.eval_bind] at heval
  refine (congrArg (PMF.bind _) (funext fun ⟨⟨rc, _⟩, _⟩ => ?_)).trans
    (heval.trans (congrArg (PMF.bind _) (funext fun ⟨⟨rc, _⟩, _⟩ => ?_)))
  · rcases rc with _ | ⟨_ | (_ | c) | _⟩ <;> uc_norm [post, map_eq_bind_pure_comp]
  · rcases rc with _ | ⟨_ | (_ | c) | _⟩ <;> uc_norm [post, map_eq_bind_pure_comp]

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
          fun y => (Prod.fst <$> Machine.closeProgram
            (M.runFrom (mitmEnvSuffix P κ pk0 skA m1 (if b then m1 else m0)) y.2)).eval
    | _ => PMF.pure false
  have hsplit (b : Bool) :
      (exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 b) κ z).eval =
        (M.init >>= fun s0 => Machine.closeProgram (M.runFrom pre s0)).eval.bind (suf b) := by
    rw [exec, Machine.run, Machine.link]
    change (Machine.closeProgram (ProbOracleComp.sample M.init >>= fun s0 =>
      Prod.fst <$> M.runFrom (pre >>= fun rpk =>
        match rpk with
        | some (.publicKey pk0) =>
          ProbOracleComp.sample (P.keyGen κ) >>= fun ⟨pkA, skA⟩ =>
            queryAdv (.inr (.deliverKey pkA)) >>= fun _ =>
              mitmEnvSuffix P κ pk0 skA m1 (if b then m1 else m0)
        | _ => return false) s0)).eval = _
    uc_norm [Machine.runFrom_bind, suf]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rpk, st⟩ _ => ?_
    rcases rpk with _ | ⟨pk0 | _ | _⟩ <;> uc_norm [suf]
  rw [hsplit false, hsplit true]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rpk, st0, s0⟩ hx => ?_
  rcases rpk with _ | ⟨pk0 | _ | _⟩ <;> try rfl
  have hs0 := execMachine_fpke_postKey_mem P.validMsg P.dummy S κ pk0 st0 s0 hx
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pkA, skA⟩ _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rdel, st1, s1⟩ hy => ?_
  have hs1 : s1 = fpkeKeyed κ pk0 :=
    execMachine_ideal_invariant_of_mem_support_runFrom (fpke P.validMsg P.dummy) S κ ∅
      (Sum.elim (fun _ => False) (fun _ => True)) (· = fpkeKeyed κ pk0)
      (fun _ _ _ h => h.elim) (fun i _ _ hi => (Finset.notMem_empty i hi).elim)
      (fun bq s hs _ hr => by
        erw [show ((fpke P.validMsg P.dummy).onBackdoor bq).run s =
            pure (PKEState.backdoor P.dummy bq s) from rfl,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr; subst hs
        cases bq <;> simp [PKEState.backdoor, fpkeKeyed] <;> rfl)
      (queryAdv (.inr (.deliverKey pkA))) (.query trivial) hs0 hy
  have h0 := eval_exec_fpke_mitmEnv_suffix P S (m1 := m1) hm0 pk0 skA st1 s1 hs1
  have h1 := eval_exec_fpke_mitmEnv_suffix P S (m1 := m1) hm1 pk0 skA st1 s1 hs1
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact h0.trans ((by rw [hd] : _ = _).trans h1.symm)

/-! ### Quantitative trade-off and impossibility theorems -/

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
  have hsum : q (some m0) + q (some m1) ≤ 1 := by
    rw [← Finset.sum_pair (fun h => hne (Option.some.inj h)), ← q.tsum_coe]
    exact sum_le_tsum ({some m0, some m1} : Finset (Option (List Bool)))
  rw [h0, h1, ← ENNReal.coe_le_coe]
  simpa [Game.succProbability, Probability.PMF.map_decide_eq_apply_true,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hsum

/-- **Quantitative Plain-Model MITM Trade-off:** for distinct valid messages `m0, m1` with equal
leakage and every simulator `S`, `P.decryptProb kappa m0 + P.decryptProb kappa m1` is at most `1`
plus the sum of `S`'s distinguishing advantages on `mitmEnv P m0 m1 false` and
`mitmEnv P m0 m1 true`. -/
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
