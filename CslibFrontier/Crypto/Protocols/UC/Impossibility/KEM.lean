/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.KEM.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility Trade-Offs for Ideal UC KEM (`fkem`)

This module proves original quantitative lower bounds and impossibility theorems against the ideal
two-party pull-port key encapsulation mechanism functionality `fkem`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean`) at `C = empty` (no corrupted parties)
without authenticated channels or PKI, using the static-corruption call-bounded UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`) and the wrappers of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM/Protocol.lean`.

## Two distinct plain-model attack surfaces

Because `fkem` routes `pk` from receiver `0`'s `poll` to sender `1`'s `encap pk` and `c` from
sender `1`'s `poll` to receiver `0`'s `decap c` through the environment `Z`, an environment that
faithfully forwards `pk` and `c` already provides an authenticated channel for those values.
Accordingly, this module separates and states honestly two distinct results:

1. **Unauthenticated public-key delivery (`toUnauthProtocol`, `mitmEnv`):**
   Receiver `0` samples `(pk0, sk0)` and exposes `pk0` on the network port; the network delivery
   command `deliverKeyGen pk` sets the public key output on `0.poll` to the network-supplied `pk`,
   mirroring `fkem`'s `KEMBackQ.deliverKeyGen pk` transition. Sender `1` faithfully uses `Z`'s
   input `pk'`, and receiver `0` faithfully uses `Z`'s input `c'` with its secret key `sk0`.
   An active man-in-the-middle environment `mitmEnv` (with purely polynomial call budget
   `pKG + pD + 6`, no unbounded local computation) generates its own `(pkA, skA)`, injects `pkA` on
   `deliverKeyGen pkA`, relays `encap`, and decapsulates `c` with `skA` to recover sender `1`'s
   key with exact probability `scheme.correctProb kappa`. Against `fkem sampleKey` (even with an
   unbounded simulator `S`), `1` receives a fresh key independent of `skA` and `c`, so `mitmEnv`
   succeeds with probability at most `eps` whenever every atom of `(sampleKey kappa).eval` is at
   most `eps` (and at most `((2 : NNReal) ^ keyLen kappa)^(-1)` for `fkemUniform keyLen`).

2. **Authenticated own-key delivery (`toProtocol`, `keyPredictEnv`):**
   Even when `deliverKeyGen` ignores its `pk` argument so receiver `0` always outputs its own
   sampled `pk0` (no network tampering with `pk`, `c`, or `k` at all), a computationally unbounded
   environment `keyPredictEnv guess` with constant call budget `6` (`0` private samples) computes
   the MAP predictor `guess pk c` maximizing `Pr[K = k | pk, c]` and achieves success probability
   at least `scheme.correctProb kappa`. Against `fkem sampleKey`, every simulator `S` achieves at
   most `eps`. This rules out statistical call-bounded `UC.Realizes` (not computational IND-CCA2
   realization, since `Z` copying `pk0` to `1.encap pk0` acts as an authenticated public-key
   channel in the computational setting).

## Honest scope and model boundaries

- `UC.EmulatesWithin`, `UC.RealizesWithin`, and `UC.Realizes` are statistical, call-bounded
  notions: local computation is unbounded and budgets count external queries plus private coin
  samples.
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `toUnauthProtocol` models active public-key substitution only via `deliverKeyGen pk`; receiver
  `0`'s `decap` and sender `1`'s `encap` do not accept network-injected keys or ciphertexts.
- Closed non-vacuous `private example` witnesses at the end instantiate `echoKEMScheme`
  (`correctProb = 1`, `maxAtom = 1/4`, advantage `>= 3/4` against `fkemUniform (fun _ => 2)`) and
  `randKEMScheme` (`correctProb = 1/4 = maxAtom`, demonstrating exact tightness of the trade-off).

## Main definitions

* `Cslib.Crypto.Protocols.UC.keyPredictEnv`, `Cslib.Crypto.Protocols.UC.mitmEnv`: MAP predictor
  and query-bounded active MITM environments at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.succProbability_exec_fkem_sessionGuess_le`,
  `succProbability_exec_fkemUniform_sessionGuess_le`: ideal-world upper bounds at `C = empty` for
  arbitrary simulators.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_keyPredictEnv`, `isExtQueryBounded_keyPredictEnv`,
  `eval_exec_real_keyPredictEnv`, `exists_mapPredictor`: budgets, exact law, and MAP lower bound.
* `Cslib.Crypto.Protocols.UC.correctProb_le_maxAtom_add_advantage`,
  `not_emulatesDummyWithin_fkem`, `not_realizesWithin_fkem`, `not_realizes_fkem`,
  `not_realizes_fkemUniform`: trade-off and statistical impossibility for `toProtocol`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_mitmEnv`, `isExtQueryBounded_mitmEnv`,
  `eval_exec_real_mitmEnv_unauth`, `correctProb_le_maxAtom_add_advantage_unauth`,
  `not_emulatesDummyWithin_fkem_unauth`, `not_realizesWithin_fkem_unauth`,
  `not_realizes_fkem_unauth`, `not_realizes_fkemUniform_unauth`: trade-off and query-bounded
  active MITM impossibility for `toUnauthProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2: KEM context.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Ideal-world decoupling for `fkem` at `C = empty` -/

namespace Internal

private def kemPreEncapInv (κ : ℕ) (s : KEMState) : Prop :=
  s.secParam = κ ∧ s.receiverCorrupt = false ∧
    s.pending1 = none ∧ s.ready1 = none ∧ s.table = [] ∧
    ∀ pk, s.ready0 = some (.publicKey pk) → s.pk = some pk

private theorem kemPreEncapInv_step (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (q : RoutedNetQ 2 KEMInput KEMBackQ) (s : KEMState) (hs : kemPreEncapInv κ s)
    {r : RoutedNetR KEMOutput KEMBackR × KEMState}
    (hr : r ∈ (Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).handle
        (.inr q)).run (s : (corruptRouter (∅ : Finset (Fin 2))
          ((fkem sampleKey).toProtocol κ ∅)).State))).support) :
    kemPreEncapInv κ r.2 := by
  rcases hs with ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
  rcases q with ⟨i, x⟩ | bq
  · rw [closeEval_corruptRouter_inr_inl_notMem (∅ : Finset (Fin 2))
      ((fkem sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x s] at hr
    supp_cases hr
    exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
  · rw [closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2))
      ((fkem sampleKey).toProtocol κ ∅) bq s] at hr
    supp_cases hr with ⟨⟨br, s'⟩, hbr, rfl⟩
    simp only [IdealFunctionality.toProtocol, fkem, StateT.run, Machine.closeEval,
      Machine.closeProgram_sample] at hbr
    cases bq with
    | readPending0 =>
      rcases h0 : s.pending0 with _ | (_ | c)
      · simp only [KEMState.onBackdoor, h0] at hbr
        supp_cases hbr; exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
      · simp only [KEMState.onBackdoor, h0] at hbr
        supp_cases hbr; exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
      · simp only [KEMState.onBackdoor, h0] at hbr
        split_ifs at hbr <;> supp_cases hbr <;> exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
    | readPending1 =>
      dsimp only [KEMState.onBackdoor] at hbr
      supp_cases hbr
      exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
    | deliverKeyGen _ =>
      dsimp only [KEMState.onBackdoor] at hbr
      split_ifs at hbr <;> supp_cases hbr
      · exact ⟨hsec, hcor, hp1, hr1, htbl, fun _ h => by cases h; rfl⟩
      · exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
    | deliverEncap _ _ =>
      simp only [KEMState.onBackdoor, hp1] at hbr
      supp_cases hbr
      exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
    | deliverDecap _ =>
      rcases h0 : s.pending0 with _ | (_ | c) <;>
        simp only [KEMState.onBackdoor, h0] at hbr <;> supp_cases hbr
      · exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
      · exact ⟨hsec, hcor, hp1, hr1, htbl, hpk⟩
      · exact ⟨hsec, hcor, hp1, hr1, htbl, fun pk h => by
          dsimp only at h
          split_ifs at h <;> cases h⟩

private theorem kemPreEncapInv_runFrom {α : Type} (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR)) α)
    {s : KEMState} (hs : kemPreEncapInv κ s)
    {x : α × KEMState}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).runFrom
        (liftNet prog) s)).support) :
    kemPreEncapInv κ x.2 := by
  have hcl := closeEval_runFrom_liftNet
    (corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)) prog s
  rw [hcl] at hx
  exact ProbOracleComp.runWith_invariant
    (oracle := fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).handle
        (.inr q)).run t))
    (invariant := kemPreEncapInv κ)
    (fun q t ht _ _ hy => kemPreEncapInv_step sampleKey κ q t ht hy) prog s hs x.1 x.2 hx

private def kemPostEncapInv (κ : ℕ) (pk : List Bool) (s : KEMState) : Prop :=
  s.secParam = κ ∧ s.receiverCorrupt = false ∧ s.pk = some pk ∧
    ((s.pending1 = some pk ∧ s.ready1 = none ∧ s.table = []) ∨
      ∃ c, s.pending1 = none ∧ s.ready1 = some (c, []) ∧ s.table = [(c, [])])

private noncomputable def kemPostEncapDist (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (s : KEMState) : PMF KEMState :=
  match s.ready1 with
  | none => PMF.pure s
  | some (c, _) => (sampleKey κ).eval.map fun k =>
      { s with ready1 := some (c, k), table := [(c, k)] }

private def kemPostEncapStep (q : KEMBackQ) (s : KEMState) : KEMBackR × KEMState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decap c) =>
      if !s.receiverCorrupt && (s.table.lookup c).isSome then
        (.pending0 (some .decapRecorded), s)
      else (.pending0 (some (.decap c)), s)
  | .readPending1 => (.pending1 s.pending1, s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncap c _ =>
    match s.pending1 with
    | none => (.ack, s)
    | some pk' =>
      if !s.receiverCorrupt && s.pk == some pk' then
        if (s.table.lookup c).isSome then (.ack, s)
        else (.ack, { s with pending1 := none, ready1 := some (c, []), table := [(c, [])] })
      else (.ack, { s with pending1 := none, ready1 := some (c, []) })
  | .deliverDecap k? =>
    match s.pending0 with
    | some (.decap c) =>
      let r0' :=
        if !s.receiverCorrupt && (s.table.lookup c).isSome then KEMReady0.decapTable c
        else KEMReady0.key k?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private theorem kemPostEncapStep_inv {κ : ℕ} {pk : List Bool} {s : KEMState}
    (hs : kemPostEncapInv κ pk s) (q : KEMBackQ) :
    kemPostEncapInv κ pk (kemPostEncapStep q s).2 := by
  rcases hs with ⟨hsec, hcor, hpk, hst⟩
  cases q with
  | readPending0 =>
    rcases hp0 : s.pending0 with _ | (_ | _) <;>
      simp only [kemPostEncapStep, hp0]
    · exact ⟨hsec, hcor, hpk, hst⟩
    · exact ⟨hsec, hcor, hpk, hst⟩
    · split_ifs <;> exact ⟨hsec, hcor, hpk, hst⟩
  | readPending1 => exact ⟨hsec, hcor, hpk, hst⟩
  | deliverKeyGen _ =>
    simp only [kemPostEncapStep, hpk, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨hsec, hcor, hpk, hst⟩
  | deliverEncap c _ =>
    rcases hst with ⟨hp1, hr1, htbl⟩ | ⟨c0, hp1, hr1, htbl⟩
    · simp only [kemPostEncapStep, hp1, hcor, Bool.not_false, hpk, beq_self_eq_true,
        Bool.and_self, ↓reduceIte, htbl, List.lookup_nil, Option.isSome_none, Bool.false_eq_true]
      exact ⟨hsec, rfl, rfl, Or.inr ⟨c, rfl, rfl, rfl⟩⟩
    · simp only [kemPostEncapStep, hp1]
      exact ⟨hsec, hcor, hpk, Or.inr ⟨c0, hp1, hr1, htbl⟩⟩
  | deliverDecap _ =>
    rcases hp0 : s.pending0 with _ | (_ | _) <;>
      simp only [kemPostEncapStep, hp0] <;> exact ⟨hsec, hcor, hpk, hst⟩

private theorem kemPostEncapDist_bind_onBackdoor (sampleKey : ℕ → ProbComp (List Bool))
    {κ : ℕ} {pk : List Bool} {s : KEMState} (hs : kemPostEncapInv κ pk s) (q : KEMBackQ) :
    (kemPostEncapDist sampleKey κ s).bind (fun sR => (sR.onBackdoor sampleKey q).eval) =
      let res := kemPostEncapStep q s
      (kemPostEncapDist sampleKey κ res.2).map fun sR' => (res.1, sR') := by
  rcases hs with ⟨hsec, hcor, hpk, hst⟩
  rcases hst with ⟨hp1, hr1, htbl⟩ | ⟨c0, hp1, hr1, htbl⟩
  · simp only [kemPostEncapDist, hr1, PMF.pure_bind]
    cases q with
    | readPending0 =>
      rcases hp0 : s.pending0 with _ | (_ | _) <;>
        simp [KEMState.onBackdoor, kemPostEncapStep, hp0, hcor, htbl, hr1, ProbComp.eval_pure]
    | readPending1 =>
      simp [KEMState.onBackdoor, kemPostEncapStep, hr1, ProbComp.eval_pure]
    | deliverKeyGen _ =>
      simp [KEMState.onBackdoor, kemPostEncapStep, hpk, hr1, ProbComp.eval_pure]
    | deliverEncap c _ =>
      simp only [KEMState.onBackdoor, kemPostEncapStep, hp1, hcor, Bool.not_false, hpk,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, htbl, List.lookup_nil, Option.isSome_none,
        Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, hsec, PMF.map_comp]
      rfl
    | deliverDecap _ =>
      rcases hp0 : s.pending0 with _ | (_ | _) <;>
        simp [KEMState.onBackdoor, kemPostEncapStep, hp0, hcor, htbl, hr1, ProbComp.eval_pure]
  · simp only [kemPostEncapDist, hr1, PMF.bind_map]
    cases q with
    | readPending0 =>
      rcases hp0 : s.pending0 with _ | (_ | c')
      · simp only [KEMState.onBackdoor, kemPostEncapStep, hp0, hr1, ProbComp.eval_pure,
          PMF.map_comp, Function.comp_def]
        rfl
      · simp only [KEMState.onBackdoor, kemPostEncapStep, hp0, hr1, ProbComp.eval_pure,
          PMF.map_comp, Function.comp_def]
        rfl
      · simp only [KEMState.onBackdoor, kemPostEncapStep, hp0, hcor, Bool.not_false, htbl,
          List.lookup_cons, Bool.true_and]
        cases hc : c' == c0 <;>
          simp [Function.comp_def, List.lookup, hc, hr1, hcor, hp0, PMF.map, ProbComp.eval_pure]
    | readPending1 =>
      simp only [KEMState.onBackdoor, kemPostEncapStep, hp1, hr1, ProbComp.eval_pure, PMF.map_comp,
        Function.comp_def]
      rfl
    | deliverKeyGen _ =>
      simp only [KEMState.onBackdoor, kemPostEncapStep, hpk, hr1, ProbComp.eval_pure, PMF.map_comp,
        Function.comp_def, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
    | deliverEncap _ _ =>
      simp only [KEMState.onBackdoor, kemPostEncapStep, hp1, hr1, ProbComp.eval_pure, PMF.map_comp,
        Function.comp_def]
      rfl
    | deliverDecap _ =>
      rcases hp0 : s.pending0 with _ | (_ | c')
      · simp only [KEMState.onBackdoor, kemPostEncapStep, hp0, hr1, ProbComp.eval_pure,
          PMF.map_comp, Function.comp_def]
        rfl
      · simp only [KEMState.onBackdoor, kemPostEncapStep, hp0, hr1, ProbComp.eval_pure,
          PMF.map_comp, Function.comp_def]
        rfl
      · simp only [KEMState.onBackdoor, kemPostEncapStep, hp0, hcor, Bool.not_false, htbl,
          List.lookup_cons, Bool.true_and]
        cases hc : c' == c0 <;>
          simp [Function.comp_def, List.lookup, hc, hr1, PMF.map]

private def kemPostEncapRouterStep (q : RoutedNetQ 2 KEMInput KEMBackQ) (s : KEMState) :
    RoutedNetR KEMOutput KEMBackR × KEMState :=
  match q with
  | .inl _ => (.inl none, s)
  | .inr bq =>
    let res := kemPostEncapStep bq s
    (.inr res.1, res.2)

private theorem kemPostEncapRouterStep_inv {κ : ℕ} {pk : List Bool} {s : KEMState}
    (hs : kemPostEncapInv κ pk s) (q : RoutedNetQ 2 KEMInput KEMBackQ) :
    kemPostEncapInv κ pk (kemPostEncapRouterStep q s).2 := by
  rcases q with ⟨_, _⟩ | bq
  · exact hs
  · exact kemPostEncapStep_inv hs bq

private theorem kemPostEncapDist_bind_runFrom {α : Type}
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {pk : List Bool}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR)) α)
    {s : KEMState} (hs : kemPostEncapInv κ pk s) :
    (kemPostEncapDist sampleKey κ s).bind (fun sR =>
      Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).runFrom
          (liftNet prog) sR)) =
      (ProbOracleComp.runWith
        (fun q t => PMF.pure (kemPostEncapRouterStep q t)) prog s).bind fun (a, s') =>
        (kemPostEncapDist sampleKey κ s').map fun sR' => (a, sR') := by
  let R := corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (oracle := fun q t => PMF.pure (kemPostEncapRouterStep q t))
    (oracle' := fun q t => Machine.closeEval ((R.handle (.inr q)).run t))
    (relate := kemPostEncapDist sampleKey κ)
    (invariant := kemPostEncapInv κ pk)
    (preserve := fun q t ht _ _ hy => by
      simp only [PMF.mem_support_pure_iff] at hy
      rcases Prod.mk.inj hy with ⟨_, rfl⟩
      exact kemPostEncapRouterStep_inv ht q)
    (step := fun q t ht => by
      simp only [PMF.pure_bind]
      rcases q with ⟨i, x⟩ | bq
      · simp only [kemPostEncapRouterStep, R]
        rfl
      · simp only [kemPostEncapRouterStep]
        have hb := kemPostEncapDist_bind_onBackdoor sampleKey ht bq
        have hr : ∀ sR : KEMState,
            Machine.closeEval ((R.handle (.inr (.inr bq))).run sR) =
              (sR.onBackdoor sampleKey bq).eval.map
                (fun p : KEMBackR × KEMState =>
                  ((Sum.inr p.1 : RoutedNetR KEMOutput KEMBackR), p.2)) := by
          intro sR
          rw [closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2))
            ((fkem sampleKey).toProtocol κ ∅) bq sR]
          simp only [IdealFunctionality.toProtocol, fkem, StateT.run, Machine.closeEval,
            Machine.closeProgram_sample]
          rfl
        have h1 : (kemPostEncapDist sampleKey κ t).bind (fun sR =>
              Machine.closeEval ((R.handle (.inr (.inr bq))).run sR)) =
            (kemPostEncapDist sampleKey κ t).bind (fun sR =>
              (sR.onBackdoor sampleKey bq).eval.map
                (fun p : KEMBackR × KEMState =>
                  ((Sum.inr p.1 : RoutedNetR KEMOutput KEMBackR), p.2))) :=
          congrArg _ (funext hr)
        have h2 : (kemPostEncapDist sampleKey κ t).bind (fun sR =>
              (sR.onBackdoor sampleKey bq).eval.map
                (fun p : KEMBackR × KEMState =>
                  ((Sum.inr p.1 : RoutedNetR KEMOutput KEMBackR), p.2))) =
            (kemPostEncapDist sampleKey κ (kemPostEncapStep bq t).2).map fun sR' =>
              ((Sum.inr (kemPostEncapStep bq t).1 : RoutedNetR KEMOutput KEMBackR), sR') := by
          rw [← PMF.map_bind, hb, PMF.map_comp]
          rfl
        exact (h1.trans h2).symm)
    prog s hs
  have hlift : ((kemPostEncapDist sampleKey κ s).bind fun sR =>
        Machine.closeEval (R.runFrom (liftNet prog) sR)) =
      (kemPostEncapDist sampleKey κ s).bind
        (ProbOracleComp.runWith (fun q t => Machine.closeEval ((R.handle (.inr q)).run t)) prog) :=
    congrArg _ (funext fun sR => closeEval_runFrom_liftNet R prog sR)
  exact hlift.trans hsim.symm

private theorem kemPostEncapHandler_inv_runWith {α : Type} {κ : ℕ} {pk : List Bool}
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR)) α)
    {s0 : KEMState} (hs0 : kemPostEncapInv κ pk s0)
    {x : α × KEMState}
    (hx : x ∈ (ProbOracleComp.runWith
      (fun q t => PMF.pure (kemPostEncapRouterStep q t)) p s0).support) :
    kemPostEncapInv κ pk x.2 :=
  ProbOracleComp.runWith_invariant
    (oracle := fun q t => PMF.pure (kemPostEncapRouterStep q t))
    (invariant := kemPostEncapInv κ pk)
    (fun q t ht _ _ hy => by
      simp only [PMF.mem_support_pure_iff] at hy
      rcases Prod.mk.inj hy with ⟨_, rfl⟩
      exact kemPostEncapRouterStep_inv ht q) p s0 hs0 x.1 x.2 hx

private theorem succProbability_postEncap_tail_le
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {pk : List Bool} {ε : ℝ≥0}
    (hBound : ∀ k, (sampleKey κ).eval k ≤ (ε : ℝ≥0∞))
    (guess : List Bool → ProbComp (Option (List Bool)))
    (s : KEMState) (hs : kemPostEncapInv κ pk s) :
    ((kemPostEncapDist sampleKey κ s).bind fun sR =>
      match (sR.onInput 1 .poll).1 with
      | some (.encapped c k) =>
        (guess c).eval.map fun k? => decide (k? = some k)
      | _ => PMF.pure false) true ≤ (ε : ℝ≥0∞) := by
  rcases hs with ⟨_, _, _, ⟨_, hr1, _⟩ | ⟨c, _, hr1, _⟩⟩
  · simp [kemPostEncapDist, hr1, KEMState.onInput]
  · simp only [kemPostEncapDist, hr1, Function.comp_def, KEMState.onInput,
      show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun k? _ => ?_
    rcases k? with _ | kg
    · simp
    · have hkg : ((sampleKey κ).eval.bind fun k => PMF.pure (decide (some kg = some k))) true =
          (sampleKey κ).eval kg := by
        simpa only [PMF.map, Function.comp_def, Option.some.injEq, eq_comm] using
          Probability.PMF.map_decide_eq_apply_true (sampleKey κ).eval kg
      rw [hkg]
      exact hBound kg

private theorem exists_max_of_tsum_le_one {α : Type*} [Inhabited α] (f : α → ℝ≥0∞)
    (hf : ∑' a, f a ≤ 1) : ∃ a, ∀ b, f b ≤ f a := by
  by_cases h0 : ∀ a, f a = 0
  · exact ⟨default, fun b => by simp [h0 b]⟩
  · push Not at h0
    obtain ⟨a0, ha0⟩ := h0
    have hne_top : f a0 ≠ ⊤ :=
      ((le_tsum f a0).trans hf).trans_lt ENNReal.one_lt_top |>.ne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr ha0)
    have hfin : {b : α | f a0 ≤ f b}.Finite := by
      by_contra hinf
      obtain ⟨T, hT_sub, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf n
      have h1 : (n : ℝ≥0∞) * f a0 ≤ ∑ b ∈ T, f b := by
        calc (n : ℝ≥0∞) * f a0 = ∑ _ ∈ T, f a0 := by rw [Finset.sum_const, hT_card, nsmul_eq_mul]
          _ ≤ ∑ b ∈ T, f b := Finset.sum_le_sum fun b hb => hT_sub hb
      have h2 : ∑ b ∈ T, f b ≤ 1 := (sum_le_tsum T).trans hf
      have h3 : 1 < (n : ℝ≥0∞) * f a0 := by
        calc (1 : ℝ≥0∞) = (f a0)⁻¹ * f a0 := (ENNReal.inv_mul_cancel ha0 hne_top).symm
          _ < (n : ℝ≥0∞) * f a0 := ENNReal.mul_lt_mul_left ha0 hne_top hn
      exact not_lt_of_ge (h1.trans h2) h3
    obtain ⟨a, ha_mem, ha_max⟩ :=
      hfin.toFinset.exists_max_image f ⟨a0, hfin.mem_toFinset.mpr (show f a0 ≤ f a0 from le_rfl)⟩
    refine ⟨a, fun b => ?_⟩
    by_cases hb : f a0 ≤ f b
    · exact ha_max b (hfin.mem_toFinset.mpr hb)
    · exact (le_of_not_ge hb).trans (hfin.mem_toFinset.mp ha_mem)

private theorem uniformBits_atom_le (n : ℕ) (k : List Bool) :
    ((BitString.uniformBits n).eval k).toNNReal ≤ ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [BitString.eval_uniformBits]
  have hle : BitString.uniformList n k ≤ ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (BitString.uniformList_apply_le n k).trans_eq (by
      rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat])
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

end Internal

/-- **Ideal-world upper bound for `kemSessionGuessEnv` at `C = empty`:** for every key sampler
`sampleKey`, every simulator `S` (without any budget restriction), and every `eps : NNReal`
bounding every key atom `((sampleKey kappa).eval k).toNNReal <= eps`, `kemSessionGuessEnv` succeeds
against `fkem sampleKey` with probability at most `eps`. -/
theorem succProbability_exec_fkem_sessionGuess_le
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR stZ : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    Game.succProbability
      (exec (fkem sampleKey).toProtocol S ∅
        (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval ≤ ε := by
  have hB : ∀ k, (sampleKey κ).eval k ≤ (ε : ℝ≥0∞) := fun k => by
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ k)]
    exact ENNReal.coe_le_coe.mpr (hBound k)
  refine ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans ?_)
  change (exec (fkem sampleKey).toProtocol S ∅
    (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval true ≤ (ε : ℝ≥0∞)
  let M := execMachine (fkem sampleKey).toProtocol S κ ∅
  have hinit0 : (execMachine (fkem sampleKey).toProtocol S κ ∅).init.eval =
      ((S κ ∅).init.eval).map fun stS0 =>
        (stS0, ({ secParam := κ, receiverCorrupt := false } : KEMState)) := by
    simp only [execMachine, Machine.comp_init, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fkem, Finset.notMem_empty, decide_false]
    uc_norm [PMF.bind_pure_comp, Function.comp_def]
  let body (stZ0 : stZ) : ProbOracleComp (execSpec 2 KEMInput KEMOutput AdvQ AdvR) Bool := do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (adv1 stZ0)
    let out0 ← queryParty 0 .poll
    match out0 with
    | some (.publicKey pkOut) =>
      let _ ← queryParty 1 (.encap pkOut)
      let _ ← queryAdv (adv2 stZ0 pkOut)
      let out1 ← queryParty 1 .poll
      match out1 with
      | some (.encapped c k) =>
        let k? ← ProbOracleComp.sample (guess κ stZ0 pkOut c)
        pure (decide (k? = some k))
      | _ => pure false
    | _ => pure false
  rw [show (exec (fkem sampleKey).toProtocol S ∅
      (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval true =
      ((setup κ z).eval.bind fun stZ0 =>
        ((S κ ∅).init.eval.bind fun stS0 =>
          (Machine.closeEval (M.runFrom (body stZ0)
            (stS0, ({ secParam := κ, receiverCorrupt := false } : KEMState)))).map Prod.fst)) true
      by
        rw [exec, Machine.run, Machine.link]
        uc_norm [kemSessionGuessEnv, body, hinit0, PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]
        rfl]
  refine Probability.PMF.bind_apply_le_on_support _ fun stZ0 _ => ?_
  refine Probability.PMF.bind_apply_le_on_support _ fun stS0 _ => ?_
  have hPre0 : Internal.kemPreEncapInv κ
      ({ secParam := κ, receiverCorrupt := false, pending0 := some .keyGen } : KEMState) :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  let stS0L : (liftAdversary (n := 2) (In := KEMInput) (Out := KEMOutput) (S κ ∅)).State := stS0
  let s0R : (corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).State :=
    { secParam := κ, receiverCorrupt := false }
  let s0M : M.State := (stS0L, s0R)
  change ((Machine.closeEval (M.runFrom (body stZ0) s0M)).map Prod.fst) true ≤ _
  dsimp only [body]
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    show ((M.handle (.inl (0, .keyGen))).run s0M) =
      pure (none, (stS0L, { secParam := κ, receiverCorrupt := false, pending0 := some .keyGen }))
      from rfl]
  uc_norm
  rw [show (M.handle (.inr (adv1 stZ0))).run
        (stS0L, ({ secParam := κ, receiverCorrupt := false, pending0 := some .keyGen } :
          (corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).State)) = _ from
      execMachine_handle_inr (fkem sampleKey).toProtocol S κ ∅ (adv1 stZ0) _,
    Machine.closeEval_map]
  uc_norm
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨⟨_, stS1⟩, s1⟩ hs1 => ?_
  rcases Internal.kemPreEncapInv_runFrom sampleKey κ (((S κ ∅).handle (adv1 stZ0)).run stS0)
      hPre0 hs1 with ⟨hsec1, hcor1, hp1_1, hr1_1, htbl1, hpk1⟩
  have hpoll0 : (M.handle (.inl (0, .poll))).run (stS1, s1) =
      pure ((s1.onInput 0 .poll).1, (stS1, (s1.onInput 0 .poll).2)) := rfl
  rw [hpoll0]
  uc_norm
  rcases hr0 : s1.ready0 with _ | r0
  · simp only [KEMState.onInput, ↓reduceIte, hr0]
    uc_norm
    simp
  · cases r0 with
    | publicKey pkOut =>
      let stS1L : (liftAdversary (n := 2) (In := KEMInput) (Out := KEMOutput) (S κ ∅)).State :=
        stS1
      let s1' : (corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).State :=
        { s1 with ready0 := none }
      let s2 : (corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).State :=
        { s1' with pending1 := some pkOut }
      have hInv2 : Internal.kemPostEncapInv κ pkOut s2 :=
        ⟨hsec1, hcor1, hpk1 pkOut hr0, Or.inl ⟨rfl, hr1_1, htbl1⟩⟩
      simp only [KEMState.onInput, ↓reduceIte, hr0, KEMReady0.resolve]
      let s1M : M.State := (stS1L, s1')
      let s2M : M.State := (stS1L, s2)
      have henc1 : (M.handle (.inl (1, .encap pkOut))).run s1M = pure (none, s2M) := by
        rw [show (M.handle (.inl (1, .encap pkOut))).run s1M = _ from
          execMachine_handle_inl_of_notMem (fkem sampleKey).toProtocol S κ ∅
            (Finset.notMem_empty 1) (.encap pkOut) s1M]
        dsimp only at hp1_1 hr1_1
        simp [s1M, s2M, corruptRouter, IdealFunctionality.toProtocol, fkem, s1', s2, StateT.run,
          KEMState.onInput, hp1_1, hr1_1]
        rfl
      change ((Machine.closeEval (M.runFrom _ s1M)).map Prod.fst) true ≤ _
      rw [queryParty, Machine.closeEval_runFrom_query_bind, henc1]
      uc_norm
      have hrun2 := Internal.kemPostEncapDist_bind_runFrom sampleKey
        (((S κ ∅).handle (adv2 stZ0 pkOut)).run stS1) hInv2
      have hrun2' :
          Machine.closeEval
            ((corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).runFrom
              (liftNet (((S κ ∅).handle (adv2 stZ0 pkOut)).run stS1)) s2) =
          (ProbOracleComp.runWith
            (fun q t => PMF.pure (Internal.kemPostEncapRouterStep q t))
            (((S κ ∅).handle (adv2 stZ0 pkOut)).run stS1) s2).bind fun (a, s') =>
              (Internal.kemPostEncapDist sampleKey κ s').map fun sR' => (a, sR') := by
        have h := hrun2
        rw [show Internal.kemPostEncapDist sampleKey κ s2 = PMF.pure (s2 : KEMState) by
          simp only [Internal.kemPostEncapDist, show (s2 : KEMState).ready1 = none from hr1_1]
          rfl] at h
        exact (PMF.pure_bind (s2 : KEMState) (fun sR : KEMState =>
          Machine.closeEval
            ((corruptRouter (∅ : Finset (Fin 2)) ((fkem sampleKey).toProtocol κ ∅)).runFrom
              (liftNet (((S κ ∅).handle (adv2 stZ0 pkOut)).run stS1)) sR))).symm.trans h
      dsimp only
      change ((Machine.closeEval ((M.handle (.inr (adv2 stZ0 pkOut))).run s2M)).bind _) true ≤ _
      rw [show (M.handle (.inr (adv2 stZ0 pkOut))).run s2M = _ from
          execMachine_handle_inr (fkem sampleKey).toProtocol S κ ∅ (adv2 stZ0 pkOut) s2M,
        Machine.closeEval_map]
      dsimp only [s2M]
      rw [hrun2']
      uc_norm
      refine Probability.PMF.bind_apply_le_on_support _ fun ⟨⟨_, stS2⟩, sMid⟩ hMid => ?_
      refine (congrArg (fun p : PMF Bool => p true)
          (congrArg (PMF.bind _) (funext fun sR => ?_))).le.trans
        (Internal.succProbability_postEncap_tail_le sampleKey hB (guess κ stZ0 pkOut) sMid
          (Internal.kemPostEncapHandler_inv_runWith _ hInv2 hMid))
      let stS2L : (liftAdversary (n := 2) (In := KEMInput) (Out := KEMOutput) (S κ ∅)).State :=
        stS2
      let sRM : M.State := (stS2L, sR)
      change ((Machine.closeEval ((M.handle (.inl (1, .poll))).run sRM)).bind _) = _
      have hpoll1 : (M.handle (.inl (1, .poll))).run sRM =
          pure ((sR.onInput 1 .poll).1, (stS2L, (sR.onInput 1 .poll).2)) := rfl
      rw [hpoll1]
      uc_norm
      rcases (sR.onInput 1 .poll).1 with _ | (_ | ⟨c, k⟩ | _) <;> uc_norm [PMF.map]
    | decapTable _ | key _ =>
      simp only [KEMState.onInput, ↓reduceIte, hr0, KEMReady0.resolve]
      uc_norm
      simp

/-- Uniform specialization of `succProbability_exec_fkem_sessionGuess_le` against
`fkemUniform keyLen`. -/
theorem succProbability_exec_fkemUniform_sessionGuess_le (keyLen : ℕ → ℕ)
    {AdvQ AdvR stZ : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fkemUniform keyLen).toProtocol S ∅
        (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval ≤
      ((2 : ℝ≥0) ^ keyLen κ)⁻¹ :=
  succProbability_exec_fkem_sessionGuess_le _ S setup adv1 adv2 guess κ z
    (Internal.uniformBits_atom_le (keyLen κ))

/-! ### Attack 1: statistical MAP prediction against authenticated own-key `toProtocol` -/

/-- Constant-call-budget (`6` queries, `0` private samples) key-prediction environment against
`PlainKEMScheme.toProtocol` using deterministic predictor `guess pk c`. -/
def keyPredictEnv (guess : List Bool → List Bool → List Bool) :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR) :=
  kemSessionGuessEnv
    (fun _ _ => pure ())
    (fun _ => (.inr (.deliverKeyGen []) : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (fun _ _ => (.inr .deliverEncap : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (fun _ _ pk c => pure (some (guess pk c)))

/-- `keyPredictEnv guess` has constant total call budget `6`. -/
theorem isQueryBounded_keyPredictEnv (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (keyPredictEnv guess κ z) 6 := by
  have h := isQueryBounded_kemSessionGuessEnv
    (AdvQ := RoutedNetQ 2 KEMInput PlainKEMNetQ)
    (AdvR := RoutedNetR KEMOutput PlainKEMNetR)
    (setup := fun _ _ => pure ())
    (adv1 := fun _ => (.inr (.deliverKeyGen []) : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (adv2 := fun _ _ => (.inr .deliverEncap : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (guess := fun _ _ pk c => pure (some (guess pk c))) (κ := κ) z (.pure _ 0)
    (fun _ _ _ => .pure _ 0)
  simpa only [keyPredictEnv, zero_add] using h

/-- `keyPredictEnv guess` has constant external-query budget `6`. -/
theorem isExtQueryBounded_keyPredictEnv (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (keyPredictEnv guess κ z) 6 :=
  isExtQueryBounded_kemSessionGuessEnv κ z

/-- Exact real-world execution law of `keyPredictEnv guess` against `scheme.toProtocol`. -/
theorem eval_exec_real_keyPredictEnv {SK : Type} (scheme : PlainKEMScheme SK)
    (guess : List Bool → List Bool → List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ z).eval =
      (do
        let (pk, _) ← scheme.keyGen κ
        let (c, k) ← scheme.encap κ pk
        pure (decide (some (guess pk c) = some k))).eval := by
  let mkS (s : PlainKEMState SK) :
      (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).State := s
  have h_inl (i : Fin 2) (x : KEMInput)
      (k : Option KEMOutput → ProbOracleComp
        (protocolSpec 2 KEMInput KEMOutput
          (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR)) Bool)
      (s : PlainKEMState SK) :
      Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (queryParty i x >>= k) (mkS s)) =
        (plainKEMOnInput scheme κ i x s).eval.bind fun (out, s') =>
          Machine.closeEval
            ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
              (k out) (mkS s')) := by
    rw [queryParty, Machine.closeEval_runFrom_query_bind,
      corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
    change (Machine.closeEval (ProbOracleComp.sample (plainKEMOnInput scheme κ i x s))).bind _ = _
    simp only [Machine.closeEval, Machine.closeProgram_sample]
    rfl
  have h_inr (nq : PlainKEMNetQ)
      (k : RoutedNetR KEMOutput PlainKEMNetR → ProbOracleComp
        (protocolSpec 2 KEMInput KEMOutput
          (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR)) Bool)
      (s : PlainKEMState SK) :
      Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (queryAdv (.inr nq) >>= k) (mkS s)) =
        Machine.closeEval
          ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
            (k (.inr (plainKEMOnNet false nq s).1)) (mkS (plainKEMOnNet false nq s).2)) := by
    rw [queryAdv, Machine.closeEval_runFrom_query_bind, corruptRouter_handle_inr_inr]
    exact PMF.pure_bind _ _
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).init =
      pure (mkS {}) from rfl, ProbComp.eval_pure, PMF.pure_bind]
  change (Machine.closeEval _).map Prod.fst = _
  dsimp only [keyPredictEnv, kemSessionGuessEnv]
  rw [Machine.closeEval_runFrom_sample_bind, ProbComp.eval_pure, PMF.pure_bind, h_inl]
  simp only [plainKEMOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
  rw [h_inr]
  simp only [plainKEMOnNet, Option.isNone_none, ↓reduceIte, Bool.false_eq_true]
  rw [h_inl]
  simp only [plainKEMOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  rw [h_inl]
  simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.isNone_none, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨c, k⟩ => ?_)
  rw [h_inr]
  dsimp only [plainKEMOnNet]
  rw [h_inl]
  simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_runFrom_sample_bind, ProbComp.eval_pure,
    PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- **Existence of a MAP predictor:** for every (possibly randomized) `PlainKEMScheme`, there
exists a deterministic predictor `guess pk c` whose real-world success probability under
`keyPredictEnv guess` is at least `scheme.correctProb kappa`. -/
theorem exists_mapPredictor {SK : Type} (scheme : PlainKEMScheme SK) (κ : ℕ) (z : List Bool) :
    ∃ guess : List Bool → List Bool → List Bool,
      scheme.correctProb κ ≤
        Game.succProbability
          (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ z).eval := by
  have hmax : ∀ pk c, ∃ kg : List Bool, ∀ k,
      (scheme.encap κ pk).eval (c, k) ≤ (scheme.encap κ pk).eval (c, kg) := fun pk c => by
    refine Internal.exists_max_of_tsum_le_one (fun k => (scheme.encap κ pk).eval (c, k)) ?_
    calc ∑' k, (scheme.encap κ pk).eval (c, k)
        ≤ ∑' p : List Bool × List Bool, (scheme.encap κ pk).eval p :=
          tsum_comp_le_tsum_of_injective (fun _ _ h => (Prod.mk.inj h).2) _
      _ = 1 := (scheme.encap κ pk).eval.tsum_coe
  choose guess hguess using hmax
  refine ⟨guess, ?_⟩
  rw [eval_exec_real_keyPredictEnv, PlainKEMScheme.correctProb]
  refine Game.succProbability_mono ?_
  uc_norm [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ => ?_
  have hlhs :
      ((scheme.encap κ pk).eval.bind fun (c, k) =>
        (scheme.decap κ sk c).eval.bind fun k' => PMF.pure (decide (k' = some k))) true =
      ∑' p : List Bool × List Bool,
        (scheme.encap κ pk).eval p * (scheme.decap κ sk p.1).eval (some p.2) := by
    rw [PMF.bind_apply]
    refine tsum_congr fun ⟨c, k⟩ => by
      change (scheme.encap κ pk).eval (c, k) *
        ((scheme.decap κ sk c).eval.map fun k' => decide (k' = some k)) true = _
      rw [Probability.PMF.map_decide_eq_apply_true]
  have hrhs :
      ((scheme.encap κ pk).eval.bind fun (c, k) =>
        PMF.pure (decide (some (guess pk c) = some k))) true =
      ∑' p : List Bool × List Bool,
        if p.2 = guess pk p.1 then (scheme.encap κ pk).eval p else 0 := by
    change ((scheme.encap κ pk).eval.map fun (c, k) =>
        decide (some (guess pk c) = some k)) true = _
    rw [PMF.map_apply]
    refine tsum_congr fun ⟨c, k⟩ => by
      by_cases h : k = guess pk c <;> simp [h, eq_comm]
  rw [hlhs, hrhs, tsum_prod', tsum_prod']
  refine tsum_le_tsum fun c => ?_
  have hsingle : (∑' k, if k = guess pk c then (scheme.encap κ pk).eval (c, k) else 0) =
      (scheme.encap κ pk).eval (c, guess pk c) := by
    rw [tsum_eq_single (guess pk c) fun k hk => by simp [hk]]
    simp
  rw [hsingle]
  calc ∑' k, (scheme.encap κ pk).eval (c, k) * (scheme.decap κ sk c).eval (some k)
      ≤ ∑' k, (scheme.encap κ pk).eval (c, guess pk c) * (scheme.decap κ sk c).eval (some k) :=
        tsum_le_tsum fun k => mul_le_mul_left (hguess pk c k) _
    _ = (scheme.encap κ pk).eval (c, guess pk c) *
          ∑' k, (scheme.decap κ sk c).eval (some k) := ENNReal.tsum_mul_left
    _ ≤ (scheme.encap κ pk).eval (c, guess pk c) * 1 := by
        gcongr
        calc ∑' k, (scheme.decap κ sk c).eval (some k)
            ≤ ∑' o : Option (List Bool), (scheme.decap κ sk c).eval o :=
              tsum_comp_le_tsum_of_injective (Option.some_injective (List Bool)) _
          _ = 1 := (scheme.decap κ sk c).eval.tsum_coe
    _ = (scheme.encap κ pk).eval (c, guess pk c) := mul_one _

/-- **Quantitative statistical trade-off for `toProtocol`:** for every `scheme`, every simulator
`S`, and every `(kappa, z)`, there exists a deterministic predictor `guess` (with constant call
budget `6`) such that
`scheme.correctProb kappa <= eps + advantage scheme.toProtocol (fkem sampleKey).toProtocol
  (dummyAdversary) S empty (keyPredictEnv guess) kappa z`. -/
theorem correctProb_le_maxAtom_add_advantage {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    ∃ guess : List Bool → List Bool → List Bool,
      scheme.correctProb κ ≤ ε +
        advantage scheme.toProtocol (fkem sampleKey).toProtocol
          (dummyAdversary 2 _ _) S ∅ (keyPredictEnv guess) κ z := by
  obtain ⟨guess, hmap⟩ := exists_mapPredictor scheme κ z
  refine ⟨guess, hmap.trans ?_⟩
  have htri := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ z).eval)
    (g₁ := (exec (fkem sampleKey).toProtocol S ∅ (keyPredictEnv guess) κ z).eval) le_rfl
  exact htri.trans (add_le_add
    (succProbability_exec_fkem_sessionGuess_le sampleKey S _ _ _ _ κ z hBound) le_rfl)

/-- Concrete impossibility against the dummy adversary for `scheme.toProtocol`. -/
theorem not_emulatesDummyWithin_fkem {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {maxAtom : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom)
    (hgap : maxAtom + err 6 κ < scheme.correctProb κ) :
    ¬ EmulatesDummyWithin scheme.toProtocol (fkem sampleKey).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  obtain ⟨guess, hle⟩ := correctProb_le_maxAtom_add_advantage scheme sampleKey S κ [] hBound
  have hZ : (keyPredictEnv guess).PolyBounded 6 := fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_keyPredictEnv guess κ' z'
  have hbd := hadv ∅ (keyPredictEnv guess) 6 hZ κ []
  exact not_lt_of_ge (hle.trans (add_le_add le_rfl hbd)) hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `scheme.toProtocol`. -/
theorem not_realizesWithin_fkem {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (g : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {maxAtom : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom)
    (hgap : maxAtom + err 1 6 κ < scheme.correctProb κ) :
    ¬ RealizesWithin scheme.toProtocol (fkem sampleKey) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fkem scheme sampleKey pD (err 1) κ hBound hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `scheme.toProtocol`: no plain-model
KEM whose correctness eventually exceeds `maxAtom kappa + c` (for constant `c > 0`) statistically
UC-realizes `fkem sampleKey`. -/
theorem not_realizes_fkem {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool)) (maxAtom : ℕ → ℝ≥0)
    (hBound : ∀ κ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, maxAtom κ + c ≤ scheme.correctProb κ) :
    ¬ Realizes scheme.toProtocol (fkem sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim 6
  have ht : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν_neg 0).eventually_lt_const hc
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and ht).exists
  obtain ⟨guess, hle⟩ :=
    correctProb_le_maxAtom_add_advantage scheme sampleKey S κ [] (hBound κ)
  have hZ : (keyPredictEnv guess).PolyBounded 6 := fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_keyPredictEnv guess κ' z'
  have hbd := hν ∅ (keyPredictEnv guess) hZ κ []
  exact not_lt_of_ge (hκ_corr.trans (hle.trans (add_le_add le_rfl hbd)))
    (add_lt_add_right hκ_lt (maxAtom κ))

/-- Uniform asymptotic statistical impossibility for `scheme.toProtocol` against
`fkemUniform keyLen`. -/
theorem not_realizes_fkemUniform {SK : Type} (scheme : PlainKEMScheme SK)
    (keyLen : ℕ → ℕ) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + c ≤ scheme.correctProb κ) :
    ¬ Realizes scheme.toProtocol (fkemUniform keyLen) :=
  not_realizes_fkem scheme _ (fun κ => ((2 : ℝ≥0) ^ keyLen κ)⁻¹)
    (fun κ => Internal.uniformBits_atom_le (keyLen κ)) hc hcorr

/-! ### Attack 2: query-bounded active MITM against unauthenticated `toUnauthProtocol` -/

/-- Active man-in-the-middle environment at `C = empty`: samples
`(pkA, skA) <- scheme.keyGen kappa`,
injects `pkA` via `deliverKeyGen pkA`, relays `encap`, and decapsulates `c` using `skA`. Unlike
`keyPredictEnv`, this environment makes no unbounded local computation. -/
def mitmEnv {SK : Type} (scheme : PlainKEMScheme SK) :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR) :=
  kemSessionGuessEnv
    (fun κ _ => scheme.keyGen κ)
    (fun (pkA, _) => .inr (.deliverKeyGen pkA))
    (fun _ _ => .inr .deliverEncap)
    (fun κ (_, skA) _ c => scheme.decap κ skA c)

/-- Total call budget `bKG + bD + 6` for `mitmEnv scheme`. -/
theorem isQueryBounded_mitmEnv {SK : Type} (scheme : PlainKEMScheme SK) {κ bKG bD : ℕ}
    (z : List Bool) (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hD : ∀ sk c, (scheme.decap κ sk c).IsQueryBounded bD) :
    OracleComp.IsQueryBounded (mitmEnv scheme κ z) (bKG + bD + 6) :=
  isQueryBounded_kemSessionGuessEnv z hKG (fun (_, skA) _ c => hD skA c)

/-- External-query budget `6` for `mitmEnv scheme`. -/
theorem isExtQueryBounded_mitmEnv {SK : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmEnv scheme κ z) 6 :=
  isExtQueryBounded_kemSessionGuessEnv κ z

/-- Exact real-world success probability of `mitmEnv scheme` against `scheme.toUnauthProtocol`. -/
theorem eval_exec_real_mitmEnv_unauth {SK : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv scheme) κ z).eval =
      scheme.correctProb κ := by
  have heq :
      (exec scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv scheme) κ z).eval =
        (do
          let (pkA, skA) ← scheme.keyGen κ
          let (c, k) ← scheme.encap κ pkA
          let k' ← scheme.decap κ skA c
          pure (decide (k' = some k))).eval := by
    let mkS (s : PlainKEMState SK) :
        (corruptRouter (∅ : Finset (Fin 2)) (scheme.toUnauthProtocol κ ∅)).State := s
    have h_inl (i : Fin 2) (x : KEMInput)
        (k : Option KEMOutput → ProbOracleComp
          (protocolSpec 2 KEMInput KEMOutput
            (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR)) Bool)
        (s : PlainKEMState SK) :
        Machine.closeEval
          ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toUnauthProtocol κ ∅)).runFrom
            (queryParty i x >>= k) (mkS s)) =
          (plainKEMOnInput scheme κ i x s).eval.bind fun (out, s') =>
            Machine.closeEval
              ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toUnauthProtocol κ ∅)).runFrom
                (k out) (mkS s')) := by
      rw [queryParty, Machine.closeEval_runFrom_query_bind,
        corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
      change (Machine.closeEval (ProbOracleComp.sample (plainKEMOnInput scheme κ i x s))).bind _ = _
      simp only [Machine.closeEval, Machine.closeProgram_sample]
      rfl
    have h_inr (nq : PlainKEMNetQ)
        (k : RoutedNetR KEMOutput PlainKEMNetR → ProbOracleComp
          (protocolSpec 2 KEMInput KEMOutput
            (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR)) Bool)
        (s : PlainKEMState SK) :
        Machine.closeEval
          ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toUnauthProtocol κ ∅)).runFrom
            (queryAdv (.inr nq) >>= k) (mkS s)) =
          Machine.closeEval
            ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toUnauthProtocol κ ∅)).runFrom
              (k (.inr (plainKEMOnNet true nq s).1)) (mkS (plainKEMOnNet true nq s).2)) := by
      rw [queryAdv, Machine.closeEval_runFrom_query_bind, corruptRouter_handle_inr_inr]
      exact PMF.pure_bind _ _
    rw [exec_dummyAdversary, Machine.run, Machine.link]
    uc_norm
    rw [show (corruptRouter (∅ : Finset (Fin 2)) (scheme.toUnauthProtocol κ ∅)).init =
        pure (mkS {}) from rfl, ProbComp.eval_pure, PMF.pure_bind]
    change (Machine.closeEval _).map Prod.fst = _
    dsimp only [mitmEnv, kemSessionGuessEnv]
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨pkA, skA⟩ => ?_)
    rw [h_inl]
    simp only [plainKEMOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun ⟨pk0, sk0⟩ => ?_)).trans (PMF.bind_const _ _)
    rw [h_inr]
    simp only [plainKEMOnNet, Option.isNone_none, ↓reduceIte]
    rw [h_inl]
    simp only [plainKEMOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    rw [h_inl]
    simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      Option.isNone_none, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨c, k⟩ => ?_)
    rw [h_inr]
    dsimp only [plainKEMOnNet]
    rw [h_inl]
    simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_runFrom_sample_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
  rw [heq]
  rfl

/-- **Active MITM quantitative trade-off for `toUnauthProtocol`:** for every `scheme`, every
simulator `S`, and every `(kappa, z)`,
`scheme.correctProb kappa <= eps + advantage scheme.toUnauthProtocol (fkem sampleKey).toProtocol
  (dummyAdversary) S empty (mitmEnv scheme) kappa z`. -/
theorem correctProb_le_maxAtom_add_advantage_unauth {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    scheme.correctProb κ ≤ ε +
      advantage scheme.toUnauthProtocol (fkem sampleKey).toProtocol
        (dummyAdversary 2 _ _) S ∅ (mitmEnv scheme) κ z := by
  rw [← eval_exec_real_mitmEnv_unauth scheme κ z]
  have htri := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv scheme) κ z).eval)
    (g₁ := (exec (fkem sampleKey).toProtocol S ∅ (mitmEnv scheme) κ z).eval) le_rfl
  exact htri.trans (add_le_add
    (succProbability_exec_fkem_sessionGuess_le sampleKey S _ _ _ _ κ z hBound) le_rfl)

/-- Concrete active MITM impossibility against the dummy adversary for `toUnauthProtocol`. -/
theorem not_emulatesDummyWithin_fkem_unauth {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    {pKG pD : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hD : ∀ κ sk c, (scheme.decap κ sk c).IsQueryBounded (pD.eval κ))
    (pS : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {maxAtom : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom)
    (hgap : maxAtom + err (pKG + pD + 6) κ < scheme.correctProb κ) :
    ¬ EmulatesDummyWithin scheme.toUnauthProtocol (fkem sampleKey).toProtocol pS err := by
  rintro ⟨S, _, hadv⟩
  have hle := correctProb_le_maxAtom_add_advantage_unauth scheme sampleKey S κ [] hBound
  have hZ : (mitmEnv scheme).PolyBounded (pKG + pD + 6) := fun κ' z' => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      isQueryBounded_mitmEnv scheme z' (hKG κ') (hD κ')
  have hbd := hadv ∅ (mitmEnv scheme) (pKG + pD + 6) hZ κ []
  exact not_lt_of_ge (hle.trans (add_le_add le_rfl hbd)) hgap

/-- Concrete active MITM UC impossibility (`RealizesWithin`) for `toUnauthProtocol`. -/
theorem not_realizesWithin_fkem_unauth {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    {pKG pD : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hD : ∀ κ sk c, (scheme.decap κ sk c).IsQueryBounded (pD.eval κ))
    (g : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {maxAtom : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom)
    (hgap : maxAtom + err 1 (pKG + pD + 6) κ < scheme.correctProb κ) :
    ¬ RealizesWithin scheme.toUnauthProtocol (fkem sampleKey) g err :=
  fun h => h.emulatesDummyWithin.elim fun pS ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fkem_unauth scheme sampleKey hKG hD pS (err 1) κ hBound hgap hd

/-- Asymptotic active MITM UC impossibility (`Realizes`) for `toUnauthProtocol` using only the
query-bounded environment `mitmEnv scheme`. -/
theorem not_realizes_fkem_unauth {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    {pKG pD : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hD : ∀ κ sk c, (scheme.decap κ sk c).IsQueryBounded (pD.eval κ))
    (maxAtom : ℕ → ℝ≥0)
    (hBound : ∀ κ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, maxAtom κ + c ≤ scheme.correctProb κ) :
    ¬ Realizes scheme.toUnauthProtocol (fkem sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim (pKG + pD + 6)
  have ht : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν_neg 0).eventually_lt_const hc
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and ht).exists
  have hle := correctProb_le_maxAtom_add_advantage_unauth scheme sampleKey S κ [] (hBound κ)
  have hZ : (mitmEnv scheme).PolyBounded (pKG + pD + 6) := fun κ' z' => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      isQueryBounded_mitmEnv scheme z' (hKG κ') (hD κ')
  have hbd := hν ∅ (mitmEnv scheme) hZ κ []
  exact not_lt_of_ge (hκ_corr.trans (hle.trans (add_le_add le_rfl hbd)))
    (add_lt_add_right hκ_lt (maxAtom κ))

/-- Uniform asymptotic active MITM impossibility for `toUnauthProtocol` against
`fkemUniform keyLen`. -/
theorem not_realizes_fkemUniform_unauth {SK : Type} (scheme : PlainKEMScheme SK)
    {pKG pD : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hD : ∀ κ sk c, (scheme.decap κ sk c).IsQueryBounded (pD.eval κ))
    (keyLen : ℕ → ℕ) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + c ≤ scheme.correctProb κ) :
    ¬ Realizes scheme.toUnauthProtocol (fkemUniform keyLen) :=
  not_realizes_fkem_unauth scheme (fun κ => BitString.uniformBits (keyLen κ)) hKG hD
    (fun κ => ((2 : ℝ≥0) ^ keyLen κ)⁻¹) (fun κ => Internal.uniformBits_atom_le (keyLen κ))
    hc hcorr

end Cslib.Crypto.Protocols.UC
