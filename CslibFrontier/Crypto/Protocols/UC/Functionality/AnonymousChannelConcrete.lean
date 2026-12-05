/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete UC security and deanonymization breaks for anonymous channels

This module derives resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` security
bounds for the UC anonymous-channel functionality `fanon` of
`CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel`, in the call-bounded UC
execution model of `CslibFrontier.Crypto.Protocols.UC.Execution` following [Canetti2020]:

* **Sender anonymity / client-identity unlinkability
  (`fanon_senderAnonymity_indistinguishableWithin`,
  `fanon_honestClientSwap_indistinguishableWithin`):** for any static corruption set `C` and any
  client permutation `σ` fixing the issuer (`σ 0 = 0`) and corrupted parties (`∀ i ∈ C, σ i = i`),
  permuting client queries in the environment leaves the joint execution distribution of `fanon`
  identical, yielding concrete `0` distinguishing advantage across arbitrary concrete resource
  predicates `Within`.
* **Unauthorized-reply impossibility (`fanon_unauthReply_succWithin`) and reply integrity
  (`fanon_replyIntegrity_succWithin`):** when the issuer `0` is honest (`0 ∉ C`), no adversary can
  induce `fanon` to deliver a reply without an issuer `.sendReply` call, nor forge a different reply
  at an entry whose issuer calls at handle `h₀` only ever supply `rep₀`.
* **Sharp deanonymization separation (`not_leakyAnon_senderSwap_indistinguishableWithin_lt`):**
  modifying only the `.poll` backdoor of `fanon` to expose raw client indices (`leakyAnon`) yields
  an explicit adversary `leakyAnonAdv` and environment `leakyAnonEnv` with exact advantage `1`,
  refuting sender-swap `Game.IndistinguishableWithin` below error `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.anonExecGame`, `Cslib.Crypto.Protocols.UC.anonPermuteEnv`,
  `Cslib.Crypto.Protocols.UC.anonPermutedExecGame`: concrete UC execution games under client
  permutations.
* `Cslib.Crypto.Protocols.UC.AnonNoSendReply`, `Cslib.Crypto.Protocols.UC.anonUnauthReplyGame`:
  unauthorized-reply game for honest issuers.
* `Cslib.Crypto.Protocols.UC.AnonOnlyReplyAt`, `Cslib.Crypto.Protocols.UC.anonReplyIntegrityGame`:
  reply-integrity game for honest issuers.
* `Cslib.Crypto.Protocols.UC.leakyAnon`, `Cslib.Crypto.Protocols.UC.leakyAnonAdv`,
  `Cslib.Crypto.Protocols.UC.leakyAnonEnv`: client-index-leaking channel variant and explicit
  deanonymizing attack.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fanon_anonPermuteEnv_eq`
* `Cslib.Crypto.Protocols.UC.fanon_senderAnonymity_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fanon_honestClientSwap_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fanon_unauthReply_succWithin`
* `Cslib.Crypto.Protocols.UC.fanon_replyIntegrity_succWithin`
* `Cslib.Crypto.Protocols.UC.not_leakyAnon_senderSwap_indistinguishableWithin_lt`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: the model of execution
  and UC emulation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto.Game Cslib.Probability OracleComp
open scoped NNReal

/-! ### Client-permutation games and sender anonymity for `fanon` -/

section SenderAnonymity

variable {n : ℕ} {AdvQ AdvR : Type}

/-- Concrete `Game` obtained by running a UC ideal functionality `F` against an adversary,
environment, and auxiliary input `(A, Z, z)` at static corruption set `C` and security parameter
`κ`. -/
@[expose] noncomputable def anonExecGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1))) :
    (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
      Environment (n + 1) AnonInput AnonOutput AdvQ AdvR × List Bool) →
    ℕ → Game
  | (A, Z, z), κ => (exec F.toProtocol A C Z κ z).eval

/-- Library infrastructure (no cited result): query handler on `execSpec` that permutes party-port
indices by `σ` and forwards adversary-port queries unchanged. -/
@[expose] def anonPermuteHandler (σ : Equiv.Perm (Fin (n + 1))) :
    (q : (Fin (n + 1) × AnonInput) ⊕ AdvQ) →
      ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
        (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR q)
  | Sum.inl (i, x) => ProbOracleComp.query (Sum.inl (σ i, x))
  | Sum.inr q => ProbOracleComp.query (Sum.inr q)

/-- Transform an environment `Z` by permuting all party-port indices through `σ`. -/
@[expose] def anonPermuteEnv (σ : Equiv.Perm (Fin (n + 1)))
    (Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR) :
    Environment (n + 1) AnonInput AnonOutput AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (sumHandler (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
        (anonPermuteHandler σ))
      (Z κ z)

/-- Concrete `Game` obtained by running `F` against `(A, anonPermuteEnv σ Z, z)`. -/
@[expose] noncomputable def anonPermutedExecGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (σ : Equiv.Perm (Fin (n + 1))) (C : Finset (Fin (n + 1))) :
    (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
      Environment (n + 1) AnonInput AnonOutput AdvQ AdvR × List Bool) →
    ℕ → Game
  | (A, Z, z), κ => (exec F.toProtocol A C (anonPermuteEnv σ Z) κ z).eval

private theorem fanon_toProtocol_handle_inl
    {reqDom repDom : ℕ → List Bool → Bool} (κ : ℕ) (C : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (x : AnonInput) (s : AnonState n) :
    (((fanon n reqDom repDom).toProtocol κ C).handle (.inl (i, x))).run s =
      pure (fanonOnInput reqDom repDom i x s) :=
  ProbOracleComp.sample_pure _

private theorem fanon_toProtocol_handle_inr
    {reqDom repDom : ℕ → List Bool → Bool} (κ : ℕ) (C : Finset (Fin (n + 1)))
    (bq : AnonBackQ) (s : AnonState n) :
    (((fanon n reqDom repDom).toProtocol κ C).handle (.inr bq)).run s =
      pure (fanonOnBackdoor bq s) :=
  ProbOracleComp.sample_pure _

private theorem execMachine_fanon_init
    (reqDom repDom : ℕ → List Bool → Bool)
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) :
    (execMachine (fanon n reqDom repDom).toProtocol A κ C).init =
      (fun sA => (sA, ({ secParam := κ } : AnonState n))) <$> (A κ C).init := by
  simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fanon, bind_pure_comp]

private theorem anonPermute_mem_corrupt_iff {σ : Equiv.Perm (Fin (n + 1))}
    {C : Finset (Fin (n + 1))} (hfix : ∀ i ∈ C, σ i = i) (i : Fin (n + 1)) :
    σ i ∈ C ↔ i ∈ C := by
  constructor
  · intro hσ
    have hsi : σ i = i := σ.injective (hfix (σ i) hσ)
    simpa [hsi] using hσ
  · intro hi
    simpa [hfix i hi] using hi

private theorem runFrom_corruptRouter_fanon_mapClients
    {reqDom repDom : ℕ → List Bool → Bool} {α : Type} (κ : ℕ) (C : Finset (Fin (n + 1)))
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput AnonBackR)) α)
    (s : AnonState n) :
    (corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).runFrom
        (liftNet prog) (s.mapClients σ) =
      Prod.map _root_.id (AnonState.mapClients σ) <$>
        (corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).runFrom (liftNet prog) s := by
  let P := corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)
  let N : Machine OracleSpec.empty
      (netSpec (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput AnonBackR)) :=
    { State := AnonState n
      init := pure { secParam := κ }
      handle := fun q s => (P.handle (.inr q)).run s }
  have hmap : ∀ q s', (P.handle (.inr q)).run (s'.mapClients σ) =
      Prod.map _root_.id (AnonState.mapClients σ) <$> (N.handle q).run s' := by
    intro q s'
    rcases q with ⟨j, y⟩ | bq
    · by_cases hj : j ∈ C
      · dsimp only [N, P]
        rw [corruptRouter_handle_inr_inl_of_mem C _ hj]
        erw [StateT.run_map, StateT.run_map]
        erw [fanon_toProtocol_handle_inl, fanon_toProtocol_handle_inl]
        have hstep := fanonOnInput_client_mapClients reqDom repDom σ h0 j y s'
        rw [hfix j hj] at hstep
        erw [map_pure, map_pure, hstep]
        rfl
      · dsimp only [N, P]
        rw [corruptRouter_handle_inr_inl_of_notMem C _ hj]
        erw [StateT.run_pure, StateT.run_pure, map_pure]
        rfl
    · dsimp only [N, P]
      rw [corruptRouter_handle_inr_inr]
      erw [StateT.run_map, StateT.run_map]
      erw [fanon_toProtocol_handle_inr, fanon_toProtocol_handle_inr]
      erw [map_pure, map_pure, fanonOnBackdoor_mapClients σ bq s']
      rfl
  have hid : ∀ q s', (P.handle (.inr q)).run s' =
      Prod.map _root_.id _root_.id <$> (N.handle q).run s' := fun q s' => by
    dsimp only [N]
    rw [Prod.map_id]
    exact (id_map' _).symm
  have h1 := runFrom_liftNet_map_state P N (AnonState.mapClients σ) hmap prog s
  have h2 := runFrom_liftNet_map_state P N _root_.id hid prog s
  change P.runFrom (liftNet prog) s = _root_.id <$> N.runFrom prog s at h2
  erw [id_map'] at h2
  erw [h1, h2]
  rfl

private theorem execMachine_fanon_handle_inl_mapClients
    {reqDom repDom : ℕ → List Bool → Bool}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (i : Fin (n + 1)) (x : AnonInput) (sA : (A κ C).State) (sF : AnonState n) :
    ((execMachine (fanon n reqDom repDom).toProtocol A κ C).handle
        (.inl (σ i, x))).run (sA, sF.mapClients σ) =
      Prod.map _root_.id (fun st => (st.1, st.2.mapClients σ)) <$>
        ((execMachine (fanon n reqDom repDom).toProtocol A κ C).handle
          (.inl (i, x))).run (sA, sF) := by
  by_cases hi : i ∈ C
  · have hσi : σ i ∈ C := (anonPermute_mem_corrupt_iff hfix i).mpr hi
    simp only [execMachine_handle_inl_of_mem _ A κ C hi,
      execMachine_handle_inl_of_mem _ A κ C hσi]
    erw [StateT.run_pure, StateT.run_pure, map_pure]
    rfl
  · have hσi : σ i ∉ C := fun h => hi ((anonPermute_mem_corrupt_iff hfix i).mp h)
    have hfun : (((fanon n reqDom repDom).toProtocol κ C).handle
          (.inl (σ i, x))).run (sF.mapClients σ) =
        Prod.map _root_.id (AnonState.mapClients σ) <$>
          (((fanon n reqDom repDom).toProtocol κ C).handle (.inl (i, x))).run sF := by
      rw [fanon_toProtocol_handle_inl, fanon_toProtocol_handle_inl,
        fanonOnInput_client_mapClients reqDom repDom σ h0 i x sF]
      erw [map_pure]
      rfl
    erw [execMachine_handle_inl_of_notMem _ A κ C hσi,
      execMachine_handle_inl_of_notMem _ A κ C hi, hfun]
    erw [Functor.map_map]

private theorem execMachine_fanon_handle_inr_mapClients
    {reqDom repDom : ℕ → List Bool → Bool}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (a : AdvQ) (sA : (A κ C).State) (sF : AnonState n) :
    ((execMachine (fanon n reqDom repDom).toProtocol A κ C).handle (.inr a)).run
        (sA, sF.mapClients σ) =
      Prod.map _root_.id (fun st => (st.1, st.2.mapClients σ)) <$>
        ((execMachine (fanon n reqDom repDom).toProtocol A κ C).handle (.inr a)).run
          (sA, sF) := by
  erw [execMachine_handle_inr, execMachine_handle_inr]
  erw [runFrom_corruptRouter_fanon_mapClients κ C σ h0 hfix _ sF]
  erw [Functor.map_map, Functor.map_map]
  rfl

/-- Executing `fanon` against a client-permuted environment `anonPermuteEnv σ Z` produces the
exact same output distribution as executing against `Z`, whenever `σ` fixes the issuer `0` and all
corrupted parties `C`. -/
theorem exec_fanon_anonPermuteEnv_eq
    (reqDom repDom : ℕ → List Bool → Bool)
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fanon n reqDom repDom).toProtocol A C (anonPermuteEnv σ Z) κ z =
      exec (fanon n reqDom repDom).toProtocol A C Z κ z := by
  let M := execMachine (fanon n reqDom repDom).toProtocol A κ C
  have hlink : ∀ (sA : (A κ C).State) (sF : AnonState n),
      Prod.fst <$> M.runFrom (anonPermuteEnv σ Z κ z) (sA, sF.mapClients σ) =
        Prod.fst <$> M.runFrom (Z κ z) (sA, sF) := by
    intro sA sF
    have hinter := Machine.runFrom_interpret_intertwine M M
      (anonPermuteHandler σ) (fun q => ProbOracleComp.query q)
      (fun _ => True) (fun st₁ st₂ => st₁ = (st₂.1, st₂.2.mapClients σ))
      (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (sA, sF.mapClients σ) (sA, sF) rfl
      (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
      fun q st₁ st₂ k₁ k₂ _ hR hcont => by
        subst hR
        rcases st₂ with ⟨sA', sF'⟩
        erw [Machine.runFrom_query]
        rcases q with ⟨i, x⟩ | a
        · change (M.runFrom (ProbOracleComp.query (.inl (σ i, x))) _ >>= k₁) = _
          erw [Machine.runFrom_query, execMachine_fanon_handle_inl_mapClients A κ C σ h0 hfix,
            bind_map_left]
          exact bind_congr fun ⟨r, st⟩ => hcont r (st.1, st.2.mapClients σ) st rfl
        · change (M.runFrom (ProbOracleComp.query (.inr a)) _ >>= k₁) = _
          erw [Machine.runFrom_query, execMachine_fanon_handle_inr_mapClients A κ C σ h0 hfix,
            bind_map_left]
          exact bind_congr fun ⟨r, st⟩ => hcont r (st.1, st.2.mapClients σ) st rfl
    have hself : OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
          (fun q => ProbOracleComp.query q)) (Z κ z) = Z κ z := by
      have hfn : sumHandler (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
          (fun q => ProbOracleComp.query (spec := execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
            q) = OracleComp.query :=
        funext fun q => by cases q <;> rfl
      rw [hfn, OracleComp.interpret_query_eq_self]
    simpa [anonPermuteEnv, hself, bind_pure_comp] using hinter
  simp only [exec, Machine.run, Machine.link]
  change Machine.closeProgram (ProbOracleComp.sample M.init >>= fun st =>
      Prod.fst <$> M.runFrom (anonPermuteEnv σ Z κ z) st) =
    Machine.closeProgram (ProbOracleComp.sample M.init >>= fun st =>
      Prod.fst <$> M.runFrom (Z κ z) st)
  erw [show M.init = (fun sA => (sA, ({ secParam := κ } : AnonState n))) <$> (A κ C).init from
    execMachine_fanon_init reqDom repDom A κ C]
  erw [ProbOracleComp.sample_map, bind_map_left, bind_map_left]
  congr 1
  refine bind_congr fun sA => ?_
  have hinit : ({ secParam := κ } : AnonState n).mapClients σ = { secParam := κ } := by
    simp [AnonState.mapClients]
  have hs := hlink sA { secParam := κ }
  rw [hinit] at hs
  exact hs

/-- Concrete UC sender-anonymity bound for `fanon`: for any client permutation `σ` fixing the
issuer `0` and all corrupted parties `C`, permuting client queries has distinguishing advantage `0`
under arbitrary concrete resource predicates `Within`. -/
theorem fanon_senderAnonymity_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
        Environment (n + 1) AnonInput AnonOutput AdvQ AdvR × List Bool) → Prop) :
    IndistinguishableWithin
      (anonPermutedExecGame (fanon n reqDom repDom) σ C)
      (anonExecGame (fanon n reqDom repDom) C)
      Within (fun _ _ => 0) := by
  intro κ _ ⟨A, Z, z⟩ _
  simp [anonPermutedExecGame, anonExecGame,
    exec_fanon_anonPermuteEnv_eq reqDom repDom A C σ h0 hfix Z κ z]

/-- Concrete UC sender-unlinkability specialization for two distinct honest clients `c₁ ≠ 0` and
`c₂ ≠ 0` (`c₁ ∉ C`, `c₂ ∉ C`): swapping `c₁` and `c₂` yields exact distinguishing advantage `0`. -/
theorem fanon_honestClientSwap_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1)))
    {c₁ c₂ : Fin (n + 1)} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
        Environment (n + 1) AnonInput AnonOutput AdvQ AdvR × List Bool) → Prop) :
    IndistinguishableWithin
      (anonPermutedExecGame (fanon n reqDom repDom) (Equiv.swap c₁ c₂) C)
      (anonExecGame (fanon n reqDom repDom) C)
      Within (fun _ _ => 0) := by
  refine fanon_senderAnonymity_indistinguishableWithin reqDom repDom C (Equiv.swap c₁ c₂) ?_ ?_
    Within
  · exact Equiv.swap_apply_of_ne_of_ne hc₁0.symm hc₂0.symm
  · intro i hi
    have h1 : i ≠ c₁ := fun h => hc₁C (h ▸ hi)
    have h2 : i ≠ c₂ := fun h => hc₂C (h ▸ hi)
    exact Equiv.swap_apply_of_ne_of_ne h1 h2

end SenderAnonymity

/-! ### Invariant engine, unauthorized-reply impossibility, and reply integrity -/

section Integrity

variable {n : ℕ} {AdvQ AdvR : Type}

private theorem mem_support_corruptRouter_fanon_inr
    {reqDom repDom : ℕ → List Bool → Bool}
    (κ : ℕ) (C : Finset (Fin (n + 1))) (P : AnonState n → Prop)
    (hcorrupt : ∀ i x s, i ∈ C → P s → P (fanonOnInput reqDom repDom i x s).2)
    (hback : ∀ bq s, P s → P (fanonOnBackdoor bq s).2)
    (q : RoutedNetQ (n + 1) AnonInput AnonBackQ) (s' : AnonState n) (hps' : P s')
    {y : RoutedNetR AnonOutput AnonBackR × AnonState n}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C
      ((fanon n reqDom repDom).toProtocol κ C)).handle (.inr q)).run s')).support) :
    P y.2 := by
  rcases q with ⟨j, yj⟩ | bq
  · by_cases hj : j ∈ C
    · erw [corruptRouter_handle_inr_inl_of_mem C _ hj, StateT.run_map,
        Machine.mem_support_closeEval_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      erw [fanon_toProtocol_handle_inl, Machine.mem_support_closeEval_pure] at hz
      subst hz
      exact hcorrupt j yj s' hj hps'
    · erw [corruptRouter_handle_inr_inl_of_notMem C _ hj, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      subst hy
      exact hps'
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.mem_support_closeEval_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    erw [fanon_toProtocol_handle_inr, Machine.mem_support_closeEval_pure] at hz
    subst hz
    exact hback bq s' hps'

private theorem anon_corruptRouter_liftNet_preserves
    {reqDom repDom : ℕ → List Bool → Bool} {α : Type}
    (κ : ℕ) (C : Finset (Fin (n + 1))) (P : AnonState n → Prop)
    (hcorrupt : ∀ i x s, i ∈ C → P s → P (fanonOnInput reqDom repDom i x s).2)
    (hback : ∀ bq s, P s → P (fanonOnBackdoor bq s).2)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput AnonBackR)) α)
    (s : AnonState n) (hs : P s)
    {x : α × AnonState n}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).runFrom
        (liftNet prog) s)).support) :
    P x.2 := by
  let P_prot := corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)
  let N : Machine OracleSpec.empty
      (netSpec (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput AnonBackR)) :=
    { State := AnonState n
      init := pure { secParam := κ }
      handle := fun q s => (P_prot.handle (.inr q)).run s }
  have hid : ∀ q s', (P_prot.handle (.inr q)).run s' =
      Prod.map _root_.id _root_.id <$> (N.handle q).run s' := fun q s' => by
    dsimp only [N]
    rw [Prod.map_id]
    exact (id_map' _).symm
  have hlift := runFrom_liftNet_map_state P_prot N _root_.id hid prog s
  change P_prot.runFrom (liftNet prog) s = _root_.id <$> N.runFrom prog s at hlift
  erw [id_map'] at hlift
  erw [hlift] at hx
  let R : AnonState n → AnonState n → Prop := fun a b => P a → P b
  have hrun := Machine.mem_support_closeEval_runFrom_invariant N (fun _ => True) R
    (fun _ h => h) (fun h₁ h₂ hp => h₂ (h₁ hp)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) s hx
    (fun q s' y _ hy hps' =>
      mem_support_corruptRouter_fanon_inr κ C P hcorrupt hback q s' hps' hy)
  exact hrun hs

private theorem anon_execMachine_runFrom_preserves
    {reqDom repDom : ℕ → List Bool → Bool} {α : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (Inv : (Fin (n + 1) × AnonInput) ⊕ AdvQ → Prop) (P : AnonState n → Prop)
    (hstepIn : ∀ i x s, Inv (.inl (i, x)) → i ∉ C → P s →
      P (fanonOnInput reqDom repDom i x s).2)
    (hcorrupt : ∀ i x s, i ∈ C → P s → P (fanonOnInput reqDom repDom i x s).2)
    (hback : ∀ bq s, P s → P (fanonOnBackdoor bq s).2)
    (prog : ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) α)
    (hinv : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) prog)
    (sA : (A κ C).State) (sF : AnonState n) (hs : P sF)
    {x : α × (execMachine (fanon n reqDom repDom).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom prog (sA, sF))).support) :
    P x.2.2 := by
  let M := execMachine (fanon n reqDom repDom).toProtocol A κ C
  let R : M.State → M.State → Prop := fun a b => P a.2 → P b.2
  have hrun := Machine.mem_support_closeEval_runFrom_invariant M Inv R
    (fun _ h => h) (fun h₁ h₂ hp => h₂ (h₁ hp)) prog hinv (sA, sF) hx ?_
  · exact hrun hs
  · intro q ⟨sA', sF'⟩ y hq hy hps'
    rcases q with ⟨i, xi⟩ | a
    · by_cases hi : i ∈ C
      · simp only [M, execMachine_handle_inl_of_mem _ A κ C hi] at hy
        erw [StateT.run_pure, Machine.mem_support_closeEval_pure] at hy
        subst hy
        exact hps'
      · erw [execMachine_handle_inl_of_notMem _ A κ C hi, fanon_toProtocol_handle_inl,
          map_pure, Machine.mem_support_closeEval_pure] at hy
        subst hy
        exact hstepIn i xi sF' hq hi hps'
    · erw [execMachine_handle_inr] at hy
      rw [Machine.mem_support_closeEval_map] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hz' := anon_corruptRouter_liftNet_preserves κ C P hcorrupt hback _ sF' hps' hz
      rw [← hzy]
      exact hz'

private theorem anon_exec_succ_zero_of_support
    {reqDom repDom : ℕ → List Bool → Bool}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) Bool)
    (hsupp : ∀ sA : (A κ C).State, ∀ b,
      b ∈ (Machine.closeEval (Prod.fst <$>
        (execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom
          prog (sA, { secParam := κ }))).support →
        b = false) :
    succProbability (exec (fanon n reqDom repDom).toProtocol A C (fun _ _ => prog) κ []).eval =
      0 := by
  let M := execMachine (fanon n reqDom repDom).toProtocol A κ C
  have hzero : (exec (fanon n reqDom repDom).toProtocol A C (fun _ _ => prog) κ []).eval true =
      0 := by
    by_contra hne
    have hmem : true ∈ (Machine.closeEval (ProbOracleComp.sample M.init >>= fun st =>
        Prod.fst <$> M.runFrom prog st)).support := by
      rw [PMF.mem_support_iff]
      exact hne
    erw [show M.init = (fun sA => (sA, ({ secParam := κ } : AnonState n))) <$> (A κ C).init from
      execMachine_fanon_init reqDom repDom A κ C] at hmem
    erw [ProbOracleComp.sample_map, bind_map_left, Machine.mem_support_closeEval_bind] at hmem
    obtain ⟨sA, _, hb⟩ := hmem
    have hfalse := hsupp sA true hb
    cases hfalse
  simp [succProbability, hzero]

private theorem anon_bind_pollReply_support
    {reqDom repDom : ℕ → List Bool → Bool} {α : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog₁ : ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) α)
    (target : α → Fin (n + 1) × ℕ) (pred : Option AnonOutput → Bool)
    (sA : (A κ C).State) (sF : AnonState n) {b : Bool}
    (hb : b ∈ (Machine.closeEval (Prod.fst <$>
      (execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom (do
        let a ← prog₁
        let out ← queryParty (target a).1 (.pollReply (target a).2)
        pure (pred out)) (sA, sF))).support) :
    ∃ (a : α) (st₁ : (execMachine (fanon n reqDom repDom).toProtocol A κ C).State),
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom prog₁ (sA, sF))).support ∧
      ((target a).1 ∈ C ∧ b = pred none ∨
        (target a).1 ∉ C ∧ b = pred (fanonOnInput reqDom repDom (target a).1
          (.pollReply (target a).2) st₁.2).1) := by
  let M := execMachine (fanon n reqDom repDom).toProtocol A κ C
  rw [Machine.mem_support_closeEval_map] at hb
  obtain ⟨⟨res, st⟩, hst, rfl⟩ := hb
  erw [Machine.runFrom_bind] at hst
  rw [Machine.mem_support_closeEval_bind] at hst
  obtain ⟨⟨a, st₁⟩, h₁, h₂⟩ := hst
  erw [Machine.runFrom_bind] at h₂
  rw [Machine.mem_support_closeEval_bind] at h₂
  obtain ⟨⟨out, st₂⟩, hout, hfin⟩ := h₂
  erw [Machine.runFrom_pure] at hfin
  rw [Machine.mem_support_closeEval_pure] at hfin
  obtain ⟨rfl, _⟩ := Prod.mk.inj hfin
  refine ⟨a, st₁, h₁, ?_⟩
  by_cases hcC : (target a).1 ∈ C
  · left
    refine ⟨hcC, ?_⟩
    simp only [queryParty, Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C hcC]
      at hout
    erw [StateT.run_pure, Machine.mem_support_closeEval_pure] at hout
    exact congrArg pred (congrArg Prod.fst hout)
  · right
    refine ⟨hcC, ?_⟩
    erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ A κ C hcC,
      fanon_toProtocol_handle_inl, map_pure, Machine.mem_support_closeEval_pure] at hout
    exact congrArg pred (congrArg Prod.fst hout)

private def AnonRepliesEmpty {n : ℕ} (s : AnonState n) : Prop :=
  ∀ e ∈ s.entries, e.reply = none

private theorem anonRepliesEmpty_of_onInput
    {reqDom repDom : ℕ → List Bool → Bool} {i : Fin (n + 1)} {x : AnonInput}
    {s : AnonState n} (hno : i = 0 → ∀ h rep, x = .sendReply h rep → False)
    (hs : AnonRepliesEmpty s) :
    AnonRepliesEmpty (fanonOnInput reqDom repDom i x s).2 := by
  intro e he
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | sendReq _ => exact hs e (by simpa [fanonOnInput] using he)
    | pollReply _ => exact hs e (by simpa [fanonOnInput] using he)
    | pollReq =>
      dsimp only [fanonOnInput] at he
      cases hnext : s.nextDeliveredReq with
      | none => exact hs e (by simpa [hnext] using he)
      | some p =>
        simp only [hnext, ↓reduceIte] at he
        exact hs e he
    | sendReply h rep => exact absurd rfl (hno rfl h rep)
  · cases x with
    | sendReq payload =>
      dsimp only [fanonOnInput] at he
      simp only [hi0, ↓reduceIte] at he
      by_cases hdom : reqDom s.secParam payload = true
      · simp only [hdom, ↓reduceIte, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hs e he
        · rfl
      · exact hs e (by simpa [hdom] using he)
    | pollReply h' =>
      dsimp only [fanonOnInput] at he
      simp only [hi0, ↓reduceIte] at he
      cases hget : s.entries[h']? with
      | none => exact hs e (by simpa [hget] using he)
      | some e₀ =>
        simp only [hget] at he
        by_cases hcond : (e₀.client == i && e₀.replyDelivered) = true
        · exact hs e (by simpa [hcond] using he)
        · exact hs e (by simpa [hcond] using he)
    | pollReq => exact hs e (by simpa [fanonOnInput, hi0] using he)
    | sendReply _ _ => exact hs e (by simpa [fanonOnInput, hi0] using he)

private theorem mem_of_mem_list_set {α : Type*} {l : List α} {h : ℕ} {v x : α}
    (hx : x ∈ l.set h v) : x ∈ l ∨ x = v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hklen : k < l.length := by simpa only [List.length_set] using hk
  by_cases hkh : k = h
  · right
    subst hkh
    exact List.getElem_set_self hk
  · left
    rw [List.getElem_set_ne (Ne.symm hkh)]
    exact List.getElem_mem hklen

private theorem anonRepliesEmpty_of_onBackdoor {bq : AnonBackQ} {s : AnonState n}
    (hs : AnonRepliesEmpty s) :
    AnonRepliesEmpty (fanonOnBackdoor bq s).2 := by
  intro e he
  cases bq with
  | poll => exact hs e he
  | deliverReq h =>
    dsimp only [fanonOnBackdoor] at he
    cases hget : s.entries[h]? with
    | none => exact hs e (by simpa [hget] using he)
    | some e₀ =>
      simp only [hget] at he
      by_cases hcond : (!e₀.reqDelivered) = true
      · simp only [hcond, ↓reduceIte] at he
        rcases mem_of_mem_list_set he with hmem | rfl
        · exact hs e hmem
        · exact hs e₀ (List.mem_of_getElem? hget)
      · exact hs e (by simpa [hcond] using he)
  | deliverReply h =>
    dsimp only [fanonOnBackdoor] at he
    cases hget : s.entries[h]? with
    | none => exact hs e (by simpa [hget] using he)
    | some e₀ =>
      simp only [hget] at he
      by_cases hcond : (e₀.reply.isSome && !e₀.replyDelivered) = true
      · simp only [hcond, ↓reduceIte] at he
        rcases mem_of_mem_list_set he with hmem | rfl
        · exact hs e hmem
        · exact hs e₀ (List.mem_of_getElem? hget)
      · exact hs e (by simpa [hcond] using he)

private theorem fanonOnInput_pollReply_eq_reply
    {reqDom repDom : ℕ → List Bool → Bool} {i : Fin (n + 1)} {h : ℕ}
    {s : AnonState n} {rep : List Bool}
    (hrep : (fanonOnInput reqDom repDom i (.pollReply h) s).1 = some (.reply rep)) :
    ∃ e ∈ s.entries, s.entries[h]? = some e ∧ e.reply = some rep := by
  by_cases hi0 : i = 0
  · simp [fanonOnInput, hi0] at hrep
  · simp only [fanonOnInput, hi0, ↓reduceIte] at hrep
    cases hget : s.entries[h]? with
    | none => simp [hget] at hrep
    | some e =>
      simp only [hget] at hrep
      by_cases hcond : (e.client == i && e.replyDelivered) = true
      · simp only [hcond, ↓reduceIte] at hrep
        cases hre : e.reply with
        | none => simp [hre] at hrep
        | some r =>
          simp only [hre, Option.map_some, Option.some.injEq, AnonOutput.reply.injEq] at hrep
          subst hrep
          exact ⟨e, List.mem_of_getElem? hget, by simp, hre⟩
      · simp [hcond] at hrep

/-- Query predicate prohibiting issuer `0` from sending any reply via `.sendReply`. -/
@[expose] def AnonNoSendReply {n : ℕ} {AdvQ : Type} :
    ((Fin (n + 1) × AnonInput) ⊕ AdvQ) → Prop
  | .inl (i, .sendReply _ _) => i ≠ 0
  | _ => True

/-- Concrete unauthorized-reply game for `fanon` with honest issuer: the distinguisher `(A, Z, z)`
interacts with `fanon` and outputs a client-handle pair `(c, h)`, succeeding iff polling `(c, h)`
delivers a reply. -/
@[expose] noncomputable def anonUnauthReplyGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1))) :
    (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
      (ℕ → List Bool → ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
        (Fin (n + 1) × ℕ)) × List Bool) →
    ℕ → Game
  | (A, Z, z), κ =>
    (exec F.toProtocol A C (fun κ' z' => do
      let (c, h) ← Z κ' z'
      let out ← queryParty c (.pollReply h)
      pure (match out with | some (.reply _) => true | _ => false)) κ z).eval

/-- With an honest issuer (`0 ∉ C`), no adversary interacting with environments satisfying
`AnonNoSendReply` can ever cause `fanon` to deliver a reply (`SuccWithin` error `0`). -/
theorem fanon_unauthReply_succWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) (h0C : 0 ∉ C)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
        (ℕ → List Bool → ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
          (Fin (n + 1) × ℕ)) × List Bool) → Prop)
    (hnoSend : ∀ κ r A Z z, Within κ r (A, Z, z) →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) AnonNoSendReply) (Z κ z)) :
    SuccWithin (anonUnauthReplyGame (fanon n reqDom repDom) C) Within (fun _ _ => 0) := by
  intro κ r ⟨A, Z, z⟩ hw
  have hinv := hnoSend κ r A Z z hw
  refine le_of_eq (anon_exec_succ_zero_of_support A κ C _ fun sA b hb => ?_)
  obtain ⟨⟨c, h⟩, st₁, h₁, hc⟩ := anon_bind_pollReply_support A κ C (Z κ z) _root_.id
    (fun out => match out with | some (.reply _) => true | _ => false) sA { secParam := κ } hb
  have hempty₁ : AnonRepliesEmpty st₁.2 :=
    anon_execMachine_runFrom_preserves A κ C AnonNoSendReply AnonRepliesEmpty
      (fun i x s hq _ hs => anonRepliesEmpty_of_onInput (fun hi _ _ hx => by
        subst hi hx; exact absurd rfl hq) hs)
      (fun i x s hi hs => anonRepliesEmpty_of_onInput (fun h0 _ _ _ => absurd (h0 ▸ hi) h0C) hs)
      (fun _ _ hs => anonRepliesEmpty_of_onBackdoor hs) (Z κ z) hinv sA { secParam := κ }
      (fun _ he => absurd he (by simp)) h₁
  rcases hc with ⟨_, hb'⟩ | ⟨_, hb'⟩
  · exact hb'
  · dsimp only [_root_.id] at hb'
    rw [hb']
    cases hres : (fanonOnInput reqDom repDom c (.pollReply h) st₁.2).1 with
    | none => rfl
    | some o =>
      cases o with
      | handle _ => rfl
      | req _ _ => rfl
      | reply rep =>
        obtain ⟨e, he, _, hre⟩ := fanonOnInput_pollReply_eq_reply hres
        exact absurd (hempty₁ e he ▸ hre) (by simp)

private def AnonHandleReplyInv {n : ℕ} (h₀ : ℕ) (rep₀ : List Bool) (s : AnonState n) : Prop :=
  ∀ e, s.entries[h₀]? = some e → ∀ rep, e.reply = some rep → rep = rep₀

private theorem anonHandleReplyInv_of_onInput_issuer
    {reqDom repDom : ℕ → List Bool → Bool} {h₀ : ℕ} {rep₀ : List Bool}
    {x : AnonInput} {s : AnonState n}
    (hallow : ∀ rep, x = .sendReply h₀ rep → rep = rep₀)
    (hs : AnonHandleReplyInv h₀ rep₀ s) :
    AnonHandleReplyInv h₀ rep₀ (fanonOnInput reqDom repDom 0 x s).2 := by
  intro e he rep hrep
  cases x with
  | sendReq _ => exact hs e (by simpa [fanonOnInput] using he) rep hrep
  | pollReply _ => exact hs e (by simpa [fanonOnInput] using he) rep hrep
  | pollReq =>
    dsimp only [fanonOnInput] at he
    cases hnext : s.nextDeliveredReq with
    | none => exact hs e (by simpa [hnext] using he) rep hrep
    | some p =>
      simp only [hnext, ↓reduceIte] at he
      exact hs e he rep hrep
  | sendReply h rep' =>
    dsimp only [fanonOnInput] at he
    by_cases hdom : repDom s.secParam rep' = true
    · simp only [hdom, ↓reduceIte] at he
      cases hget : s.entries[h]? with
      | none => exact hs e (by simpa [hget] using he) rep hrep
      | some e₀ =>
        simp only [hget] at he
        by_cases hcond : (e₀.reqDelivered && !e₀.reply.isSome) = true
        · simp only [hcond, ↓reduceIte] at he
          by_cases hh : h = h₀
          · subst hh
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at he
            cases he
            exact (Option.some.inj hrep).symm.trans (hallow rep' rfl)
          · rw [List.getElem?_set_ne (by omega)] at he
            exact hs e he rep hrep
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at he
          exact hs e he rep hrep
    · exact hs e (by simpa [hdom] using he) rep hrep

private theorem anonHandleReplyInv_of_onInput_client
    {reqDom repDom : ℕ → List Bool → Bool} {h₀ : ℕ} {rep₀ : List Bool}
    {i : Fin (n + 1)} (hi0 : i ≠ 0) {x : AnonInput} {s : AnonState n}
    (hs : AnonHandleReplyInv h₀ rep₀ s) :
    AnonHandleReplyInv h₀ rep₀ (fanonOnInput reqDom repDom i x s).2 := by
  intro e he rep hrep
  cases x with
  | sendReq payload =>
    dsimp only [fanonOnInput] at he
    simp only [hi0, ↓reduceIte] at he
    by_cases hdom : reqDom s.secParam payload = true
    · simp only [hdom, ↓reduceIte] at he
      by_cases hlt : h₀ < s.entries.length
      · rw [List.getElem?_append_left hlt] at he
        exact hs e he rep hrep
      · have hge := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at he
        by_cases hzero : h₀ - s.entries.length = 0
        · rw [hzero] at he
          cases he
          simp at hrep
        · have hge1 : 1 ≤ h₀ - s.entries.length := Nat.pos_of_ne_zero hzero
          have hnone := List.getElem?_eq_none (by
            simpa using hge1 :
              ([({ client := i, req := payload } : AnonEntry n)]).length ≤ h₀ - s.entries.length)
          rw [hnone] at he
          cases he
    · exact hs e (by simpa [hdom] using he) rep hrep
  | pollReply h' =>
    dsimp only [fanonOnInput] at he
    simp only [hi0, ↓reduceIte] at he
    cases hget : s.entries[h']? with
    | none => exact hs e (by simpa [hget] using he) rep hrep
    | some e₀ =>
      simp only [hget] at he
      by_cases hcond : (e₀.client == i && e₀.replyDelivered) = true
      · exact hs e (by simpa [hcond] using he) rep hrep
      · exact hs e (by simpa [hcond] using he) rep hrep
  | pollReq => exact hs e (by simpa [fanonOnInput, hi0] using he) rep hrep
  | sendReply _ _ => exact hs e (by simpa [fanonOnInput, hi0] using he) rep hrep

private theorem anonHandleReplyInv_of_onInput
    {reqDom repDom : ℕ → List Bool → Bool} {h₀ : ℕ} {rep₀ : List Bool}
    {i : Fin (n + 1)} {x : AnonInput} {s : AnonState n}
    (hallow : i = 0 → ∀ rep, x = .sendReply h₀ rep → rep = rep₀)
    (hs : AnonHandleReplyInv h₀ rep₀ s) :
    AnonHandleReplyInv h₀ rep₀ (fanonOnInput reqDom repDom i x s).2 := by
  by_cases hi0 : i = 0
  · subst hi0; exact anonHandleReplyInv_of_onInput_issuer (hallow rfl) hs
  · exact anonHandleReplyInv_of_onInput_client hi0 hs

private theorem anonHandleReplyInv_of_onBackdoor
    {h₀ : ℕ} {rep₀ : List Bool} {bq : AnonBackQ} {s : AnonState n}
    (hs : AnonHandleReplyInv h₀ rep₀ s) :
    AnonHandleReplyInv h₀ rep₀ (fanonOnBackdoor bq s).2 := by
  intro e he rep hrep
  cases bq with
  | poll => exact hs e he rep hrep
  | deliverReq h =>
    dsimp only [fanonOnBackdoor] at he
    cases hget : s.entries[h]? with
    | none => exact hs e (by simpa [hget] using he) rep hrep
    | some e₀ =>
      simp only [hget] at he
      by_cases hcond : (!e₀.reqDelivered) = true
      · simp only [hcond, ↓reduceIte] at he
        by_cases hh : h = h₀
        · subst hh
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at he
          cases he
          exact hs e₀ hget rep hrep
        · rw [List.getElem?_set_ne (by omega)] at he
          exact hs e he rep hrep
      · exact hs e (by simpa [hcond] using he) rep hrep
  | deliverReply h =>
    dsimp only [fanonOnBackdoor] at he
    cases hget : s.entries[h]? with
    | none => exact hs e (by simpa [hget] using he) rep hrep
    | some e₀ =>
      simp only [hget] at he
      by_cases hcond : (e₀.reply.isSome && !e₀.replyDelivered) = true
      · simp only [hcond, ↓reduceIte] at he
        by_cases hh : h = h₀
        · subst hh
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at he
          cases he
          exact hs e₀ hget rep hrep
        · rw [List.getElem?_set_ne (by omega)] at he
          exact hs e he rep hrep
      · exact hs e (by simpa [hcond] using he) rep hrep

/-- Query predicate allowing arbitrary anonymous-channel interactions except that any issuer `0`
reply at handle `h₀` must equal `rep₀`. -/
@[expose] def AnonOnlyReplyAt {n : ℕ} {AdvQ : Type} (h₀ : ℕ) (rep₀ : List Bool) :
    ((Fin (n + 1) × AnonInput) ⊕ AdvQ) → Prop
  | .inl (0, .sendReply h rep) => h = h₀ → rep = rep₀
  | _ => True

/-- Concrete reply-integrity game for `fanon` at handle `h₀` and expected issuer reply `rep₀`:
the distinguisher `(A, Z, z)` outputs a client index `c`, succeeding iff polling `(c, h₀)` yields
a reply `rep ≠ rep₀`. -/
@[expose] noncomputable def anonReplyIntegrityGame
    (F : IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)
    (C : Finset (Fin (n + 1))) (h₀ : ℕ) (rep₀ : List Bool) :
    (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
      (ℕ → List Bool → ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
        (Fin (n + 1))) × List Bool) →
    ℕ → Game
  | (A, Z, z), κ =>
    (exec F.toProtocol A C (fun κ' z' => do
      let c ← Z κ' z'
      let out ← queryParty c (.pollReply h₀)
      pure (match out with | some (.reply rep) => decide (rep ≠ rep₀) | _ => false)) κ z).eval

/-- With an honest issuer (`0 ∉ C`), whenever all environment issuer calls at handle `h₀` supply
only `rep₀` (`AnonOnlyReplyAt h₀ rep₀`), polling `h₀` never returns a reply different from `rep₀`
(`SuccWithin` error `0`). -/
theorem fanon_replyIntegrity_succWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) (h0C : 0 ∉ C)
    (h₀ : ℕ) (rep₀ : List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR ×
        (ℕ → List Bool → ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
          (Fin (n + 1))) × List Bool) → Prop)
    (honly : ∀ κ r A Z z, Within κ r (A, Z, z) →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonOnlyReplyAt h₀ rep₀)) (Z κ z)) :
    SuccWithin (anonReplyIntegrityGame (fanon n reqDom repDom) C h₀ rep₀) Within
      (fun _ _ => 0) := by
  intro κ r ⟨A, Z, z⟩ hw
  have hinv := honly κ r A Z z hw
  refine le_of_eq (anon_exec_succ_zero_of_support A κ C _ fun sA b hb => ?_)
  obtain ⟨c, st₁, h₁, hc⟩ := anon_bind_pollReply_support A κ C (Z κ z) (fun c' => (c', h₀))
    (fun out => match out with | some (.reply rep) => decide (rep ≠ rep₀) | _ => false)
    sA { secParam := κ } hb
  have hrepInv : AnonHandleReplyInv h₀ rep₀ st₁.2 :=
    anon_execMachine_runFrom_preserves A κ C (AnonOnlyReplyAt h₀ rep₀) (AnonHandleReplyInv h₀ rep₀)
      (fun i x s hq _ hs => anonHandleReplyInv_of_onInput (fun hi rep hx => by
        subst hi hx; exact hq rfl) hs)
      (fun i x s hi hs => anonHandleReplyInv_of_onInput
        (fun h0 _ _ => absurd (h0 ▸ hi) h0C) hs)
      (fun _ _ hs => anonHandleReplyInv_of_onBackdoor hs) (Z κ z) hinv sA { secParam := κ }
      (fun _ he => by simp at he) h₁
  rcases hc with ⟨_, hb'⟩ | ⟨_, hb'⟩
  · exact hb'
  · rw [hb']
    cases hres : (fanonOnInput reqDom repDom c (.pollReply h₀) st₁.2).1 with
    | none => rfl
    | some o =>
      cases o with
      | handle _ => rfl
      | req _ _ => rfl
      | reply rep =>
        obtain ⟨e, _, hget, hre⟩ := fanonOnInput_pollReply_eq_reply hres
        simp [hrepInv e hget rep hre]

end Integrity

/-! ### Sharp deanonymization separation (`leakyAnon`) -/

section DeanonymizationBreak

/-- Variant of `AnonState.pendingReqs` that leaks raw client indices `e.client.val` instead of
per-entry handles. -/
@[expose] def leakyAnonPendingReqs {n : ℕ} (s : AnonState n) : List (ℕ × List Bool) :=
  s.entries.filterMap fun e => if e.reqDelivered then none else some (e.client.val, e.req)

/-- Variant of `fanonOnBackdoor` whose `.poll` branch returns `leakyAnonPendingReqs s`. -/
@[expose] def leakyAnonOnBackdoor {n : ℕ} (q : AnonBackQ) (s : AnonState n) :
    AnonBackR × AnonState n :=
  match q with
  | .poll => (.snapshot (leakyAnonPendingReqs s) s.pendingReplies, s)
  | .deliverReq _ => (fanonOnBackdoor q s)
  | .deliverReply _ => (fanonOnBackdoor q s)

/-- Client-index-leaking anonymous-channel functionality identical to `fanon` except that `.poll`
exposes `e.client.val`. -/
@[expose] def leakyAnon (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool) :
    IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR where
  State := AnonState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fanonOnInput reqDom repDom i x s)
  onBackdoor q s := pure (leakyAnonOnBackdoor q s)

/-- Explicit 1-query UC adversary against `leakyAnon`: polls `.inr .poll` and returns `true` iff
the head pending request carries client index `1`. -/
@[expose] def leakyAnonAdv :
    ExecAdversary 3 AnonInput AnonOutput AnonBackQ AnonBackR Unit Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun () => StateT.lift do
        match ← queryNet (.inr .poll) with
        | .inr (.snapshot reqs _) => pure (reqs.head?.map (·.1) == some 1)
        | _ => pure false }

/-- Explicit 2-query UC environment against `leakyAnon`: client `1` submits an empty request and
then queries `leakyAnonAdv` for its sender guess. -/
@[expose] def leakyAnonEnv : Environment 3 AnonInput AnonOutput Unit Bool :=
  fun _ _ => do
    let _ ← queryParty (1 : Fin 3) (.sendReq [])
    queryAdv ()

private theorem eval_leakyAnon_exec
    (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (hdom : reqDom κ [] = true) (c : Fin 3) (hc0 : c ≠ 0) :
    (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅
        (fun _ _ => do
          let _ ← queryParty c (.sendReq [])
          queryAdv ()) κ z).eval =
      PMF.pure (c == 1) := by
  let M := execMachine (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv κ ∅
  have h1 : M.runFrom (queryParty c (.sendReq [])) (PUnit.unit, { secParam := κ }) =
      pure (some (.handle 0),
        (PUnit.unit, { secParam := κ, entries := [{ client := c, req := [] }] })) := by
    have hcC : c ∉ (∅ : Finset (Fin 3)) := Finset.notMem_empty c
    rw [queryParty]
    erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ leakyAnonAdv κ ∅ hcC]
    have hp : (((leakyAnon 2 reqDom repDom).toProtocol κ ∅).handle (.inl (c, .sendReq []))).run
        { secParam := κ } = pure (fanonOnInput reqDom repDom c (.sendReq []) { secParam := κ }) :=
      ProbOracleComp.sample_pure _
    rw [hp]
    dsimp only [fanonOnInput]
    simp only [hc0, ↓reduceIte, hdom]
    erw [map_pure]
    rfl
  have h2 : M.runFrom (queryAdv ())
        (PUnit.unit, { secParam := κ, entries := [{ client := c, req := [] }] }) =
      pure (c == 1, (PUnit.unit, { secParam := κ, entries := [{ client := c, req := [] }] })) := by
    let s₁ : AnonState 2 := { secParam := κ, entries := [{ client := c, req := [] }] }
    have hnet : (corruptRouter ∅ ((leakyAnon 2 reqDom repDom).toProtocol κ ∅)).runFrom
        (liftNet (queryNet (NetQ := RoutedNetQ 3 AnonInput AnonBackQ)
          (NetR := RoutedNetR AnonOutput AnonBackR) (.inr .poll))) s₁ =
        pure (.inr (.snapshot [(c.val, [])] []), s₁) := by
      rw [queryNet, liftNet, Machine.liftRightProgram_query]
      erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
      have hb : (((leakyAnon 2 reqDom repDom).toProtocol κ ∅).handle (.inr .poll)).run s₁ =
          pure (leakyAnonOnBackdoor .poll s₁) :=
        ProbOracleComp.sample_pure _
      erw [hb]
      simp only [leakyAnonOnBackdoor, leakyAnonPendingReqs, AnonState.pendingReplies, s₁,
        List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ↓reduceIte]
      erw [map_pure]
      rfl
    rw [queryAdv]
    erw [Machine.runFrom_query, execMachine_handle_inr]
    change Equiv.prodAssoc _ _ _ <$>
        (corruptRouter ∅ ((leakyAnon 2 reqDom repDom).toProtocol κ ∅)).runFrom
          (liftNet (do
            let r ← queryNet (.inr .poll)
            let b ← match r with
              | .inr (.snapshot reqs _) => pure (reqs.head?.map (·.1) == some 1)
              | _ => pure false
            pure (b, PUnit.unit))) s₁ = _
    erw [runFrom_liftNet_bind_of_pure _ _ hnet]
    simp only [Equiv.prodAssoc, List.head?_cons, Option.map_some, Option.some_beq_some,
      bind_pure_comp, map_pure, Machine.liftRightProgram_pure]
    rfl
  have hinit : M.init = pure (PUnit.unit, ({ secParam := κ } : AnonState 2)) := by
    simp [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, leakyAnon, leakyAnonAdv]
  change (Machine.closeEval (ProbOracleComp.sample M.init >>= fun st =>
    Prod.fst <$> M.runFrom (do
      let _ ← queryParty c (.sendReq [])
      queryAdv ()) st)) = PMF.pure (c == 1)
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, h1, pure_bind, h2,
    map_pure, Machine.closeEval_pure]

/-- Executing `leakyAnon` under `leakyAnonEnv` succeeds with exact probability `1`. -/
theorem eval_leakyAnon_real (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (hdom : reqDom κ [] = true) :
    (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅ leakyAnonEnv κ z).eval =
      PMF.pure true := by
  exact eval_leakyAnon_exec reqDom repDom κ z hdom 1 (by decide)

/-- Executing `leakyAnon` under `anonPermuteEnv (Equiv.swap 1 2) leakyAnonEnv` outputs `false`
with exact probability `1`. -/
theorem eval_leakyAnon_swapped (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (hdom : reqDom κ [] = true) :
    (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅
        (anonPermuteEnv (Equiv.swap 1 2) leakyAnonEnv) κ z).eval =
      PMF.pure false := by
  have hswap : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hperm : anonPermuteEnv (Equiv.swap 1 2) leakyAnonEnv κ z =
      (do
        let _ ← queryParty (2 : Fin 3) (.sendReq [])
        queryAdv ()) := by
    simp only [anonPermuteEnv, leakyAnonEnv, anonPermuteHandler, queryParty, queryAdv,
      ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query, sumHandler]
    rw [hswap]
  change (exec (leakyAnon 2 reqDom repDom).toProtocol leakyAnonAdv ∅
      (fun _ _ => anonPermuteEnv (Equiv.swap 1 2) leakyAnonEnv κ z) κ z).eval = PMF.pure false
  rw [hperm]
  simpa using eval_leakyAnon_exec reqDom repDom κ z hdom 2 (by decide)

/-- Exact distinguishing advantage `1` between `anonPermutedExecGame` and `anonExecGame` for
`leakyAnon` at `(leakyAnonAdv, leakyAnonEnv, z)`. -/
theorem advantage_leakyAnon_senderSwap_eq_one (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (z : List Bool) (hdom : reqDom κ [] = true) :
    Game.advantage
        (anonPermutedExecGame (leakyAnon 2 reqDom repDom) (Equiv.swap 1 2) ∅
          (AdvQ := Unit) (AdvR := Bool) (leakyAnonAdv, leakyAnonEnv, z) κ)
        (anonExecGame (leakyAnon 2 reqDom repDom) ∅
          (AdvQ := Unit) (AdvR := Bool) (leakyAnonAdv, leakyAnonEnv, z) κ) = 1 := by
  rw [anonPermutedExecGame, anonExecGame, eval_leakyAnon_swapped reqDom repDom κ z hdom,
    eval_leakyAnon_real reqDom repDom κ z hdom, Game.advantage_comm, Game.advantage_pure_false]
  simp [succProbability]

/-- Sender-swap `Game.IndistinguishableWithin` fails for `leakyAnon` against the unbounded class
`fun _ (_ : ℕ) _ => True` below advantage `1`. -/
theorem not_leakyAnon_senderSwap_indistinguishableWithin_lt
    (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool) (hdom : reqDom κ [] = true)
    {ε : ℝ≥0} (hε : ε < 1) :
    ¬ IndistinguishableWithin
        (anonPermutedExecGame (leakyAnon 2 reqDom repDom) (Equiv.swap 1 2) ∅
          (AdvQ := Unit) (AdvR := Bool))
        (anonExecGame (leakyAnon 2 reqDom repDom) ∅)
        (fun _ (_ : ℕ) _ => True) (fun _ _ => ε) := by
  intro hind
  have hadv := hind κ (0 : ℕ) (leakyAnonAdv, leakyAnonEnv, z) trivial
  rw [advantage_leakyAnon_senderSwap_eq_one reqDom repDom κ z hdom] at hadv
  exact not_lt_of_ge hadv hε

end DeanonymizationBreak

end Cslib.Crypto.Protocols.UC
