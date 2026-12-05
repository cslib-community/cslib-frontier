/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel

/-!
# Concrete Security for the UC Anonymous Request-Reply Channel (`fanon`)

This module derives concrete security theorems over `Game.IndistinguishableWithin` for the ideal
anonymous request-reply functionality `fanon` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean`, instantiated in the
static-corruption UC execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.anonPermuteEnv`: lifts a party permutation
  `σ : Equiv.Perm (Fin (n + 1))` to a UC environment by relabeling party-port calls while preserving
  oracle call budgets (`anonPermuteEnv_polyBounded`).
* `Cslib.Crypto.Protocols.UC.leakyChannel`: a minimal non-anonymous request-reply channel baseline
  whose backdoor `poll` exposes `(client, payload)` pairs instead of anonymous handle snapshots.
* `Cslib.Crypto.Protocols.UC.leakyEnv`: a two-query distinguishing environment against
  `leakyChannel`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fanon_anonPermuteEnv_eq`: permuting honest client identities while
  fixing issuer `0` and all corrupted parties `C` leaves the full UC execution distribution of
  `fanon` strictly invariant (`UC.advantage = 0`).
* `Cslib.Crypto.Protocols.UC.fanon_anonPermuteEnv_indistinguishableWithin`: concrete zero-error
  `Game.IndistinguishableWithin` security over arbitrary resource admissibility predicates
  `Within`.
* `Cslib.Crypto.Protocols.UC.advantage_leakyChannel_anonPermuteEnv_eq_one` and
  `Cslib.Crypto.Protocols.UC.not_leakyChannel_indistinguishableWithin`: explicit two-query attack
  attaining distinguishing advantage `1` against `leakyChannel`, refuting
  `Game.IndistinguishableWithin` for any error surface below `1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Client-permutation environments for `fanon` -/

/-- Query interpreter that relabels every party-port call `i` to `σ i` and leaves adversary calls
unchanged. -/
def anonPermuteQuery {n : ℕ} {AdvQ AdvR : Type} (σ : Equiv.Perm (Fin (n + 1))) :
    (q : (Fin (n + 1) × AnonInput) ⊕ AdvQ) →
      ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR)
        (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR q)
  | .inl (i, x) => queryParty (σ i) x
  | .inr q => queryAdv q

/-- Relabel honest client-port queries in an environment `Z` by a party permutation `σ`. -/
def anonPermuteEnv {n : ℕ} {AdvQ AdvR : Type} (σ : Equiv.Perm (Fin (n + 1)))
    (Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR) :
    Environment (n + 1) AnonInput AnonOutput AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
        (anonPermuteQuery σ))
      (Z κ z)

/-- Party-port permutation preserves the polynomial oracle call budget of an environment. -/
theorem anonPermuteEnv_polyBounded {n : ℕ} {AdvQ AdvR : Type}
    (σ : Equiv.Perm (Fin (n + 1)))
    {Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR} {p : Polynomial ℕ}
    (hZ : Z.PolyBounded p) : (anonPermuteEnv σ Z).PolyBounded p := fun κ z => by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) (hZ κ z)
  rcases q with k | ⟨⟨i, x⟩ | a⟩
  · exact OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inl k)
  · exact OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inr (Sum.inl (σ i, x)))
  · exact OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inr (Sum.inr a))

/-! ### UC execution invariance under honest-client permutations -/

private theorem corruptRouter_fanon_inr_mapClients {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin (n + 1)))
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i)
    (q : RoutedNetQ (n + 1) AnonInput AnonBackQ) (s : AnonState n) :
    ((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).handle (.inr q)).run
        (s.mapClients σ) =
      Prod.map _root_.id (AnonState.mapClients σ) <$>
        ((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).handle (.inr q)).run s := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · have hstep := fanonOnInput_client_mapClients reqDom repDom σ h0 i x s
      rw [hC i hi] at hstep
      dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fanon]
      simp only [hi, ↓reduceIte, StateT.run_map]
      dsimp only [StateT.run]
      simp only [ProbOracleComp.sample_pure, hstep, map_pure]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      rfl
  · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fanon]
    simp only [StateT.run_map]
    dsimp only [StateT.run]
    simp only [ProbOracleComp.sample_pure, fanonOnBackdoor_mapClients, map_pure]
    rfl

private theorem corruptRouter_fanon_liftNet_mapClients {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i) (q : AdvQ) (sA : (A κ C).State) (sP : AnonState n) :
    (corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).runFrom
        (liftNet (((A κ C).handle q).run sA)) (sP.mapClients σ) =
      Prod.map _root_.id (AnonState.mapClients σ) <$>
        (corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).runFrom
          (liftNet (((A κ C).handle q).run sA)) sP := by
  let P := (fanon n reqDom repDom).toProtocol κ C
  let M₂ : Machine OracleSpec.empty (netSpec (RoutedNetQ (n + 1) AnonInput AnonBackQ)
      (RoutedNetR AnonOutput AnonBackR)) :=
    { State := (corruptRouter C P).State
      init := (corruptRouter C P).init
      handle := fun u => (corruptRouter C P).handle (.inr u) }
  have h1 := runFrom_liftNet_map_state (corruptRouter C P) M₂ (AnonState.mapClients σ)
    (corruptRouter_fanon_inr_mapClients reqDom repDom κ C σ h0 hC)
    (((A κ C).handle q).run sA) sP
  have h2 := runFrom_liftNet_map_state (corruptRouter C P) M₂ _root_.id
    (fun u s => by erw [id_map]; rfl) (((A κ C).handle q).run sA) sP
  dsimp only [_root_.id] at h2
  erw [h1, h2, Functor.map_map]
  rfl

private theorem execMachine_fanon_handle_inr_mapClients {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i) (q : AdvQ)
    (sA : (A κ C).State) (sP : AnonState n) :
    ((execMachine (fanon n reqDom repDom).toProtocol A κ C).handle (.inr q)).run
        ((sA, sP.mapClients σ) :
          (execMachine (fanon n reqDom repDom).toProtocol A κ C).State) =
      Prod.map _root_.id
          (fun st : (execMachine (fanon n reqDom repDom).toProtocol A κ C).State =>
            (st.1, st.2.mapClients σ)) <$>
        ((execMachine (fanon n reqDom repDom).toProtocol A κ C).handle (.inr q)).run (sA, sP) := by
  erw [execMachine_handle_inr, execMachine_handle_inr,
    corruptRouter_fanon_liftNet_mapClients reqDom repDom A κ C σ h0 hC q sA sP,
    Functor.map_map, Functor.map_map]
  rfl

private theorem execMachine_fanon_runFrom_permute {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i)
    (prog : ProbOracleComp (execSpec (n + 1) AnonInput AnonOutput AdvQ AdvR) Bool)
    (sA : (A κ C).State) (sP : AnonState n) :
    (Prod.fst <$> (execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
            (anonPermuteQuery σ)) prog)
        ((sA, sP.mapClients σ) :
          (execMachine (fanon n reqDom repDom).toProtocol A κ C).State)) =
      (Prod.fst <$> (execMachine (fanon n reqDom repDom).toProtocol A κ C).runFrom
        prog ((sA, sP) :
          (execMachine (fanon n reqDom repDom).toProtocol A κ C).State)) := by
  let M := execMachine (fanon n reqDom repDom).toProtocol A κ C
  let R : M.State → M.State → Prop := fun st₁ st₂ => st₁.1 = st₂.1 ∧ st₁.2 = st₂.2.mapClients σ
  rw [map_eq_pure_bind, map_eq_pure_bind]
  have hid :
      OracleComp.interpret
        (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
          ProbOracleComp.query) prog = prog := by
    conv_rhs => rw [← OracleComp.interpret_query_eq_self prog]
    congr 1
    exact funext fun q => by cases q <;> rfl
  conv_rhs => rw [← hid]
  exact Machine.runFrom_interpret_intertwine M M (anonPermuteQuery σ) ProbOracleComp.query
      (fun _ => True) R prog
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog)
      ((sA, sP.mapClients σ) : M.State) ((sA, sP) : M.State) ⟨rfl, rfl⟩
      (pure ∘ Prod.fst) (pure ∘ Prod.fst) (fun _ _ _ _ => rfl) fun q st₁ st₂ k₁ k₂ _ hR hcont =>
      by
        have hst₁ : st₁ = ((st₂.1, st₂.2.mapClients σ) : M.State) :=
          Prod.ext hR.1 hR.2
        rw [hst₁]
        rcases q with ⟨i, x⟩ | q
        · dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
            IdealFunctionality.toProtocol, fanon] at st₂
          rcases st₂ with ⟨sA₂, sP₂⟩
          dsimp only [anonPermuteQuery]
          erw [Machine.runFrom_query, Machine.runFrom_query]
          by_cases hi : i ∈ C
          · have hsi : σ i ∈ C := by rw [hC i hi]; exact hi
            erw [execMachine_handle_inl_of_mem (fanon n reqDom repDom).toProtocol A κ C hi,
              execMachine_handle_inl_of_mem (fanon n reqDom repDom).toProtocol A κ C hsi]
            erw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
            exact hcont none ((sA₂, sP₂.mapClients σ) : M.State) ((sA₂, sP₂) : M.State) ⟨rfl, rfl⟩
          · have hsi : σ i ∉ C := fun hmem => hi (by
              have heq := hC (σ i) hmem
              exact σ.injective heq ▸ hmem)
            erw [execMachine_handle_inl_of_notMem (fanon n reqDom repDom).toProtocol A κ C hi,
              execMachine_handle_inl_of_notMem (fanon n reqDom repDom).toProtocol A κ C hsi]
            dsimp only [IdealFunctionality.toProtocol, fanon, StateT.run]
            simp only [ProbOracleComp.sample_pure,
              fanonOnInput_client_mapClients reqDom repDom σ h0 i x sP₂]
            erw [map_pure, map_pure, pure_bind, pure_bind]
            exact hcont (fanonOnInput reqDom repDom i x sP₂).1
              ((sA₂, (fanonOnInput reqDom repDom i x sP₂).2.mapClients σ) : M.State)
              ((sA₂, (fanonOnInput reqDom repDom i x sP₂).2) : M.State) ⟨rfl, rfl⟩
        · dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
            IdealFunctionality.toProtocol, fanon] at st₂
          rcases st₂ with ⟨sA₂, sP₂⟩
          dsimp only
          erw [Machine.runFrom_query, Machine.runFrom_query]
          erw [execMachine_fanon_handle_inr_mapClients reqDom repDom A κ C σ h0 hC, bind_map_left]
          exact bind_congr fun ⟨r, st'⟩ =>
            hcont r ((st'.1, st'.2.mapClients σ) : M.State) st' ⟨rfl, rfl⟩

/-- Executing `fanon` against any adversary `A`, static corruption set `C`, and environment `Z`
produces the exact same distribution after permuting honest client indices with `σ` (fixing issuer
`0` and `C`). -/
theorem exec_fanon_anonPermuteEnv_eq {n : ℕ} (reqDom repDom : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fanon n reqDom repDom).toProtocol A C (anonPermuteEnv σ Z) κ z =
      exec (fanon n reqDom repDom).toProtocol A C Z κ z := by
  dsimp only [exec, Machine.run, Machine.link, anonPermuteEnv]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_bind,
    Machine.closeProgram_sample]
  have hinit :
      (execMachine (fanon n reqDom repDom).toProtocol A κ C).init =
        (fun sA : (A κ C).State =>
          ((sA, ({ secParam := κ } : AnonState n)) :
            (execMachine (fanon n reqDom repDom).toProtocol A κ C).State)) <$> (A κ C).init := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fanon]
    rw [pure_bind, map_eq_pure_bind]
  rw [hinit]
  erw [bind_map_left, bind_map_left]
  exact bind_congr fun sA => congrArg Machine.closeProgram
    (execMachine_fanon_runFrom_permute reqDom repDom A κ C σ h0 hC (Z κ z) sA { secParam := κ })

/-- `fanon` has exact zero distinguishing advantage under honest-client permutations. -/
theorem advantage_fanon_anonPermuteEnv_eq_zero {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    UC.advantage (fanon n reqDom repDom).toProtocol (fanon n reqDom repDom).toProtocol
        A A C (anonPermuteEnv σ Z) κ z = 0 := by
  simp only [UC.advantage,
    exec_fanon_anonPermuteEnv_eq reqDom repDom A C σ h0 hC Z κ z, Game.advantage_self]

/-- Concrete zero-error client-permutation indistinguishability for `fanon` over arbitrary
resource predicates `Within` in `Game.IndistinguishableWithin`. -/
theorem fanon_anonPermuteEnv_indistinguishableWithin {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {AdvQ AdvR Resource : Type}
    (A : ExecAdversary (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hC : ∀ i ∈ C, σ i = i) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) AnonInput AnonOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fanon n reqDom repDom).toProtocol A C (anonPermuteEnv σ Z) κ z).eval)
      (fun Z κ => (exec (fanon n reqDom repDom).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [exec_fanon_anonPermuteEnv_eq reqDom repDom A C σ h0 hC Z κ z, Game.advantage_self]

/-! ### Explicit separation: sender-tagged non-anonymous channel break -/

/-- Backdoor reply for `leakyChannel`: `.poll` exposes originating `(client, payload)` pairs. -/
inductive LeakyBackR (n : ℕ) : Type
  | tagged (entries : List (Fin (n + 1) × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Deterministic backdoor step of `leakyChannel`: identical to `fanonOnBackdoor`, except `.poll`
reveals `(client, req)` tags. -/
def leakyOnBackdoor {n : ℕ} (q : AnonBackQ) (s : AnonState n) :
    LeakyBackR n × AnonState n :=
  match q with
  | .poll => (.tagged (s.entries.map fun e => (e.client, e.req)), s)
  | .deliverReq h => (.ack, (fanonOnBackdoor (.deliverReq h) s).2)
  | .deliverReply h => (.ack, (fanonOnBackdoor (.deliverReply h) s).2)

/-- Non-anonymous baseline channel exposing originating client indices on the backdoor. -/
def leakyChannel (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool) :
    IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ (LeakyBackR n) where
  State := AnonState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fanonOnInput reqDom repDom i x s)
  onBackdoor q s := pure (leakyOnBackdoor q s)

/-- Two-query distinguisher against `leakyChannel`: client `c₀` sends `payload`, then the
environment polls the backdoor through `dummyAdversary` and checks whether `(c₀, payload)`
appears. -/
def leakyEnv {n : ℕ} (c₀ : Fin (n + 1)) (payload : List Bool) :
    Environment (n + 1) AnonInput AnonOutput
      (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput (LeakyBackR n)) :=
  fun _ _ => do
    let _ ← queryParty c₀ (.sendReq payload)
    let resp ← queryAdv (.inr .poll)
    return match resp with
      | .inr (.tagged entries) => decide (entries = [(c₀, payload)])
      | _ => false

/-- `leakyEnv` makes at most two oracle calls per execution (`PolyBounded 2`). -/
theorem leakyEnv_polyBounded {n : ℕ} (c₀ : Fin (n + 1)) (payload : List Bool) :
    (leakyEnv c₀ payload).PolyBounded (2 : Polynomial ℕ) := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem exec_leakyChannel_eval_eq {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {C : Finset (Fin (n + 1))}
    (c₀ : Fin (n + 1)) {c₁ : Fin (n + 1)} (h1 : c₁ ≠ 0) (hc₁ : c₁ ∉ C)
    (payload : List Bool) (κ : ℕ) (hreq : reqDom κ payload = true) (z : List Bool) :
    exec (leakyChannel n reqDom repDom).toProtocol
        (dummyAdversary (n + 1) (RoutedNetQ (n + 1) AnonInput AnonBackQ)
          (RoutedNetR AnonOutput (LeakyBackR n)))
        C
        (fun _ _ => do
          let _ ← queryParty c₁ (.sendReq payload)
          let resp ← queryAdv (.inr .poll)
          return match resp with
            | .inr (.tagged entries) => decide (entries = [(c₀, payload)])
            | _ => false)
        κ z =
      pure (decide (c₁ = c₀)) := by
  have hstep2 (s₂ : (corruptRouter C ((leakyChannel n reqDom repDom).toProtocol κ C)).State) :
      Machine.closeProgram (Prod.fst <$>
          (corruptRouter C ((leakyChannel n reqDom repDom).toProtocol κ C)).runFrom
            (do
              let resp ← queryAdv (.inr .poll)
              return match resp with
                | .inr (.tagged entries) => decide (entries = [(c₀, payload)])
                | _ => false) s₂) =
        pure (decide ((s₂.entries.map (fun e => (e.client, e.req))) = [(c₀, payload)])) := by
    dsimp only [queryAdv]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    rw [corruptRouter_handle_inr_inr]
    simp only [IdealFunctionality.toProtocol, leakyChannel, StateT.run,
      ProbOracleComp.sample_pure, leakyOnBackdoor, Machine.runFrom_pure, Machine.closeProgram_map]
    rfl
  have hrun (s : (corruptRouter C ((leakyChannel n reqDom repDom).toProtocol κ C)).State) :
      Machine.closeProgram (Prod.fst <$>
          (corruptRouter C ((leakyChannel n reqDom repDom).toProtocol κ C)).runFrom
            (do
              let _ ← queryParty c₁ (.sendReq payload)
              let resp ← queryAdv (.inr .poll)
              return match resp with
                | .inr (.tagged entries) => decide (entries = [(c₀, payload)])
                | _ => false) s) =
        let s' := (fanonOnInput reqDom repDom c₁ (.sendReq payload) s).2
        pure (decide ((s'.entries.map (fun e => (e.client, e.req))) = [(c₀, payload)])) := by
    dsimp only [queryParty]
    rw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind]
    erw [Machine.runFrom_query]
    rw [corruptRouter_handle_inl_of_notMem C _ hc₁]
    simp only [IdealFunctionality.toProtocol, leakyChannel, StateT.run, ProbOracleComp.sample_pure]
    erw [Machine.closeProgram_pure, pure_bind]
    exact hstep2 _
  rw [exec_dummyAdversary, Machine.run, Machine.link, Machine.closeProgram_bind,
    Machine.closeProgram_sample]
  simp_rw [hrun]
  dsimp only [corruptRouter, IdealFunctionality.toProtocol, leakyChannel]
  rw [pure_bind]
  simp only [fanonOnInput, h1, ↓reduceIte, hreq, List.nil_append, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, Prod.mk.injEq]

/-- `leakyEnv` distinguishes `c₀` from any honest client `c₁ ≠ c₀` on `leakyChannel` with exact
probability `1`. -/
theorem advantage_leakyChannel_anonPermuteEnv_eq_one {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {C : Finset (Fin (n + 1))}
    {c₀ c₁ : Fin (n + 1)} (h0 : c₀ ≠ 0) (h1 : c₁ ≠ 0) (hc₀ : c₀ ∉ C) (hc₁ : c₁ ∉ C)
    (hne : c₀ ≠ c₁) (payload : List Bool) (κ : ℕ) (hreq : reqDom κ payload = true)
    (z : List Bool) :
    Game.advantage
      (exec (leakyChannel n reqDom repDom).toProtocol
        (dummyAdversary (n + 1) (RoutedNetQ (n + 1) AnonInput AnonBackQ)
          (RoutedNetR AnonOutput (LeakyBackR n)))
        C (anonPermuteEnv (Equiv.swap c₀ c₁) (leakyEnv c₀ payload)) κ z).eval
      (exec (leakyChannel n reqDom repDom).toProtocol
        (dummyAdversary (n + 1) (RoutedNetQ (n + 1) AnonInput AnonBackQ)
          (RoutedNetR AnonOutput (LeakyBackR n)))
        C (leakyEnv c₀ payload) κ z).eval = 1 := by
  have hperm :
      anonPermuteEnv (Equiv.swap c₀ c₁) (leakyEnv c₀ payload) =
        fun _ _ => do
          let _ ← queryParty c₁ (.sendReq payload)
          let resp ← queryAdv (.inr .poll)
          return match resp with
            | .inr (.tagged entries) => decide (entries = [(c₀, payload)])
            | _ => false := by
    funext κ' z'
    simp only [anonPermuteEnv, leakyEnv, queryParty, queryAdv, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_query, anonPermuteQuery,
      OracleComp.interpret_pure]
    rw [Equiv.swap_apply_left]
    rfl
  rw [hperm, exec_leakyChannel_eval_eq reqDom repDom c₀ h1 hc₁ payload κ hreq z]
  erw [exec_leakyChannel_eval_eq reqDom repDom c₀ h0 hc₀ payload κ hreq z]
  have hne' : c₁ ≠ c₀ := hne.symm
  simp only [hne', decide_false, decide_true, ProbComp.eval_pure]
  rw [Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- No error surface strictly below `1` can certify `leakyChannel` under `Equiv.swap c₀ c₁` for
any resource class `Within` admitting the two-query distinguisher `leakyEnv`. -/
theorem not_leakyChannel_indistinguishableWithin {n : ℕ}
    (reqDom repDom : ℕ → List Bool → Bool) {Resource : Type*}
    {C : Finset (Fin (n + 1))} {c₀ c₁ : Fin (n + 1)}
    (h0 : c₀ ≠ 0) (h1 : c₁ ≠ 0) (hc₀ : c₀ ∉ C) (hc₁ : c₁ ∉ C) (hne : c₀ ≠ c₁)
    (payload : List Bool) (z : List Bool)
    (Within : ℕ → Resource →
      Environment (n + 1) AnonInput AnonOutput
        (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput (LeakyBackR n)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hreq : reqDom κ payload = true) (hW : Within κ r (leakyEnv c₀ payload))
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' =>
        (exec (leakyChannel n reqDom repDom).toProtocol
          (dummyAdversary (n + 1) (RoutedNetQ (n + 1) AnonInput AnonBackQ)
            (RoutedNetR AnonOutput (LeakyBackR n)))
          C (anonPermuteEnv (Equiv.swap c₀ c₁) Z) κ' z).eval)
      (fun Z κ' =>
        (exec (leakyChannel n reqDom repDom).toProtocol
          (dummyAdversary (n + 1) (RoutedNetQ (n + 1) AnonInput AnonBackQ)
            (RoutedNetR AnonOutput (LeakyBackR n)))
          C Z κ' z).eval)
      Within ε := by
  intro hind
  have hle := hind κ r (leakyEnv c₀ payload) hW
  rw [advantage_leakyChannel_anonPermuteEnv_eq_one reqDom repDom h0 h1 hc₀ hc₁ hne payload κ hreq z]
    at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.UC
