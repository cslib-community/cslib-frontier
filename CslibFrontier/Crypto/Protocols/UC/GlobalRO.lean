/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Notation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators -- shake: keep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Canonical Global Random Oracle Interface (`G_RO`, `G_oRO`, `G_pRO`)

This module provides the canonical reusable Global Random Oracle (`G_RO`) interface for GUC
protocol formalizations, unifying the library's existing global random-oracle setups without
duplicating them:

1. **Non-programmable bitstring `G_RO`** (`Cslib.Crypto.Protocols.UC.gRO`, re-exported from
   `CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO`), equipped here with
   structured domain-separated queries (`DomainQuery`), cache-immutability
   (`gRO_runFrom_preserves_cached`), cross-domain non-interference
   (`gRO_lookup_ne_of_mem_support`, `gRO_runFrom_lookup_preserved_of_ne`), and query-budget
   cache-growth bounds (`gRO_runFrom_cache_length_le`).
2. **Observable non-programmable `G_oRO`** (`GlobalRO.obsResource`), built directly on
   `ProgrammableRO.Position`, `ProgrammableRO.State`, `ProgrammableRO.read`, and
   `GlobalPort.Stamped` so authenticated session positions and lazy uniform sampling are shared
   with zero duplication. Every `.hash sid x` query delegates to `ProgrammableRO.read sid x` and
   records `⟨x, v⟩` in session `sid`'s observation log whenever `shouldLog c sid = true` (with
   canonical policies `crossSessionLog` for cross-session logging and `nonFuncLog` also capturing
   direct corrupt-party `GlobalPort.access` calls). Only the session functionality position
   `.component ⟨sid, none⟩` can read `some (s.obsLog sid)` via `.observe`; all other callers,
   including corrupted parties under `GlobalPort.access`, receive `none`.
3. **Authenticated programmable `G_pRO`** (`ProgrammableRO.resource`, re-exported from
   `CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO`), linked to
   `G_oRO` by passive-observation erasure (`obsResource_run_hashOnly_eq_progResource` and
   `advantage_obsResource_progResource_hashOnly`): hash-only programs induce identical output
   distributions (`Adv[...] = 0`) under `G_oRO` and `G_pRO`.

## Model and scope

All definitions and theorems in this module are original library infrastructure in CSLib's
statistical, call-bounded, static-corruption global-setup UC port model (`#6043`, `#11047`).
Call budgets (`Machine.IsBounded`, `OracleComp.IsQueryBounded`) count external oracle calls and
private random samples only, leaving local computation unbounded.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalRO.DomainQuery`: structured `(sid, tag, input)` query for
  domain-separated global random-oracle calls.
* `Cslib.Crypto.Protocols.UC.GlobalRO.ObsRequest`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.ObsReply`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.ObsState`: request, reply, and joint cache-plus-log state
  for the observable global random oracle `G_oRO`.
* `Cslib.Crypto.Protocols.UC.GlobalRO.crossSessionLog`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.nonFuncLog`: canonical illegitimate-query logging policies.
* `Cslib.Crypto.Protocols.UC.GlobalRO.obsQuery`, `Cslib.Crypto.Protocols.UC.GlobalRO.obsObserve`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource`: the observable non-programmable global random
  oracle `GlobalSetup`.
* `Cslib.Crypto.Protocols.UC.GlobalRO.HashQuery`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.HashOnlySpec`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.liftHashToObs`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.liftHashToProg`: read/hash-only query structure, interface,
  and embeddings into `G_oRO` and `G_pRO`.

## Main results

* `Cslib.Crypto.Protocols.UC.GlobalRO.gRO_mem_support_closeEval_handle`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.gRO_lookup_ne_of_mem_support`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.gRO_runFrom_preserves_cached`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.gRO_runFrom_lookup_preserved_of_ne`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.gRO_runFrom_cache_length_le`: freshness, immutability,
  cross-domain independence, and cache-growth laws for `UC.gRO`.
* `Cslib.Crypto.Protocols.UC.GlobalRO.obsObserve_isSome_iff`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsObserve_access`: authenticated observation access control.
* `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_isBounded`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_handle_isCostBounded_observe`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_runFrom_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_run_isQueryBounded`: tight factor-`1` call-budget
  certificates for `G_oRO`.
* `Cslib.Crypto.Protocols.UC.GlobalRO.obsQuery_hit`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsQuery_miss`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsQuery_map_ro`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsQuery_logged_of_shouldLog`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_preserves_cached`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_obsLog_suffix`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_obsLog_consistent`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_obsLog_length_le`: freshness, non-programmability,
  log monotonicity, log-cache soundness, and log-size bounds for `G_oRO`.
* `Cslib.Crypto.Protocols.UC.GlobalRO.obsResource_run_hashOnly_eq_progResource`,
  `Cslib.Crypto.Protocols.UC.GlobalRO.advantage_obsResource_progResource_hashOnly`: passive
  observation erasure unifying `G_oRO` and `G_pRO`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (motivation only; exact locators not inspected).
* Restricted-observable global random-oracle query logging follows Canetti–Jain–Scafuro (2014),
  *Practical UC Security with a Global Random Oracle* (motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalRO

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Probability
open scoped NNReal

/-! ### 1. Domain-separated queries and `UC.gRO` freshness / immutability laws -/

/-- Structured domain-separated query `(sid, tag, input)` for global random-oracle calls. -/
structure DomainQuery (Sid Tag X : Type) where
  /-- Session identifier isolating protocol sessions sharing one global random oracle. -/
  sid : Sid
  /-- Domain-separation tag distinguishing hash sub-oracles within a session. -/
  tag : Tag
  /-- Payload input within `(sid, tag)`. -/
  input : X
  deriving DecidableEq

namespace DomainQuery

variable {Sid Tag X : Type}

/-- Domain-separated queries from distinct sessions are distinct. -/
theorem ne_of_sid_ne {q₁ q₂ : DomainQuery Sid Tag X} (h : q₁.sid ≠ q₂.sid) : q₁ ≠ q₂ :=
  fun he => h (congrArg DomainQuery.sid he)

/-- Domain-separated queries with distinct tags are distinct. -/
theorem ne_of_tag_ne {q₁ q₂ : DomainQuery Sid Tag X} (h : q₁.tag ≠ q₂.tag) : q₁ ≠ q₂ :=
  fun he => h (congrArg DomainQuery.tag he)

/-- Any injective bitstring encoder preserves session separation. -/
theorem encode_ne_of_sid_ne {enc : DomainQuery Sid Tag X → List Bool}
    (henc : Function.Injective enc) {q₁ q₂ : DomainQuery Sid Tag X} (h : q₁.sid ≠ q₂.sid) :
    enc q₁ ≠ enc q₂ :=
  fun he => ne_of_sid_ne h (henc he)

/-- Any injective bitstring encoder preserves tag separation. -/
theorem encode_ne_of_tag_ne {enc : DomainQuery Sid Tag X → List Bool}
    (henc : Function.Injective enc) {q₁ q₂ : DomainQuery Sid Tag X} (h : q₁.tag ≠ q₂.tag) :
    enc q₁ ≠ enc q₂ :=
  fun he => ne_of_tag_ne h (henc he)

end DomainQuery

section NonProgrammableGRO

/-- Every supported single-step transition `(v, cache')` of `UC.gRO` is either a cache hit leaving
`cache` unchanged or a cache miss drawing a length-`outLen κ` digest and prepending `(q, v)`. -/
theorem gRO_mem_support_closeEval_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (res : List Bool × List (List Bool × List Bool)) :
    res ∈ (Machine.closeEval (((gRO outLen κ).handle q).run cache)).support ↔
      (cache.lookup q = some res.1 ∧ res.2 = cache) ∨
        (cache.lookup q = none ∧ res.1.length = outLen κ ∧ res.2 = (q, res.1) :: cache) := by
  have hmem :
      res ∈ (memoize (fun _ => BitString.uniformList (outLen κ)) q cache).support ↔
        (cache.lookup q = some res.1 ∧ res.2 = cache) ∨
          (cache.lookup q = none ∧ res.1.length = outLen κ ∧ res.2 = (q, res.1) :: cache) := by
    rw [RandomOracle.mem_support_memoize_iff]
    simp only [BitString.mem_support_uniformList_iff]
  have hsupp :
      (Machine.closeEval (((gRO outLen κ).handle q).run cache)).support =
        (memoize (fun _ => BitString.uniformList (outLen κ)) q cache).support :=
    congrArg PMF.support (closeEval_gRO_handle outLen κ q cache)
  exact (Iff.of_eq (congrArg (res ∈ ·) hsupp)).trans hmem

/-- Querying `UC.gRO` at `q₁` preserves `cache.lookup q₂` for every `q₂ ≠ q₁`. -/
theorem gRO_lookup_ne_of_mem_support (outLen : ℕ → ℕ) (κ : ℕ) {q₁ q₂ : List Bool}
    (hne : q₁ ≠ q₂) (cache : List (List Bool × List Bool))
    {v : List Bool} {cache' : List (List Bool × List Bool)}
    (h : (v, cache') ∈ (Machine.closeEval (((gRO outLen κ).handle q₁).run cache)).support) :
    cache'.lookup q₂ = cache.lookup q₂ := by
  rcases (gRO_mem_support_closeEval_handle outLen κ q₁ cache (v, cache')).mp h with
    ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · dsimp only at hEq
    rw [hEq]
  · dsimp only at hEq
    rw [hEq]
    have hbeq : (q₂ == q₁) = false := beq_false_of_ne (Ne.symm hne)
    simp [List.lookup, hbeq]

/-- Every previously cached answer in `UC.gRO` is immutable across any single activation. -/
theorem gRO_lookup_some_preserved (outLen : ℕ → ℕ) (κ : ℕ) (q q' : List Bool)
    (cache : List (List Bool × List Bool)) {v v' : List Bool}
    {cache' : List (List Bool × List Bool)}
    (hcached : cache.lookup q = some v)
    (h : (v', cache') ∈ (Machine.closeEval (((gRO outLen κ).handle q').run cache)).support) :
    cache'.lookup q = some v := by
  rcases eq_or_ne q' q with rfl | hne
  · rcases (gRO_mem_support_closeEval_handle outLen κ q' cache (v', cache')).mp h with
      ⟨_, hEq⟩ | ⟨hnone, _, _⟩
    · dsimp only at hEq
      rw [hEq]
      exact hcached
    · exact absurd (hcached.symm.trans hnone) (by simp)
  · rw [gRO_lookup_ne_of_mem_support outLen κ hne cache h, hcached]

/-- **Non-programmability / immutability of `UC.gRO`**: any adaptive program running against `gRO`
preserves every previously cached key-value pair. -/
theorem gRO_runFrom_preserves_cached (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool)) {a : α} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    ∀ q v, cache.lookup q = some v → cache'.lookup q = some v := by
  have hrun : (a, cache') ∈ (ProbOracleComp.runWith
      (fun q st => Machine.closeEval (((gRO outLen κ).handle q).run st)) prog cache).support := by
    rwa [← Machine.closeEval_runFrom (gRO outLen κ) prog cache]
  exact ProbOracleComp.runWith_invariant
    (fun q st => Machine.closeEval (((gRO outLen κ).handle q).run st))
    (fun st => ∀ q v, cache.lookup q = some v → st.lookup q = some v)
    (fun q' st hst v' st' hstep q v hqv =>
      gRO_lookup_some_preserved outLen κ q q' st (hst q v hqv) hstep)
    prog cache (fun _ _ hqv => hqv) a cache' hrun

/-- **Cross-domain freshness for `UC.gRO`**: if every external query made by `prog` avoids `target`
(for example, all queries lie in a different session or domain tag), then `cache.lookup target` is
unchanged across the entire run. -/
theorem gRO_runFrom_lookup_preserved_of_ne (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (target : List Bool) (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (hne : ProbOracleComp.QueriesSatisfy (fun q => q ≠ target) prog)
    (cache : List (List Bool × List Bool)) {a : α} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    cache'.lookup target = cache.lookup target := by
  induction prog using ProbOracleComp.induction generalizing cache with
  | pure x =>
    rcases Machine.mem_support_closeEval_pure.mp h with ⟨rfl, rfl⟩
    rfl
  | sample_bind n cont ih =>
    have hcont : ∀ i, ProbOracleComp.QueriesSatisfy (fun q => q ≠ target) (cont i) := by
      intro i
      rw [ProbOracleComp.sample_unifFin] at hne
      exact (OracleComp.QueriesSatisfy.liftBind_iff.mp hne).2 i
    have hs : (a, cache') ∈ ((ProbComp.unifFin n).eval.bind
        fun i => Machine.closeEval ((gRO outLen κ).runFrom (cont i) cache)).support := by
      rwa [← Machine.closeEval_runFrom_sample_bind (gRO outLen κ) (ProbComp.unifFin n) cont cache]
    obtain ⟨i, _, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact ih i (hcont i) cache hi
  | query_bind q cont ih =>
    have hq_cont := OracleComp.QueriesSatisfy.liftBind_iff.mp hne
    have hs : (a, cache') ∈ ((Machine.closeEval (((gRO outLen κ).handle q).run cache)).bind
        fun x => Machine.closeEval ((gRO outLen κ).runFrom (cont x.1) x.2)).support := by
      rwa [← Machine.closeEval_runFrom_query_bind (gRO outLen κ) q cont cache]
    obtain ⟨⟨v, cache₁⟩, hstep, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact (ih v (hq_cont.2 v) cache₁ hrest).trans
      (gRO_lookup_ne_of_mem_support outLen κ hq_cont.1 cache hstep)

/-- Running a `b`-query-bounded program against `UC.gRO` adds at most `b` entries to the cache. -/
theorem gRO_runFrom_cache_length_le (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α) {b : ℕ}
    (hb : OracleComp.IsQueryBounded prog b) (cache : List (List Bool × List Bool))
    {a : α} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    cache'.length ≤ cache.length + b := by
  refine Machine.count_le_of_mem_support_closeEval_runFrom (gRO outLen κ) List.length
    (fun q st v st' hstep => ?_) prog hb cache h
  rcases (gRO_mem_support_closeEval_handle outLen κ q st (v, st')).mp hstep with
    ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · dsimp only at hEq
    rw [hEq]
    exact Nat.le_succ _
  · dsimp only at hEq
    rw [hEq]
    exact le_rfl

end NonProgrammableGRO

/-! ### 2. Observable non-programmable Global Random Oracle (`G_oRO`) -/

section ObservableRO

variable {Sid X : Type} {V : X → Type} {n : ℕ}

/-- Requests to the observable non-programmable global random oracle `G_oRO`: hash `(sid, x)` in
any session, or observe the logged queries of the caller's own session functionality. -/
inductive ObsRequest (Sid X : Type) where
  | hash (sid : Sid) (x : X)
  | observe

/-- Reply type of `ObsRequest`: `.hash sid x` returns `V x`, while `.observe` returns
`some log` for an authorized session functionality and `none` for unauthorized callers. -/
@[expose] def ObsReply (Sid : Type) {X : Type} (V : X → Type) : ObsRequest Sid X → Type
  | .hash _ x => V x
  | .observe => Option (List (Sigma V))

/-- Joint state of `G_oRO`: the lazily sampled per-session random-oracle cache (reusing
`ProgrammableRO.State`) together with a per-session log of observable queries (newest first). -/
structure ObsState (Sid : Type) {X : Type} (V : X → Type) where
  /-- Lazily sampled per-session random-oracle answers, shared with `ProgrammableRO`. -/
  ro : ProgrammableRO.State Sid V
  /-- Per-session list of logged `(x, v)` queries, newest first. -/
  obsLog : Sid → List (Sigma V)

/-- Initial empty state of `G_oRO`: empty cache and empty observation log in every session. -/
@[expose] def ObsState.empty : ObsState Sid V :=
  ⟨ProgrammableRO.empty, fun _ => []⟩

/-- The underlying cache of `ObsState.empty` is `ProgrammableRO.empty`. -/
@[simp, scoped grind =]
theorem ObsState.empty_ro : (ObsState.empty : ObsState Sid V).ro = ProgrammableRO.empty := rfl

/-- Every session begins with an empty observation log. -/
@[simp, scoped grind =]
theorem ObsState.empty_obsLog (sid : Sid) :
    (ObsState.empty : ObsState Sid V).obsLog sid = [] := rfl

/-- Cross-session logging policy: logs `.hash sid x` whenever the caller is `.environment`,
`.adversary`, or a component belonging to a different session `pos.sid ≠ sid`. -/
@[expose] def crossSessionLog [DecidableEq Sid] (c : Caller (Position Sid n)) (sid : Sid) : Bool :=
  match c with
  | .component pos => decide (pos.sid ≠ sid)
  | .environment | .adversary => true

/-- Strict non-functionality logging policy: logs `.hash sid x` for every caller except session
`sid`'s own unowned functionality `.component ⟨sid, none⟩`, capturing direct corrupt-party calls
routed through `GlobalPort.access`. -/
@[expose] def nonFuncLog [DecidableEq Sid] (c : Caller (Position Sid n)) (sid : Sid) : Bool :=
  match c with
  | .component ⟨i, none⟩ => decide (i ≠ sid)
  | _ => true

/-- `.environment` queries are logged under `crossSessionLog`. -/
@[simp, scoped grind =]
theorem crossSessionLog_environment [DecidableEq Sid] (sid : Sid) :
    crossSessionLog (n := n) .environment sid = true := rfl

/-- `.adversary` queries are logged under `crossSessionLog`. -/
@[simp, scoped grind =]
theorem crossSessionLog_adversary [DecidableEq Sid] (sid : Sid) :
    crossSessionLog (n := n) .adversary sid = true := rfl

/-- Same-session components are not logged under `crossSessionLog`. -/
@[simp, scoped grind =]
theorem crossSessionLog_component_same [DecidableEq Sid] (sid : Sid) (p : Option (Fin n)) :
    crossSessionLog (n := n) (.component ⟨sid, p⟩) sid = false := by
  simp [crossSessionLog]

/-- `.environment` queries are logged under `nonFuncLog`. -/
@[simp, scoped grind =]
theorem nonFuncLog_environment [DecidableEq Sid] (sid : Sid) :
    nonFuncLog (n := n) .environment sid = true := rfl

/-- `.adversary` queries are logged under `nonFuncLog`. -/
@[simp, scoped grind =]
theorem nonFuncLog_adversary [DecidableEq Sid] (sid : Sid) :
    nonFuncLog (n := n) .adversary sid = true := rfl

/-- A party position is logged under `nonFuncLog`, even for its own session. -/
@[simp, scoped grind =]
theorem nonFuncLog_component_some [DecidableEq Sid] (i sid : Sid) (p : Fin n) :
    nonFuncLog (n := n) (.component ⟨i, some p⟩) sid = true := rfl

/-- A session's own functionality is not self-logged under `nonFuncLog`. -/
@[simp, scoped grind =]
theorem nonFuncLog_component_none_same [DecidableEq Sid] (sid : Sid) :
    nonFuncLog (n := n) (.component ⟨sid, none⟩) sid = false := by
  simp [nonFuncLog]

/-- Every caller in `GlobalPort.access D Position.party C` (adversary and corrupted parties) is
logged by `nonFuncLog` for every session `sid`. -/
@[simp, scoped grind =]
theorem nonFuncLog_access [DecidableEq Sid] (D : Set (Position Sid n)) (C : Finset (Fin n))
    (c : ↥(access D Position.party C)) (sid : Sid) :
    nonFuncLog c.val sid = true := by
  rcases h : c.val with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · exact absurd (h ▸ c.property)
      (no_access_of_unowned (owner := Position.party) (i := ⟨i, none⟩) rfl D C)
  · rfl

/-- Read session `i`'s observation log if and only if the authenticated caller is the unowned
functionality position `.component ⟨i, none⟩`. -/
@[expose] def obsObserve (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    Option (List (Sigma V)) :=
  match c with
  | .component ⟨i, none⟩ => some (s.obsLog i)
  | _ => none

/-- A session's functionality observes its own session's log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_component_none (i : Sid) (s : ObsState Sid V) :
    obsObserve (.component (⟨i, none⟩ : Position Sid n)) s = some (s.obsLog i) := rfl

/-- Party positions cannot observe the query log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_component_some (i : Sid) (p : Fin n) (s : ObsState Sid V) :
    obsObserve (.component (⟨i, some p⟩ : Position Sid n)) s = none := rfl

/-- The environment cannot observe the query log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_environment (s : ObsState Sid V) :
    obsObserve (.environment : Caller (Position Sid n)) s = none := rfl

/-- The adversary cannot observe the query log. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_adversary (s : ObsState Sid V) :
    obsObserve (.adversary : Caller (Position Sid n)) s = none := rfl

/-- Observation succeeds if and only if the caller is a session functionality position. -/
theorem obsObserve_isSome_iff (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    (obsObserve c s).isSome ↔ ∃ i, c = .component ⟨i, none⟩ := by
  rcases c with _ | _ | ⟨i, _ | p⟩ <;> simp

/-- Neither the adversary nor any corrupted party can observe the query log through
`GlobalPort.access`. -/
@[simp, scoped grind =, uc_norm]
theorem obsObserve_access (D : Set (Position Sid n)) (C : Finset (Fin n))
    (c : ↥(access D Position.party C)) (s : ObsState Sid V) :
    obsObserve c.val s = none := by
  rcases h : c.val with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · exact absurd (h ▸ c.property)
      (no_access_of_unowned (owner := Position.party) (i := ⟨i, none⟩) rfl D C)
  · rfl

section StatefulOps

variable [DecidableEq Sid] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- Answer `.hash sid x` via `ProgrammableRO.read sid x` and prepend `⟨x, v⟩` to `s.obsLog sid`
whenever `shouldLog c sid = true`. -/
@[expose] noncomputable def obsQuery (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) :
    ProbComp (V x × ObsState Sid V) :=
  (fun r =>
    let log' := if shouldLog c sid then
      Function.update s.obsLog sid (⟨x, r.1⟩ :: s.obsLog sid)
    else s.obsLog
    (r.1, ⟨r.2, log'⟩)) <$> ProgrammableRO.read sid x s.ro

/-- Canonical observable non-programmable global random oracle `G_oRO` as an authenticated
`GlobalSetup`. -/
@[expose] noncomputable def obsResource (n : ℕ) (Sid : Type) [DecidableEq Sid]
    {X : Type} [DecidableEq X] (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    (shouldLog : Caller (Position Sid n) → Sid → Bool) :
    GlobalSetup (Stamped (Position Sid n) (ObsReply Sid V)) := fun _ =>
  { State := ObsState Sid V
    init := pure ObsState.empty
    handle
      | (c, .hash sid x) => fun s => ProbOracleComp.sample (obsQuery shouldLog c sid x s)
      | (c, .observe) => fun s => pure (obsObserve c s, s) }

/-- The initial state of `obsResource` is `ObsState.empty`. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_init (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) :
    (obsResource n Sid V shouldLog κ).init = pure ObsState.empty := rfl

/-- Handling a `.hash` activation runs `obsQuery`. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_handle_hash (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) :
    ((obsResource n Sid V shouldLog κ).handle (c, .hash sid x)).run s =
      ProbOracleComp.sample (obsQuery shouldLog c sid x s) := rfl

/-- Handling an `.observe` activation returns `(obsObserve c s, s)` deterministically. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_handle_observe (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    ((obsResource n Sid V shouldLog κ).handle (c, .observe)).run s =
      pure (obsObserve c s, s) := rfl

/-- Evaluating `(obsResource ... κ).run prog` starts from `ObsState.empty`. -/
@[simp, scoped grind =, uc_norm]
theorem obsResource_eval_run (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α) :
    ((obsResource n Sid V shouldLog κ).run prog).eval =
      (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog ObsState.empty)).map
        Prod.fst :=
  Machine.eval_run_of_init_pure (obsResource n Sid V shouldLog κ) prog rfl

/-- **Passive observation**: projecting the `ProgrammableRO.State` out of `obsQuery` recovers
`ProgrammableRO.read` identically, so logging never alters hash answers or cache evolution. -/
@[simp, scoped grind =]
theorem obsQuery_map_ro (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) :
    Prod.map id ObsState.ro <$> obsQuery shouldLog c sid x s =
      ProgrammableRO.read sid x s.ro := by
  simp only [obsQuery, Functor.map_map]
  exact id_map (ProgrammableRO.read sid x s.ro)

/-- On a cache hit `s.ro.cells sid x = some v`, `obsQuery` returns `v` deterministically without
sampling, keeping `s.ro` unchanged and logging `⟨x, v⟩` iff `shouldLog c sid = true`. -/
@[simp]
theorem obsQuery_hit (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V) (v : V x)
    (h : s.ro.cells sid x = some v) :
    obsQuery shouldLog c sid x s =
      pure (v, ⟨s.ro, if shouldLog c sid then
        Function.update s.obsLog sid (⟨x, v⟩ :: s.obsLog sid) else s.obsLog⟩) := by
  simp [obsQuery, ProgrammableRO.read_hit sid x s.ro v h]

/-- On a cache miss `s.ro.cells sid x = none`, `obsQuery` draws `v ← $ᵗ V x`, commits `[⟨x, v⟩]`
to session `sid`, and logs `⟨x, v⟩` iff `shouldLog c sid = true`. -/
@[scoped grind =]
theorem obsQuery_miss (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V)
    (h : s.ro.cells sid x = none) :
    obsQuery shouldLog c sid x s =
      (fun v => (v, ⟨ProgrammableRO.commit sid [⟨x, v⟩] s.ro,
        if shouldLog c sid then
          Function.update s.obsLog sid (⟨x, v⟩ :: s.obsLog sid)
        else s.obsLog⟩)) <$> ProbComp.uniform (V x) := by
  simp [obsQuery, ProgrammableRO.read_miss sid x s.ro h, Functor.map_map]

/-- Characterization of every outcome `(v, s')` in the support of `(obsQuery ...).eval`. -/
theorem mem_support_obsQuery_eval {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid : Sid} {x : X} {s : ObsState Sid V}
    {v : V x} {s' : ObsState Sid V}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    (v, s'.ro) ∈ (ProgrammableRO.read sid x s.ro).eval.support ∧
      s'.obsLog = if shouldLog c sid then
        Function.update s.obsLog sid (⟨x, v⟩ :: s.obsLog sid) else s.obsLog := by
  simp only [obsQuery, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨⟨w, ro'⟩, hw, heq⟩ := h
  cases heq
  exact ⟨hw, rfl⟩

/-- Every supported outcome `(v, s')` of `obsQuery` caches `some v` at `(sid, x)`. -/
theorem obsQuery_cells_self {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid : Sid} {x : X} {s : ObsState Sid V}
    {v : V x} {s' : ObsState Sid V}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    s'.ro.cells sid x = some v :=
  ProgrammableRO.cells_self_of_mem_support_read_eval (mem_support_obsQuery_eval h).1

/-- Every supported outcome of `obsQuery` preserves all previously cached cells across all sessions.
-/
theorem obsQuery_preserves_cached {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid u : Sid} {x y : X} {s s' : ObsState Sid V} {v : V x}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support)
    (hne : s.ro.cells u y ≠ none) :
    s'.ro.cells u y = s.ro.cells u y :=
  ProgrammableRO.cells_eq_of_mem_support_read_eval (mem_support_obsQuery_eval h).1 hne

/-- Querying session `sid` leaves every other session's observation log untouched. -/
theorem obsQuery_obsLog_other {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid sid' : Sid} (hne : sid' ≠ sid)
    {x : X} {s s' : ObsState Sid V} {v : V x}
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    s'.obsLog sid' = s.obsLog sid' := by
  rw [(mem_support_obsQuery_eval h).2]
  split_ifs
  · exact Function.update_of_ne hne _ _
  · rfl

/-- When `shouldLog c sid = true`, every supported outcome `(v, s')` of `obsQuery` records `⟨x, v⟩`
at the head of `s'.obsLog sid`. -/
theorem obsQuery_logged_of_shouldLog {shouldLog : Caller (Position Sid n) → Sid → Bool}
    {c : Caller (Position Sid n)} {sid : Sid} {x : X} {s s' : ObsState Sid V} {v : V x}
    (hlog : shouldLog c sid = true)
    (h : (v, s') ∈ (obsQuery shouldLog c sid x s).eval.support) :
    s'.obsLog sid = ⟨x, v⟩ :: s.obsLog sid := by
  rw [(mem_support_obsQuery_eval h).2, hlog]
  simp

/-! #### Call-budget certificates for `obsResource` -/

/-- `.observe` activations incur `0` calls for an arbitrary coin-cost function. -/
theorem obsResource_handle_isCostBounded_observe (cost : ℕ ⊕ Empty → ℕ)
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (s : ObsState Sid V) :
    OracleComp.IsCostBounded cost
      (((obsResource n Sid V shouldLog κ).handle (c, .observe)).run s) 0 := by
  rw [obsResource_handle_observe]
  exact OracleComp.IsCostBounded.pure _ 0

/-- `obsResource` makes at most `1` private sample per activation (`0` on `.observe` and cache
hits, `1` on cache misses). -/
theorem obsResource_isBounded (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) :
    (obsResource n Sid V shouldLog κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, ?_⟩
  rintro ⟨c, ⟨sid, x⟩ | _⟩ s
  · dsimp only [obsResource, StateT.run]
    apply Machine.isQueryBounded_sample
    cases h : s.ro.cells sid x with
    | some v =>
      rw [obsQuery_hit shouldLog c sid x s v h]
      exact OracleComp.IsCostBounded.pure _ 1
    | none =>
      rw [obsQuery_miss shouldLog c sid x s h]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_uniform _)
  · exact (obsResource_handle_isCostBounded_observe (fun _ => 1) shouldLog κ c s).mono
      (Nat.zero_le 1)

/-- Tight factor-`1` query-budget preservation under `Machine.runFrom` for `obsResource`. -/
theorem obsResource_runFrom_isQueryBounded (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    {m : ℕ} (hm : OracleComp.IsQueryBounded prog m) (s : ObsState Sid V) :
    OracleComp.IsQueryBounded ((obsResource n Sid V shouldLog κ).runFrom prog s) m := by
  refine OracleComp.IsCostBounded.run_interpret (fun q st => ?_) hm s
  rcases q with k | q₀
  · change OracleComp.IsQueryBounded
      ((StateT.lift (OracleComp.query (spec := probOracleSpec OracleSpec.empty) (.inl k))).run st) 1
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact (obsResource_isBounded (n := n) (Sid := Sid) (V := V) shouldLog κ).2 q₀ st

/-- Tight factor-`1` query-budget preservation under `Machine.run` for `obsResource`. -/
theorem obsResource_run_isQueryBounded (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    {m : ℕ} (hm : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((obsResource n Sid V shouldLog κ).run prog) m := by
  refine Machine.isQueryBounded_closeProgram ?_
  uc_norm [Machine.link]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (obsResource_runFrom_isQueryBounded shouldLog κ prog hm ObsState.empty)

/-! #### Invariants: non-programmability, log monotonicity, log-cache soundness, and size -/

/-- Closed single-step PMF kernel of `obsResource` on `ObsState Sid V`. -/
private noncomputable def obsKernel (shouldLog : Caller (Position Sid n) → Sid → Bool) :
    (q : Caller (Position Sid n) × ObsRequest Sid X) →
      StateT (ObsState Sid V) PMF (Stamped (Position Sid n) (ObsReply Sid V) q)
  | (c, .hash sid x) => fun s => (obsQuery shouldLog c sid x s).eval
  | (c, .observe) => fun s => PMF.pure (obsObserve c s, s)

private theorem closeEval_obsResource_runFrom (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V) :
    Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s) =
      ProbOracleComp.runWith (obsKernel shouldLog) prog s := by
  refine (Machine.closeEval_runFrom (obsResource n Sid V shouldLog κ) prog s).trans ?_
  have hker :
      (fun q (st : ObsState Sid V) =>
        Machine.closeEval (((obsResource n Sid V shouldLog κ).handle q).run st)) =
      obsKernel shouldLog := by
    funext q st
    rcases q with ⟨c, ⟨sid, x⟩ | _⟩
    · exact Machine.closeEval_sample _
    · exact Machine.closeEval_pure _
  exact congrFun (congrFun (congrArg
    (fun h => @ProbOracleComp.runWith _ (Stamped (Position Sid n) (ObsReply Sid V))
      (ObsState Sid V) α h) hker) prog) s

/-- **Non-programmability of `G_oRO`**: every adaptive execution preserves all previously cached
entries across every session. -/
theorem obsResource_preserves_cached (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V) {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support) :
    ∀ u x v, s.ro.cells u x = some v → s'.ro.cells u x = some v := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.runWith_invariant (obsKernel shouldLog)
    (fun st => ∀ u x v, s.ro.cells u x = some v → st.ro.cells u x = some v)
    ?_ prog s (fun _ _ _ hv => hv) a s' hrun
  rintro ⟨c, ⟨sid, x⟩ | _⟩ st hst ans st' hstep u y v hv
  · exact (obsQuery_preserves_cached hstep (by simp [hst u y v hv])).trans (hst u y v hv)
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    exact heq ▸ hst u y v hv

/-- **Log monotonicity of `G_oRO`**: across any adaptive execution, the initial observation log of
every session remains a suffix of the final observation log. -/
theorem obsResource_obsLog_suffix (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V) {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support)
    (u : Sid) :
    s.obsLog u <:+ s'.obsLog u := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.runWith_invariant (obsKernel shouldLog)
    (fun st => s.obsLog u <:+ st.obsLog u)
    ?_ prog s (List.suffix_refl _) a s' hrun
  rintro ⟨c, ⟨sid, x⟩ | _⟩ st hst ans st' hstep
  · rcases eq_or_ne u sid with rfl | hne
    · rw [(mem_support_obsQuery_eval hstep).2]
      split_ifs
      · simp only [Function.update_self]
        exact hst.trans (List.suffix_cons _ _)
      · exact hst
    · rwa [obsQuery_obsLog_other hne hstep]
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    exact heq ▸ hst

/-- **Log-cache soundness of `G_oRO`**: starting from `ObsState.empty` (or any consistent state),
every logged query-reply pair `⟨x, v⟩ ∈ s'.obsLog u` matches the live oracle cache
`s'.ro.cells u x = some v`. -/
theorem obsResource_obsLog_consistent (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V)
    (hs : ∀ u (e : Sigma V), e ∈ s.obsLog u → s.ro.cells u e.1 = some e.2)
    {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support) :
    ∀ u (e : Sigma V), e ∈ s'.obsLog u → s'.ro.cells u e.1 = some e.2 := by
  have hrun : (a, s') ∈ (ProbOracleComp.runWith (obsKernel shouldLog) prog s).support := by
    rwa [← closeEval_obsResource_runFrom shouldLog κ prog s]
  refine ProbOracleComp.runWith_invariant (obsKernel shouldLog)
    (fun st => ∀ u (e : Sigma V), e ∈ st.obsLog u → st.ro.cells u e.1 = some e.2)
    ?_ prog s hs a s' hrun
  rintro ⟨c, ⟨sid, x⟩ | _⟩ st hst ans st' hstep u e he
  · have hlog := (mem_support_obsQuery_eval hstep).2
    rw [hlog] at he
    split_ifs at he with hcond
    · rcases eq_or_ne u sid with rfl | hne
      · simp only [Function.update_self, List.mem_cons] at he
        rcases he with rfl | he_old
        · exact obsQuery_cells_self hstep
        · exact (obsQuery_preserves_cached hstep (by simp [hst u e he_old])).trans
            (hst u e he_old)
      · rw [Function.update_of_ne hne] at he
        exact (obsQuery_preserves_cached hstep (by simp [hst u e he])).trans (hst u e he)
    · exact (obsQuery_preserves_cached hstep (by simp [hst u e he])).trans (hst u e he)
  · have heq : st' = st := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)
    exact heq ▸ hst u e (heq ▸ he)

/-- Running a `b`-query-bounded program against `G_oRO` grows any session's observation log by at
most `b` entries. -/
theorem obsResource_obsLog_length_le (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    {b : ℕ} (hb : OracleComp.IsQueryBounded prog b) (s : ObsState Sid V)
    {a : α} {s' : ObsState Sid V}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource n Sid V shouldLog κ).runFrom prog s)).support)
    (u : Sid) :
    (s'.obsLog u).length ≤ (s.obsLog u).length + b := by
  refine Machine.count_le_of_mem_support_closeEval_runFrom (obsResource n Sid V shouldLog κ)
    (fun st => (st.obsLog u).length) (fun q st ans st' hstep => ?_) prog hb s h
  have hstepK : (ans, (st' : ObsState Sid V)) ∈ (obsKernel shouldLog q st).support := by
    have hker :
        Machine.closeEval (((obsResource n Sid V shouldLog κ).handle q).run st) =
          obsKernel shouldLog q st := by
      rcases q with ⟨c, ⟨sid, x⟩ | _⟩
      · exact Machine.closeEval_sample _
      · exact Machine.closeEval_pure _
    rwa [← hker]
  rcases q with ⟨c, ⟨sid, x⟩ | _⟩
  · change (st'.obsLog u).length ≤ (st.obsLog u).length + 1
    rw [(mem_support_obsQuery_eval hstepK).2]
    split_ifs
    · rcases eq_or_ne u sid with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact Nat.le_succ _
    · exact Nat.le_succ _
  · have heq : (st' : ObsState Sid V) = st :=
      congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstepK)
    change (st'.obsLog u).length ≤ (st.obsLog u).length + 1
    rw [heq]
    exact Nat.le_succ _

/-! ### 3. Passive-observation erasure unifying `G_oRO` and `G_pRO` -/

/-- Stamped read/hash-only query shared by `G_oRO` and `G_pRO`. -/
structure HashQuery (n : ℕ) (Sid X : Type) where
  /-- Authenticated caller origin. -/
  caller : Caller (Position Sid n)
  /-- Target session identifier. -/
  sid : Sid
  /-- Query input. -/
  input : X
  deriving DecidableEq

/-- Hash/read-only stamped global-RO interface mapping `q : HashQuery n Sid X` to `V q.input`. -/
abbrev HashOnlySpec (n : ℕ) (Sid : Type) {X : Type} (V : X → Type) :
    HashQuery n Sid X → Type :=
  fun q => V q.input

/-- Embed a hash-only program into `G_oRO` (`obsResource`). -/
@[expose] def liftHashToObs {α : Type}
    (prog : ProbOracleComp (HashOnlySpec n Sid V) α) :
    ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α :=
  ProbOracleComp.simulate
    (fun (r : HashQuery n Sid X) => ProbOracleComp.query
      (spec := Stamped (Position Sid n) (ObsReply Sid V)) (r.caller, .hash r.sid r.input)) prog

/-- Embed a hash-only program into `G_pRO` (`ProgrammableRO.resource`). -/
@[expose] def liftHashToProg {α : Type}
    (prog : ProbOracleComp (HashOnlySpec n Sid V) α) :
    ProbOracleComp (Stamped (Position Sid n) (ProgrammableRO.Reply Sid V)) α :=
  ProbOracleComp.simulate
    (fun (r : HashQuery n Sid X) => ProbOracleComp.query
      (spec := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
      (r.caller, .read r.sid r.input))
    prog

/-- **Passive-observation erasure (`G_oRO` ↔ `G_pRO`)**: any hash-only program induces the exact
same output distribution whether run against the observable `obsResource` or against the
authenticated programmable `ProgrammableRO.resource`. -/
theorem obsResource_run_hashOnly_eq_progResource
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (HashOnlySpec n Sid V) α) :
    ((obsResource n Sid V shouldLog κ).run (liftHashToObs prog)).eval =
      ((ProgrammableRO.resource n Sid V κ).run (liftHashToProg prog)).eval := by
  let hObs : (r : HashQuery n Sid X) →
      StateT (ObsState Sid V) PMF (HashOnlySpec n Sid V r) :=
    fun r s => (obsQuery shouldLog r.caller r.sid r.input s).eval
  let hProg : (r : HashQuery n Sid X) →
      StateT (ProgrammableRO.State Sid V) PMF (HashOnlySpec n Sid V r) :=
    fun r s => (ProgrammableRO.read r.sid r.input s).eval
  have hobs :
      Machine.closeEval
          ((obsResource n Sid V shouldLog κ).runFrom (liftHashToObs prog) ObsState.empty) =
        ProbOracleComp.runWith hObs prog ObsState.empty :=
    (closeEval_obsResource_runFrom shouldLog κ (liftHashToObs prog) ObsState.empty).trans <|
      (ProbOracleComp.runWith_simulate (obsKernel shouldLog)
        (fun (r : HashQuery n Sid X) => ProbOracleComp.query
          (spec := Stamped (Position Sid n) (ObsReply Sid V)) (r.caller, .hash r.sid r.input))
        prog ObsState.empty).trans <|
      congrFun (congrFun (congrArg
        (fun h => @ProbOracleComp.runWith _ (HashOnlySpec n Sid V) (ObsState Sid V) α h)
        (funext fun r => funext fun s =>
          ProbOracleComp.runWith_query (obsKernel shouldLog) (r.caller, .hash r.sid r.input) s))
        prog) ObsState.empty
  have hprog :
      Machine.closeEval
          ((ProgrammableRO.resource n Sid V κ).runFrom (liftHashToProg prog)
            ProgrammableRO.empty) =
        ProbOracleComp.runWith hProg prog ProgrammableRO.empty :=
    (Machine.closeEval_runFrom (ProgrammableRO.resource n Sid V κ) (liftHashToProg prog)
        ProgrammableRO.empty).trans <|
      (ProbOracleComp.runWith_simulate
        (fun q st => Machine.closeEval (((ProgrammableRO.resource n Sid V κ).handle q).run st))
        (fun (r : HashQuery n Sid X) => ProbOracleComp.query
          (spec := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (r.caller, .read r.sid r.input))
        prog ProgrammableRO.empty).trans <|
      congrFun (congrFun (congrArg
        (fun h => @ProbOracleComp.runWith _ (HashOnlySpec n Sid V)
          (ProgrammableRO.State Sid V) α h)
        (funext fun r => funext fun s =>
          (ProbOracleComp.runWith_query _ (r.caller, ProgrammableRO.Request.read r.sid r.input)
            s).trans (Machine.closeEval_sample _)))
        prog) ProgrammableRO.empty
  have hmap :
      (ProbOracleComp.runWith hObs prog ObsState.empty).map (fun x => (x.1, x.2.ro)) =
        ProbOracleComp.runWith hProg prog ProgrammableRO.empty :=
    ProbOracleComp.runWith_map_state hObs hProg ObsState.ro
      (fun r s => by
        change (obsQuery shouldLog r.caller r.sid r.input s).eval.map (Prod.map id ObsState.ro) =
          (ProgrammableRO.read r.sid r.input s.ro).eval
        rw [← ProbComp.eval_map, obsQuery_map_ro])
      prog ObsState.empty
  have hfst := congrArg (PMF.map Prod.fst) hmap
  simp only [PMF.map_comp, Function.comp_def] at hfst
  exact (obsResource_eval_run shouldLog κ (liftHashToObs prog)).trans <|
    (congrArg (PMF.map Prod.fst) hobs).trans <|
      hfst.trans <|
        (congrArg (PMF.map Prod.fst) hprog).symm.trans
          (ProgrammableRO.resource_eval_run κ (liftHashToProg prog)).symm

/-- **Zero distinguishing advantage between `G_oRO` and `G_pRO` on hash-only games**. -/
theorem advantage_obsResource_progResource_hashOnly
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (prog : ProbOracleComp (HashOnlySpec n Sid V) Bool) :
    Adv[(obsResource n Sid V shouldLog κ).run (liftHashToObs prog),
        (ProgrammableRO.resource n Sid V κ).run (liftHashToProg prog)] = 0 :=
  ProbComp.advantage_eq_zero_of_eval_eq
    (obsResource_run_hashOnly_eq_progResource shouldLog κ prog)

end StatefulOps

end ObservableRO

end Cslib.Crypto.Protocols.UC.GlobalRO
