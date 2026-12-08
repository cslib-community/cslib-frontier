/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Multi-session universal composition for a fixed session family

This module proves fixed-arity multi-session composition steps for this library's own call-bounded,
static-corruption port-model emulation notions (`UC.EmulatesDummyWithin`, `UC.EmulatesWithin`,
`UC.Emulates`, `UC.Realizes`), transferring the packaged dependent engine (`pkgComposeHetFamily`,
`EmulatesDummyWithin.pkgComposeHetFamily`, `Emulates.pkgComposeHetFamily`,
`pkgComposeHetFamily_polyBounded`, `pkgMultiHybridSim_polyBounded`) in
`CslibFrontier.Crypto.Protocols.UC.HetMultiSession` and its dependent SSP hybrid bound
`SSP.advantage_parFinDep_le_sum` [BrzuskaDFKK2018] across the `Prod`-to-`Sigma` bridge
(`SSP.sessionToDepProg`, `exec_composeFamily_eq_pkgCompose`, `composeFamily_handle_eq_pkgCompose`).

## Scope and relation to [Canetti2020]

These results adapt Theorem 22, Corollaries 23–24, and the heterogeneous-family extension of
Section 6.3 of [Canetti2020] to a **fixed number `m` of sessions chosen in advance; not dynamic
session creation; this is not the full Theorem 22** (remaining dynamic-spawning and PPT runtime
gaps tracked under #5293). Specifically:

1. **Fixed `Fin m` session family vs. dynamic `SID` spawning and `#8665`.** In Theorem 22 of
   [Canetti2020] (JACM p. 28:58; ePrint 2000/067, rev. February 11, 2020, p. 61), a calling
   protocol dynamically spawns `poly(κ)` subroutine sessions indexed by bitstring session
   identifiers across a recursive ITI call tree. The existing homogeneous construction in
   `CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession` (#8665) handles lazy first-touch
   creation over arbitrary `[DecidableEq SID]` identifiers for depth-1 instances of one shared
   protocol. Here `m : ℕ` is a fixed finite arity (`Fin m`) of depth-1 subroutine sessions,
   universally quantified over `{m : ℕ}` in every theorem (so concrete `EmulatesWithin` bounds
   instantiate `m := q.eval κ` at any fixed security parameter `κ`); heterogeneous interfaces with
   lazy `SID` allocation or recursive ITI spawning are outside scope here (#5293).
2. **Heterogeneous §6.3 families with one fixed interface per side.** In Section 6.3 of
   [Canetti2020] (JACM p. 28:67; ePrint p. 70), distinct session identifiers may invoke distinct
   protocols. In `EmulatesDummyWithin.composeFamily` and `Emulates.composeFamily`, the protocol
   implementations and their private state types (`(π j κ C).State`, `(φ j κ C).State`) may vary
   with the session `j : Fin m`, while the party count `n`, party input/output types `SubIn` and
   `SubOut`, and each side's network message types (`NQ₁`, `NR₁` and `NQ₂`, `NR₂`) are shared
   across all `m` sessions (fully varying interfaces are in `HetMultiSession`).
3. **Per-activation machine budgets and total environment budget vs. PPT ITMs and §4.4.**
   `MultiHybridProtocol.PolyBounded`, `Protocol.PolyBounded`, and `Adversary.PolyBounded` bound
   oracle calls and private samples per activation (and initial state sampling), whereas
   `Environment.PolyBounded` bounds the total number of oracle calls and private samples made by the
   environment across the whole interaction `Z κ z` (see `Cslib.Crypto.Protocols.UC.Emulates`).
   Pure computation, state size, and message length are unbounded (#5293). By contrast, Section 4.4
   of [Canetti2020] (JACM p. 28:48; ePrint p. 50) defines statistical emulation with unbounded
   computation and quantitative running-time simulation overhead, and Theorem 22 is proved for PPT
   ITMs; no implication to or from Canetti's PPT or Section 4.4 notions is established here.
4. **Static same-party corruptions `C : Finset (Fin n)` vs. adaptive per-identity corruptions.**
   The calling protocol `ρ κ C` and all `m` subroutine sessions `corruptRouter C (σ j κ C)` share
   the same static corruption set `C`, fixed prior to execution.
5. **Typed ports as structural analogue of Canetti's runtime checks.** Canetti enforces subroutine
   isolation, extended-session addressing, and `(π, φ, ξ)`-compliance dynamically at runtime via
   ITI identity/PID/SID checks and the control function. Here closed `Machine OracleSpec.empty`
   encapsulation inside `SSP.parFin`, indexed network ports (`HetMultiNetQ.sub j q`), and typed
   `SubSessionCall m n SubIn` party ports (corresponding to `ξ = univ`) enforce those conditions
   statically by types.

Unlike the single-session theorem (`m = 1` in `UC.Emulates.compose`), where only `hρ` needs a
polynomial call budget, for `m ≥ 2` the single-hop hybrid distinguisher internally simulates both
real sessions `π j` (`j > j₀`) and ideal simulated sessions `(φ j, S j)` (`j < j₀`), so polynomial
call budgets on both `π` and `φ` (`hπ`, `hφ`) are essential—matching Canetti's hypothesis that
`ρ`, `π`, and `φ` are all bounded protocols.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubSessionCall`: named record selecting a target subroutine session `j`
  and target party port `party`.
* `Cslib.Crypto.Protocols.UC.multiPartySpec`, `Cslib.Crypto.Protocols.UC.MultiHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.MultiHybridProtocol.PolyBounded`: multi-session hybrid protocols.
* `Cslib.Crypto.Protocols.UC.MultiNetQ`: composed network request port tagging outer vs.
  per-session subroutine traffic (paired with the sum reply type `NetR ⊕ RoutedNetR SubOut NR`).
* `Cslib.Crypto.Protocols.UC.sessionRouter`: `m` isolated static-corruption sessions via
  `SSP.parFin`.
* `Cslib.Crypto.Protocols.UC.multiHybridWrap`, `Cslib.Crypto.Protocols.UC.composeFamily`,
  `Cslib.Crypto.Protocols.UC.composeMulti`: multi-session subroutine replacement.
* `Cslib.Crypto.Protocols.UC.multiHybridSim`:
  parallel composition of per-session dummy-adversary simulators.
* `Cslib.Crypto.Protocols.UC.absorbMultiHybrid`: absorbed multi-session environment.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_composeFamily_dummy`,
  `Cslib.Crypto.Protocols.UC.liftMultiParty_map`,
  `Cslib.Crypto.Protocols.UC.liftMultiParty_pure`,
  `Cslib.Crypto.Protocols.UC.liftMultiParty_bind`,
  `Cslib.Crypto.Protocols.UC.liftMultiParty_sample`,
  `Cslib.Crypto.Protocols.UC.liftMultiParty_query`,
  `Cslib.Crypto.Protocols.UC.closeEval_runFrom_liftMultiParty_sample_bind`,
  `Cslib.Crypto.Protocols.UC.closeEval_runFrom_sessionRouter_liftMultiParty_query_pure`,
  `Cslib.Crypto.Protocols.UC.multiHybridWrap_handle_inl`,
  `Cslib.Crypto.Protocols.UC.multiHybridWrap_handle_inr_outer`,
  `Cslib.Crypto.Protocols.UC.multiHybridWrap_handle_inr_sub`: running `composeFamily ρ π` with
  the dummy adversary equals running `sessionRouter` against `absorbMultiHybrid`, together with
  `liftMultiParty` and `multiHybridWrap` rewriting equations.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeFamily_multiHybridSim`,
  `Cslib.Crypto.Protocols.UC.composeFamily_polyBounded`,
  `Cslib.Crypto.Protocols.UC.multiHybridSim_polyBounded`: running `composeFamily ρ φ` with
  `multiHybridSim S` has the same output distribution as running `m` parallel ideal-world
  executions against `absorbMultiHybrid`, and the polynomial call budgets for `composeFamily` and
  `multiHybridSim`.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeFamily`,
  `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeMulti`: fixed-session composition steps for
  dummy-adversary emulation (transferred from `EmulatesDummyWithin.pkgComposeHetFamily`).
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.composeMulti`: fixed-session quantitative composition
  step with explicit simulator call overhead and distinguishing bound.
* `Cslib.Crypto.Protocols.UC.Emulates.composeFamily`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeMulti`: fixed-session heterogeneous and homogeneous
  composition steps for `UC.Emulates` (transferred from `Emulates.pkgComposeHetFamily`).
* `Cslib.Crypto.Protocols.UC.Realizes.composeMulti`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeMulti_trans`: fixed-session composition steps for
  `UC.Realizes`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1 (Theorem 22 p. 28:58; Corollaries 23–24 p. 28:59), Section 6.2 (hybrid proof,
  pp. 28:59–28:67), and Section 6.3 (heterogeneous families, p. 28:67); IACR ePrint 2000/067
  (rev. February 11, 2020), pp. 61–62, 65, 70.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin` and `SSP.advantage_parFin_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Ports, hybrid protocols, and session routing -/

/-- A subroutine party-port call from a multi-session hybrid protocol: delivers `input` to target
party port `party` of subroutine session `session` (or polls it). -/
abbrev SubSessionCall (m n : ℕ) (SubIn : Type) : Type :=
  HetSubSessionCall m n (fun _ => SubIn)

/-- The party-port interface of `m` subroutine sessions of `n` parties: each `SubSessionCall`
receives an optional output of the subroutine. -/
abbrev multiPartySpec (m n : ℕ) (SubIn SubOut : Type) : SubSessionCall m n SubIn → Type :=
  hetMultiPartySpec m n (fun _ => SubIn) (fun _ => SubOut)

/-- An `n`-party protocol in the multi-session hybrid model of `m` subroutine sessions with party
inputs `SubIn` and outputs `SubOut`. -/
abbrev MultiHybridProtocol (m n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) : Type 1 :=
  HetMultiHybridProtocol m n In Out NetQ NetR (fun _ => SubIn) (fun _ => SubOut)

/-- Every activation of the multi-session hybrid protocol at security parameter `κ` makes at most
`p.eval κ` calls, counting private samples and subroutine calls. -/
abbrev MultiHybridProtocol.PolyBounded {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  HetMultiHybridProtocol.PolyBounded ρ p

/-- Network-side query to a multi-session composed protocol: either a query to the calling
protocol `ρ`'s own network port, or a query to subroutine session `session`'s routed network
port. -/
abbrev MultiNetQ (m : ℕ) (NetQ SubRoutedQ : Type) : Type :=
  HetMultiNetQ m NetQ (fun _ => SubRoutedQ)

/-- Parallel router for `m` independent subroutine sessions sharing the static corruption set `C`.
Each session `j : Fin m` owns its private state inside `SSP.parFin` and cannot inspect or mutate
any other session's state. -/
@[expose] def sessionRouter {m n : ℕ} {SubIn SubOut NQ NR : Type} (C : Finset (Fin n))
    (σ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)) :
    Machine OracleSpec.empty
      (SSP.sessionSpec m (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
        (RoutedNetR SubOut NR))) :=
  SSP.parFin fun j => corruptRouter C (σ j)

/-- A program calling only the multi-session subroutine party port, lifted to call the `m`-session
interface `SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)`. -/
@[expose] def liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    ProbOracleComp (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)))
        (Sum.inl k))
      fun c => ProbOracleComp.query
        (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
        (c.session, Sum.inl (c.party, c.input)))
    program

/-- Wrap a multi-session hybrid protocol machine so its subroutine party calls target
`SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)` and each subroutine session's network port
is exposed under `HetMultiNetQ.sub j` / `Sum.inr`. -/
@[expose] def multiHybridWrap {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
      (protocolSpec n In Out (MultiNetQ m NetQ NQ) (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => liftMultiParty ((M.handle (.inl p)).run s)
    | .inr (.outer q) => fun s => liftMultiParty ((Sum.inl <$> M.handle (.inr q)).run s)
    | .inr (.sub j q) => StateT.lift (Sum.inr <$>
        ProbOracleComp.query (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
          (j, Sum.inr q))

/-- Heterogeneous multi-session subroutine replacement: the hybrid protocol `ρ` with its `m`
subroutine sessions answered by the independent protocol family `σ : Fin m → Protocol …` behind
`sessionRouter C`, sharing the same parties and static corruption set `C`. -/
@[expose] def composeFamily {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : Fin m → Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  fun κ C => (multiHybridWrap (ρ κ C)).comp (sessionRouter C fun j => σ j κ C)

/-- Homogeneous multi-session subroutine replacement: `ρ` calling `m` independent instances of the
same protocol `σ`. -/
abbrev composeMulti {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  composeFamily ρ (fun _ => σ)

/-! ### Multi-session simulator, absorbed hybrid, and single-hop reduction environment -/

/-- Reply packaging forgetting the session index when subroutine output and network reply types are
shared across all sessions. -/
def multiReplyPkg (m : ℕ) (SubOut NR : Type) :
    MultiReplyPkg m (fun _ => SubOut) (fun _ => NR) (RoutedNetR SubOut NR) where
  inj _ r := r
  proj _ r := r
  proj_inj _ _ := rfl

/-- The composed simulator for `composeFamily ρ π` against `composeFamily ρ φ`, running an
independent simulator `S j` for each subroutine session `j : Fin m`. -/
def multiHybridSim {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    Adversary n
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  pkgMultiHybridSim (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) S

/-- Definitional bridge identifying `multiHybridSim` with `pkgMultiHybridSim`. -/
theorem multiHybridSim_eq_pkg {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S =
      pkgMultiHybridSim (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) S := by
  rfl

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the `m`-session
subroutine interface `SSP.sessionSpec m (protocolSpec n SubIn SubOut …)`. -/
@[expose] def absorbMultiHybrid {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (SSP.sessionSpec m
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)))
      Bool :=
  (routeCorrupt C (multiHybridWrap (ρ κ C))).link (Z κ z)

/-! ### Execution identities (via heterogeneous bridge) -/

/-- Running `composeFamily ρ π` with the dummy adversary is running `sessionRouter` against
`absorbMultiHybrid`. This is an equation of programs. -/
theorem exec_composeFamily_dummy {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    exec (composeFamily ρ π) (dummyAdversary n _ _) C Z κ z =
      (sessionRouter C fun j => π j κ C).run (absorbMultiHybrid C ρ Z κ z) := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, composeFamily, corruptRouter_comp, absorbMultiHybrid]

/-- Mapping over a multi-session party-interface program commutes with `liftMultiParty`. -/
theorem liftMultiParty_map {m n : ℕ} {SubIn SubOut NQ NR α β : Type} (f : α → β)
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    liftMultiParty (NQ := NQ) (NR := NR) (f <$> program) = f <$> liftMultiParty program :=
  OracleComp.interpret_map _ _ _

/-- Lifting a pure value through `liftMultiParty` yields the pure value. -/
theorem liftMultiParty_pure {m n : ℕ} {SubIn SubOut NQ NR α : Type} (a : α) :
    liftMultiParty (m := m) (n := n) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (pure a) = pure a :=
  OracleComp.interpret_pure _ a

/-- Lifting a bind through `liftMultiParty` distributes over the continuation. -/
theorem liftMultiParty_bind {m n : ℕ} {SubIn SubOut NQ NR α β : Type}
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α)
    (k : α → ProbOracleComp (multiPartySpec m n SubIn SubOut) β) :
    liftMultiParty (m := m) (n := n) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (program >>= k) = liftMultiParty program >>= fun a => liftMultiParty (k a) :=
  OracleComp.interpret_bind _ program k

/-- Lifting an embedded coin-sampling program through `liftMultiParty` leaves it unchanged. -/
theorem liftMultiParty_sample {m n : ℕ} {SubIn SubOut NQ NR α : Type} (p : ProbComp α) :
    liftMultiParty (m := m) (n := n) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  rw [liftMultiParty]
  erw [ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- A subroutine party call `(c.session, c.party)` with `c.input` passes through `liftMultiParty`
as a session-indexed party query. -/
theorem liftMultiParty_query {m n : ℕ} {SubIn SubOut NQ NR : Type}
    (c : SubSessionCall m n SubIn) :
    liftMultiParty (NQ := NQ) (NR := NR)
        (ProbOracleComp.query (spec := multiPartySpec m n SubIn SubOut) c) =
      ProbOracleComp.query
        (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
        (c.session, Sum.inl (c.party, c.input)) :=
  OracleComp.interpret_query _ _

/-- Private samples lifted through `liftMultiParty` marginalize out of closed evaluation. -/
theorem closeEval_runFrom_liftMultiParty_sample_bind {m n : ℕ}
    {SubIn SubOut NQ NR α β : Type}
    (M : Machine OracleSpec.empty (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)))
    (p : ProbComp α) (k : α → ProbOracleComp (multiPartySpec m n SubIn SubOut) β)
    (s : M.State) :
    Machine.closeEval (M.runFrom (liftMultiParty (NQ := NQ) (NR := NR)
        (ProbOracleComp.sample p >>= k)) s) =
      p.eval.bind fun a =>
        Machine.closeEval (M.runFrom (liftMultiParty (NQ := NQ) (NR := NR) (k a)) s) :=
  closeEval_runFrom_interpret_sumHandler_sample_bind M _ p k s

/-- Stepping a deterministic subroutine party query inside `sessionRouter` under `liftMultiParty`.
-/
theorem closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {m n : ℕ}
    {SubIn SubOut NQ NR α : Type} (C : Finset (Fin n))
    (σ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (c : SubSessionCall m n SubIn)
    (s : (sessionRouter C σ).State) (r : Option SubOut) (s' : (σ c.session).State)
    (cont : Option SubOut → ProbOracleComp (multiPartySpec m n SubIn SubOut) α)
    (hstep : Machine.closeEval
      (((corruptRouter C (σ c.session)).handle (.inl (c.party, c.input))).run (s c.session)) =
      PMF.pure (r, s')) :
    Machine.closeEval ((sessionRouter C σ).runFrom
        (liftMultiParty (ProbOracleComp.query c >>= cont)) s) =
      Machine.closeEval ((sessionRouter C σ).runFrom
        (liftMultiParty (cont r)) (Function.update s c.session s')) := by
  erw [liftMultiParty_bind, liftMultiParty_query]
  refine Machine.closeEval_runFrom_query_pure (sessionRouter C σ)
    (c.session, Sum.inl (c.party, c.input)) s r (Function.update s c.session s') _ ?_
  erw [SSP.parFin_handle, Machine.closeEval_map, hstep, PMF.pure_map]
  rfl

/-- Party-port activation of `multiHybridWrap M` lifts the underlying hybrid activation. -/
theorem multiHybridWrap_handle_inl {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (p : Fin n × In) (s : M.State) :
    ((multiHybridWrap (NQ := NQ) (NR := NR) M).handle (.inl p)).run s =
      liftMultiParty ((M.handle (.inl p)).run s) := rfl

/-- Outer network activation of `multiHybridWrap M` tags the reply with `Sum.inl`. -/
theorem multiHybridWrap_handle_inr_outer {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (s : M.State) :
    ((multiHybridWrap (NQ := NQ) (NR := NR) M).handle (.inr (.outer q))).run s =
      (fun p => (Sum.inl p.1, p.2)) <$> liftMultiParty ((M.handle (.inr q)).run s) := by
  change liftMultiParty ((Sum.inl <$> M.handle (.inr q)).run s) = _
  rw [StateT.run_map, liftMultiParty_map]

/-- Subroutine network activation of `multiHybridWrap M` forwards directly to session `j`. -/
theorem multiHybridWrap_handle_inr_sub {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (j : Fin m) (q : NQ) (s : M.State) :
    ((multiHybridWrap (NR := NR) M).handle (.inr (.sub j q))).run s =
      (fun a => (Sum.inr a, s)) <$>
        ProbOracleComp.query (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
          (j, Sum.inr q) := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift_map]

section Bridge

private theorem sessionToDepProg_liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    SSP.sessionToDepProg (liftMultiParty (NQ := NQ) (NR := NR) prog) =
      liftHetMultiParty (NQ := fun _ => NQ) (NR := fun _ => NR) prog := by
  dsimp only [SSP.sessionToDepProg, liftMultiParty, liftHetMultiParty]
  erw [OracleComp.interpret_interpret]
  congr 1 with (k | c) : 1
  · exact OracleComp.interpret_query _ _
  · exact OracleComp.interpret_query _ _

private theorem runFrom_multiHybridWrap_eq_pkg {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type}
    (C : Finset (Fin n)) (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) α)
    (s : (ρ κ C).State) :
    SSP.sessionToDepProg ((routeCorrupt C (multiHybridWrap (ρ κ C))).runFrom prog s) =
      (routeCorrupt C
        (pkgMultiHybridWrap (multiReplyPkg m SubOut NR).inj (ρ κ C))).runFrom prog s := by
  have hhom : IsMonadHom
      (ProbOracleComp (SSP.sessionSpec m
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))))
      (ProbOracleComp (hetSessionSpec n (fun _ => SubIn) (fun _ => SubOut)
        (fun _ => RoutedNetQ n SubIn NQ) (fun _ => RoutedNetR SubOut NR)))
      SSP.sessionToDepProg :=
    PFunctor.FreeM.isMonadHom_liftM _
  dsimp only [Machine.runFrom]
  erw [OracleComp.map_run_interpret hhom]
  suffices h : ∀ q (s' : (ρ κ C).State),
      SSP.sessionToDepProg (((routeCorrupt C (multiHybridWrap (ρ κ C))).handler q).run s') =
        ((routeCorrupt C
          (pkgMultiHybridWrap (multiReplyPkg m SubOut NR).inj (ρ κ C))).handler q).run s' from
    congrArg (fun fn => (OracleComp.interpret (m := StateT (ρ κ C).State _) fn prog).run s)
      (funext₂ h)
  intro q s'
  rcases q with k | p | ⟨i, x⟩ | outer | ⟨j, q⟩
  · simp only [Machine.handler, sumHandler]
    erw [StateT.run_lift, StateT.run_lift]
    simp only [bind_pure_comp, SSP.sessionToDepProg_map, SSP.sessionToDepProg_sample]
    rfl
  · by_cases hp : p.1 ∈ C <;>
      simp only [Machine.handler, sumHandler, routeCorrupt, hp, ↓reduceIte, multiHybridWrap,
        pkgMultiHybridWrap]
    · simp only [StateT.run_pure, SSP.sessionToDepProg_pure]
    · exact sessionToDepProg_liftMultiParty _
  · by_cases hi : i ∈ C <;>
      simp only [Machine.handler, sumHandler, routeCorrupt, routeNet, hi, ↓reduceIte,
        multiHybridWrap, pkgMultiHybridWrap]
    · simp only [StateT.run_map, SSP.sessionToDepProg_map]
      exact congrArg _ (sessionToDepProg_liftMultiParty _)
    · simp only [StateT.run_pure, SSP.sessionToDepProg_pure]
  · simp only [Machine.handler, sumHandler, routeCorrupt, routeNet, multiHybridWrap,
      pkgMultiHybridWrap, StateT.run_map, SSP.sessionToDepProg_map]
    exact congrArg _ (sessionToDepProg_liftMultiParty _)
  · simp only [Machine.handler, sumHandler, routeCorrupt, routeNet, multiHybridWrap,
      pkgMultiHybridWrap, multiReplyPkg, StateT.run_map, StateT.run_lift, bind_pure_comp,
      Functor.map_map, SSP.sessionToDepProg_map]
    rfl

private theorem sessionToDepProg_absorbMultiHybrid {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n)) (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    SSP.sessionToDepProg (absorbMultiHybrid C ρ Z κ z) =
      pkgAbsorbHetMultiHybrid (multiReplyPkg m SubOut NR) C ρ Z κ z := by
  simp only [absorbMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link]
  erw [SSP.sessionToDepProg_bind, SSP.sessionToDepProg_sample]
  refine congrArg (ProbOracleComp.sample (ρ κ C).init >>= ·) (funext fun s => ?_)
  rw [SSP.sessionToDepProg_map]
  exact congrArg (Prod.fst <$> ·) (runFrom_multiHybridWrap_eq_pkg C ρ κ (Z κ z) s)

private theorem runFrom_sessionRouter_liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (C : Finset (Fin n))
    (φ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α)
    (s : (sessionRouter C φ).State) :
    (sessionRouter C φ).runFrom (liftMultiParty prog) s =
      (hetSessionRouter C φ).runFrom (liftHetMultiParty prog) s := by
  dsimp only [liftMultiParty, liftHetMultiParty]
  rw [← bind_pure ((sessionRouter C φ).runFrom _ s),
    ← bind_pure ((hetSessionRouter C φ).runFrom _ s)]
  refine Machine.runFrom_interpret_intertwine (sessionRouter C φ) (hetSessionRouter C φ)
    (fun c => ProbOracleComp.query (c.session, Sum.inl (c.party, c.input)))
    (fun c => ProbOracleComp.query
      (spec := hetSessionSpec n (fun _ => SubIn) (fun _ => SubOut)
        (fun _ => RoutedNetQ n SubIn NQ) (fun _ => RoutedNetR SubOut NR))
      ⟨c.session, Sum.inl (c.party, c.input)⟩)
    (fun _ => True) (fun s₁ s₂ => ∀ j, s₁ j = s₂ j) prog
    (.of_forall (fun q => by cases q <;> trivial) _) s s (fun _ => rfl)
    pure pure (fun _ _ _ h => congrArg pure (Prod.ext rfl (funext h)))
    fun c s₁ s₂ k₁ k₂ _ hR hk => ?_
  rw [Machine.runFrom_query (sessionRouter C φ), Machine.runFrom_query (hetSessionRouter C φ)]
  erw [SSP.parFin_handle, SSP.parFinDep_handle, bind_map_left, bind_map_left, hR c.session]
  exact bind_congr fun (_, t) => hk _ _ _ fun i => by
    rcases eq_or_ne i c.session with rfl | hi
    · erw [Function.update_self, Function.update_self]
    · erw [Function.update_of_ne hi, Function.update_of_ne hi, hR i]

private theorem composeFamily_handle_eq_pkgCompose {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : Fin m → Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × In) ⊕ MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
    (s : ((composeFamily ρ φ) κ C).State) :
    (((composeFamily ρ φ) κ C).handle q).run s =
      (((pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ) κ C).handle q).run s := by
  rcases q with p | (outer | ⟨j, q⟩)
  · simp only [composeFamily, pkgComposeHetFamily, Machine.comp, multiHybridWrap,
      pkgMultiHybridWrap]
    exact congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (runFrom_sessionRouter_liftMultiParty C (fun j => φ j κ C) _ s.2)
  · simp only [composeFamily, pkgComposeHetFamily, Machine.comp, multiHybridWrap,
      pkgMultiHybridWrap]
    exact congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (runFrom_sessionRouter_liftMultiParty C (fun j => φ j κ C) _ s.2)
  · rfl

private theorem exec_composeFamily_eq_pkgCompose {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : Fin m → Protocol n SubIn SubOut NQ NR)
    (A : ExecAdversary n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily ρ φ) A C Z κ z).eval =
      (exec (pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ) A C Z κ z).eval := by
  let f : (execMachine (composeFamily ρ φ) A κ C).State →
      (execMachine (pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ) A κ C).State :=
    fun s => s
  have hcorrupt : ∀ q (s : (corruptRouter C (composeFamily ρ φ κ C)).State),
      ((corruptRouter C (pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ κ C)).handle q).run
          ((fun s => s) s) =
        Prod.map _root_.id (fun s => s) <$>
          ((corruptRouter C (composeFamily ρ φ κ C)).handle q).run s :=
    handle_corruptRouter_map_state C
      (pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ κ C) (composeFamily ρ φ κ C)
      (fun s => s) fun q s => by
        change ((pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ κ C).handle q).run s =
          Prod.map _root_.id (fun s => s) <$> ((composeFamily ρ φ κ C).handle q).run s
        erw [composeFamily_handle_eq_pkgCompose, Prod.map_id, id_map]
  refine SSP.eval_run_eq_of_represent
    (execMachine (composeFamily ρ φ) A κ C)
    (execMachine (pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ) A κ C)
    f ?_ (fun q ⟨sA, sP⟩ => ?_) (Z κ z)
  · have hf : f = id := funext fun ⟨_, _⟩ => rfl
    erw [hf, PMF.map_id]; rfl
  · have hstep := Machine.comp_handle_map_state
      (liftAdversary (A κ C))
      (corruptRouter C (pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ κ C))
      (corruptRouter C (composeFamily ρ φ κ C))
      (fun s => s) hcorrupt q ⟨sA, sP⟩
    have hf : f = fun x => (x.1, (fun s => s) x.2) := funext fun ⟨_, _⟩ => rfl
    dsimp only [execMachine]
    conv_rhs => erw [hf, hstep, Machine.closeProgram_map, ProbComp.eval_map]
    rfl

/-- Equates distinguishing advantage for `composeFamily` with packaged `pkgComposeHetFamily`. -/
theorem advantage_composeFamily_eq_pkgCompose {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (A₁ : ExecAdversary n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (A₂ : ExecAdversary n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (composeFamily ρ π) (composeFamily ρ φ) A₁ A₂ C Z κ z =
      advantage
        (pkgComposeHetFamily (multiReplyPkg m SubOut NR₁) ρ π)
        (pkgComposeHetFamily (multiReplyPkg m SubOut NR₂) ρ φ)
        A₁ A₂ C Z κ z := by
  simp only [advantage, Game.advantage, exec_composeFamily_eq_pkgCompose]

end Bridge

/-- Running `composeFamily ρ φ` with `multiHybridSim S` has the same output distribution as
running `m` parallel ideal-world executions `execMachine (φ j) (S j) κ C` against
`absorbMultiHybrid`. -/
theorem eval_exec_composeFamily_multiHybridSim {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily ρ φ) (multiHybridSim S) C Z κ z).eval =
      ((SSP.parFin fun j => execMachine (φ j) (S j) κ C).run
        (absorbMultiHybrid C ρ Z κ z)).eval := by
  rw [exec_composeFamily_eq_pkgCompose, multiHybridSim,
    eval_exec_pkgComposeHetFamily_pkgMultiHybridSim (multiReplyPkg m SubOut NR₁)
      (multiReplyPkg m SubOut NR₂),
    SSP.eval_run_parFin_eq_dep, sessionToDepProg_absorbMultiHybrid]

/-! ### Multi-session UC composition theorems -/

/-- Composing a `pρ`-bounded multi-session hybrid protocol with `pσ`-bounded session protocols
has polynomial call budget `(pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ`. -/
theorem composeFamily_polyBounded {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : Fin m → Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : ∀ j, (σ j).PolyBounded pσ) :
    (composeFamily ρ σ).PolyBounded
      ((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ) := fun κ C =>
  let hpkg := pkgComposeHetFamily_polyBounded (multiReplyPkg m SubOut NR) hρ hσ κ C
  ⟨hpkg.1, fun q s => by rw [composeFamily_handle_eq_pkgCompose]; exact hpkg.2 q s⟩

/-- Pointwise-at-`(κ, C)` call budget of `multiHybridSim S`. -/
theorem multiHybridSim_isBounded_at {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : ∀ j, (S j κ C).IsBounded qS) :
    ((multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) κ C).IsBounded
      (m * qS + 1) :=
  pkgMultiHybridSim_isBounded_at (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hS

/-- Parallel composition `multiHybridSim S` of `pS`-bounded simulators has polynomial call budget
`Polynomial.C m * pS + 1`. -/
theorem multiHybridSim_polyBounded {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pS : Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded pS) :
    (multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (Polynomial.C m * pS + 1) :=
  pkgMultiHybridSim_polyBounded (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hS

/-- Fixed-session composition step for `EmulatesDummyWithin`, this library's own call-bounded
dummy-adversary emulation relation, with an explicit parallel simulator `multiHybridSim` over a
fixed family of `m` sessions sharing party count, party input/output types, and one fixed network
interface per side (implementations and private state types may vary per session).
Adapts Theorem 22 and Section 6.3 of [Canetti2020] (JACM p. 28:58, p. 28:67; ePrint 2000/067,
pp. 61, 70) to static corruptions and a fixed `Fin m` session family; see the module docstring for
the relation to Canetti's PPT theorem. -/
theorem EmulatesDummyWithin.composeFamily {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) pD (ε j)) :
    EmulatesDummyWithin (composeFamily ρ π) (composeFamily ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => ∑ j : Fin m, ε j (sessionHopPoly m pZ pρ pπ pφ pD) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := EmulatesDummyWithin.pkgComposeHetFamily
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hρ hπ hφ h
  exact ⟨S_D, hSD, fun C Z pZ hZ κ z =>
    (advantage_composeFamily_eq_pkgCompose ρ π φ _ S_D C Z κ z).trans_le
      (hadv C Z pZ hZ κ z)⟩

/-- Fixed-session homogeneous composition step for `EmulatesDummyWithin`, this library's own
call-bounded dummy-adversary emulation relation, specializing `EmulatesDummyWithin.composeFamily`
to `m` instances of a single subroutine protocol `π` replaced by `φ`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem EmulatesDummyWithin.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (composeMulti ρ π) (composeMulti ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => m • ε (sessionHopPoly m pZ pρ pπ pφ pD) κ) := by
  simpa [composeMulti, Finset.sum_const, Finset.card_fin] using
    EmulatesDummyWithin.composeFamily hρ (fun _ => hπ) (fun _ => hφ) (fun _ => h)

/-- Fixed-session quantitative composition step for `EmulatesWithin`, this library's own
call-bounded emulation relation, yielding explicit simulator call overhead and distinguishing bound
`m • ε 1 (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ (g.comp (X + 1)))`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem EmulatesWithin.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (composeMulti ρ π) (composeMulti ρ φ)
      (compSimPoly (Polynomial.C m * g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ κ =>
        m • ε 1 (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ
          (g.comp (Polynomial.X + 1))) κ) :=
  (EmulatesDummyWithin.composeMulti hρ hπ hφ h.emulatesDummyWithin_comp).emulatesWithin

/-- Fixed-session composition step for `Emulates`, this library's own call-bounded emulation
relation, with an explicit parallel simulator and one fixed interface per side: protocol
implementations and private state types may vary per session `j : Fin m`, while party count `n`,
party input/output types, and each side's network message types are shared across sessions.
Adapts Theorem 22 and Section 6.3 of [Canetti2020] (JACM p. 28:58, p. 28:67; ePrint 2000/067,
pp. 61, 70) to static corruptions and a fixed `Fin m` session family; see the module docstring for
the relation to Canetti's PPT theorem. -/
theorem Emulates.composeFamily {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, Emulates (π j) (φ j)) :
    Emulates (composeFamily ρ π) (composeFamily ρ φ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hbound⟩ := Emulates.pkgComposeHetFamily
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂)
    hρ (pπ := fun _ => pπ) (pφ := fun _ => pφ) hπ hφ h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hadv⟩ := hbound pZ
  exact ⟨ν, hν, fun C Z hZ κ z =>
    (advantage_composeFamily_eq_pkgCompose ρ π φ A S C Z κ z).trans_le (hadv C Z hZ κ z)⟩

/-- Fixed-session homogeneous composition step for `Emulates`, this library's own call-bounded
emulation relation, specializing `Emulates.composeFamily` to `m` instances of `π` replaced by `φ`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem Emulates.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : Emulates π φ) :
    Emulates (composeMulti ρ π) (composeMulti ρ φ) :=
  Emulates.composeFamily hρ (fun _ => hπ) (fun _ => hφ) (fun _ => h)

/-- Fixed-session composition step for `Realizes`, this library's own call-bounded emulation
relation against an ideal functionality, replacing `m` instances of `F` in `composeMulti ρ` with
a protocol `π` that realizes `F`.
Adapts Corollary 23 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem Realizes.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (h : Realizes π F) :
    Emulates (composeMulti ρ π) (composeMulti ρ F.toProtocol) :=
  Emulates.composeMulti hρ hπ hF h

/-- Fixed-session transitive hybrid replacement step for `Realizes`, this library's own
call-bounded emulation relation against an ideal functionality: if `π` realizes `F` and
`composeMulti ρ F.toProtocol` realizes `G`, then `composeMulti ρ π` realizes `G`.
Adapts Corollary 24 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem Realizes.composeMulti_trans {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR GQ GR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (hπF : Realizes π F) (hρG : Realizes (UC.composeMulti ρ F.toProtocol) G) :
    Realizes (UC.composeMulti ρ π) G :=
  Emulates.trans (Realizes.composeMulti hρ hπ hF hπF) hρG

end Cslib.Crypto.Protocols.UC
