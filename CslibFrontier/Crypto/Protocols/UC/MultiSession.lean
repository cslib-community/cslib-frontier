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

This module specializes the packaged heterogeneous multi-session engine in
`CslibFrontier.Crypto.Protocols.UC.HetMultiSession` (`hetSessionRouter`, `liftHetMultiParty`,
`pkgMultiHybridWrap`, `pkgComposeHetFamily`, `pkgMultiHybridSim`, `pkgAbsorbHetMultiHybrid`,
`EmulatesDummyWithin.pkgComposeHetFamily`, `Emulates.pkgComposeHetFamily`,
`pkgComposeHetFamily_polyBounded`, `pkgMultiHybridSim_polyBounded`, via `multiReplyPkg` and the
dependent SSP hybrid bound `SSP.advantage_parFinDep_le_sum` [BrzuskaDFKK2018]) to constant
per-session interfaces (`SubIn`, `SubOut`, `NQ`, `NR`) with untagged composed replies
`NetR ⊕ RoutedNetR SubOut NR`, providing fixed-arity multi-session composition steps for this
library's call-bounded, static-corruption port-model emulation notions (`UC.EmulatesDummyWithin`,
`UC.EmulatesWithin`, `UC.Emulates`, `UC.Realizes`).

## Scope and relation to [Canetti2020]

These results adapt Theorem 22, Corollaries 23–24, and the heterogeneous-family extension of
Section 6.3 of [Canetti2020] (JACM pp. 28:58–28:67; ePrint 2000/067, rev. February 11, 2020,
pp. 61–70) to a **fixed number `m` of sessions chosen in advance; not dynamic session creation;
this is not the full Theorem 22** (remaining dynamic-spawning and PPT runtime gaps tracked under
#5293; see `CslibFrontier.Crypto.Protocols.UC.HetMultiSession` for the full comparison):

1. **Fixed `Fin m` sessions vs. dynamic `SID` spawning (#8665, #5293).** Unlike dynamic lazy
   `SID` creation (`CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession`, #8665) or recursive ITI
   spawning, `m : ℕ` is a fixed finite arity of depth-1 subroutine sessions.
2. **Constant per-session interface with untagged replies.** Protocol implementations and private
   states (`(π j κ C).State`, `(φ j κ C).State`) may vary with `j : Fin m`, while `n`, `SubIn`,
   `SubOut`, and each side's network types (`NQ₁`, `NR₁` and `NQ₂`, `NR₂`) are shared across
   sessions behind untagged replies `NetR ⊕ RoutedNetR SubOut NR` (session-varying interfaces live
   in `HetMultiSession`).
3. **Call-bounded statistical model, static corruptions `C`, and typed ports.** Budgets bound
   per-activation machine calls and total environment calls (leaving computation, state size, and
   message lengths unbounded; no implication to or from Canetti's PPT ITMs or §4.4), corruptions
   `C : Finset (Fin n)` are static and shared across `ρ` and all `m` sessions, and closed
   `SSP.parFinDep` encapsulation with typed `SubSessionCall` / `HetMultiNetQ.sub` ports enforces
   subroutine isolation statically. For `m ≥ 2`, polynomial budgets on `ρ`, `π`, and `φ` (`hρ`,
   `hπ`, `hφ`) are all needed because each hybrid hop simulates both real and ideal sessions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubSessionCall`: named record selecting a target subroutine session `j`
  and target party port `party`.
* `Cslib.Crypto.Protocols.UC.multiPartySpec`, `Cslib.Crypto.Protocols.UC.MultiHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.MultiHybridProtocol.PolyBounded`: multi-session hybrid protocols.
* `Cslib.Crypto.Protocols.UC.MultiNetQ`: composed network request port tagging outer vs.
  per-session subroutine traffic (paired with the sum reply type `NetR ⊕ RoutedNetR SubOut NR`).
* `Cslib.Crypto.Protocols.UC.sessionRouter`, `Cslib.Crypto.Protocols.UC.liftMultiParty`:
  `m` isolated static-corruption sessions via `hetSessionRouter` (`SSP.parFinDep`) and party-port
  lifting via `liftHetMultiParty`.
* `Cslib.Crypto.Protocols.UC.multiReplyPkg`, `Cslib.Crypto.Protocols.UC.multiHybridWrap`,
  `Cslib.Crypto.Protocols.UC.composeFamily`,
  `Cslib.Crypto.Protocols.UC.composeMulti`: constant-interface specialization of the packaged
  heterogeneous composition engine (`pkgMultiHybridWrap`, `pkgComposeHetFamily`).
* `Cslib.Crypto.Protocols.UC.multiHybridSim`:
  parallel composition of per-session dummy-adversary simulators (`pkgMultiHybridSim`).
* `Cslib.Crypto.Protocols.UC.absorbMultiHybrid`: absorbed multi-session environment
  (`pkgAbsorbHetMultiHybrid`).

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
  executions against `absorbMultiHybrid`, together with polynomial call budgets for `composeFamily`
  and `multiHybridSim`.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeFamily`,
  `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeMulti`: fixed-session composition steps for
  dummy-adversary emulation (directly specializing `EmulatesDummyWithin.pkgComposeHetFamily`).
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.composeMulti`: fixed-session quantitative composition
  step with explicit simulator call overhead and distinguishing bound.
* `Cslib.Crypto.Protocols.UC.Emulates.composeFamily`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeMulti`: fixed-session heterogeneous and homogeneous
  composition steps for `UC.Emulates` (directly specializing `Emulates.pkgComposeHetFamily`).
* `Cslib.Crypto.Protocols.UC.Realizes.composeMulti`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeMulti_trans`: fixed-session composition steps for
  `UC.Realizes`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1 (Theorem 22 p. 28:58; Corollaries 23–24 p. 28:59), Section 6.2 (hybrid proof,
  pp. 28:59–28:67), and Section 6.3 (heterogeneous families, p. 28:67); IACR ePrint 2000/067
  (rev. February 11, 2020), pp. 61–62, 65, 70.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFinDep` and
  `SSP.advantage_parFinDep_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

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
Each session `j : Fin m` owns its private state inside `SSP.parFinDep` and cannot inspect or mutate
any other session's state. -/
abbrev sessionRouter {m n : ℕ} {SubIn SubOut NQ NR : Type} (C : Finset (Fin n))
    (σ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)) :
    Machine OracleSpec.empty
      (hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut)
        (fun _ => RoutedNetQ n SubIn NQ) (fun _ => RoutedNetR SubOut NR)) :=
  hetSessionRouter C σ

/-- A program calling only the multi-session subroutine party port, lifted to call the `m`-session
interface `hetSessionSpec`. -/
abbrev liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    ProbOracleComp
      (hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut)
        (fun _ => NQ) (fun _ => NR)) α :=
  liftHetMultiParty (NQ := fun _ => NQ) (NR := fun _ => NR) program

/-- Reply packaging forgetting the session index when subroutine output and network reply types are
shared across all sessions. -/
@[expose] def multiReplyPkg (m : ℕ) (SubOut NR : Type) :
    MultiReplyPkg m (fun _ => SubOut) (fun _ => NR) (RoutedNetR SubOut NR) where
  inj _ r := r
  proj _ r := r
  proj_inj _ _ := rfl

/-- Wrap a multi-session hybrid protocol machine so its subroutine party calls target
`hetSessionSpec` and each subroutine session's network port is exposed under
`HetMultiNetQ.sub j` / `Sum.inr`. -/
abbrev multiHybridWrap {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine
      (hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut) (fun _ => NQ) (fun _ => NR))
      (protocolSpec n In Out (MultiNetQ m NetQ NQ) (NetR ⊕ NR)) :=
  pkgMultiHybridWrap (NQ := fun _ => NQ) (NR := fun _ => NR) (fun _ r => r) M

/-- Heterogeneous multi-session subroutine replacement: the hybrid protocol `ρ` with its `m`
subroutine sessions answered by the independent protocol family `σ : Fin m → Protocol …` behind
`sessionRouter C`, sharing the same parties and static corruption set `C`. -/
abbrev composeFamily {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : Fin m → Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ σ

/-- Homogeneous multi-session subroutine replacement: `ρ` calling `m` independent instances of the
same protocol `σ`. -/
abbrev composeMulti {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  composeFamily ρ (fun _ => σ)

/-! ### Multi-session simulator and absorbed hybrid -/

/-- The composed simulator for `composeFamily ρ π` against `composeFamily ρ φ`, running an
independent simulator `S j` for each subroutine session `j : Fin m`. -/
abbrev multiHybridSim {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    Adversary n
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  pkgMultiHybridSim (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) S

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the `m`-session
subroutine interface `hetSessionSpec`. -/
abbrev absorbMultiHybrid {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut)
        (fun _ => RoutedNetQ n SubIn NQ) (fun _ => RoutedNetR SubOut NR))
      Bool :=
  pkgAbsorbHetMultiHybrid (multiReplyPkg m SubOut NR) C ρ Z κ z

/-! ### Execution identities -/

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
    Machine.link_id, pkgComposeHetFamily, corruptRouter_comp, pkgAbsorbHetMultiHybrid]

/-- Mapping over a multi-session party-interface program commutes with `liftMultiParty`. -/
theorem liftMultiParty_map {m n : ℕ} {SubIn SubOut NQ NR α β : Type} (f : α → β)
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    liftMultiParty (NQ := NQ) (NR := NR) (f <$> program) = f <$> liftMultiParty program :=
  liftHetMultiParty_map f program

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
  liftHetMultiParty_bind program k

/-- Lifting an embedded coin-sampling program through `liftMultiParty` leaves it unchanged. -/
theorem liftMultiParty_sample {m n : ℕ} {SubIn SubOut NQ NR α : Type} (p : ProbComp α) :
    liftMultiParty (m := m) (n := n) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  rw [liftMultiParty, liftHetMultiParty]
  erw [ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- A subroutine party call `(c.session, c.party)` with `c.input` passes through `liftMultiParty`
as a session-indexed party query. -/
theorem liftMultiParty_query {m n : ℕ} {SubIn SubOut NQ NR : Type}
    (c : SubSessionCall m n SubIn) :
    liftMultiParty (NQ := NQ) (NR := NR)
        (ProbOracleComp.query (spec := multiPartySpec m n SubIn SubOut) c) =
      ProbOracleComp.query
        (spec := hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut)
          (fun _ => NQ) (fun _ => NR))
        ⟨c.session, Sum.inl (c.party, c.input)⟩ :=
  liftHetMultiParty_query_inr c

/-- Private samples lifted through `liftMultiParty` marginalize out of closed evaluation. -/
theorem closeEval_runFrom_liftMultiParty_sample_bind {m n : ℕ}
    {SubIn SubOut NQ NR α β : Type}
    (M : Machine OracleSpec.empty
      (hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut) (fun _ => NQ) (fun _ => NR)))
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
    ⟨c.session, Sum.inl (c.party, c.input)⟩ s r (Function.update s c.session s') _ ?_
  erw [SSP.parFinDep_handle, Machine.closeEval_map, hstep, PMF.pure_map]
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
        ProbOracleComp.query
          (spec := hetSessionSpec (m := m) n (fun _ => SubIn) (fun _ => SubOut)
            (fun _ => NQ) (fun _ => NR))
          ⟨j, Sum.inr q⟩ := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift_map]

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
      ((SSP.parFinDep fun j => execMachine (φ j) (S j) κ C).run
        (absorbMultiHybrid C ρ Z κ z)).eval :=
  eval_exec_pkgComposeHetFamily_pkgMultiHybridSim
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) ρ φ S C Z κ z

/-! ### Multi-session UC composition theorems -/

/-- Composing a `pρ`-bounded multi-session hybrid protocol with `pσ`-bounded session protocols
has polynomial call budget `(pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ`. -/
theorem composeFamily_polyBounded {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : Fin m → Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : ∀ j, (σ j).PolyBounded pσ) :
    (composeFamily ρ σ).PolyBounded
      ((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ) :=
  pkgComposeHetFamily_polyBounded (multiReplyPkg m SubOut NR) hρ hσ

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
      (fun pZ κ => ∑ j : Fin m, ε j (sessionHopPoly m pZ pρ pπ pφ pD) κ) :=
  EmulatesDummyWithin.pkgComposeHetFamily
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hρ hπ hφ h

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
    Emulates (composeFamily ρ π) (composeFamily ρ φ) :=
  Emulates.pkgComposeHetFamily
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂)
    hρ (pπ := fun _ => pπ) (pφ := fun _ => pφ) hπ hφ h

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
