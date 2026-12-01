/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Dynamic-SID multi-session universal composition

This module extends the fixed-arity `Fin m` multi-session composition of
`CslibFrontier.Crypto.Protocols.UC.MultiSession` to an arbitrary `[DecidableEq SID]` type of
session identifiers with **lazy first-touch session creation**, bounded dynamically by the caller's
polynomial query budget.

## Scope and relation to [Canetti2020]

These results adapt Theorem 22 and Corollaries 23–24 of [Canetti2020] (JACM pp. 28:58–28:59; ePrint
2000/067, rev. February 11, 2020, pp. 61–62) to dynamically chosen session identifiers `sid : SID`
with depth-1 subroutine sessions in this library's call-bounded statistical UC model (**not the full
PPT ITM Theorem 22; `#6043` remains open**). Specifically:

1. **Dynamic first-touch `SID` creation vs. recursive ITI spawning.** Calling protocols and
   environments may query arbitrary `sid : SID` (including when `SID` is infinite, e.g., `ℕ` or
   `List Bool`); `SSP.parFinLazy` and `dynHybridSim` initialize each session's state lazily on its
   first access (matching the single-functionality lazy pattern of `IdealFunctionality.multiSession`
   in `CslibFrontier.Crypto.Protocols.UC.JointState`), and
   `SSP.mem_support_parFinLazy_touched_card_le` / `SSP.touchedSessions_transcript_card_le` (in
   `CslibFrontier.Crypto.Protocols.SSP.ParFinLazy`) prove that on every supported path of a
   `b`-bounded execution at most `b` distinct `SID`s are initialized or queried. Subroutines do not
   recursively spawn nested dynamic sub-sessions (depth-1 call tree).
2. **Homogeneous subroutine protocol `σ`.** Every dynamic session instantiates the same subroutine
   protocol `σ` (or `F.toProtocol`), whereas fixed-arity heterogeneous families are treated in
   `CslibFrontier.Crypto.Protocols.UC.MultiSession`.
3. **Call-bounded statistical model vs. PPT ITMs and §4.4.** `DynHybridProtocol.PolyBounded`,
   `Protocol.PolyBounded`, `Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle
   calls and private samples per activation, leaving local computation, state size, and message
   length unbounded; corruptions `C : Finset (Fin n)` are static and shared across the calling
   protocol and all dynamic sessions; interfaces are pull-based. No implication to or from
   Canetti's PPT or §4.4 notions is claimed.

## Proof strategy

Given a `b`-query-bounded program over `SSP.dynSessionSpec SID E`, `SSP.allocMachine` assigns each
newly touched `sid : SID` to the next slot in `Fin (b + 1)` on first access
(`SSP.eval_run_parFinLazy_eq_parFin_alloc`), using `SSP.run_parFinLazy_eq_parFin` from
`CslibFrontier.Crypto.Protocols.SSP.ParFinLazy` to pass from lazy first-touch initialization to
eager `SSP.parFin` over `Fin (b + 1)`, and then invoking `SSP.advantage_parFin_le_sum` from
`CslibFrontier.Crypto.Protocols.SSP.Hybrid` / `MultiSession`.
Because `dynHybridSim` itself initializes simulator states lazily on first touch with per-activation
budget `2 * pD + 1`, a single simulator serves every environment budget `pZ` uniformly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DynSessionCall`: named record selecting a dynamic subroutine session
  `sid : SID` and target party port `party`.
* `Cslib.Crypto.Protocols.UC.dynPartySpec`, `Cslib.Crypto.Protocols.UC.DynHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.DynHybridProtocol.PolyBounded`: dynamic-SID hybrid protocol interfaces.
* `Cslib.Crypto.Protocols.UC.DynNetQ`: composed network request port tagging outer vs. per-session
  subroutine traffic.
* `Cslib.Crypto.Protocols.UC.dynSessionRouter`: lazy first-touch parallel router over
  `[DecidableEq SID]` via `SSP.parFinLazy`.
* `Cslib.Crypto.Protocols.UC.dynHybridWrap`, `Cslib.Crypto.Protocols.UC.composeDyn`: dynamic-SID
  subroutine replacement.
* `Cslib.Crypto.Protocols.UC.dynHybridSim`: lazy parallel simulator creating session states on
  first touch.
* `Cslib.Crypto.Protocols.UC.absorbDynHybrid`, `Cslib.Crypto.Protocols.UC.dynSessionHopEnv`:
  absorbed dynamic-SID environment and single-hop hybrid distinguisher.
* `Cslib.Crypto.Protocols.UC.dynSessionHopPoly`: explicit polynomial budget bound for single-hop
  environments.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_dynHybridWrap`,
  `Cslib.Crypto.Protocols.UC.absorbDynHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.composeDyn_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dynHybridSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dynSessionHopEnv_polyBounded`: call-budget preservation independent of
  any pre-chosen session count.
* `Cslib.Crypto.Protocols.UC.exec_composeDyn_dummy`: running `composeDyn ρ π` with the dummy
  adversary equals running `dynSessionRouter` against `absorbDynHybrid`.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeDyn_dynHybridSim_eq_parFin`: running `composeDyn ρ φ`
  with `dynHybridSim S` agrees in distribution with eager `SSP.parFin` over `Fin (b + 1)` via
  `SSP.allocMachine`.
* `Cslib.Crypto.Protocols.UC.advantage_composeDyn_le_sum`: telescoping hybrid bound reducing the
  dynamic-SID distinguishing advantage to a sum over `Fin (b + 1)` of single-session advantages
  against `dynSessionHopEnv`.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeDyn`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeDyn_trans`: concrete and asymptotic dynamic-SID
  universal composition.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1 (Theorem 22 p. 28:58; Corollaries 23–24 p. 28:59); IACR ePrint 2000/067 (rev.
  February 11, 2020), pp. 61–62.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin`, `SSP.advantage_parFin_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Dynamic-SID hybrid protocols, routers, simulator, and budgets -/

section Protocols

/-- A subroutine party-port call from a dynamic-SID hybrid protocol, targeting party port `party`
of dynamically chosen session `sid : SID`. -/
structure DynSessionCall (SID : Type) (n : ℕ) (SubIn : Type) : Type where
  /-- Target subroutine session identifier. -/
  sid : SID
  /-- Target party port index (`0 ≤ party < n`) in that subroutine session. -/
  party : Fin n
  /-- Input (or poll token) delivered to `(sid, party)`. -/
  input : SubIn
  deriving DecidableEq

/-- The party-port interface of dynamic-SID subroutine sessions of `n` parties: each
`DynSessionCall` receives an optional output of the subroutine. -/
@[expose] def dynPartySpec (SID : Type) (n : ℕ) (SubIn SubOut : Type) :
    DynSessionCall SID n SubIn → Type :=
  fun _ => Option SubOut

/-- An `n`-party protocol in the dynamic-SID hybrid model calling depth-1 subroutine sessions
indexed by `SID`. -/
abbrev DynHybridProtocol (SID : Type) (n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) : Type 1 :=
  ℕ → Finset (Fin n) → Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR)

/-- Every activation of the dynamic-SID hybrid protocol at security parameter `κ` makes at most
`p.eval κ` calls, counting private samples and subroutine calls. -/
@[expose] def DynHybridProtocol.PolyBounded {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (ρ κ C).IsBounded (p.eval κ)

/-- Network-side query to a dynamic-SID composed protocol: either a query to the outer calling
protocol `ρ`'s own network port, or a query to dynamic subroutine session `sid`'s routed network
port. -/
inductive DynNetQ (SID NetQ SubRoutedQ : Type) : Type
  /-- A query directed to the outer calling protocol `ρ`'s own network port. -/
  | outer (query : NetQ)
  /-- A query directed to dynamic subroutine session `sid`'s routed network port. -/
  | sub (sid : SID) (query : SubRoutedQ)
  deriving DecidableEq

/-- Lazy first-touch parallel router for dynamic-SID subroutine sessions of `σ` sharing the static
corruption set `C`. Each session `sid : SID` is initialized on first access inside
`SSP.parFinLazy`. -/
@[expose] def dynSessionRouter {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut NQ NR : Type} (C : Finset (Fin n)) (σ : Machine OracleSpec.empty
      (protocolSpec n SubIn SubOut NQ NR)) :
    Machine OracleSpec.empty
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
        (RoutedNetR SubOut NR))) :=
  SSP.parFinLazy fun _ => corruptRouter C σ

/-- Lift a program calling only `dynPartySpec` to call
`SSP.dynSessionSpec SID (protocolSpec ...)`. -/
@[expose] def liftDynParty {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    ProbOracleComp (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)))
        (Sum.inl k))
      fun c => ProbOracleComp.query
        (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
        (c.sid, Sum.inl (c.party, c.input)))
    program

/-- Wrap a dynamic-SID hybrid protocol machine so its subroutine party calls target
`SSP.dynSessionSpec SID` and each session's network port is exposed under `DynNetQ.sub sid`. -/
@[expose] def dynHybridWrap {SID : Type} {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
      (protocolSpec n In Out (DynNetQ SID NetQ NQ) (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => liftDynParty ((M.handle (.inl p)).run s)
    | .inr (.outer q) => fun s => liftDynParty ((Sum.inl <$> M.handle (.inr q)).run s)
    | .inr (.sub sid q) => StateT.lift (Sum.inr <$>
        ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
          (sid, Sum.inr q))

/-- Dynamic-SID homogeneous subroutine replacement: `ρ` calling lazily initialized independent
instances of `σ` indexed by `SID`. -/
@[expose] def composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  fun κ C => (dynHybridWrap (ρ κ C)).comp (dynSessionRouter C (σ κ C))

/-- Lift a single-session network program at session `sid` into the composed network interface. -/
private def liftDynSubNet {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type} (sid : SID)
    (program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    ProbOracleComp
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (netSpec
          (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))))
        (Sum.inl k))
      fun q => subReply <$> ProbOracleComp.query
        (spec := netSpec
          (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
        (.inr (.sub sid q)))
    program

/-- Lazy parallel machine combining dynamic-SID copies of a single-session simulator `S` on the
composed network interface, initializing session `sid`'s simulator state on first network query
`.inr (.sub sid q)`. -/
def dynHybridSimMachine {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    Machine
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)))
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := SID → Option S.State
  init := pure fun _ => none
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inl p))
    | .inr (.outer q) => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inr (.outer q)))
    | .inr (.sub sid q) => fun s => do
        let st ← match s sid with
          | some st => pure st
          | none => ProbOracleComp.sample S.init
        liftDynSubNet sid ((fun x => (Sum.inr (Sum.inr x.1), Function.update s sid (some x.2))) <$>
          (S.handle q).run st)

/-- Lazy parallel simulator for `composeDyn ρ π` against `composeDyn ρ φ`, creating an independent
instance of `S` on first network touch of each `sid : SID`. Because session states are created
lazily, one fixed simulator serves environments of every polynomial call budget. -/
@[expose] def dynHybridSim {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    Adversary n
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  fun κ C => dynHybridSimMachine (S κ C)

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the dynamic-SID
subroutine interface `SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut ...)`. -/
@[expose] def absorbDynHybrid {SID : Type} {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (SSP.dynSessionSpec SID
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)))
      Bool :=
  (routeCorrupt C (dynHybridWrap (ρ κ C))).link (Z κ z)

/-- Single-hop reduction environment for dynamic-SID composition at `(κ, z)` with `b + 1` allocated
slots and hop index `j₀ : Fin (b + 1)`: at `(κ, z)` it runs `absorbDynHybrid C ρ Z κ z` reindexed
through `SSP.allocMachine SID b _` against `SSP.hybridDistinguisher` (ideal simulated sessions
below `j₀`, external challenge at `j₀`, real sessions above `j₀`), and outputs `pure false`
elsewhere. -/
@[expose] def dynSessionHopEnv {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) (b : ℕ) (j₀ : Fin (b + 1)) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) :=
  fun κ' z' =>
    if κ' = κ ∧ z' = z then
      SSP.hybridDistinguisher
        (fun _ => corruptRouter C (π κ C))
        (fun _ => execMachine φ S κ C)
        ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))
        j₀
    else
      pure false

/-- Polynomial query budget of each single-hop hybrid distinguisher `dynSessionHopEnv` when at most
`absorbPoly pZ pρ + 1` dynamic slots are needed. -/
@[expose] noncomputable def dynSessionHopPoly (pZ pρ pπ pφ pD : Polynomial ℕ) : Polynomial ℕ :=
  absorbPoly (absorbPoly pZ pρ) ((absorbPoly pZ pρ + 1) * sessionUnitPoly pπ pφ pD)

private theorem isQueryBounded_liftDynParty {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type}
    {program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α} {t : ℕ}
    (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded (liftDynParty (NQ := NQ) (NR := NR) program) t := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  cases q <;> exact OracleComp.IsCostBounded.query _

private theorem isQueryBounded_lift_map_query {ιE : Type} {E : ιE → Type} {σ α : Type}
    (q : ιE) (f : E q → α) (s : σ) :
    OracleComp.IsQueryBounded
      ((StateT.lift (f <$> ProbOracleComp.query (spec := E) q)).run s) 1 := by
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem isQueryBounded_liftDynSubNet {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type} (sid : SID)
    {program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α}
    {t : ℕ} (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded
      (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid program) t := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  cases q with
  | inl k => exact OracleComp.IsCostBounded.query (Sum.inl k)
  | inr q' =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Wrapping a `t`-bounded dynamic-SID hybrid machine yields a `(t + 1)`-bounded machine. -/
theorem isBounded_dynHybridWrap {SID : Type} {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {t : ℕ} (h : M.IsBounded t) :
    (dynHybridWrap (NQ := NQ) (NR := NR) M).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | outer | ⟨sid, q⟩
  · exact (isQueryBounded_liftDynParty (h.2 (.inl p) s)).mono (Nat.le_succ t)
  · dsimp only [dynHybridWrap] at s ⊢
    change OracleComp.IsQueryBounded
      (liftDynParty ((Sum.inl <$> M.handle (.inr outer)).run s)) (t + 1)
    rw [liftDynParty, StateT.run_map]
    erw [OracleComp.interpret_map]
    rw [← liftDynParty]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_liftDynParty (h.2 (.inr outer) s))).mono (Nat.le_succ t)
  · exact (isQueryBounded_lift_map_query (E := SSP.dynSessionSpec SID
      (protocolSpec n SubIn SubOut NQ NR)) (sid, Sum.inr q) Sum.inr s).mono (Nat.le_add_left 1 t)

/-- Absorbing a `pρ`-bounded dynamic-SID hybrid protocol into a `pZ`-bounded environment gives
query bound `(absorbPoly pZ pρ).eval κ`. -/
theorem absorbDynHybrid_polyBounded {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    ∀ κ z, (absorbDynHybrid C ρ Z κ z).IsQueryBounded ((absorbPoly pZ pρ).eval κ) := by
  intro κ z
  have hM : (routeCorrupt C
      (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR)
        (ρ κ C))).IsBounded (pρ.eval κ + 1) :=
    isBounded_routeCorrupt C (isBounded_dynHybridWrap (hρ κ C))
  refine (Machine.isQueryBounded_link hM (hZ κ z)).mono (le_of_eq ?_)
  simp [absorbPoly, Polynomial.eval_ofNat]

/-- Composing a `pρ`-bounded dynamic-SID hybrid protocol with a `pσ`-bounded protocol yields a
`((pρ + 1) * (2 * pσ + 1) + 2 * pσ)`-bounded composed protocol, independent of the number of
sessions touched. -/
theorem composeDyn_polyBounded {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {σ : Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : σ.PolyBounded pσ) :
    (composeDyn ρ σ).PolyBounded ((pρ + 1) * (2 * pσ + 1) + 2 * pσ) := by
  intro κ C
  have hwrap :
      (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR)
        (ρ κ C)).IsBounded (pρ.eval κ + 1) :=
    isBounded_dynHybridWrap (hρ κ C)
  have hrouter : (dynSessionRouter (SID := SID) C (σ κ C)).IsBounded (2 * pσ.eval κ) :=
    SSP.isBounded_parFinLazy fun _ => isBounded_routeCorrupt C (hσ κ C)
  refine (hwrap.comp hrouter).mono (le_of_eq ?_)
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]

/-- The lazy dynamic-SID simulator `dynHybridSim S` for a `pS`-bounded simulator `S` has polynomial
call budget `2 * pS + 1`, independent of any session count. -/
theorem dynHybridSim_polyBounded {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) :
    (dynHybridSim (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (2 * pS + 1) := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | outer | ⟨sid, q⟩
  · exact (isQueryBounded_lift_map_query (E := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inl p) outerReply s).mono
      (by simp [Polynomial.eval_add, Polynomial.eval_one])
  · exact (isQueryBounded_lift_map_query (E := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inr (.outer outer)) outerReply s).mono
      (by simp [Polynomial.eval_add, Polynomial.eval_one])
  · have hsub : ∀ st : (S κ C).State, OracleComp.IsQueryBounded
        (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid
          ((fun (x : RoutedNetR SubOut NR₁ × (S κ C).State) =>
              ((Sum.inr (Sum.inr x.1) :
                RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)),
               Function.update s sid (some x.2))) <$>
            ((S κ C).handle q).run st)) (pS.eval κ) := fun st => by
      rw [liftDynSubNet, OracleComp.interpret_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_liftDynSubNet sid ((hS κ C).2 q st))
    dsimp only [dynHybridSim, dynHybridSimMachine, StateT.run] at s ⊢
    cases s sid with
    | none =>
      refine ((Machine.isQueryBounded_sample (hS κ C).1).bind hsub).mono ?_
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
      omega
    | some st =>
      simp only [pure_bind]
      refine (hsub st).mono ?_
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
      omega

/-- Each single-hop hybrid reduction environment
`dynSessionHopEnv C ρ π φ S Z κ z ((absorbPoly pZ pρ).eval κ) j₀` has polynomial call budget
`dynSessionHopPoly pZ pρ pπ pφ pD`. -/
theorem dynSessionHopEnv_polyBounded {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {pρ pπ pφ pD pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (hS : S.PolyBounded pD) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) (j₀ : Fin ((absorbPoly pZ pρ).eval κ + 1)) :
    (dynSessionHopEnv C ρ π φ S Z κ z ((absorbPoly pZ pρ).eval κ) j₀).PolyBounded
      (dynSessionHopPoly pZ pρ pπ pφ pD) := by
  intro κ' z'
  dsimp only [dynSessionHopEnv]
  by_cases hcond : κ' = κ ∧ z' = z
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [↓reduceIte, and_self]
    let b := (absorbPoly pZ pρ).eval κ'
    have hreal : ∀ _ : Fin (b + 1),
        (corruptRouter C (π κ' C)).IsBounded ((sessionUnitPoly pπ pφ pD).eval κ') := fun _ =>
      (isBounded_routeCorrupt C (hπ κ' C)).mono (by simp [sessionUnitPoly])
    have hideal : ∀ _ : Fin (b + 1),
        (execMachine φ S κ' C).IsBounded ((sessionUnitPoly pπ pφ pD).eval κ') := fun _ => by
      have hcomp := (Machine.isBounded_liftRight (partySpec n SubIn SubOut) (hS κ' C)).comp
        (isBounded_routeCorrupt C (hφ κ' C))
      refine hcomp.mono ?_
      simp [sessionUnitPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    have habs :
        OracleComp.IsQueryBounded
          ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ' z')) b :=
      SSP.isQueryBounded_link_allocMachine b _ (absorbDynHybrid_polyBounded C hρ hZ κ' z')
    have hdist := SSP.isQueryBounded_hybridDistinguisher
      (fun _ : Fin (b + 1) => corruptRouter C (π κ' C))
      (fun _ : Fin (b + 1) => execMachine φ S κ' C)
      j₀ hreal hideal habs
    refine hdist.mono (le_of_eq ?_)
    simp only [dynSessionHopPoly, absorbPoly, b, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_ofNat]
  · simp only [hcond, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false _

end Protocols

/-! ### Execution identities and reduction to `SSP.parFin` -/

section ExecutionBridge

private def liftDynSessionNet {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type} (sid : SID)
    (program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    ProbOracleComp
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
        (RoutedNetR SubOut NR))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut
          (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))))
        (Sum.inl k))
      fun q => ProbOracleComp.query
        (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
          (RoutedNetR SubOut NR)))
        (sid, Sum.inr q))
    program

private def dynParLiftAdversary {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    Machine
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂)
        (RoutedNetR SubOut NR₂)))
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁)
        (RoutedNetR SubOut NR₁))) where
  State := SID → Option S.State
  init := pure fun _ => none
  handle
    | (sid, .inl p) => StateT.lift (ProbOracleComp.query
        (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂)
          (RoutedNetR SubOut NR₂)))
        (sid, Sum.inl p))
    | (sid, .inr q) => fun s => do
        let st ← match s sid with
          | some st => pure st
          | none => ProbOracleComp.sample S.init
        liftDynSessionNet sid ((fun x => (x.1, Function.update s sid (some x.2))) <$>
          (S.handle q).run st)

/-- Running `composeDyn ρ π` with the dummy adversary is running `dynSessionRouter` against
`absorbDynHybrid`. -/
theorem exec_composeDyn_dummy {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    exec (composeDyn ρ π) (dummyAdversary n _ _) C Z κ z =
      (dynSessionRouter (SID := SID) C (π κ C)).run (absorbDynHybrid C ρ Z κ z) := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, composeDyn, corruptRouter_comp, absorbDynHybrid]

private theorem runFrom_dynParLiftAdversary_liftDynParty {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ α : Type}
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α)
    (s : (dynParLiftAdversary (SID := SID) S).State) :
    (dynParLiftAdversary S).runFrom (liftDynParty program) s =
      (fun a => (a, s)) <$> liftDynParty program := by
  refine Machine.runFrom_interpret_of_forward (dynParLiftAdversary S) _ _ (fun q s => ?_) program s
  cases q with
  | inl k => exact runFrom_query_sample _ k s
  | inr c =>
    change (dynParLiftAdversary S).runFrom
      (ProbOracleComp.query (c.sid, Sum.inl (c.party, c.input))) s = _
    rw [Machine.runFrom_query]
    change (StateT.lift (ProbOracleComp.query _)).run s = _
    rw [StateT.run_lift, bind_pure_comp]
    rfl

private theorem runFrom_routeCorrupt_liftNet_liftDynSubNet {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type} (C : Finset (Fin n))
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (sid : SID)
    (program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α)
    (s : M.State) :
    (routeCorrupt C
        (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR) M)).runFrom
        (liftNet (liftDynSubNet sid program)) s =
      (fun a => (a, s)) <$> liftDynSessionNet sid program := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram, liftDynSubNet, OracleComp.interpret_interpret, liftDynSessionNet]
  refine Machine.runFrom_interpret_of_forward (routeCorrupt C (dynHybridWrap M)) _ _
    (fun q s => ?_) program s
  cases q with
  | inl k =>
    simp only [OracleComp.interpret_query]
    exact runFrom_query_sample _ k s
  | inr q =>
    simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query, Machine.runFrom_map,
      Machine.runFrom_query]
    change Prod.map subReply _root_.id <$> ((Sum.inr <$> StateT.lift (Sum.inr <$>
      ProbOracleComp.query (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut
        (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))) (sid, Sum.inr q))).run s) = _
    rw [StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map, Functor.map_map,
      Functor.map_map]
    rfl

private theorem runFrom_lift_outerReply {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NR₁ NQ₂ NR₂ σ : Type}
    (C : Finset (Fin n))
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (q : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
    (sS : σ) (sρ : M.State) :
    Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (dynHybridWrap
        (NQ := RoutedNetQ n SubIn NQ₂) (NR := RoutedNetR SubOut NR₂) M)).runFrom
        (Machine.liftRightProgram (partySpec n In Out)
          ((StateT.lift ((outerReply (NR₁ := NR₁) (NR₂ := NR₂)) <$>
            ProbOracleComp.query (spec := netSpec
              (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
              (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) q)).run sS)) sρ =
      (fun x => (outerReply x.1, sS, x.2)) <$>
        ((routeCorrupt C (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ₂)
          (NR := RoutedNetR SubOut NR₂) M)).handle (.inr q)).run sρ := by
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map, Machine.liftRightProgram_map,
    Machine.liftRightProgram_query]
  erw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
  rfl

private theorem dyn_handle_swap {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
    (sρ : M.State) (sS : SID → Option S.State) :
    Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (dynHybridWrap
        (NQ := RoutedNetQ n SubIn NQ₂) (NR := RoutedNetR SubOut NR₂) M)).runFrom
        (((liftAdversary (n := n) (In := In) (Out := Out)
          (dynHybridSimMachine (SID := SID) S)).handle q).run sS) sρ =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (dynParLiftAdversary S).runFrom
          (((routeCorrupt C (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ₁)
            (NR := RoutedNetR SubOut NR₁) M)).handle q).run sρ) sS) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | ⟨sid, q⟩
  · erw [liftAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
      routeCorrupt_handle_inl, routeCorrupt_handle_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · rfl
    · change _ = Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (dynParLiftAdversary S).runFrom (liftDynParty ((M.handle (.inl (i, x))).run sρ)) sS)
      erw [runFrom_dynParLiftAdversary_liftDynParty]
      repeat erw [Functor.map_map]
      rfl
  · erw [liftAdversary_handle_inr, runFrom_lift_outerReply, routeCorrupt_handle_inr_inl,
      routeCorrupt_handle_inr_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · change _ = Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (dynParLiftAdversary S).runFrom
          ((fun p => (Sum.inl p.1, p.2)) <$> liftDynParty ((M.handle (.inl (i, x))).run sρ)) sS)
      erw [Machine.runFrom_map, runFrom_dynParLiftAdversary_liftDynParty]
      repeat erw [Functor.map_map]
      rfl
    · rfl
  · erw [liftAdversary_handle_inr, runFrom_lift_outerReply, routeCorrupt_handle_inr_inr,
      routeCorrupt_handle_inr_inr]
    have hwrap : ∀ {NQ' NR'} (q' : NetQ) (s : M.State),
        ((dynHybridWrap (NQ := NQ') (NR := NR') M).handle (.inr (.outer q'))).run s =
          (fun p => (Sum.inl p.1, p.2)) <$> liftDynParty ((M.handle (.inr q')).run s) :=
      fun _ s => by
        change liftDynParty ((Sum.inl <$> M.handle (.inr _)).run s) = _
        rw [StateT.run_map]; exact OracleComp.interpret_map _ _ _
    erw [hwrap, hwrap]
    repeat erw [Functor.map_map]
    erw [Machine.runFrom_map, runFrom_dynParLiftAdversary_liftDynParty]
    repeat erw [Functor.map_map]
    rfl
  · have hrun : ∀ st : S.State,
        Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (dynHybridWrap M)).runFrom
            (Machine.liftRightProgram (partySpec n In Out) (liftDynSubNet sid
              ((fun x => ((Sum.inr (Sum.inr x.1) :
                RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)),
                Function.update sS sid (some x.2))) <$>
                (S.handle q).run st))) sρ =
          Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
            (Prod.map (fun a => ((Sum.inr (Sum.inr a) :
              RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)), sρ)) _root_.id <$>
              liftDynSessionNet sid
                ((fun x => (x.1, Function.update sS sid (some x.2))) <$> (S.handle q).run st))) :=
      fun st => by
        rw [liftDynSubNet, OracleComp.interpret_map, ← liftDynSubNet, Machine.liftRightProgram_map,
          liftDynSessionNet, OracleComp.interpret_map, ← liftDynSessionNet]
        erw [Machine.runFrom_map, runFrom_routeCorrupt_liftNet_liftDynSubNet]
        repeat erw [Functor.map_map]
        rfl
    have hR : ((routeCorrupt C (dynHybridWrap M)).handle (.inr (.inr (.sub sid q)))).run sρ =
        (fun a => ((Sum.inr (Sum.inr a) :
          RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)), sρ)) <$>
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID
            (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
            (sid, Sum.inr q) := by
      erw [routeCorrupt_handle_inr_inr]
      change (fun p => (Sum.inr p.1, p.2)) <$> ((StateT.lift (Sum.inr <$>
        ProbOracleComp.query (sid, Sum.inr q))).run sρ) = _
      rw [StateT.run_lift, bind_pure_comp, Functor.map_map, Functor.map_map]
    erw [hR, Machine.runFrom_map, Machine.runFrom_query]
    change Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (dynHybridWrap M)).runFrom
        (Machine.liftRightProgram (partySpec n In Out)
          (((dynHybridSimMachine S).handle (.inr (.sub sid q))).run sS)) sρ =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (Prod.map (fun a => ((Sum.inr (Sum.inr a) :
          RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)), sρ)) _root_.id <$>
          (((dynParLiftAdversary S).handle (sid, Sum.inr q)).run sS)))
    dsimp only [dynHybridSimMachine, dynParLiftAdversary, StateT.run]
    cases sS sid with
    | none =>
      simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample, map_bind]
      erw [Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [bind_map_left, map_bind]
      exact bind_congr hrun
    | some st =>
      simp only [pure_bind]
      exact hrun st

private theorem eval_exec_composeDyn_dynHybridSim_swapped {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeDyn ρ φ) (dynHybridSim S) C Z κ z).eval =
      (((dynParLiftAdversary (SID := SID) (S κ C)).comp (dynSessionRouter C (φ κ C))).run
        (absorbDynHybrid C ρ Z κ z)).eval := by
  simp only [exec, execMachine, composeDyn, corruptRouter_comp, dynHybridSim, absorbDynHybrid,
    Machine.run_comp, ← Machine.link_comp]
  refine eval_run_link_swap
    (liftAdversary (n := n) (In := In) (Out := Out) (dynHybridSimMachine (S κ C)))
    (routeCorrupt C (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ₂)
      (NR := RoutedNetR SubOut NR₂) (ρ κ C)))
    (routeCorrupt C (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ₁)
      (NR := RoutedNetR SubOut NR₁) (ρ κ C)))
    (dynParLiftAdversary (S κ C))
    _root_.id _root_.id (id_map _) (id_map _)
    (fun q s => dyn_handle_swap C (ρ κ C) (S κ C) q s.1 s.2)
    (dynSessionRouter C (φ κ C)) (Z κ z)

/-- Wrap a machine `M` so its state is initialized lazily on its first activation. -/
private def lazyInit {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} (M : Machine I E) :
    Machine I E where
  State := Option M.State
  init := pure none
  handle q s := do
    let st ← match s with
      | some st => pure st
      | none => ProbOracleComp.sample M.init
    (fun x => (x.1, some x.2)) <$> (M.handle q).run st

private theorem parFinLazy_handle_eq_lazyInit {SID : Type} [DecidableEq SID] {ιE : Type}
    {E : ιE → Type} (P : Machine OracleSpec.empty E) (sid : SID) (q : ιE)
    (s : SID → Option P.State) :
    ((SSP.parFinLazy fun _ : SID => P).handle (sid, q)).run s =
      (fun x => (x.1, Function.update s sid x.2)) <$> ((lazyInit P).handle q).run (s sid) := by
  dsimp only [SSP.parFinLazy, lazyInit, StateT.run]
  cases s sid <;> simp only [pure_bind, map_bind, Functor.map_map, bind_pure_comp]

private theorem liftRight_comp_handle_inl {ιL ιI ιE : Type} {L : ιL → Type} {I : ιI → Type}
    {E : ιE → Type} (A : Machine I E) (P : Machine OracleSpec.empty (L ⊕ₒ I))
    (p : ιL) (sA : A.State) (sP : P.State) :
    (((Machine.liftRight L A).comp P).handle (.inl p)).run (sA, sP) =
      (fun x => (x.1, (sA, x.2))) <$> (P.handle (.inl p)).run sP := by
  dsimp only [Machine.comp, Machine.liftRight, StateT.run, StateT.lift, MonadLift.monadLift]
  rw [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
  rfl

private theorem runFrom_dynSessionRouter_liftDynSessionNet {SID : Type} [DecidableEq SID]
    {n : ℕ} {SubIn SubOut NQ NR α : Type} (C : Finset (Fin n))
    (φ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)) (sid : SID)
    (program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α)
    (s : (dynSessionRouter (SID := SID) C φ).State) :
    (dynSessionRouter C φ).runFrom (liftDynSessionNet sid program) s =
      (fun x => (x.1, Function.update s sid x.2)) <$>
        (lazyInit (corruptRouter C φ)).runFrom (liftNet program) (s sid) := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    simp only [liftDynSessionNet, liftNet, Machine.liftRightProgram_pure, OracleComp.interpret_pure]
    erw [Machine.runFrom_pure, Machine.runFrom_pure, map_pure, Function.update_eq_self]
    rfl
  | query_bind q cont ih =>
    rcases q with k | e
    · simp only [PFunctor.FreeM.bind_eq_bind, liftDynSessionNet, liftNet, OracleComp.interpret_bind,
        OracleComp.interpret_query, Machine.liftRightProgram, sumHandler]
      rw [← ProbOracleComp.sample_unifFin, Machine.runFrom_bind, Machine.runFrom_sample,
        bind_map_left]
      rw [← ProbOracleComp.sample_unifFin,
        Machine.runFrom_bind (lazyInit (corruptRouter C φ))
          (ProbOracleComp.sample (ProbComp.unifFin k)) _ (s sid),
        Machine.runFrom_sample (lazyInit (corruptRouter C φ)) (ProbComp.unifFin k) (s sid),
        bind_map_left, map_bind]
      exact bind_congr fun a => ih a s
    · simp only [PFunctor.FreeM.bind_eq_bind, liftDynSessionNet, liftNet, OracleComp.interpret_bind,
        Machine.liftRightProgram_bind]
      change (dynSessionRouter C φ).runFrom
          (ProbOracleComp.query (sid, Sum.inr e) >>= fun a => liftDynSessionNet sid (cont a)) s =
        (fun x => (x.1, Function.update s sid x.2)) <$> (lazyInit (corruptRouter C φ)).runFrom
          (ProbOracleComp.query (Sum.inr e) >>= fun a => liftNet (cont a)) (s sid)
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query]
      dsimp only [dynSessionRouter]
      erw [parFinLazy_handle_eq_lazyInit, bind_map_left, map_bind]
      refine bind_congr fun x => ?_
      erw [ih x.1 (Function.update s sid x.2), Function.update_self]
      exact congrArg (· <$> _) (funext fun y => by erw [Function.update_idem])

private theorem eval_run_dynParLiftAdversary_comp_eq_parFinLazy_lazyExec {SID : Type}
    [DecidableEq SID] {n : ℕ} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ α : Type}
    (C : Finset (Fin n))
    (φ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ₂ NR₂))
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (prog : ProbOracleComp
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁)
        (RoutedNetR SubOut NR₁))) α) :
    (((dynParLiftAdversary (SID := SID) S).comp (dynSessionRouter C φ)).run prog).eval =
      ((SSP.parFinLazy fun _ : SID =>
        (liftAdversary (n := n) (In := SubIn) (Out := SubOut) (lazyInit S)).comp
          (lazyInit (corruptRouter C φ))).run prog).eval := by
  let M := (liftAdversary (n := n) (In := SubIn) (Out := SubOut) (lazyInit S)).comp
    (lazyInit (corruptRouter C φ))
  have hM_init : M.init = pure (none, none) := by
    simp [M, Machine.comp, liftAdversary, Machine.liftRight, lazyInit]
  let rep : ((dynParLiftAdversary (SID := SID) S).comp (dynSessionRouter C φ)).State →
      (SSP.parFinLazy fun _ : SID => M).State :=
    fun (sS, sφ) sid =>
      match sS sid, sφ sid with
      | none, none => none
      | sS?, sφ? => some (sS?, sφ?)
  refine SSP.eval_run_eq_of_represent _ _ rep ?_ ?_ prog
  · simp [Machine.comp, dynParLiftAdversary, dynSessionRouter, SSP.parFinLazy, rep]
  · rintro ⟨sid, q⟩ ⟨sS, sφ⟩
    have hrep_upd : ∀ (sS' : Option S.State) (sφ' : Option (corruptRouter C φ).State),
        sS'.isSome ∨ sφ'.isSome →
        rep (Function.update sS sid sS', Function.update sφ sid sφ') =
          Function.update (rep (sS, sφ)) sid (some (sS', sφ')) := by
      intro sS' sφ' hs
      funext x
      rcases eq_or_ne x sid with rfl | hx
      · dsimp only [rep]
        erw [Function.update_self, Function.update_self, Function.update_self]
        rcases sS' with _ | _ <;> rcases sφ' with _ | _ <;> simp_all
      · dsimp only [rep]
        erw [Function.update_of_ne hx, Function.update_of_ne hx, Function.update_of_ne hx]
    have hR_handle : ((SSP.parFinLazy fun _ : SID => M).handle (sid, q)).run (rep (sS, sφ)) =
        (fun x => (x.1, Function.update (rep (sS, sφ)) sid (some x.2))) <$>
          (M.handle q).run (sS sid, sφ sid) := by
      dsimp only [SSP.parFinLazy, StateT.run, rep]
      cases sS sid <;> cases sφ sid <;> dsimp only
      · erw [hM_init, ProbOracleComp.sample_pure, pure_bind, bind_pure_comp]
        rfl
      all_goals erw [pure_bind, bind_pure_comp]
    rw [hR_handle]
    rcases q with p | nq
    · have hL : (((dynParLiftAdversary (SID := SID) S).comp (dynSessionRouter C φ)).handle
          (sid, .inl p)).run (sS, sφ) =
          (fun x => (x.1, (sS, Function.update sφ sid x.2))) <$>
            ((lazyInit (corruptRouter C φ)).handle (.inl p)).run (sφ sid) := by
        dsimp only [Machine.comp, dynParLiftAdversary, dynSessionRouter, StateT.run, StateT.lift,
          MonadLift.monadLift]
        erw [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
          parFinLazy_handle_eq_lazyInit, Functor.map_map, Functor.map_map]
        rfl
      have hR : (M.handle (.inl p)).run (sS sid, sφ sid) =
          (fun x => (x.1, (sS sid, x.2))) <$>
            ((lazyInit (corruptRouter C φ)).handle (.inl p)).run (sφ sid) :=
        liftRight_comp_handle_inl (lazyInit S) (lazyInit (corruptRouter C φ)) p (sS sid) (sφ sid)
      erw [hL, hR]
      have hfin (st : (corruptRouter C φ).State) :
          (Machine.closeProgram ((fun x => (x.1, (sS, Function.update sφ sid x.2))) <$>
            ((fun x => (x.1, some x.2)) <$>
              ((corruptRouter C φ).handle (.inl p)).run st))).eval.map
            (fun (a, s') => (a, rep s')) =
          (Machine.closeProgram
            ((fun x => (x.1, Function.update (rep (sS, sφ)) sid (some x.2))) <$>
              ((fun x => (x.1, (sS sid, x.2))) <$>
                ((fun x => (x.1, some x.2)) <$>
                  ((corruptRouter C φ).handle (.inl p)).run st)))).eval := by
        repeat erw [Functor.map_map]
        repeat erw [Machine.closeProgram_map]
        repeat erw [ProbComp.eval_map]
        repeat erw [PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
        have h := hrep_upd (sS sid) (some y.2) (Or.inr rfl)
        erw [Function.update_eq_self] at h
        exact h
      dsimp only [lazyInit, StateT.run]
      cases sφ sid with
      | some st =>
        dsimp only
        erw [pure_bind]
        exact hfin st
      | none =>
        dsimp only
        repeat erw [map_bind]
        repeat erw [Machine.closeProgram_bind]
        repeat erw [Machine.closeProgram_sample]
        repeat erw [ProbComp.eval_bind]
        repeat erw [PMF.map_bind]
        exact congrArg (PMF.bind _) (funext hfin)
    · have hstep (st : S.State) :
          (Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
            (dynSessionRouter (SID := SID) C φ).runFrom (liftDynSessionNet sid
              ((fun x => (x.1, Function.update sS sid (some x.2))) <$> (S.handle nq).run st))
              sφ)).eval.map (fun (a, s') => (a, rep s')) =
          (Machine.closeProgram
            ((fun x => (x.1, Function.update (rep (sS, sφ)) sid (some x.2))) <$>
              (Equiv.prodAssoc _ _ _ <$> (lazyInit (corruptRouter C φ)).runFrom
                (liftNet ((fun x => (x.1, some x.2)) <$> (S.handle nq).run st))
                (sφ sid)))).eval := by
        rw [liftDynSessionNet, OracleComp.interpret_map, ← liftDynSessionNet, liftNet,
          Machine.liftRightProgram_map, ← liftNet]
        erw [Machine.runFrom_map, Machine.runFrom_map, runFrom_dynSessionRouter_liftDynSessionNet]
        repeat erw [Functor.map_map]
        simp only [Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun ⟨⟨_, stS'⟩, sφ'⟩ =>
          Prod.ext rfl (hrep_upd (some stS') sφ' (Or.inl rfl)))
      have hS_some (st : S.State) :
          (lazyInit S).handle nq (some st) =
            (fun x => (x.1, some x.2)) <$> (S.handle nq).run st := by
        dsimp only [lazyInit]; rw [pure_bind]
      have hS_none :
          (lazyInit S).handle nq none =
            ProbOracleComp.sample S.init >>= fun st =>
              (fun x => (x.1, some x.2)) <$> (S.handle nq).run st := rfl
      dsimp only [M, Machine.comp, dynParLiftAdversary, liftAdversary, Machine.liftRight,
        StateT.run]
      cases sS sid with
      | some st =>
        dsimp only
        erw [hS_some st, pure_bind]
        exact hstep st
      | none =>
        dsimp only
        erw [hS_none, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
          Machine.runFrom_bind, Machine.runFrom_sample]
        erw [Machine.runFrom_bind (lazyInit (corruptRouter C φ)) (ProbOracleComp.sample S.init) _
            (sφ sid),
          Machine.runFrom_sample]
        repeat erw [bind_map_left]
        repeat erw [map_bind]
        repeat erw [Machine.closeProgram_bind]
        repeat erw [Machine.closeProgram_sample]
        repeat erw [ProbComp.eval_bind]
        repeat erw [PMF.map_bind]
        exact congrArg (PMF.bind _) (funext hstep)

/-- If a closed machine `M_lazy` agrees with `M_eager` once a state component `τ` is initialized
(`toLazy`), and while uninitialized (`embedNone s`) every activation either leaves `τ` untouched
(`step`) or samples `initT` and transitions to `M_eager`, then `M_lazy` and `M_eager` induce the
same output distribution on every program. -/
private theorem eval_run_lazy_eq_eager {ιE : Type} {E : ιE → Type} {τ σ α : Type}
    (M_lazy M_eager : Machine OracleSpec.empty E)
    (initT : ProbComp τ) (initS : ProbComp σ)
    (embedNone : σ → M_lazy.State) (mkEager : τ × σ → M_eager.State)
    (toLazy : M_eager.State → M_lazy.State)
    (hinitL : M_lazy.init.eval = initS.eval.map embedNone)
    (hinitE : M_eager.init.eval =
      initS.eval.bind fun s => initT.eval.map fun t => mkEager (t, s))
    (hsome : ∀ q sE, (M_lazy.handle q).run (toLazy sE) =
      Prod.map _root_.id toLazy <$> (M_eager.handle q).run sE)
    (hnone : ∀ q s,
      (∃ step : ProbOracleComp OracleSpec.empty (E q × σ),
        (M_lazy.handle q).run (embedNone s) = Prod.map _root_.id embedNone <$> step ∧
        ∀ t, (M_eager.handle q).run (mkEager (t, s)) =
          (fun x => (x.1, mkEager (t, x.2))) <$> step) ∨
      (M_lazy.handle q).run (embedNone s) =
        ProbOracleComp.sample initT >>= fun t =>
          Prod.map _root_.id toLazy <$> (M_eager.handle q).run (mkEager (t, s)))
    (prog : ProbOracleComp E α) :
    (M_lazy.run prog).eval = (M_eager.run prog).eval := by
  have hrun : ∀ (p : ProbOracleComp E α) (s : σ),
      Machine.closeEval (Prod.fst <$> M_lazy.runFrom p (embedNone s)) =
        initT.eval.bind fun t =>
          Machine.closeEval (Prod.fst <$> M_eager.runFrom p (mkEager (t, s))) := by
    intro p
    induction p using OracleComp.induction with
    | pure a =>
      intro s
      simp only [Machine.runFrom_pure, map_pure, Machine.closeEval_pure, PMF.bind_const]
    | query_bind q cont ih =>
      intro s
      rcases q with k | e
      · simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind]
        have hqL : M_lazy.runFrom (OracleComp.query (Sum.inl k)) (embedNone s) =
            (fun a => (a, embedNone s)) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
          rw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]
        have hqE : ∀ t, M_eager.runFrom (OracleComp.query (Sum.inl k)) (mkEager (t, s)) =
            (fun a => (a, mkEager (t, s))) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
          fun t => by rw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]
        simp only [hqL, hqE, bind_map_left, map_bind, Machine.closeEval_bind,
          Machine.closeEval_sample]
        rw [PMF.bind_comm]
        exact congrArg _ (funext fun a => ih a s)
      · have hqL : M_lazy.runFrom (OracleComp.query (.inr e)) (embedNone s) =
            (M_lazy.handle e).run (embedNone s) :=
          Machine.runFrom_call M_lazy (.inr e) (embedNone s)
        have hqE : ∀ t, M_eager.runFrom (OracleComp.query (.inr e)) (mkEager (t, s)) =
            (M_eager.handle e).run (mkEager (t, s)) :=
          fun t => Machine.runFrom_call M_eager (.inr e) (mkEager (t, s))
        simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, hqL, hqE]
        rcases hnone e s with ⟨step, hL, hE⟩ | htrig
        · simp only [hL, hE, bind_map_left, map_bind, Machine.closeEval_bind]
          rw [PMF.bind_comm]
          exact congrArg _ (funext fun x => ih x.1 x.2)
        · simp only [htrig, bind_assoc, bind_map_left, map_bind, Machine.closeEval_bind,
            Machine.closeEval_sample]
          refine congrArg _ (funext fun t => congrArg _ (funext fun x => ?_))
          dsimp only [Prod.map, id_eq]
          rw [Machine.runFrom_map_state M_lazy M_eager toLazy hsome, Functor.map_map]
          rfl
  change Machine.closeEval (M_lazy.link prog) = Machine.closeEval (M_eager.link prog)
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, hinitL, hinitE,
    PMF.bind_map, PMF.bind_bind]
  exact congrArg _ (funext fun s => hrun prog s)

/-- Parallel `SSP.parFin` preserves distributional equivalence of component machines. -/
private theorem eval_run_parFin_congr {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (M₀ M₁ : Fin m → Machine OracleSpec.empty E)
    (h : ∀ (j : Fin m) (p : ProbOracleComp E α), ((M₀ j).run p).eval = ((M₁ j).run p).eval)
    (prog : ProbOracleComp (SSP.sessionSpec m E) α) :
    ((SSP.parFin M₀).run prog).eval = ((SSP.parFin M₁).run prog).eval := by
  have hstep : ∀ k ≤ m,
      ((SSP.parFin (SSP.hybridFamily M₀ M₁ 0)).run prog).eval =
        ((SSP.parFin (SSP.hybridFamily M₀ M₁ k)).run prog).eval := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      let j₀ : Fin m := ⟨k, hk⟩
      have hreal : Function.update (SSP.hybridFamily M₀ M₁ k) j₀ (M₀ j₀) =
          SSP.hybridFamily M₀ M₁ k := by
        funext j
        rcases eq_or_ne j j₀ with rfl | hne
        · simp [SSP.hybridFamily, j₀]
        · rw [Function.update_of_ne hne]
      have hideal : Function.update (SSP.hybridFamily M₀ M₁ k) j₀ (M₁ j₀) =
          SSP.hybridFamily M₀ M₁ (k + 1) := by
        funext j
        rcases eq_or_ne j j₀ with rfl | hne
        · simp [SSP.hybridFamily, j₀]
        · have hv : j.val ≠ k := Fin.val_ne_of_ne hne
          rw [Function.update_of_ne hne]
          simp only [SSP.hybridFamily]
          split_ifs <;> first | rfl | omega
      rw [← hreal, ← SSP.eval_run_hybridReduction_comp, Machine.run_comp, h j₀ _,
        ← Machine.run_comp, SSP.eval_run_hybridReduction_comp, hideal]
  simpa only [SSP.hybridFamily_zero, SSP.hybridFamily_self] using hstep m le_rfl

/-- Running `composeDyn ρ φ` with `dynHybridSim S` against an environment whose absorbed program
`absorbDynHybrid C ρ Z κ z` is `b`-query-bounded has the same output distribution as running
`b + 1` eager parallel ideal-world executions `execMachine φ S κ C` against the first-touch
reindexed program `(SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z)`. -/
theorem eval_exec_composeDyn_dynHybridSim_eq_parFin {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) {b : ℕ} (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b) :
    (exec (composeDyn ρ φ) (dynHybridSim S) C Z κ z).eval =
      ((SSP.parFin fun _ : Fin (b + 1) => execMachine φ S κ C).run
        ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))).eval := by
  rw [eval_exec_composeDyn_dynHybridSim_swapped,
    eval_run_dynParLiftAdversary_comp_eq_parFinLazy_lazyExec,
    SSP.eval_run_parFinLazy_eq_parFin_alloc _ b hb]
  refine (eval_run_parFin_congr _
      (fun _ : Fin (b + 1) =>
        (liftAdversary (n := n) (In := SubIn) (Out := SubOut) (lazyInit (S κ C))).comp
          (corruptRouter C (φ κ C)))
      (fun _ p => ?_) _).trans
    (eval_run_parFin_congr _ _ (fun _ p => ?_) _)
  · rw [Machine.run_comp, Machine.run_comp]
    refine eval_run_lazy_eq_eager (lazyInit (corruptRouter C (φ κ C))) (corruptRouter C (φ κ C))
      (corruptRouter C (φ κ C)).init (pure ()) (fun _ => none) Prod.fst some
      (by simp [lazyInit])
      (by simp only [ProbComp.eval_pure, PMF.pure_bind]; exact (PMF.map_id _).symm)
      (fun q sE => by dsimp only [lazyInit, StateT.run]; simp only [pure_bind]; rfl)
      (fun q _ => Or.inr (by dsimp only [lazyInit, StateT.run]; rfl)) _
  · refine eval_run_lazy_eq_eager
      ((liftAdversary (n := n) (In := SubIn) (Out := SubOut) (lazyInit (S κ C))).comp
        (corruptRouter C (φ κ C)))
      (execMachine φ S κ C) (S κ C).init (corruptRouter C (φ κ C)).init
      (fun sφ => (none, sφ)) _root_.id (fun x => (some x.1, x.2))
      (by
        simp only [Machine.comp, liftAdversary, Machine.liftRight, lazyInit, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind]
        rfl)
      (by
        simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, ProbComp.eval_bind,
          ProbComp.eval_pure]
        rfl)
      (fun q ⟨sS, sφ⟩ => by
        rcases q with p | e
        · erw [liftRight_comp_handle_inl (lazyInit (S κ C)),
            liftRight_comp_handle_inl (S κ C), Functor.map_map]
          rfl
        · dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, lazyInit,
            StateT.run]
          erw [pure_bind, Machine.liftRightProgram_map, Machine.runFrom_map, Functor.map_map,
            Functor.map_map]
          rfl)
      (fun q sφ => by
        rcases q with p | e
        · refine Or.inl ⟨((corruptRouter C (φ κ C)).handle (.inl p)).run sφ, ?_, fun t => ?_⟩
          · exact liftRight_comp_handle_inl (lazyInit (S κ C)) (corruptRouter C (φ κ C)) p none sφ
          · exact liftRight_comp_handle_inl (S κ C) (corruptRouter C (φ κ C)) p t sφ
        · refine Or.inr ?_
          dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, lazyInit,
            StateT.run]
          simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
            Machine.liftRightProgram_map, Machine.runFrom_bind, Machine.runFrom_sample,
            bind_map_left, Machine.runFrom_map, map_bind, Functor.map_map]
          rfl) p

/-- Hybrid telescoping bound for dynamic-SID sessions: for any `b`-query-bounded absorbed
environment `absorbDynHybrid C ρ Z κ z`, the dummy-adversary distinguishing advantage between
`composeDyn ρ π` and `composeDyn ρ φ` (under `dynHybridSim S`) is at most the sum over
`j : Fin (b + 1)` of single-session advantages against `dynSessionHopEnv`. -/
theorem advantage_composeDyn_le_sum {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) {b : ℕ}
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b) :
    advantage (composeDyn ρ π) (composeDyn ρ φ)
        (dummyAdversary n _ _) (dynHybridSim S) C Z κ z ≤
      ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S C
          (dynSessionHopEnv C ρ π φ S Z κ z b j) κ z := by
  have hreal : (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z κ z).eval =
      ((SSP.parFin fun _ : Fin (b + 1) => corruptRouter C (π κ C)).run
        ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))).eval := by
    rw [exec_composeDyn_dummy, dynSessionRouter, SSP.eval_run_parFinLazy_eq_parFin_alloc _ b hb]
  have hideal : (exec (composeDyn ρ φ) (dynHybridSim S) C Z κ z).eval =
      ((SSP.parFin fun _ : Fin (b + 1) => execMachine φ S κ C).run
        ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))).eval :=
    eval_exec_composeDyn_dynHybridSim_eq_parFin ρ φ S C Z κ z hb
  have hcongr :
      advantage (composeDyn ρ π) (composeDyn ρ φ)
          (dummyAdversary n _ _) (dynHybridSim S) C Z κ z =
        SSP.advantage ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))
          (SSP.parFin fun _ : Fin (b + 1) => corruptRouter C (π κ C))
          (SSP.parFin fun _ : Fin (b + 1) => execMachine φ S κ C) := by
    simp only [advantage, SSP.advantage, hreal, hideal]
  rw [hcongr]
  refine (SSP.advantage_parFin_le_sum
    (fun _ => corruptRouter C (π κ C))
    (fun _ => execMachine φ S κ C)
    ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [advantage, SSP.advantage, dynSessionHopEnv, exec, execMachine,
    dummyAdversary, Machine.liftRight_id, Machine.run_comp, Machine.link_id, ↓reduceIte,
    and_self]

end ExecutionBridge

/-! ### Dynamic-SID UC composition theorems -/

section Composition

/-- Dynamic-SID composition step for `EmulatesDummyWithin`, extending
`EmulatesDummyWithin.composeMulti` from fixed `Fin m` to an arbitrary `[DecidableEq SID]` with
lazy first-touch session creation (`dynHybridSim`).
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
theorem (`#6043` remains open). -/
theorem EmulatesDummyWithin.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (composeDyn ρ π) (composeDyn ρ φ)
      (2 * pD + 1)
      (fun pZ κ => ((absorbPoly pZ pρ).eval κ + 1) •
        ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨dynHybridSim S_D, dynHybridSim_polyBounded hSD, fun C Z pZ hZ κ z => ?_⟩
  have habs := absorbDynHybrid_polyBounded C hρ hZ κ z
  refine (advantage_composeDyn_le_sum ρ π φ S_D C Z κ z habs).trans ?_
  calc ∑ j : Fin ((absorbPoly pZ pρ).eval κ + 1),
        advantage π φ (dummyAdversary n _ _) S_D C
          (dynSessionHopEnv C ρ π φ S_D Z κ z ((absorbPoly pZ pρ).eval κ) j) κ z
      ≤ ∑ _j : Fin ((absorbPoly pZ pρ).eval κ + 1), ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ :=
        Finset.sum_le_sum fun j _ =>
          hadv C _ _ (dynSessionHopEnv_polyBounded C hρ hπ hφ hSD hZ κ z j) κ z
    _ = ((absorbPoly pZ pρ).eval κ + 1) • ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ := by
        simp [Finset.sum_const]

/-- Dynamic-SID concrete quantitative composition step for `EmulatesWithin` with lazy first-touch
session creation over an arbitrary `[DecidableEq SID]`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
theorem (`#6043` remains open). -/
theorem EmulatesWithin.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (composeDyn ρ π) (composeDyn ρ φ)
      (Polynomial.X * (2 * g.comp (Polynomial.X + 1) + 1 + 1) +
        (2 * g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ κ =>
        ((absorbPoly (absorbPoly pZ pA) pρ).eval κ + 1) •
          ε 1 (dynSessionHopPoly (absorbPoly pZ pA) pρ pπ pφ (g.comp (Polynomial.X + 1))) κ) := by
  rcases h.emulatesDummyWithin with ⟨pD, hpD, S_D, hSD, hadv⟩
  have hD' : EmulatesDummyWithin π φ (g.comp (Polynomial.X + 1)) (fun pZ => ε 1 pZ) :=
    ⟨S_D, hSD.mono fun κ => by
      simpa [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        using hpD κ, hadv⟩
  exact (EmulatesDummyWithin.composeDyn hρ hπ hφ hD').emulatesWithin

/-- Dynamic-SID composition step for `Emulates` with lazy first-touch session creation over an
arbitrary `[DecidableEq SID]`: if `π` emulates `φ` and `ρ`, `π`, `φ` are polynomially call-bounded,
then `composeDyn ρ π` emulates `composeDyn ρ φ`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
theorem (`#6043` remains open). -/
theorem Emulates.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : Emulates π φ) :
    Emulates (composeDyn ρ π) (composeDyn ρ φ) := by
  obtain ⟨S_D, pD, hSD, hadv⟩ :=
    h _ _ (dummyAdversary n _ _) 1 (dummyAdversary_polyBounded n _ _)
  have hdummy : ∃ ε : Polynomial ℕ → ℕ → ℝ≥0,
      (∀ pZ, Negligible (ε pZ)) ∧ EmulatesDummyWithin π φ pD ε := by
    choose ε hε hε_adv using hadv
    exact ⟨ε, hε, S_D, hSD, fun C Z pZ hZ κ z => hε_adv pZ C Z hZ κ z⟩
  rcases hdummy with ⟨ε, hε, hD⟩
  refine (EmulatesDummyWithin.composeDyn hρ hπ hφ hD).emulatesWithin.emulates fun pA pZ => ?_
  have hneg : Negligible (ε (dynSessionHopPoly (absorbPoly pZ pA) pρ pπ pφ pD)) :=
    hε (dynSessionHopPoly (absorbPoly pZ pA) pρ pπ pφ pD)
  have hpoly : PolynomiallyBounded
      (fun κ => (absorbPoly (absorbPoly pZ pA) pρ).eval κ + 1) := by
    fun_prop
  simpa only [nsmul_eq_mul] using hneg.polynomiallyBounded_mul hpoly

/-- Dynamic-SID composition step for `Realizes`, replacing dynamically created instances of `F` in
`composeDyn ρ F.toProtocol` with a protocol `π` realizing `F`.
Adapts Corollary 23 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
corollary (`#6043` remains open). -/
theorem Realizes.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (h : Realizes π F) :
    Emulates (UC.composeDyn ρ π) (UC.composeDyn ρ F.toProtocol) :=
  Emulates.composeDyn hρ hπ hF h

/-- Dynamic-SID transitive hybrid replacement step for `Realizes`, this library's own call-bounded
emulation relation against an ideal functionality: if `π` realizes `F` and
`composeDyn ρ F.toProtocol` realizes `G`, then `composeDyn ρ π` realizes `G`.
Adapts Corollary 24 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
corollary (`#6043` remains open). -/
theorem Realizes.composeDyn_trans {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR GQ GR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (hπF : Realizes π F) (hρG : Realizes (UC.composeDyn ρ F.toProtocol) G) :
    Realizes (UC.composeDyn ρ π) G :=
  Emulates.trans (Realizes.composeDyn hρ hπ hF hπF) hρG

end Composition

end Cslib.Crypto.Protocols.UC
