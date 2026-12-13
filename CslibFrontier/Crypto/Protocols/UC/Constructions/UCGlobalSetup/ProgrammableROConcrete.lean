/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecution
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionalityConcrete
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Concrete Call Budgets, Local Realization, and Authenticated Separations for `ProgrammableRO`

Concrete call-budget bounds, `Covered` state invariants, plain-UC `ConcreteWitness` /
`ConcreteEmulates` realizations (including a sharp `< 1` programming-drift separation), and
authenticated `GlobalPort.AuthEmulatesWithin` realizations and `1`-vs-`2` programming-observability
separations for the authenticated batch-programmable shared random oracle (`ProgrammableRO` in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO` and
`ProgrammableROExecution`).

## Model and scope

* **Originality:** All definitions and theorems in this module are **original library
  infrastructure** (not a formalization of a cited theorem from [CanettiDPW2007] or
  [Canetti2020], which are cited for model context only).
* **Statistical, call-bounded authenticated global-setup port model (#6043, #11047, #16500):**
  Participants have unbounded local computation, fixed party count `n`, static corruptions
  `C : Finset (Fin n)`, and pull-only communication sharing `ProgrammableRO.resource n Sid V`. Both
  `Machine.IsBounded` and `gWithinCalls` (`OracleComp.IsQueryBounded`) charge `1` per external
  oracle query and private random sample on every path, whereas `progROReadCost` charges `1` only
  on `.read` queries (`0` on arbitrary-length `.program` batches).
* **Tight factor-`1` execution and `Covered` bounds:** Because `(resource n Sid V κ).init` makes
  `0` calls and `.program` writes make `0` coin calls (`resource_handle_isCostBounded_program`),
  `resource_runFrom_isQueryBounded_of_readCost` and `globalExec_programmableRO_auth_isQueryBounded`
  avoid the factor-`2` overhead of generic `Machine.isQueryBounded_runFrom` / `IsBounded.comp`, and
  `globalExec_covered_of_withinCalls` transfers concrete `(qZ, qA, qπ)` call budgets to
  `ProgrammableRO.Covered`.
* **Plain-UC `ConcreteWitness` / `ConcreteEmulates` and `< 1` sharpness:** Closing a local
  single-session `ProgrammableRO.read` setup realizes `indepTypedROFunc` with `0` error
  (`localProgROProto_concreteEmulates_indepTypedROFunc` and `EmulatesOn`). Introducing a single-miss
  programming drift at `(x₀, v₀)` yields an unconditional `≤ (Fintype.card Val : ℝ≥0)⁻¹`
  `ConcreteEmulates` bound across arbitrary environments and adversaries (by a one-shot bad-flag
  difference argument) that is `0` at `1` query and exact `(Fintype.card Val : ℝ≥0)⁻¹ < 1` at `2`
  queries (`localProgROProto_drift_advantage_eq`), refuting any tighter concrete or asymptotic
  realization.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReadCost`: query cost charging `1` on `.read`
  and `0` on `.program`.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.indepTypedROFunc`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgRODriftProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgRODriftCheckEnv`: closed local typed
  programmable-RO protocols (exact vs. single-miss drift) and `2`-query equality distinguisher.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.scopedDummyAdv`: access-scoped dummy adversary for
  `Inside D` setups (`routeAccess_scopedDummyAdv_eq`).
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReaderProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReinstallProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROFreshProgProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRODerangeProgProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROMismatchEnv`: authenticated `Inside D` setup
  protocols (pure reader, self-consistent reinstall, fresh uniform overwrite, deranged overwrite)
  and `2`-query mismatch test (`progROMismatchAuthEnv`, `progROMismatchTest`).

## Main results

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.resource_runFrom_isQueryBounded_of_readCost`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.globalExec_programmableRO_auth_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.globalExec_covered_of_withinCalls`: tight factor-`1`
  query bounds and `Covered` transfer for `ProgrammableRO.resource`.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_concreteEmulates_indepTypedROFunc`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_concreteEmulates_drift`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_drift_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_concreteWitness_localProgRO_drift_of_lt`:
  plain-UC `ConcreteWitness` / `ConcreteEmulates` and exact `< 1` drift sharpness.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.globalExec_progROReinstall_eq_reader`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReinstall_authEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReinstall_compose_sessions`: exact authenticated
  emulation (`0` error) for idempotent reinstall and multi-session composition.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRO_auth_indep_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRO_auth_freshProg_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRO_auth_derangeProg_within_one_eq_zero`: `1`-query
  indistinguishability (`0` advantage against `gDummyAdversary`).
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.gAdvantage_progROReader_indepTypedRO_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.gAdvantage_progROReader_freshProg_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.gAdvantage_progROReader_derangeProg_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_progROReader_indepTypedRO`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_gIndistinguishableWithin_progROReader_indepTypedRO`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_progROReader_freshProg`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_freshProg_progROReader`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_progROReader_derangeProg`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_derangeProg_progROReader`:
  exact `2`-query programming-observability separations (`1 - |Val|⁻¹` and `1`) and concrete
  `AuthEmulatesWithin` / `gIndistinguishableWithin` refutations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, rev. Feb 2020).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007], TCC 2007.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ProgrammableRO

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Part 1: Tight Call Budgets and Exact `closeEval` Laws for `ProgrammableRO.resource` -/

section ResourceBudgets

variable {n : ℕ} {Sid X : Type} [DecidableEq Sid] [DecidableEq X]
  (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- Cost charging `1` per `.read` query to `ProgrammableRO.resource` and `0` per `.program` batch
write (since `.program` draws no private coins). -/
@[expose] def progROReadCost :
    Caller (Position Sid n) × Request Sid V → ℕ
  | (_, .read _ _) => 1
  | (_, .program _) => 0

/-- A cache hit on `ProgrammableRO.resource` incurs `0` calls for an arbitrary coin-cost function
`cost : ℕ ⊕ Empty → ℕ`. -/
theorem resource_handle_isCostBounded_of_read_hit
    (cost : ℕ ⊕ Empty → ℕ) (κ : ℕ)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : State Sid V) (v : V x)
    (h : s.cells sid x = some v) :
    OracleComp.IsCostBounded cost
      (((resource n Sid V κ).handle (c, .read sid x)).run s) 0 := by
  dsimp only [resource, StateT.run]
  erw [read_hit sid x s v h, ProbOracleComp.sample_pure]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Any `.program` batch write on `ProgrammableRO.resource` incurs `0` calls for an arbitrary
coin-cost function `cost : ℕ ⊕ Empty → ℕ`, regardless of batch size `w.length`. -/
theorem resource_handle_isCostBounded_program
    (cost : ℕ ⊕ Empty → ℕ) (κ : ℕ)
    (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V) :
    OracleComp.IsCostBounded cost
      (((resource n Sid V κ).handle (c, .program w)).run s) 0 := by
  dsimp only [resource, StateT.run]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Every query to `ProgrammableRO.resource` makes at most `1` private coin call. -/
theorem resource_handle_isQueryBounded (κ : ℕ)
    (q : Caller (Position Sid n) × Request Sid V) (s : State Sid V) :
    OracleComp.IsQueryBounded (((resource n Sid V κ).handle q).run s) 1 := by
  rcases q with ⟨c, req⟩
  cases req with
  | read sid x =>
    dsimp only [resource, StateT.run, read]
    cases s.cells sid x with
    | some v =>
      erw [ProbOracleComp.sample_pure]
      exact OracleComp.IsCostBounded.pure _ 1
    | none =>
      rw [ProbComp.uniform]
      erw [ProbOracleComp.sample_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      erw [ProbOracleComp.sample_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      erw [ProbOracleComp.sample_unifFin]
      exact OracleComp.IsCostBounded.query _
  | program w =>
    exact (resource_handle_isCostBounded_program V (fun _ => 1) κ c w s).mono (Nat.zero_le 1)

/-- Tight factor-`1` coin-call bound under `Machine.runFrom` for `ProgrammableRO.resource`: every
program making `m` `.read` queries and any number of `.program` queries induces at most `m` coin
draws under `resource.runFrom`. -/
theorem resource_runFrom_isQueryBounded_of_readCost (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog m)
    (s : State Sid V) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).runFrom prog s) m := by
  induction hm generalizing s with
  | pure a m => exact .pure _ m
  | liftBind q cont m hcont ih =>
    rcases q with k | ⟨c, req⟩
    · erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left]
      dsimp only [Sum.elim]
      rw [Nat.add_comm m 1]
      exact (OracleComp.IsCostBounded.query _).bind fun r => ih r s
    · cases req with
      | read sid x =>
        erw [Machine.runFrom_bind, Machine.runFrom_query]
        dsimp only [Sum.elim, progROReadCost]
        rw [Nat.add_comm m 1]
        exact (resource_handle_isQueryBounded V κ (c, .read sid x) s).bind fun y => ih y.1 y.2
      | program w =>
        erw [Machine.runFrom_bind, Machine.runFrom_query]
        rw [← Nat.zero_add m]
        exact (resource_handle_isCostBounded_program V (fun _ => 1) κ c w s).bind fun y =>
          ih y.1 y.2

/-- Tight factor-`1` coin-call bound under `Machine.runFrom` for any `IsQueryBounded` program on
`ProgrammableRO.resource`. -/
theorem resource_runFrom_isQueryBounded (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsQueryBounded prog m) (s : State Sid V) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).runFrom prog s) m := by
  induction hm generalizing s with
  | pure a m => exact .pure _ m
  | liftBind q cont m hcont ih =>
    rcases q with k | ⟨c, req⟩
    · erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left]
      rw [Nat.add_comm m 1]
      exact (OracleComp.IsCostBounded.query _).bind fun r => ih r s
    · erw [Machine.runFrom_bind, Machine.runFrom_query]
      rw [Nat.add_comm m 1]
      exact (resource_handle_isQueryBounded V κ (c, req) s).bind fun y => ih y.1 y.2

/-- Tight factor-`1` coin-call bound under `Machine.run` for programs bounded by `m` `.read` calls
(and arbitrary `.program` batches). -/
theorem resource_run_isQueryBounded_of_readCost (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog m) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).run prog) m := by
  rw [Machine.run, Machine.link]
  refine Machine.isQueryBounded_closeProgram ?_
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (pure empty) >>= fun s =>
      Prod.fst <$> (resource n Sid V κ).runFrom prog s) m
  erw [ProbOracleComp.sample_pure, pure_bind]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (resource_runFrom_isQueryBounded_of_readCost V κ prog hm empty)

/-- Tight factor-`1` coin-call bound under `Machine.run` for any `IsQueryBounded` program on
`ProgrammableRO.resource`. -/
theorem resource_run_isQueryBounded (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).run prog) m := by
  rw [Machine.run, Machine.link]
  refine Machine.isQueryBounded_closeProgram ?_
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (pure empty) >>= fun s =>
      Prod.fst <$> (resource n Sid V κ).runFrom prog s) m
  erw [ProbOracleComp.sample_pure, pure_bind]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (resource_runFrom_isQueryBounded V κ prog hm empty)

/-- Programs making zero private samples and zero `.read` queries incur `0` cost under
`ProgrammableRO.resource` for an arbitrary coin-cost function `cost : ℕ ⊕ Empty → ℕ`, even across
arbitrary `.program` batch writes. -/
theorem resource_runFrom_isCostBounded_zero_of_programOnly
    (cost : ℕ ⊕ Empty → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α)
    (h0 : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog 0)
    (s : State Sid V) :
    OracleComp.IsCostBounded cost ((resource n Sid V κ).runFrom prog s) 0 := by
  have hind : ∀ {m : ℕ}
      (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog m),
      m = 0 → ∀ (s' : State Sid V),
        OracleComp.IsCostBounded cost ((resource n Sid V κ).runFrom prog s') 0 := by
    clear h0
    intro m hm
    induction hm with
    | pure a _ => exact fun _ _ => .pure _ 0
    | liftBind q cont m hcont ih =>
      intro hmz s'
      rcases q with k | ⟨c, req⟩
      · dsimp only [Sum.elim] at hmz
        omega
      · cases req with
        | read sid x =>
          dsimp only [Sum.elim, progROReadCost] at hmz
          omega
        | program w =>
          dsimp only [Sum.elim, progROReadCost, Nat.add_zero] at hmz
          erw [Machine.runFrom_bind, Machine.runFrom_query]
          rw [← Nat.zero_add 0]
          refine (resource_handle_isCostBounded_program V cost κ c w s').bind fun y => ?_
          simpa only [Nat.zero_add] using ih y.1 hmz y.2
  exact hind h0 rfl s

private theorem isBounded_gLiftAdversary_progro {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type}
    {A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR)} {t : ℕ} (h : A.IsBounded t) :
    (gLiftAdversary (n := n) (In := In) (Out := Out) A).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ _), fun q s => ?_⟩
  rcases q with ⟨p | q⟩ | g
  · exact (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (Nat.le_add_left 1 t)
  · dsimp only [gLiftAdversary, liftNetWithG]
    exact (OracleComp.IsCostBounded.interpret
      (fun x => match x with
        | .inl _ => .query _
        | .inr (.inl _) => .query _
        | .inr (.inr _) => .query _)
      (h.2 q s)).mono (Nat.le_succ _)
  · exact (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (Nat.le_add_left 1 t)

private theorem shareRight_comp_shareRight_progro {ιI ιE₁ ιE₂ : Type} {I : ιI → Type}
    {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type} (A : Machine (E₁ ⊕ₒ I) E₂) (P : Machine I E₁) :
    shareRight (A.comp (shareRight P)) = (passRight A).comp (shareRight P) := by
  simp only [shareRight, passRight, Machine.comp]
  congr 1 with q s : 2
  cases q with
  | inl e => rfl
  | inr i =>
    change (StateT.lift (ProbOracleComp.query (spec := I) i)).run s =
      Equiv.prodAssoc _ _ _ <$> (shareRight P).runFrom
        ((StateT.lift (ProbOracleComp.query (spec := E₁ ⊕ₒ I) (Sum.inr i))).run s.1) s.2
    simp only [StateT.run_lift, bind_pure_comp]
    rfl

/-- Tight factor-`1` global execution bound for `ProgrammableRO.resource`: avoids the factor-`2`
overhead of generic `IsBounded.comp`. -/
theorem globalExec_programmableRO_isQueryBounded {In Out NetQ NetR AdvQ AdvR : Type}
    (π : GlobalProtocol n In Out NetQ NetR (Stamped (Position Sid n) (Reply Sid V)))
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid V)))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR (Stamped (Position Sid n) (Reply Sid V)))
    {qπ qA qZ : ℕ → ℕ}
    (hπ : ∀ κ, (π κ C).IsBounded (qπ κ)) (hA : ∀ κ, (A κ C).IsBounded (qA κ))
    (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (qZ κ)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (GlobalExec (resource n Sid V) π A C Z κ z)
      (ucAbsorbBound (ucAbsorbBound (qZ κ) (qA κ)) (qπ κ)) := by
  rw [GlobalExec, gExecMachine, Machine.run_comp, Machine.link_comp]
  refine resource_run_isQueryBounded V κ _ ?_
  exact Machine.isQueryBounded_link
    (isBounded_shareRight ((isBounded_routeCorrupt C (hπ κ)).mono (Nat.le_succ _)))
    (Machine.isQueryBounded_link (isBounded_gLiftAdversary_progro (hA κ)) (hZ κ z))

/-- Tight factor-`1` global execution bound for one-child global composition `gCompose P π`
over `ProgrammableRO.resource`. -/
theorem globalExec_programmableRO_gCompose_isQueryBounded
    {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR : Type}
    (P : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut
      (Stamped (Position Sid n) (Reply Sid V)))
    (π : GlobalProtocol n SubIn SubOut NQ NR (Stamped (Position Sid n) (Reply Sid V)))
    (A : GlobalExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR (Stamped (Position Sid n) (Reply Sid V)))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR (Stamped (Position Sid n) (Reply Sid V)))
    {qP qπ qA qZ : ℕ → ℕ}
    (hP : ∀ κ, (P κ C).IsBounded (qP κ)) (hπ : ∀ κ, (π κ C).IsBounded (qπ κ))
    (hA : ∀ κ, (A κ C).IsBounded (qA κ))
    (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (qZ κ))
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (GlobalExec (resource n Sid V) (gCompose P π) A C Z κ z)
      (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound (qZ κ) (qA κ)) (qP κ)) (qπ κ)) := by
  rw [GlobalExec, gExecMachine, gCompose, routeCorrupt_comp, shareRight_comp_shareRight_progro,
    Machine.run_comp, Machine.link_comp, Machine.link_comp]
  refine resource_run_isQueryBounded V κ _ ?_
  refine Machine.isQueryBounded_link
    (isBounded_shareRight ((isBounded_routeCorrupt C (hπ κ)).mono (Nat.le_succ _))) ?_
  refine Machine.isQueryBounded_link ?_
    (Machine.isQueryBounded_link (isBounded_gLiftAdversary_progro (hA κ)) (hZ κ z))
  have hwrap :
      (routeCorrupt C (gHybridWrap (NQ := RoutedNetQ n SubIn NQ)
        (NR := RoutedNetR SubOut NR) (P κ C))).IsBounded (qP κ + 1) := by
    refine isBounded_routeCorrupt C (isBounded_hybridWrapWith (lift := liftPartyWithG)
      (splitNet := fun x => x) (hP κ)
      (fun hp => hp.interpret fun x => match x with
        | .inl _ => .query _
        | .inr (.inl _) => .query _
        | .inr (.inr _) => .query _)
      (fun _ => .query _))
  refine ⟨hwrap.1, fun q s => ?_⟩
  cases q with
  | inl e => exact hwrap.2 e s
  | inr i => exact (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (Nat.le_add_left 1 _)

/-- Exact `closeEval` transition law for a cache hit on `ProgrammableRO.resource`: returns
`PMF.pure (v, s)` (`1` mass). -/
theorem resource_closeEval_read_hit_apply (κ : ℕ) (c : Caller (Position Sid n))
    (sid : Sid) (x : X) (s : State Sid V) (v : V x) (h : s.cells sid x = some v) :
    Machine.closeEval (((resource n Sid V κ).handle (c, .read sid x)).run s) (v, s) = 1 := by
  dsimp only [resource, StateT.run]
  change (Machine.closeEval (ProbOracleComp.sample (read sid x s))) (v, s) = 1
  rw [read_hit sid x s v h, ProbOracleComp.sample_pure, Machine.closeEval_pure,
    PMF.pure_apply_self]

/-- Exact `closeEval` transition law for a cache miss on `ProgrammableRO.resource`: uniform mass
`(Fintype.card (V x) : ℝ≥0∞)⁻¹` on each fresh digest `v` and updated state. -/
theorem resource_closeEval_read_miss_apply (κ : ℕ) (c : Caller (Position Sid n))
    (sid : Sid) (x : X) (s : State Sid V) (h : s.cells sid x = none) (v : V x) :
    Machine.closeEval (((resource n Sid V κ).handle (c, .read sid x)).run s)
      (v, { s with cells := (Function.update s.cells sid
        (Function.update (s.cells sid) x (some v))) }) =
      (Fintype.card (V x) : ℝ≥0∞)⁻¹ := by
  dsimp only [resource, StateT.run]
  change (Machine.closeEval (ProbOracleComp.sample (read sid x s)))
    (v, { s with cells := (Function.update s.cells sid
      (Function.update (s.cells sid) x (some v))) }) =
      (Fintype.card (V x) : ℝ≥0∞)⁻¹
  rw [read, h, Machine.closeEval_sample, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply]
  rw [tsum_eq_single v]
  · simp [Probability.PMF.uniformOfFintype_apply]
  · intro u hu
    simp only [Prod.mk.injEq]
    split_ifs with heq
    · exact absurd (by cases heq; rfl) hu
    · rfl

/-- Exact `closeEval` transition law for `.program` on `ProgrammableRO.resource`. -/
theorem resource_closeEval_program_eq (κ : ℕ) (c : Caller (Position Sid n))
    (w : Writes V) (s : State Sid V) :
    Machine.closeEval (((resource n Sid V κ).handle (c, .program w)).run s) =
      PMF.pure (program c w s) := by
  dsimp only [resource, StateT.run]
  exact Machine.closeEval_pure _

/-- Exact `closeEval` transition law for any unprivileged `.program` call from `access D party C`:
always rejected with `PMF.pure (false, s)`. -/
theorem resource_closeEval_program_access (κ : ℕ) (D : Set (Position Sid n))
    (C : Finset (Fin n)) (c : ↥(access D Position.party C)) (w : Writes V) (s : State Sid V) :
    Machine.closeEval (((resource n Sid V κ).handle (c.val, .program w)).run s) =
      PMF.pure (false, s) := by
  rw [resource_closeEval_program_eq]
  exact congrArg PMF.pure (program_access D C c w s)

end ResourceBudgets

/-! ### Part 2: Authenticated `ProgrammableRO` Execution and `Covered` Budget Bridges -/

section AuthenticatedBudgets

variable {n : ℕ} {Sid X : Type} [DecidableEq Sid] [DecidableEq X]

/-- `routeAccess` forwards each admissible query without adding extra queries or private coins,
preserving `Machine.IsBounded` with factor `1`. -/
theorem routeAccess_isBounded {I ιB : Type} {owner : I → Option (Fin n)} {D : Set I}
    {B : ιB → Type} {Aq Ar Q R : Type}
    (A : ScopedAdv D owner Aq Ar Q R B) {qA : ℕ → ℕ}
    (hA : ∀ κ c, (A κ c).IsBounded (qA κ)) (κ : ℕ) (C : Finset (Fin n)) :
    ((routeAccess A) κ C).IsBounded (qA κ) :=
  bindAdv_isBounded (install (access D owner C)) (hA κ C)

/-- Tight factor-`1` authenticated global execution bound for `ProgrammableRO.resource` with a
scoped adversary `routeAccess A` and installed outside environment `bindEnv (install ...) Z`. -/
theorem globalExec_programmableRO_auth_isQueryBounded
    (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    {D : Set (Position Sid n)} {In Out Aq Ar NetQ NetR : Type}
    (π : GlobalProtocol n In Out NetQ NetR (Inside D (Reply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) (Reply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (Reply Sid V)))
    {qπ qA qZ : ℕ → ℕ}
    (hπ : ∀ κ, (π κ C).IsBounded (qπ κ)) (hA : ∀ κ c, (A κ c).IsBounded (qA κ))
    (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (qZ κ)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (GlobalExec (resource n Sid V) (bindTarget (inside D) π) (routeAccess A) C
        (bindEnv (install (outside D Position.party C)) Z) κ z)
      (ucAbsorbBound (ucAbsorbBound (qZ κ) (qA κ)) (qπ κ)) :=
  globalExec_programmableRO_isQueryBounded V (bindTarget (inside D) π) (routeAccess A) C
    (bindEnv (install (outside D Position.party C)) Z)
    (fun k => bindTarget_isBounded (inside D) (hπ k))
    (fun k => routeAccess_isBounded A hA k C)
    (fun k z' => bindEnv_isQueryBounded (install (outside D Position.party C)) (hZ k z'))
    κ z

omit [DecidableEq Sid] [DecidableEq X] in
/-- Explicit concrete query bound on the single-session client program `realClient` driving
`ProgrammableRO`'s `kernel` in `globalExec_eq`. -/
theorem realClient_isQueryBounded
    (V : X → Type)
    {t : Sid} {D : Set (Position Sid n)} {In Out Aq Ar NetQ NetR : Type}
    (ht : (⟨t, none⟩ : Position Sid n) ∈ D)
    (π : GlobalProtocol n In Out NetQ NetR (Inside (D \ {⟨t, none⟩}) (Reply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) (Reply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (Reply Sid V)))
    {qπ qA qZ : ℕ → ℕ}
    (hπ : ∀ κ, (π κ C).IsBounded (qπ κ)) (hA : ∀ κ c, (A κ c).IsBounded (qA κ))
    (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (qZ κ)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (realClient ht π A C Z κ z)
      (ucAbsorbBound (ucAbsorbBound (qZ κ) (qA κ)) (qπ κ)) := by
  let O := Inside (others n t) (Reply Sid V)
  have ha := bindAdv_isBounded (B := O) (A := fun k _ => A k C) (κ := κ) (C := C)
    (Prod.map (Set.inclusion (access_subset_others D t C)) id) (hA κ C)
  have hz := bindEnv_isQueryBounded (B := O) (Z := Z)
    (Prod.map (Set.inclusion (outside_subset_others ht C)) id) (hZ κ z)
  have hp := bindTarget_isBounded (B := O) (π := π) (realPort D t) (hπ κ)
  have hpc := gAbsorbAdversary_isBounded_at C ha hz
  have hpr := isBounded_shareRight ((isBounded_routeCorrupt C hp).mono (Nat.le_succ _))
  exact (Machine.isQueryBounded_link hpr hpc).mono (le_of_eq (by dsimp [ucAbsorbBound]))

/-- Concrete `Covered` transfer under `gWithinCalls`: whenever `test.env` makes at most `qZ` calls,
every reachable `ProgrammableRO.State` under `kernel` and `realClient` is `Covered` at
`ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qπ κ)`. -/
theorem globalExec_covered_of_withinCalls
    (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    {t : Sid} {D : Set (Position Sid n)} {In Out Aq Ar NetQ NetR : Type}
    (ht : (⟨t, none⟩ : Position Sid n) ∈ D)
    (π : GlobalProtocol n In Out NetQ NetR (Inside (D \ {⟨t, none⟩}) (Reply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) (Reply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (Reply Sid V)))
    (z : List Bool) {qπ qA : ℕ → ℕ} {qZ κ : ℕ}
    (hπ : ∀ k, (π k C).IsBounded (qπ k)) (hA : ∀ k c, (A k c).IsBounded (qA k))
    (hZ : gWithinCalls κ qZ
      (⟨C, Z, z⟩ : GlobalTest n In Out Aq Ar (Inside (outside D Position.party C) (Reply Sid V))))
    {out : Bool} {s : State Sid V}
    (hmem : (out, s) ∈ (ProbOracleComp.runWith (kernel n t V κ)
      (realClient ht π A C Z κ z) empty).support) :
    Covered t (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qπ κ)) s :=
  globalExec_covered ht π A C Z κ z (hπ κ) (hA κ C) hZ hmem

/-- Programming batch `w` in session `t` leaves every other session `t' ≠ t` unchanged in
`ProgrammableRO.resource`. -/
theorem progRO_program_other_eq (V : X → Type)
    {t t' : Sid} (hne : t' ≠ t) (w : Writes V) (s : State Sid V) :
    (program (.component ⟨t, none⟩ : Caller (Position Sid n)) w s).2.cells t' = s.cells t' := by
  simp [program, commit, patch, Function.update_of_ne hne]

/-- Any party position `⟨sid, some j⟩` is always rejected with `(false, s)` on `.program`. -/
theorem progRO_party_program_eq (V : X → Type)
    (sid : Sid) (j : Fin n) (w : Writes V) (s : State Sid V) :
    program (.component ⟨sid, some j⟩) w s = (false, s) :=
  rfl

/-- Any unprivileged position `p ≠ ⟨t, none⟩` in session `t` (and hence any position in
`D \ {⟨t, none⟩}` when `∀ p ∈ D, p.sid = t`) is always rejected on `.program` by
`ProgrammableRO.resource`. -/
theorem progRO_unprivileged_program_eq_false (V : X → Type)
    (t : Sid) (p : Position Sid n) (hsid : p.sid = t) (hp : p ≠ ⟨t, none⟩)
    (w : Writes V) (s : State Sid V) :
    (program (.component p) w s).1 = false := by
  rcases p with ⟨psid, _ | j⟩
  · exact absurd (by cases hsid; rfl) hp
  · rfl

/-- Any query issued from `outside D Position.party C` preserves all cached values in session `t`
whenever `⟨t, none⟩ ∈ D`. -/
theorem progRO_outside_program_cells_eq (V : X → Type)
    {D : Set (Position Sid n)} (t : Sid) (ht : ⟨t, none⟩ ∈ D) (C : Finset (Fin n))
    (c : ↥(outside D Position.party C)) (w : Writes V) (s : State Sid V) :
    (program c.val w s).2.cells t = s.cells t := by
  rcases c with ⟨cval, hc⟩
  cases cval with
  | environment => rfl
  | adversary => rfl
  | component p =>
    rcases p with ⟨psid, _ | j⟩
    · have hne : t ≠ psid := by
        rintro rfl
        obtain ⟨_, _, hp'⟩ := hc ht
        cases hp'
      simp [program, commit, patch, Function.update_of_ne hne]
    · rfl

/-- When `D` claims every controller `⟨sid, none⟩`, every query from `outside D Position.party C`
is rejected as `(false, s)` by `ProgrammableRO.resource`. -/
theorem progRO_outside_program_eq_false (V : X → Type)
    {D : Set (Position Sid n)} (ht : ∀ sid, ⟨sid, none⟩ ∈ D) (C : Finset (Fin n))
    (c : ↥(outside D Position.party C)) (w : Writes V) (s : State Sid V) :
    program c.val w s = (false, s) := by
  rcases c with ⟨cval, hc⟩
  cases cval with
  | environment => rfl
  | adversary => rfl
  | component p =>
    rcases p with ⟨psid, _ | j⟩
    · obtain ⟨_, _, hp'⟩ := hc (ht psid)
      cases hp'
    · rfl

end AuthenticatedBudgets

/-! ### Part 3: Plain-UC `ConcreteWitness` / `ConcreteEmulates` and `< 1` Drift Sharpness -/

section LocalPlainUC

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Typed local private random oracle ideal functionality over query domain `X` and digest space
`Val`. -/
@[expose] noncomputable def indepTypedROFunc : IdealFunctionality 1 X Val Unit Unit where
  State := State (X := X) Unit (fun _ => Val)
  init := fun _ _ => pure empty
  onInput := fun _ x s =>
    (fun res => (some res.1, res.2)) <$>
      read (X := X) (V := fun _ : X => Val) () x s
  onBackdoor := fun _ s => pure ((), s)

/-- Stateless frontend forwarding party queries `(i, x)` to a closed local oracle on `X → Val`. -/
@[expose] def localProgROFront : HybridFunctionality 1 X Val Unit Unit (fun _ : X => Val) where
  State := Unit
  init := fun _ _ => pure ()
  onInput := fun _ x => StateT.lift (some <$> ProbOracleComp.query (spec := fun _ : X => Val) x)
  onBackdoor := fun _ s => pure ((), s)

/-- Closed local single-session `ProgrammableRO.read` oracle machine on `X → Val`. -/
@[expose] noncomputable def localProgROSetup :
    ℕ → Finset (Fin 1) → Machine OracleSpec.empty (fun _ : X => Val) :=
  fun _ _ => {
    State := State (X := X) Unit (fun _ => Val)
    init := pure empty
    handle := fun x s =>
      ProbOracleComp.sample (read (X := X) (V := fun _ : X => Val) () x s)
  }

/-- Closed local programmable random-oracle protocol `(localProgROFront).close (localProgROSetup)`.
-/
@[expose] noncomputable def localProgROProto : Protocol 1 X Val Unit Unit :=
  (localProgROFront X Val).close (localProgROSetup X Val)

private theorem localProgRO_handle_eq_indepTypedRO (κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × X) ⊕ RoutedNetQ 1 X Unit)
    (s : ((localProgROFront X Val).toMachine κ C).State × (localProgROSetup X Val κ C).State) :
    ((corruptRouter C ((indepTypedROFunc X Val).toProtocol κ C)).handle q).run s.2 =
      Prod.map _root_.id Prod.snd <$>
        ((corruptRouter C (localProgROProto X Val κ C)).handle q).run s := by
  refine handle_corruptRouter_map_state C ((indepTypedROFunc X Val).toProtocol κ C)
    (localProgROProto X Val κ C) (fun p => p.2) (fun q₀ s₀ => ?_) q s
  rcases q₀ with ⟨i, x⟩ | _
  · dsimp only [IdealFunctionality.toProtocol, indepTypedROFunc, localProgROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, localProgROFront,
      localProgROSetup, protocolSpec, StateT.run, StateT.lift, StateT.map]
    simp only [Machine.runFrom_map, Machine.runFrom_query, ProbOracleComp.sample_map,
      bind_pure_comp, Functor.map_map]
    rfl
  · simp only [IdealFunctionality.toProtocol, indepTypedROFunc, localProgROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, localProgROFront,
      StateT.run, ProbOracleComp.sample_pure]
    erw [Machine.runFrom_pure]
    rfl

private theorem eval_exec_localProgROProto {AdvQ AdvR : Type}
    (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (localProgROProto X Val) A C Z κ z).eval =
      (exec (indepTypedROFunc X Val).toProtocol A C Z κ z).eval := by
  let f : (execMachine (localProgROProto X Val) A κ C).State →
      (execMachine (indepTypedROFunc X Val).toProtocol A κ C).State :=
    Prod.map _root_.id fun p => p.2
  have hinit : f <$> (execMachine (localProgROProto X Val) A κ C).init =
      (execMachine (indepTypedROFunc X Val).toProtocol A κ C).init := by
    dsimp only [f, execMachine, Machine.comp, corruptRouter, localProgROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, localProgROFront,
      localProgROSetup, indepTypedROFunc, IdealFunctionality.toProtocol]
    simp only [map_bind, pure_bind]
    rfl
  have hstep : ∀ q s,
      ((execMachine (indepTypedROFunc X Val).toProtocol A κ C).handle q).run (f s) =
        Prod.map _root_.id f <$>
          ((execMachine (localProgROProto X Val) A κ C).handle q).run s :=
    fun q s => Machine.comp_handle_map_state (liftAdversary (A κ C))
      (corruptRouter C ((indepTypedROFunc X Val).toProtocol κ C))
      (corruptRouter C (localProgROProto X Val κ C))
      (fun p => p.2) (localProgRO_handle_eq_indepTypedRO X Val κ C) q s
  symm
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, ← hinit,
    ProbComp.eval_map, PMF.bind_map]
  congr 1 with s : 1
  dsimp only [Function.comp_apply]
  rw [Machine.runFrom_map_state _ _ f hstep (Z κ z) s, Machine.closeEval_map, PMF.map_comp]
  rfl

/-- Concrete `0`-error `ConcreteWitness` for closing `localProgROProto` against `indepTypedROFunc`
over arbitrary profile pairs `(p, t)` preserving `A` and carrying `(C, Z, draw)`. -/
theorem localProgROProto_concreteWitness_indepTypedROFunc {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    {p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₂}
    {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR} {Φ : ℕ → Res₁ → Res₂}
    (hsim : t.adversary A)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw → t.tester κ (Φ κ r) A C Z draw) :
    ConcreteWitness p t (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol
      A A Φ (fun _ _ => 0) :=
  ConcreteWitness.of_eval_eq hsim hcarry (eval_exec_localProgROProto X Val A)

/-- Concrete `0`-error `ConcreteEmulates` for `localProgROProto` realizing `indepTypedROFunc`. -/
theorem localProgROProto_concreteEmulates_indepTypedROFunc {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    {p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₂}
    {Φ : ℕ → Res₁ → Res₂}
    (hpA : ∀ A, p.adversary A → t.adversary A)
    (hcarry : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      t.tester κ (Φ κ r) A C Z draw) :
    ConcreteEmulates p t (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol
      Φ (fun _ _ => 0) :=
  fun A hA => ⟨A, localProgROProto_concreteWitness_indepTypedROFunc X Val (hpA A hA) (hcarry A hA)⟩

/-- Asymptotic `UC.Computational.EmulatesOn` lifted cleanly from
`localProgROProto_concreteEmulates_indepTypedROFunc` via `ConcreteEmulates.toEmulatesOn`. -/
theorem localProgROProto_emulatesOn_indepTypedROFunc
    {party : WordPort (Fin 1 × X) (Option Val)}
    {control : WordPort (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)}
    (pAsym : Profile 1 X Val Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)) :
    EmulatesOn party control pAsym pAsym
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol := by
  let p : ConcreteProfile 1 X Val Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit) Unit :=
    { adversary := fun A => pAsym.Eligible control A
      tester := fun _ _ A C Z draw =>
        pAsym.Tests party control A C Z ∧ IsPPTOn encUnary encBits draw }
  exact ConcreteEmulates.toEmulatesOn (fun _ => True)
    (localProgROProto_concreteEmulates_indepTypedROFunc X Val (p := p) (t := p)
      (fun _ h => h) (fun _ _ _ _ _ _ _ ht => ht))
    (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ _ _ _ ⟨_, _, _, ht⟩ => ht.1)
    (fun _ _ C Z hZ draw hdraw => ⟨fun _ => (), trivial,
      Filter.Eventually.of_forall fun _ => ⟨hZ, hdraw⟩⟩)
    (fun _ _ => negligible_zero)

/-! #### Sharp `< 1` Programming-Drift Separation on Closed `ProgrammableRO` -/

/-- Closed local setup identical to `localProgROSetup` except that on the initial cache miss at
`x₀` when sampling `v₀`, it returns `v₀` while silently programming `f v₀` into `cells () x₀`. -/
@[expose] noncomputable def localProgRODriftSetup [DecidableEq Val]
    (x₀ : X) (v₀ : Val) (f : Val → Val) :
    ℕ → Finset (Fin 1) → Machine OracleSpec.empty (fun _ : X => Val) :=
  fun _ _ => {
    State := State (X := X) Unit (fun _ => Val)
    init := pure empty
    handle := fun x s =>
      ProbOracleComp.sample do
        let (v, s') ← read (X := X) (V := fun _ : X => Val) () x s
        if s.cells () x = none ∧ x = x₀ ∧ v = v₀ then
          return (v, commit (X := X) () [⟨x₀, f v₀⟩] s')
        else
          return (v, s')
  }

/-- Closed local programmable random-oracle protocol with single-miss silent programming drift
`(x₀, v₀, f)`. -/
@[expose] noncomputable def localProgRODriftProto [DecidableEq Val]
    (x₀ : X) (v₀ : Val) (f : Val → Val) :
    Protocol 1 X Val Unit Unit :=
  (localProgROFront X Val).close (localProgRODriftSetup X Val x₀ v₀ f)

private noncomputable def driftStep₁ [DecidableEq Val] (x₀ : X) (v₀ : Val) :
    X → State (X := X) Unit (fun _ => Val) →
      PMF (Val × (State (X := X) Unit (fun _ => Val) × Bool)) :=
  fun x s =>
    match s.cells () x with
    | some v => PMF.pure (v, (s, false))
    | none => (ProbComp.uniform Val).eval.map fun v =>
        (v, ({ s with cells := (Function.update s.cells ()
            (Function.update (s.cells ()) x (some v))) },
          decide (x = x₀ ∧ v = v₀)))

private noncomputable def driftStep₂ [DecidableEq Val] (x₀ : X) (v₀ : Val) (f : Val → Val) :
    X → State (X := X) Unit (fun _ => Val) →
      PMF (Val × (State (X := X) Unit (fun _ => Val) × Bool)) :=
  fun x s =>
    match s.cells () x with
    | some v => PMF.pure (v, (s, false))
    | none => (ProbComp.uniform Val).eval.map fun v =>
        let s' : State (X := X) Unit (fun _ => Val) :=
          { s with cells := (Function.update s.cells ()
              (Function.update (s.cells ()) x (some (if x = x₀ ∧ v = v₀ then f v₀ else v)))) }
        (v, (s', decide (x = x₀ ∧ v = v₀)))

private theorem driftStep_agree [DecidableEq Val] (x₀ : X) (v₀ : Val) (f : Val → Val) (x : X)
    (s : State (X := X) Unit (fun _ => Val)) (a : Val)
    (s' : State (X := X) Unit (fun _ => Val)) :
    driftStep₁ X Val x₀ v₀ x s (a, (s', false)) =
      driftStep₂ X Val x₀ v₀ f x s (a, (s', false)) := by
  dsimp only [driftStep₁, driftStep₂]
  cases h : s.cells () x with
  | some v => rfl
  | none =>
    simp only [PMF.map_apply]
    refine tsum_congr fun v => ?_
    by_cases hv : x = x₀ ∧ v = v₀
    · simp [hv]
    · have hite : ∀ {d : Decidable (x = x₀ ∧ v = v₀)},
          @ite Val (x = x₀ ∧ v = v₀) d (f v₀) v = v := fun {d} => by
        cases d with
        | isTrue hcond => exact absurd hcond hv
        | isFalse _ => rfl
      have hdec : ∀ {d : Decidable (x = x₀ ∧ v = v₀)},
          @decide (x = x₀ ∧ v = v₀) d = false := fun {d} => by simp [hv]
      rw [hite, hdec]

private theorem toOuterMeasure_bind_le_const {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (s : Set β) (c : ℝ≥0∞) (h : ∀ a ∈ μ.support, (f a).toOuterMeasure s ≤ c) :
    (μ.bind f).toOuterMeasure s ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (f a).toOuterMeasure s
      ≤ ∑' a, μ a * c := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
        · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
          simp [hz]
    _ = c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem driftStep₁_bad_le_miss [DecidableEq Val] {α : Type} (x₀ : X) (v₀ : Val)
    (cont : Val → ProbOracleComp (fun _ : X => Val) α)
    (s : State (X := X) Unit (fun _ => Val))
    (hs0 : s.cells () x₀ = none)
    (ihf : ∀ v s',
      (ProbOracleComp.runWith (OracleComp.withBadFlag (driftStep₁ X Val x₀ v₀)) (cont v)
          (s', false)).toOuterMeasure {p | OracleComp.FlagBad p.2} ≤
        if s'.cells () x₀ = none then (Fintype.card Val : ℝ≥0∞)⁻¹ else 0)
    (x : X) :
    (((ProbComp.uniform Val).eval.map fun v =>
        (v, ({ cells := Function.update s.cells () (Function.update (s.cells ()) x (some v)) },
          decide (x = x₀ ∧ v = v₀)))).bind
        fun y => ProbOracleComp.runWith (OracleComp.withBadFlag (driftStep₁ X Val x₀ v₀))
          (cont y.1) (y.2.1, y.2.2)).toOuterMeasure {p | OracleComp.FlagBad p.2} ≤
      (Fintype.card Val : ℝ≥0∞)⁻¹ := by
  by_cases hx : x = x₀
  · subst hx
    rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply]
    calc ∑' v, (ProbComp.uniform Val).eval v * _
        ≤ ∑' v, (ProbComp.uniform Val).eval v * (if v = v₀ then (1 : ℝ≥0∞) else 0) := by
          refine tsum_le_tsum fun v => mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hv : v = v₀
          · simp [hv, PMF.toOuterMeasure_le_one]
          · simpa [hv] using ihf v
              { cells := Function.update s.cells () (Function.update (s.cells ()) x (some v)) }
      _ = (ProbComp.uniform Val).eval v₀ := by
          rw [tsum_eq_single v₀]
          · simp
          · intro v hv; simp [hv]
      _ = (Fintype.card Val : ℝ≥0∞)⁻¹ := by
          rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply]
  · rw [PMF.bind_map]
    refine toOuterMeasure_bind_le_const _ _ _ (Fintype.card Val : ℝ≥0∞)⁻¹ fun v _ => ?_
    simpa [hx, Function.update_of_ne (Ne.symm hx), hs0] using
      ihf v { cells := Function.update s.cells () (Function.update (s.cells ()) x (some v)) }

private theorem driftStep₁_bad_le [DecidableEq Val] {α : Type} (x₀ : X) (v₀ : Val)
    (prog : ProbOracleComp (fun _ : X => Val) α)
    (s : State (X := X) Unit (fun _ => Val)) (b : Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (driftStep₁ X Val x₀ v₀)) prog
        (s, b)).toOuterMeasure {p | OracleComp.FlagBad p.2} ≤
      if b then 1 else if s.cells () x₀ = none then (Fintype.card Val : ℝ≥0∞)⁻¹ else 0 := by
  induction prog using OracleComp.induction generalizing s b with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
      OracleComp.FlagBad]
    cases b <;> simp
  | query_bind q cont ih =>
    rcases q with m | x
    · rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind]
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_query,
        StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact toOuterMeasure_bind_le_const _ _ _ _ fun y _ => by
        simpa [ProbOracleComp.runWith_eq_run_interpret] using ih y s b
    · rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind,
        show OracleComp.query (Sum.inr x) = ProbOracleComp.query x from rfl,
        ProbOracleComp.runWith_query]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.withBadFlag,
          Bool.false_or, PMF.bind_map, Function.comp_def]
        dsimp only [driftStep₁]
        cases hc0 : s.cells () x₀ with
        | some u =>
          cases hcx : s.cells () x with
          | some v =>
            simp only [PMF.pure_bind]
            simpa [hc0] using ih v s false
          | none =>
            have hne : x ≠ x₀ := by intro rfl; simp [hc0] at hcx
            simp only [PMF.bind_map, Function.comp_def]
            refine toOuterMeasure_bind_le_const _ _ _ 0 fun v _ => ?_
            let s' : State (X := X) Unit (fun _ => Val) :=
              { cells := Function.update s.cells () (Function.update (s.cells ()) x (some v)) }
            have hmem : s'.cells () x₀ = some u := by
              simp [s', Function.update_of_ne (Ne.symm hne), hc0]
            have hih := ih v s' false
            rw [hmem] at hih
            simpa [hne] using hih
        | none =>
          simp only [↓reduceIte]
          cases hcx : s.cells () x with
          | some v =>
            simp only [PMF.pure_bind]
            simpa [hc0] using ih v s false
          | none =>
            exact driftStep₁_bad_le_miss X Val x₀ v₀ cont s hc0
              (fun v s' => by simpa using ih v s' false) x
      · exact (PMF.toOuterMeasure_le_one _ _).trans (by simp)

private theorem eval_localProgROSetup_eq_withBadFlag [DecidableEq Val]
    {α : Type} (x₀ : X) (v₀ : Val)
    (C : Finset (Fin 1)) (κ : ℕ) (prog : ProbOracleComp (fun _ : X => Val) α) :
    ((localProgROSetup X Val κ C).run prog).eval =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (driftStep₁ X Val x₀ v₀))
        prog (empty, false)).map Prod.fst := by
  have hstep : ∀ x s,
      ((driftStep₁ X Val x₀ v₀ x s).map (Prod.map _root_.id Prod.fst)) =
        Machine.closeEval (((localProgROSetup X Val κ C).handle x).run s) := by
    intro x s
    dsimp only [driftStep₁, localProgROSetup, StateT.run, read]
    cases h : s.cells () x with
    | some v =>
      erw [ProbOracleComp.sample_pure, Machine.closeEval_pure]
      simp [PMF.pure_map]
    | none =>
      rw [Machine.closeEval_sample, ProbComp.eval_map]
      simp [PMF.map_comp, Function.comp_def]
  rw [Machine.eval_run_eq_bind_closeEval]
  have hinit : (localProgROSetup X Val κ C).init.eval =
      PMF.pure (empty : (localProgROSetup X Val κ C).State) := ProbComp.eval_pure _
  erw [hinit, PMF.pure_bind, Machine.closeEval_runFrom,
    ← ProbOracleComp.runWith_withBadFlag_map_fst (driftStep₁ X Val x₀ v₀) _ hstep prog empty false,
    PMF.map_comp]
  rfl

private theorem eval_localProgRODriftSetup_eq_withBadFlag [DecidableEq Val]
    {α : Type} (x₀ : X) (v₀ : Val) (f : Val → Val)
    (C : Finset (Fin 1)) (κ : ℕ) (prog : ProbOracleComp (fun _ : X => Val) α) :
    ((localProgRODriftSetup X Val x₀ v₀ f κ C).run prog).eval =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (driftStep₂ X Val x₀ v₀ f))
        prog (empty, false)).map Prod.fst := by
  have hstep : ∀ x s,
      ((driftStep₂ X Val x₀ v₀ f x s).map (Prod.map _root_.id Prod.fst)) =
        Machine.closeEval (((localProgRODriftSetup X Val x₀ v₀ f κ C).handle x).run s) := by
    intro x s
    dsimp only [driftStep₂, localProgRODriftSetup, StateT.run, read]
    cases h : s.cells () x with
    | some v =>
      simp only [pure_bind]
      erw [ProbOracleComp.sample_pure, Machine.closeEval_pure]
      simp [PMF.pure_map]
    | none =>
      erw [bind_map_left]
      rw [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      simp only [PMF.map_comp, Function.comp_def, commit, patch]
      rw [show ∀ (μ : PMF Val) (g : Val → Val × State (X := X) Unit (fun _ => Val)),
          PMF.map g μ = μ.bind (fun v => PMF.pure (g v)) from fun _ _ => rfl]
      congr 1 with v : 1
      by_cases hv : x = x₀ ∧ v = v₀ <;> simp [hv, ProbComp.eval_pure]
  rw [Machine.eval_run_eq_bind_closeEval]
  have hinit : (localProgRODriftSetup X Val x₀ v₀ f κ C).init.eval =
      PMF.pure (empty : (localProgRODriftSetup X Val x₀ v₀ f κ C).State) := ProbComp.eval_pure _
  erw [hinit, PMF.pure_bind, Machine.closeEval_runFrom,
    ← ProbOracleComp.runWith_withBadFlag_map_fst (driftStep₂ X Val x₀ v₀ f)
      _ hstep prog empty false,
    PMF.map_comp]
  rfl

/-- Unconditional `< 1` drift bound: across ALL environments `Z`, adversaries `A`, corruption sets
`C`, security parameters `κ`, and auxiliary words `z`, `localProgROProto` and
`localProgRODriftProto x₀ v₀ f` have distinguishing advantage at most `(Fintype.card Val : ℝ≥0)⁻¹`.
-/
theorem localProgROProto_drift_advantage_le [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (v₀ : Val) (f : Val → Val) (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ f) A A C Z κ z ≤
      (Fintype.card Val : ℝ≥0)⁻¹ := by
  let prog := (routeCorrupt C ((localProgROFront X Val).toMachine κ C)).link
    (absorbAdversary C A Z κ z)
  rw [localProgROProto, localProgRODriftProto,
    HybridFunctionality.advantage_close (localProgROFront X Val)
      (localProgROSetup X Val) (localProgRODriftSetup X Val x₀ v₀ f) A C Z κ z,
    SSP.advantage, Experiment.advantage,
    eval_localProgROSetup_eq_withBadFlag X Val x₀ v₀ C κ prog,
    eval_localProgRODriftSetup_eq_withBadFlag X Val x₀ v₀ f C κ prog]
  have hid := ProbOracleComp.identicalUntilBad_withBadFlag (driftStep₁ X Val x₀ v₀)
    (driftStep₂ X Val x₀ v₀ f) (driftStep_agree X Val x₀ v₀ f)
  have hclose := (hid.closeTo_run prog (empty, false)).map Prod.fst
  have hbad :
      (ProbOracleComp.runWith (OracleComp.withBadFlag (driftStep₁ X Val x₀ v₀))
          prog (empty, false)).toOuterMeasure {p | OracleComp.FlagBad p.2} ≤
        (((Fintype.card Val : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have hle := driftStep₁_bad_le X Val x₀ v₀ prog empty false
    have hne : (Fintype.card Val : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ENNReal.coe_inv hne, ENNReal.coe_natCast]
    simpa [empty] using hle
  have h12 := (hclose.mono hbad) {true}
  have h21 := ((hclose.mono hbad).symm) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h12 h21
  exact NNReal.coe_le_coe.mp
    (by simpa using Game.advantage_le_of_apply_le ENNReal.coe_ne_top h12 h21)

/-- Concrete `ConcreteWitness` for `localProgROProto` vs `localProgRODriftProto` with explicit
unconditional error `(Fintype.card Val : ℝ≥0)⁻¹` (`< 1` whenever `2 ≤ Fintype.card Val`). -/
theorem localProgROProto_concreteWitness_drift [DecidableEq Val]
    {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    (x₀ : X) (v₀ : Val) (f : Val → Val)
    {p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₂}
    {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR} {Φ : ℕ → Res₁ → Res₂}
    (hsim : t.adversary A)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw → t.tester κ (Φ κ r) A C Z draw) :
    ConcreteWitness p t (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ f)
      A A Φ (fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹) :=
  ⟨hsim, hcarry, fun κ _ C Z draw _ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      localProgROProto_drift_advantage_le X Val x₀ v₀ f A C Z κ z⟩

/-- Concrete `ConcreteEmulates` for `localProgROProto` vs `localProgRODriftProto` with sharp error
`fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem localProgROProto_concreteEmulates_drift [DecidableEq Val]
    {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    (x₀ : X) (v₀ : Val) (f : Val → Val)
    {p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₂}
    {Φ : ℕ → Res₁ → Res₂}
    (hpA : ∀ A, p.adversary A → t.adversary A)
    (hcarry : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      t.tester κ (Φ κ r) A C Z draw) :
    ConcreteEmulates p t (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ f)
      Φ (fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹) :=
  fun A hA => ⟨A, localProgROProto_concreteWitness_drift X Val x₀ v₀ f (hpA A hA) (hcarry A hA)⟩

private theorem closeEval_runFrom_liftBind_inl {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (s₀ : M.State) (k : ℕ) {α : Type}
    (f : probOracleSpec E (.inl k) → ProbOracleComp E α) :
    (Machine.closeEval (M.runFrom (OracleComp.query (spec := probOracleSpec E) (.inl k) >>= f)
      s₀)).map Prod.fst =
      (ProbComp.unifFin k).eval.bind fun r =>
        (Machine.closeEval (M.runFrom (f r) s₀)).map Prod.fst := by
  erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, Machine.closeEval_bind,
    Machine.closeEval_sample, PMF.map_bind]

private theorem closeEval_runFrom_liftBind_inr_zero {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁₀ : M₁.State) (s₂₀ : M₂.State)
    (q₀ : ιE) {α : Type} (cont : E q₀ → ProbOracleComp E α)
    (hc : ∀ a, ProbOracleComp.IsQueryBounded (cont a) 0)
    (h1 : (Machine.closeEval ((M₁.handle q₀).run s₁₀)).map Prod.fst =
      (Machine.closeEval ((M₂.handle q₀).run s₂₀)).map Prod.fst) :
    (Machine.closeEval (M₁.runFrom (OracleComp.query (spec := probOracleSpec E) (.inr q₀) >>=
      cont) s₁₀)).map Prod.fst =
      (Machine.closeEval (M₂.runFrom (OracleComp.query (spec := probOracleSpec E) (.inr q₀) >>=
        cont) s₂₀)).map Prod.fst := by
  have step : ∀ (M : Machine OracleSpec.empty E) (s₀ : M.State),
      (Machine.closeEval (M.runFrom (OracleComp.query (spec := probOracleSpec E) (.inr q₀) >>=
        cont) s₀)).map Prod.fst =
        ((Machine.closeEval ((M.handle q₀).run s₀)).map Prod.fst).bind fun a =>
          (Machine.closeEval (M.runFrom (cont a) s₀)).map Prod.fst := fun M s₀ => by
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    dsimp only [Function.comp_apply]
    rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ (hc y.1) y.2 s₀
  rw [step M₁ s₁₀, step M₂ s₂₀, h1]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ (hc a) s₁₀ s₂₀

/-- Helper for `1`-query minimality: two pure-init closed machines whose single-query marginals
agree induce identical distributions on every `1`-external-query program (even with arbitrary
private coins). -/
private theorem eval_run_eq_of_probQueryBounded_one {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁₀ : M₁.State) (s₂₀ : M₂.State)
    (hi₁ : M₁.init = pure s₁₀) (hi₂ : M₂.init = pure s₂₀)
    (h1 : ∀ q,
      (Machine.closeEval ((M₁.handle q).run s₁₀)).map Prod.fst =
        (Machine.closeEval ((M₂.handle q).run s₂₀)).map Prod.fst)
    {α : Type} (prog : ProbOracleComp E α) (hp : ProbOracleComp.IsQueryBounded prog 1) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  have hrun : ∀ {m : ℕ} {p : ProbOracleComp E α},
      ProbOracleComp.IsQueryBounded p m → m ≤ 1 →
      (Machine.closeEval (M₁.runFrom p s₁₀)).map Prod.fst =
        (Machine.closeEval (M₂.runFrom p s₂₀)).map Prod.fst := by
    intro m p hm hle
    induction hm with
    | pure a => simp [Machine.runFrom_pure, Machine.closeEval_pure]
    | liftBind q cont m' hcont ih =>
      rcases q with k | q₀
      · dsimp only [Sum.elim, Nat.zero_add] at hle
        rw [closeEval_runFrom_liftBind_inl M₁ s₁₀ k cont,
          closeEval_runFrom_liftBind_inl M₂ s₂₀ k cont]
        exact congrArg (PMF.bind _) (funext fun r => ih r hle)
      · dsimp only [Sum.elim] at hle
        have hm0 : m' = 0 := by omega
        subst hm0
        exact closeEval_runFrom_liftBind_inr_zero M₁ M₂ s₁₀ s₂₀ q₀ cont hcont (h1 q₀)
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, hi₁, hi₂,
    ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind]
  exact hrun hp le_rfl

private theorem probQueryBounded_of_withinCalls {ιE : Type} {E : ιE → Type} {α : Type}
    {p : ProbOracleComp E α} {m : ℕ} (h : OracleComp.IsQueryBounded p m) :
    ProbOracleComp.IsQueryBounded p m := by
  induction h with
  | pure a n => exact OracleComp.IsCostBounded.pure a n
  | liftBind q cont m' _ ih =>
    rcases q with k | q₀
    · exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec E) (.inl k)).bind ih).mono
        (by dsimp [Sum.elim]; omega)
    · exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec E) (.inr q₀)).bind ih).mono
        (by dsimp [Sum.elim]; omega)

/-- Query minimality (`q = 1`): every `1`-query program (`OracleComp.IsQueryBounded prog 1`) has
exact advantage `0` between `localProgROSetup` and `localProgRODriftSetup`. -/
theorem localProgROProto_drift_ssp_within_one_eq_zero [DecidableEq Val]
    (x₀ : X) (v₀ : Val) (f : Val → Val)
    (κ : ℕ) (C : Finset (Fin 1)) (prog : ProbOracleComp (fun _ : X => Val) Bool)
    (hprog : OracleComp.IsQueryBounded prog 1) :
    Game.advantage ((localProgROSetup X Val κ C).run prog).eval
      ((localProgRODriftSetup X Val x₀ v₀ f κ C).run prog).eval = 0 := by
  have heq := eval_run_eq_of_probQueryBounded_one
    (localProgROSetup X Val κ C) (localProgRODriftSetup X Val x₀ v₀ f κ C)
    empty empty rfl rfl (fun x => ?_) prog (probQueryBounded_of_withinCalls hprog)
  · rw [heq, Game.advantage_self]
  · dsimp only [localProgROSetup, localProgRODriftSetup, StateT.run, read, empty]
    simp only [Machine.closeEval_sample, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    have hlhs : PMF.map (Prod.fst ∘ fun v : Val =>
        (v, ({ cells := (Function.update (fun _ _ => none) ()
          (Function.update (fun _ => none) x (some v))) } :
          State (X := X) Unit (fun _ => Val)))) (PMF.uniformOfFintype Val) =
        PMF.uniformOfFintype Val := PMF.map_id _
    rw [hlhs]
    symm
    refine (congrArg (fun g => (PMF.uniformOfFintype Val).bind g) (funext fun v => ?_)).trans
      (PMF.bind_pure _)
    by_cases hv : x = x₀ ∧ v = v₀
    · simp [hv, commit, patch, ProbComp.eval_pure, PMF.pure_map]
    · simp [hv, ProbComp.eval_pure, PMF.pure_map]

/-- Minimal `2`-query distinguisher on `1`-party plain UC querying party `(0, x₀)` twice and
checking whether both digests agree. -/
@[expose] def localProgRODriftCheckEnv [DecidableEq Val] {AdvQ AdvR : Type} (x₀ : X) :
    Environment 1 X Val AdvQ AdvR := fun _ _ => do
  let r₁ ← ProbOracleComp.query (spec := execSpec 1 X Val AdvQ AdvR) (.inl ((0 : Fin 1), x₀))
  let r₂ ← ProbOracleComp.query (spec := execSpec 1 X Val AdvQ AdvR) (.inl ((0 : Fin 1), x₀))
  return decide (r₁ = r₂)

private theorem eval_exec_localProgROProto_check [DecidableEq Val] {AdvQ AdvR : Type} (x₀ : X)
    (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (localProgROProto X Val) A ∅ (localProgRODriftCheckEnv X Val x₀) κ z).eval =
      PMF.pure true := by
  let M := execMachine (localProgROProto X Val) A κ ∅
  have hinit : M.init.eval =
      (A κ ∅).init.eval.bind fun sA => PMF.pure (sA, (PUnit.unit, empty)) := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, localProgROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, localProgROFront,
      localProgROSetup]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  have hbody (sA : (A κ ∅).State) :
      (Machine.closeEval (M.runFrom (localProgRODriftCheckEnv X Val x₀ κ z)
        (sA, (PUnit.unit, empty)))).map Prod.fst = PMF.pure true := by
    dsimp only [localProgRODriftCheckEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have h1 :
        (M.handle (.inl ((0 : Fin 1), x₀))).run (sA, (PUnit.unit, empty)) =
          (fun p => (some p.1, (sA, (PUnit.unit, p.2)))) <$>
            ProbOracleComp.sample (read (X := X) (V := fun _ : X => Val) () x₀ empty) := by
      dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        localProgROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
        localProgROFront, localProgROSetup]
      simp only [Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift, Machine.runFrom_map,
        Machine.runFrom_query, bind_pure_comp, Functor.map_map]
      rfl
    erw [h1, bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample]
    rw [read, empty, ProbComp.eval_map, ProbComp.eval_uniform]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype Val) (PMF.pure true)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    let s1 : State (X := X) Unit (fun _ => Val) :=
      { cells := Function.update (fun _ _ => none) ()
          (Function.update (fun _ => none) x₀ (some v)) }
    have hhit : s1.cells () x₀ = some v := by simp [s1]
    have h2 :
        (M.handle (.inl ((0 : Fin 1), x₀))).run (sA, (PUnit.unit, s1)) =
          pure (some v, (sA, (PUnit.unit, s1))) := by
      dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        localProgROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
        localProgROFront, localProgROSetup]
      simp only [Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift, Machine.runFrom_map,
        Machine.runFrom_query, bind_pure_comp, Functor.map_map,
        Prod.map_apply, read_hit () x₀ s1 v hhit, ProbOracleComp.sample_pure, map_pure]
      rfl
    erw [h2, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind _ = _
  erw [hinit, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun sA _ => ?_).trans (PMF.bind_const _ _)
  erw [PMF.pure_bind]
  exact hbody sA

private theorem closeEval_execMachine_drift_handle [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (v₀ : Val) (f : Val → Val)
    (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (κ : ℕ)
    (sS : (S κ ∅).State) (s : State (X := X) Unit (fun _ => Val)) :
    Machine.closeEval (((execMachine (localProgRODriftProto X Val x₀ v₀ f) S κ ∅).handle
        (.inl ((0 : Fin 1), x₀))).run (sS, (PUnit.unit, s))) =
      ((Machine.closeEval (((localProgRODriftSetup X Val x₀ v₀ f κ ∅).handle x₀).run s)).map
        fun y => (some y.1, (sS, (PUnit.unit, y.2)))) := by
  change Machine.closeEval
    ((((liftAdversary (S κ ∅)).comp
      (corruptRouter ∅ (localProgRODriftProto X Val x₀ v₀ f κ ∅))).handle
        (.inl ((0 : Fin 1), x₀))).run (sS, (PUnit.unit, s))) = _
  erw [Machine.closeEval_comp_handle]
  dsimp only [liftAdversary, Machine.liftRight, StateT.run, StateT.lift]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  dsimp only [corruptRouter]
  simp only [Finset.notMem_empty, ↓reduceIte, Machine.runFrom_pure]
  erw [Machine.closeEval_bind]
  dsimp only [localProgRODriftProto, HybridFunctionality.close]
  erw [Machine.closeEval_comp_handle]
  dsimp only [HybridFunctionality.toMachine, localProgROFront, protocolSpec, StateT.run,
    StateT.lift]
  erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query]
  simp only [Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_bind,
    Machine.closeEval_pure]
  erw [PMF.map_bind, PMF.bind_bind]
  simp only [PMF.pure_map]
  erw [PMF.bind_map]
  simp only [Function.comp_def, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  erw [PMF.pure_bind]
  rfl

private theorem eval_exec_localProgRODrift_check [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (v₀ : Val) (f : Val → Val) (hf : f v₀ ≠ v₀)
    (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (localProgRODriftProto X Val x₀ v₀ f) S ∅ (localProgRODriftCheckEnv X Val x₀) κ z).eval =
      (Probability.PMF.uniformOfFintype Val).map fun v => decide (v ≠ v₀) := by
  let M := execMachine (localProgRODriftProto X Val x₀ v₀ f) S κ ∅
  have hinit : M.init.eval =
      (S κ ∅).init.eval.bind fun sS => PMF.pure (sS, (PUnit.unit, empty)) := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, localProgRODriftProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, localProgROFront,
      localProgRODriftSetup]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  have hbody (sS : (S κ ∅).State) :
      (Machine.closeEval (M.runFrom (localProgRODriftCheckEnv X Val x₀ κ z)
        (sS, (PUnit.unit, empty)))).map Prod.fst =
        (Probability.PMF.uniformOfFintype Val).map fun v => decide (v ≠ v₀) := by
    dsimp only [localProgRODriftCheckEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    let mkState (v : Val) : State (X := X) Unit (fun _ => Val) :=
      { cells := Function.update (fun _ _ => none) ()
          (Function.update (fun _ => none) x₀ (some (if v = v₀ then f v₀ else v))) }
    have h1 :
        Machine.closeEval ((M.handle (.inl ((0 : Fin 1), x₀))).run (sS, (PUnit.unit, empty))) =
          (Probability.PMF.uniformOfFintype Val).map fun v =>
            (some v, (sS, (PUnit.unit, mkState v))) := by
      rw [closeEval_execMachine_drift_handle]
      dsimp only [localProgRODriftSetup, StateT.run, read, empty]
      erw [bind_map_left]
      simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind,
        commit, patch]
      rw [show ∀ (μ : PMF Val)
          (g : Val → Option Val × (S κ ∅).State × PUnit × State (X := X) Unit (fun _ => Val)),
          PMF.map g μ = μ.bind (fun v => PMF.pure (g v)) from fun _ _ => rfl]
      congr 1 with v : 1
      by_cases hv : v = v₀ <;> simp [hv, mkState, ProbComp.eval_pure, PMF.pure_map]
    erw [Machine.closeEval_bind, h1, PMF.map_bind, PMF.bind_map]
    congr 1 with v : 1
    erw [Function.comp_apply, Machine.runFrom_bind, Machine.runFrom_query]
    have hhit : (mkState v).cells () x₀ = some (if v = v₀ then f v₀ else v) := by simp [mkState]
    have h2 :
        Machine.closeEval
            ((M.handle (.inl ((0 : Fin 1), x₀))).run (sS, (PUnit.unit, mkState v))) =
          PMF.pure (some (if v = v₀ then f v₀ else v), (sS, (PUnit.unit, mkState v))) := by
      rw [closeEval_execMachine_drift_handle]
      dsimp only [localProgRODriftSetup, StateT.run, read]
      rw [hhit]
      erw [ProbOracleComp.sample_pure]
      simp only [Machine.closeEval_pure, PMF.pure_map]
      rfl
    erw [Machine.closeEval_bind, h2, PMF.pure_bind]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    by_cases hv : v = v₀
    · simp [hv, hf.symm]
    · simp [hv]
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind _ = _
  erw [hinit, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun sS _ => ?_).trans (PMF.bind_const _ _)
  erw [PMF.pure_bind]
  exact hbody sS

/-- Exact `< 1` sharpness witness at `2` queries: `localProgRODriftCheckEnv x₀` achieves exact
advantage `(Fintype.card Val : ℝ≥0)⁻¹` separating `localProgROProto` from `localProgRODriftProto`
at `C = ∅` against every simulator `S` whenever `f v₀ ≠ v₀`. -/
theorem localProgROProto_drift_advantage_eq [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (v₀ : Val) (f : Val → Val) (hf : f v₀ ≠ v₀)
    (A S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ f) A S ∅
        (localProgRODriftCheckEnv X Val x₀) κ z =
      (Fintype.card Val : ℝ≥0)⁻¹ := by
  rw [advantage, eval_exec_localProgROProto_check,
    eval_exec_localProgRODrift_check X Val x₀ v₀ f hf, Game.advantage_pure_true_left]
  have hfalse :
      ((Probability.PMF.uniformOfFintype Val).map fun v => decide (v ≠ v₀)) false =
        (Fintype.card Val : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single v₀]
    · simp [Probability.PMF.uniformOfFintype_apply]
    · intro v hv; simp [hv]
  rw [Game.failProbability, hfalse]
  refine ENNReal.coe_inj.mp ?_
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- Refutes any `ConcreteWitness` between `localProgROProto` and `localProgRODriftProto` with
error strictly below `(Fintype.card Val : ℝ≥0)⁻¹` whenever the empty-aux sampler test is
admitted. -/
theorem not_concreteWitness_localProgRO_drift_of_lt [DecidableEq Val]
    {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    {p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₂}
    (x₀ : X) (v₀ : Val) (f : Val → Val) (hf : f v₀ ≠ v₀)
    (A S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0} (κ : ℕ) (r : Res₁)
    (ht : p.tester κ r A ∅ (localProgRODriftCheckEnv X Val x₀) (fun _ => pure []))
    (hlt : ε κ r < (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ ConcreteWitness p t (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ f)
      A S Φ ε := by
  refine ConcreteWitness.not_of_lt κ r ∅ (localProgRODriftCheckEnv X Val x₀)
    (fun _ => pure []) ht ?_
  have hadv := localProgROProto_drift_advantage_eq X Val x₀ v₀ f hf A S κ []
  dsimp only [advantage] at hadv
  simpa only [sampled, ProbComp.eval_pure, PMF.pure_bind, hadv] using hlt

end LocalPlainUC

/-! ### Part 4: Authenticated `ProgrammableRO` Emulation, Composition & `1`-vs-`2` Separations -/

section AuthGlobalSetup

/-- Scoped dummy adversary inside `GlobalPort` that transparently relays routed network messages
without issuing any direct `GSpec` calls. -/
@[expose] def scopedDummyAdv (n : ℕ) {I Q : Type} (B : Q → Type) (D : Set I)
    (owner : I → Option (Fin n)) (NQ NR : Type) :
    ScopedAdv D owner NQ NR NQ NR B :=
  fun _ C => {
    State := PUnit
    init := pure PUnit.unit
    handle := fun q => StateT.lift (ProbOracleComp.query
      (spec := netSpec NQ NR ⊕ₒ Inside (access D owner C) B) (Sum.inl q)) }

/-- Concrete polynomial bound `1` on `scopedDummyAdv`. -/
theorem scopedDummyAdv_polyBounded (n : ℕ) {I Q : Type} (B : Q → Type) (D : Set I)
    (owner : I → Option (Fin n)) (NQ NR : Type) :
    (scopedDummyAdv n B D owner NQ NR).PolyBounded 1 := by
  intro κ C
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  dsimp only [scopedDummyAdv] at s ⊢
  change OracleComp.IsQueryBounded
    (ProbOracleComp.query (spec := netSpec NQ NR ⊕ₒ Inside (access D owner C) B) (.inl q) >>=
      fun a => pure (a, s)) 1
  refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec _) (cost := fun _ => 1)
      (Sum.inr (Sum.inl q))).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp [Sum.elim]
  omega

/-- Installing the scoped dummy adversary yields `gDummyAdversary` identically. -/
theorem routeAccess_scopedDummyAdv_eq (n : ℕ) {I Q : Type} (B : Q → Type) (D : Set I)
    (owner : I → Option (Fin n)) (NQ NR : Type) :
    routeAccess (scopedDummyAdv n B D owner NQ NR) =
      gDummyAdversary n NQ NR (Stamped I B) := by
  funext κ C
  refine congrArg (Machine.mk PUnit (pure PUnit.unit)) (funext fun q => funext fun s => ?_)
  change ProbOracleComp.simulate (onRight (netSpec NQ NR) (install (access D owner C)))
    (ProbOracleComp.query (spec := netSpec NQ NR ⊕ₒ Inside (access D owner C) B) (.inl q) >>=
      fun a => pure (a, s)) =
    ProbOracleComp.query (spec := netSpec NQ NR ⊕ₒ Stamped I B) (.inl q) >>= fun a => pure (a, s)
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  simp only [ProbOracleComp.simulate_pure, onRight]

private theorem closeEval_runFrom_eq_of_handle {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (hσ : M₁.State = M₂.State)
    (hi : M₁.init.eval.map (hσ ▸ ·) = M₂.init.eval)
    (hstep : ∀ q s,
      (Machine.closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id (hσ ▸ ·)) =
        Machine.closeEval ((M₂.handle q).run (hσ ▸ s)))
    {α : Type} (prog : ProbOracleComp E α) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  cases M₁ with | mk σ₁ i₁ hand₁ =>
  cases M₂ with | mk σ₂ i₂ hand₂ =>
  dsimp only at hσ
  subst hσ
  have hi' : i₁.eval = i₂.eval := by
    change PMF.map (fun x : σ₁ => x) i₁.eval = i₂.eval at hi
    rwa [show (fun x : σ₁ => x) = _root_.id from rfl, PMF.map_id] at hi
  have hstep' : (fun q t => Machine.closeEval ((hand₁ q).run t)) =
      fun q t => Machine.closeEval ((hand₂ q).run t) := funext fun q => funext fun t => by
    have ht := hstep q t
    change PMF.map (Prod.map _root_.id fun x : σ₁ => x)
      (Machine.closeEval ((hand₁ q).run t)) = Machine.closeEval ((hand₂ q).run t) at ht
    rwa [show (Prod.map _root_.id fun x : σ₁ => x) = (_root_.id : _ → _) from funext fun _ => rfl,
      PMF.map_id] at ht
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, hi']
  refine congrArg (PMF.bind i₂.eval) (funext fun s => ?_)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom, hstep']

private theorem isQueryBounded_sample_uniform {ιE : Type} {E : ιE → Type} (Val : Type)
    [Fintype Val] [Nonempty Val] :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := E) (ProbComp.uniform Val)) 1 := by
  rw [ProbComp.uniform]
  erw [ProbOracleComp.sample_map]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  erw [ProbOracleComp.sample_unifFin]
  exact OracleComp.IsCostBounded.query _

section AuthProtocols

variable {n : ℕ} {Sid X Val : Type}

/-- Concrete call bound `1` on `(indepTypedROFunc X Val).toGlobalProtocol`. -/
theorem indepTypedROFunc_toGlobalProtocol_isBounded [DecidableEq X] [Fintype Val] [Nonempty Val]
    {I : Type} {B : I → Type} (κ : ℕ) (C : Finset (Fin 1)) :
    ((indepTypedROFunc X Val).toGlobalProtocol (GSpec := B) κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨_, x⟩ | ⟨⟩
  · dsimp only [IdealFunctionality.toGlobalProtocol, indepTypedROFunc, StateT.run, read]
    cases s.cells () x with
    | some v =>
      erw [ProbOracleComp.sample_map, ProbOracleComp.sample_pure]
      exact OracleComp.IsCostBounded.pure _ 1
    | none =>
      rw [ProbComp.uniform]
      erw [ProbOracleComp.sample_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      erw [ProbOracleComp.sample_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      erw [ProbOracleComp.sample_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      erw [ProbOracleComp.sample_unifFin]
      exact OracleComp.IsCostBounded.query _
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Polynomial call bound `1` on `(indepTypedROFunc X Val).toGlobalProtocol`. -/
theorem indepTypedROFunc_toGlobalProtocol_polyBounded [DecidableEq X] [Fintype Val] [Nonempty Val]
    {I : Type} {B : I → Type} :
    ((indepTypedROFunc X Val).toGlobalProtocol (GSpec := B)).PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact indepTypedROFunc_toGlobalProtocol_isBounded (X := X) (Val := Val) (B := B) κ C

/-- Authenticated `ProgrammableRO` reader protocol over reserved domain `D`, forwarding each party
`i`'s queries `(i, x)` to `(.component ⟨t, some i⟩, .read t x)`. -/
@[expose] def progROReaderProto (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some i⟩, ht_party i⟩, .read t x)
          return (some (v : Val), s)
      | .inr _ => fun s => pure ((), s) }

/-- Concrete call bound `1` on `progROReaderProto`. -/
theorem progROReaderProto_isBounded (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) :
    (progROReaderProto X Val t D ht_party κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | _
  · simp only [progROReaderProto]
    exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by dsimp [Sum.elim]; omega)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Polynomial call bound `1` on `progROReaderProto`. -/
theorem progROReaderProto_polyBounded (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    (progROReaderProto X Val t D ht_party).PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact progROReaderProto_isBounded X Val t D ht_party κ C

/-- Authenticated `ProgrammableRO` controller-reinstall protocol over `D`: reads `(t, x)` using
party position `⟨t, some i⟩` and batch-reinstalls `[⟨x, v⟩]` using controller position
`⟨t, none⟩` (succeeding with `some v` iff authorized). -/
@[expose] def progROReinstallProto (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some i⟩, ht_party i⟩, .read t x)
          let ok ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, (v : Val)⟩])
          return (cond (ok : Bool) (some (v : Val)) none, s)
      | .inr _ => fun s => pure ((), s) }

/-- Concrete call bound `2` on `progROReinstallProto`. -/
theorem progROReinstallProto_isBounded (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) :
    (progROReinstallProto X Val t D ht_ctrl ht_party κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | _
  · dsimp only [progROReinstallProto, StateT.run]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono ?_
    dsimp [Sum.elim]
    omega
  · exact OracleComp.IsCostBounded.pure _ 2

/-- Polynomial call bound `2` on `progROReinstallProto`. -/
theorem progROReinstallProto_polyBounded (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    (progROReinstallProto X Val t D ht_ctrl ht_party).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  exact progROReinstallProto_isBounded X Val t D ht_ctrl ht_party κ C

private theorem commit_singleton_eq_of_read_support [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] {t : Sid} {x : X}
    {s s' : State (X := X) Sid (fun _ => Val)} {v : Val}
    (hh : (v, s') ∈ (read t x s).eval.support) :
    commit t [⟨x, v⟩] s' = s' := by
  have hcell : s'.cells t x = some v := by
    cases h : s.cells t x with
    | some w =>
      have eq : v = w ∧ s' = s := by simpa [read, h] using hh
      rw [eq.2, eq.1, h]
    | none =>
      simp only [read, h, ProbComp.eval_map, PMF.mem_support_map_iff] at hh
      obtain ⟨_, _, eq⟩ := hh
      cases eq
      simp
  cases s' with | mk cells =>
  dsimp only [commit, patch]
  congr 1
  funext u y
  rcases eq_or_ne u t with rfl | hut
  · rw [Function.update_self]
    rcases eq_or_ne y x with rfl | hyx
    · simpa [List.dlookup] using hcell.symm
    · exact Function.update_of_ne hyx _ _
  · rw [Function.update_of_ne hut]

private theorem closeEval_reinstall_body_eq_reader [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (κ : ℕ) (i : Fin n) (x : X)
    (s : State (X := X) Sid (fun _ => Val)) :
    Machine.closeEval ((resource n Sid (fun _ => Val) κ).runFrom (do
      let v ← ProbOracleComp.query
        (spec := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, some i⟩, .read t x)
      let ok ← ProbOracleComp.query
        (spec := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, none⟩, .program [⟨x, (v : Val)⟩])
      return (cond (ok : Bool) (some (v : Val)) none, ())) s) =
    Machine.closeEval ((resource n Sid (fun _ => Val) κ).runFrom (do
      let v ← ProbOracleComp.query
        (spec := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, some i⟩, .read t x)
      return (some (v : Val), ())) s) := by
  erw [Machine.runFrom_bind, Machine.runFrom_bind]
  erw [Machine.runFrom_query]
  rw [Machine.closeEval_bind, Machine.closeEval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (v, s') hh => ?_
  have hs' : ((v : Val), s') ∈ (read t x s).eval.support := by
    dsimp only [resource, StateT.run] at hh
    erw [Machine.closeEval_sample] at hh
    exact hh
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  conv_rhs => erw [Machine.runFrom_pure, Machine.closeEval_pure]
  change (PMF.pure (program (X := X) (V := fun _ : X => Val)
      (.component (⟨t, none⟩ : Position Sid n)) [⟨x, (v : Val)⟩] s')).bind
      (fun y => PMF.pure ((cond y.1 (some (v : Val)) none, ()), y.2)) =
    PMF.pure ((some (v : Val), ()), s')
  have hprog : program (X := X) (V := fun _ : X => Val)
      (.component (⟨t, none⟩ : Position Sid n)) [⟨x, (v : Val)⟩] s' = (true, s') := by
    simp only [program, commit_singleton_eq_of_read_support hs']
    rfl
  erw [hprog, PMF.pure_bind]
  rfl

private theorem simulate_inside_read_pure {n : ℕ} {X Val : Type}
    (t : Sid) (D : Set (Position Sid n)) (i : Fin n) (ht : (⟨t, some i⟩ : Position Sid n) ∈ D)
    (x : X) (s : Unit) :
    ProbOracleComp.simulate (fun r => ProbOracleComp.query (inside D r))
      (do
        let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
          (⟨⟨t, some i⟩, ht⟩, .read t x)
        return (some (v : Val), s)) =
    (do
      let v ← ProbOracleComp.query
        (spec := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, some i⟩, .read t x)
      return (some (v : Val), s)) := by
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  exact congrArg (Bind.bind _) (funext fun _ => ProbOracleComp.simulate_pure _ _)

private theorem simulate_inside_freshProg {X Val : Type} [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (x : X) (s : Unit) :
    ProbOracleComp.simulate (fun r => ProbOracleComp.query (inside D r))
      (do
        let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
          (⟨⟨t, some 0⟩, ht_party⟩, .read t x)
        let v' ← ProbOracleComp.sample (ProbComp.uniform Val)
        let _ ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
          (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, (v' : Val)⟩])
        return (some (v : Val), s)) =
    (do
      let v ← ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, some 0⟩, .read t x)
      let v' ← ProbOracleComp.sample (ProbComp.uniform Val)
      let _ ← ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, none⟩, .program [⟨x, v'⟩])
      return (some (v : Val), s)) := by
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  exact congrArg (Bind.bind _) (funext fun _ => ProbOracleComp.simulate_pure _ _)

private theorem simulate_inside_derangeProg {X Val : Type}
    (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (f : Val → Val) (x : X) (s : Unit) :
    ProbOracleComp.simulate (fun r => ProbOracleComp.query (inside D r))
      (do
        let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
          (⟨⟨t, some 0⟩, ht_party⟩, .read t x)
        let _ ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
          (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, f (v : Val)⟩])
        return (some (v : Val), s)) =
    (do
      let v ← ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, some 0⟩, .read t x)
      let _ ← ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, none⟩, .program [⟨x, f (v : Val)⟩])
      return (some (v : Val), s)) := by
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  exact congrArg (Bind.bind _) (funext fun _ => ProbOracleComp.simulate_pure _ _)

private theorem simulate_inside_pure_unit {X Val : Type} (D : Set (Position Sid 1))
    {S : Type} {s : S}
    (p : ProbOracleComp (Inside D (Reply Sid (fun _ : X => Val))) (Unit × S))
    (hp : p = pure ((), s)) :
    ProbOracleComp.simulate
      (fun r => ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) (inside D r)) p =
      pure ((), s) := by
  rw [hp]
  exact ProbOracleComp.simulate_pure _ _

private theorem closeEval_reinstall_comp_handle [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × X ⊕ RoutedNetQ n X Unit) ⊕
      Caller (Position Sid n) × Request Sid (fun _ : X => Val))
    (st : Unit × State (X := X) Sid (fun _ => Val)) :
    Machine.closeEval
        ((((shareRight (routeCorrupt C (bindTarget
          (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
          (progROReinstallProto X Val t D ht_ctrl ht_party) κ C))).comp
          (resource n Sid (fun _ => Val) κ)).handle q).run st) =
      Machine.closeEval
        ((((shareRight (routeCorrupt C (bindTarget
          (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
          (progROReaderProto X Val t D ht_party) κ C))).comp
          (resource n Sid (fun _ => Val) κ)).handle q).run st) := by
  let P₁ := bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
    (progROReinstallProto X Val t D ht_ctrl ht_party) κ C
  let P₂ := bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
    (progROReaderProto X Val t D ht_party) κ C
  rcases st with ⟨⟨⟩, s⟩
  have hpair : ∀ i x,
      Machine.closeEval ((resource n Sid (fun _ => Val) κ).runFrom
        ((P₁.handle (.inl (i, x))).run ()) s) =
      Machine.closeEval ((resource n Sid (fun _ => Val) κ).runFrom
        ((P₂.handle (.inl (i, x))).run ()) s) := fun i x => by
    dsimp only [P₁, P₂, bindTarget, progROReinstallProto, progROReaderProto, inside, StateT.run]
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      simulate_inside_read_pure t D i (ht_party i) x ()]
    conv_lhs =>
      arg 1; arg 2; arg 2; ext v
      erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      arg 2; ext ok
      erw [ProbOracleComp.simulate_pure]
    exact closeEval_reinstall_body_eq_reader (Val := Val) t κ i x s
  erw [Machine.closeEval_comp_handle, Machine.closeEval_comp_handle]
  rcases q with ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟩⟩⟩ | g
  · by_cases hi : i ∈ C
    · dsimp only [shareRight, routeCorrupt]
      simp only [hi, ↓reduceIte]
      dsimp only [Pure.pure, StateT.pure, StateT.run]
      conv_lhs => erw [Machine.runFrom_pure, Machine.closeEval_pure]
      conv_rhs => erw [Machine.runFrom_pure, Machine.closeEval_pure]
      rfl
    · dsimp only [shareRight, routeCorrupt]
      simp only [hi, ↓reduceIte]
      exact congrArg (PMF.map _) (hpair i x)
  · by_cases hi : i ∈ C
    · dsimp only [shareRight, routeCorrupt, routeNet]
      simp only [hi, ↓reduceIte]
      conv_lhs => erw [StateT.run_map, Machine.runFrom_map, Machine.closeEval_map]
      conv_rhs => erw [StateT.run_map, Machine.runFrom_map, Machine.closeEval_map]
      erw [hpair i x]
      rfl
    · dsimp only [shareRight, routeCorrupt, routeNet]
      simp only [hi, ↓reduceIte]
      dsimp only [Pure.pure, StateT.pure, StateT.run]
      conv_lhs => erw [Machine.runFrom_pure, Machine.closeEval_pure]
      conv_rhs => erw [Machine.runFrom_pure, Machine.closeEval_pure]
      rfl
  · rfl
  · rfl

/-- Executing `progROReinstallProto` produces the exact same joint `GlobalExec` distribution as
`progROReaderProto` for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem globalExec_progROReinstall_eq_reader [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n X Val AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)) A C Z κ z).eval =
    (GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A C Z κ z).eval := by
  let M₁ := (shareRight (routeCorrupt C (bindTarget
    (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
    (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party) κ C))).comp
    (resource n Sid (fun _ => Val) κ)
  let M₂ := (shareRight (routeCorrupt C (bindTarget
    (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
    (inside D) (progROReaderProto X Val t D ht_party) κ C))).comp
    (resource n Sid (fun _ => Val) κ)
  conv_lhs => erw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  conv_rhs => erw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  exact closeEval_runFrom_eq_of_handle M₁ M₂ rfl (by erw [PMF.map_id]; rfl)
    (fun q s => by
      erw [closeEval_reinstall_comp_handle t D ht_ctrl ht_party κ C q s, PMF.map_id]) _

/-- Zero-error authenticated dummy emulation: `progROReinstallProto` (exercising privileged
controller position `⟨t, none⟩` to reinstall each read digest) emulates `progROReaderProto`. -/
theorem progROReinstall_authEmulatesDummyWithin [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    AuthEmulatesDummyWithin (resource n Sid (fun _ => Val)) Position.party
      (progROReinstallProto X Val t D ht_ctrl ht_party)
      (progROReaderProto X Val t D ht_party) 1 (fun _ _ => 0) := by
  refine ⟨scopedDummyAdv n _ D Position.party _ _,
    scopedDummyAdv_polyBounded n _ D Position.party _ _, fun C Z _ _ κ z => ?_⟩
  rw [gAdvantage, routeAccess_scopedDummyAdv_eq,
    globalExec_progROReinstall_eq_reader t D ht_ctrl ht_party, Game.advantage_self]

/-- Concrete black-box authenticated emulation (`AuthEmulatesWithin`) of `progROReaderProto` by
`progROReinstallProto` with simulator call overhead `X * (1 + 2) + (1 + 1)` and error `0`. -/
theorem progROReinstall_authEmulatesWithin [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    AuthEmulatesWithin (resource n Sid (fun _ => Val)) Position.party
      (progROReinstallProto X Val t D ht_ctrl ht_party)
      (progROReaderProto X Val t D ht_party) (Polynomial.X * (1 + 2) + (1 + 1)) (fun _ _ _ => 0) :=
  (progROReinstall_authEmulatesDummyWithin t D ht_ctrl ht_party).emulates

/-- `Game.IndistinguishableWithin` transfer under `gWithinCalls` between `progROReinstallProto`
and `progROReaderProto` against `gDummyAdversary`. -/
theorem progROReinstall_gDummyGame_indistinguishableWithin [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    Game.IndistinguishableWithin
      (gDummyGame (resource n Sid (fun _ => Val))
        (bindTarget (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)))
      (gDummyGame (resource n Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party)))
      gWithinCalls (fun _ _ => 0) := by
  intro κ qZ test _
  change Game.advantage _ _ ≤ 0
  dsimp only [gDummyGame, gGame]
  rw [globalExec_progROReinstall_eq_reader t D ht_ctrl ht_party, Game.advantage_self]

/-- `Game.IndistinguishableWithin` transfer under `gWithinCalls` between `progROReinstallProto`
and `progROReaderProto` for every concrete adversary `A`. -/
theorem progROReinstall_gGame_indistinguishableWithin [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))) :
    Game.IndistinguishableWithin
      (gGame (resource n Sid (fun _ => Val))
        (bindTarget (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)) A)
      (gGame (resource n Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A)
      gWithinCalls (fun _ _ => 0) := by
  intro κ qZ test _
  change Game.advantage _ _ ≤ 0
  dsimp only [gGame]
  rw [globalExec_progROReinstall_eq_reader t D ht_ctrl ht_party, Game.advantage_self]

/-- Session-tree composition via `GlobalPort.AuthEmulatesWithin.compose_children`: replacing
`progROReaderProto` by `progROReinstallProto` inside any `pρ`-bounded hybrid `ρ` on sibling
session-tree branches preserves `AuthEmulatesWithin` with `0` error. -/
theorem progROReinstall_compose_children [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] {In Out NQ NR Root Label : Type}
    (t : Sid) (D E : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Val (Inside E (Reply Sid (fun _ : X => Val))))
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ)
    {p : SessionPath Root Label} {i j : Label} (path : Position Sid n → SessionPath Root Label)
    (hne : i ≠ j) (hd : Set.MapsTo path D (p.child i).subtree)
    (he : Set.MapsTo path E (p.child j).subtree) :
    AuthEmulatesWithin (resource n Sid (fun _ => Val)) Position.party
      (GlobalPort.compose ρ (progROReinstallProto X Val t D ht_ctrl ht_party))
      (GlobalPort.compose ρ (progROReaderProto X Val t D ht_party))
      (Polynomial.X * ((Polynomial.X * (1 + 2) + (1 + 1)).comp (Polynomial.X + 1) + 1 + 2) +
        ((Polynomial.X * (1 + 2) + (1 + 1)).comp (Polynomial.X + 1) + 1 + 1))
      (fun _ _ _ => 0) :=
  (progROReinstall_authEmulatesWithin t D ht_ctrl ht_party).compose_children hρ path hne hd he

/-- Session-keyed instantiation of `progROReinstall_compose_children` for two distinct session
identifiers `t₁ ≠ t₂`. -/
theorem progROReinstall_compose_sessions [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] {In Out NQ NR : Type}
    {t₁ t₂ : Sid} (htne : t₁ ≠ t₂)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Val
      (Inside {p : Position Sid n | p.sid = t₂} (Reply Sid (fun _ : X => Val))))
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) :
    AuthEmulatesWithin (resource n Sid (fun _ => Val)) Position.party
      (GlobalPort.compose ρ
        (progROReinstallProto X Val (n := n) t₁ {p : Position Sid n | p.sid = t₁} rfl fun _ => rfl))
      (GlobalPort.compose ρ
        (progROReaderProto X Val (n := n) t₁ {p : Position Sid n | p.sid = t₁} fun _ => rfl))
      (Polynomial.X * ((Polynomial.X * (1 + 2) + (1 + 1)).comp (Polynomial.X + 1) + 1 + 2) +
        ((Polynomial.X * (1 + 2) + (1 + 1)).comp (Polynomial.X + 1) + 1 + 1))
      (fun _ _ _ => 0) := by
  let base : SessionPath Unit Sid := ⟨(), []⟩
  let path : Position Sid n → SessionPath Unit Sid := fun pos => ⟨(), [pos.sid]⟩
  exact progROReinstall_compose_children (p := base) t₁ _ _ rfl (fun _ => rfl) ρ hρ path htne
    (fun pos hp => by
      have hsid : pos.sid = t₁ := hp
      rw [show path pos = base.child t₁ from by simp [path, base, SessionPath.child, hsid]]
      exact SessionPath.mem_subtree (base.child t₁))
    (fun pos hp => by
      have hsid : pos.sid = t₂ := hp
      rw [show path pos = base.child t₂ from by simp [path, base, SessionPath.child, hsid]]
      exact SessionPath.mem_subtree (base.child t₂))

end AuthProtocols

/-! #### `1`-vs-`2` Authenticated Non-Programmability & Overwrite Separations (`n = 1`) -/

section AuthSeparations

variable {Sid : Type}

/-- Authenticated `ProgrammableRO` protocol that answers party `(0, x)` from session `(t, x)`
and immediately reprograms `[⟨x, v'⟩]` with a fresh independent uniform sample `v'`. -/
@[expose] noncomputable def progROFreshProgProto (X Val : Type) [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) :
    GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some 0⟩, ht_party⟩, .read t x)
          let v' ← ProbOracleComp.sample (ProbComp.uniform Val)
          let _ ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, (v' : Val)⟩])
          return (some (v : Val), s)
      | .inr _ => fun s => pure ((), s) }

/-- Concrete call bound `3` on `progROFreshProgProto`. -/
theorem progROFreshProgProto_isBounded (X Val : Type) [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (κ : ℕ) (C : Finset (Fin 1)) :
    (progROFreshProgProto X Val t D ht_ctrl ht_party κ C).IsBounded 3 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | _
  · dsimp only [progROFreshProgProto, StateT.run]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (isQueryBounded_sample_uniform Val).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono ?_
    dsimp [Sum.elim]
    omega
  · exact OracleComp.IsCostBounded.pure _ 3

/-- Polynomial call bound `3` on `progROFreshProgProto`. -/
theorem progROFreshProgProto_polyBounded (X Val : Type) [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) :
    (progROFreshProgProto X Val t D ht_ctrl ht_party).PolyBounded 3 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  exact progROFreshProgProto_isBounded X Val t D ht_ctrl ht_party κ C

/-- Authenticated `ProgrammableRO` protocol that answers party `(0, x)` with the initial read `v`
while reprogramming `[⟨x, f v⟩]` under controller position `⟨t, none⟩`. -/
@[expose] def progRODerangeProgProto (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (f : Val → Val) :
    GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some 0⟩, ht_party⟩, .read t x)
          let _ ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, f (v : Val)⟩])
          return (some (v : Val), s)
      | .inr _ => fun s => pure ((), s) }

/-- Concrete call bound `2` on `progRODerangeProgProto`. -/
theorem progRODerangeProgProto_isBounded (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (f : Val → Val)
    (κ : ℕ) (C : Finset (Fin 1)) :
    (progRODerangeProgProto X Val t D ht_ctrl ht_party f κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | _
  · dsimp only [progRODerangeProgProto, StateT.run]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono ?_
    dsimp [Sum.elim]
    omega
  · exact OracleComp.IsCostBounded.pure _ 2

/-- Polynomial call bound `2` on `progRODerangeProgProto`. -/
theorem progRODerangeProgProto_polyBounded (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (f : Val → Val) :
    (progRODerangeProgProto X Val t D ht_ctrl ht_party f).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  exact progRODerangeProgProto_isBounded X Val t D ht_ctrl ht_party f κ C

private theorem read_empty_map_fst {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (u : Sid) (x : X) :
    (read (X := X) (V := fun _ : X => Val) u x empty).eval.map Prod.fst =
      Probability.PMF.uniformOfFintype Val := by
  dsimp only [read, empty]
  rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  exact PMF.map_id _

private theorem closeEval_shareRight_comp_handle_fst {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (D : Set (Position Sid 1))
    (π₁ π₂ : GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))))
    (C : Finset (Fin 1)) (κ : ℕ) (s₁₀ : (π₁ κ C).State) (s₂₀ : (π₂ κ C).State)
    (hnet₁ : ∀ q s, (π₁ κ C).handle (.inr q) s = pure ((), s))
    (hnet₂ : ∀ q s, (π₂ κ C).handle (.inr q) s = pure ((), s))
    (hfst : ∀ i x,
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
        ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
          (inside D) π₁ κ C).handle (.inl (i, x)) s₁₀) empty)).map (Prod.fst ∘ Prod.fst) =
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
        ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
          (inside D) π₂ κ C).handle (.inl (i, x)) s₂₀) empty)).map (Prod.fst ∘ Prod.fst))
    (q : (Fin 1 × X ⊕ RoutedNetQ 1 X Unit) ⊕
      Caller (Position Sid 1) × Request Sid (fun _ : X => Val)) :
    (Machine.closeEval
      ((((shareRight (routeCorrupt C (bindTarget
        (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) (inside D) π₁ κ C))).comp
        (resource 1 Sid (fun _ => Val) κ)).handle q).run (s₁₀, empty))).map Prod.fst =
    (Machine.closeEval
      ((((shareRight (routeCorrupt C (bindTarget
        (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) (inside D) π₂ κ C))).comp
        (resource 1 Sid (fun _ => Val) κ)).handle q).run (s₂₀, empty))).map Prod.fst := by
  erw [Machine.closeEval_comp_handle, Machine.closeEval_comp_handle, PMF.map_comp, PMF.map_comp]
  rcases q with ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | u⟩⟩ | g
  · by_cases hi : i ∈ C
    · dsimp only [shareRight, routeCorrupt]
      simp only [hi, ↓reduceIte]
      dsimp only [Pure.pure, StateT.pure, StateT.run]
      conv_lhs => erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      conv_rhs => erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
    · dsimp only [shareRight, routeCorrupt, StateT.run]
      simp only [hi, ↓reduceIte]
      erw [hfst i x]
      rfl
  · by_cases hi : i ∈ C
    · dsimp only [shareRight, routeCorrupt, routeNet]
      simp only [hi, ↓reduceIte]
      conv_lhs => erw [StateT.run_map, Machine.runFrom_map, Machine.closeEval_map]
      conv_rhs => erw [StateT.run_map, Machine.runFrom_map, Machine.closeEval_map]
      have h' := congrArg (PMF.map (Sum.inl : Option Val → Option Val ⊕ Unit)) (hfst i x)
      rw [PMF.map_comp, PMF.map_comp] at h'
      conv_lhs => erw [PMF.map_comp]
      conv_rhs => erw [PMF.map_comp]
      erw [h']
      rfl
    · dsimp only [shareRight, routeCorrupt, routeNet]
      simp only [hi, ↓reduceIte]
      dsimp only [Pure.pure, StateT.pure, StateT.run]
      conv_lhs => erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      conv_rhs => erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
  · dsimp only [shareRight, routeCorrupt, routeNet, bindTarget]
    have hp₁ := simulate_inside_pure_unit (X := X) (Val := Val) D
      ((π₁ κ C).handle (.inr u) s₁₀) (hnet₁ u s₁₀)
    have hp₂ := simulate_inside_pure_unit (X := X) (Val := Val) D
      ((π₂ κ C).handle (.inr u) s₂₀) (hnet₂ u s₂₀)
    conv_lhs => erw [StateT.run_map]; dsimp only [StateT.run]; erw [hp₁, Machine.runFrom_map,
      Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map,
      PMF.pure_map]
    conv_rhs => erw [StateT.run_map]; dsimp only [StateT.run]; erw [hp₂, Machine.runFrom_map,
      Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map,
      PMF.pure_map]
    rfl
  · dsimp only [shareRight, StateT.lift, StateT.run]
    conv_lhs => erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
    conv_rhs => erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
    rfl

private theorem gAdvantage_within_one_eq_zero_of_party_fst {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (D : Set (Position Sid 1))
    (π₁ π₂ : GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))))
    (C : Finset (Fin 1)) (κ : ℕ) (s₁₀ : (π₁ κ C).State) (s₂₀ : (π₂ κ C).State)
    (hi₁ : (π₁ κ C).init = pure s₁₀) (hi₂ : (π₂ κ C).init = pure s₂₀)
    (hnet₁ : ∀ q s, (π₁ κ C).handle (.inr q) s = pure ((), s))
    (hnet₂ : ∀ q s, (π₂ κ C).handle (.inr q) s = pure ((), s))
    (hfst : ∀ i x,
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
        ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
          (inside D) π₁ κ C).handle (.inl (i, x)) s₁₀) empty)).map (Prod.fst ∘ Prod.fst) =
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
        ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
          (inside D) π₂ κ C).handle (.inl (i, x)) s₂₀) empty)).map (Prod.fst ∘ Prod.fst))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) π₁) (bindTarget (inside D) π₂)
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  let M₁ := (shareRight (routeCorrupt C (bindTarget
    (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
    (inside D) π₁ κ C))).comp (resource 1 Sid (fun _ => Val) κ)
  let M₂ := (shareRight (routeCorrupt C (bindTarget
    (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
    (inside D) π₂ κ C))).comp (resource 1 Sid (fun _ => Val) κ)
  have h1 : ∀ q,
      (Machine.closeEval ((M₁.handle q).run (s₁₀, empty))).map Prod.fst =
        (Machine.closeEval ((M₂.handle q).run (s₂₀, empty))).map Prod.fst :=
    closeEval_shareRight_comp_handle_fst D π₁ π₂ C κ s₁₀ s₂₀ hnet₁ hnet₂ hfst
  have hi₁' : M₁.init = pure (s₁₀, empty) := by
    change ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) π₁ κ C).init >>= fun s₁ =>
      (resource 1 Sid (fun _ => Val) κ).init >>= fun s₂ => pure (s₁, s₂)) = _
    change (π₁ κ C).init >>= _ = _
    erw [hi₁, pure_bind]
    rfl
  have hi₂' : M₂.init = pure (s₂₀, empty) := by
    change ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) π₂ κ C).init >>= fun s₁ =>
      (resource 1 Sid (fun _ => Val) κ).init >>= fun s₂ => pure (s₁, s₂)) = _
    change (π₂ κ C).init >>= _ = _
    erw [hi₂, pure_bind]
    rfl
  have heq := eval_run_eq_of_probQueryBounded_one M₁ M₂ (s₁₀, empty) (s₂₀, empty)
    hi₁' hi₂' h1 _ hZ
  erw [gAdvantage, gExec_dummyAdversary, gExec_dummyAdversary,
    ← Machine.run_comp, ← Machine.run_comp]
  erw [heq, Game.advantage_self]

private theorem reader_handle_fst {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1)) (κ : ℕ) (i : Fin 1) (x : X) :
    (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
      ((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) (progROReaderProto X Val t D ht_party) κ C).handle (.inl (i, x)) ())
      empty)).map (Prod.fst ∘ Prod.fst) =
      (Probability.PMF.uniformOfFintype Val).map some := by
  dsimp only [bindTarget, progROReaderProto, inside, StateT.run]
  erw [simulate_inside_read_pure t D i (ht_party i) x ()]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map,
    Function.comp_def]
  dsimp only [resource, StateT.run]
  erw [Machine.closeEval_sample]
  rw [← read_empty_map_fst (X := X) (Val := Val) t x, PMF.map_comp]
  exact bind_pure_comp (some ∘ Prod.fst) (read (X := X) (V := fun _ : X => Val) t x empty).eval

/-- Query minimality (`q = 1`, including private coins): against `gDummyAdversary` and `resource`,
every `1`-query environment gets `0` advantage between `progROReaderProto` and
`indepTypedROFunc.toGlobalProtocol` at every static corruption set `C`. -/
theorem progRO_auth_indep_within_one_eq_zero {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_party))
      (bindTarget (inside D)
        ((indepTypedROFunc X Val).toGlobalProtocol
          (GSpec := Inside D (Reply Sid (fun _ : X => Val)))))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_party_fst D _ _ C κ () empty rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i x => ?_) Z z hZ
  rw [reader_handle_fst]
  dsimp only [bindTarget, IdealFunctionality.toGlobalProtocol, indepTypedROFunc, StateT.run]
  erw [ProbOracleComp.simulate_sample]
  erw [Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]
  simp only [PMF.map_comp, Function.comp_def, ProbComp.eval_map]
  change PMF.map some (PMF.uniformOfFintype Val) =
    PMF.map (some ∘ Prod.fst) (read (X := X) (V := fun _ : X => Val) () x empty).eval
  rw [← PMF.map_comp, read_empty_map_fst]

/-- Query minimality (`q = 1`, including private coins): every `1`-query environment gets `0`
advantage between `progROReaderProto` and `progROFreshProgProto` against `gDummyAdversary` at
every static corruption set `C`. -/
theorem progRO_auth_freshProg_within_one_eq_zero {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_all))
      (bindTarget (inside D) (progROFreshProgProto X Val t D ht_ctrl ht_party))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_party_fst D _ _ C κ () () rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i x => ?_) Z z hZ
  rw [reader_handle_fst]
  dsimp only [bindTarget, progROFreshProgProto, inside, StateT.run]
  erw [simulate_inside_freshProg t D ht_ctrl ht_party x ()]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  erw [Machine.closeEval_sample, PMF.map_bind]
  have hconst : ∀ y : Val × State (X := X) Sid (fun _ => Val),
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom (do
        let v' ← ProbOracleComp.sample (ProbComp.uniform Val)
        let _ ← ProbOracleComp.query
          (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
          (.component ⟨t, none⟩, .program [⟨x, v'⟩])
        return (some y.1, ())) y.2)).map (Prod.fst ∘ Prod.fst) = PMF.pure (some y.1) := fun y => by
    erw [Machine.runFrom_bind, Machine.runFrom_sample]
    erw [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
      PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun v' => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun a => ?_)).trans (PMF.bind_const _ _)
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  have heq :
      ((read (X := X) (V := fun _ : X => Val) t x empty).eval.bind fun y =>
        PMF.map (Prod.fst ∘ Prod.fst) (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
          (do
            let v' ← ProbOracleComp.sample (ProbComp.uniform Val)
            let _ ← ProbOracleComp.query
              (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
              (.component ⟨t, none⟩, .program [⟨x, v'⟩])
            return (some y.1, ())) y.2))) =
      PMF.map some (PMF.uniformOfFintype Val) := by
    trans ((read (X := X) (V := fun _ : X => Val) t x empty).eval.bind
        fun y => PMF.pure (some y.1))
    · exact congrArg (PMF.bind _) (funext fun y => hconst y)
    · rw [← read_empty_map_fst (X := X) (Val := Val) t x, PMF.map_comp]
      exact bind_pure_comp (some ∘ Prod.fst)
        (read (X := X) (V := fun _ : X => Val) t x empty).eval
  erw [heq]

/-- Query minimality (`q = 1`, including private coins): every `1`-query environment gets `0`
advantage between `progROReaderProto` and `progRODerangeProgProto f` against `gDummyAdversary` at
every static corruption set `C`. -/
theorem progRO_auth_derangeProg_within_one_eq_zero {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_all))
      (bindTarget (inside D) (progRODerangeProgProto X Val t D ht_ctrl ht_party f))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_party_fst D _ _ C κ () () rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i x => ?_) Z z hZ
  rw [reader_handle_fst]
  dsimp only [bindTarget, progRODerangeProgProto, inside, StateT.run]
  erw [simulate_inside_derangeProg t D ht_ctrl ht_party f x ()]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  erw [Machine.closeEval_sample, PMF.map_bind]
  have heq :
      ((read (X := X) (V := fun _ : X => Val) t x empty).eval.bind fun y =>
        PMF.map (Prod.fst ∘ Prod.fst) (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
          (do
            let _ ← ProbOracleComp.query
              (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
              (.component ⟨t, none⟩, .program [⟨x, f y.1⟩])
            return (some y.1, ())) y.2))) =
      PMF.map some (PMF.uniformOfFintype Val) := by
    trans ((read (X := X) (V := fun _ : X => Val) t x empty).eval.bind
        fun y => PMF.pure (some y.1))
    · refine congrArg (PMF.bind _) (funext fun y => ?_)
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind]
      refine (congrArg (PMF.bind _) (funext fun a => ?_)).trans (PMF.bind_const _ _)
      dsimp only [Function.comp_def]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    · rw [← read_empty_map_fst (X := X) (Val := Val) t x, PMF.map_comp]
      exact bind_pure_comp (some ∘ Prod.fst) (read (X := X) (V := fun _ : X => Val) t x empty).eval
  erw [heq]

/-- Concrete `gWithinCalls κ 1` `0`-advantage corollary between `progROReaderProto` and
`indepTypedROFunc.toGlobalProtocol` against `gDummyAdversary`. -/
theorem progRO_auth_indep_gDummyGame_within_one_eq_zero {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (κ : ℕ)
    (test : GlobalTest 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (ht : gWithinCalls κ 1 test) :
    Game.advantage
      (gDummyGame (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) test κ)
      (gDummyGame (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D)
          ((indepTypedROFunc X Val).toGlobalProtocol
            (GSpec := Inside D (Reply Sid (fun _ : X => Val))))) test κ) = 0 :=
  progRO_auth_indep_within_one_eq_zero t D ht_party test.corrupted test.env κ test.aux
    (probQueryBounded_of_withinCalls ht)

/-! ##### Exact `2`-query authenticated separations and `AuthEmulatesWithin` refutations -/

/-- Canonical `2`-query global-setup distinguisher (stamped caller interface): queries honest
party `(0, x₀)`, then reads `(t, x₀)` via `.environment`, and compares the outputs. -/
@[expose] def progROMismatchEnv (X Val : Type) [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Val AdvQ AdvR (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => do
    let r₁ ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ
        Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
      (.inl (.inl ((0 : Fin 1), x₀)))
    let r₂ ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ
        Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
      (.inr (.environment, .read t x₀))
    return decide (@Eq (Option Val) r₁ (some r₂))

/-- Application-level `2`-query distinguisher (unstamped setup interface, ready for
`AuthEmulatesWithin.application`). -/
@[expose] def progROMismatchAuthEnv (X Val : Type) [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Val AdvQ AdvR (Reply Sid (fun _ : X => Val)) :=
  fun _ _ => do
    let r₁ ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ Reply Sid (fun _ : X => Val))
      (.inl (.inl ((0 : Fin 1), x₀)))
    let r₂ ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ Reply Sid (fun _ : X => Val))
      (.inr (.read t x₀))
    return decide (@Eq (Option Val) r₁ (some r₂))

/-- `progROMismatchAuthEnv` uses at most `2` oracle calls (`GlobalEnvironment.PolyBounded 2`). -/
theorem progROMismatchAuthEnv_polyBounded {X Val : Type} [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    (progROMismatchAuthEnv X Val t x₀ (AdvQ := AdvQ) (AdvR := AdvR)).PolyBounded
      (Polynomial.C 2) := by
  intro κ z
  rw [Polynomial.eval_C]
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp [Sum.elim]
  omega

/-- Concrete `GlobalTest` bundling `C = ∅`, `progROMismatchEnv`, and empty auxiliary input. -/
@[expose] def progROMismatchTest (X Val : Type) [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    GlobalTest 1 X Val AdvQ AdvR (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) :=
  ⟨∅, progROMismatchEnv X Val t x₀, []⟩

/-- `progROMismatchTest` satisfies `gWithinCalls κ 2`. -/
theorem progROMismatchTest_withinCalls {X Val : Type} [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} (κ : ℕ) :
    gWithinCalls κ 2 (progROMismatchTest X Val t x₀ (AdvQ := AdvQ) (AdvR := AdvR)) := by
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp [Sum.elim]
  omega

private theorem bindEnv_progROMismatchAuthEnv {X Val : Type} [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    bindEnv (Prod.mk (.environment : Caller (Position Sid 1)))
        (progROMismatchAuthEnv X Val t x₀ (AdvQ := AdvQ) (AdvR := AdvR)) =
      progROMismatchEnv X Val t x₀ := by
  funext κ z
  dsimp only [bindEnv, progROMismatchAuthEnv, progROMismatchEnv, rename]
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  refine congrArg (Bind.bind _) (funext fun r₁ => ?_)
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  exact congrArg (Bind.bind _) (funext fun r₂ => ProbOracleComp.simulate_pure _ _)

private theorem link_gLiftAdversary_mismatch_env {X Val : Type} [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type}
    (A : GlobalAdversary 1 AdvQ AdvR (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (gLiftAdversary (In := X) (Out := Val) (A κ ∅)).link (progROMismatchEnv X Val t x₀ κ z) =
      (ProbOracleComp.sample (A κ ∅).init >>= fun _ => progROMismatchEnv X Val t x₀ κ z) := by
  dsimp only [Machine.link]
  refine congrArg (Bind.bind _) (funext fun sA => ?_)
  dsimp only [progROMismatchEnv]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  change Prod.fst <$> ((ProbOracleComp.query _ >>= fun a => pure (a, sA)) >>= _) = _
  erw [bind_assoc, map_bind]
  refine congrArg (Bind.bind _) (funext fun r₁ => ?_)
  erw [pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  change Prod.fst <$> ((ProbOracleComp.query _ >>= fun a => pure (a, sA)) >>= _) = _
  erw [bind_assoc, map_bind]
  refine congrArg (Bind.bind _) (funext fun r₂ => ?_)
  erw [pure_bind, Machine.runFrom_pure]
  rfl

private theorem eval_gExec_mismatch_env {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X) {AdvQ AdvR : Type}
    (π : GlobalProtocol 1 X Val Unit Unit (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (sπ₀ : (π κ ∅).State) (hi : (π κ ∅).init = pure sπ₀) :
    (GlobalExec (resource 1 Sid (fun _ => Val)) π A ∅
        (progROMismatchEnv X Val t x₀) κ z).eval =
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
        ((π κ ∅).handle (.inl ((0 : Fin 1), x₀)) sπ₀) empty)).bind fun y =>
          (read (X := X) (V := fun _ : X => Val) t x₀ y.2).eval.map
            fun r => decide (y.1.1 = some r.1) := by
  let M := (shareRight (routeCorrupt ∅ (π κ ∅))).comp (resource 1 Sid (fun _ => Val) κ)
  have hinit : M.init.eval = PMF.pure (sπ₀, empty) := by
    dsimp only [M, Machine.comp, shareRight, routeCorrupt, resource]
    erw [hi, pure_bind, ProbComp.eval_pure]
  have h1 :
      Machine.closeEval ((M.handle (.inl (.inl ((0 : Fin 1), x₀)))).run (sπ₀, empty)) =
        (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
          ((π κ ∅).handle (.inl ((0 : Fin 1), x₀)) sπ₀) empty)).map
            fun y => (y.1.1, (y.1.2, y.2)) := by
    dsimp only [M]
    erw [Machine.closeEval_comp_handle]
    dsimp only [shareRight, routeCorrupt]
    simp only [Finset.notMem_empty, ↓reduceIte]
    rfl
  have h2 (sπ : (π κ ∅).State) (sG : State (X := X) Sid (fun _ => Val)) :
      Machine.closeEval ((M.handle (.inr (.environment, .read t x₀))).run (sπ, sG)) =
        (read (X := X) (V := fun _ : X => Val) t x₀ sG).eval.map fun r => (r.1, (sπ, r.2)) := by
    dsimp only [M]
    erw [Machine.closeEval_comp_handle]
    dsimp only [shareRight, StateT.lift, StateT.run]
    conv_lhs => erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
    dsimp only [resource, StateT.run]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
    erw [Machine.closeEval_sample]
    exact (bind_pure_comp (m := PMF) (fun r => (r.1, (sπ, r.2)))
      (read (X := X) (V := fun _ : X => Val) t x₀ sG).eval)
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  change (M.run (gAbsorbAdversary ∅ A (progROMismatchEnv X Val t x₀) κ z)).eval = _
  rw [gAbsorbAdversary, link_gLiftAdversary_mismatch_env, Machine.eval_run_eq_bind_closeEval]
  erw [hinit, PMF.pure_bind, Machine.runFrom_bind, Machine.runFrom_sample]
  erw [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
    PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def, progROMismatchEnv]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, h1, PMF.map_bind,
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  erw [Function.comp_apply, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    h2 y.1.2 y.2, PMF.map_bind, PMF.bind_map]
  simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem eval_gExec_reader_mismatch {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1)) (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A ∅
        (progROMismatchEnv X Val t x₀) κ z).eval =
      PMF.pure true := by
  rw [eval_gExec_mismatch_env t x₀ _ A κ z () rfl]
  dsimp only [bindTarget, progROReaderProto, inside, StateT.run]
  erw [simulate_inside_read_pure t D 0 (ht_party 0) x₀ ()]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  dsimp only [resource, StateT.run]
  erw [Machine.closeEval_sample]
  simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun (v, s') hh => ?_).trans
    (PMF.bind_const _ _)
  have hcell : s'.cells t x₀ = some v := by
    dsimp only [read, empty] at hh
    erw [ProbComp.eval_map, PMF.mem_support_map_iff] at hh
    obtain ⟨_, _, eq⟩ := hh
    cases eq
    simp only [Function.update_self]
    rfl
  simp [read, hcell]

private noncomputable def coinEqPMF (Val : Type) [Fintype Val] [Nonempty Val] [DecidableEq Val] :
    PMF Bool :=
  (Probability.PMF.uniformOfFintype Val).bind fun v₁ =>
    (Probability.PMF.uniformOfFintype Val).map fun v₂ => decide (v₁ = v₂)

private theorem advantage_pure_true_coinEq (Val : Type) [Fintype Val] [Nonempty Val]
    [DecidableEq Val] :
    Game.advantage (PMF.pure true) (coinEqPMF Val) = 1 - (Fintype.card Val : ℝ≥0)⁻¹ := by
  rw [Game.advantage_pure_true_left, Game.failProbability]
  have htrue : coinEqPMF Val true = (Fintype.card Val : ℝ≥0∞)⁻¹ := by
    dsimp only [coinEqPMF]
    rw [PMF.bind_apply]
    have hpt : ∀ v₁ : Val,
        (Probability.PMF.uniformOfFintype Val).map (fun v₂ => decide (v₁ = v₂)) true =
          (Fintype.card Val : ℝ≥0∞)⁻¹ := fun v₁ => by
      rw [PMF.map_apply, tsum_eq_single v₁]
      · simp [Probability.PMF.uniformOfFintype_apply]
      · intro v₂ hv₂
        simp [hv₂.symm]
    simp_rw [hpt]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsum : coinEqPMF Val true + coinEqPMF Val false = 1 := by
    have h := PMF.tsum_coe (coinEqPMF Val)
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact h
  have hle : (Fintype.card Val : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
  have hne : (Fintype.card Val : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hfalse : coinEqPMF Val false = 1 - (Fintype.card Val : ℝ≥0∞)⁻¹ :=
    (ENNReal.add_sub_cancel_left hne).symm.trans (by rw [← htrue, hsum])
  rw [hfalse, ENNReal.toNNReal_sub hne]
  simp [ENNReal.toNNReal_inv]

/-- Exact `2`-query authenticated non-programmability separation (`= 1 - |Val|⁻¹`): against any
`A` and any `S` (even unbounded), `progROMismatchEnv` achieves exact advantage
`1 - (Fintype.card Val : ℝ≥0)⁻¹` separating `progROReaderProto` from `indepTypedROFunc`. -/
theorem gAdvantage_progROReader_indepTypedRO_eq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1)) (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party))
        (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol
          (GSpec := Inside D (Reply Sid (fun _ : X => Val)))))
        A S ∅ (progROMismatchEnv X Val t x₀) κ z =
      1 - (Fintype.card Val : ℝ≥0)⁻¹ := by
  rw [gAdvantage, eval_gExec_reader_mismatch,
    eval_gExec_mismatch_env t x₀ _ S κ z empty rfl]
  dsimp only [bindTarget, IdealFunctionality.toGlobalProtocol, indepTypedROFunc, StateT.run]
  erw [ProbOracleComp.simulate_sample]
  erw [Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
  dsimp only [Function.comp_def]
  have hdist :
      ((ProbComp.eval ((fun res => (some res.1, res.2)) <$>
        read (X := X) (V := fun _ : X => Val) () x₀ empty)).bind fun y =>
          (read (X := X) (V := fun _ : X => Val) t x₀ empty).eval.map
            fun r => decide (y.1 = some r.1)) =
        coinEqPMF Val := by
    rw [ProbComp.eval_map, PMF.bind_map]
    dsimp only [Function.comp_def, read, empty]
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun v₁ => ?_)
    dsimp only [Function.comp_def]
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    simp only [Function.comp_def, Option.some.injEq]
  erw [hdist, advantage_pure_true_coinEq]

private theorem freshProg_reprogram_coinEq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (κ : ℕ) (v₁ : Val) (s₁ : State (X := X) Sid (fun _ => Val)) :
    (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom (do
      let v' ← ProbOracleComp.sample (ProbComp.uniform Val)
      let _ ← ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, none⟩, .program [⟨x₀, v'⟩])
      return (some v₁, ())) s₁)).bind
      (fun y => (read (X := X) (V := fun _ : X => Val) t x₀ y.2).eval.map
        fun r => decide (y.1.1 = some r.1)) =
    (Probability.PMF.uniformOfFintype Val).map fun v₂ => decide (v₁ = v₂) := by
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  erw [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
    PMF.bind_bind]
  rw [ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun v₂ => ?_)
  dsimp only [Function.comp_apply]
  erw [PMF.pure_bind]
  have hhit : (commit (X := X) t [⟨x₀, v₂⟩] s₁).cells t x₀ = some v₂ := by simp [commit, patch]
  simp [read, hhit]

/-- Exact `2`-query active-programming separation (`= 1 - |Val|⁻¹`): `progROMismatchEnv`
achieves exact advantage `1 - (Fintype.card Val : ℝ≥0)⁻¹` between `progROReaderProto` and
`progROFreshProgProto` for every `A` and every `S`. -/
theorem gAdvantage_progROReader_freshProg_eq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_all))
        (bindTarget (inside D) (progROFreshProgProto X Val t D ht_ctrl ht_party))
        A S ∅ (progROMismatchEnv X Val t x₀) κ z =
      1 - (Fintype.card Val : ℝ≥0)⁻¹ := by
  rw [gAdvantage, eval_gExec_reader_mismatch,
    eval_gExec_mismatch_env t x₀ _ S κ z () rfl]
  dsimp only [bindTarget, progROFreshProgProto, inside, StateT.run]
  erw [simulate_inside_freshProg t D ht_ctrl ht_party x₀ ()]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  erw [Machine.closeEval_sample, PMF.bind_bind]
  conv_lhs =>
    arg 2; arg 2; ext y
    erw [freshProg_reprogram_coinEq (Val := Val) t x₀ κ y.1 y.2]
  have houter :
      ((read (X := X) (V := fun _ : X => Val) t x₀ empty).eval.bind fun y =>
        (Probability.PMF.uniformOfFintype Val).map fun v₂ => decide (y.1 = v₂)) =
      coinEqPMF Val := by
    dsimp only [read, empty, coinEqPMF]
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map]
    rfl
  erw [houter, advantage_pure_true_coinEq]

private theorem derangeProg_reprogram_false {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (f : Val → Val) (hf : ∀ v, f v ≠ v) (κ : ℕ)
    (v : Val) (s₁ : State (X := X) Sid (fun _ => Val)) :
    (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom (do
      let _ ← ProbOracleComp.query
        (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.component ⟨t, none⟩, .program [⟨x₀, f v⟩])
      return (some v, ())) s₁)).bind
      (fun y => (read (X := X) (V := fun _ : X => Val) t x₀ y.2).eval.map
        fun r => decide (y.1.1 = some r.1)) =
    PMF.pure false := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  conv_lhs =>
    arg 1; arg 2; ext a
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
  rw [PMF.bind_bind]
  conv_lhs =>
    arg 2; ext a
    rw [PMF.pure_bind]
  erw [resource_closeEval_program_eq]
  dsimp only [program]
  erw [PMF.pure_bind]
  have hhit : (commit (X := X) t [⟨x₀, f v⟩] s₁).cells t x₀ = some (f v) := by
    simp [commit, patch]
  simp [read, hhit, (hf v).symm]

/-- Exact `2`-query deterministic-overwrite separation (`= 1`): whenever `∀ v, f v ≠ v`,
`progROMismatchEnv` achieves exact advantage `1` separating `progROReaderProto` from
`progRODerangeProgProto f` for every `A` and every `S`. -/
theorem gAdvantage_progROReader_derangeProg_eq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_all))
        (bindTarget (inside D) (progRODerangeProgProto X Val t D ht_ctrl ht_party f))
        A S ∅ (progROMismatchEnv X Val t x₀) κ z = 1 := by
  rw [gAdvantage, eval_gExec_reader_mismatch,
    eval_gExec_mismatch_env t x₀ _ S κ z () rfl]
  dsimp only [bindTarget, progRODerangeProgProto, inside, StateT.run]
  erw [simulate_inside_derangeProg t D ht_ctrl ht_party f x₀ ()]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  erw [Machine.closeEval_sample, PMF.bind_bind]
  conv_lhs =>
    arg 2; arg 2; ext y
    erw [derangeProg_reprogram_false (Val := Val) t x₀ f hf κ y.1 y.2]
  rw [PMF.bind_const, Game.advantage_pure_true_left, Game.failProbability]
  simp

private theorem not_authEmulatesWithin_of_mismatch {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] [DecidableEq Val]
    (t : Sid) (x₀ : X) (D : Set (Position Sid 1))
    {π φ : GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val)))}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} {κ : ℕ} {bound : ℝ≥0}
    (hadv : ∀ S : GlobalExecAdversary 1 X Val Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
        (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))),
      gAdvantage (resource 1 Sid (fun _ : X => Val))
        (bindTarget (inside D) π) (bindTarget (inside D) φ)
        (routeAccess (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
          (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)))
        S ∅ (progROMismatchEnv X Val t x₀) κ [] = bound)
    (hlt : ε 1 (Polynomial.C 2) κ < bound) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party π φ g ε := by
  intro h
  obtain ⟨S, _, _, _, ha⟩ := h.application
    (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
      (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
    (scopedDummyAdv_polyBounded 1 (Reply Sid (fun _ : X => Val)) D Position.party
      (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
  have hle := ha ∅ (progROMismatchAuthEnv X Val t x₀) (Polynomial.C 2)
    (progROMismatchAuthEnv_polyBounded t x₀) κ []
  rw [bindEnv_progROMismatchAuthEnv, hadv (routeAccess S)] at hle
  exact not_lt_of_ge hle hlt

/-- Refutes `AuthEmulatesWithin` between `progROReaderProto` and `indepTypedROFunc` whenever
`ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem not_authEmulatesWithin_progROReader_indepTypedRO {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1)) (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROReaderProto X Val t D ht_party)
        ((indepTypedROFunc X Val).toGlobalProtocol
          (GSpec := Inside D (Reply Sid (fun _ : X => Val))))
        g ε := by
  let : DecidableEq Val := Classical.decEq Val
  let A₀ := routeAccess (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
    (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
  exact not_authEmulatesWithin_of_mismatch t x₀ D
    (fun S => gAdvantage_progROReader_indepTypedRO_eq t x₀ D ht_party A₀ S κ []) hlt

/-- Refutes `Game.IndistinguishableWithin` on `gDummyGame`/`gGame` between `progROReaderProto`
and `indepTypedROFunc` for every simulator `S` whenever `ε κ 2 < 1 - (Fintype.card Val : ℝ≥0)⁻¹`.
-/
theorem not_gIndistinguishableWithin_progROReader_indepTypedRO {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (x₀ : X) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (S : GlobalExecAdversary 1 X Val Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε κ 2 < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (gDummyGame (resource 1 Sid (fun _ : X => Val))
          (bindTarget (inside D) (progROReaderProto X Val t D ht_party)))
        (gGame (resource 1 Sid (fun _ : X => Val))
          (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol
            (GSpec := Inside D (Reply Sid (fun _ : X => Val))))) S)
        gWithinCalls ε := by
  let : DecidableEq Val := Classical.decEq Val
  intro hInd
  have hle := hInd κ 2 (progROMismatchTest X Val t x₀) (progROMismatchTest_withinCalls t x₀ κ)
  dsimp only [gDummyGame, gGame, progROMismatchTest] at hle
  erw [← gAdvantage, gAdvantage_progROReader_indepTypedRO_eq] at hle
  exact not_lt_of_ge hle hlt

/-- Refutes `AuthEmulatesWithin` (`progROReaderProto` realizing `progROFreshProgProto`) whenever
`ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem not_authEmulatesWithin_progROReader_freshProg {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROReaderProto X Val t D ht_all)
        (progROFreshProgProto X Val t D ht_ctrl ht_party) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  let A₀ := routeAccess (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
    (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
  exact not_authEmulatesWithin_of_mismatch t x₀ D
    (fun S => gAdvantage_progROReader_freshProg_eq t x₀ D ht_ctrl ht_party ht_all A₀ S κ []) hlt

/-- Refutes `AuthEmulatesWithin` (`progROFreshProgProto` realizing `progROReaderProto`) whenever
`ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem not_authEmulatesWithin_freshProg_progROReader {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROFreshProgProto X Val t D ht_ctrl ht_party)
        (progROReaderProto X Val t D ht_all) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  let A₀ := routeAccess (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
    (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
  exact not_authEmulatesWithin_of_mismatch t x₀ D (fun S => by
    erw [gAdvantage, Game.advantage_comm, ← gAdvantage,
      gAdvantage_progROReader_freshProg_eq t x₀ D ht_ctrl ht_party ht_all S A₀ κ []]) hlt

/-- Refutes `AuthEmulatesWithin` (`progROReaderProto` realizing `progRODerangeProgProto f`)
whenever `∀ v, f v ≠ v` and `ε 1 (Polynomial.C 2) κ < 1`. -/
theorem not_authEmulatesWithin_progROReader_derangeProg {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROReaderProto X Val t D ht_all)
        (progRODerangeProgProto X Val t D ht_ctrl ht_party f) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  let A₀ := routeAccess (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
    (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
  exact not_authEmulatesWithin_of_mismatch t x₀ D
    (fun S =>
      gAdvantage_progROReader_derangeProg_eq t x₀ D ht_ctrl ht_party ht_all f hf A₀ S κ [])
    hlt

/-- Refutes `AuthEmulatesWithin` (`progRODerangeProgProto f` realizing `progROReaderProto`)
whenever `∀ v, f v ≠ v` and `ε 1 (Polynomial.C 2) κ < 1`. -/
theorem not_authEmulatesWithin_derangeProg_progROReader {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (ht_all : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progRODerangeProgProto X Val t D ht_ctrl ht_party f)
        (progROReaderProto X Val t D ht_all) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  let A₀ := routeAccess (scopedDummyAdv 1 (Reply Sid (fun _ : X => Val)) D Position.party
    (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
  exact not_authEmulatesWithin_of_mismatch t x₀ D (fun S => by
    erw [gAdvantage, Game.advantage_comm, ← gAdvantage,
      gAdvantage_progROReader_derangeProg_eq t x₀ D ht_ctrl ht_party ht_all f hf S A₀ κ []]) hlt

end AuthSeparations

end AuthGlobalSetup

end Cslib.Crypto.Protocols.UC.ProgrammableRO
