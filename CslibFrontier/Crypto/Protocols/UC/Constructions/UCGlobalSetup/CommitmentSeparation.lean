/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF

/-!
# Impossibility of UC Bit Commitment with Shared Global Setup

This module lifts the plain-model Canetti–Fischlin impossibility of UC bit commitment
(`CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment`, adapting [CanettiFischlin2001],
Theorem 6) to the shared global-setup execution model (`GlobalSetup`, `GRealizes`, `GRealizesWithin`
of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`), and specializes the result unconditionally to
the standard hash-based commitment protocol `roCommitGlobal` in the shared global random oracle
model (`gRO`).

## Scope and classification

* **Adaptation and special case of known impossibilities:** In the plain model,
  [CanettiFischlin2001] (Theorem 6, ePrint 2001/055) proves that no bilateral terminating protocol
  UC-realizes $\mathcal{F}_{\mathrm{com}}$ (`fcom`). In the global-setup setting introduced by
  [CanettiDPW2007] (primary text not inspected; no theorem number is claimed from it), a shared
  global setup `G` whose interface the environment and simulator query on equal footing gives the
  simulator no interposition advantage over the environment, so the same equivocation-by-simulation
  argument carries over verbatim for every `G : GlobalSetup GSpec`.
* **Library scope:** Like `CslibFrontier/Crypto/Protocols/UC/Impossibility/Commitment.lean`, this
  module treats two-party one-commit, one-open schemes
  (`GlobalCommitmentScheme GSpec CommitMsg OpenMsg`) in this library's statistical, call-bounded,
  fixed-party, static-corruption port model (`GlobalSetup.lean`), with a single simulator family
  chosen before the environment and a constant asymptotic completeness gap
  `1 + c ≤ acceptProb G κ false + acceptProb G κ true`. General bilateral interactive protocols and
  polynomial-time ITM security remain outside scope.
* **Relation to existing global-setup separations:** `GlobalSetup.lean` already establishes the
  local-vs-global separation `not_gRealizes_coinSetup` for a single-party coin-reading protocol.
  This module establishes the two-party commitment impossibility for arbitrary global setups `G`
  (including `gRO outLen` for every `outLen : ℕ → ℕ`, with no length hypothesis) by lifting the
  two-sided `C = {1}` / `C = {0}` equivocation argument.

  The proof lifts `fcomCommittedView` and `fcomLocked` from
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/Commitment.lean` via `liftEmptyMachine GSpec`:
  - In `gCorruptReceiverEnv scheme b` (`C = {1}`), the environment runs `scheme.verify` directly
    against the shared `GSpec` port; in `gCorruptCommitterEnv S₁ b` (`C = {0}`), it runs `S₁`'s
    `b`-independent commit simulation (`gSimCommit`) and opening simulation (`gSimOpen`) directly
    against the same shared `GSpec` port.
  - Before running `G κ`, real `C = {0}` and ideal `C = {1}` reduce to the identical
    `ProbOracleComp GSpec Bool` program (`gSimulatedTranscriptGame`), giving literal `ProbComp`
    equality for **every** global setup `G`.
  - In ideal `C = {0}`, post-prefix states are either `.idle` or locked via `fcomLocked`, so ideal
    acceptance on `false` and `true` sums to at most `1`.
  - Specializing to `roCommitGlobal` (whose `PerfectlyComplete (gRO outLen)` holds for every
    `saltLen`, `outLen`, including `outLen = 0`) yields `not_gRealizesWithin_roCommitGlobal` and
    `not_gRealizes_roCommitGlobal` with no length assumption.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalCommitmentScheme`: two-party one-commit, one-open commitment
  scheme with oracle access to `GSpec`, together with `.acceptGame`, `.acceptProb`,
  `.PerfectlyComplete`, and `.toGlobalProtocol`.
* `Cslib.Crypto.Protocols.UC.gHonestCommitEnv`,
  `Cslib.Crypto.Protocols.UC.gCorruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.gCorruptCommitterEnv`: honest-completeness, corrupted-receiver, and
  corrupted-committer equivocation environments in the global-setup model.
* `Cslib.Crypto.Protocols.UC.roCommitGlobal`: hash-based global-RO bit commitment scheme.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_gExec_gHonestCommitEnv`: honest execution achieves `acceptGame`.
* `Cslib.Crypto.Protocols.UC.gExec_real_gCorruptCommitterEnv_eq_gExec_fcom_gCorruptReceiverEnv`:
  exact program equality between real `C = {0}` equivocation and ideal `C = {1}` simulation for
  every global setup `G`.
* `Cslib.Crypto.Protocols.UC.gAcceptProb_add_le_one_add_gAdvantage`: quantitative Canetti–Fischlin
  trade-off for arbitrary global setup `G`.
* `Cslib.Crypto.Protocols.UC.not_gEmulatesDummyWithin_fcom`,
  `Cslib.Crypto.Protocols.UC.not_gRealizesWithin_fcom`,
  `Cslib.Crypto.Protocols.UC.not_gRealizes_fcom`,
  `Cslib.Crypto.Protocols.UC.not_gRealizes_fcom_of_perfectlyComplete`: concrete and asymptotic
  impossibility of UC bit commitment with any shared non-programmable global setup `G`.
* `Cslib.Crypto.Protocols.UC.roCommitGlobal_perfectlyComplete`,
  `Cslib.Crypto.Protocols.UC.not_gRealizesWithin_roCommitGlobal`,
  `Cslib.Crypto.Protocols.UC.not_gRealizes_roCommitGlobal`: unconditional impossibility for
  `roCommitGlobal` under `gRO outLen` for arbitrary `saltLen` and `outLen`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: Figure 2
  ($\mathcal{F}_{\mathrm{com}}$) and Theorem 6 (impossibility in the plain model, ePrint 2001/055),
  lifted here to shared non-programmable global setups.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: setting of sessions sharing a global functionality queried directly by
  the environment (primary text not inspected; no theorem number claimed).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped NNReal ENNReal

/-! ### Global-setup routing helpers for `fcom` -/

/-- Activation equality between `routeCorrupt C (F.toGlobalProtocol κ C)` and
`liftEmptyMachine GSpec (corruptRouter C (F.toProtocol κ C))`. -/
private theorem handle_routeCorrupt_ideal_global {n : ℕ} {In Out BackQ BackR ιG : Type}
    (GSpec : ιG → Type) (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ RoutedNetQ n In BackQ) (s : F.State) :
    ((routeCorrupt C (F.toGlobalProtocol (GSpec := GSpec) κ C)).handle q).run s =
      ProbOracleComp.sample (Machine.closeProgram
        (((corruptRouter C (F.toProtocol κ C)).handle q).run s)) := by
  have h : ∀ (P : Machine GSpec (protocolSpec n In Out BackQ BackR))
      (_ : liftEmptyMachine GSpec (F.toProtocol κ C) = P) (hs : F.State = P.State),
      ((routeCorrupt C P).handle q).run (hs ▸ s) =
        hs ▸ (ProbOracleComp.sample (spec := GSpec) (Machine.closeProgram
          (((corruptRouter C (F.toProtocol κ C)).handle q).run s)) :
            ProbOracleComp GSpec (_ × F.State)) := by
    rintro _ rfl _
    exact handle_routeCorrupt_liftEmptyMachine GSpec C (F.toProtocol κ C) q s
  exact h _ (liftEmptyMachine_ideal_toProtocol GSpec F κ C) rfl

/-- `runFrom_shareRight_liftRightProgram` specialized to `execSpec` (definitionally
`protocolSpec`). -/
private theorem runFrom_shareRight_liftRightProgram_exec {n : ℕ} {In Out NetQ NetR ιG : Type}
    {GSpec : ιG → Type} {α : Type}
    (M : Machine GSpec (protocolSpec n In Out NetQ NetR)) (prog : ProbOracleComp GSpec α)
    (s : (shareRight M).State) :
    (shareRight M).runFrom (Machine.liftRightProgram (execSpec n In Out NetQ NetR) prog) s =
      (fun a => (a, s)) <$> prog :=
  runFrom_shareRight_liftRightProgram M prog s

/-- Pure party-port activation lifts through `(gLiftAdversary A).comp (shareRight P)`. -/
private theorem handle_gLift_comp_party {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type}
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR))
    (P : Machine GSpec (protocolSpec n In Out NetQ NetR)) (p : Fin n × In)
    (sA : A.State) (sP sP' : P.State) (r : Option Out)
    (hp : (P.handle (.inl p)).run sP = pure (r, sP')) :
    (((gLiftAdversary (n := n) (In := In) (Out := Out) A).comp (shareRight P)).handle
        (.inl (.inl p))).run (sA, sP) =
      pure (r, (sA, sP')) := by
  let sP₀ : (shareRight P).State := sP
  change Equiv.prodAssoc _ _ _ <$> (shareRight P).runFrom
      ((StateT.lift (ProbOracleComp.query
        (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) (.inl (.inl p)))).run sA) sP₀ = _
  rw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
  change Equiv.prodAssoc _ _ _ <$> (Prod.map (fun a => (a, sA)) _root_.id <$>
    ((P.handle (.inl p)).run sP)) = _
  rw [hp, map_pure, map_pure]
  rfl

/-- Pure party-port activation lifts through a closed global execution machine
`((gLiftAdversary A).comp (shareRight P)).comp G`. -/
private theorem handle_gExec_party_of_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type}
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR))
    (P : Machine GSpec (protocolSpec n In Out NetQ NetR))
    (G : Machine OracleSpec.empty GSpec) (p : Fin n × In)
    (sA : A.State) (sP sP' : P.State) (sG : G.State) (r : Option Out)
    (hp : (P.handle (.inl p)).run sP = pure (r, sP')) :
    ((((gLiftAdversary (n := n) (In := In) (Out := Out) A).comp (shareRight P)).comp G).handle
        (.inl (.inl p))).run ((sA, sP), sG) =
      pure (r, ((sA, sP'), sG)) := by
  have hinner :
      (((gLiftAdversary (n := n) (In := In) (Out := Out) A).comp (shareRight P)).handle
        (.inl (.inl p))).run ((sA, sP) : ((gLiftAdversary A).comp (shareRight P)).State) =
      pure ((r, ((sA, sP') : ((gLiftAdversary A).comp (shareRight P)).State)) :
        (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) (.inl (.inl p)) ×
          ((gLiftAdversary A).comp (shareRight P)).State) :=
    handle_gLift_comp_party A P p sA sP sP' r hp
  change Equiv.prodAssoc _ _ _ <$> G.runFrom _ sG = _
  rw [hinner, Machine.runFrom_pure, map_pure]
  rfl

/-- Sharing `GSpec` on a zero-call machine gives call budget `1`. -/
private theorem isBounded_shareRight_zero {ιG ιE : Type} {GSpec : ιG → Type} {E : ιE → Type}
    {M : Machine GSpec E} (h : M.IsBounded 0) : (shareRight M).IsBounded 1 := by
  refine ⟨h.1.mono (by omega), fun q s => ?_⟩
  cases q with
  | inl e => exact (h.2 e s).mono (by omega)
  | inr g =>
    dsimp only [shareRight] at s ⊢
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-! ### Global-setup commitment schemes and protocol compilation -/

/-- A two-party one-commit, one-open bit-commitment scheme with oracle access to a shared global
setup `GSpec`:
- `commit κ b` runs against `GSpec` to produce a commit message `c` and opening message `o`;
- `verify κ c o` runs against `GSpec` to return `some b` on acceptance and `none` on rejection. -/
structure GlobalCommitmentScheme {ιG : Type} (GSpec : ιG → Type)
    (CommitMsg OpenMsg : Type) : Type where
  /-- Committer's commit and opening algorithm with access to `GSpec`. -/
  commit : ℕ → Bool → ProbOracleComp GSpec (CommitMsg × OpenMsg)
  /-- Receiver's verification algorithm with access to `GSpec`. -/
  verify : ℕ → CommitMsg → OpenMsg → ProbOracleComp GSpec (Option Bool)

/-- A global-setup dummy-adversary simulator for a two-party commitment scheme against `fcom`. -/
abbrev GlobalCommitmentSim {ιG : Type} (GSpec : ιG → Type) (CommitMsg OpenMsg : Type) : Type 1 :=
  GlobalExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
    (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
    (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) GSpec

namespace GlobalCommitmentScheme

variable {ιG : Type} {GSpec : ιG → Type} {CommitMsg OpenMsg : Type}
  [DecidableEq CommitMsg] [DecidableEq OpenMsg]

/-- Polynomial call budgets `pC` and `pV` for `scheme.commit` and `scheme.verify`. -/
structure IsPolyBounded (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (pC pV : Polynomial ℕ) : Prop where
  /-- Every commitment to `b` at security parameter `κ` makes at most `pC.eval κ` calls. -/
  commit : ∀ κ b, OracleComp.IsQueryBounded (scheme.commit κ b) (pC.eval κ)
  /-- Every verification at security parameter `κ` makes at most `pV.eval κ` calls. -/
  verify : ∀ κ c o, OracleComp.IsQueryBounded (scheme.verify κ c o) (pV.eval κ)

/-- The standalone completeness experiment for `scheme` under global setup `G` and bit `b`: run
`commit` and `verify` sequentially against the same live `G κ` instance. -/
noncomputable def acceptGame (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (G : GlobalSetup GSpec) (κ : ℕ) (b : Bool) : Game :=
  ((G κ).run do
    let (c, o) ← scheme.commit κ b
    let res ← scheme.verify κ c o
    return decide (res = some b)).eval

/-- Probability that an honest commitment to `b` followed by an honest opening is accepted under
global setup `G` at security parameter `κ`. -/
noncomputable def acceptProb (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (G : GlobalSetup GSpec) (κ : ℕ) (b : Bool) : ℝ≥0 :=
  Game.succProbability (scheme.acceptGame G κ b)

/-- Perfect completeness under global setup `G`: honest commitments to both bits are accepted with
probability `1` at every security parameter. -/
def PerfectlyComplete (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (G : GlobalSetup GSpec) : Prop :=
  ∀ κ b, scheme.acceptProb G κ b = 1

/-- Compile a `GlobalCommitmentScheme` into a two-party `GlobalProtocol` over `GSpec`, reusing
`PlainNetQ`, `PlainNetR`, `CommitterState`, and `ReceiverState` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`. -/
def toGlobalProtocol (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg) :
    GlobalProtocol 2 CommitmentInput CommitmentOutput
      (PlainNetQ CommitMsg OpenMsg) (PlainNetR CommitMsg OpenMsg) GSpec := fun κ C => {
  State := CommitterState CommitMsg OpenMsg × ReceiverState CommitMsg
  init := pure (.idle, .waiting)
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then pure (none, s)
        else match x, s.1 with
          | .commit b, .idle =>
            (fun co => (none, (.committed co.1 co.2, s.2))) <$> scheme.commit κ b
          | .openCom, .committed c o => pure (none, (.opened c o, s.2))
          | _, _ => pure (none, s)
      else
        if (1 : Fin 2) ∈ C then pure (none, s)
        else match x, s.2 with
          | .query, .waiting => pure (none, s)
          | .query, .committed _ => pure (some .receipt, s)
          | .query, .finished (some b) => pure (some (.opened b), s)
          | .query, .finished none => pure (none, s)
          | _, _ => pure (none, s)
    | .inr netQ =>
      match netQ with
      | .readCommit =>
        match s.1 with
        | .idle => pure (.commitMsg none, s)
        | .committed c _ | .opened c _ => pure (.commitMsg (some c), s)
      | .readOpen =>
        match s.1 with
        | .opened _ o => pure (.openMsg (some o), s)
        | _ => pure (.openMsg none, s)
      | .deliverCommit c =>
        match s.2 with
        | .waiting =>
          if (0 : Fin 2) ∈ C then pure (.ack, (s.1, .committed c))
          else match s.1 with
            | .committed c' _ | .opened c' _ =>
              if c = c' then pure (.ack, (s.1, .committed c)) else pure (.ack, s)
            | .idle => pure (.ack, s)
        | _ => pure (.ack, s)
      | .deliverOpen o =>
        match s.2 with
        | .committed c =>
          if (0 : Fin 2) ∈ C then
            (fun res => (.ack, (s.1, .finished res))) <$> scheme.verify κ c o
          else match s.1 with
            | .opened _ o' =>
              if o = o' then (fun res => (.ack, (s.1, .finished res))) <$> scheme.verify κ c o
              else pure (.ack, s)
            | _ => pure (.ack, s)
        | _ => pure (.ack, s) }

/-- If `scheme` has polynomial call budgets `pC` and `pV`, then `scheme.toGlobalProtocol` has
polynomial call budget `pC + pV`. -/
theorem toGlobalProtocol_polyBounded {scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg}
    {pC pV : Polynomial ℕ} (h : scheme.IsPolyBounded pC pV) :
    scheme.toGlobalProtocol.PolyBounded (pC + pV) := fun κ C => by
  rw [Polynomial.eval_add]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨s₁, s₂⟩ => ?_⟩
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  have hverify (c : CommitMsg) (o : OpenMsg) :
      OracleComp.IsQueryBounded
        ((fun res => (PlainNetR.ack (CommitMsg := CommitMsg) (OpenMsg := OpenMsg),
          (s₁, ReceiverState.finished (CommitMsg := CommitMsg) res))) <$>
          scheme.verify κ c o)
        (pC.eval κ + pV.eval κ) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr ((h.verify κ c o).mono (by omega))
  rcases q with ⟨i, x⟩ | netQ
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x <;> cases s₁] <;>
        simp only [toGlobalProtocol, StateT.run, h0, ↓reduceIte] <;>
        first
        | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((h.commit κ _).mono (by omega))
        | exact OracleComp.IsCostBounded.pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; rcases s₂ with _ | c | (_ | b) <;> cases x] <;>
        simp only [toGlobalProtocol, StateT.run, h10, h1, ↓reduceIte] <;>
        exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readCommit | readOpen => cases s₁ <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverCommit c =>
      cases s₂ <;> cases s₁ <;> simp only [toGlobalProtocol, StateT.run] <;>
        (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverOpen o =>
      cases s₂ <;> cases s₁ <;> simp only [toGlobalProtocol, StateT.run] <;>
        (try split_ifs) <;> (first | exact hverify _ _ | exact OracleComp.IsCostBounded.pure _ _)

end GlobalCommitmentScheme

/-! ### Pre-open hiding and post-commit binding of `fcom` with shared `GSpec` -/

section FcomGlobal

variable {ιG : Type} (GSpec : ιG → Type)

/-- On `C = {1}` in state `.committed b recDel`, running any network+`GSpec` program against
`shareRight (routeCorrupt {1} (fcom.toGlobalProtocol κ {1}))` factors through the bit-independent
machine `shareRight (liftEmptyMachine GSpec fcomCommittedView)`. -/
theorem runFrom_shareRight_fcom_committed (κ : ℕ) (b : Bool) {α : Type}
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)) ⊕ₒ GSpec) α)
    (recDel : Bool) :
    (shareRight (routeCorrupt ({1} : Finset (Fin 2))
        (fcom.toGlobalProtocol (GSpec := GSpec) κ {1}))).runFrom
      (liftNetWithG program) (.committed b recDel) =
      Prod.map _root_.id (.committed b) <$>
        (shareRight (liftEmptyMachine GSpec fcomCommittedView)).runFrom program recDel := by
  let M₁ : Machine GSpec
      (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)) ⊕ₒ GSpec) :=
    { State := CommitmentState
      init := (fcom.toGlobalProtocol (GSpec := GSpec) κ {1}).init
      handle
        | .inl q => (routeCorrupt ({1} : Finset (Fin 2))
            (fcom.toGlobalProtocol (GSpec := GSpec) κ {1})).handle (.inr q)
        | .inr g => StateT.lift (ProbOracleComp.query g) }
  have hlift : (shareRight (routeCorrupt ({1} : Finset (Fin 2))
      (fcom.toGlobalProtocol (GSpec := GSpec) κ {1}))).runFrom
      (liftNetWithG program) (.committed b recDel) = M₁.runFrom program (.committed b recDel) := by
    simp only [Machine.runFrom, liftNetWithG, OracleComp.interpret_interpret]
    congr 2; funext q
    rcases q with k | (nq | g)
    · simp only [OracleComp.sumHandler, OracleComp.interpret_query]; rfl
    · change OracleComp.interpret _ (OracleComp.query _) = _; rw [OracleComp.interpret_query]; rfl
    · change OracleComp.interpret _ (OracleComp.query _) = _; rw [OracleComp.interpret_query]; rfl
  rw [hlift]
  refine Machine.runFrom_map_state M₁ (shareRight (liftEmptyMachine GSpec fcomCommittedView))
    (ValComState.committed b) (fun q r => ?_) program recDel
  cases q with
  | inl nq =>
    change ((routeCorrupt ({1} : Finset (Fin 2))
      (fcom.toGlobalProtocol (GSpec := GSpec) κ {1})).handle (.inr nq)).run (.committed b r) =
      Prod.map _root_.id (ValComState.committed b) <$>
        ((liftEmptyMachine GSpec fcomCommittedView).handle nq).run r
    rw [handle_routeCorrupt_ideal_global GSpec fcom κ {1} (.inr nq) (.committed b r),
      handle_corruptRouter_fcom_committed κ b nq r, Machine.closeProgram_map,
      ProbOracleComp.sample_map]
    rfl
  | inr g =>
    dsimp only [shareRight, liftEmptyMachine, fcomCommittedView] at r ⊢
    change (StateT.lift (ProbOracleComp.query g)).run (.committed b r) =
      Prod.map _root_.id (ValComState.committed b) <$>
        (StateT.lift (ProbOracleComp.query g)).run r
    rw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, Functor.map_map]
    rfl

/-- Locked execution machine for `fcom` at `C = {0}` with global setup `G`: replaces `fcom` by
`liftEmptyMachine GSpec (fcomLocked bStar)`. -/
private def gFcomLockedMachine {AdvQ AdvR : Type} (G : GlobalSetup GSpec)
    (S₀ : GlobalExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR GSpec)
    (bStar : Bool) (κ : ℕ) :
    Machine OracleSpec.empty (execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR ⊕ₒ GSpec) :=
  ((gLiftAdversary (S₀ κ {0})).comp
    (shareRight (routeCorrupt ({0} : Finset (Fin 2))
      (liftEmptyMachine GSpec (fcomLocked bStar))))).comp (G κ)

private def gFcomExecState {AdvQ AdvR : Type} (G : GlobalSetup GSpec)
    (S₀ : GlobalExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR GSpec)
    (κ : ℕ) (st : (S₀ κ {0}).State) (sP : CommitmentState) (sG : (G κ).State) :
    (gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).State := ((st, sP), sG)

private def gFcomLockedState {AdvQ AdvR : Type} (G : GlobalSetup GSpec)
    (S₀ : GlobalExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR GSpec)
    (bStar : Bool) (κ : ℕ) (st : (S₀ κ {0}).State) (ph : CommitmentPhase) (sG : (G κ).State) :
    (gFcomLockedMachine GSpec G S₀ bStar κ).State := ((st, ph), sG)

private def gFcomLockedLift {AdvQ AdvR : Type} (G : GlobalSetup GSpec)
    (S₀ : GlobalExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR GSpec) (bStar : Bool) (κ : ℕ) :
    (gFcomLockedMachine GSpec G S₀ bStar κ).State →
      (gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).State :=
  fun s => gFcomExecState GSpec G S₀ κ s.1.1 (.active bStar s.1.2) s.2

/-- Post-commit binding of `fcom` with arbitrary shared `G`: from state `((stS₀, .active bStar ph),
sG)`, every run of `gExecMachine G fcom.toGlobalProtocol S₀ κ {0}` factors through
`gFcomLockedMachine GSpec G S₀ bStar κ`. -/
private theorem runFrom_gExecMachine_fcom_locked {AdvQ AdvR α : Type} (G : GlobalSetup GSpec)
    (S₀ : GlobalExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR GSpec)
    (bStar : Bool) (κ : ℕ)
    (program : ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR ⊕ₒ GSpec) α)
    (stS₀ : (S₀ κ {0}).State) (phase : CommitmentPhase) (sG : (G κ).State) :
    (gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).runFrom
        program (gFcomExecState GSpec G S₀ κ stS₀ (.active bStar phase) sG) =
      Prod.map _root_.id (gFcomLockedLift GSpec G S₀ bStar κ) <$>
        (gFcomLockedMachine GSpec G S₀ bStar κ).runFrom program
          (gFcomLockedState GSpec G S₀ bStar κ stS₀ phase sG) := by
  let P₁ := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    (fcom.toGlobalProtocol (GSpec := GSpec) κ {0}))
  let P₂ := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    (liftEmptyMachine GSpec (fcomLocked bStar)))
  let fP : P₂.State → P₁.State := ValComState.active bStar
  have hrc : ∀ q (ph : CommitmentPhase),
      ((routeCorrupt ({0} : Finset (Fin 2)) (fcom.toGlobalProtocol (GSpec := GSpec) κ {0})).handle
        q).run (.active bStar ph) =
      Prod.map _root_.id (ValComState.active bStar) <$>
        ((routeCorrupt ({0} : Finset (Fin 2))
          (liftEmptyMachine GSpec (fcomLocked bStar))).handle q).run ph := fun q ph => by
    have hstep := handle_corruptRouter_map_state {0} (fcom.toProtocol κ {0}) (fcomLocked bStar)
      (ValComState.active bStar) (handle_fcom_locked κ {0} bStar) q ph
    refine (handle_routeCorrupt_ideal_global GSpec fcom κ {0} q (.active bStar ph)).trans ?_
    refine (congrArg (fun p => ProbOracleComp.sample (Machine.closeProgram p)) hstep).trans ?_
    refine (congrArg ProbOracleComp.sample (Machine.closeProgram_map _ _)).trans ?_
    refine (ProbOracleComp.sample_map _ _).trans ?_
    exact congrArg (Prod.map _root_.id (ValComState.active bStar) <$> ·)
      (handle_routeCorrupt_liftEmptyMachine GSpec {0} (fcomLocked bStar) q ph).symm
  have hsr : ∀ q (ph : P₂.State),
      (P₁.handle q).run (fP ph) = Prod.map _root_.id fP <$> (P₂.handle q).run ph := fun q ph => by
    cases q with
    | inl e => exact hrc e ph
    | inr g =>
      change (StateT.lift (ProbOracleComp.query g)).run (fP ph) =
        Prod.map _root_.id fP <$> (StateT.lift (ProbOracleComp.query g)).run ph
      rw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, Functor.map_map]; rfl
  have hcomp := Machine.comp_handle_map_state (gLiftAdversary (S₀ κ {0})) P₁ P₂ fP hsr
  refine Machine.runFrom_map_state (gExecMachine G fcom.toGlobalProtocol S₀ κ {0})
    (gFcomLockedMachine GSpec G S₀ bStar κ) (gFcomLockedLift GSpec G S₀ bStar κ)
    (fun q s => ?_) program (gFcomLockedState GSpec G S₀ bStar κ stS₀ phase sG)
  rcases s with ⟨sL, sR⟩
  let fL : ((gLiftAdversary (S₀ κ {0})).comp P₂).State →
      ((gLiftAdversary (S₀ κ {0})).comp P₁).State := Prod.map _root_.id fP
  have hL : (((gLiftAdversary (S₀ κ {0})).comp P₁).handle q).run (fL sL) =
      Prod.map _root_.id fL <$>
        (((gLiftAdversary (S₀ κ {0})).comp P₂).handle q).run sL := hcomp q sL
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom
      ((((gLiftAdversary (S₀ κ {0})).comp P₁).handle q).run (fL sL)) sR =
    Prod.map _root_.id (gFcomLockedLift GSpec G S₀ bStar κ) <$>
      (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom
        ((((gLiftAdversary (S₀ κ {0})).comp P₂).handle q).run sL) sR)
  rw [hL, Machine.runFrom_map, Functor.map_map]
  symm
  refine (Functor.map_map _ _ _).trans ?_
  rfl

end FcomGlobal

/-! ### Global-setup completeness and Canetti–Fischlin attack environments -/

section GlobalEnvironments

variable {ιG : Type} {GSpec : ιG → Type} {CommitMsg OpenMsg : Type}

/-- Querying party `i` in a global-setup commitment `GlobalEnvironment`. -/
def gQueryParty {AdvQ AdvR : Type} (i : Fin 2) (x : CommitmentInput) :
    ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR ⊕ₒ GSpec)
      (Option CommitmentOutput) :=
  ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR ⊕ₒ GSpec)
    (Sum.inl (Sum.inl (i, x)))

/-- Querying the adversary in a global-setup commitment `GlobalEnvironment`. -/
def gQueryAdv {AdvQ AdvR : Type} (q : AdvQ) :
    ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR ⊕ₒ GSpec) AdvR :=
  ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput AdvQ AdvR ⊕ₒ GSpec)
    (Sum.inl (Sum.inr q))

/-- Honest-execution environment (`C = ∅`) in the global-setup model: instructs committer `0` to
commit to `b`, forwards `c` to receiver `1`, instructs committer `0` to open, forwards `o` to
receiver `1`, and checks whether receiver `1` outputs `some (.opened b)`. -/
def gHonestCommitEnv (b : Bool) :
    GlobalEnvironment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) GSpec := fun _ _ => do
  let _ ← gQueryParty 0 (.commit b)
  let r₁ ← gQueryAdv (.inr .readCommit)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← gQueryAdv (.inr (.deliverCommit c))
    let _ ← gQueryParty 0 .openCom
    let r₂ ← gQueryAdv (.inr .readOpen)
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let _ ← gQueryAdv (.inr (.deliverOpen o))
      let out ← gQueryParty 1 .query
      return decide (out = some (.opened b))
    | _ => return false
  | _ => return false

/-- **Global-setup corrupted-receiver environment (`C = {1}`):** honest committer `0` commits to
`b`, the environment reads `c`, honest committer `0` opens, the environment reads `o`, and the
environment runs `scheme.verify κ c o` **directly** against the shared `GSpec` port. -/
def gCorruptReceiverEnv (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg) (b : Bool) :
    GlobalEnvironment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) GSpec := fun κ _ => do
  let _ ← gQueryParty 0 (.commit b)
  let r₁ ← gQueryAdv (.inr .readCommit)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← gQueryParty 0 .openCom
    let r₂ ← gQueryAdv (.inr .readOpen)
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let res ← Machine.liftRightProgram _ (scheme.verify κ c o)
      return decide (res = some b)
    | _ => return false
  | _ => return false

/-- If `scheme.verify` has polynomial call budget `pV`, then `gCorruptReceiverEnv scheme b` has
polynomial call budget `pV + 4`. -/
theorem gCorruptReceiverEnv_polyBounded {scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, OracleComp.IsQueryBounded (scheme.verify κ c o) (pV.eval κ))
    (b : Bool) : (gCorruptReceiverEnv scheme b).PolyBounded (pV + 4) := fun κ _ => by
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat, gCorruptReceiverEnv, gQueryParty,
    gQueryAdv]
  have hbud : pV.eval κ + 4 = 1 + (1 + (1 + (1 + pV.eval κ))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  simp only [bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isQueryBounded_liftRightProgram _ (hV κ c o))

/-- Pre-open commit simulation of a global-setup simulator `S₁` at `C = {1}` against the
bit-independent `fcomCommittedView` while forwarding `S₁`'s `GSpec` calls to the shared `GSpec`
port. -/
def gSimCommit (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (κ : ℕ) :
    ProbOracleComp GSpec
      ((RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg) × (S₁ κ {1}).State) × Bool) := do
  let st₀ ← ProbOracleComp.sample (S₁ κ {1}).init
  (shareRight (liftEmptyMachine GSpec fcomCommittedView)).runFrom
    (((S₁ κ {1}).handle (.inr .readCommit)).run st₀) false

/-- Post-open opening simulation of `S₁` at `C = {1}` from post-commit state `(st₁, recDel₁)` when
`fcom` has opened bit `b`, forwarding `S₁`'s `GSpec` calls to the shared `GSpec` port. -/
def gSimOpen (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) :
    ProbOracleComp GSpec (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) :=
  (Prod.fst ∘ Prod.fst) <$>
    (shareRight (routeCorrupt ({1} : Finset (Fin 2))
      (fcom.toGlobalProtocol (GSpec := GSpec) κ {1}))).runFrom
      (liftNetWithG (((S₁ κ {1}).handle (.inr .readOpen)).run st₁)) (.opened b recDel₁)

/-- Budget of `gSimCommit S₁ κ` when `(S₁ κ {1}).IsBounded t`. -/
theorem isQueryBounded_gSimCommit {S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) : OracleComp.IsQueryBounded (gSimCommit S₁ κ) (3 * t) := by
  have hsr : (shareRight (liftEmptyMachine GSpec fcomCommittedView)).IsBounded 1 :=
    isBounded_shareRight_zero (isBounded_liftEmptyMachine GSpec fcomCommittedView_isBounded)
  exact ((Machine.isQueryBounded_sample hS.1).bind fun st₀ =>
    Machine.isQueryBounded_runFrom hsr (hS.2 (.inr .readCommit) st₀) false).mono (by omega)

/-- Budget of `gSimOpen S₁ b κ st₁ recDel₁` when `(S₁ κ {1}).IsBounded t`. -/
theorem isQueryBounded_gSimOpen {S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (b : Bool) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) :
    OracleComp.IsQueryBounded (gSimOpen S₁ b κ st₁ recDel₁) (2 * t) := by
  have hf : (routeCorrupt ({1} : Finset (Fin 2))
      (fcom.toGlobalProtocol (GSpec := GSpec) κ {1})).IsBounded 0 := by
    rw [← liftEmptyMachine_ideal_toProtocol, routeCorrupt_liftEmptyMachine]
    exact isBounded_liftEmptyMachine GSpec (corruptRouter_fcom_isBounded κ {1})
  have hsr : (shareRight (routeCorrupt ({1} : Finset (Fin 2))
      (fcom.toGlobalProtocol (GSpec := GSpec) κ {1}))).IsBounded 1 :=
    isBounded_shareRight_zero hf
  have hlift : OracleComp.IsQueryBounded
      (liftNetWithG (n := 2) (In := CommitmentInput) (Out := CommitmentOutput)
        (((S₁ κ {1}).handle (.inr .readOpen)).run st₁)) t := by
    dsimp only [liftNetWithG]
    refine OracleComp.IsCostBounded.interpret (fun q => ?_) (hS.2 (.inr .readOpen) st₁)
    rcases q with _ | (_ | _) <;> exact OracleComp.IsCostBounded.query _
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((Machine.isQueryBounded_runFrom hsr hlift (.opened b recDel₁)).mono (by omega))

/-- First phase of the global-setup corrupted-committer environment (`C = {0}`), independent of `b`:
runs `gSimCommit S₁ κ` directly against `GSpec`, delivers `c` to honest receiver `1`, and returns
`some (st₁, recDel₁)`. -/
def gCorruptCommitterPrefix (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (κ : ℕ) :
    ProbOracleComp
      (execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) ⊕ₒ GSpec)
      (Option ((S₁ κ {1}).State × Bool)) := do
  let ((r₁, st₁), recDel₁) ← Machine.liftRightProgram _ (gSimCommit S₁ κ)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← gQueryAdv (.inr (.deliverCommit c))
    return some (st₁, recDel₁)
  | _ => return none

/-- Second phase of the global-setup corrupted-committer environment (`C = {0}`) for target bit `b`:
checks that honest receiver `1` outputs `some .receipt`, runs `gSimOpen S₁ b κ st₁ recDel₁` directly
against `GSpec`, delivers the opening `o` to receiver `1`, and tests whether receiver `1` outputs
`some (.opened b)`. -/
def gCorruptCommitterSuffix (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) :
    Option ((S₁ κ {1}).State × Bool) →
    ProbOracleComp
      (execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) ⊕ₒ GSpec) Bool
  | some (st₁, recDel₁) => do
    let recOut ← gQueryParty 1 .query
    if recOut = some .receipt then
      let r₂ ← Machine.liftRightProgram _ (gSimOpen S₁ b κ st₁ recDel₁)
      match r₂ with
      | .inr (.openMsg (some o)) =>
        let _ ← gQueryAdv (.inr (.deliverOpen o))
        let openOut ← gQueryParty 1 .query
        return decide (openOut = some (.opened b))
      | _ => return false
    else
      return false
  | none => return false

/-- **Global-setup corrupted-committer equivocation environment (`C = {0}`):** runs
`gCorruptCommitterPrefix S₁ κ` followed by `gCorruptCommitterSuffix S₁ b κ`. -/
def gCorruptCommitterEnv (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (b : Bool) :
    GlobalEnvironment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) GSpec := fun κ _ => do
  let pre ← gCorruptCommitterPrefix S₁ κ
  gCorruptCommitterSuffix S₁ b κ pre

/-- If `S₁` at `C = {1}` has polynomial call budget `pS`, then `gCorruptCommitterEnv S₁ b` has
polynomial call budget `5 * pS + 4`. -/
theorem gCorruptCommitterEnv_polyBounded {S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg}
    {pS : Polynomial ℕ} (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (b : Bool) :
    (gCorruptCommitterEnv S₁ b).PolyBounded (5 * pS + 4) := fun κ _ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, gCorruptCommitterEnv,
    gCorruptCommitterPrefix, gCorruptCommitterSuffix, gQueryParty, gQueryAdv]
  have hbud : 5 * pS.eval κ + 4 = (3 * pS.eval κ + 1) + (1 + (2 * pS.eval κ + (1 + 1))) := by omega
  rw [hbud]
  refine ((Machine.isQueryBounded_liftRightProgram _ (isQueryBounded_gSimCommit (hS κ))).bind
    fun x => ?_).bind fun pre => ?_
  · rcases x with ⟨⟨r₁, _⟩, _⟩
    rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    simp only [bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · rcases pre with _ | ⟨st₁, recDel₁⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · refine (OracleComp.IsCostBounded.query _).bind fun recOut => ?_
      split_ifs <;> try exact OracleComp.IsCostBounded.pure _ _
      refine (Machine.isQueryBounded_liftRightProgram _
        (isQueryBounded_gSimOpen (hS κ) b st₁ recDel₁)).bind fun r₂ => ?_
      rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
      refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
      simp only [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- The common `ProbOracleComp GSpec Bool` program shared by both the ideal `C = {1}` execution of
`gCorruptReceiverEnv scheme b` and the real `C = {0}` execution of `gCorruptCommitterEnv S₁ b`. -/
def gSimulatedTranscriptGame (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (b : Bool) (κ : ℕ) :
    ProbOracleComp GSpec Bool := do
  let ((r₁, st₁), recDel₁) ← gSimCommit S₁ κ
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let r₂ ← gSimOpen S₁ b κ st₁ recDel₁
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let res ← scheme.verify κ c o
      return decide (res = some b)
    | _ => return false
  | _ => return false

/-! ### Exact execution laws before closing over `G` -/

section ExactLaws

private theorem runFrom_gLift_comp_shareRight_liftRight {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR α β : Type}
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR))
    (P : Machine GSpec (protocolSpec n In Out NetQ NetR))
    (prog : ProbOracleComp GSpec α) (post : α → β)
    (sA : (gLiftAdversary (n := n) (In := In) (Out := Out) A).State)
    (sP : (shareRight P).State) :
    Prod.fst <$> ((gLiftAdversary (n := n) (In := In) (Out := Out) A).comp (shareRight P)).runFrom
        (do let res ← Machine.liftRightProgram _ prog; pure (post res)) (sA, sP) =
      (do let res ← prog; pure (post res)) := by
  have hrun : (shareRight P).runFrom (Machine.liftRightProgram _ prog) sP =
      (fun a => (a, sP)) <$> prog := runFrom_shareRight_liftRightProgram P prog sP
  have hA : (gLiftAdversary (n := n) (In := In) (Out := Out) A).runFrom
      (Machine.liftRightProgram _ prog) sA =
      (fun a => (a, sA)) <$> Machine.liftRightProgram _ prog :=
    runFrom_gLiftAdversary_liftRightProgram A prog sA
  rw [bind_pure_comp, bind_pure_comp, Machine.runFrom_comp, Machine.runFrom_map]
  change Prod.fst <$> Equiv.prodAssoc _ _ _ <$>
      (shareRight P).runFrom
        (Prod.map post _root_.id <$>
          (gLiftAdversary (n := n) (In := In) (Out := Out) A).runFrom
            (Machine.liftRightProgram _ prog) sA) sP = _
  rw [hA, Machine.runFrom_map, Machine.runFrom_map, hrun]
  simp only [Functor.map_map]
  rfl

/-- In the ideal world (`C = {1}`), linking `gCorruptReceiverEnv scheme b` against `fcom` and `S₁`
produces `gSimulatedTranscriptGame scheme S₁ b κ` directly as a `ProbOracleComp GSpec Bool`. -/
private theorem link_fcom_gCorruptReceiverEnv_eq
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool) :
    ((gLiftAdversary (S₁ κ {1})).comp
        (shareRight (routeCorrupt ({1} : Finset (Fin 2))
          (fcom.toGlobalProtocol (GSpec := GSpec) κ {1})))).link
        (gCorruptReceiverEnv scheme b κ z) =
      gSimulatedTranscriptGame scheme S₁ b κ := by
  let P₁ := routeCorrupt ({1} : Finset (Fin 2)) (fcom.toGlobalProtocol (GSpec := GSpec) κ {1})
  let M₁ := (gLiftAdversary (S₁ κ {1})).comp (shareRight P₁)
  let mkSt (st : (S₁ κ {1}).State) (s : CommitmentState) : M₁.State := (st, s)
  have hinit : ProbOracleComp.sample (spec := GSpec) M₁.init =
      (fun st₀ => mkSt st₀ .idle) <$> ProbOracleComp.sample (S₁ κ {1}).init := by
    change ProbOracleComp.sample (do
      let sP ← (pure (ValComState.idle : CommitmentState) : ProbComp CommitmentState)
      let st₀ ← (S₁ κ {1}).init
      return mkSt st₀ sP) = _
    simp only [pure_bind, bind_pure_comp, ProbOracleComp.sample_map]
  have hcm (st₀ : (S₁ κ {1}).State) :
      (M₁.handle (.inl (.inl (0, .commit b)))).run (mkSt st₀ .idle) =
        pure (none, mkSt st₀ (.committed b false)) :=
    handle_gLift_comp_party (S₁ κ {1}) P₁ (0, .commit b) st₀ .idle (.committed b false) none rfl
  have hop (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) :
      (M₁.handle (.inl (.inl (0, .openCom)))).run (mkSt st₁ (.committed b recDel₁)) =
        pure (none, mkSt st₁ (.opened b recDel₁)) :=
    handle_gLift_comp_party (S₁ κ {1}) P₁ (0, .openCom) st₁ (.committed b recDel₁)
      (.opened b recDel₁) none rfl
  change M₁.link (gCorruptReceiverEnv scheme b κ z) = _
  rw [Machine.link, hinit]
  refine (bind_map_left (fun st₀ => mkSt st₀ .idle) (ProbOracleComp.sample (S₁ κ {1}).init)
    (fun s => Prod.fst <$> M₁.runFrom (gCorruptReceiverEnv scheme b κ z) s)).trans ?_
  simp only [gSimulatedTranscriptGame, gSimCommit, gSimOpen]
  refine Eq.trans ?_ (bind_assoc _ _ _).symm
  refine bind_congr fun st₀ => ?_
  simp only [gCorruptReceiverEnv, gQueryParty, gQueryAdv, Machine.runFrom_bind,
    Machine.runFrom_query, map_bind]
  rw [hcm st₀, pure_bind]
  change ((Equiv.prodAssoc _ _ _ <$> (shareRight P₁).runFrom
      (liftNetWithG (((S₁ κ {1}).handle (.inr .readCommit)).run st₀)) (.committed b false)) >>= _)
      = _
  rw [runFrom_shareRight_fcom_committed GSpec κ b _ false, Functor.map_map]
  refine (bind_map_left (fun x : (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg) ×
      (S₁ κ {1}).State) × Bool => (x.1.1, mkSt x.1.2 (.committed b x.2))) _ _).trans ?_
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨r₁, st₁⟩, recDel₁⟩
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try rfl
  simp only [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  rw [hop st₁ recDel₁, pure_bind]
  change ((Equiv.prodAssoc _ _ _ <$> (shareRight P₁).runFrom
      (liftNetWithG (((S₁ κ {1}).handle (.inr .readOpen)).run st₁)) (.opened b recDel₁)) >>= _) = _
  refine (bind_map_left (fun y : (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg) ×
      (S₁ κ {1}).State) × CommitmentState => (y.1.1, mkSt y.1.2 y.2)) _ _).trans ?_
  refine Eq.trans ?_ (bind_map_left (Prod.fst ∘ Prod.fst) _ _).symm
  refine bind_congr fun y => ?_
  rcases y with ⟨⟨r₂, st₂⟩, sP⟩
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  exact runFrom_gLift_comp_shareRight_liftRight (S₁ κ {1}) P₁ (scheme.verify κ c o)
    (fun res => decide (res = some b)) st₂ sP

/-- In the ideal world (`C = {1}`), running `gCorruptReceiverEnv scheme b` against `fcom` and
simulator `S₁` under global setup `G` equals running `gSimulatedTranscriptGame scheme S₁ b κ`
against `G κ`. -/
theorem gExec_fcom_gCorruptReceiverEnv_eq
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg) (G : GlobalSetup GSpec)
    (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool) :
    GlobalExec G fcom.toGlobalProtocol S₁ {1} (gCorruptReceiverEnv scheme b) κ z =
      (G κ).run (gSimulatedTranscriptGame scheme S₁ b κ) := by
  simp only [GlobalExec, gExecMachine, Machine.run_comp]
  rw [link_fcom_gCorruptReceiverEnv_eq]

variable [DecidableEq CommitMsg] [DecidableEq OpenMsg]

private def gProtoState (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2))
    (s₁ : CommitterState CommitMsg OpenMsg) (s₂ : ReceiverState CommitMsg) :
    (shareRight (routeCorrupt C (scheme.toGlobalProtocol κ C))).State := (s₁, s₂)

private theorem init_gProto (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (shareRight (routeCorrupt C (scheme.toGlobalProtocol κ C))).init =
      pure (gProtoState scheme κ C .idle .waiting) := rfl

private theorem handle_gProto_commit (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (b : Bool) (s₂ : ReceiverState CommitMsg) :
    ((shareRight (routeCorrupt C (scheme.toGlobalProtocol κ C))).handle
        (.inl (.inl (0, .commit b)))).run (gProtoState scheme κ C .idle s₂) =
      (fun co => (none, gProtoState scheme κ C (.committed co.1 co.2) s₂)) <$>
        scheme.commit κ b := by
  dsimp only [shareRight, routeCorrupt, GlobalCommitmentScheme.toGlobalProtocol, gProtoState,
    StateT.run]
  simp only [h0, ↓reduceIte]

private theorem handle_gProto_deliverOpen (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2)) (s₁ : CommitterState CommitMsg OpenMsg) (c : CommitMsg)
    (o : OpenMsg) (hcond : (0 : Fin 2) ∈ C ∨ ∃ c', s₁ = .opened c' o) :
    ((shareRight (routeCorrupt C (scheme.toGlobalProtocol κ C))).handle
        (.inl (.inr (.inr (.deliverOpen o))))).run (gProtoState scheme κ C s₁ (.committed c)) =
      (fun res => (.inr .ack, gProtoState scheme κ C s₁ (.finished res))) <$>
        scheme.verify κ c o := by
  let st : (scheme.toGlobalProtocol κ C).State := (s₁, .committed c)
  change (Sum.inr <$> (scheme.toGlobalProtocol κ C).handle (.inr (.deliverOpen o))).run st = _
  rw [StateT.run_map]
  dsimp only [GlobalCommitmentScheme.toGlobalProtocol, gProtoState, StateT.run, st]
  rcases hcond with h0 | ⟨c', rfl⟩
  · simp only [h0, ↓reduceIte, Functor.map_map]; rfl
  · by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [h0, ↓reduceIte, Functor.map_map] <;> rfl

private theorem handle_gProto_query_finished
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (s₁ : CommitterState CommitMsg OpenMsg) (res : Option Bool) :
    ((shareRight (routeCorrupt C (scheme.toGlobalProtocol κ C))).handle
        (.inl (.inl (1, .query)))).run (gProtoState scheme κ C s₁ (.finished res)) =
      pure (res.map ValComOutput.opened, gProtoState scheme κ C s₁ (.finished res)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [shareRight, routeCorrupt, GlobalCommitmentScheme.toGlobalProtocol, gProtoState,
    StateT.run]
  cases res <;> simp only [h10, h1, ↓reduceIte] <;> rfl

/-- With no corruptions (`C = ∅`) and `gDummyAdversary`, running `gHonestCommitEnv b` on
`scheme.toGlobalProtocol` under any global setup `G` evaluates to `scheme.acceptGame G κ b`. -/
theorem eval_gExec_gHonestCommitEnv (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (G : GlobalSetup GSpec) (b : Bool) (κ : ℕ) (z : List Bool) :
    (GlobalExec G scheme.toGlobalProtocol (gDummyAdversary 2 _ _ GSpec) ∅
        (gHonestCommitEnv b) κ z).eval =
      scheme.acceptGame G κ b := by
  rw [gExec_dummyAdversary, GlobalCommitmentScheme.acceptGame]
  refine congrArg (fun p => ((G κ).run p).eval) ?_
  simp only [Machine.link, init_gProto, gHonestCommitEnv, gQueryParty, gQueryAdv,
    Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.sample_pure, pure_bind, map_bind]
  rw [handle_gProto_commit scheme κ ∅ (Finset.notMem_empty 0), bind_map_left]
  refine bind_congr fun co => ?_
  have hrc : ((shareRight (routeCorrupt ∅ (scheme.toGlobalProtocol κ ∅))).handle
      (.inl (.inr (.inr .readCommit)))).run
      (gProtoState scheme κ ∅ (.committed co.1 co.2) .waiting) =
      pure (.inr (.commitMsg (some co.1)),
        gProtoState scheme κ ∅ (.committed co.1 co.2) .waiting) := rfl
  have hro : ((shareRight (routeCorrupt ∅ (scheme.toGlobalProtocol κ ∅))).handle
      (.inl (.inr (.inr .readOpen)))).run
      (gProtoState scheme κ ∅ (.opened co.1 co.2) (.committed co.1)) =
      pure (.inr (.openMsg (some co.2)),
        gProtoState scheme κ ∅ (.opened co.1 co.2) (.committed co.1)) := rfl
  have hopen : ((shareRight (routeCorrupt ∅ (scheme.toGlobalProtocol κ ∅))).handle
      (.inl (.inl (0, .openCom)))).run (gProtoState scheme κ ∅ (.committed co.1 co.2)
        (.committed co.1)) =
      pure (none, gProtoState scheme κ ∅ (.opened co.1 co.2) (.committed co.1)) := rfl
  have hdc : ((shareRight (routeCorrupt ∅ (scheme.toGlobalProtocol κ ∅))).handle
      (.inl (.inr (.inr (.deliverCommit co.1))))).run
      (gProtoState scheme κ ∅ (.committed co.1 co.2) .waiting) =
      pure (.inr .ack, gProtoState scheme κ ∅ (.committed co.1 co.2) (.committed co.1)) := by
    let st : (scheme.toGlobalProtocol κ ∅).State := (.committed co.1 co.2, .waiting)
    change (Sum.inr <$> (scheme.toGlobalProtocol κ ∅).handle
        (.inr (.deliverCommit co.1))).run st = _
    rw [StateT.run_map]
    dsimp only [GlobalCommitmentScheme.toGlobalProtocol, gProtoState, st, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte, map_pure]
    rfl
  dsimp only
  rw [hrc, pure_bind]
  dsimp only
  simp only [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  rw [hdc, pure_bind, hopen, pure_bind, hro, pure_bind]
  dsimp only
  simp only [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  rw [handle_gProto_deliverOpen scheme κ ∅ (.opened co.1 co.2) co.1 co.2 (.inr ⟨co.1, rfl⟩),
    bind_map_left]
  refine bind_congr fun res => ?_
  rw [handle_gProto_query_finished scheme κ ∅ (Finset.notMem_empty 1)]
  simp only [pure_bind, Machine.runFrom_pure, map_pure]
  rcases res with _ | (_ | _) <;> cases b <;> rfl

/-- In the real execution with `C = {1}` and `gDummyAdversary`, `gCorruptReceiverEnv scheme b`
evaluates to `scheme.acceptGame G κ b`. -/
theorem eval_gExec_real_gCorruptReceiverEnv
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (G : GlobalSetup GSpec) (b : Bool) (κ : ℕ) (z : List Bool) :
    (GlobalExec G scheme.toGlobalProtocol (gDummyAdversary 2 _ _ GSpec) {1}
        (gCorruptReceiverEnv scheme b) κ z).eval =
      scheme.acceptGame G κ b := by
  rw [gExec_dummyAdversary, GlobalCommitmentScheme.acceptGame]
  refine congrArg (fun p => ((G κ).run p).eval) ?_
  simp only [Machine.link, init_gProto, gCorruptReceiverEnv, gQueryParty, gQueryAdv,
    Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.sample_pure, pure_bind, map_bind]
  rw [handle_gProto_commit scheme κ {1} (by decide), bind_map_left]
  refine bind_congr fun co => ?_
  have hrc : ((shareRight (routeCorrupt {1} (scheme.toGlobalProtocol κ {1}))).handle
      (.inl (.inr (.inr .readCommit)))).run
      (gProtoState scheme κ {1} (.committed co.1 co.2) .waiting) =
      pure (.inr (.commitMsg (some co.1)),
        gProtoState scheme κ {1} (.committed co.1 co.2) .waiting) := rfl
  have hopen : ((shareRight (routeCorrupt {1} (scheme.toGlobalProtocol κ {1}))).handle
      (.inl (.inl (0, .openCom)))).run (gProtoState scheme κ {1} (.committed co.1 co.2) .waiting) =
      pure (none, gProtoState scheme κ {1} (.opened co.1 co.2) .waiting) := rfl
  have hro : ((shareRight (routeCorrupt {1} (scheme.toGlobalProtocol κ {1}))).handle
      (.inl (.inr (.inr .readOpen)))).run
      (gProtoState scheme κ {1} (.opened co.1 co.2) .waiting) =
      pure (.inr (.openMsg (some co.2)),
        gProtoState scheme κ {1} (.opened co.1 co.2) .waiting) := rfl
  dsimp only
  rw [hrc, pure_bind]
  dsimp only
  simp only [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  rw [hopen, pure_bind, hro, pure_bind]
  dsimp only
  rw [bind_pure_comp, bind_pure_comp, Machine.runFrom_map, runFrom_shareRight_liftRightProgram_exec,
    Functor.map_map, Functor.map_map]
  rfl

/-- In the real world (`C = {0}`, `gDummyAdversary`), linking `gCorruptCommitterEnv S₁ b` against
`scheme.toGlobalProtocol` also produces `gSimulatedTranscriptGame scheme S₁ b κ`. -/
private theorem link_real_gCorruptCommitterEnv_eq
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool) :
    (shareRight (routeCorrupt ({0} : Finset (Fin 2)) (scheme.toGlobalProtocol κ {0}))).link
        (gCorruptCommitterEnv S₁ b κ z) =
      gSimulatedTranscriptGame scheme S₁ b κ := by
  simp only [Machine.link, init_gProto, gCorruptCommitterEnv, gCorruptCommitterPrefix,
    gSimulatedTranscriptGame, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
    map_bind]
  rw [runFrom_shareRight_liftRightProgram_exec, bind_map_left, bind_assoc]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨r₁, st₁⟩, recDel₁⟩
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try rfl
  have hdc : ((shareRight (routeCorrupt {0} (scheme.toGlobalProtocol κ {0}))).handle
      (.inl (.inr (.inr (.deliverCommit c))))).run (gProtoState scheme κ {0} .idle .waiting) =
      pure (.inr .ack, gProtoState scheme κ {0} .idle (.committed c)) := rfl
  have hq : ((shareRight (routeCorrupt {0} (scheme.toGlobalProtocol κ {0}))).handle
      (.inl (.inl (1, .query)))).run (gProtoState scheme κ {0} .idle (.committed c)) =
      pure (some .receipt, gProtoState scheme κ {0} .idle (.committed c)) := rfl
  simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query, gCorruptCommitterSuffix,
    gQueryParty, gQueryAdv]
  rw [hdc, map_pure, pure_bind]
  simp only [Prod.map_apply, _root_.id_eq]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hq, pure_bind]
  simp only [↓reduceIte, Machine.runFrom_bind, map_bind]
  rw [runFrom_shareRight_liftRightProgram_exec, bind_map_left]
  refine bind_congr fun r₂ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  simp only [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  rw [handle_gProto_deliverOpen scheme κ {0} .idle c o (.inl (by decide)), bind_map_left]
  refine Eq.trans (bind_congr fun res => ?_) (bind_pure_comp _ _)
  rw [Machine.runFrom_map, Machine.runFrom_query,
    handle_gProto_query_finished scheme κ {0} (by decide)]
  simp only [map_pure, Prod.map_apply, _root_.id_eq]
  rcases res with _ | (_ | _) <;> cases b <;> rfl

/-- **Global-Setup Man-in-the-Middle Equivocation Identity:** for every global setup `G`, the real
execution of `gCorruptCommitterEnv S₁ b` (`C = {0}`) with `gDummyAdversary` equals the ideal
execution of `gCorruptReceiverEnv scheme b` (`C = {1}`) with simulator `S₁`, as a literal equality
of `ProbComp Bool` programs. -/
theorem gExec_real_gCorruptCommitterEnv_eq_gExec_fcom_gCorruptReceiverEnv
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg)
    (G : GlobalSetup GSpec)
    (S₁ : GlobalCommitmentSim GSpec CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) (z₁ z₂ : List Bool) :
    GlobalExec G scheme.toGlobalProtocol (gDummyAdversary 2 _ _ GSpec) {0}
        (gCorruptCommitterEnv S₁ b) κ z₁ =
      GlobalExec G fcom.toGlobalProtocol S₁ {1} (gCorruptReceiverEnv scheme b) κ z₂ := by
  rw [gExec_dummyAdversary, link_real_gCorruptCommitterEnv_eq]
  simp only [GlobalExec, gExecMachine, Machine.run_comp]
  rw [link_fcom_gCorruptReceiverEnv_eq]

end ExactLaws

/-! ### Ideal-world binding bound for `gCorruptCommitterEnv` with arbitrary `G` -/

section IdealBinding

private theorem handle_gFcomLocked_query_one (G : GlobalSetup GSpec)
    (S₀ : GlobalCommitmentSim GSpec CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) (st : (S₀ κ {0}).State) (phase : CommitmentPhase) (sG : (G κ).State) :
    ((gFcomLockedMachine GSpec G S₀ bStar κ).handle (.inl (.inl (1, .query)))).run
        (gFcomLockedState GSpec G S₀ bStar κ st phase sG) =
      pure (fcomLockedReply bStar phase, gFcomLockedState GSpec G S₀ bStar κ st phase sG) :=
  handle_gExec_party_of_pure (S₀ κ {0})
    (routeCorrupt ({0} : Finset (Fin 2)) (liftEmptyMachine GSpec (fcomLocked bStar)))
    (G κ) (1, .query) st phase phase sG (fcomLockedReply bStar phase)
    (by rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> rfl)

private theorem eval_gCorruptCommitterSuffix_locked_not (G : GlobalSetup GSpec)
    (S₁ S₀ : GlobalCommitmentSim GSpec CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool)
    (stS₀ : (S₀ κ {0}).State) (phase : CommitmentPhase) (sG : (G κ).State) :
    (Prod.fst <$> Machine.closeProgram
      ((gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).runFrom
        (gCorruptCommitterSuffix S₁ (!bStar) κ (some (st₁, recDel₁)))
        (gFcomExecState GSpec G S₀ κ stS₀ (.active bStar phase) sG))).eval = PMF.pure false := by
  rw [runFrom_gExecMachine_fcom_locked GSpec G S₀ bStar κ]
  rw [Machine.closeProgram_map, Functor.map_map]
  change (Prod.fst <$> Machine.closeProgram
    ((gFcomLockedMachine GSpec G S₀ bStar κ).runFrom
      (gCorruptCommitterSuffix S₁ (!bStar) κ (some (st₁, recDel₁)))
      (gFcomLockedState GSpec G S₀ bStar κ stS₀ phase sG))).eval = PMF.pure false
  simp only [gCorruptCommitterSuffix, gQueryParty, gQueryAdv, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_gFcomLocked_query_one]
  simp only [Machine.closeProgram_pure, pure_bind]
  split_ifs with hrec <;> try rfl
  simp only [Machine.runFrom_bind, Machine.closeProgram_bind, map_bind, ProbComp.eval_bind]
  refine (bind_congr (g := fun _ => PMF.pure false) fun x => ?_).trans (PMF.bind_const _ _)
  rcases x with ⟨r₂, s₂⟩
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  simp only [bind_pure_comp, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_map,
    Machine.closeProgram_bind, Machine.closeProgram_map, map_bind, Functor.map_map,
    ProbComp.eval_bind]
  refine (bind_congr (g := fun _ => PMF.pure false) fun y => ?_).trans (PMF.bind_const _ _)
  rcases y with ⟨_, s₃⟩
  obtain ⟨st₃, ph₃, sG₃, rfl⟩ :
      ∃ st₃ ph₃ sG₃, s₃ = gFcomLockedState GSpec G S₀ bStar κ st₃ ph₃ sG₃ :=
    ⟨s₃.1.1, s₃.1.2, s₃.2, rfl⟩
  rw [handle_gFcomLocked_query_one G S₀ bStar κ st₃ ph₃ sG₃]
  simp only [Machine.closeProgram_pure, map_pure, ProbComp.eval_pure]
  rcases ph₃ with ⟨_ | _, _ | _, _ | _⟩ <;> cases bStar <;> rfl

/-- Pointwise ideal-world binding after `gCorruptCommitterPrefix`: for every intermediate state `x`,
the success probabilities of `gCorruptCommitterSuffix S₁ false` and `true` sum to at most `1`. -/
private theorem succProbability_gCorruptCommitterSuffix_add_le_one (G : GlobalSetup GSpec)
    (S₁ S₀ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (κ : ℕ)
    (x : Option ((S₁ κ {1}).State × Bool) ×
      (gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).State) :
    Game.succProbability (Prod.fst <$> Machine.closeProgram
      ((gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).runFrom
        (gCorruptCommitterSuffix S₁ false κ x.1) x.2)).eval +
    Game.succProbability (Prod.fst <$> Machine.closeProgram
      ((gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).runFrom
        (gCorruptCommitterSuffix S₁ true κ x.1) x.2)).eval ≤ 1 := by
  rcases x with ⟨_ | ⟨st₁, recDel₁⟩, st⟩
  · simp [gCorruptCommitterSuffix, Game.succProbability]
  · obtain ⟨stS₀, sP, sG, rfl⟩ :
        ∃ stS₀ sP sG, st = gFcomExecState GSpec G S₀ κ stS₀ sP sG := ⟨st.1.1, st.1.2, st.2, rfl⟩
    rcases sP with _ | ⟨bStar, phase⟩
    · have hidle : ((gExecMachine G fcom.toGlobalProtocol S₀ κ {0}).handle
          (.inl (.inl (1, .query)))).run (gFcomExecState GSpec G S₀ κ stS₀ .idle sG) =
          pure (none, gFcomExecState GSpec G S₀ κ stS₀ .idle sG) :=
        handle_gExec_party_of_pure (S₀ κ {0})
          (routeCorrupt ({0} : Finset (Fin 2)) (fcom.toGlobalProtocol (GSpec := GSpec) κ {0}))
          (G κ) (1, .query) stS₀ .idle .idle sG none rfl
      simp only [gCorruptCommitterSuffix, gQueryParty, Machine.runFrom_bind, Machine.runFrom_query]
      rw [hidle]
      simp [Game.succProbability]
    · have h := eval_gCorruptCommitterSuffix_locked_not G S₁ S₀ bStar κ st₁ recDel₁ stS₀ phase sG
      have hfalse : Game.succProbability (PMF.pure false) = 0 := by
        simp [Game.succProbability, PMF.pure_apply]
      cases bStar <;> simp only [Bool.not_false, Bool.not_true] at h <;>
        simpa only [h, hfalse, add_zero, zero_add] using Game.succProbability_le_one _

/-- **Ideal-World Binding Inequality for `gCorruptCommitterEnv`:** for every global setup `G` and
simulators `S₁`, `S₀`, the ideal success probabilities of `gCorruptCommitterEnv S₁ false` and
`gCorruptCommitterEnv S₁ true` against `fcom` sum to at most `1`. -/
theorem succProbability_gExec_fcom_gCorruptCommitterEnv_add_le_one (G : GlobalSetup GSpec)
    (S₁ S₀ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (κ : ℕ) (z₁ z₂ : List Bool) :
    Game.succProbability (GlobalExec G fcom.toGlobalProtocol S₀ {0}
        (gCorruptCommitterEnv S₁ false) κ z₁).eval +
      Game.succProbability (GlobalExec G fcom.toGlobalProtocol S₀ {0}
        (gCorruptCommitterEnv S₁ true) κ z₂).eval ≤ 1 := by
  let M₀ := gExecMachine G fcom.toGlobalProtocol S₀ κ {0}
  let preDist : PMF (Option ((S₁ κ {1}).State × Bool) × M₀.State) :=
    (M₀.init >>= fun s₀ => Machine.closeProgram (M₀.runFrom (gCorruptCommitterPrefix S₁ κ) s₀)).eval
  let sufDist (b : Bool) (x : Option ((S₁ κ {1}).State × Bool) × M₀.State) : PMF Bool :=
    (Prod.fst <$> Machine.closeProgram (M₀.runFrom (gCorruptCommitterSuffix S₁ b κ x.1) x.2)).eval
  have hexec (b : Bool) (z : List Bool) :
      (GlobalExec G fcom.toGlobalProtocol S₀ {0} (gCorruptCommitterEnv S₁ b) κ z).eval =
        preDist.bind (sufDist b) := by
    simp only [GlobalExec, Machine.run, Machine.link, gCorruptCommitterEnv, preDist, sufDist, M₀,
      Machine.runFrom_bind, Machine.closeProgram_bind, Machine.closeProgram_map,
      Machine.closeProgram_sample, map_bind, ProbComp.eval_bind, PMF.bind_bind]
  have hsum (b : Bool) : Summable (fun x => (preDist x).toReal * (sufDist b x true).toReal) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by simpa [Game.coe_succProbability] using
          NNReal.coe_le_coe.mpr (Game.succProbability_le_one (sufDist b x))))
      (Probability.PMF.summable_toReal preDist)
  have hle (x) : (sufDist false x true).toReal + (sufDist true x true).toReal ≤ 1 := by
    simpa only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability, sufDist, M₀] using
      NNReal.coe_le_coe.mpr (succProbability_gCorruptCommitterSuffix_add_le_one G S₁ S₀ κ x)
  rw [hexec false z₁, hexec true z₂, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
    Probability.PMF.bind_apply_toReal_tsum, ← (hsum false).tsum_add (hsum true)]
  calc
    ∑' x, ((preDist x).toReal * (sufDist false x true).toReal +
        (preDist x).toReal * (sufDist true x true).toReal) =
      ∑' x, (preDist x).toReal * ((sufDist false x true).toReal + (sufDist true x true).toReal) :=
      tsum_congr fun x => by ring
    _ ≤ ∑' x, (preDist x).toReal * 1 :=
      Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg)
        (Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hle x))
          (Probability.PMF.summable_toReal preDist))
        (by simpa only [mul_one] using Probability.PMF.summable_toReal preDist)
    _ = 1 := by simp [Probability.PMF.tsum_toReal]

end IdealBinding

/-! ### Quantitative trade-off and global-setup impossibility theorems -/

section Impossibility

variable [DecidableEq CommitMsg] [DecidableEq OpenMsg]

/-- **Quantitative Global-Setup Trade-Off** (lifting [CanettiFischlin2001], Theorem 6, to an
arbitrary shared non-programmable global setup `G`): the sum of honest acceptance probabilities on
`false` and `true` is bounded by `1` plus the four dummy-adversary distinguishing advantages on
`gCorruptReceiverEnv` and `gCorruptCommitterEnv`. -/
theorem gAcceptProb_add_le_one_add_gAdvantage
    (scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg) (G : GlobalSetup GSpec)
    (S₁ S₀ : GlobalCommitmentSim GSpec CommitMsg OpenMsg) (κ : ℕ) (z : List Bool) :
    scheme.acceptProb G κ false + scheme.acceptProb G κ true ≤
      1 +
      gAdvantage G scheme.toGlobalProtocol fcom.toGlobalProtocol
        (gDummyAdversary 2 _ _ GSpec) S₁ {1} (gCorruptReceiverEnv scheme false) κ z +
      gAdvantage G scheme.toGlobalProtocol fcom.toGlobalProtocol
        (gDummyAdversary 2 _ _ GSpec) S₁ {1} (gCorruptReceiverEnv scheme true) κ z +
      gAdvantage G scheme.toGlobalProtocol fcom.toGlobalProtocol
        (gDummyAdversary 2 _ _ GSpec) S₀ {0} (gCorruptCommitterEnv S₁ false) κ z +
      gAdvantage G scheme.toGlobalProtocol fcom.toGlobalProtocol
        (gDummyAdversary 2 _ _ GSpec) S₀ {0} (gCorruptCommitterEnv S₁ true) κ z := by
  have hbit (b : Bool) :
      (scheme.acceptProb G κ b : ℝ) ≤
        (Game.succProbability (GlobalExec G fcom.toGlobalProtocol S₀ {0}
          (gCorruptCommitterEnv S₁ b) κ z).eval : ℝ) +
        (gAdvantage G scheme.toGlobalProtocol fcom.toGlobalProtocol
          (gDummyAdversary 2 _ _ GSpec) S₁ {1} (gCorruptReceiverEnv scheme b) κ z : ℝ) +
        (gAdvantage G scheme.toGlobalProtocol fcom.toGlobalProtocol
          (gDummyAdversary 2 _ _ GSpec) S₀ {0} (gCorruptCommitterEnv S₁ b) κ z : ℝ) := by
    simp only [GlobalCommitmentScheme.acceptProb,
      ← eval_gExec_real_gCorruptReceiverEnv scheme G b κ z, gAdvantage, Game.coe_advantage]
    rw [gExec_real_gCorruptCommitterEnv_eq_gExec_fcom_gCorruptReceiverEnv scheme G S₁ b κ z z]
    linarith [le_abs_self ((Game.succProbability (GlobalExec G scheme.toGlobalProtocol
        (gDummyAdversary 2 _ _ GSpec) {1} (gCorruptReceiverEnv scheme b) κ z).eval : ℝ) -
      Game.succProbability (GlobalExec G fcom.toGlobalProtocol S₁ {1}
        (gCorruptReceiverEnv scheme b) κ z).eval),
      le_abs_self ((Game.succProbability (GlobalExec G fcom.toGlobalProtocol S₁ {1}
        (gCorruptReceiverEnv scheme b) κ z).eval : ℝ) -
      Game.succProbability (GlobalExec G fcom.toGlobalProtocol S₀ {0}
        (gCorruptCommitterEnv S₁ b) κ z).eval)]
  have hideal := succProbability_gExec_fcom_gCorruptCommitterEnv_add_le_one G S₁ S₀ κ z z
  rw [← NNReal.coe_le_coe] at hideal ⊢
  simp only [NNReal.coe_add, NNReal.coe_one] at hideal ⊢
  linarith [hbit false, hbit true]

/-- **Concrete Impossibility against the Dummy Adversary (`GEmulatesDummyWithin`):** holds for
every shared non-programmable global setup `G`. -/
theorem not_gEmulatesDummyWithin_fcom {scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg}
    (G : GlobalSetup GSpec) {pV : Polynomial ℕ}
    (hV : ∀ κ c o, OracleComp.IsQueryBounded (scheme.verify κ c o) (pV.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * ε (pV + 4) κ + 2 * ε (5 * pD + 4) κ <
      scheme.acceptProb G κ false + scheme.acceptProb G κ true) :
    ¬ GEmulatesDummyWithin G scheme.toGlobalProtocol fcom.toGlobalProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [gAcceptProb_add_le_one_add_gAdvantage scheme G S S κ [],
    hadv {1} _ _ (gCorruptReceiverEnv_polyBounded hV false) κ [],
    hadv {1} _ _ (gCorruptReceiverEnv_polyBounded hV true) κ [],
    hadv {0} _ _ (gCorruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) false) κ [],
    hadv {0} _ _ (gCorruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []]
  exact le_of_eq (by ring)

/-- **Concrete Impossibility of UC Bit Commitment with Global Setup (`GRealizesWithin`).** -/
theorem not_gRealizesWithin_fcom {scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg}
    (G : GlobalSetup GSpec) {pV : Polynomial ℕ}
    (hV : ∀ κ c o, OracleComp.IsQueryBounded (scheme.verify κ c o) (pV.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + 2 * ε 1 (pV + 4) κ + 2 * ε 1 (5 * pD + 4) κ <
        scheme.acceptProb G κ false + scheme.acceptProb G κ true) :
    ¬ GRealizesWithin G scheme.toGlobalProtocol fcom g ε :=
  fun h => h.gEmulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_gEmulatesDummyWithin_fcom G hV pD (ε 1) κ (hgap pD hg) hd

/-- **Asymptotic Impossibility of UC Bit Commitment with Global Setup (`GRealizes`):** adaptation
and special case of [CanettiFischlin2001], Theorem 6, lifted to an arbitrary shared non-programmable
global setup `G` (the global-setup setting of [CanettiDPW2007]). No one-commit, one-open commitment
scheme with polynomial-call-bounded verification and eventual completeness gap `1 + c` realizes
`fcom` under `G`. -/
theorem not_gRealizes_fcom {scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg}
    (G : GlobalSetup GSpec) {pV : Polynomial ℕ}
    (hV : ∀ κ c o, OracleComp.IsQueryBounded (scheme.verify κ c o) (pV.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb G κ false + scheme.acceptProb G κ true) :
    ¬ GRealizes G scheme.toGlobalProtocol fcom := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (gEmulates_iff_gEmulatesDummy G _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pV + 4)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (5 * pD + 4)
  have ht : Filter.Tendsto (fun κ => 2 * ε₁ κ + 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.const_mul 2).add (hε₀_neg.const_mul 2)) 0
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_complete, gAcceptProb_add_le_one_add_gAdvantage scheme G S S κ [],
    hε₁ {1} _ (gCorruptReceiverEnv_polyBounded hV false) κ [],
    hε₁ {1} _ (gCorruptReceiverEnv_polyBounded hV true) κ [],
    hε₀ {0} _ (gCorruptCommitterEnv_polyBounded
      (fun κ' => hS_poly κ' {1}) false) κ [],
    hε₀ {0} _ (gCorruptCommitterEnv_polyBounded
      (fun κ' => hS_poly κ' {1}) true) κ []]
  exact le_of_eq (by ring)

/-- **Global-Setup Impossibility for Perfectly Complete Schemes:** no perfectly complete one-commit,
one-open scheme with polynomial-call-bounded verification realizes `fcom` under any global setup
`G`. -/
theorem not_gRealizes_fcom_of_perfectlyComplete
    {scheme : GlobalCommitmentScheme GSpec CommitMsg OpenMsg} (G : GlobalSetup GSpec)
    {pV : Polynomial ℕ} (hV : ∀ κ c o, OracleComp.IsQueryBounded (scheme.verify κ c o) (pV.eval κ))
    (hcomplete : scheme.PerfectlyComplete G) :
    ¬ GRealizes G scheme.toGlobalProtocol fcom := by
  refine not_gRealizes_fcom G hV (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => ?_)
  rw [hcomplete κ false, hcomplete κ true]

end Impossibility

end GlobalEnvironments

/-! ### Unconditional separation for hash-based commitment under `gRO` -/

/-- Hash-based two-party bit-commitment scheme in the shared non-programmable global random oracle
model (`gRO`): committer `0` draws a uniform `saltLen κ`-bit salt `r`, queries `h ← gRO (b :: r)`,
and opens with `(b, r)`; receiver `1` queries `h' ← gRO (b :: r)` and accepts `some b` iff `h' = h`.
-/
def roCommitGlobal (saltLen : ℕ → ℕ) :
    GlobalCommitmentScheme (netSpec (List Bool) (List Bool)) (List Bool) (Bool × List Bool) where
  commit κ b := do
    let r ← ProbOracleComp.sample (sampleWord (saltLen κ))
    let h ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) (b :: r)
    return (h, (b, r))
  verify _ h o := do
    let h' ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) (o.1 :: o.2)
    return if h' = h then some o.1 else none

/-- `roCommitGlobal saltLen` has constant polynomial call budgets `commit ≤ 2` and `verify ≤ 1`. -/
theorem roCommitGlobal_isPolyBounded (saltLen : ℕ → ℕ) :
    (roCommitGlobal saltLen).IsPolyBounded 2 1 where
  commit κ b := by
    rw [Polynomial.eval_ofNat]
    refine ((Machine.isQueryBounded_sample (sampleWord_isQueryBounded (saltLen κ))).bind
      fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  verify κ h o := by
    rw [Polynomial.eval_one]
    exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- By memoization consistency of `gRO outLen`, `roCommitGlobal saltLen` is perfectly complete for
every salt-length schedule `saltLen` and every output-length schedule `outLen` (including
`outLen = 0`). -/
theorem roCommitGlobal_perfectlyComplete (saltLen outLen : ℕ → ℕ) :
    (roCommitGlobal saltLen).PerfectlyComplete (gRO outLen) := fun κ b => by
  have hgame : (roCommitGlobal saltLen).acceptGame (gRO outLen) κ b = PMF.pure true := by
    rw [GlobalCommitmentScheme.acceptGame, eval_gRO_run_eq_gROFn]
    simp only [Machine.run, Machine.link, roCommitGlobal, gROFn, ProbOracleComp.sample_pure,
      pure_bind, bind_assoc, Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_query,
      Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
      bind_map_left, map_bind, ProbComp.eval_bind]
    refine (bind_congr (g := fun _ => PMF.pure true) fun r => ?_).trans (PMF.bind_const _ _)
    dsimp only [StateT.run]
    simp only [Machine.closeProgram_map, Machine.closeProgram_sample, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def, Function.update_self, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte, decide_true, Machine.runFrom_pure,
      map_pure, PMF.bind_const]
  rw [GlobalCommitmentScheme.acceptProb, hgame]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Concrete Unconditional Separation for `roCommitGlobal` under `gRO`:** for every `saltLen` and
every `outLen` (including `outLen = 0`), `roCommitGlobal saltLen` does not realize `fcom` under
`gRO outLen` within any concrete error satisfying `2 * ε 1 5 κ + 2 * ε 1 (5 * pD + 4) κ < 1`. -/
theorem not_gRealizesWithin_roCommitGlobal (saltLen outLen : ℕ → ℕ)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + 2 * ε 1 5 κ + 2 * ε 1 (5 * pD + 4) κ < 2) :
    ¬ GRealizesWithin (gRO outLen) (roCommitGlobal saltLen).toGlobalProtocol fcom g ε := by
  refine not_gRealizesWithin_fcom (gRO outLen) (roCommitGlobal_isPolyBounded saltLen).verify g ε κ
    fun pD hpD => ?_
  rw [roCommitGlobal_perfectlyComplete saltLen outLen κ false,
    roCommitGlobal_perfectlyComplete saltLen outLen κ true]
  simpa only [show (1 : Polynomial ℕ) + 4 = 5 by norm_num, one_add_one_eq_two] using hgap pD hpD

/-- **Asymptotic Unconditional Separation for `roCommitGlobal` under `gRO`:** for every salt-length
schedule `saltLen` and every output-length schedule `outLen` (with no length or computational
assumption), `roCommitGlobal saltLen` does not realize `fcom` under the shared non-programmable
global random oracle `gRO outLen`. -/
theorem not_gRealizes_roCommitGlobal (saltLen outLen : ℕ → ℕ) :
    ¬ GRealizes (gRO outLen) (roCommitGlobal saltLen).toGlobalProtocol fcom :=
  not_gRealizes_fcom_of_perfectlyComplete (gRO outLen)
    (roCommitGlobal_isPolyBounded saltLen).verify
    (roCommitGlobal_perfectlyComplete saltLen outLen)

end Cslib.Crypto.Protocols.UC

end
