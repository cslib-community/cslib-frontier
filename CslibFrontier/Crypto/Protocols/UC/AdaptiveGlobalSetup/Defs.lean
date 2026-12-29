/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Adaptive corruptions with a shared global setup: model, dummy adversary, and composed protocol

This module combines the shared global setup of `UC.GlobalSetup` with the adaptive snapshot
corruptions of `UC.Adaptive`. `CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup` states the
composition theorems and describes the scope of the model.

## How corruption meets the setup

* One live instance of `G κ` serves the environment, the adversary or simulator, and the protocol.
  The environment's setup calls go straight to `G κ`. The simulator can call `G κ` too, but it can
  neither see nor answer the environment's calls (`adaptiveGLift`).
* Corrupting a party runs the protocol's `onCorrupt` and reports the protocol's `view`. Neither
  touches the setup state, and corruption never closes the environment's or adversary's setup port.
* A setup call records no view snapshot, so corruption histories do not reveal setup calls.
* A protocol machine (`AdaptiveGlobalProtocol`) calls the setup without naming a party. A calling
  protocol (`AdaptiveGlobalHybridProtocol`) makes each setup call in the name of a party, on the
  port on which it calls its subroutine. The call is refused once that party is corrupted, as
  `subPartyMachine` refuses subroutine calls. The adversary then calls the setup itself.

## Main definitions

* `AdaptiveGlobalProtocol`, `AdaptiveGlobalAdversary`, `AdaptiveGlobalEnvironment`,
  `AdaptiveGlobalHybridProtocol`: the participants.
* `adaptiveGRouter`, `adaptiveGExec`, `adaptiveGAdvantage`: the execution.
* `AdaptiveGEmulatesWithin`, `AdaptiveGEmulates`, `AdaptiveGEmulatesDummyWithin`,
  `AdaptiveGEmulatesDummy`: concrete and asymptotic emulation.
* `adaptiveGCompose`: subroutine replacement with a shared setup.

## Main results

* `AdaptiveGEmulatesDummyWithin.emulatesWithin`, `AdaptiveGEmulatesWithin.emulatesDummyWithin`,
  `adaptiveGEmulates_iff_adaptiveGEmulatesDummy`: it suffices to simulate the dummy adversary.

The namespace `AdaptiveGlobalSetupInternal` holds the translation of a subroutine and its setup into
one closed adaptive protocol (`encodeSub`), on which the composition proof rests.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for shared setups, for static corruptions in this library.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.1: background for the
  adaptive corruption interface.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ : Type}
  {SubIn SubOut Viewρ NQ NR NQ₁ NR₁ NQ₂ NR₂ α β : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-! ### Participants -/

/-- An `n`-party protocol in the adaptive snapshot-corruption model whose activations may call the
shared setup interface `GSpec`. The corruption hook `onCorrupt` and the reported `view` only see the
protocol's own state, never the state of the setup. -/
structure AdaptiveGlobalProtocol (n : ℕ) (In Out NetQ NetR View : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 where
  /-- The protocol machine at security parameter `κ`, calling the shared setup. -/
  machine : ℕ → Machine GSpec (protocolSpec n In Out NetQ NetR)
  /-- Caller-supplied projection from protocol state to party `i`'s reported view. -/
  view : (κ : ℕ) → Fin n → (machine κ).State → View
  /-- The protocol's own reaction when party `i` is corrupted. -/
  onCorrupt : (κ : ℕ) → Fin n → (machine κ).State → (machine κ).State
  /-- Whether past view snapshots are included in corruption reports. -/
  memory : PartyMemory

/-- Close `P` against the setup `G`, keeping the setup state beside the protocol state. Corruption
reports and corruption hooks leave the setup state alone. -/
@[expose] def AdaptiveGlobalProtocol.close (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) :
    AdaptiveProtocol n In Out NetQ NetR View where
  machine κ := (P.machine κ).comp (G κ)
  view κ i s := P.view κ i s.1
  onCorrupt κ i s := (P.onCorrupt κ i s.1, s.2)
  memory := P.memory

/-- An adversary (or simulator) in the adaptive global-setup execution. Besides the routed network
port it calls the shared setup directly. -/
structure AdaptiveGlobalAdversary (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 where
  /-- Parties corrupted at invocation for security parameter `κ`. -/
  initial : ℕ → Finset (Fin n)
  /-- The adversary machine, calling the routed network port and the setup. -/
  machine : ℕ → Machine
    (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) ⊕ₒ GSpec) (netSpec AdvQ AdvR)

/-- The ports of an adaptive global-setup execution: the party/status port, a network-side port with
queries `Q` and replies `R`, and the setup port. -/
abbrev adaptiveGSpec (n : ℕ) (In Out Q R : Type) {ιG : Type} (GSpec : ιG → Type) :
    AdaptivePartyQ n In ⊕ Q ⊕ ιG → Type :=
  adaptivePartySpec n In Out ⊕ₒ (netSpec Q R ⊕ₒ GSpec)

/-- An environment in the adaptive global-setup execution: besides the party/status port and the
adversary port, it calls the shared setup directly. -/
abbrev AdaptiveGlobalEnvironment (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type :=
  ℕ → List Bool → ProbOracleComp (adaptiveGSpec n In Out AdvQ AdvR GSpec) Bool

/-! ### Execution and advantage -/

/-- One setup call on the setup half of a closed router state. No party view is recorded, so
corruption histories do not reveal setup calls. -/
@[expose] def setupStep {S V : Type} (M : Machine OracleSpec.empty GSpec) (g : ιG)
    (s : AdaptiveRouterState (S × M.State) V n) :
    ProbOracleComp OracleSpec.empty (GSpec g × AdaptiveRouterState (S × M.State) V n) :=
  (fun x => (x.1, { s with inner := (s.inner.1, x.2) })) <$> (M.handle g).run s.inner.2

/-- `adaptiveRouter` for the protocol closed against `G`, with one additional port on which
everybody calls the same live instance of `G κ`. The setup port is not subject to corruption. -/
@[expose] def adaptiveGRouter (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n)) :
    Machine OracleSpec.empty
      (adaptiveGSpec n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec) where
  State := AdaptiveRouterState ((P.machine κ).State × (G κ).State) View n
  init := (adaptiveRouter mode (P.close G) κ C₀).init
  handle
    | .inl p => (adaptiveRouter mode (P.close G) κ C₀).handle (.inl p)
    | .inr (.inl q) => (adaptiveRouter mode (P.close G) κ C₀).handle (.inr q)
    | .inr (.inr g) => setupStep (G κ) g

/-- The adversary placed in front of the router. Party, status and setup calls of the environment
pass by the adversary unchanged. -/
abbrev adaptiveGLift (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (κ : ℕ) : Machine
      (adaptiveGSpec n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec)
      (adaptiveGSpec n In Out AdvQ AdvR GSpec) :=
  (passRight (A.machine κ)).liftRight (adaptivePartySpec n In Out)

/-- The adaptive UC execution with shared global setup `G`: the output bit of `Z` interacting with
`P`, `A` and the live instance `G κ`. -/
@[expose] def adaptiveGExec (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    ProbComp Bool :=
  ((adaptiveGLift A κ).comp (adaptiveGRouter mode G P κ (A.initial κ))).run (Z κ z)

-- game-spelling: exempt[bespoke-advantage-def] (Game.advantage of two UC executions, as gAdvantage)
/-- The advantage of `Z` in distinguishing `(P, A)` from `(Q, S)`, both sharing `G` with `Z`. -/
@[expose] noncomputable def adaptiveGAdvantage (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec)
    (S : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  Game.advantage (adaptiveGExec mode G P A Z κ z).eval (adaptiveGExec mode G Q S Z κ z).eval

/-! ### Budgets and emulation -/

/-- Every activation of the adversary makes at most `p.eval κ` calls, setup calls included. -/
@[expose] def AdaptiveGlobalAdversary.PolyBounded
    (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ, (A.machine κ).IsBounded (p.eval κ)

/-- The environment makes at most `p.eval κ` calls in total, setup calls included. -/
@[expose] def AdaptiveGlobalEnvironment.PolyBounded
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (p : Polynomial ℕ) : Prop :=
  ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (p.eval κ)

/-- Concrete adaptive emulation with shared global setup `G`: every adversary with budget `pA` has a
simulator with budget bounded by `g` at `κ + pA.eval κ` such that every environment with budget `pZ`
has advantage at most `ε pA pZ κ`. The simulator may call `G` but never answers a setup call of the
environment or of an honest party. -/
@[expose] def AdaptiveGEmulatesWithin (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            adaptiveGAdvantage mode G P Q A S Z κ z ≤ ε pA pZ κ

/-- Asymptotic adaptive emulation with shared global setup `G` and negligible error. -/
@[expose] def AdaptiveGEmulates (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec) : Prop :=
  ∀ (AdvQ AdvR : Type)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec, Z.PolyBounded pZ →
            ∀ (κ : ℕ) (z : List Bool), adaptiveGAdvantage mode G P Q A S Z κ z ≤ ν κ

/-- Every protocol emulates itself with zero error. -/
theorem AdaptiveGEmulatesWithin.refl (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) :
    AdaptiveGEmulatesWithin mode G P P Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, .refl pA, fun _ _ _ _ _ => (Game.advantage_self _).le⟩

/-- Concrete adaptive global-setup emulation with negligible error is asymptotic emulation. -/
theorem AdaptiveGEmulatesWithin.emulates {mode : CorruptionMode} {G : GlobalSetup GSpec}
    {P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
    {Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AdaptiveGEmulatesWithin mode G P Q g ε)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) : AdaptiveGEmulates mode G P Q := fun AdvQ AdvR A pA hA =>
  let ⟨S, pS, hS, _, hadv⟩ := h AdvQ AdvR A pA hA
  ⟨S, pS, hS, fun pZ => ⟨ε pA pZ, hε pA pZ, fun Z hZ κ z => hadv Z pZ hZ κ z⟩⟩

/-- Asymptotic adaptive global-setup emulation is transitive. -/
theorem AdaptiveGEmulates.trans {mode : CorruptionMode} {G : GlobalSetup GSpec}
    {P₁ : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
    {P₂ : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec}
    {P₃ : AdaptiveGlobalProtocol n In Out NetQ₃ NetR₃ View₃ GSpec}
    (h₁₂ : AdaptiveGEmulates mode G P₁ P₂) (h₂₃ : AdaptiveGEmulates mode G P₂ P₃) :
    AdaptiveGEmulates mode G P₁ P₃ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ => ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  exact ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun Z hZ κ z =>
    (Game.advantage_triangle _ _ _).trans (add_le_add (h₁ Z hZ κ z) (h₂ Z hZ κ z))⟩

/-! ### The dummy adversary and its completeness -/

/-- The adaptive dummy adversary with initial corruptions `C₀`: it forwards every network, party and
corruption query, and never calls the setup itself. -/
@[expose] def adaptiveGDummyAdversary (C₀ : ℕ → Finset (Fin n)) (NetQ NetR : Type) {ιG : Type}
    (GSpec : ιG → Type) :
    AdaptiveGlobalAdversary n In Out NetQ NetR View
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec where
  initial := C₀
  machine κ := gDummyAdversary n _ _ GSpec κ ∅

/-- Run `A` on top of a simulator `S_D` for the dummy adversary. Setup calls of `A` pass by
`S_D`. -/
@[expose] def adaptiveGCompSim
    (S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec) :
    AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec where
  initial := S_D.initial
  machine κ := (A.machine κ).comp (passRight (S_D.machine κ))

/-- Absorb the adversary into the environment. -/
@[expose] def adaptiveGAbsorb (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) :
    AdaptiveGlobalEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)
      GSpec :=
  fun κ z => (adaptiveGLift A κ).link (Z κ z)

private theorem passRight_comp_passRight {ιL ιJ ιE ιI : Type} {L : ιL → Type} {J : ιJ → Type}
    {E : ιE → Type} {I : ιI → Type} (A : Machine (J ⊕ₒ I) E) (S : Machine (L ⊕ₒ I) J) :
    passRight (A.comp (passRight S)) = (passRight A).comp (passRight S) := by
  simp only [passRight, Machine.comp]
  congr 1 with q s : 2
  rcases q with e | i
  · rfl
  · change (StateT.lift (ProbOracleComp.query (spec := L ⊕ₒ I) (.inr i))).run s =
      Equiv.prodAssoc _ _ _ <$> (passRight S).runFrom
        ((StateT.lift (ProbOracleComp.query (spec := J ⊕ₒ I) (.inr i))).run s.1) s.2
    uc_norm [bind_pure_comp, passRight]

private theorem adaptiveGLift_dummy (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) :
    adaptiveGLift (In := In) (Out := Out) (View := View)
      (adaptiveGDummyAdversary C₀ NetQ NetR GSpec) κ = Machine.id _ := by
  have hid : passRight (gDummyAdversary n (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)
      GSpec κ ∅) = Machine.id _ := by
    refine congrArg (Machine.mk PUnit (pure PUnit.unit)) (funext fun q => ?_)
    rcases q with q | g <;> rfl
  rw [adaptiveGLift, adaptiveGDummyAdversary, hid, Machine.liftRight_id]

/-- Running the dummy adversary runs the environment directly against the router. -/
theorem adaptiveGExec_dummyAdversary (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (C₀ : ℕ → Finset (Fin n))
    (Z : AdaptiveGlobalEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)
      GSpec) (κ : ℕ) (z : List Bool) :
    adaptiveGExec mode G P (adaptiveGDummyAdversary C₀ NetQ NetR GSpec) Z κ z =
      (adaptiveGRouter mode G P κ (C₀ κ)).run (Z κ z) := by
  rw [adaptiveGExec, Machine.run_comp, adaptiveGLift_dummy, Machine.link_id]
  rfl

/-- The advantage against `adaptiveGCompSim S_D A` is the advantage of the absorbed environment
against the dummy adversary and `S_D`. -/
theorem adaptiveGAdvantage_compSim (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    adaptiveGAdvantage mode G P Q A (adaptiveGCompSim S_D A) Z κ z =
      adaptiveGAdvantage mode G P Q (adaptiveGDummyAdversary A.initial NetQ₁ NetR₁ GSpec) S_D
        (adaptiveGAbsorb A Z) κ z := by
  rw [adaptiveGAdvantage, adaptiveGAdvantage, adaptiveGExec_dummyAdversary]
  simp only [adaptiveGExec, adaptiveGLift, adaptiveGCompSim, adaptiveGAbsorb, Machine.run_comp,
    passRight_comp_passRight, Machine.liftRight_comp, Machine.link_comp]

theorem isBounded_passRight_succ {ιL ιE ιI : Type} {L : ιL → Type} {E : ιE → Type}
    {I : ιI → Type} {M : Machine (L ⊕ₒ I) E} {t : ℕ} (h : M.IsBounded t) :
    (passRight M).IsBounded (t + 1) :=
  ⟨h.1.mono (Nat.le_succ t), fun q s => match q with
    | .inl e => (h.2 e s).mono (Nat.le_succ t)
    | .inr i => (ProbOracleComp.isQueryBounded_run_lift_query (Sum.inr i) s).mono (by omega)⟩

private theorem isBounded_adaptiveGLift
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec} {κ t : ℕ}
    (h : (A.machine κ).IsBounded t) : (adaptiveGLift A κ).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | q
  · exact (ProbOracleComp.isQueryBounded_run_lift_query (Sum.inl p) s).mono (by omega)
  · exact Machine.isQueryBounded_liftRightProgram _ ((isBounded_passRight_succ h).2 q s)

/-- The dummy adversary makes at most one call per activation. -/
theorem adaptiveGDummyAdversary_polyBounded (C₀ : ℕ → Finset (Fin n)) (NetQ NetR : Type) :
    (adaptiveGDummyAdversary (In := In) (Out := Out) (View := View) C₀ NetQ NetR
      GSpec).PolyBounded 1 :=
  fun κ => gDummyAdversary_polyBounded n _ _ GSpec κ ∅

/-- If `S_D` and `A` have budgets `pD` and `pA`, then `adaptiveGCompSim S_D A` has budget
`pA * (pD + 2) + (pD + 1)`. -/
theorem adaptiveGCompSim_polyBounded
    {S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec}
    {A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec} {pD pA : Polynomial ℕ}
    (hS : S_D.PolyBounded pD) (hA : A.PolyBounded pA) :
    (adaptiveGCompSim S_D A).PolyBounded (pA * (pD + 2) + (pD + 1)) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact (hA κ).comp (isBounded_passRight_succ (hS κ))

/-- Absorbing an adversary with budget `pA` into an environment with budget `pZ` gives an
environment with budget `absorbPoly pZ pA`. -/
theorem adaptiveGAbsorb_polyBounded
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec}
    {Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec} {pA pZ : Polynomial ℕ}
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) :
    (adaptiveGAbsorb A Z).PolyBounded (absorbPoly pZ pA) := fun κ z =>
  (Machine.isQueryBounded_link (isBounded_adaptiveGLift (hA κ)) (hZ κ z)).mono
    (eval_absorbPoly pZ pA κ).ge

/-- Concrete emulation of the dummy adversary with shared setup: for every initial corruption
schedule `C₀` there is a simulator with budget `pD` against which every environment with budget `pZ`
has advantage at most `ε pZ κ`. The schedule comes first because `.status` reveals it. -/
@[expose] def AdaptiveGEmulatesDummyWithin (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ C₀ : ℕ → Finset (Fin n),
    ∃ S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec,
      S_D.PolyBounded pD ∧
        ∀ (Z : AdaptiveGlobalEnvironment n In Out
            (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            adaptiveGAdvantage mode G P Q (adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec) S_D Z κ z ≤
              ε pZ κ

/-- Asymptotic emulation of the dummy adversary with shared setup. -/
@[expose] def AdaptiveGEmulatesDummy (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec) : Prop :=
  ∀ C₀ : ℕ → Finset (Fin n),
    ∃ (S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec) (pD : Polynomial ℕ),
      S_D.PolyBounded pD ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ Z : AdaptiveGlobalEnvironment n In Out
              (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec,
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
              adaptiveGAdvantage mode G P Q (adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec) S_D Z κ
                z ≤ ν κ

section Completeness
variable {mode : CorruptionMode} {G : GlobalSetup GSpec}
  {P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
  {Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec}

/-- **Dummy-adversary completeness, concrete form.** A simulator for the dummy adversary with budget
`pD` and error `ε` gives simulators for all adversaries, with overhead `X * (pD + 2) + (pD + 1)` and
with `ε` evaluated at the budget of the environment that absorbs the adversary. Budgets count
calls, not running time. -/
theorem AdaptiveGEmulatesDummyWithin.emulatesWithin {pD : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0} (h : AdaptiveGEmulatesDummyWithin mode G P Q pD ε) :
    AdaptiveGEmulatesWithin mode G P Q (Polynomial.X * (pD + 2) + (pD + 1))
      (fun pA pZ => ε (absorbPoly pZ pA)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S_D, hS, hadv⟩ := h A.initial
  refine ⟨adaptiveGCompSim S_D A, _, adaptiveGCompSim_polyBounded hS hA,
    simPolyBound_gCompSim pD pA, fun Z pZ hZ κ z => ?_⟩
  rw [adaptiveGAdvantage_compSim]
  exact hadv _ _ (adaptiveGAbsorb_polyBounded hA hZ) κ z

/-- Concrete emulation specializes to the dummy adversary, whose budget is `1`. -/
theorem AdaptiveGEmulatesWithin.emulatesDummyWithin {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AdaptiveGEmulatesWithin mode G P Q g ε) :
    AdaptiveGEmulatesDummyWithin mode G P Q (g.comp (Polynomial.X + 1)) (fun pZ => ε 1 pZ) := by
  intro C₀
  obtain ⟨S_D, pD, hS, hSg, hadv⟩ := h _ _ (adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec) 1
    (adaptiveGDummyAdversary_polyBounded C₀ NetQ₁ NetR₁)
  exact ⟨S_D, fun κ => (hS κ).mono (by simpa using hSg κ), hadv⟩

/-- **Dummy-adversary completeness, asymptotic form.** Adaptive emulation with a shared setup is
equivalent to simulating the dummy adversary, for statistical emulation with call-bounded
participants. -/
theorem adaptiveGEmulates_iff_adaptiveGEmulatesDummy :
    AdaptiveGEmulates mode G P Q ↔ AdaptiveGEmulatesDummy mode G P Q := by
  refine ⟨fun h C₀ => h _ _ _ 1 (adaptiveGDummyAdversary_polyBounded C₀ NetQ₁ NetR₁),
    fun h _ _ A pA hA => ?_⟩
  obtain ⟨S_D, pD, hS, hadv⟩ := h A.initial
  refine ⟨adaptiveGCompSim S_D A, _, adaptiveGCompSim_polyBounded hS hA, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbPoly pZ pA)
  refine ⟨ν, hν, fun Z hZ κ z => ?_⟩
  rw [adaptiveGAdvantage_compSim]
  exact hbound _ (adaptiveGAbsorb_polyBounded hA hZ) κ z

end Completeness

/-! ### Composition with a shared setup -/

/-- A calling protocol with access to the setup: an `AdaptiveHybridProtocol` whose subroutine port
also accepts setup calls. The call `(i, .inr g)` is the setup call `g` in the name of party `i`,
answered by `some (.inr ⟨g, a⟩)`, or by `none` once `i` is corrupted. -/
abbrev AdaptiveGlobalHybridProtocol (n : ℕ) (In Out NetQ NetR SubIn SubOut View : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 :=
  AdaptiveHybridProtocol n In Out NetQ NetR (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) View

/-- One activation of a protocol sharing the setup, recording every party's view afterwards. -/
@[expose] def AdaptiveGlobalProtocol.step
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) (κ : ℕ)
    (q : (Fin n × SubIn) ⊕ NQ) (s : AdaptiveRouterState (σ.machine κ).State View n) :
    ProbOracleComp GSpec
      (protocolSpec n SubIn SubOut NQ NR q × AdaptiveRouterState (σ.machine κ).State View n) :=
  (fun x => (x.1, { inner := x.2
                    corrupted := s.corrupted
                    trace := fun j => s.trace j ++ [σ.view κ j x.2] })) <$>
    ((σ.machine κ).handle q).run s.inner

/-- What the calling protocol sees below it: the party port of `σ`, extended by setup calls that are
made in the name of a party. Calls in the name of a corrupted party are refused. -/
@[expose] def adaptiveGSubParty (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec)
    (κ : ℕ) : Machine GSpec (partySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec)) where
  State := AdaptiveRouterState (σ.machine κ).State View n
  init := (fun s => { inner := s, corrupted := ∅, trace := fun i => [σ.view κ i s] }) <$>
    (σ.machine κ).init
  handle
    | (j, x) => fun s =>
        if j ∈ s.corrupted then pure (none, s)
        else match x with
          | .inl x => Prod.map (Option.map Sum.inl) id <$> σ.step κ (.inl (j, x)) s
          | .inr g => (fun a => (some (.inr ⟨g, a⟩), s)) <$> ProbOracleComp.query (spec := GSpec) g

/-- One activation of the calling protocol `ρ`, with its calls answered by `adaptiveGSubParty`. -/
@[expose] def adaptiveGOuterStep
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) (κ : ℕ) (wrap : α → β)
    (prog : ProbOracleComp (partySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec))
      (α × (ρ.machine κ).State))
    (s : AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View n) :
    ProbOracleComp GSpec
      (β × AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View n) :=
  (fun ((a, sρ), sσ) =>
      (wrap a, { outer := ρ.recordSnapshot κ sρ s.outer.corrupted s.outer.trace, sub := sσ })) <$>
    (adaptiveGSubParty σ κ).runFrom prog s.sub

/-- Subroutine replacement with a shared setup: `ρ` calls `σ` on its party port, and both call the
same setup. As in `composeAdaptive`, one corruption of party `i` corrupts `i` in `ρ` and in `σ` and
returns both reports. -/
@[expose] def adaptiveGCompose
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) :
    AdaptiveGlobalProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ View) GSpec where
  machine κ := {
    State := AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View n
    init := do
      let sσ ← (σ.machine κ).init
      let sρ ← (ρ.machine κ).init
      return {
        outer := { inner := sρ, corrupted := ∅, trace := fun i => [ρ.view κ i sρ] }
        sub := { inner := sσ, corrupted := ∅, trace := fun i => [σ.view κ i sσ] } }
    handle
      | .inl (i, x) => fun s =>
          adaptiveGOuterStep ρ σ κ id (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner) s
      | .inr (.inl q) => fun s =>
          adaptiveGOuterStep ρ σ κ Sum.inl (((ρ.machine κ).handle (.inr q)).run s.outer.inner) s
      | .inr (.inr (.inl (j, x))) => fun s =>
          if j ∈ s.sub.corrupted then
            (fun y => (.inr (.inl y.1), { outer := s.outer, sub := y.2 })) <$>
              σ.step κ (.inl (j, x)) s.sub
          else pure (.inr (.inl none), s)
      | .inr (.inr (.inr q)) => fun s =>
          (fun y => (.inr (.inr y.1), { outer := s.outer, sub := y.2 })) <$>
            σ.step κ (.inr q) s.sub }
  view κ i s :=
    { outer := ρ.corruptionReport κ i s.outer
      sub := { current := σ.view κ i s.sub.inner
               history := if σ.memory = .nonErasing then some (s.sub.trace i) else none } }
  onCorrupt κ i s :=
    { outer := corruptHybridState ρ κ i s.outer
      sub :=
        if i ∈ s.sub.corrupted then s.sub
        else { inner := σ.onCorrupt κ i s.sub.inner
               corrupted := insert i s.sub.corrupted
               trace := s.sub.trace } }
  memory := .erasing

/-! ### Encoding a subroutine and its setup as one closed protocol -/

namespace AdaptiveGlobalSetupInternal

open AdaptiveCompositionInternal

/-! #### Translations between typed and untyped ports -/

/-- A translation of the typed interface `N` into the untyped interface `E`. Every call of `E` is
either one call of `N` with a translated reply, or has a fixed reply. -/
structure PortEncoding {ιN ιE : Type} (N : ιN → Type) (E : ιE → Type) where
  /-- The call of `E` that stands for a call of `N`. -/
  enc : ιN → ιE
  /-- Translation of replies. -/
  emb : (q : ιN) → N q → E (enc q)
  /-- No reply is lost. -/
  emb_injective : ∀ q, Function.Injective (emb q)
  /-- How a call of `E` is answered: by a call of `N`, or by a fixed reply. -/
  dec : (e : ιE) → (Σ q, (N q → E e)) ⊕ E e
  /-- A translated call is answered by the call it stands for. -/
  dec_enc : ∀ q, dec (enc q) = .inl ⟨q, emb q⟩

namespace PortEncoding
variable {ιN ιE ιL ιL' : Type} {N : ιN → Type} {E : ιE → Type} {L : ιL → Type} {L' : ιL' → Type}

/-- Answer a call of `E` through `N`. -/
@[expose] def decodeQuery (c : PortEncoding N E) (e : ιE) : ProbOracleComp N (E e) :=
  match c.dec e with
  | .inl ⟨q, f⟩ => f <$> ProbOracleComp.query q
  | .inr r => pure r

/-- Read a translated reply back. -/
@[expose] noncomputable def back [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) :
    E (c.enc q) → N q :=
  Function.invFun (c.emb q)

theorem back_emb [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) (a : N q) :
    c.back q (c.emb q a) = a :=
  Function.leftInverse_invFun (c.emb_injective q) a

/-- Answer a call of `N` through `E`. -/
@[expose] noncomputable def encodeQuery [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) :
    ProbOracleComp E (N q) :=
  c.back q <$> ProbOracleComp.query (c.enc q)

theorem decodeQuery_enc (c : PortEncoding N E) (q : ιN) :
    c.decodeQuery (c.enc q) = c.emb q <$> ProbOracleComp.query q := by
  rw [decodeQuery, c.dec_enc]

theorem decode_encodeQuery [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) :
    ProbOracleComp.simulate c.decodeQuery (c.encodeQuery q) = ProbOracleComp.query q := by
  rw [encodeQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, decodeQuery_enc,
    Functor.map_map]
  simp only [back_emb, id_map']

theorem decode_encode [∀ q, Nonempty (N q)] (c : PortEncoding N E) (p : ProbOracleComp N α) :
    ProbOracleComp.simulate c.decodeQuery (ProbOracleComp.simulate c.encodeQuery p) = p := by
  simpa only [ProbOracleComp.simulate_simulate, decode_encodeQuery] using
    ProbOracleComp.simulate_query_self p

theorem isQueryBounded_decodeQuery (c : PortEncoding N E) (e : ιE) :
    OracleComp.IsQueryBounded (c.decodeQuery e) 1 := by
  rw [decodeQuery]
  split
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  · exact .pure _ _

/-- Decode the right port and translate the left port by `l`. -/
@[expose] def withLeft (c : PortEncoding N E) (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) :
    (q : ιL ⊕ ιE) → ProbOracleComp (L' ⊕ₒ N) ((L ⊕ₒ E) q)
  | .inl p => l p
  | .inr e => Machine.liftRightProgram L' (c.decodeQuery e)

theorem simulate_withLeft_liftRight (c : PortEncoding N E)
    (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) (p : ProbOracleComp E α) :
    ProbOracleComp.simulate (c.withLeft l) (Machine.liftRightProgram L p) =
      Machine.liftRightProgram L' (ProbOracleComp.simulate c.decodeQuery p) := by
  simp only [Machine.liftRightProgram_eq_simulate, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_query, withLeft]

end PortEncoding

/-! #### Relating runs -/

/-- If each query of `M₁` can be answered by running a translated program against `M₂`, up to a
relation `R` on states, then the same holds for every program. -/
theorem runFrom_simulate_rel {ιI ι₁ ι₂ : Type} {I : ιI → Type} {E₁ : ι₁ → Type}
    {E₂ : ι₂ → Type} (M₁ : Machine I E₁) (M₂ : Machine I E₂)
    (τ : (q : ι₁) → ProbOracleComp E₂ (E₁ q)) (R : M₁.State → M₂.State → Prop)
    (hstep : ∀ q s₁ s₂ (k₁ : E₁ q × M₁.State → ProbOracleComp I β)
      (k₂ : E₁ q × M₂.State → ProbOracleComp I β), R s₁ s₂ →
      (∀ r s₁' s₂', R s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) →
      (M₁.handle q).run s₁ >>= k₁ = M₂.runFrom (τ q) s₂ >>= k₂)
    (f : α × M₁.State → ProbOracleComp I β) (g : α × M₂.State → ProbOracleComp I β)
    (hfg : ∀ a s₁ s₂, R s₁ s₂ → f (a, s₁) = g (a, s₂)) (prog : ProbOracleComp E₁ α)
    (s₁ : M₁.State) (s₂ : M₂.State) (hR : R s₁ s₂) :
    M₁.runFrom prog s₁ >>= f = M₂.runFrom (ProbOracleComp.simulate τ prog) s₂ >>= g := by
  have hcoin {ι' : Type} {E : ι' → Type} (h : (q : ι₁) → ProbOracleComp E (E₁ q)) :
      ProbOracleComp.simulate h prog = OracleComp.interpret (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec E) (.inl k)) h) prog := by
    rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    refine congrArg (OracleComp.interpret · prog) (funext fun q => ?_)
    rcases q with k | q
    · simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
    · rfl
  rw [← ProbOracleComp.simulate_query_self prog, ProbOracleComp.simulate_simulate, hcoin, hcoin]
  simp only [ProbOracleComp.simulate_query]
  exact Machine.runFrom_interpret_intertwine M₁ M₂ ProbOracleComp.query τ (fun _ => True) R prog
    (.of_forall (fun q => by cases q <;> trivial) _) s₁ s₂ hR f g hfg
    fun q s₁ s₂ k₁ k₂ _ hR hk => by
      rw [Machine.runFrom_query]
      exact hstep q s₁ s₂ k₁ k₂ hR hk

/-- `runFrom_simulate_rel` from coupled initial states. -/
theorem run_simulate_rel {ι₁ ι₂ : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    (M₁ : Machine OracleSpec.empty E₁) (M₂ : Machine OracleSpec.empty E₂)
    (τ : (q : ι₁) → ProbOracleComp E₂ (E₁ q)) (R : M₁.State → M₂.State → Prop)
    (hinit : ∀ (k₁ : M₁.State → ProbOracleComp OracleSpec.empty α)
      (k₂ : M₂.State → ProbOracleComp OracleSpec.empty α),
      (∀ s₁ s₂, R s₁ s₂ → k₁ s₁ = k₂ s₂) →
      ProbOracleComp.sample M₁.init >>= k₁ = ProbOracleComp.sample M₂.init >>= k₂)
    (hstep : ∀ q s₁ s₂ (k₁ : E₁ q × M₁.State → ProbOracleComp OracleSpec.empty α)
      (k₂ : E₁ q × M₂.State → ProbOracleComp OracleSpec.empty α), R s₁ s₂ →
      (∀ r s₁' s₂', R s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) →
      (M₁.handle q).run s₁ >>= k₁ = M₂.runFrom (τ q) s₂ >>= k₂)
    (prog : ProbOracleComp E₁ α) : M₁.run prog = M₂.run (ProbOracleComp.simulate τ prog) :=
  congrArg Machine.closeProgram (hinit _ _ fun s₁ s₂ hR => by
    simpa only [bind_pure_comp] using runFrom_simulate_rel M₁ M₂ τ R hstep (fun x => pure x.1)
      (fun x => pure x.1) (fun _ _ _ _ => rfl) prog _ _ hR)

section RouterSteps
variable (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
  (C₀ : Finset (Fin n)) (s : AdaptiveRouterState (P.machine κ).State View n)

theorem router_party (i : Fin n) (x : In) :
    ((adaptiveRouter mode P κ C₀).handle (.inl (.party i x))).run s =
      if i ∈ s.corrupted then pure (none, s)
      else (fun y => (y.1, P.recordSnapshot κ y.2 s.corrupted s.trace)) <$>
        ((P.machine κ).handle (.inl (i, x))).run s.inner := by
  simp only [map_eq_pure_bind]
  rfl

theorem router_advParty (i : Fin n) (x : In) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.party i x))).run s =
      if i ∈ s.corrupted then
        (fun y => (.party y.1, P.recordSnapshot κ y.2 s.corrupted s.trace)) <$>
          ((P.machine κ).handle (.inl (i, x))).run s.inner
      else pure (.party none, s) := by
  simp only [map_eq_pure_bind]
  rfl

theorem router_net (q : NetQ) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.net q))).run s =
      (fun y => (.net y.1, P.recordSnapshot κ y.2 s.corrupted s.trace)) <$>
        ((P.machine κ).handle (.inr q)).run s.inner := by
  simp only [map_eq_pure_bind]
  rfl

theorem router_corrupt (i : Fin n) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.corrupt i))).run s =
      if i ∈ s.corrupted then pure (.corrupt (some (P.corruptionReport κ i s)), s)
      else match mode with
        | .static => pure (.corrupt none, s)
        | .adaptive =>
          let s' : AdaptiveRouterState (P.machine κ).State View n :=
            { inner := P.onCorrupt κ i s.inner, corrupted := insert i s.corrupted,
              trace := s.trace }
          pure (.corrupt (some (P.corruptionReport κ i s')), s') := by
  cases mode <;> by_cases hi : i ∈ s.corrupted <;>
    simp [adaptiveRouter, StateT.run, hi]

end RouterSteps

theorem runFrom_map_query {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} (M : Machine I E)
    (q : ιE) (f : E q → α) (s : M.State) :
    M.runFrom (f <$> ProbOracleComp.query q) s =
      (fun y => (f y.1, y.2)) <$> (M.handle q).run s := by
  rw [Machine.runFrom_map, Machine.runFrom_query]
  rfl

namespace PortEncoding
variable {ιI ιN ιE ιL ιL' : Type} {I : ιI → Type} {N : ιN → Type} {E : ιE → Type}
  {L : ιL → Type} {L' : ιL' → Type}

/-- Running a decoded call that is answered by the call `q`. -/
theorem runFrom_withLeft_inl (c : PortEncoding N E)
    (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) (M : Machine I (L' ⊕ₒ N)) {e : ιE} {q : ιN}
    {f : N q → E e} (h : c.dec e = .inl ⟨q, f⟩) (s : M.State) :
    M.runFrom (c.withLeft l (.inr e)) s =
      (fun y => (f y.1, y.2)) <$> (M.handle (.inr q)).run s := by
  rw [withLeft, decodeQuery, h]
  dsimp only
  rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query]
  exact runFrom_map_query M (.inr q) f s

/-- Running a decoded call that has a fixed reply. -/
theorem runFrom_withLeft_inr (c : PortEncoding N E)
    (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) (M : Machine I (L' ⊕ₒ N)) {e : ιE}
    {r : E e} (h : c.dec e = .inr r) (s : M.State) :
    M.runFrom (c.withLeft l (.inr e)) s = pure (r, s) := by
  rw [withLeft, decodeQuery, h]
  rfl

end PortEncoding

section BindCongr
variable {ιI A₁ A₂ γ : Type} {I : ιI → Type} {a : ProbOracleComp I A₁} {b : ProbOracleComp I A₂}
  {k₁ : A₁ → ProbOracleComp I β} {k₂ : A₂ → ProbOracleComp I β}

theorem bind_eq_of_map {p : ProbOracleComp I γ} {f₁ : γ → A₁} {f₂ : γ → A₂}
    (h₁ : a = f₁ <$> p) (h₂ : b = f₂ <$> p) (h : ∀ y, k₁ (f₁ y) = k₂ (f₂ y)) :
    a >>= k₁ = b >>= k₂ := by
  rw [h₁, h₂, bind_map_left, bind_map_left]
  exact bind_congr h

theorem bind_eq_of_pure {x₁ : A₁} {x₂ : A₂} (h₁ : a = pure x₁) (h₂ : b = pure x₂)
    (h : k₁ x₁ = k₂ x₂) : a >>= k₁ = b >>= k₂ := by
  rw [h₁, h₂, pure_bind, pure_bind, h]

theorem bind_eq_of_map_bind {δ : Type} {p₁ : ProbOracleComp I γ} {p₂ : ProbOracleComp I δ}
    {f₁ : γ → A₁} {f₂ : δ → A₂} (h₁ : a = f₁ <$> p₁) (h₂ : b = f₂ <$> p₂)
    (h : (p₁ >>= fun y => k₁ (f₁ y)) = p₂ >>= fun y => k₂ (f₂ y)) : a >>= k₁ = b >>= k₂ := by
  rw [h₁, h₂, bind_map_left, bind_map_left, h]

theorem map_eq_of_map {A₃ : Type} {p : ProbOracleComp I γ} {m : γ → A₁} {g : A₁ → A₃}
    {m' : A₂ → A₃} {f : γ → A₂} (h : a = m <$> p) (e : ∀ y, g (m y) = m' (f y)) :
    g <$> a = m' <$> (f <$> p) := by
  rw [h, Functor.map_map, Functor.map_map, funext e]

end BindCongr

section RouterRel
variable {mode : CorruptionMode} {κ : ℕ} {C₀ : Finset (Fin n)} {i : Fin n}
  {In' Out' NetQ' NetR' View' : Type} {P : AdaptiveProtocol n In Out NetQ NetR View}
  {P' : AdaptiveProtocol n In' Out' NetQ' NetR' View'} {x : In} {x' : In'}
  {t : AdaptiveRouterState (P.machine κ).State View n}
  {r : AdaptiveRouterState (P'.machine κ).State View' n} (hC : t.corrupted = r.corrupted)
include hC

/-- Relate the environment's activations of party `i` by relating those of an honest party. -/
theorem router_party_rel {w : Option Out' → Option Out} (hw : w none = none)
    {k₁ : Option Out × (adaptiveRouter mode P κ C₀).State → ProbOracleComp OracleSpec.empty β}
    {k₂ : Option Out × (adaptiveRouter mode P' κ C₀).State → ProbOracleComp OracleSpec.empty β}
    (hrej : k₁ (none, t) = k₂ (none, r))
    (hacc : (((P.machine κ).handle (.inl (i, x))).run t.inner >>= fun y =>
        k₁ (y.1, P.recordSnapshot κ y.2 t.corrupted t.trace)) =
      ((P'.machine κ).handle (.inl (i, x'))).run r.inner >>= fun y =>
        k₂ (w y.1, P'.recordSnapshot κ y.2 r.corrupted r.trace)) :
    ((adaptiveRouter mode P κ C₀).handle (.inl (.party i x))).run t >>= k₁ =
      (fun y => (w y.1, y.2)) <$>
        ((adaptiveRouter mode P' κ C₀).handle (.inl (.party i x'))).run r >>= k₂ := by
  rw [bind_map_left]
  by_cases hi : i ∈ r.corrupted
  · exact bind_eq_of_pure ((router_party ..).trans (ite_eq_left (hC ▸ hi)))
      ((router_party ..).trans (ite_eq_left hi)) (hw ▸ hrej)
  · exact bind_eq_of_map_bind ((router_party ..).trans (ite_eq_right (hC ▸ hi)))
      ((router_party ..).trans (ite_eq_right hi)) hacc

variable {w : AdaptiveNetR Out' NetR' View' → AdaptiveNetR Out NetR View}
  {k₁ : AdaptiveNetR Out NetR View × (adaptiveRouter mode P κ C₀).State →
    ProbOracleComp OracleSpec.empty β}
  {k₂ : AdaptiveNetR Out NetR View × (adaptiveRouter mode P' κ C₀).State →
    ProbOracleComp OracleSpec.empty β}

/-- Relate the adversary's activations of party `i` by relating those of a corrupted party. -/
theorem router_advParty_rel (hw : w (.party none) = .party none)
    (hrej : k₁ (.party none, t) = k₂ (.party none, r))
    (hacc : (((P.machine κ).handle (.inl (i, x))).run t.inner >>= fun y =>
        k₁ (.party y.1, P.recordSnapshot κ y.2 t.corrupted t.trace)) =
      ((P'.machine κ).handle (.inl (i, x'))).run r.inner >>= fun y =>
        k₂ (w (.party y.1), P'.recordSnapshot κ y.2 r.corrupted r.trace)) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.party i x))).run t >>= k₁ =
      (fun y => (w y.1, y.2)) <$>
        ((adaptiveRouter mode P' κ C₀).handle (.inr (.party i x'))).run r >>= k₂ := by
  rw [bind_map_left]
  by_cases hi : i ∈ r.corrupted
  · exact bind_eq_of_map_bind ((router_advParty ..).trans (ite_eq_left (hC ▸ hi)))
      ((router_advParty ..).trans (ite_eq_left hi)) hacc
  · exact bind_eq_of_pure ((router_advParty ..).trans (ite_eq_right (hC ▸ hi)))
      ((router_advParty ..).trans (ite_eq_right hi)) (hw ▸ hrej)

/-- Relate corruptions of party `i`: related states give related reports, and the relation survives
the corruption of an honest party. -/
theorem router_corrupt_rel (hw : w (.corrupt none) = .corrupt none)
    (R : (P.machine κ).State → AdaptiveRouterState (P'.machine κ).State View' n → Prop)
    (hR : R t.inner r)
    (hrep : ∀ (t : AdaptiveRouterState (P.machine κ).State View n) r, R t.inner r →
      .corrupt (some (P.corruptionReport κ i t)) = w (.corrupt (some (P'.corruptionReport κ i r))))
    (hon : i ∉ r.corrupted → R (P.onCorrupt κ i t.inner)
      ⟨P'.onCorrupt κ i r.inner, insert i r.corrupted, r.trace⟩)
    (hk : ∀ a (t' : AdaptiveRouterState _ _ n) (r' : AdaptiveRouterState _ _ n),
      t'.corrupted = r'.corrupted → R t'.inner r' → k₁ (a, t') = k₂ (a, r')) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.corrupt i))).run t >>= k₁ =
      (fun y => (w y.1, y.2)) <$>
        ((adaptiveRouter mode P' κ C₀).handle (.inr (.corrupt i))).run r >>= k₂ := by
  rw [bind_map_left]
  by_cases hi : i ∈ r.corrupted
  · exact bind_eq_of_pure ((router_corrupt ..).trans (ite_eq_left (hC ▸ hi)))
      ((router_corrupt ..).trans (ite_eq_left hi)) (hrep t r hR ▸ hk _ _ _ hC hR)
  · cases mode <;> refine bind_eq_of_pure ((router_corrupt ..).trans (ite_eq_right (hC ▸ hi)))
      ((router_corrupt ..).trans (ite_eq_right hi)) ?_
    · exact hw ▸ hk _ _ _ hC hR
    · dsimp only
      rw [← hrep ⟨P.onCorrupt κ i t.inner, insert i t.corrupted, t.trace⟩ _ (hon hi)]
      exact hk _ _ _ (congrArg (insert i) hC) (hon hi)

end RouterRel

/-! #### The encoded subroutine -/

/-- Network queries of the encoded subroutine, which include setup calls. -/
abbrev EncNetQ (n : ℕ) (SubIn NQ ιG : Type) : Type := AdaptiveNetQ n (SubIn ⊕ ιG) (NQ ⊕ ιG)

/-- Network replies of the encoded subroutine. -/
abbrev EncNetR (SubOut NR View : Type) {ιG : Type} (GSpec : ιG → Type) : Type :=
  AdaptiveNetR (SubOut ⊕ Sigma GSpec) (NR ⊕ Sigma GSpec) (CorruptionReport View)

/-- The ports of the encoded subroutine. -/
abbrev EncSpec (n : ℕ) (SubIn SubOut NQ NR View : Type) {ιG : Type} (GSpec : ιG → Type) :
    AdaptivePartyQ n (SubIn ⊕ ιG) ⊕ EncNetQ n SubIn NQ ιG → Type :=
  adaptiveExecSpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) (EncNetQ n SubIn NQ ιG)
    (EncNetR SubOut NR View GSpec)

/-- Replies of the subroutine's routed network port, as replies of the encoded subroutine. -/
@[expose] def embSub : AdaptiveNetR SubOut NR View → EncNetR SubOut NR View GSpec
  | .party o => .party (o.map .inl)
  | .corrupt r => .corrupt (r.map fun r => { current := r, history := none })
  | .net r => .net (.inl r)

theorem embSub_injective : Function.Injective
    (embSub (SubOut := SubOut) (NR := NR) (View := View) (GSpec := GSpec)) := by
  rintro ((_ | a) | (_ | a) | a) ((_ | b) | (_ | b) | b) h <;> simp_all [embSub]

/-- The adversary's ports of the subroutine: the setup port becomes part of the network port, and
setup calls in the name of a corrupted party are refused. -/
@[expose] def subEncoding (n : ℕ) (SubIn SubOut NQ NR View : Type) {ιG : Type} (GSpec : ιG → Type) :
    PortEncoding (netSpec (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View) ⊕ₒ GSpec)
      (netSpec (EncNetQ n SubIn NQ ιG) (EncNetR SubOut NR View GSpec)) where
  enc
    | .inl (.party i x) => .party i (.inl x)
    | .inl (.corrupt i) => .corrupt i
    | .inl (.net q) => .net (.inl q)
    | .inr g => .net (.inr g)
  emb
    | .inl _ => embSub
    | .inr g => fun a => .net (.inr ⟨g, a⟩)
  emb_injective
    | .inl _ => embSub_injective
    | .inr g => fun a b h => by simpa using h
  dec
    | .party i (.inl x) => .inl ⟨.inl (.party i x), embSub⟩
    | .party _ (.inr _) => .inr (.party none)
    | .corrupt i => .inl ⟨.inl (.corrupt i), embSub⟩
    | .net (.inl q) => .inl ⟨.inl (.net q), embSub⟩
    | .net (.inr g) => .inl ⟨.inr g, fun a => .net (.inr ⟨g, a⟩)⟩
  dec_enc q := by rcases q with (_ | _ | _) | _ <;> rfl

/-- The party port of the encoded subroutine: a setup call in the name of `i` is a setup call,
unless `.status` reports `i` as corrupted. -/
@[expose] def subPartyDecode {Q R : Type} : (p : AdaptivePartyQ n (SubIn ⊕ ιG)) →
    ProbOracleComp (adaptiveGSpec n SubIn SubOut Q R GSpec)
      (adaptivePartySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) p)
  | .party i (.inl x) => Option.map Sum.inl <$>
      ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl (.party i x))
  | .party i (.inr g) =>
      ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl .status) >>=
        fun C : Finset (Fin n) =>
          if i ∈ C then pure none
          else (fun a => some (.inr ⟨g, a⟩)) <$>
            ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inr (.inr g))
  | .status => ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl .status)

/-- `σ` and the setup as one closed subroutine, whose party and network ports also accept setup
calls. It keeps its own view history, so that setup calls leave no trace in it. -/
@[expose] def encodeSub (G : GlobalSetup GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) :
    AdaptiveProtocol n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) (NQ ⊕ ιG) (NR ⊕ Sigma GSpec)
      (CorruptionReport View) where
  machine κ := {
    State := AdaptiveRouterState ((σ.machine κ).State × (G κ).State) View n
    init := (fun s =>
      { inner := s, corrupted := ∅, trace := fun i => [(σ.close G).view κ i s] }) <$>
        ((σ.close G).machine κ).init
    handle
      | .inl (j, .inl x) => fun s =>
          (fun y => (y.1.map .inl, (σ.close G).recordSnapshot κ y.2 s.corrupted s.trace)) <$>
            (((σ.close G).machine κ).handle (.inl (j, x))).run s.inner
      | .inl (j, .inr g) => fun s =>
          if j ∈ s.corrupted then pure (none, s)
          else (fun y => (some (.inr ⟨g, y.1⟩), y.2)) <$> setupStep (G κ) g s
      | .inr (.inl q) => fun s =>
          (fun y => (.inl y.1, (σ.close G).recordSnapshot κ y.2 s.corrupted s.trace)) <$>
            (((σ.close G).machine κ).handle (.inr q)).run s.inner
      | .inr (.inr g) => fun s => (fun y => (.inr ⟨g, y.1⟩, y.2)) <$> setupStep (G κ) g s }
  view κ i s := (σ.close G).corruptionReport κ i s
  onCorrupt κ i s :=
    if i ∈ s.corrupted then s
    else { inner := (σ.close G).onCorrupt κ i s.inner, corrupted := insert i s.corrupted
           trace := s.trace }
  memory := .erasing

theorem encodeSub_init_rel (G : GlobalSetup GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec)
    (hview : (σ.close G).ViewStableOnCorrupt) (κ : ℕ) (C₀ : Finset (Fin n))
    (s : ((σ.close G).machine κ).State) :
    RouterStateRel σ.memory ((encodeSub G σ).applyInitialCorruptions κ C₀
        { inner := s, corrupted := ∅, trace := fun i => [(σ.close G).view κ i s] })
      (routerInit (σ.close G) κ C₀ s) := by
  let e (acc : ((encodeSub G σ).machine κ).State) (i : Fin n) :=
    if i ∈ C₀ then (encodeSub G σ).onCorrupt κ i acc else acc
  let c (acc : ((σ.close G).machine κ).State) (i : Fin n) :=
    if i ∈ C₀ then (σ.close G).onCorrupt κ i acc else acc
  have key (l : List (Fin n)) (hl : l.Nodup) (t : ((encodeSub G σ).machine κ).State)
      (s' : ((σ.close G).machine κ).State) (hs : t.inner = s') (hd : ∀ x ∈ l, x ∉ t.corrupted)
      (ht : σ.memory = .nonErasing → t.trace = fun i => [(σ.close G).view κ i s']) :
      (l.foldl e t).inner = l.foldl c s' ∧
        (∀ j, j ∈ (l.foldl e t).corrupted ↔ j ∈ t.corrupted ∨ j ∈ l ∧ j ∈ C₀) ∧
        (σ.memory = .nonErasing →
          (l.foldl e t).trace = fun i => [(σ.close G).view κ i (l.foldl c s')]) := by
    induction l generalizing t s' with
    | nil => exact ⟨hs, by simp, ht⟩
    | cons a l ih =>
      obtain ⟨hal, hl⟩ := List.nodup_cons.mp hl
      rw [List.foldl_cons, List.foldl_cons]
      by_cases ha : a ∈ C₀
      · have hat : a ∉ t.corrupted := hd a List.mem_cons_self
        have he : e t a = { inner := (σ.close G).onCorrupt κ a t.inner
                            corrupted := insert a t.corrupted, trace := t.trace } :=
          (ite_eq_left ha).trans (ite_eq_right hat)
        have hc : c s' a = (σ.close G).onCorrupt κ a s' := ite_eq_left ha
        rw [he, hc, ← hs]
        have h := ih hl { inner := (σ.close G).onCorrupt κ a t.inner
                          corrupted := insert a t.corrupted, trace := t.trace } _ rfl (by grind)
          fun hm => (ht hm).trans (funext fun i => congrArg (fun v => [v])
            (hs ▸ (hview hm κ i a s').symm))
        exact ⟨h.1, fun j => (h.2.1 j).trans (by grind), h.2.2⟩
      · rw [show e t a = t from ite_eq_right ha, show c s' a = s' from ite_eq_right ha]
        have h := ih hl t s' hs (by grind) ht
        exact ⟨h.1, fun j => (h.2.1 j).trans (by grind), h.2.2⟩
  obtain ⟨h₁, h₂, h₃⟩ := key (List.finRange n) (List.nodup_finRange n)
    { inner := s, corrupted := ∅, trace := fun i => [(σ.close G).view κ i s] } s rfl (by simp)
    fun _ => rfl
  exact ⟨h₁, Finset.ext fun j => (h₂ j).trans (by simp [routerInit]), h₃⟩

/-- Decode a call to the ports of the encoded subroutine. -/
@[expose] def subDecode (q : AdaptivePartyQ n (SubIn ⊕ ιG) ⊕ EncNetQ n SubIn NQ ιG) :
    ProbOracleComp
      (adaptiveGSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View) GSpec)
      (EncSpec n SubIn SubOut NQ NR View GSpec q) :=
  (subEncoding n SubIn SubOut NQ NR View GSpec).withLeft subPartyDecode q

section EncodeSteps
variable (G : GlobalSetup GSpec) (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec)
  (κ : ℕ) (mode : CorruptionMode) (C₀ : Finset (Fin n))

/-- The call `q` to the encoded subroutine is answered by running the decoded call against `σ` and
the shared setup. The two states may differ in histories that no report reveals. -/
@[expose] def EncodeStep (β : Type) (q : AdaptivePartyQ n (SubIn ⊕ ιG) ⊕ EncNetQ n SubIn NQ ιG) :
    Prop :=
  ∀ (r : AdaptiveRouterState ((σ.close G).machine κ).State View n) (tt : Fin n → List View)
    (tr : Fin n → List (CorruptionReport View))
    (k₁ : _ × (adaptiveRouter mode (encodeSub G σ) κ C₀).State → ProbOracleComp OracleSpec.empty β)
    (k₂ : _ × (adaptiveGRouter mode G σ κ C₀).State → ProbOracleComp OracleSpec.empty β),
    (σ.memory = .nonErasing → tt = r.trace) →
    (∀ a (t' : AdaptiveRouterState ((encodeSub G σ).machine κ).State _ n)
      (r' : AdaptiveRouterState _ _ n), t'.corrupted = r'.corrupted →
        RouterStateRel σ.memory t'.inner r' → k₁ (a, t') = k₂ (a, r')) →
    ((adaptiveRouter mode (encodeSub G σ) κ C₀).handle q).run
        ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩ >>= k₁ =
      (adaptiveGRouter mode G σ κ C₀).runFrom (subDecode q) r >>= k₂

theorem encodeStep_party (p : AdaptivePartyQ n (SubIn ⊕ ιG)) :
    EncodeStep G σ κ mode C₀ β (.inl p) := by
  intro r tt tr k₁ k₂ h3 hk
  have hR : RouterStateRel σ.memory ⟨r.inner, r.corrupted, tt⟩ r := ⟨rfl, rfl, h3⟩
  rcases p with ⟨i, x | g⟩ | _
  · exact (router_party_rel (P := encodeSub G σ) (P' := σ.close G)
      (t := ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩) rfl (w := Option.map Sum.inl) rfl
      (hk _ _ _ rfl hR) (bind_eq_of_map rfl (id_map _).symm fun y =>
        hk _ _ _ rfl (hR.recordSnapshot y.2 fun j => (σ.close G).view κ j y.2))).trans
      (congrArg (· >>= k₂) (runFrom_map_query ..).symm)
  · have hb := (Machine.runFrom_call_bind (adaptiveGRouter mode G σ κ C₀) (.inl .status)
      (fun C : Finset (Fin n) => if i ∈ C then pure none
        else (fun a => some (Sum.inr (α := SubOut) (Sigma.mk g a))) <$>
          ProbOracleComp.query (Sum.inr (Sum.inr g))) r).trans (pure_bind (r.corrupted, r) _)
    by_cases hi : i ∈ r.corrupted
    · exact bind_eq_of_pure ((router_party ..).trans (ite_eq_left hi))
        (hb.trans (congrArg ((adaptiveGRouter mode G σ κ C₀).runFrom · r) (ite_eq_left hi)))
        (hk _ _ _ rfl hR)
    · exact bind_eq_of_map ((router_party ..).trans ((ite_eq_right hi).trans
          ((congrArg _ ((ite_eq_right hi).trans (Functor.map_map ..))).trans (Functor.map_map ..))))
        (hb.trans ((congrArg ((adaptiveGRouter mode G σ κ C₀).runFrom · r) (ite_eq_right hi)).trans
          ((runFrom_map_query ..).trans (Functor.map_map ..)))) fun _ =>
            hk _ _ _ rfl ⟨rfl, rfl, h3⟩
  · exact bind_eq_of_pure rfl (Machine.runFrom_query ..) (hk _ _ _ rfl hR)

theorem encodeStep_net (q : EncNetQ n SubIn NQ ιG) : EncodeStep G σ κ mode C₀ β (.inr q) := by
  intro r tt tr k₁ k₂ h3 hk
  have hR : RouterStateRel σ.memory ⟨r.inner, r.corrupted, tt⟩ r := ⟨rfl, rfl, h3⟩
  have hnet {e} {q'} {f} (h : (subEncoding n SubIn SubOut NQ NR View GSpec).dec e = .inl ⟨q', f⟩) :=
    PortEncoding.runFrom_withLeft_inl _ subPartyDecode (adaptiveGRouter mode G σ κ C₀) h r
  rcases q with ⟨i, x | g⟩ | i | (q | g)
  · exact (router_advParty_rel (P := encodeSub G σ) (P' := σ.close G)
      (t := ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩) rfl (w := embSub) rfl (hk _ _ _ rfl hR)
      (bind_eq_of_map rfl (id_map _).symm fun y =>
        hk _ _ _ rfl (hR.recordSnapshot y.2 fun j => (σ.close G).view κ j y.2))).trans
      (congrArg (· >>= k₂) (hnet (e := .party i (.inl x)) rfl).symm)
  · have hb := PortEncoding.runFrom_withLeft_inr (subEncoding n SubIn SubOut NQ NR View GSpec)
      subPartyDecode (adaptiveGRouter mode G σ κ C₀) (e := .party i (.inr g)) rfl r
    by_cases hi : i ∈ r.corrupted
    · exact bind_eq_of_pure ((router_advParty ..).trans ((ite_eq_left hi).trans
        (congrArg _ (ite_eq_left hi)))) hb (hk _ _ _ rfl hR)
    · exact bind_eq_of_pure ((router_advParty ..).trans (ite_eq_right hi)) hb (hk _ _ _ rfl hR)
  · refine (router_corrupt_rel (P := encodeSub G σ) (P' := σ.close G)
      (t := ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩) rfl (w := embSub) rfl
      (RouterStateRel σ.memory) hR (fun t r h => ?_) (fun hi => ?_) hk).trans
      (congrArg (· >>= k₂) (hnet (e := .corrupt i) rfl).symm)
    · exact congrArg (fun c => AdaptiveNetR.corrupt (some { current := c, history := none }))
        (h.corruptionReport ((σ.close G).view κ i) i)
    · rw [show (encodeSub G σ).onCorrupt κ i ⟨r.inner, r.corrupted, tt⟩ = _ from ite_eq_right hi]
      exact hR.onCorrupt ((σ.close G).onCorrupt κ i) i
  · exact bind_eq_of_map ((router_net ..).trans (Functor.map_map ..))
      ((hnet (e := .net (.inl q)) rfl).trans ((congrArg _ (router_net mode (σ.close G) κ C₀ r
        q)).trans (Functor.map_map ..))) fun y =>
          hk _ _ _ rfl (hR.recordSnapshot y.2 fun j => (σ.close G).view κ j y.2)
  · exact bind_eq_of_map ((router_net ..).trans
        ((congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)))
      ((hnet (e := .net (.inr g)) rfl).trans (Functor.map_map ..)) fun _ =>
        hk _ _ _ rfl ⟨rfl, rfl, h3⟩

/-- Running a program against the encoded subroutine is running the decoded program against `σ` and
the shared setup. -/
theorem run_encodeSub (hview : (σ.close G).ViewStableOnCorrupt)
    (prog : ProbOracleComp (EncSpec n SubIn SubOut NQ NR View GSpec) α) :
    (adaptiveRouter mode (encodeSub G σ) κ C₀).run prog =
      (adaptiveGRouter mode G σ κ C₀).run (ProbOracleComp.simulate subDecode prog) := by
  refine run_simulate_rel (adaptiveRouter mode (encodeSub G σ) κ C₀)
    (adaptiveGRouter mode G σ κ C₀) _
    (fun t r => t.corrupted = r.corrupted ∧ RouterStateRel σ.memory t.inner r)
    ?_ ?_ prog
  · dsimp only [adaptiveGRouter, adaptiveRouter, encodeSub, AdaptiveGlobalProtocol.close,
      Machine.comp]
    intro k₁ k₂ hk
    simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, map_eq_pure_bind, bind_assoc,
      pure_bind]
    refine bind_congr fun sG => bind_congr fun sσ => hk _ _ ?_
    exact ⟨rfl, encodeSub_init_rel G σ hview κ C₀ (sσ, sG)⟩
  rintro q ⟨⟨ti, tc, tt⟩, C, tr⟩ r k₁ k₂ ⟨hC, h1, h2, h3⟩ hk
  dsimp only at hC h1 h2 h3
  subst hC h1 h2
  rcases q with p | q
  · exact encodeStep_party G σ κ mode C₀ p r tt tr k₁ k₂ h3 fun a t' r' h h' => hk a t' r' ⟨h, h'⟩
  · exact encodeStep_net G σ κ mode C₀ q r tt tr k₁ k₂ h3 fun a t' r' h h' => hk a t' r' ⟨h, h'⟩

end EncodeSteps

end AdaptiveGlobalSetupInternal

end Cslib.Crypto.Protocols.UC
