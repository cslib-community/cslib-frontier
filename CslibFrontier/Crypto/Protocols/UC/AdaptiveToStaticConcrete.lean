/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Security Bridges and Adaptive-vs-Static Separation (`UC.AdaptiveToStatic`)

This module lifts the snapshot-router adaptive-to-static reductions in
`CslibFrontier/Crypto/Protocols/UC/AdaptiveToStatic.lean` to `Game.IndistinguishableWithin` and
provides an explicit concrete separation between `.static` and `.adaptive` emulation:

* **Clamping game identity
  (`adaptiveExec_static_eq_adaptive_clampStatic_indistinguishableWithin`):**
  For any protocol `P`, adversary `A`, and auxiliary input `z`, `.static` execution against `A` is
  `0`-indistinguishable (`Game.IndistinguishableWithin`) from `.adaptive` execution against
  `A.clampStatic` for arbitrary `{Within}`.
* **Concrete `AdaptiveEmulatesWithin.static_of_adaptive` transfer
  (`adaptiveEmulatesWithin_static_of_adaptive_game`,
  `adaptiveEmulatesWithin_static_of_adaptive_const_game`):**
  Packages `AdaptiveEmulatesWithin .adaptive P Q g ε` into a `Game.IndistinguishableWithin` bound
  on `adaptiveExecGame .static` with clamped simulator `S.clampStatic`, preserving
  `S.clampStatic.NoNewCorrupt`, `S.clampStatic.PolyBounded pS`, and `SimPolyBound g pA pS`, and
  gives the concrete-to-asymptotic recovery `adaptiveEmulates_static_of_adaptiveWithin`.
* **Concrete static-secure / adaptively-broken separation (`staticVsAdaptReal`,
  `staticVsAdaptIdeal`):**
  A `1`-party `.erasing` protocol pair where `staticVsAdaptReal` unconditionally emulates
  `staticVsAdaptIdeal` in `.static` mode with `0` error (`adaptiveEmulatesWithin_static_sep`,
  `adaptiveEmulates_static_sep`), whereas in `.adaptive` mode a `1`-query adversary `sepAdaptAdv`
  and `3`-call environment `sepAdaptEnv` defeat every simulator `S` with exact advantage
  `1 / 2`, refuting `Game.IndistinguishableWithin` over arbitrary `{Within}` and
  `¬ AdaptiveEmulates .adaptive staticVsAdaptReal staticVsAdaptIdeal`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

section ConcreteAdaptiveToStatic

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
variable {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ : Type}

/-- Concrete distinguishing game for snapshot adaptive-corruption UC executions, indexed by an
`AdaptiveEnvironment` and security parameter `κ`. -/
@[expose] noncomputable def adaptiveExecGame (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (z : List Bool) (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (adaptiveExec mode P A Z κ z).eval

/-- **Concrete clamping identity (`Game.IndistinguishableWithin`):** running `P` in `.static` mode
with `A` is `0`-indistinguishable from running `P` in `.adaptive` mode with `A.clampStatic`, which
satisfies `A.clampStatic.NoNewCorrupt` and preserves `A.PolyBounded pA`. -/
theorem adaptiveExec_static_eq_adaptive_clampStatic_indistinguishableWithin
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (z : List Bool) {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveEnvironment n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (adaptiveExecGame .static P A z) (adaptiveExecGame .adaptive P A.clampStatic z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  rw [adaptiveExecGame, adaptiveExecGame, adaptiveExec_static_eq_adaptive_clampStatic P A Z κ z]
  simp

/-- **Concrete adaptive-to-static game transfer:** from `AdaptiveEmulatesWithin .adaptive P Q g ε`
and an adversary `A` with budget `pA`, produces a clamped simulator `S.clampStatic` satisfying
`NoNewCorrupt`, `PolyBounded pS`, `SimPolyBound g pA pS`, and a `Game.IndistinguishableWithin`
bound `ε pA (pZ + 1) κ` over `Z.PolyBounded pZ` environments. -/
theorem adaptiveEmulatesWithin_static_of_adaptive_game
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .adaptive P Q g ε)
    {A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR} {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA) (z : List Bool) :
    ∃ (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.NoNewCorrupt ∧ S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        Game.IndistinguishableWithin
          (adaptiveExecGame .static P A z) (adaptiveExecGame .static Q S z)
          (fun _ (pZ : Polynomial ℕ) (Z : AdaptiveEnvironment n In Out AdvQ AdvR) =>
            Z.PolyBounded pZ)
          (fun κ pZ => ε pA (pZ + 1) κ) := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ :=
    AdaptiveEmulatesWithin.static_of_adaptive h AdvQ AdvR A pA hA
  refine ⟨S.clampStatic, pS, S.noNewCorrupt_clampStatic, hS.clampStatic, hSg, fun κ pZ Z hZ => ?_⟩
  rw [adaptiveExecGame, adaptiveExecGame, adaptiveExec_static_clampStatic]
  exact hadv Z pZ hZ κ z

/-- **Constant-budget concrete adaptive-to-static transfer (`Nat` resource):** specialization of
`adaptiveEmulatesWithin_static_of_adaptive_game` to constant polynomial budgets `Polynomial.C qZ`.
-/
theorem adaptiveEmulatesWithin_static_of_adaptive_const_game
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .adaptive P Q g ε)
    {A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR} {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA) (z : List Bool) :
    ∃ (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.NoNewCorrupt ∧ S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        Game.IndistinguishableWithin
          (adaptiveExecGame .static P A z) (adaptiveExecGame .static Q S z)
          (fun _ (qZ : ℕ) (Z : AdaptiveEnvironment n In Out AdvQ AdvR) =>
            Z.PolyBounded (Polynomial.C qZ))
          (fun κ qZ => ε pA (Polynomial.C qZ + 1) κ) := by
  obtain ⟨S, pS, hno, hS, hSg, hgame⟩ := adaptiveEmulatesWithin_static_of_adaptive_game h hA z
  exact ⟨S, pS, hno, hS, hSg, hgame.of_within (fun _ qZ => Polynomial.C qZ) fun _ _ _ hZ => hZ⟩

/-- **Concrete-to-asymptotic adaptive-to-static bridge:** concrete adaptive emulation with
negligible shifted error `ε pA (pZ + 1)` implies asymptotic `.static` emulation. -/
theorem adaptiveEmulates_static_of_adaptiveWithin
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .adaptive P Q g ε)
    (hneg : ∀ pA pZ : Polynomial ℕ, Negligible (fun κ => ε pA (pZ + 1) κ)) :
    AdaptiveEmulates .static P Q :=
  (AdaptiveEmulatesWithin.static_of_adaptive h).emulates hneg

/-! ### Static-secure, adaptively-broken concrete separation witness -/

/-- Real `1`-party `.erasing` protocol: starts at `false`, sets its secret flag to `true` upon any
party activation, and reveals the flag via `view` when party `0` is corrupted. -/
@[expose] def staticVsAdaptReal : AdaptiveProtocol 1 Unit Unit Unit Unit Bool where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl _, _ => pure (none, true)
      | .inr _, s => pure ((), s) }
  view _ _ s := s
  onCorrupt _ _ s := s
  memory := .erasing

/-- Ideal `1`-party `.erasing` protocol: constant `Unit` state returning `none` / `()` and fixed
view `false` upon corruption. -/
@[expose] def staticVsAdaptIdeal : AdaptiveProtocol 1 Unit Unit Unit Unit Bool where
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .inl _, _ => pure (none, ())
      | .inr _, _ => pure ((), ()) }
  view _ _ _ := false
  onCorrupt _ _ s := s
  memory := .erasing

/-- Stateful handler translating `staticVsAdaptReal` network queries against `0 ∈ A.initial κ`
into pure local operations on a `Bool` shadow flag. -/
@[expose] def staticSepSimHandler (c0 : Bool) :
    (q : ℕ ⊕ AdaptiveNetQ 1 Unit Unit) →
      StateT Bool
        (ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)))
        (probOracleSpec (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) q) :=
  OracleComp.sumHandler
    (fun k => StateT.lift (OracleComp.query
      (spec := probOracleSpec
        (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))) (Sum.inl k)))
    fun q => match q with
      | .party _ _ =>
        if c0 then do
          set true
          pure (AdaptiveNetR.party none)
        else pure (AdaptiveNetR.party none)
      | .corrupt _ =>
        if c0 then do
          let b ← get
          pure (AdaptiveNetR.corrupt (some { current := b, history := none }))
        else pure (AdaptiveNetR.corrupt none)
      | .net _ => pure (AdaptiveNetR.net ())

/-- Runs an adaptive network program under `staticSepSimHandler` starting from shadow bit
`flag`. -/
@[expose] def staticSepSimRun (c0 : Bool) {α : Type}
    (program :
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (flag : Bool) :
    ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
      (α × Bool) :=
  (OracleComp.interpret (staticSepSimHandler c0) program).run flag

private theorem isQueryBounded_staticSepSimRun (c0 : Bool) {α : Type}
    {program :
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α}
    {m : ℕ} (h : OracleComp.IsQueryBounded program m) (flag : Bool) :
    OracleComp.IsQueryBounded (staticSepSimRun c0 program flag) m := by
  refine OracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
    (fun q b => ?_) h flag
  rcases q with k | (⟨i, x⟩ | i | nq)
  · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0
  · dsimp only [staticSepSimHandler, OracleComp.sumHandler]
    split_ifs <;> exact OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 1
  · dsimp only [staticSepSimHandler, OracleComp.sumHandler]
    split_ifs <;> exact OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 1
  · exact OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 1

/-- Pure local mirror of `staticVsAdaptReal` inside `.static` simulation when `0 ∈ A.initial κ`
(intercepts `.party 0 ()` and `.corrupt 0` locally without forwarding to `staticVsAdaptIdeal`) and
pure dummy passthrough when `0 ∉ A.initial κ`. -/
@[expose] def staticSepSim {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR) :
    AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR where
  initial := A.initial
  machine κ := {
    State := (A.machine κ).State × Bool
    init := do let sA ← (A.machine κ).init; pure (sA, false)
    handle a st := do
      let ((r, sA'), b') ←
        staticSepSimRun (decide ((0 : Fin 1) ∈ A.initial κ))
          (((A.machine κ).handle a).run st.1) st.2
      pure (r, (sA', b')) }

private theorem polyBounded_staticSepSim {AdvQ AdvR : Type}
    {A : AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR} {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA) : (staticSepSim A).PolyBounded pA := by
  intro κ
  refine ⟨((hA κ).1.bind fun _ =>
    OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0).mono (by simp), fun a st => ?_⟩
  exact ((isQueryBounded_staticSepSimRun (decide ((0 : Fin 1) ∈ A.initial κ))
    ((hA κ).2 a st.1) st.2).bind fun _ =>
    OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0).mono (by simp)

private theorem liftAdaptiveNet_bind {α β : Type}
    (p : ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (k : α → ProbOracleComp
      (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) β) :
    liftAdaptiveNet (n := 1) (In := Unit) (Out := Unit) (p >>= k) =
      liftAdaptiveNet p >>= fun a => liftAdaptiveNet (k a) :=
  OracleComp.interpret_bind _ _ _

private theorem staticSepSimRun_bind (c0 : Bool) {α β : Type}
    (p : ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (k : α → ProbOracleComp
      (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) β)
    (flag : Bool) :
    staticSepSimRun c0 (p >>= k) flag =
      staticSepSimRun c0 p flag >>= fun x => staticSepSimRun c0 (k x.1) x.2 := by
  simp only [staticSepSimRun, OracleComp.interpret_bind, StateT.run_bind]

private theorem runFrom_staticSepSim_corrupt_net (C₀ : Finset (Fin 1)) (κ : ℕ) {α β : Type}
    (c0 : Bool) (h0def : c0 = decide ((0 : Fin 1) ∈ C₀))
    (q : AdaptiveNetQ 1 Unit Unit)
    (hq : match q with
      | .corrupt _ => True
      | .net _ => True
      | .party _ _ => False)
    (cont : AdaptiveNetR Unit Unit Bool →
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (rs₁ : (adaptiveRouter .static staticVsAdaptReal κ C₀).State)
    (rs₂ : (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State)
    (flag : Bool)
    (hR : rs₁.corrupted = C₀ ∧ rs₂.corrupted = C₀ ∧ ((0 : Fin 1) ∈ C₀ → rs₁.inner = flag))
    (f : α × (adaptiveRouter .static staticVsAdaptReal κ C₀).State →
      ProbOracleComp OracleSpec.empty β)
    (g : (α × Bool) × (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State →
      ProbOracleComp OracleSpec.empty β)
    (ih : ∀ r rs₁' rs₂' flag',
      rs₁'.corrupted = C₀ → rs₂'.corrupted = C₀ → ((0 : Fin 1) ∈ C₀ → rs₁'.inner = flag') →
      ((adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
          (liftAdaptiveNet (cont r)) rs₁' >>= f) =
        ((adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
          (liftAdaptiveNet (staticSepSimRun c0 (cont r) flag')) rs₂' >>= g)) :
    ((adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
        (Machine.liftRightProgram (adaptivePartySpec 1 Unit Unit)
          (ProbOracleComp.query (spec := netSpec (AdaptiveNetQ 1 Unit Unit)
            (AdaptiveNetR Unit Unit Bool)) q)) rs₁ >>= fun x =>
      ((adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
        (liftAdaptiveNet (cont x.1)) x.2 >>= f)) =
      ((adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
        (Machine.liftRightProgram (adaptivePartySpec 1 Unit Unit)
          ((OracleComp.interpret (staticSepSimHandler c0)
            (ProbOracleComp.query (spec := netSpec (AdaptiveNetQ 1 Unit Unit)
              (AdaptiveNetR Unit Unit Bool)) q)).run flag)) rs₂ >>= fun x =>
        ((adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
          (liftAdaptiveNet (staticSepSimRun c0 (cont x.1.1) x.1.2)) x.2 >>= g)) := by
  subst h0def
  rcases q with ⟨i, x⟩ | i | nq
  · exact False.elim hq
  · have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    erw [Machine.liftRightProgram_query, Machine.runFrom_query, OracleComp.interpret_query]
    by_cases h0 : (0 : Fin 1) ∈ C₀
    · have h01 : (0 : Fin 1) ∈ rs₁.corrupted := hR.1 ▸ h0
      have h1 : ((adaptiveRouter .static staticVsAdaptReal κ C₀).handle
          (.inr (.corrupt 0))).run rs₁ =
          pure (.corrupt (some { current := flag, history := none }), rs₁) := by
        dsimp only [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.corruptionReport,
          StateT.run]
        simp only [h01, ↓reduceIte, hR.2.2 h0]
        rfl
      have h2 : (StateT.run (staticSepSimHandler (decide ((0 : Fin 1) ∈ C₀)) (.inr (.corrupt 0)))
          flag) = pure (.corrupt (some { current := flag, history := none }), flag) := by
        dsimp only [staticSepSimHandler, OracleComp.sumHandler, StateT.run]
        simp only [h0, decide_true, ↓reduceIte]
        rfl
      erw [h1, h2]
      simp only [pure_bind]
      erw [Machine.liftRightProgram_pure, Machine.runFrom_pure]
      simp only [pure_bind]
      exact ih _ rs₁ rs₂ flag hR.1 hR.2.1 hR.2.2
    · have h01 : (0 : Fin 1) ∉ rs₁.corrupted := hR.1 ▸ h0
      have h1 : ((adaptiveRouter .static staticVsAdaptReal κ C₀).handle
          (.inr (.corrupt 0))).run rs₁ = pure (.corrupt none, rs₁) := by
        dsimp only [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.corruptionReport,
          StateT.run]
        simp only [h01, ↓reduceIte]
      have h2 : (StateT.run (staticSepSimHandler (decide ((0 : Fin 1) ∈ C₀)) (.inr (.corrupt 0)))
          flag) = pure (.corrupt none, flag) := by
        dsimp only [staticSepSimHandler, OracleComp.sumHandler, StateT.run]
        simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      erw [h1, h2]
      simp only [pure_bind]
      erw [Machine.liftRightProgram_pure, Machine.runFrom_pure]
      simp only [pure_bind]
      exact ih _ rs₁ rs₂ flag hR.1 hR.2.1 hR.2.2
  · erw [Machine.liftRightProgram_query, Machine.runFrom_query, OracleComp.interpret_query]
    have h1 : ((adaptiveRouter .static staticVsAdaptReal κ C₀).handle (.inr (.net nq))).run rs₁ =
        pure (.net (), staticVsAdaptReal.recordSnapshot κ rs₁.inner rs₁.corrupted rs₁.trace) := by
      dsimp only [adaptiveRouter, staticVsAdaptReal, StateT.run]
      erw [pure_bind]
    have h2 : (StateT.run (staticSepSimHandler (decide ((0 : Fin 1) ∈ C₀)) (.inr (.net nq)))
        flag) = pure (.net (), flag) := by
      dsimp only [staticSepSimHandler, OracleComp.sumHandler, StateT.run]
      rfl
    erw [h1, h2, pure_bind, Machine.liftRightProgram_pure, Machine.runFrom_pure, pure_bind]
    exact ih _ _ rs₂ flag hR.1 hR.2.1 hR.2.2

private theorem runFrom_liftAdaptiveNet_bind (mode : CorruptionMode)
    (P : AdaptiveProtocol 1 Unit Unit Unit Unit Bool) (κ : ℕ) (C₀ : Finset (Fin 1)) {α β : Type}
    (p : ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (k : α → ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) β)
    (s : (adaptiveRouter mode P κ C₀).State) :
    (adaptiveRouter mode P κ C₀).runFrom
        (liftAdaptiveNet p >>= fun r => liftAdaptiveNet (k r)) s =
      (adaptiveRouter mode P κ C₀).runFrom (liftAdaptiveNet p) s >>= fun x =>
        (adaptiveRouter mode P κ C₀).runFrom (liftAdaptiveNet (k x.1)) x.2 :=
  Machine.runFrom_bind (adaptiveRouter mode P κ C₀) (liftAdaptiveNet p)
    (fun r => liftAdaptiveNet (k r)) s

private theorem runFrom_staticSepSim_sample (C₀ : Finset (Fin 1)) (κ : ℕ) (k : ℕ)
    (rs₁ : (adaptiveRouter .static staticVsAdaptReal κ C₀).State)
    (rs₂ : (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State) (flag : Bool) :
    (adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
        (liftAdaptiveNet (OracleComp.query (.inl k))) rs₁ =
      (fun r => (r, rs₁)) <$> ProbOracleComp.sample (ProbComp.unifFin k) ∧
    (adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
        (liftAdaptiveNet (staticSepSimRun (decide ((0 : Fin 1) ∈ C₀))
          (OracleComp.query (.inl k)) flag)) rs₂ =
      (fun r => ((r, flag), rs₂)) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
  constructor
  · erw [liftAdaptiveNet, Machine.liftRightProgram, OracleComp.interpret_query,
      OracleComp.sumHandler, Machine.runFrom, OracleComp.run_interpret_query,
      Machine.handler, OracleComp.sumHandler]
    dsimp only [StateT.lift]
    rw [bind_pure_comp]
  · erw [staticSepSimRun, OracleComp.interpret_query]
    dsimp only [staticSepSimHandler, OracleComp.sumHandler]
    erw [StateT.run_lift, liftAdaptiveNet, Machine.liftRightProgram, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.sumHandler]
    simp_rw [OracleComp.interpret_pure]
    erw [Machine.runFrom_bind, Machine.runFrom, OracleComp.run_interpret_query,
      Machine.handler, OracleComp.sumHandler]
    dsimp only [StateT.lift]
    simp only [Machine.runFrom_pure, pure_bind, bind_assoc]
    rw [bind_pure_comp]

private theorem runFrom_staticSepSim_party (C₀ : Finset (Fin 1)) (κ : ℕ) {α β : Type}
    (x : Unit)
    (cont : AdaptiveNetR Unit Unit Bool →
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (rs₁ : (adaptiveRouter .static staticVsAdaptReal κ C₀).State)
    (rs₂ : (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State) (flag : Bool)
    (hR : rs₁.corrupted = C₀ ∧ rs₂.corrupted = C₀ ∧ ((0 : Fin 1) ∈ C₀ → rs₁.inner = flag))
    (f : α × (adaptiveRouter .static staticVsAdaptReal κ C₀).State →
      ProbOracleComp OracleSpec.empty β)
    (g : (α × Bool) × (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State →
      ProbOracleComp OracleSpec.empty β)
    (ih : ∀ r rs₁' rs₂' flag',
      rs₁'.corrupted = C₀ ∧ rs₂'.corrupted = C₀ ∧ ((0 : Fin 1) ∈ C₀ → rs₁'.inner = flag') →
      ((adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
          (liftAdaptiveNet (cont r)) rs₁' >>= f) =
        ((adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
          (liftAdaptiveNet (staticSepSimRun (decide ((0 : Fin 1) ∈ C₀)) (cont r) flag')) rs₂' >>=
          g)) :
    ((adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
        (liftAdaptiveNet (OracleComp.query (.inr (.party 0 x)) >>= cont)) rs₁ >>= f) =
      ((adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
        (liftAdaptiveNet (staticSepSimRun (decide ((0 : Fin 1) ∈ C₀))
          (OracleComp.query (.inr (.party 0 x)) >>= cont) flag)) rs₂ >>= g) := by
  rw [liftAdaptiveNet_bind, staticSepSimRun_bind, liftAdaptiveNet_bind]
  rw [runFrom_liftAdaptiveNet_bind, runFrom_liftAdaptiveNet_bind, bind_assoc, bind_assoc]
  dsimp only [liftAdaptiveNet, staticSepSimRun]
  erw [Machine.liftRightProgram_query, Machine.runFrom_query, OracleComp.interpret_query]
  by_cases h0 : (0 : Fin 1) ∈ C₀
  · have h01 : (0 : Fin 1) ∈ rs₁.corrupted := hR.1 ▸ h0
    have h1 : ((adaptiveRouter .static staticVsAdaptReal κ C₀).handle
        (.inr (.party 0 x))).run rs₁ = pure (.party none,
          staticVsAdaptReal.recordSnapshot κ true rs₁.corrupted rs₁.trace) := by
      dsimp only [adaptiveRouter, staticVsAdaptReal, StateT.run]
      simp only [h01, ↓reduceIte]
      erw [pure_bind]
    have h2 : (StateT.run (staticSepSimHandler (decide ((0 : Fin 1) ∈ C₀))
        (.inr (.party 0 x))) flag) = pure (.party none, true) := by
      dsimp only [staticSepSimHandler, OracleComp.sumHandler, StateT.run]
      simp only [h0, decide_true, ↓reduceIte]
      rfl
    erw [h1, h2, pure_bind, Machine.liftRightProgram_pure, Machine.runFrom_pure, pure_bind]
    exact ih _ _ rs₂ true ⟨hR.1, hR.2.1, fun _ => rfl⟩
  · have h01 : (0 : Fin 1) ∉ rs₁.corrupted := hR.1 ▸ h0
    have h1 : ((adaptiveRouter .static staticVsAdaptReal κ C₀).handle
        (.inr (.party 0 x))).run rs₁ = pure (.party none, rs₁) := by
      dsimp only [adaptiveRouter, staticVsAdaptReal, StateT.run]
      simp only [h01, ↓reduceIte]
    have h2 : (StateT.run (staticSepSimHandler (decide ((0 : Fin 1) ∈ C₀))
        (.inr (.party 0 x))) flag) = pure (.party none, flag) := by
      dsimp only [staticSepSimHandler, OracleComp.sumHandler, StateT.run]
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    erw [h1, h2]
    simp only [pure_bind]
    erw [Machine.liftRightProgram_pure, Machine.runFrom_pure]
    simp only [pure_bind]
    exact ih _ rs₁ rs₂ flag ⟨hR.1, hR.2.1, fun hc => absurd hc h0⟩

private theorem runFrom_staticSepSim_intertwine (C₀ : Finset (Fin 1)) (κ : ℕ) {α β : Type}
    (netProg :
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (rs₁ : (adaptiveRouter .static staticVsAdaptReal κ C₀).State)
    (rs₂ : (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State)
    (flag : Bool)
    (hR : rs₁.corrupted = C₀ ∧ rs₂.corrupted = C₀ ∧ ((0 : Fin 1) ∈ C₀ → rs₁.inner = flag))
    (f : α × (adaptiveRouter .static staticVsAdaptReal κ C₀).State →
      ProbOracleComp OracleSpec.empty β)
    (g : (α × Bool) × (adaptiveRouter .static staticVsAdaptIdeal κ C₀).State →
      ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a rs₁' rs₂' flag',
      rs₁'.corrupted = C₀ → rs₂'.corrupted = C₀ → ((0 : Fin 1) ∈ C₀ → rs₁'.inner = flag') →
      f (a, rs₁') = g ((a, flag'), rs₂')) :
    ((adaptiveRouter .static staticVsAdaptReal κ C₀).runFrom
        (liftAdaptiveNet netProg) rs₁ >>= f) =
      ((adaptiveRouter .static staticVsAdaptIdeal κ C₀).runFrom
        (liftAdaptiveNet (staticSepSimRun (decide ((0 : Fin 1) ∈ C₀)) netProg flag)) rs₂ >>=
        g) := by
  induction netProg using OracleComp.induction generalizing rs₁ rs₂ flag with
  | pure a =>
    erw [liftAdaptiveNet, liftAdaptiveNet, staticSepSimRun,
      OracleComp.interpret_pure, StateT.run_pure,
      Machine.liftRightProgram_pure, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.runFrom_pure, pure_bind, pure_bind]
    exact hfg a rs₁ rs₂ flag hR.1 hR.2.1 hR.2.2
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | (⟨i, x⟩ | i | nq)
    · rw [liftAdaptiveNet_bind, staticSepSimRun_bind, liftAdaptiveNet_bind]
      rw [runFrom_liftAdaptiveNet_bind, runFrom_liftAdaptiveNet_bind, bind_assoc, bind_assoc]
      obtain ⟨hL, hR1⟩ := runFrom_staticSepSim_sample C₀ κ k rs₁ rs₂ flag
      rw [hL, hR1, bind_map_left, bind_map_left]
      exact bind_congr fun r => ih r rs₁ rs₂ flag hR
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      exact runFrom_staticSepSim_party C₀ κ x cont rs₁ rs₂ flag hR f g ih
    · rw [liftAdaptiveNet_bind, staticSepSimRun_bind, liftAdaptiveNet_bind]
      rw [runFrom_liftAdaptiveNet_bind, runFrom_liftAdaptiveNet_bind, bind_assoc, bind_assoc]
      exact runFrom_staticSepSim_corrupt_net C₀ κ _ rfl (.corrupt i) trivial cont rs₁ rs₂ flag hR
        f g (fun r rs₁' rs₂' flag' h1 h2 h3 => ih r rs₁' rs₂' flag' ⟨h1, h2, h3⟩)
    · rw [liftAdaptiveNet_bind, staticSepSimRun_bind, liftAdaptiveNet_bind]
      rw [runFrom_liftAdaptiveNet_bind, runFrom_liftAdaptiveNet_bind, bind_assoc, bind_assoc]
      exact runFrom_staticSepSim_corrupt_net C₀ κ _ rfl (.net nq) trivial cont rs₁ rs₂ flag hR
        f g (fun r rs₁' rs₂' flag' h1 h2 h3 => ih r rs₁' rs₂' flag' ⟨h1, h2, h3⟩)

private theorem adaptiveExec_staticSep_handle_adv {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR) (κ : ℕ) (a : AdvQ)
    (sA : (A.machine κ).State)
    (rs₁ : (adaptiveRouter .static staticVsAdaptReal κ (A.initial κ)).State)
    (rs₂ : (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).State) (flag : Bool) :
    ((adaptiveExecMachine .static staticVsAdaptReal A κ).handle (.inr a)).run (sA, rs₁) =
      (fun p => (p.1.1, (p.1.2, p.2))) <$>
        (adaptiveRouter .static staticVsAdaptReal κ (A.initial κ)).runFrom
          (liftAdaptiveNet (((A.machine κ).handle a).run sA)) rs₁ ∧
    ((adaptiveExecMachine .static staticVsAdaptIdeal (staticSepSim A) κ).handle (.inr a)).run
        ((sA, flag), rs₂) =
      (fun p => (p.1.1.1, ((p.1.1.2, p.1.2), p.2))) <$>
        (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).runFrom
          (liftAdaptiveNet (staticSepSimRun (decide ((0 : Fin 1) ∈ A.initial κ))
            (((A.machine κ).handle a).run sA) flag)) rs₂ := by
  constructor
  · dsimp only [adaptiveExecMachine, liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
      StateT.run]
    rfl
  · have hsub (s : (A.machine κ).State)
        (rs' : (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).State) :
        (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).runFrom
          (Machine.liftRightProgram (adaptivePartySpec 1 Unit Unit) do
            let __x ← staticSepSimRun (decide ((0 : Fin 1) ∈ A.initial κ))
              (((A.machine κ).handle a).run s) flag
            pure (__x.1.1, __x.1.2, __x.2)) rs' =
        (fun p => ((p.1.1.1, (p.1.1.2, p.1.2)), p.2)) <$>
          (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).runFrom
            (liftAdaptiveNet (staticSepSimRun (decide ((0 : Fin 1) ∈ A.initial κ))
              (((A.machine κ).handle a).run s) flag)) rs' := by
      erw [Machine.liftRightProgram_bind, Machine.runFrom_bind]
      have htail :
          (fun x : ((netSpec AdvQ AdvR a × (A.machine κ).State) × Bool) ×
            (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).State =>
            (adaptiveRouter .static staticVsAdaptIdeal κ (A.initial κ)).runFrom
              (Machine.liftRightProgram (adaptivePartySpec 1 Unit Unit)
                (pure (x.1.1.1, x.1.1.2, x.1.2))) x.2) =
          fun x => pure ((x.1.1.1, (x.1.1.2, x.1.2)), x.2) :=
        funext fun x => by erw [Machine.liftRightProgram_pure, Machine.runFrom_pure]
      rw [htail, map_eq_pure_bind]
    dsimp only [adaptiveExecMachine, liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
      staticSepSim, StateT.run]
    erw [hsub sA rs₂, Functor.map_map]
    rfl

private theorem adaptiveExec_static_sep_eq {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR)
    (Z : AdaptiveEnvironment 1 Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static staticVsAdaptReal A Z κ z =
      adaptiveExec .static staticVsAdaptIdeal (staticSepSim A) Z κ z := by
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  erw [sample_adaptiveExecMachine_init, sample_adaptiveExecMachine_init]
  simp only [staticVsAdaptReal, staticVsAdaptIdeal, AdaptiveProtocol.applyInitialCorruptions,
    staticSepSim, List.finRange_succ, List.finRange_zero, List.foldl_cons, ite_self,
    ProbOracleComp.sample_pure, pure_bind, ProbOracleComp.sample_bind, bind_assoc]
  refine bind_congr fun sA => ?_
  rw [map_eq_pure_bind, map_eq_pure_bind]
  refine Machine.runFrom_intertwine (adaptiveExecMachine .static staticVsAdaptReal A κ)
    (adaptiveExecMachine .static staticVsAdaptIdeal (staticSepSim A) κ) (fun _ => True)
    (fun x₁ x₂ => x₁.1 = x₂.1.1 ∧ x₁.2.corrupted = A.initial κ ∧
      x₂.2.corrupted = A.initial κ ∧ ((0 : Fin 1) ∈ A.initial κ → x₁.2.inner = x₂.1.2))
    (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (sA, _) ((sA, false), _) ⟨rfl, rfl, rfl, fun _ => rfl⟩ (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ _ => rfl) fun q ⟨sA₁, rs₁⟩ ⟨⟨sA₂, flag⟩, rs₂⟩ k₁ k₂ _ ⟨hA, hc1, hc2, hfl⟩ hcont => ?_
  dsimp only at hA; subst hA
  rcases q with (⟨i, x⟩ | _) | a
  · have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    erw [adaptiveExecMachine_handle_inl_party, adaptiveExecMachine_handle_inl_party]
    by_cases h0 : (0 : Fin 1) ∈ A.initial κ
    · have h01 : (0 : Fin 1) ∈ rs₁.corrupted := hc1 ▸ h0
      have h02 : (0 : Fin 1) ∈ rs₂.corrupted := hc2 ▸ h0
      simp only [h01, h02, ↓reduceIte]
      exact hcont none _ _ ⟨rfl, hc1, hc2, hfl⟩
    · have h01 : (0 : Fin 1) ∉ rs₁.corrupted := hc1 ▸ h0
      have h02 : (0 : Fin 1) ∉ rs₂.corrupted := hc2 ▸ h0
      simp only [h01, h02, ↓reduceIte, staticVsAdaptReal, staticVsAdaptIdeal]
      exact hcont none _ _ ⟨rfl, hc1, hc2, fun hc => absurd hc h0⟩
  · erw [adaptiveExecMachine_handle_inl_status, adaptiveExecMachine_handle_inl_status,
      pure_bind, pure_bind, hc1, hc2]
    exact hcont (A.initial κ) _ _ ⟨rfl, hc1, hc2, hfl⟩
  · obtain ⟨hL, hR1⟩ := adaptiveExec_staticSep_handle_adv A κ a sA₁ rs₁ rs₂ flag
    erw [hL, hR1, bind_map_left, bind_map_left]
    exact runFrom_staticSepSim_intertwine (A.initial κ) κ (((A.machine κ).handle a).run sA₁)
      rs₁ rs₂ flag ⟨hc1, hc2, hfl⟩ _ _ fun res rs₁' rs₂' flag' hr1 hr2 hrfl =>
      hcont res.1 (res.2, rs₁') ((res.2, flag'), rs₂') ⟨rfl, hr1, hr2, hrfl⟩

/-- **Static separation security:** `staticVsAdaptReal` emulates `staticVsAdaptIdeal` in
`.static` mode with `0` error and linear simulator overhead `Polynomial.X`. -/
theorem adaptiveEmulatesWithin_static_sep :
    AdaptiveEmulatesWithin .static staticVsAdaptReal staticVsAdaptIdeal Polynomial.X
      (fun _ _ _ => 0) := by
  intro AdvQ AdvR A pA hA
  refine ⟨staticSepSim A, pA, polyBounded_staticSepSim hA, SimPolyBound.refl pA,
    fun Z _ _ κ z => ?_⟩
  rw [adaptiveAdvantage, adaptiveExec_static_sep_eq]
  exact (Game.advantage_self _).le

/-- **Asymptotic static separation security:** `staticVsAdaptReal` emulates `staticVsAdaptIdeal`
in `.static` mode. -/
theorem adaptiveEmulates_static_sep :
    AdaptiveEmulates .static staticVsAdaptReal staticVsAdaptIdeal :=
  adaptiveEmulatesWithin_static_sep.emulates (fun _ _ => negligible_zero)

/-- `1`-query adaptive adversary separating `staticVsAdaptReal` from `staticVsAdaptIdeal`:
starts with `∅`, corrupts party `0` on any activation, and returns the reported `current` bit. -/
@[expose] def sepAdaptAdv : AdaptiveAdversary 1 Unit Unit Unit Unit Bool Unit Bool where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle _ _ := do
      let rep ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) (.corrupt 0)
      pure (match rep with
        | .corrupt (some r) => r.current
        | _ => false, ()) }

/-- `3`-call adaptive environment separating `staticVsAdaptReal` from `staticVsAdaptIdeal`: flips
a secret bit `b := (u == 0)` from `ProbComp.unifFin 1`, activates party `0` iff `b = true`, asks
the adversary to guess via `.inr ()`, and outputs `decide (guess = b)`. -/
@[expose] def sepAdaptEnv : AdaptiveEnvironment 1 Unit Unit Unit Bool := fun _ _ => do
  let u ← ProbOracleComp.sample (ProbComp.unifFin 1)
  if u = 0 then
    let _ ← ProbOracleComp.query (.inl (.party 0 ()))
    let guess ← ProbOracleComp.query (.inr ())
    pure (decide (guess = true))
  else
    let guess ← ProbOracleComp.query (.inr ())
    pure (decide (guess = false))

private theorem polyBounded_sepAdaptAdv : sepAdaptAdv.PolyBounded (Polynomial.C 1) := by
  intro κ
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure () 1, fun _ _ => ?_⟩
  dsimp only [sepAdaptAdv]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private theorem polyBounded_sepAdaptEnv : sepAdaptEnv.PolyBounded (Polynomial.C 3) := by
  intro κ z
  rw [Polynomial.eval_C]
  dsimp only [sepAdaptEnv]
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 2) fun u =>
    ?_).mono (by omega)
  split_ifs
  · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ => ?_
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0
  · refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0).mono (by omega)

private theorem eval_sepAdapt_real_guess (κ : ℕ) (rs : AdaptiveRouterState Bool Bool 1)
    (h0 : (0 : Fin 1) ∉ rs.corrupted) (b : Bool) :
    (Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).runFrom
      (ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inr ()) >>=
        fun guess => pure (decide (guess = b)))
      ((() : (liftAdaptiveAdversary (sepAdaptAdv.machine κ)).State), rs)) =
      pure (decide (rs.inner = b)) := by
  have hhandle : ((adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).handle
      (.inr ())).run ((() : (liftAdaptiveAdversary (sepAdaptAdv.machine κ)).State), rs) =
      pure (rs.inner, ((() : (liftAdaptiveAdversary (sepAdaptAdv.machine κ)).State),
        { rs with corrupted := insert 0 rs.corrupted })) := by
    dsimp only [adaptiveExecMachine, liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
      sepAdaptAdv, StateT.run]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.corruptionReport, StateT.run]
    simp only [h0, ↓reduceIte, pure_bind]
    erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
    rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, hhandle, pure_bind, Machine.runFrom_pure,
    map_pure]

/-- Exact probability-`1` real execution output for `(staticVsAdaptReal, sepAdaptAdv)` against
`sepAdaptEnv`. -/
theorem eval_adaptiveExec_sepAdapt_real (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive staticVsAdaptReal sepAdaptAdv sepAdaptEnv κ z).eval =
      PMF.pure true := by
  simp only [adaptiveExec, Machine.run, Machine.link]
  change Machine.closeEval _ = PMF.pure true
  let x₀ : (adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).State :=
    ((() : Unit), { inner := false, corrupted := ∅, trace := fun _ => [false] })
  have hinit_exec : (adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).init =
      pure x₀ := by
    dsimp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      adaptiveRouter, sepAdaptAdv, staticVsAdaptReal, AdaptiveProtocol.applyInitialCorruptions]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
      List.foldl_nil, ite_self, pure_bind]
    rfl
  erw [hinit_exec, ProbOracleComp.sample_pure, pure_bind]
  dsimp only [sepAdaptEnv]
  erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind,
    Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_unifFin]
  have hbranch : ∀ u : Fin 2,
      Machine.closeEval (Prod.fst <$>
        (adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).runFrom
          (if u = 0 then do
            let _ ← ProbOracleComp.query
              (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inl (.party 0 ()))
            let guess ← ProbOracleComp.query
              (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inr ())
            pure (decide (guess = true))
          else do
            let guess ← ProbOracleComp.query
              (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inr ())
            pure (decide (guess = false)))
          x₀) =
        PMF.pure true := by
    intro u
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
    · simp only [↓reduceIte]
      let x₁ : (adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).State :=
        ((() : Unit), { inner := true, corrupted := ∅, trace := fun _ => [false, true] })
      have hparty :
          ((adaptiveExecMachine .adaptive staticVsAdaptReal sepAdaptAdv κ).handle
            (.inl (.party 0 ()))).run x₀ = pure (none, x₁) := by
        erw [adaptiveExecMachine_handle_inl_party]
        simp only [staticVsAdaptReal, AdaptiveProtocol.recordSnapshot, StateT.run,
          Finset.notMem_empty, ↓reduceIte, pure_bind, List.cons_append, List.nil_append]
        rfl
      erw [Machine.runFrom_bind, Machine.runFrom_query, hparty, pure_bind]
      erw [eval_sepAdapt_real_guess κ x₁.2 (by simp [x₁]) true, Machine.closeEval_pure]
      rfl
    · have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      erw [eval_sepAdapt_real_guess κ x₀.2 (by simp [x₀]) false, Machine.closeEval_pure]
      rfl
  simp_rw [hbranch]
  ext b
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.bind_apply,
    tsum_fintype, PMF.pure_apply]
  cases b <;> norm_num
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

private theorem ideal_erasing_corrupt_intertwine (C₀ : Finset (Fin 1)) (κ : ℕ) {α β : Type}
    (netProg :
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (rs₁ rs₂ : AdaptiveRouterState (staticVsAdaptIdeal.machine κ).State Bool 1)
    (hC : rs₁.corrupted = rs₂.corrupted)
    (f g : α × AdaptiveRouterState (staticVsAdaptIdeal.machine κ).State Bool 1 →
      ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a rs₁' rs₂', rs₁'.corrupted = rs₂'.corrupted → f (a, rs₁') = g (a, rs₂')) :
    ((adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀).runFrom
        (liftAdaptiveNet netProg) rs₁ >>= f) =
      ((adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀).runFrom
        (liftAdaptiveNet netProg) rs₂ >>= g) := by
  refine Machine.runFrom_interpret_intertwine (adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀)
    (adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀)
    (fun q => ProbOracleComp.query
      (spec := adaptiveProtocolSpec 1 Unit Unit Unit Unit Bool) (Sum.inr q))
    (fun q => ProbOracleComp.query
      (spec := adaptiveProtocolSpec 1 Unit Unit Unit Unit Bool) (Sum.inr q))
    (fun _ => True) (fun s₁ s₂ => s₁.corrupted = s₂.corrupted) netProg
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs₁ rs₂ hC f g
    (fun a s₁' s₂' hs => hfg a s₁' s₂' hs)
    fun q s₁' s₂' k₁ k₂ _ hs hcont => ?_
  erw [Machine.runFrom_query, Machine.runFrom_query]
  dsimp only [adaptiveRouter, staticVsAdaptIdeal, AdaptiveProtocol.corruptionReport, StateT.run]
  cases q with
  | party i x =>
    by_cases hi : i ∈ s₁'.corrupted
    · have hi2 : i ∈ s₂'.corrupted := hs ▸ hi
      simp only [hi, hi2, ↓reduceIte, pure_bind]
      exact hcont (.party none) _ _ hs
    · have hi2 : i ∉ s₂'.corrupted := hs ▸ hi
      simp only [hi, hi2, ↓reduceIte]
      exact hcont (.party none) _ _ hs
  | corrupt i =>
    by_cases hi : i ∈ s₁'.corrupted
    · have hi2 : i ∈ s₂'.corrupted := hs ▸ hi
      simp only [hi, hi2, ↓reduceIte]
      exact hcont (.corrupt (some { current := false, history := none })) _ _ hs
    · have hi2 : i ∉ s₂'.corrupted := hs ▸ hi
      simp only [hi, hi2, ↓reduceIte]
      exact hcont (.corrupt (some { current := false, history := none })) _ _ (by simp [hs])
  | net nq =>
    simp only [pure_bind]
    exact hcont (.net ()) _ _ hs

private theorem sepAdapt_ideal_party0_noop {AdvQ AdvR : Type}
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR) (κ : ℕ)
    (sA : (S.machine κ).State)
    (rs : AdaptiveRouterState (staticVsAdaptIdeal.machine κ).State Bool 1)
    (k : ProbOracleComp (adaptiveExecSpec 1 Unit Unit AdvQ AdvR) Bool) :
    Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
        (ProbOracleComp.query (.inl (.party 0 ())) >>= fun _ => k) (sA, rs) =
      Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom k (sA, rs) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_party]
  have hstep :
      ((if (0 : Fin 1) ∈ rs.corrupted then pure (none, (sA, rs))
        else ((staticVsAdaptIdeal.machine κ).handle (.inl (0, ()))).run rs.inner >>= fun p =>
          pure (p.1, (sA, staticVsAdaptIdeal.recordSnapshot κ p.2 rs.corrupted rs.trace))) >>=
          fun x => Prod.fst <$>
            (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom k x.2) =
      Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom k
        (sA, if (0 : Fin 1) ∈ rs.corrupted then rs
          else staticVsAdaptIdeal.recordSnapshot κ () rs.corrupted rs.trace) := by
    by_cases h0 : (0 : Fin 1) ∈ rs.corrupted
    · simp only [h0, ↓reduceIte, pure_bind]
      rfl
    · simp only [h0, ↓reduceIte, staticVsAdaptIdeal, StateT.run, pure_bind]
      rfl
  erw [map_bind, hstep]
  rw [map_eq_pure_bind, map_eq_pure_bind]
  refine Machine.runFrom_intertwine (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ)
    (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ) (fun _ => True)
    (fun x₁ x₂ => x₁.1 = x₂.1 ∧ x₁.2.corrupted = x₂.2.corrupted) k
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (sA, if (0 : Fin 1) ∈ rs.corrupted then rs
      else staticVsAdaptIdeal.recordSnapshot κ () rs.corrupted rs.trace)
    (sA, rs) ⟨rfl, by
      dsimp only
      erw [apply_ite AdaptiveRouterState.corrupted]
      simp only [AdaptiveProtocol.recordSnapshot, ite_self]⟩ (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ _ => rfl) fun q ⟨sA₁, rs₁⟩ ⟨sA₂, rs₂⟩ k₁ k₂ _ ⟨hA, hC⟩ hcont => ?_
  dsimp only at hA; subst hA
  rcases q with (⟨i, x⟩ | _) | a
  · erw [adaptiveExecMachine_handle_inl_party, adaptiveExecMachine_handle_inl_party]
    by_cases hi : i ∈ rs₁.corrupted
    · have hi2 : i ∈ rs₂.corrupted := hC ▸ hi
      simp only [hi, hi2, ↓reduceIte]
      exact hcont none _ _ ⟨rfl, hC⟩
    · have hi2 : i ∉ rs₂.corrupted := hC ▸ hi
      simp only [hi, hi2, ↓reduceIte, staticVsAdaptIdeal]
      exact hcont none _ _ ⟨rfl, by simpa [AdaptiveProtocol.recordSnapshot] using hC⟩
  · erw [adaptiveExecMachine_handle_inl_status, adaptiveExecMachine_handle_inl_status,
      pure_bind, pure_bind, hC]
    exact hcont rs₂.corrupted _ _ ⟨rfl, hC⟩
  · change (fun p => (p.1.1, (p.1.2, p.2))) <$>
        (adaptiveRouter .adaptive staticVsAdaptIdeal κ (S.initial κ)).runFrom
          (liftAdaptiveNet (((S.machine κ).handle a).run sA₁)) rs₁ >>= k₁ =
      (fun p => (p.1.1, (p.1.2, p.2))) <$>
        (adaptiveRouter .adaptive staticVsAdaptIdeal κ (S.initial κ)).runFrom
          (liftAdaptiveNet (((S.machine κ).handle a).run sA₁)) rs₂ >>= k₂
    erw [bind_map_left, bind_map_left]
    exact ideal_erasing_corrupt_intertwine (S.initial κ) κ _ rs₁ rs₂ hC _ _
      fun res rs₁' rs₂' hC' => hcont res.1 (res.2, rs₁') (res.2, rs₂') ⟨rfl, hC'⟩

private def sepQueryEnv (target : Bool) : AdaptiveEnvironment 1 Unit Unit Unit Bool :=
  fun _ _ => do
    let guess ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inr ())
    pure (decide (guess = target))

private theorem eval_sepAdapt_queryEnv
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool Unit Bool) (κ : ℕ) (z : List Bool)
    (target : Bool) :
    Machine.closeEval
        (ProbOracleComp.sample (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
          fun s => Prod.fst <$>
            (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
              (sepQueryEnv target κ z) s) =
      (Machine.closeEval
        (ProbOracleComp.sample (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
          fun s => Prod.fst <$>
            (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
              (ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inr ()))
              s)).map (fun guess => decide (guess = target)) := by
  simp only [sepQueryEnv]
  erw [Machine.closeEval_bind, Machine.closeEval_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  erw [Machine.runFrom_bind, map_bind, Machine.closeEval_bind, Machine.closeEval_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  erw [Machine.runFrom_pure, map_pure, Machine.closeEval_pure, PMF.pure_map]

/-- For **every** simulator `S`, `sepAdaptEnv` against `(staticVsAdaptIdeal, S)` in `.adaptive`
mode succeeds with exact probability `1 / 2`. -/
theorem eval_adaptiveExec_sepAdapt_ideal_eq_half
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool Unit Bool) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive staticVsAdaptIdeal S sepAdaptEnv κ z).eval true = (2 : ℝ≥0∞)⁻¹ := by
  let μ : PMF Bool :=
    Machine.closeEval
      (ProbOracleComp.sample (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
        fun s => Prod.fst <$>
          (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
            (ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inr ())) s)
  have hsplit :
      (adaptiveExec .adaptive staticVsAdaptIdeal S sepAdaptEnv κ z).eval =
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun u =>
          if u = 0 then μ.map (fun guess => decide (guess = true))
          else μ.map (fun guess => decide (guess = false)) := by
    simp only [adaptiveExec, Machine.run, Machine.link]
    change Machine.closeEval _ = _
    have hcomm :
        (ProbOracleComp.sample (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
          fun s => Prod.fst <$>
            (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
              (sepAdaptEnv κ z) s) =
          ProbOracleComp.sample (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
            fun s => ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun u =>
              Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
                (if u = 0 then do
                  let _ ← ProbOracleComp.query
                    (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inl (.party 0 ()))
                  sepQueryEnv true κ z
                else sepQueryEnv false κ z) s := by
      refine bind_congr fun s => ?_
      dsimp only [sepAdaptEnv, sepQueryEnv]
      erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
    rw [hcomm, Machine.closeEval_bind]
    simp_rw [Machine.closeEval_bind, Machine.closeEval_sample (ProbComp.unifFin 1),
      ProbComp.eval_unifFin]
    pmf_hoist (Probability.PMF.uniformOfFintype (Fin 2))
    refine congrArg _ (funext fun u => ?_)
    split_ifs with hu
    · have hnoop :
          (ProbOracleComp.sample
              (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
            fun s => Prod.fst <$>
              (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
                (ProbOracleComp.query
                  (spec := adaptiveExecSpec 1 Unit Unit Unit Bool) (.inl (.party 0 ())) >>=
                    fun _ => sepQueryEnv true κ z) s) =
          (ProbOracleComp.sample
              (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).init >>=
            fun s => Prod.fst <$>
              (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
                (sepQueryEnv true κ z) s) :=
        bind_congr fun s => sepAdapt_ideal_party0_noop S κ s.1 s.2 (sepQueryEnv true κ z)
      rw [← Machine.closeEval_bind, hnoop, eval_sepAdapt_queryEnv]
    · rw [← Machine.closeEval_bind, eval_sepAdapt_queryEnv]
  rw [hsplit, PMF.bind_apply]
  have hsum : μ true + μ false = 1 := by simpa [Fintype.sum_bool] using μ.tsum_coe
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    Fin.isValue, Bool.decide_eq_true, Bool.decide_eq_false, tsum_fintype, Fin.sum_univ_two,
    ↓reduceIte, PMF.map_apply, Bool.true_eq, Fintype.univ_bool, Finset.sum_ite_eq',
    Finset.mem_insert, Finset.mem_singleton, or_false, one_ne_zero,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.false_eq_true, or_true]
  rw [← mul_add, hsum, mul_one]

/-- **Sharp adaptive concrete separation (`Game.IndistinguishableWithin`):** over any `{Within}`
admitting `sepAdaptEnv`, `(staticVsAdaptReal, sepAdaptAdv)` and `(staticVsAdaptIdeal, S)` have
exact advantage `1 / 2` in `.adaptive` mode, refuting `Game.IndistinguishableWithin` below `1 / 2`.
-/
theorem not_sepAdapt_indistinguishableWithin_lt
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool Unit Bool) (z : List Bool)
    {Resource : Type*} {Within : ℕ → Resource → AdaptiveEnvironment 1 Unit Unit Unit Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r sepAdaptEnv) (hε : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (adaptiveExecGame .adaptive staticVsAdaptReal sepAdaptAdv z)
        (adaptiveExecGame .adaptive staticVsAdaptIdeal S z) Within ε := by
  intro h
  have hadv := h κ r sepAdaptEnv hZ
  have hreal :
      Game.succProbability
          (adaptiveExecGame .adaptive staticVsAdaptReal sepAdaptAdv z sepAdaptEnv κ) = 1 := by
    simp [adaptiveExecGame, eval_adaptiveExec_sepAdapt_real, Game.succProbability]
  have hideal :
      Game.succProbability
          (adaptiveExecGame .adaptive staticVsAdaptIdeal S z sepAdaptEnv κ) = 1 / 2 := by
    rw [adaptiveExecGame, Game.succProbability, eval_adaptiveExec_sepAdapt_ideal_eq_half]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  have heq : Game.advantage
      (adaptiveExecGame .adaptive staticVsAdaptReal sepAdaptAdv z sepAdaptEnv κ)
      (adaptiveExecGame .adaptive staticVsAdaptIdeal S z sepAdaptEnv κ) = 1 / 2 := by
    apply NNReal.eq
    rw [Game.coe_advantage, hreal, hideal]
    norm_num
  rw [heq] at hadv
  exact absurd hadv (not_le_of_gt hε)

/-- **Concrete adaptive separation (`¬ AdaptiveEmulatesWithin .adaptive`):** `staticVsAdaptReal`
cannot `.adaptive`-emulate `staticVsAdaptIdeal` whenever `ε (Polynomial.C 1) (Polynomial.C 3) κ <
1 / 2` at some `κ`. -/
theorem not_adaptiveEmulatesWithin_sepAdapt
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (κ : ℕ) (hε : ε (Polynomial.C 1) (Polynomial.C 3) κ < 1 / 2) :
    ¬ AdaptiveEmulatesWithin .adaptive staticVsAdaptReal staticVsAdaptIdeal g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h Unit Bool sepAdaptAdv (Polynomial.C 1) polyBounded_sepAdaptAdv
  have hle :
      Game.IndistinguishableWithin
        (adaptiveExecGame .adaptive staticVsAdaptReal sepAdaptAdv [])
        (adaptiveExecGame .adaptive staticVsAdaptIdeal S [])
        (fun _ (pZ : Polynomial ℕ) Z => Z.PolyBounded pZ)
        (fun κ' pZ => ε (Polynomial.C 1) pZ κ') := fun κ' pZ Z hZ =>
    hadv Z pZ hZ κ' []
  exact not_sepAdapt_indistinguishableWithin_lt S [] κ (Polynomial.C 3) polyBounded_sepAdaptEnv
    hε hle

/-- **Asymptotic adaptive separation (`¬ AdaptiveEmulates .adaptive`):** `staticVsAdaptReal` does
not `.adaptive`-emulate `staticVsAdaptIdeal` (strictly separating `.static` from `.adaptive`
emulation together with `adaptiveEmulates_static_sep`). -/
theorem not_adaptiveEmulates_sepAdapt :
    ¬ AdaptiveEmulates .adaptive staticVsAdaptReal staticVsAdaptIdeal := by
  intro h
  obtain ⟨S, _, _, hper⟩ := h Unit Bool sepAdaptAdv (Polynomial.C 1) polyBounded_sepAdaptAdv
  obtain ⟨ν, hν, hadv⟩ := hper (Polynomial.C 3)
  have hlow : ∀ κ, (1 / 2 : ℝ≥0) ≤ ν κ := fun κ => by
    have hadvk := hadv sepAdaptEnv polyBounded_sepAdaptEnv κ []
    have hreal :
        Game.succProbability
            ((adaptiveExec .adaptive staticVsAdaptReal sepAdaptAdv sepAdaptEnv κ []).eval) =
          1 := by
      simp [eval_adaptiveExec_sepAdapt_real, Game.succProbability]
    have hideal :
        Game.succProbability
            ((adaptiveExec .adaptive staticVsAdaptIdeal S sepAdaptEnv κ []).eval) =
          1 / 2 := by
      rw [Game.succProbability, eval_adaptiveExec_sepAdapt_ideal_eq_half]
      simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
    have heq : adaptiveAdvantage .adaptive staticVsAdaptReal staticVsAdaptIdeal sepAdaptAdv S
        sepAdaptEnv κ [] = 1 / 2 := by
      apply NNReal.eq
      rw [adaptiveAdvantage, Game.coe_advantage, hreal, hideal]
      norm_num
    simpa [heq] using hadvk
  obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 (1 / 2) (by norm_num)
  have hlt := hm m le_rfl
  simp only [pow_zero, one_mul] at hlt
  exact absurd (hlow m) (not_le_of_gt hlt)

end ConcreteAdaptiveToStatic

end Cslib.Crypto.Protocols.UC
