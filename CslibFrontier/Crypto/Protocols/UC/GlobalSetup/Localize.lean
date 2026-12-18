/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.LocalSecurity
-- Reuses the private `Ambient.share` and `Ambient.lift` laws (already polymorphic in `B`)
-- without modifying `GlobalSetup/Local.lean` or duplicating their proofs.
import all CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local
-- Reuses the private `Ambient.adversary_surjective` and `Ambient.environment_surjective`
-- lemmas for `gEmulatesDummyWithin_empty_iff` without modifying `GlobalSetup/LocalSecurity.lean`.
import all CslibFrontier.Crypto.Protocols.UC.GlobalSetup.LocalSecurity
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Bridging Global-Setup UC to Local-Setup UC and Empty-Setup Equivalences

This module establishes two bridges between global-setup UC
(`CslibFrontier.Crypto.Protocols.UC.GlobalSetup`) and plain local-setup UC
(`CslibFrontier.Crypto.Protocols.UC.Emulation`,
`CslibFrontier.Crypto.Protocols.UC.DummyAdversary`) in this library's call-bounded,
fixed-`n`-party, static-corruption port model:

1. **Empty global setup (`Ambient`):** extends `Ambient.gEmulatesWithin_empty_iff` to concrete
   dummy-adversary emulation (`Ambient.gEmulatesDummyWithin_empty_iff`), concrete realization
   (`Ambient.gRealizesWithin_empty_iff`), and the asymptotic notions
   (`Ambient.gEmulates_empty_iff`, `Ambient.gEmulatesDummy_empty_iff`,
   `Ambient.gRealizes_empty_iff`).
2. **Arbitrary global setup localization (`UC`):** closes any global-setup protocol `π` against a
   private local copy of `G` via `localizeSetup G π`, embeds plain adversaries and environments
   without `GSpec` access (`extendAdv`, `extendEnv`), and internalizes a global simulator's setup
   calls via a private copy of `G` (`localizeAdv`). Whenever `G` has a polynomial call budget
   `G.PolyBounded pG`, global-setup emulation of a plain protocol `φ.toGlobalProtocol` (and in
   particular global-setup realization `GRealizesWithin` / `GRealizes` of any ideal functionality
   `F`) implies plain-UC emulation/realization of `localizeSetup G π` with the exact same
   distinguishing error and simulator call overhead `g * (pG + 1) + pG`.

## Model and scope

* All definitions and theorems in this module are original library results in the statistical,
  call-bounded, fixed-`n`-party, static-corruption port model (`#6043`), where budgets
  (`Machine.IsBounded`, `PolyBounded`) count oracle calls and private samples per activation and
  leave local computation unbounded. No equivalence to polynomial-time interactive Turing machine
  GUC/EUC is claimed.
* Together with the non-programmability separations in
  `CslibFrontier.Crypto.Protocols.UC.GlobalSetup` (`localCoinProto_realizes_indepCoinFunc` vs.
  `not_gRealizes_coinSetup`) and
  `CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete`,
  `GRealizes.localize` witnesses that shared global-setup UC realization is strictly stronger than
  local-setup plain UC realization.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalSetup.PolyBounded`: polynomial call-count bound on a global
  setup's initialization and activations.
* `Cslib.Crypto.Protocols.UC.Protocol.toGlobalProtocol`: viewing a plain protocol as a global-setup
  protocol making no `GSpec` queries.
* `Cslib.Crypto.Protocols.UC.localizeSetup`: closing a global-setup protocol against a private
  local copy of `G`.
* `Cslib.Crypto.Protocols.UC.extendAdv`, `Cslib.Crypto.Protocols.UC.extendEnv`: embedding plain
  adversaries and environments into the `GSpec`-global-setup model without querying `GSpec`.
* `Cslib.Crypto.Protocols.UC.localizeAdv`: internalizing a global-setup adversary/simulator's
  `GSpec` queries against a private copy of `G`.

## Main results

* `Cslib.Crypto.Protocols.UC.Ambient.gEmulatesDummyWithin_empty_iff`,
  `Cslib.Crypto.Protocols.UC.Ambient.gRealizesWithin_empty_iff`,
  `Cslib.Crypto.Protocols.UC.Ambient.gEmulates_empty_iff`,
  `Cslib.Crypto.Protocols.UC.Ambient.gEmulatesDummy_empty_iff`,
  `Cslib.Crypto.Protocols.UC.Ambient.gRealizes_empty_iff`: exact equivalences between empty
  global-setup UC and plain UC across concrete dummy, concrete realization, and asymptotic layers.
* `Cslib.Crypto.Protocols.UC.globalExec_extend`: exact program equality between executing
  `(π, extendAdv GSpec A, extendEnv GSpec Z)` with shared `G` and executing
  `(localizeSetup G π, A, Z)` in plain UC.
* `Cslib.Crypto.Protocols.UC.eval_globalExec_toGlobalProtocol_extendEnv`,
  `Cslib.Crypto.Protocols.UC.eval_globalExec_ideal_extendEnv`: exact output-distribution equality
  internalizing `G` into `localizeAdv G S` for any plain protocol or ideal functionality.
* `Cslib.Crypto.Protocols.UC.localizeAdv_polyBounded`: call-budget bound `pS * (pG + 1) + pG` for
  `localizeAdv G S`.
* `Cslib.Crypto.Protocols.UC.GEmulatesWithin.localize_toGlobalProtocol`,
  `Cslib.Crypto.Protocols.UC.GEmulatesDummyWithin.localize_toGlobalProtocol`,
  `Cslib.Crypto.Protocols.UC.GEmulates.localize_toGlobalProtocol`,
  `Cslib.Crypto.Protocols.UC.GRealizesWithin.localize`,
  `Cslib.Crypto.Protocols.UC.GRealizes.localize`: global-setup emulation/realization implies
  local-setup plain UC emulation/realization under `G.PolyBounded pG`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ BackQ BackR AdvQ AdvR α : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-! ### Global setup budgets, protocol lifting, and setup localization -/

/-- Polynomial oracle-call-count bound on a global setup: initialization and every activation of
`G κ` make at most `p.eval κ` calls (counting private random samples). -/
@[expose] def GlobalSetup.PolyBounded {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (p : Polynomial ℕ) : Prop :=
  ∀ κ, (G κ).IsBounded (p.eval κ)

/-- View a plain `Protocol` (which makes no setup queries) as a `GlobalProtocol` over `GSpec`. -/
@[expose] def Protocol.toGlobalProtocol (φ : Protocol n In Out NetQ NetR) :
    GlobalProtocol n In Out NetQ NetR GSpec :=
  fun κ C => {
    State := (φ κ C).State
    init := (φ κ C).init
    handle q s :=
      ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec)
        (fun e => e.elim) (((φ κ C).handle q).run s) }

/-- Lifting an ideal functionality's plain protocol agrees with
`IdealFunctionality.toGlobalProtocol`. -/
theorem toGlobalProtocol_ideal (F : IdealFunctionality n In Out BackQ BackR) :
    F.toProtocol.toGlobalProtocol (GSpec := GSpec) = F.toGlobalProtocol := by
  funext κ C
  refine congrArg (Machine.mk F.State (F.init κ C)) (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, x⟩ | q <;> exact ProbOracleComp.simulate_sample _ _

/-- Close a global-setup protocol `π` against a private local copy of `G` (not exposed directly to
the environment or adversary), producing an ordinary plain-UC `Protocol`. -/
@[expose] def localizeSetup (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec) : Protocol n In Out NetQ NetR :=
  fun κ C => (π κ C).comp (G κ)

/-- Embed a plain adversary into the `GSpec`-global-setup model without querying `GSpec`. -/
@[expose] def extendAdv (GSpec : ιG → Type) (A : Adversary n AdvQ AdvR NetQ NetR) :
    GlobalAdversary n AdvQ AdvR NetQ NetR GSpec :=
  fun κ C => Ambient.extend GSpec (A κ C)

/-- Embed a plain environment into the `GSpec`-global-setup model without querying `GSpec`. -/
@[expose] def extendEnv (GSpec : ιG → Type) (Z : Environment n In Out AdvQ AdvR) :
    GlobalEnvironment n In Out AdvQ AdvR GSpec :=
  fun κ z => ProbOracleComp.simulate (Ambient.extra GSpec) (Z κ z)

/-- Pass left-port queries through unchanged while answering right-port `GSpec` queries with a
private closed machine `M`. -/
private def passLeft {ιL ιG : Type} (L : ιL → Type) {GSpec : ιG → Type}
    (M : Machine OracleSpec.empty GSpec) : Machine L (L ⊕ₒ GSpec) where
  State := M.State
  init := M.init
  handle
    | .inl q => StateT.lift (ProbOracleComp.query (spec := L) q)
    | .inr g => fun s =>
        ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := L)
          (fun e => e.elim) ((M.handle g).run s)

/-- Internalize a global-setup adversary/simulator `S` into a plain-UC adversary by answering `S`'s
`GSpec` queries with a private local copy of `G`. -/
def localizeAdv (G : GlobalSetup GSpec) (S : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec) :
    Adversary n AdvQ AdvR NetQ NetR :=
  fun κ C => (S κ C).comp (passLeft (netSpec NetQ NetR) (G κ))

/-- Extending the plain dummy adversary to any global setup interface yields `gDummyAdversary`. -/
@[simp] theorem extendAdv_dummyAdversary (GSpec : ιG → Type) :
    extendAdv GSpec (dummyAdversary n NetQ NetR) = gDummyAdversary n NetQ NetR GSpec := by
  funext κ C
  dsimp only [extendAdv, Ambient.extend, dummyAdversary, gDummyAdversary, Machine.id]
  congr 1 with q s : 2

/-! ### Budgets for localization and embedding -/

/-- Extending a plain adversary without setup calls preserves its polynomial call budget. -/
theorem extendAdv_polyBounded (GSpec : ιG → Type) {A : Adversary n AdvQ AdvR NetQ NetR}
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) : (extendAdv GSpec A).PolyBounded pA := by
  intro κ C
  refine ⟨(hA κ C).1, fun q s => ?_⟩
  dsimp only [extendAdv, Ambient.extend]
  exact ProbOracleComp.isQueryBounded_simulate_withSamples (fun _ => .query _) ((hA κ C).2 q s)

/-- Extending a plain environment without setup calls preserves its polynomial call budget. -/
theorem extendEnv_polyBounded (GSpec : ιG → Type) {Z : Environment n In Out AdvQ AdvR}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) : (extendEnv GSpec Z).PolyBounded pZ :=
  fun κ z => ProbOracleComp.isQueryBounded_simulate_withSamples (fun _ => .query _) (hZ κ z)

/-- Closing a bounded global-setup protocol against a bounded global setup yields a bounded plain
protocol. -/
theorem localizeSetup_polyBounded {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ NetR GSpec} {pG pπ : Polynomial ℕ}
    (hG : G.PolyBounded pG) (hπ : π.PolyBounded pπ) :
    (localizeSetup G π).PolyBounded (pπ * (pG + 1) + pG) := fun κ C => by
  simp only [localizeSetup, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact (hπ κ C).comp (hG κ)

/-- Internalizing a global-setup simulator with budget `pS` over a global setup with budget `pG`
gives a plain adversary with budget `pS * (pG + 1) + pG`. -/
theorem localizeAdv_polyBounded {G : GlobalSetup GSpec}
    {S : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec} {pG pS : Polynomial ℕ}
    (hG : G.PolyBounded pG) (hS : S.PolyBounded pS) :
    (localizeAdv G S).PolyBounded (pS * (pG + 1) + pG) := fun κ C => by
  let P := passLeft (netSpec NetQ NetR) (G κ)
  have hPinit : OracleComp.IsQueryBounded P.init (pG.eval κ) := (hG κ).1
  have hPhandler : ∀ (q : ℕ ⊕ (NetQ ⊕ ιG)) (s : P.State),
      OracleComp.IsQueryBounded ((P.handler q).run s) (pG.eval κ + 1) := by
    intro q s
    rcases q with k | nq | g
    · change OracleComp.IsQueryBounded
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) _
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k)).mono
          (Nat.le_add_left 1 _))
    · change OracleComp.IsQueryBounded
          ((StateT.lift (ProbOracleComp.query (spec := netSpec NetQ NetR) nq)).run s) _
      exact (ProbOracleComp.isQueryBounded_run_lift_query nq s).mono (Nat.le_add_left 1 _)
    · change OracleComp.IsQueryBounded
          (ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := netSpec NetQ NetR)
            (fun e => e.elim) (((G κ).handle g).run s)) _
      exact (ProbOracleComp.isQueryBounded_simulate_withSamples (fun e => e.elim)
        ((hG κ).2 g s)).mono (Nat.le_succ _)
  simp only [localizeAdv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  refine ⟨(hPinit.bind fun _ => (hS κ C).1.bind fun _ => .pure _ 0).mono
    (by rw [mul_add, mul_one]; omega), fun q ⟨sS, sG⟩ => ?_⟩
  have hrun : OracleComp.IsQueryBounded (P.runFrom (((S κ C).handle q).run sS) sG)
      (pS.eval κ * (pG.eval κ + 1)) :=
    OracleComp.IsCostBounded.run_interpret hPhandler
      (((hS κ C).2 q sS).isCostBounded_mul_of_forall_le fun _ => le_rfl) sG
  change OracleComp.IsQueryBounded
    (Equiv.prodAssoc _ _ _ <$> P.runFrom (((S κ C).handle q).run sS) sG) _
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hrun).mono (Nat.le_add_right _ _)

/-! ### Empty-setup equivalences (`Ambient`) -/

namespace Ambient

variable {MQ MR : Type}

/-- Empty global setup preserves and reflects concrete dummy-adversary emulation with identical
simulator budget and error. -/
theorem gEmulatesDummyWithin_empty_iff (π : Protocol n In Out NetQ NetR)
    (φ : Protocol n In Out MQ MR) (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) :
    GEmulatesDummyWithin emptySetup π φ pD ε ↔ EmulatesDummyWithin π φ pD ε := by
  have hdummy : gDummyAdversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) OracleSpec.empty =
      adversary (dummyAdversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) :=
    (extendAdv_dummyAdversary OracleSpec.empty).symm
  simp only [GEmulatesDummyWithin, EmulatesDummyWithin, hdummy, adversary_surjective.exists,
    environment_surjective.forall, adversary_polyBounded, environment_polyBounded,
    gAdvantage, advantage, globalExec_empty]

/-- Empty global setup preserves and reflects concrete ideal-functionality realization with
identical simulator overhead and error. -/
theorem gRealizesWithin_empty_iff (π : Protocol n In Out NetQ NetR)
    (F : IdealFunctionality n In Out BackQ BackR) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    GRealizesWithin emptySetup π F g ε ↔ RealizesWithin π F g ε :=
  gEmulatesWithin_empty_iff π F.toProtocol g ε

/-- Empty global setup preserves and reflects asymptotic UC emulation. -/
theorem gEmulates_empty_iff (π : Protocol n In Out NetQ NetR) (φ : Protocol n In Out MQ MR) :
    GEmulates emptySetup π φ ↔ Emulates π φ := by
  simp only [GEmulates, Emulates, adversary_surjective.forall, adversary_surjective.exists,
    environment_surjective.forall, adversary_polyBounded, environment_polyBounded,
    gAdvantage, advantage, globalExec_empty]

/-- Empty global setup preserves and reflects asymptotic dummy-adversary UC emulation. -/
theorem gEmulatesDummy_empty_iff (π : Protocol n In Out NetQ NetR) (φ : Protocol n In Out MQ MR) :
    GEmulatesDummy emptySetup π φ ↔ EmulatesDummy π φ := by
  rw [← gEmulates_iff_gEmulatesDummy, ← emulates_iff_emulatesDummy, gEmulates_empty_iff]

/-- Empty global setup preserves and reflects asymptotic ideal-functionality UC realization. -/
theorem gRealizes_empty_iff (π : Protocol n In Out NetQ NetR)
    (F : IdealFunctionality n In Out BackQ BackR) :
    GRealizes emptySetup π F ↔ Realizes π F :=
  gEmulates_empty_iff π F.toProtocol

end Ambient

/-! ### Real-world and ideal-world execution equalities -/

/-- Exact program equality (real world): running a global-setup protocol `π` with an extended plain
adversary and extended plain environment against `G` equals running `localizeSetup G π` in plain
UC. -/
theorem globalExec_extend (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    GlobalExec G π (extendAdv GSpec A) C (extendEnv GSpec Z) κ z =
      exec (localizeSetup G π) A C Z κ z := by
  unfold GlobalExec gExecMachine extendAdv extendEnv exec execMachine localizeSetup
  rw [Machine.run_comp, Machine.link_comp, Ambient.lift, Ambient.share, corruptRouter_comp,
    Machine.run_comp, Machine.run_comp]

private theorem sample_closeProgram_empty (p : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp.sample (spec := OracleSpec.empty) (Machine.closeProgram p) = p := by
  rw [← Machine.simulate_closed (fun e : Empty => e.elim)]
  have hq : (fun e : Empty => (e.elim : ProbOracleComp OracleSpec.empty (OracleSpec.empty e))) =
      ProbOracleComp.query := funext fun e => e.elim
  rw [hq, ProbOracleComp.simulate_query_self]

private theorem runFrom_simulate_empty (M : Machine OracleSpec.empty GSpec)
    (p : ProbOracleComp OracleSpec.empty α) (s : M.State) :
    M.runFrom (ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec)
      (fun e => e.elim) p) s = (fun a => (a, s)) <$> p := by
  rw [Machine.simulate_closed, Machine.runFrom_sample, sample_closeProgram_empty]

private theorem routeCorrupt_toGlobalProtocol_handle (φ : Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (κ : ℕ) (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : (φ κ C).State) :
    ((routeCorrupt C (φ.toGlobalProtocol (GSpec := GSpec) κ C)).handle q).run s =
      ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec) (fun e => e.elim)
        (((corruptRouter C (φ κ C)).handle q).run s) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | b⟩
  · by_cases hi : i ∈ C <;>
      simp only [routeCorrupt, corruptRouter, Protocol.toGlobalProtocol, hi, ↓reduceIte,
        StateT.run_pure, ProbOracleComp.simulate_pure]
    rfl
  · by_cases hi : i ∈ C <;>
      simp only [routeCorrupt, corruptRouter, routeNet, Protocol.toGlobalProtocol, hi, ↓reduceIte,
        StateT.run_map, StateT.run_pure, ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure]
    rfl
  · simp only [routeCorrupt, corruptRouter, routeNet, Protocol.toGlobalProtocol, StateT.run_map,
      ProbOracleComp.simulate_map]
    rfl

private theorem liftNetWithG_sample (p : ProbComp α) :
    liftNetWithG (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (GSpec := GSpec)
      (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  simp only [liftNetWithG, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

private theorem runFrom_swap_liftNetWithG
    {NQ NR : Type}
    (R : Machine GSpec (protocolSpec n In Out NQ NR ⊕ₒ GSpec))
    (K : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    (G₀ : Machine OracleSpec.empty GSpec)
    (P : Machine (netSpec NQ NR) (netSpec NQ NR ⊕ₒ GSpec))
    (fΦ : K.State → R.State) (fG : P.State → G₀.State)
    (hR_net : ∀ nq (sΦ : K.State),
      (R.handle (.inl (.inr nq))).run (fΦ sΦ) =
        Prod.map _root_.id fΦ <$>
          ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec) (fun e => e.elim)
            ((K.handle (.inr nq)).run sΦ))
    (hR_g : ∀ g (sΦ : R.State),
      (R.handle (.inr g)).run sΦ = (fun r => (r, sΦ)) <$> ProbOracleComp.query (spec := GSpec) g)
    (hP_net : ∀ nq (sG : P.State),
      (P.handle (.inl nq)).run sG =
        (fun r => (r, sG)) <$> ProbOracleComp.query (spec := netSpec NQ NR) nq)
    (hP_g : ∀ g (sG : P.State),
      ∃ m : ProbOracleComp OracleSpec.empty (GSpec g × P.State),
        (P.handle (.inr g)).run sG =
          ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := netSpec NQ NR)
            (fun e => e.elim) m ∧
        (G₀.handle g).run (fG sG) = Prod.map _root_.id fG <$> m)
    (prog : ProbOracleComp (netSpec NQ NR ⊕ₒ GSpec) α)
    (sΦ : K.State) (sG : P.State) :
    G₀.runFrom (R.runFrom (liftNetWithG (n := n) (In := In) (Out := Out) prog) (fΦ sΦ)) (fG sG) =
      (fun p : (α × P.State) × K.State =>
        let (ag, sΦ') := p; let (a, sG') := ag; ((a, fΦ sΦ'), fG sG')) <$>
        K.runFrom (liftNet (P.runFrom prog sG)) sΦ := by
  induction prog using ProbOracleComp.induction generalizing sΦ sG with
  | pure a => rfl
  | sample_bind k cont ih =>
    have hL : liftNetWithG (n := n) (In := In) (Out := Out)
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= fun r => liftNetWithG (cont r) := by
      dsimp only [liftNetWithG]
      rw [OracleComp.interpret_bind]
      exact congrArg (· >>= _) (liftNetWithG_sample _)
    rw [hL, liftNet, Machine.runFrom_sample_bind R, Machine.runFrom_sample_bind G₀,
      Machine.runFrom_sample_bind P, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_sample, Machine.runFrom_sample_bind K, map_bind]
    exact bind_congr fun r => ih r sΦ sG
  | query_bind q cont ih =>
    rcases q with nq | g
    · have hL : liftNetWithG (n := n) (In := In) (Out := Out)
          (ProbOracleComp.query (spec := netSpec _ _ ⊕ₒ GSpec) (.inl nq) >>= cont) =
          ProbOracleComp.query (spec := protocolSpec _ _ _ _ _ ⊕ₒ GSpec) (.inl (.inr nq)) >>=
            fun r => liftNetWithG (cont r) := by
        dsimp only [liftNetWithG]
        rw [OracleComp.interpret_bind, ProbOracleComp.interpret_query]
      rw [hL, liftNet, Machine.runFrom_bind R, Machine.runFrom_query R, hR_net, bind_map_left,
        Machine.runFrom_bind G₀, runFrom_simulate_empty, bind_map_left,
        Machine.runFrom_bind P, Machine.runFrom_query P, hP_net, bind_map_left,
        Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
        Machine.runFrom_bind K, Machine.runFrom_query K, map_bind]
      exact bind_congr fun (r, sΦ') => ih r sΦ' sG
    · have hL : liftNetWithG (n := n) (In := In) (Out := Out)
          (ProbOracleComp.query (spec := netSpec _ _ ⊕ₒ GSpec) (.inr g) >>= cont) =
          ProbOracleComp.query (spec := protocolSpec _ _ _ _ _ ⊕ₒ GSpec) (.inr g) >>=
            fun r => liftNetWithG (cont r) := by
        dsimp only [liftNetWithG]
        rw [OracleComp.interpret_bind, ProbOracleComp.interpret_query]
      obtain ⟨m, hPm, hGm⟩ := hP_g g sG
      rw [hL, liftNet, Machine.runFrom_bind R, Machine.runFrom_query R, hR_g, bind_map_left,
        Machine.runFrom_bind G₀, Machine.runFrom_query G₀, hGm, bind_map_left,
        Machine.runFrom_bind P, Machine.runFrom_query P, hPm, Machine.simulate_closed,
        Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
        Machine.runFrom_sample_bind K, sample_closeProgram_empty, map_bind]
      exact bind_congr fun (r, sG') => ih r sΦ sG'

/-- Restrict a closed machine exporting `E ⊕ₒ GSpec` to its left export `E`. -/
private def restrictExecMachine {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty (E ⊕ₒ GSpec)) : Machine OracleSpec.empty E where
  State := M.State
  init := M.init
  handle q := M.handle (.inl q)

private theorem run_simulate_extra_eq_restrict {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty (E ⊕ₒ GSpec)) (Z : ProbOracleComp E α) :
    M.run (ProbOracleComp.simulate (Ambient.extra GSpec) Z) = (restrictExecMachine M).run Z := by
  simp only [Machine.run]
  congr 1
  have h := Machine.link_simulate_left M (restrictExecMachine M) _root_.id
    (Ambient.extra GSpec) ProbOracleComp.query (id_map _).symm
    (fun q s => by
      rw [ProbOracleComp.simulate_query_self]
      refine Eq.trans ?_ (id_map _).symm
      exact Machine.runFrom_query M (.inl q) s) Z
  rwa [ProbOracleComp.simulate_query_self] at h

/-- Exact output-distribution equality (ideal / plain-target world): executing any plain protocol
`φ.toGlobalProtocol` with global simulator `S` against an extended plain environment `extendEnv Z`
has the exact same output law as executing `φ` with `localizeAdv G S` against `Z` in plain UC. -/
theorem eval_globalExec_toGlobalProtocol_extendEnv (G : GlobalSetup GSpec)
    (φ : Protocol n In Out NetQ NetR)
    (S : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (GlobalExec G (φ.toGlobalProtocol (GSpec := GSpec)) S C (extendEnv GSpec Z) κ z).eval =
      (exec φ (localizeAdv G S) C Z κ z).eval := by
  rw [GlobalExec, extendEnv, run_simulate_extra_eq_restrict, exec]
  let R := shareRight (routeCorrupt C (φ.toGlobalProtocol (GSpec := GSpec) κ C))
  let K := corruptRouter C (φ κ C)
  let P := passLeft (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (G κ)
  let fΦ : K.State → R.State := _root_.id
  let fG : P.State → (G κ).State := _root_.id
  let swapState :
      ((S κ C).State × P.State) × K.State → ((S κ C).State × R.State) × (G κ).State :=
    fun p => let (sg, sΦ) := p; let (sS, sG) := sg; ((sS, fΦ sΦ), fG sG)
  refine Machine.eval_run_map_state
    (restrictExecMachine (gExecMachine G (φ.toGlobalProtocol (GSpec := GSpec)) S κ C))
    (execMachine φ (localizeAdv G S) κ C) swapState ?_ ?_ (Z κ z)
  · dsimp only [restrictExecMachine, gExecMachine, execMachine, localizeAdv, passLeft,
      Machine.comp, gLiftAdversary, shareRight, routeCorrupt, Protocol.toGlobalProtocol,
      liftAdversary, Machine.liftRight, corruptRouter, swapState, fΦ, fG]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
    exact PMF.bind_comm _ _ _
  · have hR_handle : ∀ q (s : K.State),
        (R.handle (.inl q)).run (fΦ s) =
          Prod.map _root_.id fΦ <$>
            ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec) (fun e => e.elim)
              ((K.handle q).run s) := fun q s => by
      change ((routeCorrupt C (φ.toGlobalProtocol (GSpec := GSpec) κ C)).handle q).run s =
        Prod.map _root_.id _root_.id <$>
          ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec) (fun e => e.elim)
            (((corruptRouter C (φ κ C)).handle q).run s)
      rw [Prod.map_id, id_map]
      exact routeCorrupt_toGlobalProtocol_handle (GSpec := GSpec) φ C κ q s
    rintro (⟨i, x⟩ | a) ⟨⟨sS, sG⟩, sΦ⟩
    · change (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> R.runFrom
          ((StateT.lift (ProbOracleComp.query (spec := protocolSpec _ _ _ _ _ ⊕ₒ GSpec)
            (.inl (.inl (i, x))))).run sS) (fΦ sΦ)) (fG sG)) =
        Prod.map _root_.id swapState <$> (Equiv.prodAssoc _ _ _ <$> K.runFrom
          ((StateT.lift (ProbOracleComp.query (spec := protocolSpec _ _ _ _ _)
            (.inl (i, x)))).run (sS, sG)) sΦ)
      rw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map R, Machine.runFrom_query R,
        hR_handle (.inl (i, x)) sΦ, Functor.map_map, Functor.map_map, Machine.runFrom_map (G κ),
        runFrom_simulate_empty, StateT.run_lift, bind_pure_comp, Machine.runFrom_map K,
        Machine.runFrom_query K]
      simp only [Functor.map_map]
      rfl
    · change (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> R.runFrom
          (liftNetWithG (((S κ C).handle a).run sS)) (fΦ sΦ)) (fG sG)) =
        Prod.map _root_.id swapState <$> (Equiv.prodAssoc _ _ _ <$> K.runFrom
          (liftNet (Equiv.prodAssoc _ _ _ <$> P.runFrom (((S κ C).handle a).run sS) sG)) sΦ)
      rw [Machine.runFrom_map (G κ),
        runFrom_swap_liftNetWithG R K (G κ) P fΦ fG (fun nq s => hR_handle (.inr nq) s)
          (fun g s => (StateT.run_lift _ s).trans (bind_pure_comp _ _))
          (fun nq s => (StateT.run_lift _ s).trans (bind_pure_comp _ _))
          (fun g s => ⟨((G κ).handle g).run (fG s), rfl,
            ((congrArg (· <$> _) Prod.map_id).trans (id_map _)).symm⟩)
          (((S κ C).handle a).run sS) sΦ sG,
        liftNet, liftNet, Machine.liftRightProgram_map, Machine.runFrom_map K]
      simp only [Functor.map_map]
      rfl

/-- Exact output-distribution equality for any ideal functionality `F`: executing
`F.toGlobalProtocol` with global simulator `S` against `extendEnv GSpec Z` has the same output law
as executing `F.toProtocol` with `localizeAdv G S` against `Z`. -/
theorem eval_globalExec_ideal_extendEnv (G : GlobalSetup GSpec)
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : GlobalExecAdversary n In Out BackQ BackR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (GlobalExec G F.toGlobalProtocol S C (extendEnv GSpec Z) κ z).eval =
      (exec F.toProtocol (localizeAdv G S) C Z κ z).eval := by
  rw [← toGlobalProtocol_ideal (GSpec := GSpec) F]
  exact eval_globalExec_toGlobalProtocol_extendEnv G F.toProtocol S C Z κ z

/-- Advantage bridge between global-setup execution with `extendAdv` / `extendEnv` and localized
plain-UC execution with `localizeSetup` / `localizeAdv`. -/
theorem gAdvantage_extend_toGlobalProtocol (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    gAdvantage G π (φ.toGlobalProtocol (GSpec := GSpec)) (extendAdv GSpec A) S C
        (extendEnv GSpec Z) κ z =
      advantage (localizeSetup G π) φ A (localizeAdv G S) C Z κ z := by
  rw [gAdvantage, advantage, globalExec_extend, eval_globalExec_toGlobalProtocol_extendEnv]

/-! ### Global-setup to local-setup UC security bridges -/

private theorem simPolyBound_localizeAdv {g pG pA pS : Polynomial ℕ}
    (hSim : SimPolyBound g pA pS) :
    SimPolyBound (g * (pG + 1) + pG) pA (pS * (pG + 1) + pG) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  have hG : pG.eval κ ≤ pG.eval (κ + pA.eval κ) := pG.eval_mono (Nat.le_add_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul (hSim κ) (Nat.add_le_add_right hG 1)) hG

/-- Concrete global-setup emulation of a plain protocol `φ.toGlobalProtocol` implies plain-UC
emulation of `φ` by `localizeSetup G π`, preserving the exact distinguishing error `ε` with
simulator overhead `g * (pG + 1) + pG`. -/
theorem GEmulatesWithin.localize_toGlobalProtocol {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pG g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hG : G.PolyBounded pG) (h : GEmulatesWithin G π (φ.toGlobalProtocol (GSpec := GSpec)) g ε) :
    EmulatesWithin (localizeSetup G π) φ (g * (pG + 1) + pG) ε := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hSim, hadv⟩ := h AdvQ AdvR (extendAdv GSpec A) pA (extendAdv_polyBounded _ hA)
  refine ⟨localizeAdv G S, pS * (pG + 1) + pG, localizeAdv_polyBounded hG hS,
    simPolyBound_localizeAdv hSim, fun C Z pZ hZ κ z => ?_⟩
  rw [← gAdvantage_extend_toGlobalProtocol G π φ A S C Z κ z]
  exact hadv C (extendEnv GSpec Z) pZ (extendEnv_polyBounded _ hZ) κ z

/-- Concrete global-setup dummy-adversary emulation of `φ.toGlobalProtocol` implies plain-UC
dummy-adversary emulation of `φ` by `localizeSetup G π`, with simulator budget `pD * (pG + 1) + pG`
and identical error `ε`. -/
theorem GEmulatesDummyWithin.localize_toGlobalProtocol {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pG pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hG : G.PolyBounded pG)
    (h : GEmulatesDummyWithin G π (φ.toGlobalProtocol (GSpec := GSpec)) pD ε) :
    EmulatesDummyWithin (localizeSetup G π) φ (pD * (pG + 1) + pG) ε := by
  obtain ⟨S, hS, hadv⟩ := h
  refine ⟨localizeAdv G S, localizeAdv_polyBounded hG hS, fun C Z pZ hZ κ z => ?_⟩
  rw [← gAdvantage_extend_toGlobalProtocol G π φ (dummyAdversary n _ _) S C Z κ z,
    extendAdv_dummyAdversary]
  exact hadv C (extendEnv GSpec Z) pZ (extendEnv_polyBounded _ hZ) κ z

/-- Asymptotic global-setup emulation of a plain protocol `φ.toGlobalProtocol` implies plain-UC
emulation of `φ` by `localizeSetup G π`, whenever `G` is polynomially call-bounded. -/
theorem GEmulates.localize_toGlobalProtocol {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pG : Polynomial ℕ} (hG : G.PolyBounded pG)
    (h : GEmulates G π (φ.toGlobalProtocol (GSpec := GSpec))) :
    Emulates (localizeSetup G π) φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hadv⟩ := h AdvQ AdvR (extendAdv GSpec A) pA (extendAdv_polyBounded _ hA)
  refine ⟨localizeAdv G S, pS * (pG + 1) + pG, localizeAdv_polyBounded hG hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨ν, hν, fun C Z hZ κ z => ?_⟩
  rw [← gAdvantage_extend_toGlobalProtocol G π φ A S C Z κ z]
  exact hbound C (extendEnv GSpec Z) (extendEnv_polyBounded _ hZ) κ z

/-- Concrete global-setup realization of an ideal functionality `F` implies plain-UC realization of
`F` by `localizeSetup G π`, with simulator overhead `g * (pG + 1) + pG` and identical error `ε`,
in this library's call-bounded static-corruption port model. -/
theorem GRealizesWithin.localize {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ NetR GSpec} {F : IdealFunctionality n In Out BackQ BackR}
    {pG g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hG : G.PolyBounded pG) (h : GRealizesWithin G π F g ε) :
    RealizesWithin (localizeSetup G π) F (g * (pG + 1) + pG) ε := by
  rw [GRealizesWithin, ← toGlobalProtocol_ideal (GSpec := GSpec) F] at h
  exact h.localize_toGlobalProtocol hG

/-- Asymptotic global-setup realization of an ideal functionality `F` implies plain-UC realization
of `F` by `localizeSetup G π` whenever `G` is polynomially call-bounded, in this library's
call-bounded static-corruption port model. -/
theorem GRealizes.localize {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ NetR GSpec} {F : IdealFunctionality n In Out BackQ BackR}
    {pG : Polynomial ℕ} (hG : G.PolyBounded pG) (h : GRealizes G π F) :
    Realizes (localizeSetup G π) F := by
  rw [GRealizes, ← toGlobalProtocol_ideal (GSpec := GSpec) F] at h
  exact h.localize_toGlobalProtocol hG

end Cslib.Crypto.Protocols.UC
