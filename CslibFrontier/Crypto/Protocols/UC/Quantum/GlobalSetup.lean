/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Machine.SimulateGlobal

/-!
# Quantum UC with a global setup

The global-setup execution of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`, with quantum machines
(`QMachine`) in place of machines. A global setup `G : QGlobalSetup LG GSpec` is, at each security
parameter, a closed functionality (`QFunctionality`: classical state, no register) whose port may
lend wires: a call of `g` lends `LG κ g` wires of the caller, on which `G` acts during the call. The
environment, the adversary (or simulator) and the protocol share the same live instance of `G`, each
lending its own wires.

The execution is built by the classical formula. `qgExecMachine` is `gExecMachine`: the adversary,
lifted past the party port and the global port (`QMachine.gLiftAdversary`), composed with the
corruption-routed protocol whose import of `G` is also exported (`QMachine.shareRight`), all
composed with `G`. `qgExec` is `GlobalExec`: the environment's program run against that closed
machine (`QMachine.run`). The environment calls `GSpec` directly; no adversary or simulator stands
between them, so a simulator may query `G` but cannot program its answers to the environment.

The participants are those of `CslibFrontier.Crypto.Protocols.UC.Quantum.Execution` at the global
ports, as the classical global participants are: `QGlobalExecAdversary` is `QAdversary` calling the
routed network port and `GSpec`, and `QGlobalEnvironment` is `QEnvironmentOn` the execution's ports
and `GSpec`.

With classical participants and a classical setup, the quantum execution and advantage are exactly
`GlobalExec` and `gAdvantage` (`qgExec_ofMachine`, `qgAdvantage_classical`). So the quantum
condition restricted to classical participants is `GEmulatesWithin`
(`gEmulatesWithin_iff_qgAdvantage_toQ`), and a lifted participant has its classical budgets
(`GlobalExecAdversary.toQ_polyBounded`, `GlobalEnvironment.toQ_polyBounded`). No implication
between `QGEmulatesWithin` itself and `GEmulatesWithin` is proved here, in either direction.

## Main definitions

* `QGlobalSetup`, `QGlobalProtocol`, `QGlobalExecAdversary`, `QGlobalEnvironment`, and the
  protocol's budget: participants sharing a global setup whose port may lend wires.
* `QIdealFunctionality.toQGlobalProtocol`: the ideal protocol of a quantum ideal functionality,
  making no calls to `GSpec`.
* `GlobalSetup.toQ`, `GlobalProtocol.toQ`, `GlobalExecAdversary.toQ`, `GlobalEnvironment.toQ`:
  classical participants as quantum ones.
* `qgExecMachine`, `qgExec`, `qgAdvantage`.
* `QGEmulatesWithin`, `QGRealizesWithin`: concrete quantum emulation and realization with a
  shared global setup. As `QEmulatesWithin`, they require finite lending types, the setup's
  included: a port with an infinite lending type cannot be called.

## Main results

* `QGEmulatesWithin.mono`, `QGEmulatesWithin.refl`, `QGEmulatesWithin.trans`.
* `IdealFunctionality.toQ_toQGlobalProtocol`: with nothing lent to `G`, the ideal protocol of a
  classical functionality's lift is the lift of its classical ideal protocol.
* `QMachine.shareRight_ofMachine`, `QMachine.gLiftAdversary_ofMachine`: on classical machines, the
  combinators are the classical ones.
* `GlobalProtocol.toQ_polyBounded`, `GlobalExecAdversary.toQ_polyBounded`,
  `GlobalEnvironment.toQ_polyBounded`: a classical participant has its classical budgets.
* `qgExec_ofMachine`: with classical participants, the quantum execution is `GlobalExec`.
* `qgExec_wires_irrel`: the placement of the protocol's register does not change the execution.
* `qgExec_eq_bind`, `qgExec_of_init_pure`, `qgExec_of_init_map`: the execution unfolded to the
  environment's program against the closed system, on the joint register.
* `qgExecMachine_host_setup`, `qgExecMachine_host_party_of_notMem`,
  `qgExecMachine_host_party_of_mem`, `qgExecMachine_host_adv`: one environment call at a time.
* `qgAdvantage_classical`: for classical participants, the quantum advantage is `gAdvantage`.
* `gEmulatesWithin_iff_qgAdvantage_toQ`: `GEmulatesWithin` is the emulation condition on the
  quantum advantage of the classical participants.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

/-! ### Participants -/

section Participants

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}

/-- A global setup, as `GlobalSetup`: at each security parameter, a closed functionality exporting
`GSpec`, whose call of `g` lends `LG κ g` wires of the caller. It keeps classical state only
(`QFunctionality`), and does not depend on any session's corrupted set. -/
abbrev QGlobalSetup (LG : ℕ → ιG → Type) (GSpec : ιG → Type) : Type 1 :=
  (κ : ℕ) → QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (LG κ) GSpec

/-- An `n`-party protocol in the global-setup model, as `GlobalProtocol`: a quantum machine with
register `O κ` whose activations may call `GSpec`, lending `LG κ` of their wires. -/
abbrev QGlobalProtocol (LG : ℕ → ιG → Type) (GSpec : ιG → Type) (O : ℕ → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (LG κ) GSpec (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)

/-- An adversary in the global-setup execution, as `GlobalExecAdversary`: a `QAdversary` calling
the routed network port and, directly, `GSpec`, lending `LG κ` of its wires to `G`. -/
abbrev QGlobalExecAdversary (LG : ℕ → ιG → Type) (GSpec : ιG → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QAdversary n AdvQ AdvR (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ GSpec)
    (fun κ => Sum.elim (Sum.elim (LP κ) (LN κ)) (LG κ)) LAdv

/-- An environment in the global-setup execution, as `GlobalEnvironment`: a `QEnvironmentOn` the
party port, the adversary and `GSpec`, which it calls directly, lending its own wires; no
adversary or simulator intercepts these calls. -/
abbrev QGlobalEnvironment (LG : ℕ → ιG → Type) (GSpec : ιG → Type)
    (LP : ℕ → Fin n × In → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QEnvironmentOn (fun κ => Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ))
    (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)

end Participants

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
  {ιG : Type} {LG : ℕ → ιG → Type} {GSpec : ιG → Type} {O O₁ O₂ O₃ : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LN₁ : ℕ → NetQ₁ → Type}
  {LN₂ : ℕ → NetQ₂ → Type} {LN₃ : ℕ → NetQ₃ → Type} {LAdv : ℕ → AdvQ → Type}

/-- The ideal protocol of a quantum ideal functionality in the global-setup model, as
`IdealFunctionality.toGlobalProtocol`: `QIdealFunctionality.toQProtocol`, making no calls to
`GSpec`. -/
@[expose] def QIdealFunctionality.toQGlobalProtocol {BackQ BackR : Type} {LB : ℕ → BackQ → Type}
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) :
    QGlobalProtocol n In Out BackQ BackR LG GSpec (fun _ => Empty) LP LB :=
  fun κ C => {
    State := F.State
    init := F.init κ C
    handle
      | .inl (i, x) => fun s => ProbOracleComp.simulate lentOp ((F.onInput κ i x).run s)
      | .inr q => fun s => ProbOracleComp.simulate lentOp ((F.onBackdoor κ q).run s) }

/-! ### Budgets -/

section Budgets

/-- Call budget of every protocol activation, as `GlobalProtocol.PolyBounded`. -/
@[expose] def QGlobalProtocol.PolyBounded (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (π κ C).IsBounded (p.eval κ)

theorem QGlobalProtocol.PolyBounded.mono
    {π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN} {p q : Polynomial ℕ}
    (h : π.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : π.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

end Budgets

/-! ### Classical participants -/

section Classical

/-- A classical global setup as a quantum one: it ignores the wires its callers lend. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.GlobalSetup.toQ (G : GlobalSetup GSpec) :
    QGlobalSetup LG GSpec :=
  fun κ => QMachine.ofMachine _ _ (G κ)

/-- A classical global-setup protocol as a quantum one: no register, it lends nothing to `G`, and
its ports ignore the wires they are lent. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.GlobalProtocol.toQ
    (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    QGlobalProtocol n In Out NetQ NetR (fun _ _ => Empty) GSpec (fun _ => Empty) LP LN :=
  fun κ C => QMachine.ofMachine _ _ (π κ C)

/-- A classical global-setup adversary as a quantum one: no register, and it lends nothing. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.GlobalExecAdversary.toQ
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) :
    QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (fun _ _ => Empty) GSpec (fun _ _ => Empty)
      (fun _ _ => Empty) LAdv where
  Reg _ := Empty
  machine κ C := QMachine.ofMachine _ _ (A κ C)

/-- A classical global-setup environment as a quantum one: no wires, and it lends nothing. -/
@[expose] noncomputable def _root_.Cslib.Crypto.Protocols.UC.GlobalEnvironment.toQ
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) :
    QGlobalEnvironment n In Out AdvQ AdvR (fun _ _ => Empty) GSpec (fun _ _ => Empty)
      (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog κ z := ProbOracleComp.simulate liftC (Z κ z)

/-- **The classical ideal protocol, lifted**: with nothing lent to `G`, the ideal protocol of a
classical functionality's lift is the lift of its classical ideal protocol. -/
theorem _root_.Cslib.Crypto.Protocols.UC.IdealFunctionality.toQ_toQGlobalProtocol
    {BackQ BackR : Type} {LB : ℕ → BackQ → Type} (F : IdealFunctionality n In Out BackQ BackR) :
    (F.toQ (LP := LP) (LB := LB)).toQGlobalProtocol (LG := fun _ _ => Empty) (GSpec := GSpec) =
      GlobalProtocol.toQ F.toGlobalProtocol := by
  funext κ C
  change QMachine.mk F.State (F.init κ C) _ = QMachine.mk F.State (F.init κ C) _
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | q
  · exact (ProbOracleComp.simulate_sample _ _).trans (ProbOracleComp.simulate_sample _ _).symm
  · exact (ProbOracleComp.simulate_sample _ _).trans (ProbOracleComp.simulate_sample _ _).symm

/-- **A classical global-setup protocol has its classical budgets**: `toQ` neither adds nor removes
a call. -/
theorem _root_.Cslib.Crypto.Protocols.UC.GlobalProtocol.toQ_polyBounded
    (π : GlobalProtocol n In Out NetQ NetR GSpec) (p : Polynomial ℕ) :
    (π.toQ (LP := LP) (LN := LN)).PolyBounded p ↔ π.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C => QMachine.isBounded_ofMachine (π κ C) _

/-- **A classical global-setup adversary has its classical budgets**: `toQ` neither adds nor
removes a call. -/
theorem _root_.Cslib.Crypto.Protocols.UC.GlobalExecAdversary.toQ_polyBounded
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (p : Polynomial ℕ) :
    (A.toQ (LAdv := LAdv)).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C => QMachine.isBounded_ofMachine (A κ C) _

/-- **A classical global-setup environment has its classical budget**: `toQ` neither adds nor
removes a call, private samples included. -/
theorem _root_.Cslib.Crypto.Protocols.UC.GlobalEnvironment.toQ_polyBounded
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) (p : Polynomial ℕ) :
    Z.toQ.PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun z => isQueryBounded_simulate_liftC_iff (Z κ z) _

end Classical

/-! ### The execution -/

/-- The closed system the environment talks to, as `gExecMachine`: the adversary, lifted past the
party port and the global port, in front of the corruption-routed protocol whose import of `G` is
also exported, all in front of `G`. The registers are the adversary's and the protocol's. -/
@[expose] def qgExecMachine (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (κ : ℕ)
    (C : Finset (Fin n)) :
    QMachine ((A.Reg κ ⊕ O κ) ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ)) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) :=
  (((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
    ((π κ C).routeCorrupt C).shareRight).comp (G κ)

/-- The quantum global-setup UC execution experiment, as `GlobalExec`: the law of the
environment's output bit when it interacts with protocol `π`, adversary `A` and the shared global
setup `G`, with corrupted parties `C`, security parameter `κ` and input `z`. The environment's
wires start in `Z.init κ z`, and the registers of `A` and `π` in `|0⟩`. -/
@[expose] noncomputable def qgExec [∀ κ, Wires (O κ)] (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) : PMF Bool :=
  (qgExecMachine G π A κ C).run (Z κ z) (Z.init κ z)

/-- **The placement of the protocol's register does not matter**: the execution is the same for
every `Wires (O κ)`. -/
theorem qgExec_wires_irrel (w₁ w₂ : ∀ κ, Wires (O κ)) (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) :
    (letI := w₁; qgExec G π A C Z κ z) = (letI := w₂; qgExec G π A C Z κ z) :=
  QMachine.run_wires_irrel (@instWiresSum _ _ (@instWiresSum _ _ (A.wires κ) (w₁ κ)) _)
    (@instWiresSum _ _ (@instWiresSum _ _ (A.wires κ) (w₂ κ)) _) (qgExecMachine G π A κ C)
    (Z κ z) (Z.init κ z)

/-! ### Stepping the execution

As for `qExec`, these lemmas step the closed system placed below an environment with wires `WZ`,
one environment call lending `e` at a time. The closed system is a composition of a composition:
the adversary and the protocol, in front of the setup. So an activation runs against the setup
placed below the composition's register (`QMachine.below _ _ (resolve e)`), and the adversary's
activation, inside it, against the protocol placed below the adversary (`QMachine.below _ _ refl`).
The joint register is `WZ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)`: the environment's, the adversary's and the
protocol's wires (the setup has none). -/

section Steps

variable (G : QGlobalSetup LG GSpec) (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
  (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (κ : ℕ)
  (C : Finset (Fin n)) {WZ : Type}

/-- The initial state of the closed system: the setup's, the protocol's, then the adversary's. -/
theorem qgExecMachine_init :
    (qgExecMachine G π A κ C).init = do
      let sG ← (G κ).init
      let sP ← (π κ C).init
      let sA ← (A κ C).init
      return ((sA, sP), sG) := by
  change ((G κ).init >>= fun sG => ((π κ C).init >>= fun sP => (A κ C).init >>= fun sA =>
    pure (sA, sP)) >>= fun sAP => pure (sAP, sG)) = _
  simp only [bind_assoc, pure_bind]
  rfl

/-- **A direct call of the setup**: the setup answers on the wires the environment lends,
`innerWires (resolve e) inr`; the adversary and the protocol are not activated. -/
theorem qgExecMachine_host_setup (g : ιG)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inr g) ↪ WZ)
    (s : ((qgExecMachine G π A κ C).host WZ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inr g, e⟩)).run s =
      (fun p => (p.1, (s.1, p.2))) <$> ProbOracleComp.simulate
        (wireMap (innerWires (OA := A.Reg κ ⊕ O κ) (OP := Empty) (L' := LG κ g) (resolve e)
          Function.Embedding.inr))
        (((G κ).handle g).run s.2) := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr]
  erw [show ((((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
      ((π κ C).routeCorrupt C).shareRight).handle (.inr g)).run s.1 =
      (fun a => (a, s.1)) <$> ProbOracleComp.query
        (spec := QPorts ((A.Reg κ ⊕ O κ) ⊕ Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inr g))
          (LG κ) GSpec)
        (.inr ⟨g, Function.Embedding.inr⟩) from rfl]
  erw [Machine.runFrom_map, Machine.runFrom_query, QMachine.below_handle_inr, Functor.map_map]
  rfl

/-- **An honest party's activation**: the protocol answers on its own wires and the wires the
environment lends, its calls of the setup answered by the setup placed below
(`QMachine.below`); the adversary's state `sA` is unchanged. In the setup's view, the protocol's
wires are `innerWires refl inr`. -/
theorem qgExecMachine_host_party_of_notMem {i : Fin n} (hi : i ∉ C) (x : In)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x))) ↪ WZ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inl (i, x)), e⟩)).run
        ((sA, sP), sG) =
      (fun ((r, sP'), sG') => (r, ((sA, sP'), sG'))) <$>
        ((G κ).below (A.Reg κ ⊕ O κ) (resolve e)).runFrom (ProbOracleComp.simulate
          (wireMap (innerWires (OA := A.Reg κ) (OP := O κ)
            (L' := Sum.elim (LP κ) (LN κ) (.inl (i, x)))
            (Function.Embedding.refl ((A.Reg κ ⊕ O κ) ⊕
              Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x)))))
            Function.Embedding.inr))
          (((π κ C).handle (.inl (i, x))).run sP)) sG := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_map,
    Machine.runFrom_query, QMachine.below_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inl_of_notMem C _ hi, Machine.runFrom_map]
  simp only [Functor.map_map]
  rfl

/-- **A corrupted party's activation** is refused, and nothing changes. -/
theorem qgExecMachine_host_party_of_mem {i : Fin n} (hi : i ∈ C) (x : In)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x))) ↪ WZ)
    (s : ((qgExecMachine G π A κ C).host WZ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inl (i, x)), e⟩)).run s =
      pure (none, s) := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_map,
    Machine.runFrom_query, QMachine.below_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inl_of_mem C _ hi]
  rfl

/-- **An adversary activation**: the adversary's activation, its imports lifted past the party port
and the setup's port (`QMachine.gLiftAdversary`), runs against the corruption-routed protocol below
it, and that activation, with its calls of the setup, against the setup below it. The adversary's
device calls act on `compWires.trans (outerWires e)`. The states of the adversary, the protocol and
the setup are `sA`, `sP` and `sG`. -/
theorem qgExecMachine_host_adv (a : AdvQ)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inr a)) ↪ WZ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inr a), e⟩)).run ((sA, sP), sG) =
      Equiv.prodAssoc _ _ _ <$> ((G κ).below (A.Reg κ ⊕ O κ) (resolve e)).runFrom
        (Equiv.prodAssoc _ _ _ <$> Machine.runFrom
          (((π κ C).routeCorrupt C).shareRight.below (A.Reg κ) (Function.Embedding.refl
            ((A.Reg κ ⊕ O κ) ⊕ Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inr a)))))
          ((((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).handle
            (.inl (.inr a))).run sA) sP) sG := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below]

end Steps

/-! ### Unfolding the execution -/

section Unfold

variable [∀ κ, Wires (O κ)] (G : QGlobalSetup LG GSpec)
  (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
  (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (C : Finset (Fin n))
  (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ) (z : List Bool)

/-- **The execution, unfolded**, as `qExec_eq_bind`: the joint register is
`Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)`. -/
theorem qgExec_eq_bind :
    qgExec G π A C Z κ z = (qgExecMachine G π A κ C).init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)))
        (Prod.fst <$> ((qgExecMachine G π A κ C).host (Z.Reg κ)).runFrom (Z κ z) s)
        (zeroExtend (Z.init κ z) (Wires.card ((A.Reg κ ⊕ O κ) ⊕ Empty)))).map Prod.fst :=
  QMachine.run_eq_bind _ _ _

/-- `qgExec_eq_bind` when the closed system's initial state is fixed. -/
theorem qgExec_of_init_pure (s₀ : (qgExecMachine G π A κ C).State)
    (h : (qgExecMachine G π A κ C).init = pure s₀) :
    qgExec G π A C Z κ z =
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)))
        (Prod.fst <$> ((qgExecMachine G π A κ C).host (Z.Reg κ)).runFrom (Z κ z) s₀)
        (zeroExtend (Z.init κ z) (Wires.card ((A.Reg κ ⊕ O κ) ⊕ Empty)))).map Prod.fst :=
  QMachine.run_of_init_pure _ _ _ _ h

/-- `qgExec_eq_bind` when the closed system's initial state is a function of a sample. -/
theorem qgExec_of_init_map {β : Type} (X : ProbComp β)
    (g : β → (qgExecMachine G π A κ C).State)
    (h : (qgExecMachine G π A κ C).init = g <$> X) :
    qgExec G π A C Z κ z = X.eval.bind fun x =>
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)))
        (Prod.fst <$> ((qgExecMachine G π A κ C).host (Z.Reg κ)).runFrom (Z κ z) (g x))
        (zeroExtend (Z.init κ z) (Wires.card ((A.Reg κ ⊕ O κ) ⊕ Empty)))).map Prod.fst :=
  QMachine.run_of_init_map (qgExecMachine G π A κ C) (Z κ z) (Z.init κ z) X g h

end Unfold

/-! ### The advantage -/

section Advantage

variable [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)] [∀ κ, Wires (O₃ κ)]

/-- The distinguishing advantage of `Z` between `(π, A, G)` and `(φ, S, G)`, as `gAdvantage`. -/
@[expose] noncomputable def qgAdvantage (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ₁ NetR₁ LG GSpec O₁ LP LN₁)
    (φ : QGlobalProtocol n In Out NetQ₂ NetR₂ LG GSpec O₂ LP LN₂)
    (A : QGlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LG GSpec LP LN₁ LAdv)
    (S : QGlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LG GSpec LP LN₂ LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) : ℝ≥0 :=
  Game.advantage (qgExec G π A C Z κ z) (qgExec G φ S C Z κ z)

/-- An execution cannot be distinguished from itself. -/
@[simp] theorem qgAdvantage_self (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) :
    qgAdvantage G π π A A C Z κ z = 0 :=
  Game.advantage_self _

/-- The advantage is symmetric. -/
theorem qgAdvantage_comm (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ₁ NetR₁ LG GSpec O₁ LP LN₁)
    (φ : QGlobalProtocol n In Out NetQ₂ NetR₂ LG GSpec O₂ LP LN₂)
    (A : QGlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LG GSpec LP LN₁ LAdv)
    (S : QGlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LG GSpec LP LN₂ LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) :
    qgAdvantage G π φ A S C Z κ z = qgAdvantage G φ π S A C Z κ z :=
  Game.advantage_comm _ _

/-- The triangle inequality through an intermediate protocol and adversary. -/
theorem qgAdvantage_triangle (G : QGlobalSetup LG GSpec)
    (π₁ : QGlobalProtocol n In Out NetQ₁ NetR₁ LG GSpec O₁ LP LN₁)
    (π₂ : QGlobalProtocol n In Out NetQ₂ NetR₂ LG GSpec O₂ LP LN₂)
    (π₃ : QGlobalProtocol n In Out NetQ₃ NetR₃ LG GSpec O₃ LP LN₃)
    (A₁ : QGlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LG GSpec LP LN₁ LAdv)
    (A₂ : QGlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LG GSpec LP LN₂ LAdv)
    (A₃ : QGlobalExecAdversary n In Out NetQ₃ NetR₃ AdvQ AdvR LG GSpec LP LN₃ LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) :
    qgAdvantage G π₁ π₃ A₁ A₃ C Z κ z ≤
      qgAdvantage G π₁ π₂ A₁ A₂ C Z κ z + qgAdvantage G π₂ π₃ A₂ A₃ C Z κ z :=
  Game.advantage_triangle _ _ _

end Advantage

/-! ### Emulation -/

section Emulation

variable [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)] [∀ κ, Wires (O₃ κ)]

/-- Concrete quantum UC emulation with a shared global setup `G`: every quantum adversary `A`
with per-activation budget `pA` has a quantum simulator `S` with budget `pS ≤ g (κ + pA κ)`, which
calls `GSpec` directly but cannot intercept the environment's or the honest parties' calls to `G`,
such that every quantum environment with budget `pZ`, whatever the corrupted parties, its input and
the initial state of its wires, distinguishes `(π, A, G)` from `(φ, S, G)` with advantage at most
`ε pA pZ κ`. The quantifiers are those of `GEmulatesWithin`.

Every lending type is finite, as in `QEmulatesWithin`: the protocols' ports (`LP`, `LN₁`, `LN₂`),
the setup's port (`LG`) and the adversary's port (`LAdv`, over which the quantifier ranges). A port
with an infinite lending type cannot be called, since every register of an execution is finite.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `GEmulatesWithin` (the global-setup UC emulation of [CanettiDPW2007], adapted as
described there), with the differences of `QEmulatesWithin`, and one more: the port of `G` may
lend wires of its caller, so the environment, the adversary and the protocol may query the same
`G` in superposition.

*Status.* This notion is novel to this library. For a classical setup and classical participants
its execution and advantage reduce exactly to the classical ones (`qgExec_ofMachine`,
`qgAdvantage_classical`), so the notion restricted to classical participants is `GEmulatesWithin`
(`gEmulatesWithin_iff_qgAdvantage_toQ`); no implication between `QGEmulatesWithin` itself and
`GEmulatesWithin` is proved. It is reflexive and transitive (`QGEmulatesWithin.refl`,
`QGEmulatesWithin.trans`). Quantum composition is not established here. -/
-- The `Finite` instances are guards: they restrict the notion to callable ports.
@[expose, nolint unusedArguments]
def QGEmulatesWithin [∀ κ g, Finite (LG κ g)] [∀ κ x, Finite (LP κ x)]
    [∀ κ q, Finite (LN₁ κ q)] [∀ κ q, Finite (LN₂ κ q)] (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ₁ NetR₁ LG GSpec O₁ LP LN₁)
    (φ : QGlobalProtocol n In Out NetQ₂ NetR₂ LG GSpec O₂ LP LN₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
    (A : QGlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LG GSpec LP LN₁ LAdv)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : QGlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LG GSpec LP LN₂ LAdv)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv)
          (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            qgAdvantage G π φ A S C Z κ z ≤ ε pA pZ κ

/-- Concrete quantum UC realization of a quantum ideal functionality `F` with a shared global setup
`G`: `π` emulates the ideal protocol of `F` (`QIdealFunctionality.toQGlobalProtocol`), which may act
on the wires its callers lend and makes no calls to `G`. A classical functionality `F` is realized
as `F.toQ`. The backdoor lending `LB` is finite, as every lending type in `QGEmulatesWithin`.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `GRealizesWithin`, with `QGEmulatesWithin` in place of `GEmulatesWithin` and an
ideal functionality that may act on lent wires.

*Status.* This notion is novel to this library. Its relation to `GRealizesWithin` is that of
`QGEmulatesWithin` to `GEmulatesWithin`: with nothing lent to `G`, the ideal protocol of a
classical functionality's lift is the lift of the classical one
(`IdealFunctionality.toQ_toQGlobalProtocol`), the executions agree for classical participants, and
no implication between the two notions is proved. -/
abbrev QGRealizesWithin {BackQ BackR : Type} {LB : ℕ → BackQ → Type} [∀ κ g, Finite (LG κ g)]
    [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LB κ q)]
    (G : QGlobalSetup LG GSpec) (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  QGEmulatesWithin G π F.toQGlobalProtocol g ε

namespace QGEmulatesWithin

variable [∀ κ g, Finite (LG κ g)] [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN κ q)]
  [∀ κ q, Finite (LN₁ κ q)] [∀ κ q, Finite (LN₂ κ q)] [∀ κ q, Finite (LN₃ κ q)]

/-- A larger error bound is still an error bound. -/
theorem mono {G : QGlobalSetup LG GSpec}
    {π : QGlobalProtocol n In Out NetQ₁ NetR₁ LG GSpec O₁ LP LN₁}
    {φ : QGlobalProtocol n In Out NetQ₂ NetR₂ LG GSpec O₂ LP LN₂} {g : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : QGEmulatesWithin G π φ g ε) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    QGEmulatesWithin G π φ g ε' := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR LAdv A pA hA
  exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans (hε pA pZ κ)⟩

/-- Every protocol emulates itself with zero error: the adversary is its own simulator. -/
theorem refl (G : QGlobalSetup LG GSpec) (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN) :
    QGEmulatesWithin G π π Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ _ _ A pA hA => ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z =>
    le_of_eq (qgAdvantage_self G π A C Z κ z)⟩

/-- Transitivity, as `GEmulatesWithin.trans`: the simulator for `π₂`'s simulator is a simulator
for the original adversary, and the errors add, the second at the intermediate simulator's budget
bound. -/
theorem trans {G : QGlobalSetup LG GSpec}
    {π₁ : QGlobalProtocol n In Out NetQ₁ NetR₁ LG GSpec O₁ LP LN₁}
    {π₂ : QGlobalProtocol n In Out NetQ₂ NetR₂ LG GSpec O₂ LP LN₂}
    {π₃ : QGlobalProtocol n In Out NetQ₃ NetR₃ LG GSpec O₃ LP LN₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : QGEmulatesWithin G π₁ π₂ g₁₂ ε₁₂) (h₂₃ : QGEmulatesWithin G π₂ π₃ g₂₃ ε₂₃) :
    QGEmulatesWithin G π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR LAdv A pA hA
  let pMid := g₁₂.comp (Polynomial.X + pA)
  have hMid : SimPolyBound g₁₂ pA pMid := fun κ => by
    simp [pMid, Polynomial.eval_comp]
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ :=
    h₂₃ AdvQ AdvR LAdv S₂ pMid (hS₂.mono hS₂g.le_eval_comp)
  refine ⟨S₃, pS₃, hS₃, hMid.trans hS₃g, fun C Z pZ hZ κ z => ?_⟩
  calc qgAdvantage G π₁ π₃ A S₃ C Z κ z
      ≤ qgAdvantage G π₁ π₂ A S₂ C Z κ z + qgAdvantage G π₂ π₃ S₂ S₃ C Z κ z :=
        qgAdvantage_triangle G π₁ π₂ π₃ A S₂ S₃ C Z κ z
    _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ :=
        add_le_add (hadv₁₂ C Z pZ hZ κ z)
          (hadv₂₃ C Z pZ hZ κ z)

end QGEmulatesWithin

end Emulation

/-! ### Classical machines -/

namespace QMachine

/-- `QMachine.shareRight` of a classical machine is the classical `shareRight`. -/
theorem shareRight_ofMachine {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
    {E : ιE → Type} [∀ i, IsEmpty (LI i)] (M : Machine I E) :
    (ofMachine LI LE M).shareRight = ofMachine LI (Sum.elim LE LI) (UC.shareRight M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with e | i
  · rfl
  · exact (bind_query_eq_liftC _ _ _).trans rfl

/-- `QMachine.gLiftAdversary` of a classical machine is the classical `gLiftAdversary`. -/
theorem gLiftAdversary_ofMachine {ιG : Type} {LG : ιG → Type} {GSpec : ιG → Type}
    {LP : Fin n × In → Type} {LN : NetQ → Type} {LAdv : AdvQ → Type} [∀ p, IsEmpty (LP p)]
    [∀ q, IsEmpty (LN q)] [∀ g, IsEmpty (LG g)]
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR)) :
    (ofMachine (Sum.elim LN LG) LAdv A).gLiftAdversary (LP := LP) (In := In) (Out := Out) =
      ofMachine (Sum.elim (Sum.elim LP LN) LG) (Sum.elim (Sum.elim LP LAdv) LG)
        (UC.gLiftAdversary (n := n) (In := In) (Out := Out) A) := by
  change QMachine.mk A.State A.init _ = QMachine.mk A.State A.init _
  congr 1
  funext q s
  rcases q with (p | q) | g
  · exact (bind_query_eq_liftC _ _ _).trans rfl
  · refine (ProbOracleComp.simulate_simulate _ _ _).trans ?_
    change _ = ProbOracleComp.simulate liftC (UC.liftNetWithG ((A.handle q).run s))
    rw [UC.liftNetWithG_eq_simulate, ProbOracleComp.simulate_simulate]
    refine congrArg (fun h => ProbOracleComp.simulate h _) (funext fun i => ?_)
    rcases i with nq | g
    · exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
    · exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
  · exact (bind_query_eq_liftC _ _ _).trans rfl

end QMachine

/-- **Classical agreement**: with a classical setup, protocol, adversary and environment, the
quantum global-setup execution is the classical one, `GlobalExec`. -/
theorem qgExec_ofMachine (G : GlobalSetup GSpec) (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    qgExec G.toQ (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
        (A.toQ (LAdv := fun _ _ => Empty)) C Z.toQ κ z =
      (GlobalExec G π A C Z κ z).eval := by
  simp only [qgExec, qgExecMachine, QMachine.run, GlobalSetup.toQ, GlobalProtocol.toQ,
    GlobalExecAdversary.toQ, GlobalEnvironment.toQ]
  rw [QMachine.routeCorrupt_ofMachine, QMachine.shareRight_ofMachine,
    QMachine.gLiftAdversary_ofMachine, QMachine.host_comp_link, Machine.link_comp,
    QMachine.host_comp_link, Machine.link_comp, QMachine.ofMachine_host_link,
    QMachine.ofMachine_host_link, simulate_wireMap_liftC, QMachine.ofMachine_host_link,
    ProbOracleComp.simulate_simulate, Machine.simulate_closed]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_sample _ _ _)).trans ?_
  rw [PMF.map_comp, GlobalExec, gExecMachine, Machine.run, Machine.link_comp, Machine.link_comp]
  exact PMF.map_id _

/-- For a classical setup and classical participants the quantum advantage is the classical one. -/
theorem qgAdvantage_classical (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    qgAdvantage G.toQ (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
        (φ.toQ (LN := fun _ _ => Empty)) (A.toQ (LAdv := fun _ _ => Empty)) S.toQ C Z.toQ κ z =
      gAdvantage G π φ A S C Z κ z := by
  unfold qgAdvantage gAdvantage
  rw [qgExec_ofMachine, qgExec_ofMachine]

/-- `GEmulatesWithin`, with the advantage computed by the quantum execution of the classical
setup and participants: a corollary of `qgAdvantage_classical`. The budgets are the classical ones,
which are the quantum budgets of the lifted participants (`GlobalExecAdversary.toQ_polyBounded`,
`GlobalEnvironment.toQ_polyBounded`). It says nothing about
`QGEmulatesWithin`, whose adversaries, simulators and environments range over quantum ones. -/
theorem gEmulatesWithin_iff_qgAdvantage_toQ (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    (∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
      (pA : Polynomial ℕ), A.PolyBounded pA →
      ∃ (S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec) (pS : Polynomial ℕ),
        S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec)
          (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            qgAdvantage G.toQ (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
              (φ.toQ (LN := fun _ _ => Empty)) (A.toQ (LAdv := fun _ _ => Empty)) S.toQ C Z.toQ κ
              z ≤ ε pA pZ κ) ↔
      GEmulatesWithin G π φ g ε := by
  constructor
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qgAdvantage_classical G π φ A S C Z κ z).symm.trans_le (hadv C Z pZ hZ κ z)⟩
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qgAdvantage_classical G π φ A S C Z κ z).trans_le (hadv C Z pZ hZ κ z)⟩

end Cslib.Crypto.Protocols.UC.Quantum
