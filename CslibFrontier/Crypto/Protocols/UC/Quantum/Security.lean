/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Emulation

/-!
# Quantum UC emulation

Concrete security notions for protocols against quantum environments and adversaries, with the
definitions of `UC/Emulation.lean`.

* `QEmulatesWithin π φ g ε` is `EmulatesWithin` with the quantum execution `qexec`: for every
  adversary `A` with per-activation budget `pA` there is a simulator `S` with budget
  `pS ≤ g (κ + pA κ)` such that every environment with budget `pZ`, whatever the corrupted parties,
  its input and the initial state of its wires, distinguishes `(π, A)` from `(φ, S)` with advantage
  at most `ε pA pZ κ`. The registers are part of the adversary and the simulator, and the initial
  state is part of the environment, so the quantifiers are those of `EmulatesWithin`.
* `QRealizesWithin π F g ε` is emulation of the ideal protocol of `F`.
* `QSimulatesBy` is a concrete notion with adversary-dependent bounds: a fixed simulator map, and an
  advantage bound `bound A C Z κ z` that may contain the advantage of a reduction built from `A`
  and `Z`, and may depend on the corrupted set, the input and the environment's initial state.

Reflexivity and transitivity are proved as for `EmulatesWithin`: the adversary is its own
simulator, and the simulator of a simulator is a simulator.

**Cost model.** Budgets count calls, and one arbitrary unitary is one call, so `QEmulatesWithin`
is a query- and call-bounded notion, not a time-bounded one. A uniform `ε` over all call-bounded
adversaries also covers adversaries that break a computational assumption, so computational
results are stated with `QSimulatesBy`. The asymptotic computational notion (quantum polynomial
time, negligible advantage) needs quantum efficiency and is future work.

## Main definitions

* `qadvantage`, `QEmulatesWithin`, `QRealizesWithin`.
* `QSimulatesBy`: concrete simulation with adversary- and environment-dependent bounds.

## Main results

* `QEmulatesWithin.mono`, `QSimulatesBy.mono`: larger error bounds are still error bounds.
* `QSimulatesBy.qemulatesWithin`: a simulator map with budgeted simulators and a bound uniform in
  the budgets gives `QEmulatesWithin`.
* `QEmulatesWithin.refl`, `QEmulatesWithin.trans`: reflexivity and transitivity.
* `qadvantage_classical`: for classical participants, the quantum advantage is the classical one.
* `QEmulatesWithin.classical_iff`: for classical participants, the quantum notion is exactly
  `EmulatesWithin`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

variable {n : ℕ} {In Out AdvQ AdvR NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
  {O O₁ O₂ O₃ : ℕ → Type} [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)]
  [∀ κ, Wires (O₃ κ)] {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type} {LN₃ : ℕ → NetQ₃ → Type}
  {LAdv : ℕ → AdvQ → Type}

/-! ### The advantage -/

/-- The advantage of the environment `Z` in distinguishing protocol `π` with adversary `A` from
protocol `φ` with adversary `S`, as `advantage`. -/
@[expose] noncomputable def qadvantage (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  Game.advantage (qexec π A C Z κ z) (qexec φ S C Z κ z)

/-- An execution cannot be distinguished from itself. -/
@[simp] theorem qadvantage_self (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qadvantage π π A A C Z κ z = 0 :=
  Game.advantage_self _

/-- The advantage is symmetric. -/
theorem qadvantage_comm (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qadvantage π φ A S C Z κ z = qadvantage φ π S A C Z κ z :=
  Game.advantage_comm _ _

/-- The triangle inequality through an intermediate protocol and adversary. -/
theorem qadvantage_triangle (π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃)
    (A₁ : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (A₂ : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv)
    (A₃ : QExecAdversary n In Out NetQ₃ NetR₃ AdvQ AdvR LP LN₃ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qadvantage π₁ π₃ A₁ A₃ C Z κ z ≤
      qadvantage π₁ π₂ A₁ A₂ C Z κ z + qadvantage π₂ π₃ A₂ A₃ C Z κ z :=
  Game.advantage_triangle _ _ _

/-! ### Emulation -/

/-- Concrete quantum UC emulation: protocol `π` emulates protocol `φ` with simulator overhead `g`
and error `ε`. Every quantum adversary `A` with per-activation budget `pA` has a quantum simulator
`S` with per-activation budget `pS ≤ g (κ + pA κ)` such that every quantum environment with budget
`pZ`, whatever the corrupted parties and its input, distinguishes `(π, A)` from `(φ, S)` with
advantage at most `ε pA pZ κ`. The quantifiers are those of `EmulatesWithin`: the simulator's
register is part of the simulator, and the environment's initial state part of the environment.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `EmulatesWithin` (UC emulation of [Canetti2020], Definition 15, with the
differences listed there), with these further differences.
* The environment, the adversary, the simulator and the protocols are quantum machines: each acts
  on its own register of wires by unitaries and computational-basis measurements, and every port
  may lend wires of the caller for the duration of a call (`QMachine`).
* The environment's wires start in an arbitrary state, chosen with the environment; this models
  quantum advice. Every machine's register starts in `|0⟩`.
* Functionalities keep classical state (`QFunctionality`).
* An arbitrary unitary is one call: budgets bound interaction, not quantum running time.

*Status.* This notion is novel to this library. For classical participants it reduces to
`EmulatesWithin` (`QEmulatesWithin.classical_iff`, from the exact agreement of the executions
`qexec_ofMachine`). It is reflexive and transitive (`QEmulatesWithin.refl`,
`QEmulatesWithin.trans`). Quantum composition is not established here. -/
@[expose] def QEmulatesWithin (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool), qadvantage π φ A S C Z κ z ≤ ε pA pZ κ

/-- Concrete quantum UC realization: protocol `π` emulates the ideal protocol of `F`, whose
machines ignore the wires the parties lend.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `RealizesWithin` (UC realization of [Canetti2020], Definition 20), with
`QEmulatesWithin` in place of `EmulatesWithin`.

*Status.* This notion is novel to this library. For classical participants it reduces to
`RealizesWithin`, by `QEmulatesWithin.classical_iff`. -/
abbrev QRealizesWithin {BackQ BackR : Type} (π : QProtocol n In Out NetQ NetR O LP LN)
    (F : IdealFunctionality n In Out BackQ BackR) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  QEmulatesWithin π (IdealFunctionality.toQ F) g ε

namespace QEmulatesWithin

/-- A larger error bound is still an error bound. -/
theorem mono {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : QEmulatesWithin π φ g ε) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    QEmulatesWithin π φ g ε' := by
  intro AdvQ AdvR LAdv A pA hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR LAdv A pA hA
  exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans (hε pA pZ κ)⟩

/-- Every protocol emulates itself with zero error: the adversary is its own simulator. -/
theorem refl (π : QProtocol n In Out NetQ NetR O LP LN) :
    QEmulatesWithin π π Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ _ A pA hA => ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z =>
    le_of_eq (qadvantage_self π A C Z κ z)⟩

/-- Transitivity of concrete quantum UC emulation, as `EmulatesWithin.trans`: the simulator for
`π₂`'s simulator is a simulator for the original adversary, and the errors add, the second at the
intermediate simulator's budget bound. -/
theorem trans {π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂}
    {π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : QEmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : QEmulatesWithin π₂ π₃ g₂₃ ε₂₃)
    (hmono : ∀ p p' pZ κ, (∀ κ', p.eval κ' ≤ p'.eval κ') → ε₂₃ p pZ κ ≤ ε₂₃ p' pZ κ) :
    QEmulatesWithin π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR LAdv A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR LAdv A pA hA
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ := h₂₃ AdvQ AdvR LAdv S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, hS₂g.trans hS₃g, fun C Z pZ hZ κ z => ?_⟩
  calc qadvantage π₁ π₃ A S₃ C Z κ z
      ≤ qadvantage π₁ π₂ A S₂ C Z κ z + qadvantage π₂ π₃ S₂ S₃ C Z κ z :=
        qadvantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z
    _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ :=
        add_le_add (hadv₁₂ C Z pZ hZ κ z)
          ((hadv₂₃ C Z pZ hZ κ z).trans (hmono _ _ pZ κ hS₂g.le_eval_comp))

end QEmulatesWithin

/-! ### Concrete simulation with adversary-dependent bounds -/

/-- **Concrete simulation.** The map `sim` sends each adversary `A` to a simulator, and for every
corruption set `C`, environment `Z` and input `z` the advantage is at most `bound A C Z κ z`. The
bound may depend on `A`, `C`, `Z` (its initial state included) and `z` beyond the budgets, for
instance through the advantage of a reduction built from them, which is how computational results
are stated: because budgets bound calls and not time, a bound uniform over all call-bounded
adversaries could not express one. Binders follow `QEmulatesWithin`.

*Source.* None: there is no source for this definition in `references.bib`. It is the shape of
the conclusion of a concrete simulation-based security proof, with the simulator given
explicitly, for the execution of `QEmulatesWithin`.

*Status.* This notion is novel to this library. With budgeted simulators and a bound that is at
most `ε pA pZ κ` for budgeted adversaries and environments it gives `QEmulatesWithin`
(`QSimulatesBy.qemulatesWithin`), and hence, for classical participants, `EmulatesWithin`. -/
@[expose] def QSimulatesBy (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (sim : ∀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type},
      QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv →
        QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv)
    (bound : ∀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type},
      QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv → Finset (Fin n) →
        QEnvironment n In Out AdvQ AdvR LP LAdv → ℕ → List Bool → ℝ) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool),
    (qadvantage π φ A (sim A) C Z κ z : ℝ) ≤ bound A C Z κ z

section QSimulatesBy

variable {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
  {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂}
  {sim : ∀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type},
    QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv →
      QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv}
  {bound bound' : ∀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type},
    QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv → Finset (Fin n) →
      QEnvironment n In Out AdvQ AdvR LP LAdv → ℕ → List Bool → ℝ}

/-- A larger bound is still a bound. -/
theorem QSimulatesBy.mono (h : QSimulatesBy π φ sim bound)
    (hb : ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
      (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (C : Finset (Fin n))
      (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool),
      bound A C Z κ z ≤ bound' A C Z κ z) :
    QSimulatesBy π φ sim bound' :=
  fun AdvQ AdvR LAdv A C Z κ z =>
    (h AdvQ AdvR LAdv A C Z κ z).trans (hb AdvQ AdvR LAdv A C Z κ z)

/-- **From concrete simulation to emulation.** If every budgeted adversary's simulator is
budgeted with overhead `g`, and the bound is at most `ε pA pZ κ`, for every corruption set and
input, whenever the adversary and the environment have budgets `pA` and `pZ`, then
`QEmulatesWithin` holds with `g` and `ε`. -/
theorem QSimulatesBy.qemulatesWithin {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QSimulatesBy π φ sim bound)
    (hsim : ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
      (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (pA : Polynomial ℕ),
      A.PolyBounded pA → ∃ pS : Polynomial ℕ, (sim A).PolyBounded pS ∧ SimPolyBound g pA pS)
    (hbound : ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
      (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
      (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (pA pZ : Polynomial ℕ),
      A.PolyBounded pA → Z.PolyBounded pZ →
      ∀ (C : Finset (Fin n)) (κ : ℕ) (z : List Bool), bound A C Z κ z ≤ ε pA pZ κ) :
    QEmulatesWithin π φ g ε := by
  intro AdvQ AdvR LAdv A pA hA
  obtain ⟨pS, hS, hSg⟩ := hsim AdvQ AdvR LAdv A pA hA
  refine ⟨sim A, pS, hS, hSg, fun C Z pZ hZ κ z => ?_⟩
  exact NNReal.coe_le_coe.mp ((h AdvQ AdvR LAdv A C Z κ z).trans
    (hbound AdvQ AdvR LAdv A Z pA pZ hA hZ C κ z))

end QSimulatesBy

/-! ### Classical participants -/

/-- For classical participants the quantum advantage is the classical one. -/
theorem qadvantage_classical (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    qadvantage (Protocol.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty) π)
        (Protocol.toQ (LN := fun _ _ => Empty) φ) (ExecAdversary.toQ (LAdv := fun _ _ => Empty) A)
        (ExecAdversary.toQ S) C (Environment.toQ Z) κ z =
      advantage π φ A S C Z κ z := by
  unfold qadvantage advantage
  rw [qexec_ofMachine, qexec_ofMachine]

/-- **The classical reduction** at the level of the notion: restricted to classical participants,
the quantum notion is exactly `EmulatesWithin`. The unrestricted implication
`QEmulatesWithin → EmulatesWithin` fails in general: for a classical adversary `QEmulatesWithin`
may provide a quantum simulator, and such a simulator cannot in general be replaced exactly by a
call-bounded classical one (a unitary gives irrational probabilities, for instance). -/
theorem QEmulatesWithin.classical_iff (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    (∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (pA : Polynomial ℕ),
      A.PolyBounded pA →
      ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
        S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            qadvantage (Protocol.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty) π)
              (Protocol.toQ (LN := fun _ _ => Empty) φ)
              (ExecAdversary.toQ (LAdv := fun _ _ => Empty) A) (ExecAdversary.toQ S) C
              (Environment.toQ Z) κ z ≤ ε pA pZ κ) ↔
      EmulatesWithin π φ g ε := by
  constructor
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qadvantage_classical π φ A S C Z κ z).symm.trans_le (hadv C Z pZ hZ κ z)⟩
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qadvantage_classical π φ A S C Z κ z).trans_le (hadv C Z pZ hZ κ z)⟩

end Cslib.Crypto.Protocols.UC.Quantum
