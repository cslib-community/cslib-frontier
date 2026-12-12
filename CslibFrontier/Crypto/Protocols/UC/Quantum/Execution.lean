/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Combinators
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# The quantum UC execution

The UC execution of `CslibFrontier.Crypto.Protocols.UC.Execution`, with quantum machines
(`QMachine`) in place of machines. Every participant has a register of wires, and every port may
lend wires: a call of a protocol's party port `(i, x)` lends `LP κ (i, x)` wires of the environment,
a call of its network port `q` lends `LN κ q` wires of the adversary, and a call of the adversary's
port `a` lends `LAdv κ a` wires of the environment. A classical participant has no register and its
ports lend nothing (`Protocol.toQ`, `ExecAdversary.toQ`, `Environment.toQ`).

The execution is defined for every lending type. But a call lends an embedding of its lending type
into the caller's register, and every register of an execution is finite (`Wires`), so a port whose
lending type is infinite cannot be called. The security notions (`QEmulatesWithin`) therefore
require finite lending types; the execution and its lemmas do not.

The participants have the shapes of the classical ones. A protocol is, as `Protocol`, a function
to machines; its register `O κ` is part of its type. An adversary is a `QAdversary`, a register
together with a machine, as `Adversary` is a machine; `QExecAdversary` is `QAdversary` at the
routed network port, as `ExecAdversary` is `Adversary`. An environment is a `QEnvironmentOn`, a
register, an initial state and a program; `QEnvironment` is `QEnvironmentOn` at the execution's
ports. The registers of the adversary and the environment are bundled with them, as a simulator
chooses its own; the protocol's is a type parameter, and its placement `Wires (O κ)` is an instance
argument of the execution, which does not change the execution (`qExec_wires_irrel`).

The execution is built by the classical formulas. `qExecMachine` is `execMachine`: the adversary,
lifted past the party port (`QMachine.liftRight`), composed (`QMachine.comp`) with the protocol
behind static-corruption routing (`QMachine.routeCorrupt`). `qExec` is `exec`: the environment's
program run against that closed machine (`QMachine.run`), where closing the device replaces
`closeProgram`. Local hybrids, reached through the network port, are `QProtocol.compose`, the
formula of `compose`.

The environment holds the initial state: its wires start in a state `Z.init κ z`, possibly mixed,
which may depend on the input, and every machine's register starts in `|0⟩`.

**Cost model.** Budgets (`QAdversary.PolyBounded`, `QEnvironmentOn.PolyBounded`) count calls, as
in `CslibFrontier.Crypto.Protocols.UC.Execution`: device operations, port calls and private samples.
One device operation, whatever its unitary, is one call, so these budgets bound queries and calls,
not time. A classical participant has its classical budgets (`Protocol.toQ_polyBounded`,
`ExecAdversary.toQ_polyBounded`, `Environment.toQ_polyBounded`).

## Main definitions

* `QProtocol`, `QHybridProtocol`, `QAdversary`, `QExecAdversary`, `QEnvironmentOn`,
  `QEnvironment`, and their budgets.
* `QIdealFunctionality`, `QIdealFunctionality.toQProtocol`: ideal functionalities that may act on
  the wires lent to them, and their ideal protocols, as `IdealFunctionality` and
  `IdealFunctionality.toProtocol`.
* `QProtocol.compose`: subroutine replacement.
* `Protocol.toQ`, `IdealFunctionality.toQ`, `ExecAdversary.toQ`, `Environment.toQ`: classical
  participants as quantum ones.
* `qExecMachine`, `qExec`.

## Main results

* `qExec_ofMachine`: with classical participants, the quantum execution is `UC.exec`.
* `IdealFunctionality.toQ_toQProtocol`: the ideal protocol of a classical functionality's lift is
  the lift of its classical ideal protocol.
* `qExec_wires_irrel`: the placement of the protocol's register does not change the execution.
* `qExec_eq_bind`, `qExec_of_init_pure`, `qExec_of_init_map`: the execution unfolded to the
  environment's program against the closed system, on the joint register.
* `qExecMachine_host_party_of_notMem`, `qExecMachine_host_party_of_mem`, `qExecMachine_host_adv`:
  one environment call at a time, as `execMachine_handle_inl_of_notMem` and
  `execMachine_handle_inr`.
* `QProtocol.compose_polyBounded`: subroutine replacement preserves budgets, as
  `compose_polyBounded`.
* `Protocol.toQ_polyBounded`, `ExecAdversary.toQ_polyBounded`, `Environment.toQ_polyBounded`: a
  classical participant has its classical budgets.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-! ### Participants -/

/-- A quantum adversary (or simulator), as `Adversary`: for every security parameter and set of
corrupted parties, a quantum machine with register `Reg κ` that answers the environment's queries
`AdvQ`, each call of `a` lending `LAdv κ a` wires, by calling the ports `I`, each call of `i`
lending `LI κ i` of its wires. The register is part of the adversary, as a machine's state is part
of the machine, so a simulator chooses its own. -/
structure QAdversary (n : ℕ) (AdvQ AdvR : Type) {ιI : Type} (I : ιI → Type)
    (LI : ℕ → ιI → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 where
  /-- The register at each security parameter. -/
  Reg : ℕ → Type
  /-- The positions of its wires. -/
  [wires : ∀ κ, Wires (Reg κ)]
  /-- The machine at each security parameter and set of corrupted parties. -/
  machine : (κ : ℕ) → Finset (Fin n) →
    QMachine (Reg κ) (LI κ) I (LAdv κ) (netSpec AdvQ AdvR)

/-- A quantum environment over the ports `S`, each call of `s` lending `L κ s` of its wires: for
every security parameter and input, a register `Reg κ`, its initial state `init κ z`, and a program
over the device of the register and the ports, outputting a bit. It holds the initial state: its
wires start in `init κ z`, every machine's register in `|0⟩`. -/
structure QEnvironmentOn {ι : Type} (L : ℕ → ι → Type) (S : ι → Type) : Type 1 where
  /-- The environment's wires at each security parameter. -/
  Reg : ℕ → Type
  /-- The positions of its wires. -/
  [wires : ∀ κ, Wires (Reg κ)]
  /-- The initial state of its wires, the quantum part of its input. -/
  init : (κ : ℕ) → List Bool → DeviceState (Wires.card (Reg κ)) Unit Unit
  /-- The program. -/
  prog : (κ : ℕ) → List Bool → ProbOracleComp (QPorts (Reg κ) (L κ) S) Bool

attribute [instance] QAdversary.wires QEnvironmentOn.wires

instance {n : ℕ} {AdvQ AdvR ιI : Type} {I : ιI → Type} {LI : ℕ → ιI → Type}
    {LAdv : ℕ → AdvQ → Type} :
    CoeFun (QAdversary n AdvQ AdvR I LI LAdv)
      (fun A => (κ : ℕ) → Finset (Fin n) →
        QMachine (A.Reg κ) (LI κ) I (LAdv κ) (netSpec AdvQ AdvR)) :=
  ⟨QAdversary.machine⟩

instance {ι : Type} {L : ℕ → ι → Type} {S : ι → Type} :
    CoeFun (QEnvironmentOn L S)
      (fun Z => (κ : ℕ) → List Bool → ProbOracleComp (QPorts (Z.Reg κ) (L κ) S) Bool) :=
  ⟨QEnvironmentOn.prog⟩

section Participants

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type)

/-- An `n`-party protocol, as `Protocol`: for every security parameter and set of corrupted
parties, a closed quantum machine with register `O κ`, a party port and a network port. A call of
the party port's `(i, x)` lends `LP κ (i, x)` wires, a call of the network port's `q` lends
`LN κ q` wires. A lifted classical protocol (`Protocol.toQ`) has `O = Empty` and ignores the
wires it is lent.

The register `O κ` belongs to the protocol's machine as a whole, as the state of a `Protocol`
does: every activation, whichever party or network query it answers, may act on all of `O κ`.
Ownership is per machine, not per party. Corruption routing (`QMachine.routeCorrupt`) restricts who
may activate a party, not which wires the activation acts on; isolation between the parties' wires
is a property of a particular protocol, not of this type. A distributed form, with one register per
party, is future work. -/
abbrev QProtocol (O : ℕ → Type) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR)

/-- An `n`-party hybrid protocol, as `HybridProtocol`: a protocol whose machines call the party
port of a subroutine, lending `LS κ`. -/
abbrev QHybridProtocol (SubIn SubOut : Type) (O : ℕ → Type) (LS : ℕ → Fin n × SubIn → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (LS κ) (partySpec n SubIn SubOut) (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR)

/-- An adversary in the execution of a protocol, as `ExecAdversary`: a `QAdversary` calling the
protocol's network port behind static-corruption routing, whose calls lend as the protocol's party
and network ports do. -/
abbrev QExecAdversary (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QAdversary n AdvQ AdvR (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    (fun κ => Sum.elim (LP κ) (LN κ)) LAdv

/-- An environment, as `Environment`: a `QEnvironmentOn` the party port and the adversary, whose
calls lend `LP κ` and `LAdv κ` of its wires. -/
abbrev QEnvironment (LP : ℕ → Fin n × In → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QEnvironmentOn (fun κ => Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)

end Participants

/-- A quantum ideal functionality, as `IdealFunctionality`: classical private state, and party
inputs and backdoor queries answered by programs over the device of the wires their calls lend. A
call of party `i` with input `x` lends `LP κ (i, x)` wires, a backdoor query `q` lends `LB κ q`
wires; the functionality may act on them during the call, by unitaries and computational-basis
measurements. It has no register: it keeps no quantum state between calls. A lifted classical
ideal functionality (`IdealFunctionality.toQ`) never acts on the lent wires. -/
structure QIdealFunctionality (n : ℕ) (In Out BackQ BackR : Type) (LP : ℕ → Fin n × In → Type)
    (LB : ℕ → BackQ → Type) : Type 1 where
  /-- The private classical state. -/
  State : Type
  /-- The initial state, given the security parameter and the corrupted parties. -/
  init : ℕ → Finset (Fin n) → ProbComp State
  /-- Party `i` gives input `x` (or polls) and receives its pending output, if any, acting on the
  wires the call lends. -/
  onInput : (κ : ℕ) → (i : Fin n) → (x : In) →
    StateT State (ProbOracleComp (QDevice (LP κ (i, x)))) (Option Out)
  /-- A backdoor query of the adversary, acting on the wires the call lends. -/
  onBackdoor : (κ : ℕ) → (q : BackQ) → StateT State (ProbOracleComp (QDevice (LB κ q))) BackR

/-- A device operation on the wires lent to an activation, made by the activation: the operation on
the right summand of its wires `O ⊕ L`. -/
@[expose] def lentOp {O L ι : Type} {LI Q : ι → Type} (op : QOp L) :
    ProbOracleComp (QPorts (O ⊕ L) LI Q) (QDevice L op) :=
  ProbOracleComp.query (spec := QPorts (O ⊕ L) LI Q) (.inl (op.map Function.Embedding.inr))

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- The ideal protocol of a quantum ideal functionality, as `IdealFunctionality.toProtocol`: party
inputs go to `onInput`, the network port is the backdoor, and each call's program acts on the wires
the call lends. It has no register. -/
@[expose] def QIdealFunctionality.toQProtocol {BackQ BackR : Type} {LB : ℕ → BackQ → Type}
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) :
    QProtocol n In Out BackQ BackR (fun _ => Empty) LP LB :=
  fun κ C => {
    State := F.State
    init := F.init κ C
    handle
      | .inl (i, x) => fun s => ProbOracleComp.simulate lentOp ((F.onInput κ i x).run s)
      | .inr q => fun s => ProbOracleComp.simulate lentOp ((F.onBackdoor κ q).run s) }

/-- Subroutine replacement `ρ^σ`, as `compose`: the hybrid protocol `ρ` with its subroutine calls
answered by `σ` behind static-corruption routing. The registers add. The adversary reaches `σ`'s
network port, with its lending, through the routed network port; so a protocol that holds a local
oracle and lets the adversary query it in superposition is a composition. -/
@[expose] def QProtocol.compose {SubIn SubOut NQ NR : Type} {Oρ Oσ : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LNσ : ℕ → NQ → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN)
    (σ : QProtocol n SubIn SubOut NQ NR Oσ LS LNσ) :
    QProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (fun κ => Oρ κ ⊕ Oσ κ) LP (fun κ => Sum.elim (LN κ) (Sum.elim (LS κ) (LNσ κ))) :=
  fun κ C => (ρ κ C).hybridWrap.comp ((σ κ C).routeCorrupt C)

/-! ### Budgets -/

section Budgets

/-- Call budget of every protocol activation, as `Protocol.PolyBounded`. -/
@[expose] def QProtocol.PolyBounded (π : QProtocol n In Out NetQ NetR O LP LN)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (π κ C).IsBounded (p.eval κ)

/-- Call budget of every adversary activation, as `Adversary.PolyBounded`. Every device operation,
every port call and every private sample is one call; an arbitrary unitary is one call, so this
bounds calls, not time. -/
@[expose] def QAdversary.PolyBounded {ιI : Type} {I : ιI → Type} {LI : ℕ → ιI → Type}
    (A : QAdversary n AdvQ AdvR I LI LAdv) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

/-- Total call budget of the environment, as `Environment.PolyBounded`: at security parameter `κ`,
the program makes at most `p.eval κ` calls in total, whatever its input. Every device operation,
every port call and every private sample is one call (`OracleComp.IsQueryBounded`); an arbitrary
unitary is one call, so this bounds calls, not time. -/
@[expose] def QEnvironmentOn.PolyBounded {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}
    (Z : QEnvironmentOn L S) (p : Polynomial ℕ) : Prop :=
  ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (p.eval κ)

theorem QProtocol.PolyBounded.mono {π : QProtocol n In Out NetQ NetR O LP LN}
    {p q : Polynomial ℕ} (h : π.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) :
    π.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

theorem QAdversary.PolyBounded.mono {ιI : Type} {I : ιI → Type} {LI : ℕ → ιI → Type}
    {A : QAdversary n AdvQ AdvR I LI LAdv} {p q : Polynomial ℕ}
    (h : A.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : A.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

theorem QEnvironmentOn.PolyBounded.mono {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}
    {Z : QEnvironmentOn L S} {p q : Polynomial ℕ} (h : Z.PolyBounded p)
    (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : Z.PolyBounded q :=
  fun κ z => (h κ z).mono (hpq _)

/-- Call budget of every hybrid-protocol activation, as `HybridProtocol.PolyBounded`. -/
@[expose] def QHybridProtocol.PolyBounded {SubIn SubOut : Type} {LS : ℕ → Fin n × SubIn → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (ρ κ C).IsBounded (p.eval κ)

/-- **Subroutine replacement preserves budgets**, with the overhead of `compose_polyBounded`. -/
theorem QProtocol.compose_polyBounded {SubIn SubOut NQ NR : Type} {Oρ Oσ : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LNσ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN}
    {σ : QProtocol n SubIn SubOut NQ NR Oσ LS LNσ} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : σ.PolyBounded pσ) :
    (QProtocol.compose ρ σ).PolyBounded ((pρ + 1) * (pσ + 1) + pσ) := fun κ C => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact (QMachine.isBounded_hybridWrap (hρ κ C)).comp (QMachine.isBounded_routeCorrupt C (hσ κ C))

end Budgets

/-! ### Classical participants -/

section Classical

/-- A classical protocol as a quantum one: no register, and its ports ignore the wires they are
lent. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.Protocol.toQ (π : Protocol n In Out NetQ NetR) :
    QProtocol n In Out NetQ NetR (fun _ => Empty) LP LN :=
  fun κ C => QMachine.ofMachine _ _ (π κ C)

/-- A classical ideal functionality as a quantum one: it ignores the wires its callers lend. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.IdealFunctionality.toQ {BackQ BackR : Type}
    {LB : ℕ → BackQ → Type} (F : IdealFunctionality n In Out BackQ BackR) :
    QIdealFunctionality n In Out BackQ BackR LP LB where
  State := F.State
  init := F.init
  onInput _ i x := fun s => ProbOracleComp.sample ((F.onInput i x).run s)
  onBackdoor _ q := fun s => ProbOracleComp.sample ((F.onBackdoor q).run s)

/-- **The classical ideal protocol, lifted**: the ideal protocol of a classical functionality's lift
is the lift of its classical ideal protocol. -/
theorem _root_.Cslib.Crypto.Protocols.UC.IdealFunctionality.toQ_toQProtocol {BackQ BackR : Type}
    {LB : ℕ → BackQ → Type} (F : IdealFunctionality n In Out BackQ BackR) :
    (F.toQ (LP := LP) (LB := LB)).toQProtocol = Protocol.toQ F.toProtocol := by
  funext κ C
  change QMachine.mk F.State (F.init κ C) _ = QMachine.mk F.State (F.init κ C) _
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | q
  · exact (ProbOracleComp.simulate_sample _ _).trans (ProbOracleComp.simulate_sample _ _).symm
  · exact (ProbOracleComp.simulate_sample _ _).trans (ProbOracleComp.simulate_sample _ _).symm

/-- A classical adversary as a quantum one: no register, and it lends nothing. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.ExecAdversary.toQ
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) :
    QExecAdversary n In Out NetQ NetR AdvQ AdvR (fun _ _ => Empty) (fun _ _ => Empty) LAdv where
  Reg _ := Empty
  machine κ C := QMachine.ofMachine _ _ (A κ C)

/-- A classical environment as a quantum one: no wires, and it lends nothing. -/
@[expose] noncomputable def _root_.Cslib.Crypto.Protocols.UC.Environment.toQ
    (Z : Environment n In Out AdvQ AdvR) :
    QEnvironment n In Out AdvQ AdvR (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog κ z := ProbOracleComp.simulate liftC (Z κ z)

/-- **A classical protocol has its classical budgets**: `toQ` neither adds nor removes a call. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Protocol.toQ_polyBounded
    (π : Protocol n In Out NetQ NetR) (p : Polynomial ℕ) :
    (π.toQ (LP := LP) (LN := LN)).PolyBounded p ↔ π.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C => QMachine.isBounded_ofMachine (π κ C) _

/-- **A classical adversary has its classical budgets**: `toQ` neither adds nor removes a call. -/
theorem _root_.Cslib.Crypto.Protocols.UC.ExecAdversary.toQ_polyBounded
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (p : Polynomial ℕ) :
    (A.toQ (LAdv := LAdv)).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C => QMachine.isBounded_ofMachine (A κ C) _

/-- **A classical environment has its classical budget**: `toQ` neither adds nor removes a call,
private samples included. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Environment.toQ_polyBounded
    (Z : Environment n In Out AdvQ AdvR) (p : Polynomial ℕ) :
    Z.toQ.PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun z => isQueryBounded_simulate_liftC_iff (Z κ z) _

end Classical

/-! ### The execution -/

/-- The closed system the environment talks to, as `execMachine`: the adversary in front of the
corruption-routed protocol. Its register is the adversary's beside the protocol's. -/
@[expose] def qExecMachine (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (κ : ℕ) (C : Finset (Fin n)) :
    QMachine (A.Reg κ ⊕ O κ) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR) :=
  ((A κ C).liftRight (LP κ) (partySpec n In Out)).comp ((π κ C).routeCorrupt C)

/-- The quantum UC execution experiment, as `exec`: the law of the environment's output bit when
it interacts with protocol `π` and adversary `A`, with corrupted parties `C`, security parameter
`κ` and input `z`. The environment's wires start in `Z.init κ z`, and the registers of `A` and `π`
in `|0⟩`. -/
@[expose] noncomputable def qExec [∀ κ, Wires (O κ)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) : PMF Bool :=
  (qExecMachine π A κ C).run (Z κ z) (Z.init κ z)

/-- **The placement of the protocol's register does not matter**: the execution is the same for
every `Wires (O κ)`. -/
theorem qExec_wires_irrel (w₁ w₂ : ∀ κ, Wires (O κ)) (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    (letI := w₁; qExec π A C Z κ z) = (letI := w₂; qExec π A C Z κ z) :=
  QMachine.run_wires_irrel (@instWiresSum _ _ (A.wires κ) (w₁ κ))
    (@instWiresSum _ _ (A.wires κ) (w₂ κ)) (qExecMachine π A κ C) (Z κ z) (Z.init κ z)

/-! ### Stepping the execution

As classical cslib tests step `exec` with `execMachine_handle_inl_of_notMem` and
`execMachine_handle_inr`, these lemmas step the closed system placed below an environment with wires
`WZ`, one environment call lending `e` at a time. The environment's device calls pass through
(`QMachine.host_handle_inl`). The joint register is `WZ ⊕ (A.Reg κ ⊕ O κ)`; the adversary's wires
lie at `outerWires e`, the wires of a protocol activation at `innerWires (resolve e)`. Lending
types are stated as the families `Sum.elim (LP κ) (LAdv κ)` give them, as in the hosted machine's
interface. -/

section Steps

variable (π : QProtocol n In Out NetQ NetR O LP LN)
  (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (κ : ℕ) (C : Finset (Fin n))
  {WZ : Type}

/-- The initial state of the closed system: the protocol's, then the adversary's. -/
theorem qExecMachine_init :
    (qExecMachine π A κ C).init = do
      let sP ← (π κ C).init
      let sA ← (A κ C).init
      return (sA, sP) :=
  rfl

/-- **An honest party's activation**: the protocol answers on its own wires and the wires the
environment lends, `innerWires (resolve e) inr`; the adversary's state is unchanged. -/
theorem qExecMachine_host_party_of_notMem {i : Fin n} (hi : i ∉ C) (x : In)
    (e : Sum.elim (LP κ) (LAdv κ) (.inl (i, x)) ↪ WZ)
    (s : ((qExecMachine π A κ C).host WZ).State) :
    (((qExecMachine π A κ C).host WZ).handle (.inr ⟨.inl (i, x), e⟩)).run s =
      (fun p => (p.1, (s.1, p.2))) <$> ProbOracleComp.simulate
        (wireMap (innerWires (OA := A.Reg κ) (OP := O κ)
          (L' := Sum.elim (LP κ) (LN κ) (.inl (i, x))) (resolve e) Function.Embedding.inr))
        (((π κ C).handle (.inl (i, x))).run s.2) := by
  refine (QMachine.host_comp_handle_inr _ _ _ _ _ _).trans ?_
  erw [QMachine.liftRight_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
    QMachine.below_handle_inr, QMachine.routeCorrupt_handle_inl_of_notMem C _ hi, Functor.map_map]
  rfl

/-- **A corrupted party's activation** is refused: the environment's call returns `none`, and
nothing changes. -/
theorem qExecMachine_host_party_of_mem {i : Fin n} (hi : i ∈ C) (x : In)
    (e : Sum.elim (LP κ) (LAdv κ) (.inl (i, x)) ↪ WZ)
    (s : ((qExecMachine π A κ C).host WZ).State) :
    (((qExecMachine π A κ C).host WZ).handle (.inr ⟨.inl (i, x), e⟩)).run s = pure (none, s) := by
  refine (QMachine.host_comp_handle_inr _ _ _ _ _ _).trans ?_
  erw [QMachine.liftRight_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
    QMachine.below_handle_inr, QMachine.routeCorrupt_handle_inl_of_mem C _ hi]
  rfl

/-- **An adversary activation**, as `execMachine_handle_inr`: the adversary's activation, its
imports lifted past the party port (`liftImports`), runs against the corruption-routed protocol
placed below it (`QMachine.below`). Its device calls act on its wires in the joint register,
`outerWires e`: its own register and the wires the environment lends. -/
theorem qExecMachine_host_adv (a : AdvQ) (e : Sum.elim (LP κ) (LAdv κ) (.inr a) ↪ WZ)
    (s : ((qExecMachine π A κ C).host WZ).State) :
    (((qExecMachine π A κ C).host WZ).handle (.inr ⟨.inr a, e⟩)).run s =
      Equiv.prodAssoc _ _ _ <$> (((π κ C).routeCorrupt C).below (A.Reg κ) (resolve e)).runFrom
        (ProbOracleComp.simulate
          (spec := QPorts (A.Reg κ ⊕ LAdv κ a) (Sum.elim (LP κ) (LN κ))
            (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)))
          (liftImports (V := A.Reg κ ⊕ Sum.elim (LP κ) (LAdv κ) (.inr a)) (LP κ)
            (partySpec n In Out)) (((A κ C).handle a).run s.1)) s.2 :=
  QMachine.host_comp_handle_inr _ _ _ _ _ _

end Steps

/-! ### Unfolding the execution -/

section Unfold

variable [∀ κ, Wires (O κ)] (π : QProtocol n In Out NetQ NetR O LP LN)
  (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
  (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool)

/-- **The execution, unfolded**: sample the closed system's initial state, run the environment's
program against the closed system placed below its wires, and close the device on the joint
register `Z.Reg κ ⊕ (A.Reg κ ⊕ O κ)`, from the environment's initial state with the registers of
`A` and `π` appended in `|0⟩`. -/
theorem qExec_eq_bind :
    qExec π A C Z κ z = (qExecMachine π A κ C).init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ)))
        (Prod.fst <$> ((qExecMachine π A κ C).host (Z.Reg κ)).runFrom (Z κ z) s)
        (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ ⊕ O κ)))).map Prod.fst :=
  QMachine.run_eq_bind _ _ _

/-- `qExec_eq_bind` when the closed system's initial state is fixed. -/
theorem qExec_of_init_pure (s₀ : (qExecMachine π A κ C).State)
    (h : (qExecMachine π A κ C).init = pure s₀) :
    qExec π A C Z κ z = (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ)))
      (Prod.fst <$> ((qExecMachine π A κ C).host (Z.Reg κ)).runFrom (Z κ z) s₀)
      (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ ⊕ O κ)))).map Prod.fst :=
  QMachine.run_of_init_pure _ _ _ _ h

/-- `qExec_eq_bind` when the closed system's initial state is a function of a sample. -/
theorem qExec_of_init_map {β : Type} (X : ProbComp β) (g : β → (qExecMachine π A κ C).State)
    (h : (qExecMachine π A κ C).init = g <$> X) :
    qExec π A C Z κ z = X.eval.bind fun x =>
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ)))
        (Prod.fst <$> ((qExecMachine π A κ C).host (Z.Reg κ)).runFrom (Z κ z) (g x))
        (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ ⊕ O κ)))).map Prod.fst :=
  QMachine.run_of_init_map (qExecMachine π A κ C) (Z κ z) (Z.init κ z) X g h

end Unfold

/-- **Classical agreement**: with a classical protocol, adversary and environment, the quantum
execution is the classical execution `UC.exec`. -/
theorem qExec_ofMachine (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    qExec (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
        (A.toQ (LAdv := fun _ _ => Empty)) C Z.toQ κ z =
      (exec π A C Z κ z).eval := by
  simp only [qExec, qExecMachine, QMachine.run, Protocol.toQ, ExecAdversary.toQ,
    Environment.toQ]
  rw [QMachine.liftRight_ofMachine, QMachine.routeCorrupt_ofMachine, QMachine.host_comp_link,
    Machine.link_comp, QMachine.ofMachine_host_link, QMachine.ofMachine_host_link,
    ProbOracleComp.simulate_simulate, Machine.simulate_closed]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_sample _ _ _)).trans ?_
  rw [PMF.map_comp, ← Machine.link_comp]
  exact PMF.map_id _

end Cslib.Crypto.Protocols.UC.Quantum
