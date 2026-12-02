/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-!
# A local quantum oracle shared by the honest parties and the adversary

The oracle is a subroutine protocol, as a random oracle is a hybrid in classical cslib: `roOracle`
holds a uniform table `H : Bool → Bool`, answers its party port with the entry `H a`, and answers
its network port, a call that lends two wires, with the oracle unitary `|x, y⟩ ↦ |x, y ⊕ H x⟩` on
the lent wires. The protocol `lookupProtocol` is `QProtocol.compose lookupHybrid roOracle`: the
honest party of `lookupHybrid` answers an input `a` by a classical lookup at the subroutine's party
port, and the adversary reaches the oracle's network port, with its lending, through the routed
network port of the composition. So the oracle is local: it is part of the protocol.

* `lookup_law`, `lookup_agree`: the environment asks the honest party for the entry at `a`, then
  has the adversary query the oracle at `a` in superposition, on two wires of its own register,
  and read the answer. Both answers are the same entry of the same table.
* `programmed_law`: in the ideal world the simulator is the adversary composed (`QMachine.comp`)
  with `programmer p`, a machine that implements the adversary's network port itself. It answers
  oracle queries from its own table, with the oracle unitary on the wires the adversary lends,
  and programs the entry at `p` to `true` on the adversary's classical network call. An oracle
  query made after that call sees the programmed value, and the answer given before it is
  unchanged. `real_program_law` gives the same environment's law in the real world, where both
  answers are `H p`.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumSharedOracle

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### Gates -/

/-- The oracle permutation `|x, y⟩ ↦ |x, y ⊕ H x⟩` on two bits. -/
def xorBits (H : Bool → Bool) (x : Fin 2 → Bool) : Fin 2 → Bool := ![x 0, x 1 ^^ H (x 0)]

theorem xorBits_involutive (H : Bool → Bool) : Function.Involutive (xorBits H) := fun x => by
  funext i
  fin_cases i <;> simp [xorBits]

/-- The oracle unitary of the table `H`. -/
noncomputable def oracleGate (H : Bool → Bool) : Gate 2 :=
  Gate.ofInvolutive (xorBits H) (xorBits_involutive H)

/-- Flip a bit when `a` is set. -/
def flipIf (a : Bool) (x : Fin 1 → Bool) : Fin 1 → Bool := fun _ => x 0 ^^ a

theorem flipIf_involutive (a : Bool) : Function.Involutive (flipIf a) := fun x => by
  funext i
  fin_cases i
  simp [flipIf]

/-- Flip a wire when `a` is set. -/
noncomputable def setGate (a : Bool) : Gate 1 := Gate.ofInvolutive (flipIf a) (flipIf_involutive a)

/-- Flipping a wire of a basis state by `a`. -/
theorem set_bit {N : ℕ} (w : Fin 1 ↪ Fin N) (a : Bool) (x : Fin N → Bool) :
    (basis x).evolve (place w (setGate a)) = basis (Function.update x (w 0) (x (w 0) ^^ a)) := by
  apply evolve_basis_ofPerm
  · intro i
    rw [Subsingleton.elim i 0, Function.update_self]
    rfl
  · intro j hj
    exact Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) _ _

/-- The oracle unitary on two wires of a basis state. -/
theorem oracle_bits {N : ℕ} (w : Fin 2 ↪ Fin N) (H : Bool → Bool) (x : Fin N → Bool) :
    (basis x).evolve (place w (oracleGate H)) =
      basis (Function.update x (w 1) (x (w 1) ^^ H (x (w 0)))) := by
  have hne : w 0 ≠ w 1 := fun h => absurd (w.injective h) (by decide)
  apply evolve_basis_ofPerm
  · intro i
    fin_cases i
    · simp [hne, xorBits]
    · simp [xorBits]
  · intro j hj
    exact Function.update_of_ne (fun h => hj ⟨1, h.symm⟩) _ _

/-! ### The oracle, the hybrid protocol and their composition -/

/-- The oracle as a protocol: one machine holding a uniform table. Its party port answers `a`
classically with the entry; its network port lends two wires and applies the oracle unitary to
them. Its register is empty: the table is classical. -/
noncomputable abbrev roOracle :
    QProtocol 1 Bool Bool Unit Unit (fun _ => Empty) (fun _ _ => Empty) (fun _ _ => Fin 2) :=
  fun _ _ =>
    { State := Bool → Bool
      init := ProbComp.uniform (Bool → Bool)
      handle
        | .inl (_, a) => fun H => pure (some (H a), H)
        | .inr () => fun H => do
            let _ ← ProbOracleComp.query
              (spec := QPorts (Empty ⊕ Fin 2) (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl ⟨2, Function.Embedding.inr, .unitary (oracleGate H)⟩)
            pure ((), H) }

/-- A one-party protocol in the oracle-hybrid model: the party answers an input `a` by looking
`a` up at the subroutine's party port, a classical call (`liftC`); its own network port carries a
classical message and does nothing. -/
abbrev lookupHybrid : QHybridProtocol 1 Bool Bool Unit Unit Bool Bool (fun _ => Empty)
    (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl p => fun s => (fun r => (r, s)) <$>
            (liftC p : ProbOracleComp
              (QPorts (Empty ⊕ Empty) (fun _ : Fin 1 × Bool => Empty) (partySpec 1 Bool Bool)) _)
        | .inr () => fun s => pure ((), s) }

/-- The protocol: the hybrid protocol with the oracle as its subroutine. -/
noncomputable abbrev lookupProtocol := QProtocol.compose lookupHybrid roOracle

/-! ### The adversary -/

/-- The network port of `lookupProtocol`: the hybrid's own message, and the oracle's routed
network port. -/
abbrev NetQπ := Unit ⊕ RoutedNetQ 1 Bool Unit

/-- The replies of that network port. -/
abbrev NetRπ := Unit ⊕ RoutedNetR Bool Unit

/-- What a call of that network port lends: two wires for an oracle query, nothing otherwise. -/
abbrev LNπ : NetQπ → Type := Sum.elim (fun _ => Empty) (Sum.elim (fun _ => Empty) (fun _ => Fin 2))

/-- The adversary's commands: query the oracle at an address, or send the hybrid's message. -/
inductive Cmd | ask (a : Bool) | ping

/-- The adversary's ports in an activation: the device of its two wires (it is lent none), and
the routed network port of `lookupProtocol`. -/
abbrev AdvPorts := QPorts (Fin 2 ⊕ Empty) (Sum.elim (fun _ : Fin 1 × Bool => Empty) LNπ)
  (netSpec (RoutedNetQ 1 Bool NetQπ) (RoutedNetR Bool NetRπ))

/-- The adversary's first wire. -/
def wire₀ : Fin 1 ↪ Fin 2 ⊕ Empty := ⟨fun _ => .inl 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The adversary's second wire. -/
def wire₁ : Fin 1 ↪ Fin 2 ⊕ Empty := ⟨fun _ => .inl 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The oracle query, a call of the network port that lends both of the adversary's wires. -/
abbrev oracleQuery : (Σ q : RoutedNetQ 1 Bool NetQπ,
    Sum.elim (fun _ : Fin 1 × Bool => Empty) LNπ q ↪ Fin 2 ⊕ Empty) :=
  ⟨.inr (.inr (.inr ())), Function.Embedding.inl⟩

/-- An adversary with two wires. On `ask a` it prepares `|a, 0⟩`, queries the oracle on its two
wires, reads the answer and resets the wires to `|00⟩`. On `ping` it sends the hybrid's message,
a classical call. -/
noncomputable abbrev asker : QExecAdversary 1 Bool Bool NetQπ NetRπ Cmd Bool (fun _ _ => Empty)
    (fun _ => LNπ) (fun _ _ => Empty) where
  Reg _ := Fin 2
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle
        | .ask a => fun s => do
            let _ ← ProbOracleComp.query (spec := AdvPorts)
              (.inl ⟨1, wire₀, .unitary (setGate a)⟩)
            let _ ← ProbOracleComp.query (spec := AdvPorts) (.inr oracleQuery)
            let v ← ProbOracleComp.query (spec := AdvPorts) (.inl ⟨1, wire₁, .measure⟩)
            let _ ← ProbOracleComp.query (spec := AdvPorts)
              (.inl ⟨1, wire₀, .unitary (setGate a)⟩)
            let _ ← ProbOracleComp.query (spec := AdvPorts)
              (.inl ⟨1, wire₁, .unitary (setGate (v 0))⟩)
            pure (v 0, s)
        | .ping => fun s => do
            let _ ← ProbOracleComp.query (spec := AdvPorts)
              (.inr ⟨.inr (.inl ()), (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2 ⊕ Empty)⟩)
            pure (false, s) }

/-! ### The environments -/

/-- The environment's ports: no wires, and the party port and the adversary, which lend none. -/
abbrev EnvPorts :=
  QPorts (Fin 0) (Sum.elim (fun _ : Fin 1 × Bool => Empty) (fun _ : Cmd => Empty))
    (execSpec 1 Bool Bool Cmd Bool)

/-- The environment's classical call of the honest party with input `a`. -/
abbrev callParty (a : Bool) : ProbOracleComp EnvPorts (Option Bool) :=
  liftC (ι := (Fin 1 × Bool) ⊕ Cmd) (.inl (0, a))

/-- The environment's classical call of the adversary with command `c`. -/
abbrev callAdv (c : Cmd) : ProbOracleComp EnvPorts Bool :=
  liftC (ι := (Fin 1 × Bool) ⊕ Cmd) (.inr c)

/-- Ask the honest party for the entry at `a`, then have the adversary query the oracle at `a`,
and report `f` of the two answers. -/
def lookupProg (a : Bool) (f : Bool → Bool → Bool) : ProbOracleComp EnvPorts Bool := do
  let v ← callParty a
  let w ← callAdv (.ask a)
  pure (f (v.getD false) w)

/-- Have the adversary query the oracle at `a`, send the hybrid's message, and query `a` again;
report `f` of the two answers. -/
def programProg (a : Bool) (f : Bool → Bool → Bool) : ProbOracleComp EnvPorts Bool := do
  let w₁ ← callAdv (.ask a)
  let _ ← callAdv .ping
  let w₂ ← callAdv (.ask a)
  pure (f w₁ w₂)

/-- An environment with no wires running `prog`. -/
noncomputable abbrev envOf (prog : ProbOracleComp EnvPorts Bool) :
    QEnvironment 1 Bool Bool Cmd Bool (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 0
  init _ _ := basis fun _ => false
  prog _ _ := prog

/-! ### One `ask` activation on the device -/

/-- One `ask a` activation of the adversary with oracle table `T`, as a device program on a joint
register `V` in which the adversary's wires lie at `w`. -/
noncomputable def askProgram {V : Type} (w : Fin 2 ⊕ Empty ↪ V) (a : Bool) (T : Bool → Bool) :
    ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) Bool := do
  let _ ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, wire₀.trans w, .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨2, Function.Embedding.inl.trans w, .unitary (oracleGate T)⟩)
  let v ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, wire₁.trans w, .measure⟩)
  let _ ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, wire₀.trans w, .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, wire₁.trans w, .unitary (setGate (v 0))⟩)
  pure (v 0)

/-- **An `ask` activation answers from the table.** From `|0…0⟩` it returns `T a` and leaves the
register in `|0…0⟩`. -/
theorem runWith_askProgram {V : Type} [Wires V] (w : Fin 2 ⊕ Empty ↪ V) (a : Bool)
    (T : Bool → Bool) :
    ProbOracleComp.runWith (closedHandler V) (askProgram w a T) (basis fun _ => false) =
      PMF.pure (T a, basis fun _ => false) := by
  have hne : Wires.equiv (w (.inl 0)) ≠ Wires.equiv (w (.inl 1)) := fun h => by
    simpa using w.injective (Wires.equiv.injective h)
  have h₀ : ((wire₀.trans w).trans Wires.equiv.toEmbedding) 0 = Wires.equiv (w (.inl 0)) := rfl
  have h₁ : ((wire₁.trans w).trans Wires.equiv.toEmbedding) 0 = Wires.equiv (w (.inl 1)) := rfl
  have h₂ : ((Function.Embedding.inl.trans w).trans Wires.equiv.toEmbedding) 0 =
      Wires.equiv (w (.inl 0)) := rfl
  have h₃ : ((Function.Embedding.inl.trans w).trans Wires.equiv.toEmbedding) 1 =
      Wires.equiv (w (.inl 1)) := rfl
  simp only [askProgram, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [set_bit, oracle_bits]
  simp only [measure_basis, PMF.pure_bind]
  rw [set_bit, set_bit]
  simp only [h₀, h₁, h₂, h₃, Function.comp_apply]
  refine congrArg PMF.pure (Prod.ext ?_ (congrArg basis ?_))
  · simp [hne.symm]
  · funext j
    simp only [Function.update_apply]
    split_ifs <;> simp_all

/-! ### The real world -/

/-- The joint register: the environment's (no) wires, the adversary's and the protocol's. -/
abbrev Sys := Fin 0 ⊕ (Fin 2 ⊕ (Empty ⊕ Empty))

/-- The closed system of the real world, placed below the environment. -/
noncomputable abbrev RealSys (κ : ℕ) := (qexecMachine lookupProtocol asker κ ∅).host (Fin 0)

/-- The state of the real system when the oracle holds the table `H`. -/
def realState (κ : ℕ) (H : Bool → Bool) : (qexecMachine lookupProtocol asker κ ∅).State :=
  ((), ((), H))

/-- The real system starts with a uniform table. -/
theorem init_real (κ : ℕ) :
    (qexecMachine lookupProtocol asker κ ∅).init = realState κ <$> ProbComp.uniform (Bool → Bool) :=
  rfl

/-- Where the adversary's wires lie in the real joint register. -/
abbrev realWires : Fin 2 ⊕ Empty ↪ Sys :=
  outerWires (OP := Empty ⊕ Empty) (Function.Embedding.ofIsEmpty : Empty ↪ Fin 0)

/-- The honest lookup touches no wire and returns the entry of the oracle's table. -/
theorem step_party_real (κ : ℕ) (a : Bool) (H : Bool → Bool) :
    (RealSys κ).runFrom (callParty a) (realState κ H) = pure (some (H a), realState κ H) := by
  erw [Machine.runFrom_query, qexecMachine_host_party_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
  rfl

/-- The adversary's message reaches the hybrid protocol and changes nothing. -/
theorem step_ping_real (κ : ℕ) (H : Bool → Bool) :
    (RealSys κ).runFrom (callAdv .ping) (realState κ H) = pure (false, realState κ H) :=
  (Machine.runFrom_query _ _ _).trans rfl

/-- An `ask` activation: the adversary's oracle query reaches the oracle through the routed
network port of the composition, and the oracle unitary of the table acts on the adversary's
wires. -/
theorem step_ask_real (κ : ℕ) (a : Bool) (H : Bool → Bool) :
    (RealSys κ).runFrom (callAdv (.ask a)) (realState κ H) =
      (fun v => (v, realState κ H)) <$> askProgram realWires a H :=
  (Machine.runFrom_query _ _ _).trans rfl

/-- The honest lookup touches no wire and returns `H a`; the adversary's oracle query applies the
oracle unitary of the same table to the adversary's wires. -/
theorem run_lookup (κ : ℕ) (a : Bool) (f : Bool → Bool → Bool) (H : Bool → Bool) :
    (RealSys κ).runFrom (lookupProg a f) (realState κ H) = (do
      let w ← askProgram realWires a H
      pure (f (H a) w, realState κ H)) := by
  simp only [lookupProg, Machine.runFrom_bind, Machine.runFrom_pure]
  rw [step_party_real]
  simp only [pure_bind]
  rw [step_ask_real]
  simp only [bind_map_left]
  rfl

/-- In the real world the adversary's message changes nothing, and both queries see the oracle's
table. -/
theorem run_program_real (κ : ℕ) (a : Bool) (f : Bool → Bool → Bool) (H : Bool → Bool) :
    (RealSys κ).runFrom (programProg a f) (realState κ H) = (do
      let w₁ ← askProgram realWires a H
      let w₂ ← askProgram realWires a H
      pure (f w₁ w₂, realState κ H)) := by
  simp only [programProg, Machine.runFrom_bind, Machine.runFrom_pure]
  rw [step_ask_real]
  simp only [bind_map_left]
  rw [step_ping_real]
  simp only [pure_bind]
  rw [step_ask_real]
  simp only [bind_map_left]

/-- **One table behind both ports.** The honest party's classical answer and the adversary's
superposition query at the same address have the joint law of `(H a, H a)` for a uniform table
`H`. -/
theorem lookup_law (κ : ℕ) (z : List Bool) (a : Bool) (f : Bool → Bool → Bool) :
    qexec lookupProtocol asker ∅ (envOf (lookupProg a f)) κ z =
      (Probability.PMF.uniformOfFintype (Bool → Bool)).map fun H => f (H a) (H a) := by
  rw [qexec_of_init_map _ _ _ _ _ _ _ _ (init_real κ), ProbComp.eval_uniform, ← PMF.bind_pure_comp]
  congr 1
  funext H
  rw [run_lookup, zeroExtend_basis, zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  erw [runWith_askProgram]
  simp only [PMF.pure_bind, PMF.pure_map, Function.comp_apply]

/-- The two answers always agree. -/
theorem lookup_agree (κ : ℕ) (z : List Bool) (a : Bool) :
    qexec lookupProtocol asker ∅ (envOf (lookupProg a (· == ·))) κ z = PMF.pure true := by
  rw [lookup_law]
  simp only [beq_self_eq_true]
  exact PMF.map_const _ _

/-- In the real world the adversary's two queries at `p`, before and after its message, both
answer `H p`. -/
theorem real_program_law (κ : ℕ) (z : List Bool) (p : Bool) (f : Bool → Bool → Bool) :
    qexec lookupProtocol asker ∅ (envOf (programProg p f)) κ z =
      (Probability.PMF.uniformOfFintype (Bool → Bool)).map fun H => f (H p) (H p) := by
  rw [qexec_of_init_map _ _ _ _ _ _ _ _ (init_real κ), ProbComp.eval_uniform, ← PMF.bind_pure_comp]
  congr 1
  funext H
  rw [run_program_real, zeroExtend_basis, zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  erw [runWith_askProgram]
  simp only [PMF.pure_bind]
  erw [runWith_askProgram]
  simp only [PMF.pure_bind, PMF.pure_map, Function.comp_apply]

/-! ### The ideal world: a simulator that programs its oracle -/

/-- The ideal protocol of this test: the party's output is withheld, and the network port carries
one classical message. -/
abbrev silent : Protocol 1 Bool Bool Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure ((), s) }

/-- `silent` as a quantum protocol. -/
abbrev silentQ : QProtocol 1 Bool Bool Unit Unit (fun _ => Empty) (fun _ _ => Empty)
    (fun _ _ => Empty) :=
  Protocol.toQ silent

/-- The machine a simulator puts behind the adversary: it implements the adversary's network port,
the routed network port of `lookupProtocol`, on its own table, starting from all `false`. It answers
an oracle query with the oracle unitary of its table on the two wires the adversary lends, and the
adversary's message by programming the entry at `p` to `true`. It calls nothing below it. -/
noncomputable abbrev programmer (p : Bool) :
    QMachine Empty (Sum.elim (fun _ : Fin 1 × Bool => Empty) (fun _ : Unit => Empty))
      (netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (Sum.elim (fun _ : Fin 1 × Bool => Empty) LNπ)
      (netSpec (RoutedNetQ 1 Bool NetQπ) (RoutedNetR Bool NetRπ)) where
  State := Bool → Bool
  init := pure fun _ => false
  handle
    | .inl _ => fun T => pure (.inl none, T)
    | .inr (.inl ()) => fun T => pure (.inr (.inl ()), Function.update T p true)
    | .inr (.inr (.inl _)) => fun T => pure (.inr (.inr (.inl none)), T)
    | .inr (.inr (.inr ())) => fun T => do
        let _ ← ProbOracleComp.query
          (spec := QPorts (Empty ⊕ Fin 2) (Sum.elim (fun _ : Fin 1 × Bool => Empty)
            (fun _ : Unit => Empty)) (netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)))
          (.inl ⟨2, Function.Embedding.inr, .unitary (oracleGate T)⟩)
        pure (.inr (.inr (.inr ())), T)

/-- The simulator: the adversary composed with `programmer p`. Its register is the adversary's
beside the programmer's (empty) one. -/
noncomputable abbrev simulator (p : Bool) : QExecAdversary 1 Bool Bool Unit Unit Cmd Bool
    (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 2 ⊕ Empty
  machine κ C := (asker κ C).comp (programmer p)

/-- The joint register of the ideal world. -/
abbrev SimSys := Fin 0 ⊕ ((Fin 2 ⊕ Empty) ⊕ Empty)

/-- The closed system of the ideal world, placed below the environment. -/
noncomputable abbrev IdealSys (κ : ℕ) (p : Bool) :=
  (qexecMachine silentQ (simulator p) κ ∅).host (Fin 0)

/-- The state of the ideal system when the programmer's table is `T`. -/
def simState (κ : ℕ) (p : Bool) (T : Bool → Bool) :
    (qexecMachine silentQ (simulator p) κ ∅).State :=
  (((), T), ())

/-- Where the adversary's wires lie in the ideal joint register: first inside the simulator
(`QMachine.comp`), then in the execution. -/
abbrev simWires : Fin 2 ⊕ Empty ↪ SimSys :=
  Function.Embedding.inl.trans
    (outerWires (OA := Fin 2 ⊕ Empty) (OP := Empty) (Function.Embedding.ofIsEmpty : Empty ↪ Fin 0))

/-- An `ask` activation in the ideal world: the programmer answers the oracle query with the
oracle unitary of its table on the adversary's wires. -/
theorem step_ask_ideal (κ : ℕ) (p a : Bool) (T : Bool → Bool) :
    (IdealSys κ p).runFrom (callAdv (.ask a)) (simState κ p T) =
      (fun v => (v, simState κ p T)) <$> askProgram simWires a T :=
  (Machine.runFrom_query _ _ _).trans rfl

/-- The adversary's message reaches the programmer, which programs the entry at `p`. -/
theorem step_ping_ideal (κ : ℕ) (p : Bool) (T : Bool → Bool) :
    (IdealSys κ p).runFrom (callAdv .ping) (simState κ p T) =
      pure (false, simState κ p (Function.update T p true)) :=
  (Machine.runFrom_query _ _ _).trans rfl

/-- The programmer's oracle unitary acts on the adversary's wires, and the adversary's message
programs the table. -/
theorem run_program (κ : ℕ) (p a : Bool) (f : Bool → Bool → Bool) :
    (IdealSys κ p).runFrom (programProg a f) (simState κ p fun _ => false) = (do
      let w₁ ← askProgram simWires a fun _ => false
      let w₂ ← askProgram simWires a (Function.update (fun _ => false) p true)
      pure (f w₁ w₂, simState κ p (Function.update (fun _ => false) p true))) := by
  simp only [programProg, Machine.runFrom_bind, Machine.runFrom_pure]
  rw [step_ask_ideal]
  simp only [bind_map_left]
  rw [step_ping_ideal]
  simp only [pure_bind]
  rw [step_ask_ideal]
  simp only [bind_map_left]

/-- **The simulator's write is seen by later queries.** Asked at `p` before and after the
adversary's message, the simulated oracle first answers from the initial table (`false`) and then
from the table the simulator programmed during the message's activation (`true`). -/
theorem programmed_law (κ : ℕ) (z : List Bool) (p : Bool) (f : Bool → Bool → Bool) :
    qexec silentQ (simulator p) ∅ (envOf (programProg p f)) κ z = PMF.pure (f false true) := by
  rw [qexec_of_init_pure _ _ _ _ _ _ (simState κ p fun _ => false) rfl, run_program,
    zeroExtend_basis, zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  erw [runWith_askProgram]
  simp only [PMF.pure_bind]
  erw [runWith_askProgram]
  simp only [PMF.pure_bind, PMF.pure_map, Function.update_self]

end CslibFrontierTests.Crypto.UCQuantumSharedOracle
