/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
public import CslibFrontierTests.Crypto.UCQuantumCommon

/-!
# A global quantum oracle

Global setups whose port lends wires, in the execution `qgExec` of
`CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup`. Both are defined here and not exported.

**One oracle for everyone.** `roOracle` holds a uniform table `H : Bool → Bool`; a call lends two
wires and applies `|x, y⟩ ↦ |x, y ⊕ H x⟩` to them. The environment prepares `|a, 0⟩` on its own
wires and queries `G` directly; the adversary (`querier`) does the same on its own wires. Both read
`H a` (`shared_oracle_law`), so the two answers always agree (`shared_oracle_agree`).

**The honest protocol reaches the same oracle.** In the tests above the protocol never calls `G`.
In `honestQuerier`, the honest party prepares `|a, 0⟩` on its own register, queries `G` through the
protocol's port of `G`, and outputs its reading. The environment queries `G` directly at the same
address and compares: the two readings always agree (`honest_shared_agree`), so the protocol's
calls reach the same live instance of `G` as the environment's, not an independently sampled one.

**Programming is detected.** `coinOracle` holds a uniform bit `b`; a call lends one wire and XORs
`b` into it. The dummy-style adversary `relay` forwards the environment's question, with the wire
it is lent, to `G` through its own port. The simulator `programmer` answers that question itself
with an independent uniform bit. The environment `compareEnv` queries `G` directly on one wire,
asks the adversary on another, and compares the two readings: it always sees agreement with
`relay` (`relay_law`) and agreement with probability `1/2` with `programmer` (`programmer_law`), so
its advantage is exactly `1/2` (`programming_detected`). This exhibits one environment that
detects this programming simulator against this adversary in the global execution; it is not a
proof that `QGEmulatesWithin` and `QEmulatesWithin` differ as notions.

**The local counterpart.** When the same coin is part of the protocol (`localCoin`), reached only
through the network port, the environment can query it only through the adversary. Then no
environment tells `localRelay` from the same programming simulator
(`local_programming_undetected`): the world of the simulator with its bit `c` is, call by call,
the world of the relaying adversary with the protocol's coin `c`, and the advantage is `0`.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumGlobalOracle

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CslibFrontierTests.Crypto.UCQuantumCommon

/-! ### Device helpers -/

/-- A wire at a fixed position. -/
@[expose]
def cw {V : Type} (v : V) : Fin 1 ↪ V := ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩

@[simp] theorem cw_apply {V : Type} (v : V) (i : Fin 1) : cw v i = v := rfl

/-! ### The closed device on basis states -/

/-- XOR-ing `a` into one wire of a basis state of the closed register. -/
theorem closed_setGate {V : Type} [Wires V] (w : Fin 1 ↪ V) (a : Bool)
    (x : Fin (Wires.card V) → Bool) :
    closedHandler V (.inl ⟨1, w, .unitary (setGate a)⟩) (basis x) =
      PMF.pure (α := QPorts V (fun _ : Empty => Empty) OracleSpec.empty
          (.inl ⟨1, w, .unitary (setGate a)⟩) × DeviceState (Wires.card V) Unit Unit)
        ((), basis (Function.update x (Wires.equiv (w 0))
          (x (Wires.equiv (w 0)) ^^ a))) :=
  (closedHandler_unitary _ _ _).trans (by rw [evolve_setGate]; rfl)

/-- The oracle unitary on two wires of a basis state of the closed register. -/
theorem closed_oracle {V : Type} [Wires V] (w : Fin 2 ↪ V) (H : Bool → Bool)
    (x : Fin (Wires.card V) → Bool) :
    closedHandler V (.inl ⟨2, w, .unitary (oracleGate H)⟩) (basis x) =
      PMF.pure (α := QPorts V (fun _ : Empty => Empty) OracleSpec.empty
          (.inl ⟨2, w, .unitary (oracleGate H)⟩) × DeviceState (Wires.card V) Unit Unit)
        ((), basis (Function.update x (Wires.equiv (w 1))
          (x (Wires.equiv (w 1)) ^^ H (x (Wires.equiv (w 0)))))) :=
  (closedHandler_unitary _ _ _).trans (by rw [evolve_oracleGate]; rfl)

/-- Reading wires of a basis state of the closed register. -/
theorem closed_read {V : Type} [Wires V] {k : ℕ} (w : Fin k ↪ V)
    (x : Fin (Wires.card V) → Bool) :
    closedHandler V (.inl ⟨k, w, .measure⟩) (basis x) =
      PMF.pure (α := QPorts V (fun _ : Empty => Empty) OracleSpec.empty
          (.inl ⟨k, w, .measure⟩) × DeviceState (Wires.card V) Unit Unit)
        (fun i => x (Wires.equiv (w i)), basis x) :=
  (closedHandler_measure _ _).trans (measure_basis _ _)

/-! ### Running a closed machine -/

/-- Flip two wires `p` and `q` by `b` and `c`, read both, and compare. -/
noncomputable def flipsOn {V : Type} (p q : V) (b c : Bool) :
    ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) Bool := do
  let _ ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, cw p, .unitary (setGate b)⟩)
  let _ ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, cw q, .unitary (setGate c)⟩)
  let u ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, cw p, .measure⟩)
  let v ← ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, cw q, .measure⟩)
  pure (u 0 == v 0)

/-- From `|0…0⟩`, flipping two distinct wires by `b` and `c` and comparing them gives `b == c`. -/
theorem runWith_flipsOn {W O : Type} [Wires W] [Wires O] (p q : W ⊕ O)
    (hpq : Wires.equiv q ≠ Wires.equiv p) (b c : Bool) :
    (ProbOracleComp.runWith (closedHandler (W ⊕ O)) (flipsOn p q b c)
      (zeroExtend (basis fun _ => false) (Wires.card O))).map Prod.fst = PMF.pure (b == c) := by
  simp only [flipsOn, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, zeroExtend_basis, zeroIndex_zeros, closed_setGate, closed_read,
    PMF.pure_bind, cw_apply, Function.update_self, Function.update_of_ne hpq,
    Function.update_of_ne hpq.symm, Bool.false_xor, PMF.pure_map]

/-- The uniform bit puts mass `1/2` on each value. -/
theorem uniform_bool_apply (b : Bool) :
    Probability.PMF.uniformOfFintype Bool b = (1 / 2 : ENNReal) := by
  simp [Probability.PMF.uniformOfFintype_apply]

/-- Two independent uniform bits are equal with probability `1/2`. -/
theorem uniform_beq_false :
    ((Probability.PMF.uniformOfFintype Bool).bind fun b =>
      (Probability.PMF.uniformOfFintype Bool).bind fun c => PMF.pure (b == c)) false =
      (1 / 2 : ENNReal) := by
  simp only [PMF.bind_apply, tsum_bool, PMF.pure_apply, uniform_bool_apply]
  have e₁ : (false == false) = true := rfl
  have e₂ : (false == true) = false := rfl
  have e₃ : (true == false) = false := rfl
  have e₄ : (true == true) = true := rfl
  simp only [e₁, e₂, e₃, e₄, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add,
    add_zero]
  rw [show (1 / 2 : ENNReal) * (1 / 2) + 1 / 2 * (1 / 2) = (1 / 2 + 1 / 2) * (1 / 2) by ring,
    ENNReal.add_halves, one_mul]

/-- A protocol that does nothing and never calls `G`. -/
@[expose]
def idle {L : ℕ → Unit → Type} : QGlobalProtocol 1 Unit Unit Unit Unit L (fun _ : Unit => Unit)
    (fun _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure ((), s) }

/-! ### A random oracle shared by the environment and the adversary -/

/-- A global random oracle: a uniform table `H : Bool → Bool`; a call lends two wires and applies
`|x, y⟩ ↦ |x, y ⊕ H x⟩` to them. -/
@[expose]
noncomputable def roOracle : QGlobalSetup (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit) :=
  fun _ =>
  { State := Bool → Bool
    init := ProbComp.uniform (Bool → Bool)
    handle _ := fun H => do
      let _ ← ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Fin 2) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl ⟨2, Function.Embedding.inr, .unitary (oracleGate H)⟩)
      pure ((), H) }

/-- The ports of the querying adversary. -/
abbrev QueryPorts := QPorts (Fin 2 ⊕ Empty)
  (Sum.elim (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
    (fun _ : Unit => Fin 2))
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit) ⊕ₒ (fun _ : Unit => Unit))

/-- On `a`, the adversary prepares `|a, 0⟩` on its own two wires, queries `G` on them through its
own port of `G`, and reads the answer. -/
noncomputable abbrev querier : QGlobalExecAdversary 1 Unit Unit Unit Unit Bool Bool
    (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit) (fun _ _ => Empty) (fun _ _ => Empty)
    (fun _ _ => Empty) where
  Reg _ := Fin 2
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle a := fun s => do
        let _ ← ProbOracleComp.query (spec := QueryPorts)
          (.inl ⟨1, cw (.inl 0), .unitary (setGate a)⟩)
        let _ ← ProbOracleComp.query (spec := QueryPorts) (.inr ⟨.inr (), Function.Embedding.inl⟩)
        let v ← ProbOracleComp.query (spec := QueryPorts) (.inl ⟨1, cw (.inl 1), .measure⟩)
        pure (v 0, s) }

/-- The ports of the looking-up environment. -/
abbrev LookupPorts := QPorts (Fin 2)
  (Sum.elim (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Bool => Empty))
    (fun _ : Unit => Fin 2))
  (execSpec 1 Unit Unit Bool Bool ⊕ₒ (fun _ : Unit => Unit))

/-- Prepare `|a, 0⟩`, query `G` directly, ask the adversary to query `G` at `a`, read the answer
on the second wire, and report `f` of the two answers. -/
noncomputable def lookupProg (a : Bool) (f : Bool → Bool → Bool) :
    ProbOracleComp LookupPorts Bool := do
  let _ ← ProbOracleComp.query (spec := LookupPorts) (.inl ⟨1, cw 0, .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := LookupPorts) (.inr ⟨.inr (), Function.Embedding.refl _⟩)
  let v ← ProbOracleComp.query (spec := LookupPorts)
    (.inr ⟨.inl (.inr a), (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2)⟩)
  let u ← ProbOracleComp.query (spec := LookupPorts) (.inl ⟨1, cw 1, .measure⟩)
  pure (f (u 0) v)

/-- The environment running `lookupProg`, from `|00⟩`. -/
noncomputable def lookupEnv (a : Bool) (f : Bool → Bool → Bool) :
    QGlobalEnvironment 1 Unit Unit Bool Bool (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit)
      (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 2
  init _ _ := basis fun _ => false
  prog _ _ := lookupProg a f

/-- The closed register: the environment's wires, then the adversary's. -/
abbrev V₂ := Fin 2 ⊕ ((Fin 2 ⊕ Empty) ⊕ Empty)

/-- The device of the closed register. -/
abbrev DevPorts₂ := QPorts V₂ (fun _ : Empty => Empty) OracleSpec.empty

/-- The environment's two wires in the joint register. -/
@[expose] def envWires : Fin 2 ↪ V₂ := ⟨fun i => .inl i, fun _ _ h => Sum.inl_injective h⟩

/-- The adversary's two wires in the joint register. -/
@[expose] def advWires : Fin 2 ↪ V₂ :=
  ⟨fun i => .inr (.inl (.inl i)), fun _ _ h => Sum.inl_injective (Sum.inl_injective
    (Sum.inr_injective h))⟩

@[simp] theorem envWires_apply (i : Fin 2) : envWires i = .inl i := rfl

@[simp] theorem advWires_apply (i : Fin 2) : advWires i = .inr (.inl (.inl i)) := rfl

/-- The two lookups, as a device program on the closed register. -/
noncomputable def lookupDevice (H : Bool → Bool) (a : Bool) (f : Bool → Bool → Bool) :
    ProbOracleComp DevPorts₂ Bool := do
  let _ ← ProbOracleComp.query (spec := DevPorts₂) (.inl ⟨1, cw (.inl 0), .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := DevPorts₂) (.inl ⟨2, envWires, .unitary (oracleGate H)⟩)
  let _ ← ProbOracleComp.query (spec := DevPorts₂)
    (.inl ⟨1, cw (.inr (.inl (.inl 0))), .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := DevPorts₂) (.inl ⟨2, advWires, .unitary (oracleGate H)⟩)
  let v ← ProbOracleComp.query (spec := DevPorts₂)
    (.inl ⟨1, cw (.inr (.inl (.inl 1))), .measure⟩)
  let u ← ProbOracleComp.query (spec := DevPorts₂) (.inl ⟨1, cw (.inl 1), .measure⟩)
  pure (f (u 0) (v 0))

theorem runWith_lookupDevice (H : Bool → Bool) (a : Bool) (f : Bool → Bool → Bool) :
    (ProbOracleComp.runWith (closedHandler V₂) (lookupDevice H a f)
      (zeroExtend (basis fun _ => false) (Wires.card ((Fin 2 ⊕ Empty) ⊕ Empty)))).map Prod.fst =
      PMF.pure (f (H a) (H a)) := by
  simp only [lookupDevice, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, zeroExtend_basis, zeroIndex_zeros, closed_setGate, closed_read,
    closed_oracle, PMF.pure_bind, cw_apply, envWires_apply, advWires_apply, PMF.pure_map]
  simp

/-- The world the looking-up environment talks to. -/
noncomputable abbrev RoWorld (κ : ℕ) := (qgExecMachine roOracle idle querier κ ∅).host (Fin 2)

theorem ro_init (κ : ℕ) :
    (qgExecMachine roOracle idle querier κ ∅).init =
      (fun H => (((), ()), H)) <$> ProbComp.uniform (Bool → Bool) := rfl

theorem ro_direct (κ : ℕ) (H : Bool → Bool) :
    ((RoWorld κ).handle (.inr ⟨.inr (), Function.Embedding.refl _⟩)).run (((), ()), H) = (do
      let _ ← ProbOracleComp.query (spec := DevPorts₂)
        (.inl ⟨2, envWires, .unitary (oracleGate H)⟩)
      pure ((), (((), ()), H))) := by
  erw [qgExecMachine_host_setup]
  rfl

theorem ro_adv (κ : ℕ) (H : Bool → Bool) (a : Bool) :
    ((RoWorld κ).handle
        (.inr ⟨.inl (.inr a), (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2)⟩)).run
        (((), ()), H) = (do
      let _ ← ProbOracleComp.query (spec := DevPorts₂)
        (.inl ⟨1, cw (.inr (.inl (.inl 0))), .unitary (setGate a)⟩)
      let _ ← ProbOracleComp.query (spec := DevPorts₂)
        (.inl ⟨2, advWires, .unitary (oracleGate H)⟩)
      let v ← ProbOracleComp.query (spec := DevPorts₂)
        (.inl ⟨1, cw (.inr (.inl (.inl 1))), .measure⟩)
      pure (v 0, (((), ()), H))) := by
  erw [qgExecMachine_host_adv]
  rfl

theorem run_lookup (κ : ℕ) (H : Bool → Bool) (a : Bool) (f : Bool → Bool → Bool) :
    Prod.fst <$> (RoWorld κ).runFrom (lookupProg a f) (((), ()), H) = lookupDevice H a f := by
  unfold lookupProg
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
  simp only [bind_map_left]
  erw [Machine.runFrom_bind, Machine.runFrom_query, ro_direct]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, ro_adv]
  simp only [bind_assoc, pure_bind]
  rfl

/-- **One oracle for everyone.** The environment's direct query and the adversary's query, each in
its own wires, read the same entry of the same table: the output is `f (H a) (H a)` for a uniform
table `H`. -/
theorem shared_oracle_law (κ : ℕ) (z : List Bool) (a : Bool) (f : Bool → Bool → Bool) :
    qgExec roOracle idle querier ∅ (lookupEnv a f) κ z =
      (Probability.PMF.uniformOfFintype (Bool → Bool)).map fun H => f (H a) (H a) := by
  rw [qgExec_of_init_map _ _ _ _ _ _ _ _ _ (ro_init κ), ProbComp.eval_uniform]
  unfold lookupEnv
  have h (H : Bool → Bool) : (ProbOracleComp.runWith (closedHandler V₂)
      (Prod.fst <$> (RoWorld κ).runFrom (lookupProg a f) (((), ()), H))
      (zeroExtend (basis fun _ => false) (Wires.card ((Fin 2 ⊕ Empty) ⊕ Empty)))).map Prod.fst =
      PMF.pure (f (H a) (H a)) := by
    rw [run_lookup, runWith_lookupDevice]
  exact (congrArg _ (funext h)).trans (PMF.bind_pure_comp _ _)

/-- The two answers always agree. -/
theorem shared_oracle_agree (κ : ℕ) (z : List Bool) (a : Bool) :
    qgExec roOracle idle querier ∅ (lookupEnv a (· == ·)) κ z = PMF.pure true := by
  rw [shared_oracle_law]
  simp only [beq_self_eq_true]
  exact PMF.map_const _ _

/-! ### The honest protocol reaches the same oracle -/

/-- The ports of the querying party: the device of its two wires (it is lent none), and its port of
`G`, whose calls lend two wires. -/
abbrev PartyPorts := QPorts (Fin 2 ⊕ Empty) (fun _ : Unit => Fin 2) (fun _ : Unit => Unit)

/-- A protocol whose honest party, on its input, prepares `|a, 0⟩` on its own two wires, queries `G`
on them, and outputs the reading of the second wire. Its network port does nothing. -/
noncomputable abbrev honestQuerier (a : Bool) : QGlobalProtocol 1 Unit Bool Unit Unit
    (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit) (fun _ => Fin 2) (fun _ _ => Empty)
    (fun _ _ => Empty) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => do
          let _ ← ProbOracleComp.query (spec := PartyPorts)
            (.inl ⟨1, cw (.inl 0), .unitary (setGate a)⟩)
          let _ ← ProbOracleComp.query (spec := PartyPorts) (.inr ⟨(), Function.Embedding.inl⟩)
          let v ← ProbOracleComp.query (spec := PartyPorts) (.inl ⟨1, cw (.inl 1), .measure⟩)
          pure (some (v 0), s)
      | .inr _ => fun s => pure ((), s) }

/-- An adversary with no wires that does nothing. -/
abbrev idleGAdv : QGlobalExecAdversary 1 Unit Bool Unit Unit Unit Unit (fun _ (_ : Unit) => Fin 2)
    (fun _ : Unit => Unit) (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => pure ((), s) }

/-- Whether the party's output is the reading `u`. -/
def agree (r : Option Bool) (u : Bool) : Bool := r == some u

/-- The ports of the comparing environment of the honest protocol. -/
abbrev HonestEnvPorts := QPorts (Fin 2)
  (Sum.elim (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
    (fun _ : Unit => Fin 2))
  (execSpec 1 Unit Bool Unit Unit ⊕ₒ (fun _ : Unit => Unit))

/-- Prepare `|a, 0⟩`, query `G` directly, activate the honest party, read the answer on the second
wire, and report whether the party's output is that answer. -/
noncomputable def honestProg (a : Bool) : ProbOracleComp HonestEnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := HonestEnvPorts) (.inl ⟨1, cw 0, .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := HonestEnvPorts)
    (.inr ⟨.inr (), Function.Embedding.refl _⟩)
  let r ← ProbOracleComp.query (spec := HonestEnvPorts)
    (.inr ⟨.inl (.inl (0, ())), (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2)⟩)
  let u ← ProbOracleComp.query (spec := HonestEnvPorts) (.inl ⟨1, cw 1, .measure⟩)
  pure (agree r (u 0))

/-- The environment running `honestProg`, from `|00⟩`. -/
noncomputable def honestEnv (a : Bool) :
    QGlobalEnvironment 1 Unit Bool Unit Unit (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit)
      (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 2
  init _ _ := basis fun _ => false
  prog _ _ := honestProg a

/-- The closed register: the environment's wires, then the protocol's. -/
abbrev V₃ := Fin 2 ⊕ ((Empty ⊕ Fin 2) ⊕ Empty)

/-- The device of the closed register. -/
abbrev DevPorts₃ := QPorts V₃ (fun _ : Empty => Empty) OracleSpec.empty

/-- The environment's two wires in the joint register. -/
@[expose] def envWires₃ : Fin 2 ↪ V₃ := ⟨fun i => .inl i, fun _ _ h => Sum.inl_injective h⟩

/-- The protocol's two wires in the joint register. -/
@[expose] def partyWires : Fin 2 ↪ V₃ :=
  ⟨fun i => .inr (.inl (.inr i)), fun _ _ h => Sum.inr_injective (Sum.inl_injective
    (Sum.inr_injective h))⟩

@[simp] theorem envWires₃_apply (i : Fin 2) : envWires₃ i = .inl i := rfl

@[simp] theorem partyWires_apply (i : Fin 2) : partyWires i = .inr (.inl (.inr i)) := rfl

/-- The two lookups, as a device program on the closed register. -/
noncomputable def honestDevice (H : Bool → Bool) (a : Bool) : ProbOracleComp DevPorts₃ Bool := do
  let _ ← ProbOracleComp.query (spec := DevPorts₃) (.inl ⟨1, cw (.inl 0), .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := DevPorts₃) (.inl ⟨2, envWires₃, .unitary (oracleGate H)⟩)
  let _ ← ProbOracleComp.query (spec := DevPorts₃)
    (.inl ⟨1, cw (.inr (.inl (.inr 0))), .unitary (setGate a)⟩)
  let _ ← ProbOracleComp.query (spec := DevPorts₃) (.inl ⟨2, partyWires, .unitary (oracleGate H)⟩)
  let v ← ProbOracleComp.query (spec := DevPorts₃)
    (.inl ⟨1, cw (.inr (.inl (.inr 1))), .measure⟩)
  let u ← ProbOracleComp.query (spec := DevPorts₃) (.inl ⟨1, cw (.inl 1), .measure⟩)
  pure (agree (some (v 0)) (u 0))

theorem runWith_honestDevice (H : Bool → Bool) (a : Bool) :
    (ProbOracleComp.runWith (closedHandler V₃) (honestDevice H a)
      (zeroExtend (basis fun _ => false) (Wires.card ((Empty ⊕ Fin 2) ⊕ Empty)))).map Prod.fst =
      PMF.pure true := by
  simp only [honestDevice, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, zeroExtend_basis, zeroIndex_zeros, closed_setGate, closed_read,
    closed_oracle, PMF.pure_bind, cw_apply, envWires₃_apply, partyWires_apply, PMF.pure_map]
  simp [agree]

/-- The world the comparing environment talks to. -/
noncomputable abbrev HonestWorld (a : Bool) (κ : ℕ) :=
  (qgExecMachine roOracle (honestQuerier a) idleGAdv κ ∅).host (Fin 2)

theorem honest_init (a : Bool) (κ : ℕ) :
    (qgExecMachine roOracle (honestQuerier a) idleGAdv κ ∅).init =
      (fun H => (((), ()), H)) <$> ProbComp.uniform (Bool → Bool) := rfl

theorem honest_direct (a : Bool) (κ : ℕ) (H : Bool → Bool) :
    ((HonestWorld a κ).handle (.inr ⟨.inr (), Function.Embedding.refl _⟩)).run (((), ()), H) = (do
      let _ ← ProbOracleComp.query (spec := DevPorts₃)
        (.inl ⟨2, envWires₃, .unitary (oracleGate H)⟩)
      pure ((), (((), ()), H))) := by
  erw [qgExecMachine_host_setup]
  rfl

/-- The honest party's activation: its query of `G` acts on its own wires with the table of the
same live `G` the environment queries. -/
theorem honest_party (a : Bool) (κ : ℕ) (H : Bool → Bool) :
    ((HonestWorld a κ).handle
        (.inr ⟨.inl (.inl (0, ())), (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2)⟩)).run
        (((), ()), H) = (do
      let _ ← ProbOracleComp.query (spec := DevPorts₃)
        (.inl ⟨1, cw (.inr (.inl (.inr 0))), .unitary (setGate a)⟩)
      let _ ← ProbOracleComp.query (spec := DevPorts₃)
        (.inl ⟨2, partyWires, .unitary (oracleGate H)⟩)
      let v ← ProbOracleComp.query (spec := DevPorts₃)
        (.inl ⟨1, cw (.inr (.inl (.inr 1))), .measure⟩)
      pure (some (v 0), (((), ()), H))) := by
  erw [qgExecMachine_host_party_of_notMem _ _ _ _ _ (Finset.notMem_empty 0)]
  rfl

theorem run_honest (a : Bool) (κ : ℕ) (H : Bool → Bool) :
    Prod.fst <$> (HonestWorld a κ).runFrom (honestProg a) (((), ()), H) = honestDevice H a := by
  unfold honestProg
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
  simp only [bind_map_left]
  erw [Machine.runFrom_bind, Machine.runFrom_query, honest_direct]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, honest_party]
  simp only [bind_assoc, pure_bind]
  rfl

/-- **The honest protocol reaches the same oracle.** The environment's direct query and the honest
party's query, through the protocol's port of `G`, read the same entry of the same uniform table:
the party's output always agrees with the environment's reading. -/
theorem honest_shared_agree (a : Bool) (κ : ℕ) (z : List Bool) :
    qgExec roOracle (honestQuerier a) idleGAdv ∅ (honestEnv a) κ z = PMF.pure true := by
  rw [qgExec_of_init_map _ _ _ _ _ _ _ _ _ (honest_init a κ), ProbComp.eval_uniform]
  unfold honestEnv
  have h (H : Bool → Bool) : (ProbOracleComp.runWith (closedHandler V₃)
      (Prod.fst <$> (HonestWorld a κ).runFrom (honestProg a) (((), ()), H))
      (zeroExtend (basis fun _ => false) (Wires.card ((Empty ⊕ Fin 2) ⊕ Empty)))).map Prod.fst =
      PMF.pure true := by
    rw [run_honest, runWith_honestDevice]
  exact (congrArg _ (funext h)).trans (PMF.bind_const _ _)

/-! ### The coin oracle: programming is detected -/

/-- A global oracle holding a uniformly random bit `b`: a call lends one wire and XORs `b` into
it. -/
@[expose]
noncomputable def coinOracle : QGlobalSetup (fun _ (_ : Unit) => Fin 1) (fun _ : Unit => Unit) :=
  fun _ =>
  { State := Bool
    init := ProbComp.uniform Bool
    handle _ := fun b => do
      let _ ← ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl ⟨1, Function.Embedding.inr, .unitary (setGate b)⟩)
      pure ((), b) }

/-- Adversaries against the coin oracle: the environment lends one wire per question. -/
abbrev CoinAdversary := QGlobalExecAdversary 1 Unit Unit Unit Unit Unit Unit
  (fun _ (_ : Unit) => Fin 1) (fun _ : Unit => Unit) (fun _ _ => Empty) (fun _ _ => Empty)
  (fun _ _ => Fin 1)

/-- The ports of an adversary against the coin oracle. -/
abbrev CoinPorts := QPorts (Empty ⊕ Fin 1)
  (Sum.elim (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
    (fun _ : Unit => Fin 1))
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit) ⊕ₒ (fun _ : Unit => Unit))

/-- The dummy-style adversary: it relays the environment's question, with the wire it is lent, to
`G` through its own port of `G`. -/
abbrev relay : CoinAdversary where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => do
        let _ ← ProbOracleComp.query (spec := CoinPorts) (.inr ⟨.inr (), Function.Embedding.inr⟩)
        pure ((), s) }

/-- A programming simulator: it answers the adversary's `G` queries itself, with an independent
uniform bit. -/
noncomputable abbrev programmer : CoinAdversary where
  Reg _ := Empty
  machine _ _ :=
    { State := Bool
      init := ProbComp.uniform Bool
      handle _ := fun c => do
        let _ ← ProbOracleComp.query (spec := CoinPorts)
          (.inl ⟨1, Function.Embedding.inr, .unitary (setGate c)⟩)
        pure ((), c) }

/-- The ports of the comparing environment. -/
abbrev ComparePorts := QPorts (Fin 2)
  (Sum.elim (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Fin 1))
    (fun _ : Unit => Fin 1))
  (execSpec 1 Unit Unit Unit Unit ⊕ₒ (fun _ : Unit => Unit))

/-- Query `G` directly on the first wire, ask the adversary to query `G` on the second wire,
measure both, and report whether they agree. -/
def compareProg : ProbOracleComp ComparePorts Bool := do
  let _ ← ProbOracleComp.query (spec := ComparePorts) (.inr ⟨.inr (), cw 0⟩)
  let _ ← ProbOracleComp.query (spec := ComparePorts) (.inr ⟨.inl (.inr ()), cw 1⟩)
  let u ← ProbOracleComp.query (spec := ComparePorts) (.inl ⟨1, cw 0, .measure⟩)
  let v ← ProbOracleComp.query (spec := ComparePorts) (.inl ⟨1, cw 1, .measure⟩)
  pure (u 0 == v 0)

/-- The comparing environment: two wires in `|00⟩`, running `compareProg`. -/
noncomputable def compareEnv : QGlobalEnvironment 1 Unit Unit Unit Unit
    (fun _ (_ : Unit) => Fin 1) (fun _ : Unit => Unit) (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Fin 2
  init _ _ := basis fun _ => false
  prog _ _ := compareProg

/-- The device of the closed register of the coin worlds. -/
abbrev CoinDevice := QPorts (Fin 2 ⊕ ((Empty ⊕ Empty) ⊕ Empty)) (fun _ : Empty => Empty)
  OracleSpec.empty

/-- The two positions of the environment's wires are distinct. -/
theorem coin_pos_ne : Wires.equiv (W := Fin 2 ⊕ ((Empty ⊕ Empty) ⊕ Empty)) (.inl 1) ≠
    Wires.equiv (.inl 0) := by
  simp

/-- The world with the relaying adversary. -/
noncomputable abbrev RelayWorld (κ : ℕ) := (qgExecMachine coinOracle idle relay κ ∅).host (Fin 2)

theorem relay_init (κ : ℕ) :
    (qgExecMachine coinOracle idle relay κ ∅).init =
      (fun b => (((), ()), b)) <$> ProbComp.uniform Bool := rfl

theorem relay_direct (κ : ℕ) (b : Bool) :
    ((RelayWorld κ).handle (.inr ⟨.inr (), cw 0⟩)).run (((), ()), b) = (do
      let _ ← ProbOracleComp.query (spec := CoinDevice)
        (.inl ⟨1, cw (.inl 0), .unitary (setGate b)⟩)
      pure ((), (((), ()), b))) := by
  erw [qgExecMachine_host_setup]
  rfl

theorem relay_adv (κ : ℕ) (b : Bool) :
    ((RelayWorld κ).handle (.inr ⟨.inl (.inr ()), cw 1⟩)).run (((), ()), b) = (do
      let _ ← ProbOracleComp.query (spec := CoinDevice)
        (.inl ⟨1, cw (.inl 1), .unitary (setGate b)⟩)
      pure ((), (((), ()), b))) := by
  erw [qgExecMachine_host_adv]
  rfl

theorem run_relay (κ : ℕ) (b : Bool) :
    Prod.fst <$> (RelayWorld κ).runFrom compareProg (((), ()), b) =
      flipsOn (.inl 0) (.inl 1) b b := by
  unfold compareProg
  erw [Machine.runFrom_bind, Machine.runFrom_query, relay_direct]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, relay_adv]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
  simp only [bind_map_left]
  rfl

/-- With the relaying adversary, both readings are the bit of `G`: they always agree. -/
theorem relay_law (κ : ℕ) (z : List Bool) :
    qgExec coinOracle idle relay ∅ compareEnv κ z = PMF.pure true := by
  rw [qgExec_of_init_map _ _ _ _ _ _ _ _ _ (relay_init κ), ProbComp.eval_uniform]
  unfold compareEnv
  have h (b : Bool) : (ProbOracleComp.runWith (closedHandler (Fin 2 ⊕ ((Empty ⊕ Empty) ⊕ Empty)))
      (Prod.fst <$> (RelayWorld κ).runFrom compareProg (((), ()), b))
      (zeroExtend (basis fun _ => false) (Wires.card ((Empty ⊕ Empty) ⊕ Empty)))).map Prod.fst =
      PMF.pure true := by
    rw [run_relay, runWith_flipsOn _ _ coin_pos_ne, beq_self_eq_true]
  exact (congrArg _ (funext h)).trans (PMF.bind_const _ _)

/-- The world with the programming simulator. -/
noncomputable abbrev ProgWorld (κ : ℕ) :=
  (qgExecMachine coinOracle idle programmer κ ∅).host (Fin 2)

theorem programmer_init (κ : ℕ) :
    (qgExecMachine coinOracle idle programmer κ ∅).init =
      (fun p : Bool × Bool => ((p.2, ()), p.1)) <$> (do
        let b ← ProbComp.uniform Bool
        let c ← ProbComp.uniform Bool
        pure (b, c)) := rfl

theorem programmer_direct (κ : ℕ) (b c : Bool) :
    ((ProgWorld κ).handle (.inr ⟨.inr (), cw 0⟩)).run ((c, ()), b) = (do
      let _ ← ProbOracleComp.query (spec := CoinDevice)
        (.inl ⟨1, cw (.inl 0), .unitary (setGate b)⟩)
      pure ((), ((c, ()), b))) := by
  erw [qgExecMachine_host_setup]
  rfl

theorem programmer_adv (κ : ℕ) (b c : Bool) :
    ((ProgWorld κ).handle (.inr ⟨.inl (.inr ()), cw 1⟩)).run ((c, ()), b) = (do
      let _ ← ProbOracleComp.query (spec := CoinDevice)
        (.inl ⟨1, cw (.inl 1), .unitary (setGate c)⟩)
      pure ((), ((c, ()), b))) := by
  erw [qgExecMachine_host_adv]
  rfl

theorem run_programmer (κ : ℕ) (b c : Bool) :
    Prod.fst <$> (ProgWorld κ).runFrom compareProg ((c, ()), b) =
      flipsOn (.inl 0) (.inl 1) b c := by
  unfold compareProg
  erw [Machine.runFrom_bind, Machine.runFrom_query, programmer_direct]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, programmer_adv]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
  simp only [bind_map_left]
  rfl

/-- With the programming simulator, the readings are `G`'s bit and the simulator's own bit: they
agree with probability `1/2`. -/
theorem programmer_law (κ : ℕ) (z : List Bool) :
    qgExec coinOracle idle programmer ∅ compareEnv κ z =
      (Probability.PMF.uniformOfFintype Bool).bind fun b =>
        (Probability.PMF.uniformOfFintype Bool).bind fun c => PMF.pure (b == c) := by
  rw [qgExec_of_init_map _ _ _ _ _ _ _ _ _ (programmer_init κ)]
  unfold compareEnv
  have h (p : Bool × Bool) :
      (ProbOracleComp.runWith (closedHandler (Fin 2 ⊕ ((Empty ⊕ Empty) ⊕ Empty)))
        (Prod.fst <$> (ProgWorld κ).runFrom compareProg ((p.2, ()), p.1))
        (zeroExtend (basis fun _ => false) (Wires.card ((Empty ⊕ Empty) ⊕ Empty)))).map
          Prod.fst = PMF.pure (p.1 == p.2) := by
    rw [run_programmer, runWith_flipsOn _ _ coin_pos_ne]
  refine (congrArg _ (funext h)).trans ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

/-- **Programming is detected.** Against the global coin oracle, the environment that compares the
adversary's answer with its own direct query to `G` tells the relaying adversary apart from the
programming simulator with advantage exactly `1/2`. -/
theorem programming_detected (κ : ℕ) (z : List Bool) :
    qgAdvantage coinOracle idle idle relay programmer ∅ compareEnv κ z = 1 / 2 := by
  rw [qgAdvantage, relay_law, programmer_law, Crypto.Game.advantage_pure_true_left,
    Crypto.Game.failProbability, uniform_beq_false, ← ENNReal.coe_inj,
    ENNReal.coe_toNNReal (by norm_num)]
  norm_num

/-! ### The local counterpart: programming is undetectable -/

/-- The same coin as part of the protocol: a uniformly random bit `b`; a call of the network port
lends one wire and XORs `b` into it. -/
@[expose]
noncomputable def localCoin : QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Empty)
    (fun _ _ => Fin 1) := fun _ _ =>
  { State := Bool
    init := ProbComp.uniform Bool
    handle
      | .inl _ => fun b => pure (none, b)
      | .inr _ => fun b => do
          let _ ← ProbOracleComp.query
            (spec := QPorts (Empty ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
            (.inl ⟨1, Function.Embedding.inr, .unitary (setGate b)⟩)
          pure ((), b) }

/-- Adversaries against the local coin: the environment lends one wire per question. -/
abbrev LocalAdversary := QExecAdversary 1 Unit Unit Unit Unit Unit Unit (fun _ _ => Empty)
  (fun _ _ => Fin 1) (fun _ _ => Fin 1)

/-- The ports of an adversary against the local coin. -/
abbrev LocalPorts := QPorts (Empty ⊕ Fin 1)
  (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Fin 1))
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit))

/-- The dummy-style adversary: it relays the environment's question, with the wire it is lent, to
the protocol's network port. -/
abbrev localRelay : LocalAdversary where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => do
        let _ ← ProbOracleComp.query (spec := LocalPorts) (.inr ⟨.inr (), Function.Embedding.inr⟩)
        pure ((), s) }

/-- The same programming simulator: it answers with an independent uniform bit. -/
noncomputable abbrev localProgrammer : LocalAdversary where
  Reg _ := Empty
  machine _ _ :=
    { State := Bool
      init := ProbComp.uniform Bool
      handle _ := fun c => do
        let _ ← ProbOracleComp.query (spec := LocalPorts)
          (.inl ⟨1, Function.Embedding.inr, .unitary (setGate c)⟩)
        pure ((), c) }

/-- The local world with the relaying adversary, below an environment with wires `WZ`. -/
noncomputable abbrev LocalRelayWorld (WZ : Type) (κ : ℕ) :=
  (qExecMachine localCoin localRelay κ ∅).host WZ

theorem localRelay_init (κ : ℕ) :
    (qExecMachine localCoin localRelay κ ∅).init = (fun b => ((), b)) <$> ProbComp.uniform Bool :=
  rfl

/-- The relaying adversary's activation, with the protocol's coin `c`: the coin is XOR-ed into the
lent wire. -/
theorem localRelay_adv {WZ : Type} (κ : ℕ) (c : Bool) (e : Fin 1 ↪ WZ) :
    ((LocalRelayWorld WZ κ).handle (.inr ⟨.inr (), e⟩)).run ((), c) = (do
      let _ ← ProbOracleComp.query
        (spec := QPorts (WZ ⊕ (Empty ⊕ Empty)) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl ⟨1, e.trans Function.Embedding.inl, .unitary (setGate c)⟩)
      pure ((), ((), c))) := by
  erw [qExecMachine_host_adv]
  rfl

/-- The local world with the programming simulator, below an environment with wires `WZ`. -/
noncomputable abbrev LocalProgWorld (WZ : Type) (κ : ℕ) :=
  (qExecMachine localCoin localProgrammer κ ∅).host WZ

theorem localProgrammer_init (κ : ℕ) :
    (qExecMachine localCoin localProgrammer κ ∅).init =
      (fun p : Bool × Bool => (p.2, p.1)) <$> (do
        let b ← ProbComp.uniform Bool
        let c ← ProbComp.uniform Bool
        pure (b, c)) := rfl

/-- The programming simulator's activation, with its bit `c`: the bit is XOR-ed into the lent
wire. -/
theorem localProgrammer_adv {WZ : Type} (κ : ℕ) (b c : Bool) (e : Fin 1 ↪ WZ) :
    ((LocalProgWorld WZ κ).handle (.inr ⟨.inr (), e⟩)).run (c, b) = (do
      let _ ← ProbOracleComp.query
        (spec := QPorts (WZ ⊕ (Empty ⊕ Empty)) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl ⟨1, e.trans Function.Embedding.inl, .unitary (setGate c)⟩)
      pure ((), (c, b))) := by
  erw [qExecMachine_host_adv]
  rfl

/-- **The two local worlds intertwine**: the simulator's world with its bit `c` and the protocol's
coin `b` answers every call of the environment as the relaying adversary's world with the coin
`c`. -/
theorem local_intertwine {WZ : Type} (κ : ℕ)
    (q : QOp WZ ⊕ (Σ g : (Fin 1 × Unit) ⊕ Unit,
      Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Fin 1) g ↪ WZ))
    (s : Bool × Bool) :
    ((LocalRelayWorld WZ κ).handle q).run (((), s.1) : Unit × Bool) =
      Prod.map _root_.id (fun s : Bool × Bool => (((), s.1) : Unit × Bool)) <$>
        ((LocalProgWorld WZ κ).handle q).run s := by
  obtain ⟨c, b⟩ := s
  rcases q with op | ⟨⟨i, x⟩ | u, e⟩
  · erw [QMachine.host_handle_inl, QMachine.host_handle_inl, Functor.map_map]
    rfl
  · erw [qExecMachine_host_party_of_notMem _ _ _ _ (Finset.notMem_empty i),
      qExecMachine_host_party_of_notMem _ _ _ _ (Finset.notMem_empty i)]
    rfl
  · cases u
    erw [localRelay_adv, localProgrammer_adv, map_bind]
    rfl

/-- **Locally, programming is undetected.** When the coin is part of the protocol and reached only
through the network port, no environment tells the relaying adversary from the programming
simulator. -/
theorem local_programming_undetected
    (Z : QEnvironment 1 Unit Unit Unit Unit (fun _ _ => Empty) (fun _ _ => Fin 1)) (κ : ℕ)
    (z : List Bool) :
    qAdvantage localCoin localCoin localRelay localProgrammer ∅ Z κ z = 0 := by
  have hrun : ∀ c b : Bool,
      Prod.fst <$> ((qExecMachine localCoin localProgrammer κ ∅).host (Z.Reg κ)).runFrom (Z κ z)
        ((c, b) : Bool × Bool) =
      Prod.fst <$> ((qExecMachine localCoin localRelay κ ∅).host (Z.Reg κ)).runFrom (Z κ z)
        (((), c) : Unit × Bool) := fun c b => by
    rw [Machine.runFrom_map_state (LocalRelayWorld (Z.Reg κ) κ) (LocalProgWorld (Z.Reg κ) κ)
      (fun s : Bool × Bool => (((), s.1) : Unit × Bool)) (local_intertwine κ) (Z κ z) (c, b),
      Functor.map_map]
    rfl
  have hexec : qExec localCoin localRelay ∅ Z κ z = qExec localCoin localProgrammer ∅ Z κ z := by
    rw [qExec_of_init_map _ _ _ _ _ _ _ _ (localRelay_init κ),
      qExec_of_init_map _ _ _ _ _ _ _ _ (localProgrammer_init κ)]
    simp only [hrun, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_const]
  rw [qAdvantage, hexec]
  exact Crypto.Game.advantage_self _

/-! ### An environment can distinguish two ideal protocols even with a shared oracle -/

/-- An ideal functionality with a constant honest reply. -/
abbrev answer (b : Bool) : QIdealFunctionality 1 Unit Bool Unit Unit
    (fun _ _ => Empty) (fun _ _ => Empty) where
  State := Unit
  init _ _ := pure ()
  onInput _ _ _ s := pure (some b, s)
  onBackdoor _ _ s := pure ((), s)

private abbrev noCalls : QGlobalExecAdversary 1 Unit Bool Unit Unit Empty Unit
    (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit)
    (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  machine _ _ := { State := Unit, init := pure (), handle := fun q => q.elim }

private noncomputable abbrev readParty : QGlobalEnvironment 1 Unit Bool Empty Unit
    (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog _ _ := (fun r : Option Bool => r.getD false) <$>
    ProbOracleComp.query (spec := QPorts Empty
      (Sum.elim (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Empty => Empty))
        (fun _ : Unit => Fin 2)) (execSpec 1 Unit Bool Empty Unit ⊕ₒ fun _ : Unit => Unit))
      (.inr ⟨.inl (.inl (0, ())), Function.Embedding.refl Empty⟩)

private theorem readParty_law (b : Bool)
    (A : QGlobalExecAdversary 1 Unit Bool Unit Unit Empty Unit
      (fun _ (_ : Unit) => Fin 2) (fun _ : Unit => Unit)
      (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty)) :
    qgExec roOracle (answer b).toQGlobalProtocol A ∅ readParty 0 [] = PMF.pure b := by
  rw [qgExec_eq_bind]
  calc
    _ = PMF.bind _ (fun _ => PMF.pure b) := by
      congr 1 with s : 1
      dsimp only [readParty]
      rw [Machine.runFrom_map, Machine.runFrom_query]
      rcases s with ⟨⟨sA, sP⟩, sG⟩
      rw [qgExecMachine_host_party_of_notMem roOracle (answer b).toQGlobalProtocol A 0 ∅
        (i := 0) (by simp) () (Function.Embedding.refl Empty) sA sP sG]
      simp only [QIdealFunctionality.toQGlobalProtocol, answer, StateT.run]
      change (ProbOracleComp.runWith _ (pure b) _).map Prod.fst = PMF.pure b
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
    _ = PMF.pure b := PMF.bind_const _ _

open scoped NNReal in
/-- Every simulator leaves the honest party's answer unchanged. The environment distinguishes
with advantage one, even though the simulator has access to the same global oracle. -/
theorem not_globalRealizes_bit (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ε 0 1 0 < 1) :
    ¬ QGRealizesWithin roOracle (answer true).toQGlobalProtocol (answer false) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h Empty Unit (fun _ _ => Empty) noCalls 0
    (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ _, fun q => q.elim⟩)
  have hZ : readParty.PolyBounded 1 := fun _ _ => by
    rw [Polynomial.eval_one]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hbit := hadv ∅ readParty 1 hZ 0 []
  rw [qgAdvantage, readParty_law, readParty_law] at hbit
  apply hε.not_ge
  simpa [Crypto.Game.succProbability, PMF.pure_apply] using hbit

end CslibFrontierTests.Crypto.UCQuantumGlobalOracle
