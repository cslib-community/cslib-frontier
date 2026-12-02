/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

/-!
# A global quantum oracle

Global setups whose port lends wires, in the execution `qgexec` of
`CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup`. Both are defined here and not exported.

**One oracle for everyone.** `roOracle` holds a uniform table `H : Bool → Bool`; a call lends two
wires and applies `|x, y⟩ ↦ |x, y ⊕ H x⟩` to them. The environment prepares `|a, 0⟩` on its own
wires and queries `G` directly; the adversary (`querier`) does the same on its own wires. Both read
`H a` (`shared_oracle_law`), so the two answers always agree (`shared_oracle_agree`).

**Programming is detected.** `coinOracle` holds a uniform bit `b`; a call lends one wire and XORs
`b` into it. The dummy-style adversary `relay` forwards the environment's question, with the wire
it is lent, to `G` through its own port. The simulator `programmer` answers that question itself
with an independent uniform bit. The environment `compareEnv` queries `G` directly on one wire,
asks the adversary on another, and compares the two readings: it always sees agreement with
`relay` (`relay_law`) and agreement with probability `1/2` with `programmer` (`programmer_law`), so
its advantage is exactly `1/2` (`programming_detected`). This is what separates the global notion
`QGEmulatesWithin` from the local `QEmulatesWithin`.

**The local counterpart.** When the same coin is part of the protocol (`localCoin`), reached only
through the network port, the environment can query it only through the adversary. The comparison
of two such queries cannot tell `localRelay` from the same programming simulator
(`local_programming_undetected`): the advantage is `0`.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumGlobalOracle

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### Device helpers -/

/-- A wire at a fixed position. -/
def cw {V : Type} (v : V) : Fin 1 ↪ V := ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩

@[simp] theorem cw_apply {V : Type} (v : V) (i : Fin 1) : cw v i = v := rfl

/-- Flip a bit when `a` is set. -/
def flipIf (a : Bool) (x : Fin 1 → Bool) : Fin 1 → Bool := fun _ => x 0 ^^ a

theorem flipIf_involutive (a : Bool) : Function.Involutive (flipIf a) := fun x => by
  funext i
  fin_cases i
  simp [flipIf]

/-- XOR `a` into one wire. -/
noncomputable def setGate (a : Bool) : Gate 1 :=
  Gate.ofInvolutive (flipIf a) (flipIf_involutive a)

/-- XOR-ing `a` into the wire `w 0` of a basis state. -/
theorem evolve_setGate {N : ℕ} (w : Fin 1 ↪ Fin N) (x : Fin N → Bool) (a : Bool) :
    (basis x).evolve (place w (setGate a)) = basis (Function.update x (w 0) (x (w 0) ^^ a)) := by
  apply evolve_basis_ofPerm
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [flipIf]
  · intro j hj
    have : j ≠ w 0 := fun h => hj ⟨0, h.symm⟩
    simp [Function.update_of_ne this]

/-- The oracle permutation `|x, y⟩ ↦ |x, y ⊕ H x⟩` on two bits. -/
def xorBits (H : Bool → Bool) (x : Fin 2 → Bool) : Fin 2 → Bool := ![x 0, x 1 ^^ H (x 0)]

theorem xorBits_involutive (H : Bool → Bool) : Function.Involutive (xorBits H) := fun x => by
  funext i
  fin_cases i <;> simp [xorBits]

/-- The oracle unitary of the table `H`. -/
noncomputable def oracleGate (H : Bool → Bool) : Gate 2 :=
  Gate.ofInvolutive (xorBits H) (xorBits_involutive H)

/-- The oracle unitary on two wires of a basis state XORs `H` of the first into the second. -/
theorem evolve_oracleGate {N : ℕ} (w : Fin 2 ↪ Fin N) (x : Fin N → Bool) (H : Bool → Bool) :
    (basis x).evolve (place w (oracleGate H)) =
      basis (Function.update x (w 1) (x (w 1) ^^ H (x (w 0)))) := by
  apply evolve_basis_ofPerm
  · intro i
    fin_cases i <;> simp [xorBits]
  · intro j hj
    have : j ≠ w 1 := fun h => hj ⟨1, h.symm⟩
    simp [Function.update_of_ne this]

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
def envWires : Fin 2 ↪ V₂ := ⟨fun i => .inl i, fun _ _ h => Sum.inl_injective h⟩

/-- The adversary's two wires in the joint register. -/
def advWires : Fin 2 ↪ V₂ :=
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
    qgexec roOracle idle querier ∅ (lookupEnv a f) κ z =
      (Probability.PMF.uniformOfFintype (Bool → Bool)).map fun H => f (H a) (H a) := by
  rw [qgexec_of_init_map _ _ _ _ _ _ _ _ _ (ro_init κ), ProbComp.eval_uniform]
  unfold lookupEnv
  have h (H : Bool → Bool) : (ProbOracleComp.runWith (closedHandler V₂)
      (Prod.fst <$> (RoWorld κ).runFrom (lookupProg a f) (((), ()), H))
      (zeroExtend (basis fun _ => false) (Wires.card ((Fin 2 ⊕ Empty) ⊕ Empty)))).map Prod.fst =
      PMF.pure (f (H a) (H a)) := by
    rw [run_lookup, runWith_lookupDevice]
  exact (congrArg _ (funext h)).trans (PMF.bind_pure_comp _ _)

/-- The two answers always agree. -/
theorem shared_oracle_agree (κ : ℕ) (z : List Bool) (a : Bool) :
    qgexec roOracle idle querier ∅ (lookupEnv a (· == ·)) κ z = PMF.pure true := by
  rw [shared_oracle_law]
  simp only [beq_self_eq_true]
  exact PMF.map_const _ _

/-! ### The coin oracle: programming is detected -/

/-- A global oracle holding a uniformly random bit `b`: a call lends one wire and XORs `b` into
it. -/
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
    qgexec coinOracle idle relay ∅ compareEnv κ z = PMF.pure true := by
  rw [qgexec_of_init_map _ _ _ _ _ _ _ _ _ (relay_init κ), ProbComp.eval_uniform]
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
    qgexec coinOracle idle programmer ∅ compareEnv κ z =
      (Probability.PMF.uniformOfFintype Bool).bind fun b =>
        (Probability.PMF.uniformOfFintype Bool).bind fun c => PMF.pure (b == c) := by
  rw [qgexec_of_init_map _ _ _ _ _ _ _ _ _ (programmer_init κ)]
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
    qgadvantage coinOracle idle idle relay programmer ∅ compareEnv κ z = 1 / 2 := by
  rw [qgadvantage, relay_law, programmer_law, Crypto.Game.advantage_pure_true_left,
    Crypto.Game.failProbability, uniform_beq_false, ← ENNReal.coe_inj,
    ENNReal.coe_toNNReal (by norm_num)]
  norm_num

/-! ### The local counterpart: programming is undetectable -/

/-- The same coin as part of the protocol: a uniformly random bit `b`; a call of the network port
lends one wire and XORs `b` into it. -/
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

/-- The ports of the local environment. -/
abbrev LocalEnvPorts := QPorts (Fin 2)
  (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Fin 1))
  (execSpec 1 Unit Unit Unit Unit)

/-- The local comparison: the environment cannot query the coin itself, so it asks the adversary
on both wires, measures both, and reports whether they agree. -/
def twiceProg : ProbOracleComp LocalEnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := LocalEnvPorts) (.inr ⟨.inr (), cw 0⟩)
  let _ ← ProbOracleComp.query (spec := LocalEnvPorts) (.inr ⟨.inr (), cw 1⟩)
  let u ← ProbOracleComp.query (spec := LocalEnvPorts) (.inl ⟨1, cw 0, .measure⟩)
  let v ← ProbOracleComp.query (spec := LocalEnvPorts) (.inl ⟨1, cw 1, .measure⟩)
  pure (u 0 == v 0)

/-- The local comparing environment: two wires in `|00⟩`, running `twiceProg`. -/
noncomputable def twiceEnv : QEnvironment 1 Unit Unit Unit Unit (fun _ _ => Empty)
    (fun _ _ => Fin 1) where
  Reg _ := Fin 2
  init _ _ := basis fun _ => false
  prog _ _ := twiceProg

/-- The device of the closed register of the local worlds. -/
abbrev LocalDevice := QPorts (Fin 2 ⊕ (Empty ⊕ Empty)) (fun _ : Empty => Empty) OracleSpec.empty

/-- The two positions of the environment's wires are distinct. -/
theorem local_pos_ne : Wires.equiv (W := Fin 2 ⊕ (Empty ⊕ Empty)) (.inl 1) ≠
    Wires.equiv (.inl 0) := by
  simp

/-- The local world with the relaying adversary. -/
noncomputable abbrev LocalRelayWorld (κ : ℕ) :=
  (qexecMachine localCoin localRelay κ ∅).host (Fin 2)

theorem localRelay_init (κ : ℕ) :
    (qexecMachine localCoin localRelay κ ∅).init = (fun b => ((), b)) <$> ProbComp.uniform Bool :=
  rfl

theorem localRelay_adv (κ : ℕ) (b : Bool) (v : Fin 2) :
    ((LocalRelayWorld κ).handle (.inr ⟨.inr (), cw v⟩)).run ((), b) = (do
      let _ ← ProbOracleComp.query (spec := LocalDevice)
        (.inl ⟨1, cw (.inl v), .unitary (setGate b)⟩)
      pure ((), ((), b))) := by
  erw [qexecMachine_host_adv]
  rfl

theorem run_localRelay (κ : ℕ) (b : Bool) :
    Prod.fst <$> (LocalRelayWorld κ).runFrom twiceProg ((), b) =
      flipsOn (.inl 0) (.inl 1) b b := by
  unfold twiceProg
  erw [Machine.runFrom_bind, Machine.runFrom_query, localRelay_adv]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, localRelay_adv]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
  simp only [bind_map_left]
  rfl

/-- The local world with the programming simulator. -/
noncomputable abbrev LocalProgWorld (κ : ℕ) :=
  (qexecMachine localCoin localProgrammer κ ∅).host (Fin 2)

theorem localProgrammer_init (κ : ℕ) :
    (qexecMachine localCoin localProgrammer κ ∅).init =
      (fun p : Bool × Bool => (p.2, p.1)) <$> (do
        let b ← ProbComp.uniform Bool
        let c ← ProbComp.uniform Bool
        pure (b, c)) := rfl

theorem localProgrammer_adv (κ : ℕ) (b c : Bool) (v : Fin 2) :
    ((LocalProgWorld κ).handle (.inr ⟨.inr (), cw v⟩)).run (c, b) = (do
      let _ ← ProbOracleComp.query (spec := LocalDevice)
        (.inl ⟨1, cw (.inl v), .unitary (setGate c)⟩)
      pure ((), (c, b))) := by
  erw [qexecMachine_host_adv]
  rfl

theorem run_localProgrammer (κ : ℕ) (b c : Bool) :
    Prod.fst <$> (LocalProgWorld κ).runFrom twiceProg (c, b) =
      flipsOn (.inl 0) (.inl 1) c c := by
  unfold twiceProg
  erw [Machine.runFrom_bind, Machine.runFrom_query, localProgrammer_adv]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, localProgrammer_adv]
  simp only [bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
  simp only [bind_map_left]
  rfl

/-- Locally, both readings come from the same bit, whichever adversary answers. -/
theorem localRelay_law (κ : ℕ) (z : List Bool) :
    qexec localCoin localRelay ∅ twiceEnv κ z = PMF.pure true := by
  rw [qexec_of_init_map _ _ _ _ _ _ _ _ (localRelay_init κ), ProbComp.eval_uniform]
  unfold twiceEnv
  have h (b : Bool) : (ProbOracleComp.runWith (closedHandler (Fin 2 ⊕ (Empty ⊕ Empty)))
      (Prod.fst <$> (LocalRelayWorld κ).runFrom twiceProg ((), b))
      (zeroExtend (basis fun _ => false) (Wires.card (Empty ⊕ Empty)))).map Prod.fst =
      PMF.pure true := by
    rw [run_localRelay, runWith_flipsOn _ _ local_pos_ne, beq_self_eq_true]
  exact (congrArg _ (funext h)).trans (PMF.bind_const _ _)

theorem localProgrammer_law (κ : ℕ) (z : List Bool) :
    qexec localCoin localProgrammer ∅ twiceEnv κ z = PMF.pure true := by
  rw [qexec_of_init_map _ _ _ _ _ _ _ _ (localProgrammer_init κ)]
  unfold twiceEnv
  have h (p : Bool × Bool) : (ProbOracleComp.runWith (closedHandler (Fin 2 ⊕ (Empty ⊕ Empty)))
      (Prod.fst <$> (LocalProgWorld κ).runFrom twiceProg (p.2, p.1))
      (zeroExtend (basis fun _ => false) (Wires.card (Empty ⊕ Empty)))).map Prod.fst =
      PMF.pure true := by
    rw [run_localProgrammer, runWith_flipsOn _ _ local_pos_ne, beq_self_eq_true]
  exact (congrArg _ (funext h)).trans (PMF.bind_const _ _)

/-- **Locally, the same programming is undetected.** When the coin is part of the protocol and
reached through the network port, the environment comparing two answers cannot tell the relaying
adversary from the programming simulator. -/
theorem local_programming_undetected (κ : ℕ) (z : List Bool) :
    qadvantage localCoin localCoin localRelay localProgrammer ∅ twiceEnv κ z = 0 := by
  rw [qadvantage, localRelay_law, localProgrammer_law]
  exact Crypto.Game.advantage_self _

end CslibFrontierTests.Crypto.UCQuantumGlobalOracle
