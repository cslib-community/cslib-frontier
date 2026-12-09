/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontierTests.Crypto.UCQuantumCommon
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# A superposition query: Deutsch's algorithm through the network port

The protocol `oracleProtocol f` holds a local oracle `f : Bool → Bool`: its network port lends two
wires and applies the oracle unitary `|x, y⟩ ↦ |x, y ⊕ f x⟩` to them. The adversary `deutschAdv`
has two wires, starting in `|00⟩`. In one activation it flips its second wire, applies a Hadamard
to both wires, which prepares `|+⟩|−⟩`, makes one call of the network port lending both wires,
applies a Hadamard to both wires again and reads its first wire. The oracle acts on a superposition
of both inputs, so the phase kickback leaves the first wire in `|f 0 ⊕ f 1⟩`, and the second, after
its Hadamard, in `|1⟩`.

* `deutsch_law`: for every `f`, the adversary's readout, reported by the environment, is
  `f false ^^ f true` with probability one. One classical query cannot determine `f 0 ⊕ f 1`, so
  this law needs the oracle to act on the superposition the adversary lends.

The adversary's two Hadamards are one device operation each (`hadamard2`). The final Hadamard on the
second wire is not needed for the readout; it returns that wire to a basis state, so the whole
computation is a basis state up to the global phase `(-1)^(f 0)` (`evolve_basis_of_col`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumDeutsch

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CslibFrontierTests.Crypto.UCQuantumCommon
open Matrix
open scoped Kronecker

/-! ### Two Hadamards, and a gate acting on one basis state -/

/-- The Hadamard gate on both of two wires, `H ⊗ H`. -/
noncomputable def hadamard2 : Gate 2 :=
  ⟨(Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix).submatrix (piFinTwoEquiv fun _ => Bool)
      (piFinTwoEquiv fun _ => Bool),
    submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary Gate.hadamardMatrix_mem_unitaryGroup
        Gate.hadamardMatrix_mem_unitaryGroup)⟩

/-- The entries of `H ⊗ H`: `(-1)^(u · z) / 2`. -/
theorem hadamard2_apply (u z : Fin 2 → Bool) :
    (hadamard2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) u z =
      (if (u 0 && z 0) ^^ (u 1 && z 1) then -1 else 1) / 2 := by
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsgn : ∀ a b : Bool, ((if a ^^ b then -1 else 1 : ℂ)) =
      (if a then -1 else 1) * (if b then -1 else 1) := fun a b => by
    cases a <;> cases b <;> norm_num
  change Gate.hadamardMatrix (u 0) (z 0) * Gate.hadamardMatrix (u 1) (z 1) = _
  rw [hsgn]
  simp only [Gate.hadamardMatrix]
  linear_combination ((if u 0 && z 0 then -1 else 1 : ℂ) * (if u 1 && z 1 then -1 else 1)) * h

/-- The oracle unitary is the permutation matrix of `xorBits`. -/
theorem oracleGate_apply (f : Bool → Bool) (z z' : Fin 2 → Bool) :
    (oracleGate f : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z z' =
      if z = xorBits f z' then 1 else 0 := by
  simp only [oracleGate, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.coe_toPerm]
  exact if_congr Iff.rfl rfl rfl

/-- A sum over two bits. -/
theorem sum_bits (g : (Fin 2 → Bool) → ℂ) :
    ∑ x, g x = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  have e : ∀ a b : Bool, (piFinTwoEquiv fun _ => Bool).symm (a, b) = ![a, b] := fun a b => by
    funext i
    fin_cases i <;> rfl
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e]
  ring

/-- **Deutsch's circuit, as a matrix.** `(H ⊗ H) U_f (H ⊗ H)` sends `|0 1⟩` to
`(-1)^(f 0) |f 0 ⊕ f 1, 1⟩`. -/
theorem deutsch_col (f : Bool → Bool) (u : Fin 2 → Bool) :
    ((hadamard2 * oracleGate f * hadamard2 : Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) u
        ![false, true] =
      if u = ![f false ^^ f true, true] then (if f false then -1 else 1) else 0 := by
  obtain ⟨p, q, rfl⟩ : ∃ p q : Bool, u = ![p, q] := ⟨u 0, u 1, by funext i; fin_cases i <;> rfl⟩
  simp only [Submonoid.coe_mul, Matrix.mul_apply, oracleGate_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_bits]
  simp only [hadamard2_apply, xorBits, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases h0 : f false <;> cases h1 : f true <;> cases p <;> cases q <;> norm_num

/-- **A gate acting on one basis state by a phase**: if the column of `G` at the bits `x ∘ w` is
`c` times the basis vector `v`, with `‖c‖ = 1`, then `G` on the wires `w` sends the basis state `x`
to the basis state that is `v` on `w` and agrees with `x` elsewhere. -/
theorem evolve_basis_of_col {N k : ℕ} (w : Fin k ↪ Fin N) (G : Gate k) (x : Fin N → Bool)
    (v : Fin k → Bool) (c : ℂ) (hc : ‖c‖ = 1)
    (hG : ∀ u, (G : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) u (x ∘ w) = if u = v then c else 0) :
    (basis x).evolve (place w G) = basis ((splitEquiv w).symm (v, (splitEquiv w x).2)) := by
  set y := (splitEquiv w).symm (v, (splitEquiv w x).2) with hy
  have key : ∀ y' : Fin N → Bool,
      y' = y ↔ (∀ j, (¬∃ i, w i = j) → y' j = x j) ∧ y' ∘ w = v := fun y' => by
    rw [hy, Equiv.eq_symm_apply, Prod.ext_iff, splitEquiv_apply_fst, splitEquiv_apply_snd,
      splitEquiv_apply_snd, funext_iff (f := fun j : {j // ¬∃ i, w i = j} => y' j)]
    simp only [Subtype.forall]
    exact and_comm
  have hket : (place w G : Matrix _ _ ℂ).toEuclideanLin (ket x) = c • ket y := by
    ext y'
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul]
    rw [place_apply, hG, if_congr (key y') rfl rfl]
    by_cases h₂ : y' ∘ w = v <;> simp [h₂]
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    simp only [basis]
    rw [← prodState_ket x (), densityConj_kronecker_pureState, hket, prodState_smul_left,
      pureState_smul_of_norm_eq_one c hc, prodState_ket]
  · rfl

/-! ### The scenario -/

/-- A local oracle: one party that answers every input, and a network port that lends two wires and
applies the oracle unitary of `f` to them. Its register is empty. -/
noncomputable abbrev oracleProtocol (f : Bool → Bool) :
    QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Empty) (fun _ _ => Fin 2) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => fun s => pure (some (), s)
        | .inr () => fun s => do
            let _ ← ProbOracleComp.query
              (spec := QPorts (Empty ⊕ Fin 2) (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl ⟨2, Function.Embedding.inr, .unitary (oracleGate f)⟩)
            pure ((), s) }

/-- What a call of the routed network port lends: two wires for an oracle query. -/
abbrev LNet : Unit → Type := fun _ => Fin 2

/-- The adversary's ports in an activation: the device of its two wires (it is lent none), and the
routed network port. -/
abbrev AdvPorts := QPorts (Fin 2 ⊕ Empty) (Sum.elim (fun _ : Fin 1 × Unit => Empty) LNet)
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit))

/-- The adversary's first wire. -/
def wire₀ : Fin 1 ↪ Fin 2 ⊕ Empty := ⟨fun _ => .inl 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The adversary's second wire. -/
def wire₁ : Fin 1 ↪ Fin 2 ⊕ Empty := ⟨fun _ => .inl 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The oracle query: a call of the network port that lends both of the adversary's wires. -/
abbrev oracleQuery : (Σ q : RoutedNetQ 1 Unit Unit,
    Sum.elim (fun _ : Fin 1 × Unit => Empty) LNet q ↪ Fin 2 ⊕ Empty) :=
  ⟨.inr (), Function.Embedding.inl⟩

/-- Deutsch's algorithm: prepare `|+⟩|−⟩`, query the oracle once on both wires, apply `H ⊗ H` and
read the first wire. -/
noncomputable abbrev deutschAdv : QExecAdversary 1 Unit Unit Unit Unit Unit Bool
    (fun _ _ => Empty) (fun _ => LNet) (fun _ _ => Empty) where
  Reg _ := Fin 2
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => do
        let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl ⟨1, wire₁, .unitary (setGate true)⟩)
        let _ ← ProbOracleComp.query (spec := AdvPorts)
          (.inl ⟨2, Function.Embedding.inl, .unitary hadamard2⟩)
        let _ ← ProbOracleComp.query (spec := AdvPorts) (.inr oracleQuery)
        let _ ← ProbOracleComp.query (spec := AdvPorts)
          (.inl ⟨2, Function.Embedding.inl, .unitary hadamard2⟩)
        let b ← ProbOracleComp.query (spec := AdvPorts) (.inl ⟨1, wire₀, .measure⟩)
        pure (b 0, s) }

/-- The environment's ports: no wires, and the party port and the adversary, which lend none. -/
abbrev EnvPorts :=
  QPorts (Fin 0) (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
    (execSpec 1 Unit Unit Unit Bool)

/-- Activate the adversary once and report its answer. -/
def deutschProg : ProbOracleComp EnvPorts Bool :=
  liftC (ι := (Fin 1 × Unit) ⊕ Unit) (.inr ())

/-- The environment: no wires, running `deutschProg`. -/
noncomputable abbrev deutschEnv :
    QEnvironment 1 Unit Unit Unit Bool (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 0
  init _ _ := basis fun _ => false
  prog _ _ := deutschProg

/-! ### The execution -/

/-- The joint register: the environment's (no) wires, the adversary's and the protocol's. -/
abbrev Sys := Fin 0 ⊕ (Fin 2 ⊕ Empty)

/-- The closed system, placed below the environment. -/
noncomputable abbrev DSys (f : Bool → Bool) (κ : ℕ) :=
  (qExecMachine (oracleProtocol f) deutschAdv κ ∅).host (Fin 0)

/-- The only state of the closed system. -/
def sysState (f : Bool → Bool) (κ : ℕ) : (qExecMachine (oracleProtocol f) deutschAdv κ ∅).State :=
  ((), ())

/-- The device of the joint register. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the adversary's wires lie in the joint register. -/
abbrev advWires : Fin 2 ⊕ Empty ↪ Sys :=
  outerWires (OP := Empty) (Function.Embedding.ofIsEmpty : Empty ↪ Fin 0)

/-- The adversary's activation on the joint register: the oracle's unitary acts on the wires the
adversary lends, which are its own two wires. -/
theorem run_deutsch (f : Bool → Bool) (κ : ℕ) :
    (DSys f κ).runFrom deutschProg (sysState f κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, wire₁.trans advWires, .unitary (setGate true)⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨2, Function.Embedding.inl.trans advWires, .unitary hadamard2⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨2, Function.Embedding.inl.trans advWires, .unitary (oracleGate f)⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨2, Function.Embedding.inl.trans advWires, .unitary hadamard2⟩)
      let b ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, wire₀.trans advWires, .measure⟩)
      pure (b 0, sysState f κ)) :=
  (Machine.runFrom_query _ _ _).trans rfl

/-- The positions of the adversary's two wires in the joint register. -/
abbrev advPos : Fin 2 ↪ Fin (Wires.card Sys) :=
  (Function.Embedding.inl.trans advWires).trans Wires.equiv.toEmbedding

/-- The position of the adversary's second wire, where it flips. -/
abbrev flipPos : Fin (Wires.card Sys) := ((wire₁.trans advWires).trans Wires.equiv.toEmbedding) 0

/-- After flipping the second wire, the adversary's wires read `0 1`. -/
theorem flipped_bits :
    Function.update (fun _ => false) flipPos (false ^^ true) ∘ advPos = ![false, true] := by
  funext i
  fin_cases i <;> decide

/-- **Deutsch's algorithm through the network port.** For every oracle `f`, the adversary's one
superposition query determines `f false ^^ f true` with certainty. -/
theorem deutsch_law (f : Bool → Bool) (κ : ℕ) (z : List Bool) :
    qExec (oracleProtocol f) deutschAdv ∅ deutschEnv κ z = PMF.pure (f false ^^ f true) := by
  rw [qExec_of_init_pure _ _ _ _ _ _ (sysState f κ) rfl, run_deutsch, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [evolve_setGate]
  change PMF.map Prod.fst (PMF.bind (DeviceState.measure _
    ((((basis _).evolve (place advPos hadamard2)).evolve (place advPos (oracleGate f))).evolve
      (place advPos hadamard2))) _) = _
  rw [← DeviceState.evolve_mul, ← DeviceState.evolve_mul, ← map_mul, ← map_mul,
    evolve_basis_of_col advPos _ _ ![f false ^^ f true, true] (if f false then -1 else 1)
      (by split_ifs <;> simp) (fun u => by have h := deutsch_col f u; rwa [← flipped_bits] at h),
    measure_basis]
  simp only [PMF.pure_bind, PMF.pure_map, Function.comp_apply]
  congr 1
  exact splitEquiv_symm_apply_wire advPos _ _ 0

end CslibFrontierTests.Crypto.UCQuantumDeutsch
