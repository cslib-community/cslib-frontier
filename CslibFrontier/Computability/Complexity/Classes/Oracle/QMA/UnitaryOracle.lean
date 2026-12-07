/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable

/-!
# Unitary-oracle quantum circuits and relativized `QMA`, `QCMA`, and `BQP`

A **unitary oracle** (`Cslib.Quantum.UnitaryOracle`) assigns a `k`-qubit unitary `U k : Gate k` to
every arity `k : ℕ`, following [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 2.
A finite unitary-oracle circuit (`Cslib.Quantum.UnitaryOracleCircuit`) mixes elementary gates from
the universal phase-gate basis `Cslib.Quantum.PhaseGateCode` with coherent oracle calls
(`Cslib.Quantum.UnitaryOracleQueryCode`), each applying `U wires.length` or `(U wires.length)⁻¹`
on an arbitrary sequence of distinct qubits `wires` of any arity fitting in the register, optionally
controlled by a disjoint control qubit `ctrl`.

A polynomial-time uniform verifier family (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) maps
the classical input length `ℓ` in unary to a well-formed `UnitaryOracleCircuitDescription` (register
width, witness length, and instruction list). On input `x` of length `ℓ`, it initializes qubits
`0, …, ℓ - 1` to `x`, qubits `ℓ, …, ℓ + witnessLength - 1` to the supplied witness state, and the
remaining qubits to `|0⟩`, then measures qubit `0` in state `|1⟩`.

Relative to a unitary oracle `U`:

* `Cslib.Complexity.QMAWithUnitaryOracle U enc` accepts an arbitrary unit quantum witness state;
* `Cslib.Complexity.QCMAWithUnitaryOracle U enc` restricts witnesses to classical bitstrings
  supplied as computational basis states `ket y`;
* `Cslib.Complexity.BQPWithUnitaryOracle U enc` fixes `witnessLength = 0`.

Copying the `m` witness qubits to `m` fresh ancillas via `m` CNOT gates before running a `QCMA^U`
verifier measures the witness in the computational basis by deferred measurement, yielding
`QCMAWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracle U enc` for every unitary oracle `U`.
Classical language oracles `A : Set (List Bool)` embed as coherent `10*`-delimited XOR unitaries
(`Cslib.Quantum.languageUnitaryOracle A`), giving `BQPWithOracle A enc ⊆ BQPWithUnitaryOracle
(languageUnitaryOracle A) enc`.

## Main definitions

* `Cslib.Quantum.UnitaryOracle`: length-indexed family of `k`-qubit unitaries.
* `Cslib.Quantum.Gate.controlledGate`: controlled version `Λ(U)` of a `k`-qubit gate `U`.
* `Cslib.Quantum.UnitaryOracleQueryCode`, `Cslib.Quantum.UnitaryOracleGateCode`,
  `Cslib.Quantum.UnitaryOracleCircuit`: finite unitary-oracle circuit descriptions with arbitrary
  query arities, optional control qubit, and optional inverse.
* `Cslib.Quantum.UnitaryOracleCircuitDescription`,
  `Cslib.Quantum.UniformUnitaryOracleVerifierFamily`: polynomial-time uniform verifier families.
* `Cslib.Quantum.languageUnitaryOracle`: embedding of a classical language oracle as a unitary
  oracle.
* `Cslib.Complexity.QMAWithUnitaryOracle`, `Cslib.Complexity.QCMAWithUnitaryOracle`,
  `Cslib.Complexity.BQPWithUnitaryOracle`: unitary-oracle complexity classes.

## Main results

* `Cslib.Quantum.UniformUnitaryOracleVerifierFamily.exists_poly_bound`: polynomial resource bound
  on register width, witness length, instruction count, and query count.
* `Cslib.Complexity.BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle`: `BQP^U ⊆ QCMA^U`.
* `Cslib.Complexity.QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle`: `QCMA^U ⊆ QMA^U` via
  CNOT witness decoherence.
* `Cslib.Complexity.BQPWithOracle_subset_BQPWithUnitaryOracle`: classical language oracle
  embedding `BQP^A ⊆ BQP^{U_A}`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Section 2
* [A. Kitaev, A. Shen, M. Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Unitary oracles and controlled gates -/

/-- A **unitary oracle** assigns a `k`-qubit unitary matrix `U k` to every arity `k : ℕ`. -/
abbrev UnitaryOracle : Type := (k : ℕ) → Gate k

namespace Gate

/-- Matrix entries of the controlled version `Λ(U)` of a `k`-qubit gate `U`: qubit `0` is the
control, and qubits `1, …, k` are the target. When qubit `0` is `false`, `Λ(U)` acts as the
identity; when qubit `0` is `true`, it acts as `U` on `Fin.tail`. -/
@[expose] noncomputable def controlledGateMatrix {k : ℕ} (U : Gate k) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fun y x =>
    if y 0 ≠ x 0 then 0
    else if x 0 = false then (if y = x then 1 else 0)
    else (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (Fin.tail y) (Fin.tail x)

theorem coe_inv_gate {k : ℕ} (U : Gate k) :
    ((U⁻¹ : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = (U : Matrix _ _ ℂ)ᴴ := by
  have h1 : (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)ᴴ * (U : Matrix _ _ ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have h2 : (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) * ((U⁻¹ : Gate k) : Matrix _ _ ℂ) = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel U)
    exact this
  calc ((U⁻¹ : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
      = 1 * ((U⁻¹ : Gate k) : Matrix _ _ ℂ) := (Matrix.one_mul _).symm
    _ = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * ((U⁻¹ : Gate k) : Matrix _ _ ℂ) := by rw [h1]
    _ = (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * ((U⁻¹ : Gate k) : Matrix _ _ ℂ)) :=
        Matrix.mul_assoc _ _ _
    _ = (U : Matrix _ _ ℂ)ᴴ := by rw [h2, Matrix.mul_one]

private theorem controlledGateMatrix_conjTranspose {k : ℕ} (U : Gate k) :
    (controlledGateMatrix U)ᴴ = controlledGateMatrix (U⁻¹) := by
  ext y x
  simp only [conjTranspose_apply, controlledGateMatrix]
  by_cases h0 : y 0 = x 0
  · have h0' : ¬(x 0 ≠ y 0) := not_not.mpr h0.symm
    have h0'' : ¬(y 0 ≠ x 0) := not_not.mpr h0
    rw [ite_eq_right h0', ite_eq_right h0'', h0]
    cases hx : x 0
    · by_cases hyx : y = x
      · subst hyx; simp
      · have hxy : x ≠ y := fun h => hyx h.symm
        simp [hyx, hxy]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      rw [coe_inv_gate U, conjTranspose_apply]
  · have h0' : x 0 ≠ y 0 := fun h => h0 h.symm
    simp [h0, h0']

private theorem controlledGateMatrix_mul {k : ℕ} (U V : Gate k) :
    controlledGateMatrix U * controlledGateMatrix V = controlledGateMatrix (U * V) := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [controlledGateMatrix]
  by_cases h0 : y 0 = x 0
  · have hne : ¬(y 0 ≠ x 0) := not_not.mpr h0
    rw [ite_eq_right hne]
    cases hx : x 0
    · rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single x]
      · simp [h0, hx]
      · intro z _ hzx
        by_cases hz0 : z 0 = false
        · have hyz0 : y 0 = z 0 := by rw [h0, hx, hz0]
          simp [hz0, hyz0, hzx]
        · have hz1 : z 0 = true := Bool.eq_true_of_not_eq_false hz0
          simp [hz1]
      · intro hxmem; exact absurd (mem_univ x) hxmem
    · rw [ite_eq_right (by decide : ¬(true = false))]
      have hy0 : y 0 = true := h0.trans hx
      have hsum :
          ∑ z : Fin (k + 1) → Bool,
            (if y 0 ≠ z 0 then (0 : ℂ)
              else if z 0 = false then if y = z then 1 else 0
              else (U : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail z)) *
            (if z 0 ≠ true then 0
              else if true = false then if z = x then 1 else 0
              else (V : Matrix _ _ ℂ) (Fin.tail z) (Fin.tail x)) =
          ∑ w : Fin k → Bool,
            (U : Matrix _ _ ℂ) (Fin.tail y) w * (V : Matrix _ _ ℂ) w (Fin.tail x) := by
        have hstep1 := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool).symm
          (fun z =>
            (if y 0 ≠ z 0 then (0 : ℂ)
              else if z 0 = false then if y = z then 1 else 0
              else (U : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail z)) *
            (if z 0 ≠ true then 0
              else if true = false then if z = x then 1 else 0
              else (V : Matrix _ _ ℂ) (Fin.tail z) (Fin.tail x)))
          (fun p : Bool × (Fin k → Bool) =>
            (if y 0 ≠ p.1 then (0 : ℂ)
              else if p.1 = false then if y = Fin.cons p.1 p.2 then 1 else 0
              else (U : Matrix _ _ ℂ) (Fin.tail y) p.2) *
            (if p.1 ≠ true then 0
              else if true = false then if Fin.cons p.1 p.2 = x then 1 else 0
              else (V : Matrix _ _ ℂ) p.2 (Fin.tail x)))
          (fun z => by
            simp only [Fin.consEquiv_symm_apply, Fin.cons_self_tail])
        rw [hstep1, Fintype.sum_prod_type]
        simp [hy0]
      rw [hsum, Submonoid.coe_mul, Matrix.mul_apply]
  · rw [ite_eq_left h0]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : y 0 = z 0
    · have hzx : z 0 ≠ x 0 := hyz ▸ h0
      simp [hzx]
    · simp [hyz]

private theorem controlledGateMatrix_one (k : ℕ) : controlledGateMatrix (1 : Gate k) = 1 := by
  ext y x
  simp only [controlledGateMatrix, Matrix.one_apply, Submonoid.coe_one]
  by_cases hyx : y = x
  · subst hyx
    cases y 0 <;> simp
  · by_cases h0 : y 0 = x 0
    · have hne : ¬(y 0 ≠ x 0) := not_not.mpr h0
      rw [ite_eq_right hne, ite_eq_right hyx]
      cases hx : x 0
      · simp
      · have htail : Fin.tail y ≠ Fin.tail x := fun h =>
          hyx (by ext i; refine Fin.cases h0 (fun j => congrFun h j) i)
        simp [htail]
    · simp [h0, hyx]

/-- The **controlled gate** `Λ(U) : Gate (k + 1)` with control qubit `0` and target qubits
`1, …, k`. -/
@[expose] noncomputable def controlledGate {k : ℕ} (U : Gate k) : Gate (k + 1) :=
  ⟨controlledGateMatrix U, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, controlledGateMatrix_conjTranspose,
      controlledGateMatrix_mul, mul_inv_cancel, controlledGateMatrix_one]⟩

@[simp] theorem controlledGate_apply {k : ℕ} (U : Gate k) (y x : Fin (k + 1) → Bool) :
    (controlledGate U : Matrix _ _ ℂ) y x =
      if y 0 ≠ x 0 then 0
      else if x 0 = false then (if y = x then 1 else 0)
      else (U : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) :=
  rfl

@[simp] theorem controlledGate_one (k : ℕ) : controlledGate (1 : Gate k) = 1 :=
  Subtype.ext (controlledGateMatrix_one k)

@[simp] theorem controlledGate_inv {k : ℕ} (U : Gate k) :
    controlledGate (U⁻¹) = (controlledGate U)⁻¹ := by
  apply Subtype.ext
  rw [coe_inv_gate]
  exact (controlledGateMatrix_conjTranspose U).symm

end Gate

/-! ### Finite unitary-oracle circuit descriptions -/

/-- A coherent unitary-oracle call instruction: apply `U wires.length` (or its inverse when `inv`
is `true`) to the distinct qubits `wires`, optionally controlled by a disjoint qubit `ctrl`. -/
structure UnitaryOracleQueryCode where
  /-- Apply `(U wires.length)⁻¹` when `true`, and `U wires.length` when `false`. -/
  inv : Bool
  /-- Optional control qubit index. -/
  ctrl : Option ℕ
  /-- Ordered list of distinct target qubit indices (its length selects the oracle arity). -/
  wires : List ℕ
  deriving DecidableEq

/-- Encoding of a unitary-oracle query instruction: inverse flag, optional unary control index,
and framed list of unary target wire indices. -/
enc_structure encUnitaryOracleQueryCode : UnitaryOracleQueryCode where
  inv : encBool, ctrl : (encOption encUnary), wires : (encList encUnary)

/-- A finite instruction in a unitary-oracle quantum circuit: either an elementary phase-gate code
or a coherent unitary-oracle query of arbitrary arity. -/
inductive UnitaryOracleGateCode where
  /-- An elementary gate from `{H, NOT, CNOT, Toffoli, S, Λ(S), S⁻¹, Λ(S)⁻¹}`. -/
  | gate (code : PhaseGateCode)
  /-- A coherent (optionally controlled, optionally inverted) unitary-oracle query. -/
  | query (q : UnitaryOracleQueryCode)
  deriving DecidableEq

/-- A finite unitary-oracle quantum circuit, in execution order. -/
abbrev UnitaryOracleCircuit := List UnitaryOracleGateCode

/-- Tagged binary encoding of a unitary-oracle gate code via `encSum`. -/
@[expose] def encUnitaryOracleGateCode : UnitaryOracleGateCode ↪ List Bool :=
  encOfEquiv
    { toFun := fun g => match g with
        | .gate c => .inl c
        | .query q => .inr q
      invFun := fun s => match s with
        | .inl c => .gate c
        | .inr q => .query q
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by cases s <;> rfl }
    (encSum encPhaseGateCode encUnitaryOracleQueryCode)

@[fun_prop] theorem UnitaryOracleGateCode.computableInPolyTime_gate {α : Type}
    {enc : α ↪ List Bool} {g : α → PhaseGateCode}
    (hg : ComputableInPolyTime g enc encPhaseGateCode) :
    ComputableInPolyTime (fun x => UnitaryOracleGateCode.gate (g x)) enc encUnitaryOracleGateCode :=
  ((ComputableInPolyTime.sumInl encPhaseGateCode encUnitaryOracleQueryCode).comp hg).of_enc_eq
    fun _ => rfl

@[fun_prop] theorem UnitaryOracleGateCode.computableInPolyTime_query {α : Type}
    {enc : α ↪ List Bool} {q : α → UnitaryOracleQueryCode}
    (hq : ComputableInPolyTime q enc encUnitaryOracleQueryCode) :
    ComputableInPolyTime (fun x => UnitaryOracleGateCode.query (q x)) enc
      encUnitaryOracleGateCode :=
  ((ComputableInPolyTime.sumInr encPhaseGateCode encUnitaryOracleQueryCode).comp hq).of_enc_eq
    fun _ => rfl

/-- Construct an injective wire embedding `Fin l.length ↪ Fin m` from a duplicate-free list of
qubit indices below `m`. -/
@[expose] def wiresToEmb {m : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ w ∈ l, w < m) :
    Fin l.length ↪ Fin m where
  toFun i := ⟨l[i.val], hlt _ (List.getElem_mem i.isLt)⟩
  inj' i j hij := by
    have hval : l[i.val] = l[j.val] := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)

@[simp] theorem wiresToEmb_apply_val {m : ℕ} (l : List ℕ) (hnd : l.Nodup)
    (hlt : ∀ w ∈ l, w < m) (i : Fin l.length) :
    (wiresToEmb l hnd hlt i).val = l[i.val] :=
  rfl

namespace UnitaryOracleQueryCode

/-- A unitary-oracle query is well formed on `m` qubits when its target wires are distinct and
below `m`, and any control qubit is below `m` and disjoint from the target wires. -/
@[expose] def WellFormed (m : ℕ) (q : UnitaryOracleQueryCode) : Prop :=
  q.wires.Nodup ∧ (∀ w ∈ q.wires, w < m) ∧ ∀ c, q.ctrl = some c → c < m ∧ c ∉ q.wires

instance (m : ℕ) (q : UnitaryOracleQueryCode) : Decidable (q.WellFormed m) := by
  unfold WellFormed
  cases h : q.ctrl with
  | none =>
    exact decidable_of_iff (q.wires.Nodup ∧ ∀ w ∈ q.wires, w < m) (by simp)
  | some c =>
    exact decidable_of_iff (q.wires.Nodup ∧ (∀ w ∈ q.wires, w < m) ∧ c < m ∧ c ∉ q.wires)
      (by simp)

/-- Target wire embedding of a well-formed query. -/
@[expose] def targetEmb {m : ℕ} {q : UnitaryOracleQueryCode} (hq : q.WellFormed m) :
    Fin q.wires.length ↪ Fin m :=
  wiresToEmb q.wires hq.left hq.right.left

/-- Combined `(control, targets)` wire embedding of a well-formed controlled query. -/
@[expose] def controlledEmb {m c : ℕ} {q : UnitaryOracleQueryCode} (hq : q.WellFormed m)
    (hc : q.ctrl = some c) : Fin (q.wires.length + 1) ↪ Fin m :=
  have hnd : (c :: q.wires).Nodup := List.nodup_cons.mpr ⟨(hq.right.right c hc).right, hq.left⟩
  have hlt : ∀ w ∈ c :: q.wires, w < m := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hq.right.right w hc).left
    · exact hq.right.left w hw
  wiresToEmb (c :: q.wires) hnd hlt

/-- Placed gate denoted by a well-formed query against unitary oracle `U`. -/
@[expose] noncomputable def toPlacedGate {m : ℕ} (U : UnitaryOracle)
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) : PlacedGate m :=
  let core : Gate q.wires.length := bif q.inv then (U q.wires.length)⁻¹ else U q.wires.length
  match hc : q.ctrl with
  | none => ⟨q.wires.length, core, targetEmb hq⟩
  | some _ => ⟨q.wires.length + 1, Gate.controlledGate core, controlledEmb hq hc⟩

end UnitaryOracleQueryCode

namespace UnitaryOracleGateCode

/-- Well-formedness of a unitary-oracle circuit instruction on `m` qubits. -/
@[expose] def WellFormed (m : ℕ) : UnitaryOracleGateCode → Prop
  | .gate c => c.WellFormed m
  | .query q => q.WellFormed m

instance (m : ℕ) : DecidablePred (WellFormed m)
  | .gate _ => inferInstanceAs (Decidable (PhaseGateCode.WellFormed _ _))
  | .query _ => inferInstanceAs (Decidable (UnitaryOracleQueryCode.WellFormed _ _))

/-- Interpret an instruction as a placed gate on `m` qubits against unitary oracle `U`, returning
`none` if malformed. -/
@[expose] noncomputable def toPlacedGate? (m : ℕ) (U : UnitaryOracle) :
    UnitaryOracleGateCode → Option (PlacedGate m)
  | .gate c => c.toPlacedGate? m
  | .query q => if hq : q.WellFormed m then some (q.toPlacedGate U hq) else none

/-- Whether an instruction is a unitary-oracle query. -/
@[expose] def isQuery : UnitaryOracleGateCode → Bool
  | .gate _ => false
  | .query _ => true

/-- Whether an instruction is a unitary-oracle query of exact arity `n`. -/
@[expose] def isQueryAt (n : ℕ) : UnitaryOracleGateCode → Bool
  | .gate _ => false
  | .query q => decide (q.wires.length = n)

/-- Arity of a query instruction (`0` for elementary gates). -/
@[expose] def queryArity : UnitaryOracleGateCode → ℕ
  | .gate _ => 0
  | .query q => q.wires.length

theorem toPlacedGate?_congr {m : ℕ} {U V : UnitaryOracle} (g : UnitaryOracleGateCode)
    (h : ∀ q, g = .query q → U q.wires.length = V q.wires.length) :
    g.toPlacedGate? m U = g.toPlacedGate? m V := by
  cases g with
  | gate _ => rfl
  | query q =>
    simp only [toPlacedGate?, UnitaryOracleQueryCode.toPlacedGate, h q rfl]

end UnitaryOracleGateCode

namespace UnitaryOracleCircuit

/-- Interpret a unitary-oracle circuit description as a `Circuit m` relative to oracle `U`. -/
@[expose] noncomputable def toCircuit (m : ℕ) (U : UnitaryOracle)
    (codes : UnitaryOracleCircuit) : Circuit m :=
  codes.filterMap (UnitaryOracleGateCode.toPlacedGate? m U)

/-- Total number of oracle queries in the circuit. -/
@[expose] def queryCount (codes : UnitaryOracleCircuit) : ℕ :=
  codes.countP UnitaryOracleGateCode.isQuery

/-- Number of oracle queries of arity `n` in the circuit. -/
@[expose] def queryCountAt (n : ℕ) (codes : UnitaryOracleCircuit) : ℕ :=
  codes.countP (UnitaryOracleGateCode.isQueryAt n)

/-- Maximum query arity appearing in `codes` (`0` if there are no queries). -/
@[expose] def maxQueryArity (codes : UnitaryOracleCircuit) : ℕ :=
  codes.foldl (fun acc g => max acc g.queryArity) 0

theorem toCircuit_append (m : ℕ) (U : UnitaryOracle)
    (c₁ c₂ : UnitaryOracleCircuit) :
    toCircuit m U (c₁ ++ c₂) = toCircuit m U c₁ ++ toCircuit m U c₂ :=
  List.filterMap_append

theorem toCircuit_map_gate (m : ℕ) (U : UnitaryOracle) (codes : List PhaseGateCode) :
    toCircuit m U (codes.map UnitaryOracleGateCode.gate) = Circuit.ofPhaseCodes m codes := by
  rw [toCircuit, List.filterMap_map, Circuit.ofPhaseCodes]
  rfl

theorem toCircuit_map_gateCode (m : ℕ) (U : UnitaryOracle) (codes : List GateCode) :
    toCircuit m U (codes.map fun g => UnitaryOracleGateCode.gate (false, g)) =
      Circuit.ofCodes m codes := by
  rw [show codes.map (fun g => UnitaryOracleGateCode.gate (false, g)) =
      (codes.map fun g => (false, g)).map UnitaryOracleGateCode.gate by
    rw [List.map_map]; rfl]
  rw [toCircuit_map_gate, Circuit.ofPhaseCodes_map]

theorem queryCountAt_le_length (n : ℕ) (codes : UnitaryOracleCircuit) :
    queryCountAt n codes ≤ codes.length :=
  List.countP_le_length

private theorem le_foldl_max (codes : UnitaryOracleCircuit) (init : ℕ) :
    init ≤ codes.foldl (fun acc g => max acc g.queryArity) init := by
  induction codes generalizing init with
  | nil => exact le_rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init g.queryArity).trans (ih _)

private theorem queryArity_le_foldl_max {codes : UnitaryOracleCircuit} {g : UnitaryOracleGateCode}
    (hg : g ∈ codes) (init : ℕ) :
    g.queryArity ≤ codes.foldl (fun acc g => max acc g.queryArity) init := by
  induction codes generalizing init with
  | nil => cases hg
  | cons g' gs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact (le_max_right init g.queryArity).trans (le_foldl_max gs _)
    · exact ih hg' _

private theorem queryArity_le_maxQueryArity {codes : UnitaryOracleCircuit}
    {g : UnitaryOracleGateCode} (hg : g ∈ codes) : g.queryArity ≤ maxQueryArity codes :=
  queryArity_le_foldl_max hg 0

theorem toCircuit_congr {m : ℕ} {U V : UnitaryOracle} {codes : UnitaryOracleCircuit}
    (h : ∀ q, UnitaryOracleGateCode.query q ∈ codes → U q.wires.length = V q.wires.length) :
    toCircuit m U codes = toCircuit m V codes := by
  unfold toCircuit
  exact List.filterMap_congr rfl fun g hg =>
    UnitaryOracleGateCode.toPlacedGate?_congr g fun q hq => h q (hq ▸ hg)

private theorem toCircuit_congr_of_le_maxQueryArity {m : ℕ} {U V : UnitaryOracle}
    {codes : UnitaryOracleCircuit} (h : ∀ k ≤ maxQueryArity codes, U k = V k) :
    toCircuit m U codes = toCircuit m V codes :=
  toCircuit_congr fun q hq => h q.wires.length (queryArity_le_maxQueryArity hq)

end UnitaryOracleCircuit

/-! ### Uniform unitary-oracle verifier families -/

/-- A finite unitary-oracle verifier description for a given input length: register width, witness
length, and instruction list. -/
structure UnitaryOracleCircuitDescription where
  /-- Total number of qubits. -/
  width : ℕ
  /-- Number of witness qubits placed immediately after the classical input. -/
  witnessLength : ℕ
  /-- Elementary gates and unitary-oracle queries, in execution order. -/
  instructions : UnitaryOracleCircuit
  deriving DecidableEq

/-- Description encoding: unary width, unary witness length, and framed instruction list. -/
enc_structure encUnitaryOracleCircuitDescription : UnitaryOracleCircuitDescription where
  width : encUnary, witnessLength : encUnary,
  instructions : (encList encUnitaryOracleGateCode)

namespace UnitaryOracleCircuitDescription

/-- Well-formedness of a verifier description on classical inputs of length `ℓ`. -/
structure WellFormed (D : UnitaryOracleCircuitDescription) (ℓ : ℕ) : Prop where
  /-- Output qubit `0` exists. -/
  width_pos : 0 < D.width
  /-- Input qubits `0, …, ℓ - 1` and witness qubits `ℓ, …, ℓ + witnessLength - 1` fit. -/
  input_le : ℓ + D.witnessLength ≤ D.width
  /-- Every instruction in `D.instructions` is well formed on `D.width` qubits. -/
  instructions : ∀ g ∈ D.instructions, g.WellFormed D.width

/-- The encoded description length upper-bounds width, witness length, and instruction count. -/
private theorem width_add_witness_add_length_le_encoding_length
    (D : UnitaryOracleCircuitDescription) :
    D.width + D.witnessLength + D.instructions.length ≤
      (encUnitaryOracleCircuitDescription D).length := by
  have h := length_le_length_encList encUnitaryOracleGateCode D.instructions
  simp only [encUnitaryOracleCircuitDescription_apply, encUnitaryOracleCircuitDescriptionFields,
    length_encProd, encUnary_apply, List.length_replicate]
  omega

end UnitaryOracleCircuitDescription

/-- A **polynomial-time uniform family of unitary-oracle quantum verifiers**: a native
multi-tape Turing machine maps input length `ℓ` in unary to a well-formed
`UnitaryOracleCircuitDescription`. -/
structure UniformUnitaryOracleVerifierFamily where
  /-- The circuit description generated for inputs of length `ℓ`. -/
  description : ℕ → UnitaryOracleCircuitDescription
  /-- Polynomial-time uniform generation in unary. -/
  computableInPolyTime_description :
    ComputableInPolyTime description encUnary encUnitaryOracleCircuitDescription
  /-- Well-formedness at every input length. -/
  wellFormed : ∀ ℓ, (description ℓ).WellFormed ℓ

/-- Countability of uniform unitary-oracle verifier families via native Turing-machine
descriptions. -/
instance : Countable UniformUnitaryOracleVerifierFamily := by
  have hcnt : Countable {f : ℕ → UnitaryOracleCircuitDescription //
      IsComputable f encUnary encUnitaryOracleCircuitDescription} :=
    Set.countable_coe_iff.mp
      (countable_setOf_isComputable encUnary encUnitaryOracleCircuitDescription)
  refine Function.Injective.countable (f := fun V : UniformUnitaryOracleVerifierFamily =>
    (⟨V.description,
      let ⟨_, _, _, _, h⟩ := V.computableInPolyTime_description
      ComputableInTimeAndSpace.isComputable h⟩ :
      {f : ℕ → UnitaryOracleCircuitDescription //
        IsComputable f encUnary encUnitaryOracleCircuitDescription})) ?_
  intro V₁ V₂ h
  have hdesc : V₁.description = V₂.description := congrArg Subtype.val h
  cases V₁
  cases V₂
  simpa only [UniformUnitaryOracleVerifierFamily.mk.injEq] using hdesc

namespace UniformUnitaryOracleVerifierFamily

variable (V : UniformUnitaryOracleVerifierFamily)

/-- Witness qubit placement `ℓ, …, ℓ + witnessLength - 1`. -/
@[expose] def witnessQubits (ℓ : ℕ) :
    Fin (V.description ℓ).witnessLength ↪ Fin (V.description ℓ).width :=
  blockEmb ℓ (V.wellFormed ℓ).input_le

/-- Initial state embedding a supplied quantum witness `ψ` after the classical input `x`, with
remaining ancillas initialized to `|0⟩`. -/
@[expose] noncomputable def initialState (x : List Bool) :
    Qubits (V.description x.length).witnessLength →ₗᵢ[ℂ]
      Qubits (V.description x.length).width :=
  embedState (V.witnessQubits x.length) (inputState (V.description x.length).width x)

/-- Execute the generated unitary-oracle verifier on classical input `x` and quantum witness `ψ`
against unitary oracle `U`. -/
@[expose] noncomputable def run (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    Qubits (V.description x.length).width :=
  Circuit.eval
    (UnitaryOracleCircuit.toCircuit (V.description x.length).width U
      (V.description x.length).instructions)
    (V.initialState x ψ)

/-- Acceptance probability of `V` on classical input `x` and witness `ψ` relative to unitary
oracle `U`: qubit `0` is measured in state `|1⟩`. -/
@[expose] noncomputable def acceptProb (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) : ℝ :=
  measureProb (V.run U x ψ) (accepting (V.description x.length).width)

theorem acceptProb_nonneg (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    0 ≤ V.acceptProb U x ψ :=
  measureProb_nonneg _ _

private theorem run_congr_of_oracle_eq {U₁ U₂ : UnitaryOracle} (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength)
    (h : ∀ k ≤ (V.description x.length).instructions.maxQueryArity, U₁ k = U₂ k) :
    V.run U₁ x ψ = V.run U₂ x ψ := by
  rw [run, run, UnitaryOracleCircuit.toCircuit_congr_of_le_maxQueryArity h]

theorem acceptProb_congr_of_oracle_eq {U₁ U₂ : UnitaryOracle} (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength)
    (h : ∀ k ≤ (V.description x.length).instructions.maxQueryArity, U₁ k = U₂ k) :
    V.acceptProb U₁ x ψ = V.acceptProb U₂ x ψ := by
  rw [acceptProb, acceptProb, V.run_congr_of_oracle_eq x ψ h]

/-- Polynomial resource bound: a single polynomial bounds register width, witness length, and
instruction count simultaneously. -/
theorem exists_poly_bound :
    ∃ c d : ℕ, ∀ ℓ,
      (V.description ℓ).width + (V.description ℓ).witnessLength +
        (V.description ℓ).instructions.length ≤ c * (ℓ + 1) ^ d := by
  obtain ⟨c, d, h⟩ := V.computableInPolyTime_description.polyBounded_length.exists_le
  refine ⟨c, d, fun ℓ => ?_⟩
  have hlen : (encUnary ℓ).length + 1 = ℓ + 1 := by
    simp only [encUnary_apply, List.length_replicate]
  exact ((V.description ℓ).width_add_witness_add_length_le_encoding_length).trans
    (by simpa only [hlen] using h ℓ)

/-! ### Witness decoherence (`QCMA^U ⊆ QMA^U`) via CNOT copying to fresh ancillas -/

private def copyWitnessGateCodes (ℓ w m : ℕ) : List GateCode :=
  (List.range m).map fun i => (false, w + i, [ℓ + i])

private def copyWitnessCodes (ℓ w m : ℕ) : UnitaryOracleCircuit :=
  (copyWitnessGateCodes ℓ w m).map fun g => UnitaryOracleGateCode.gate (false, g)

private theorem isClassical_copyWitnessGateCodes {ℓ w m : ℕ} (hℓ : ℓ + m ≤ w) :
    GateCode.IsClassical (w + m) (copyWitnessGateCodes ℓ w m) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hi
  refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  omega

private theorem classicalRun_copyWitnessGateCodes {ℓ w m : ℕ} (hℓ : ℓ + m ≤ w)
    (x : Fin (w + m) → Bool) (hzero : ∀ i < m, readBit x (w + i) = false) :
    (∀ j < w, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w m) x) j =
        readBit x j) ∧
    (∀ i < m, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w m) x) (w + i) =
        readBit x (ℓ + i)) := by
  suffices ∀ k ≤ m,
      (∀ j < w, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x) j =
          readBit x j) ∧
      (∀ i < k, readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x) (w + i) =
          readBit x (ℓ + i)) ∧
      (∀ i, k ≤ i → i < m →
          readBit (GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x) (w + i) = false) by
    obtain ⟨h1, h2, _⟩ := this m le_rfl
    exact ⟨h1, h2⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ him => hzero i him⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    have hsplit : copyWitnessGateCodes ℓ w (k + 1) =
        copyWitnessGateCodes ℓ w k ++ [(false, w + k, [ℓ + k])] := by
      simp only [copyWitnessGateCodes, List.range_succ, List.map_append, List.map_singleton]
    rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    set y := GateCode.classicalRun (copyWitnessGateCodes ℓ w k) x
    have hstep (q : ℕ) :
        readBit (GateCode.classicalStep (false, w + k, [ℓ + k]) y) q =
          if q = w + k ∧ w + k < w + m then
            readBit y q ^^ readBit y (ℓ + k)
          else readBit y q := by
      rw [GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      by_cases hcond : q = w + k ∧ w + k < w + m
      · rw [decide_eq_true hcond, ite_eq_left hcond, Bool.true_and]
      · rw [decide_eq_false hcond, ite_eq_right hcond, Bool.false_and, Bool.xor_false]
    refine ⟨fun j hj => ?_, fun i hi => ?_, fun i hik him => ?_⟩
    · rw [hstep, ite_eq_right (by omega), h1 j hj]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · rw [hstep, ite_eq_right (by omega), h2 i hik]
      · rw [hstep, ite_eq_left ⟨rfl, by omega⟩, h3 i le_rfl (by omega), Bool.false_xor,
          h1 (ℓ + i) (by omega)]
    · rw [hstep, ite_eq_right (by omega), h3 i (by omega) him]

private theorem phaseGateCode_toPlacedGate?_mono {m N : ℕ} (h : m ≤ N) {c : PhaseGateCode}
    {pg : PlacedGate m} (hc : c.WellFormed m) (hpg : c.toPlacedGate? m = some pg) :
    c.toPlacedGate? N = some (pg.mapWires (Fin.castLEEmb h)) := by
  rcases c with ⟨_ | _, g⟩
  · have hsh := GateCode.toPlacedGate?_shift (o := 0) (N := N) (by omega) hc
    simp only [PhaseGateCode.toPlacedGate?] at hpg ⊢
    rw [GateCode.shift_zero, hpg, Option.map_some] at hsh
    rw [hsh]
    congr 1
  · rcases g with ⟨inv, t, cs⟩
    rcases cs with _ | ⟨c₁, _ | _⟩
    · rcases hc with ⟨_, _, hlt⟩
      have ht : t < m := hlt t (List.mem_cons_self ..)
      have hN : t < N := Nat.lt_of_lt_of_le ht h
      simp only [PhaseGateCode.toPlacedGate?, ht, hN, ↓reduceDIte, Option.some.injEq] at hpg ⊢
      rw [← hpg, PlacedGate.mapWires_ctrlPhase]
      congr 1
      ext i
      fin_cases i
      rfl
    · rcases hc with ⟨_, hnd, hlt⟩
      have ht : t < m := hlt t (List.mem_cons_self ..)
      have hc₁ : c₁ < m := hlt c₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hne : c₁ ≠ t := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
      have hcondm : c₁ < m ∧ t < m ∧ c₁ ≠ t := ⟨hc₁, ht, hne⟩
      have hcondN : c₁ < N ∧ t < N ∧ c₁ ≠ t :=
        ⟨Nat.lt_of_lt_of_le hc₁ h, Nat.lt_of_lt_of_le ht h, hne⟩
      rw [PhaseGateCode.toPlacedGate?, dite_eq_left hcondm, Option.some.injEq] at hpg
      rw [PhaseGateCode.toPlacedGate?, dite_eq_left hcondN, Option.some.injEq, ← hpg,
        PlacedGate.mapWires_ctrlPhase]
      congr 1
      ext i
      fin_cases i <;> rfl
    · rcases hc with ⟨hlen, _, _⟩
      simp at hlen

theorem toCircuit_embed_larger {m N : ℕ} (h : m ≤ N) (U : UnitaryOracle)
    (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m) :
    UnitaryOracleCircuit.toCircuit N U codes =
      Circuit.mapWires (Fin.castLEEmb h) (UnitaryOracleCircuit.toCircuit m U codes) := by
  induction codes with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.WellFormed m := hcodes g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hcodes g' (List.mem_cons_of_mem _ hg')
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons]
    cases g with
    | gate c =>
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg)
      have hpgN := phaseGateCode_toPlacedGate?_mono h hg hpg
      simp only [UnitaryOracleGateCode.toPlacedGate?, hpg, hpgN, Circuit.mapWires, List.map_cons]
      exact congrArg (List.cons _) (ih hgs)
    | query q =>
      have hq : q.WellFormed m := hg
      have hqN : q.WellFormed N :=
        ⟨hq.1, fun w hw => Nat.lt_of_lt_of_le (hq.2.1 w hw) h,
          fun c hc => ⟨Nat.lt_of_lt_of_le (hq.2.2 c hc).1 h, (hq.2.2 c hc).2⟩⟩
      simp only [UnitaryOracleGateCode.toPlacedGate?, hq, hqN, ↓reduceDIte, Circuit.mapWires,
        List.map_cons]
      refine congrArg₂ List.cons ?_ (ih hgs)
      rcases q with ⟨inv, ctrl, wires⟩
      cases ctrl with
      | none =>
        simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires]
        congr 1
      | some c =>
        simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires]
        congr 1

private def decohereWitness (V : UniformUnitaryOracleVerifierFamily) :
    UniformUnitaryOracleVerifierFamily where
  description ℓ :=
    { width := (V.description ℓ).width + (V.description ℓ).witnessLength
      witnessLength := (V.description ℓ).witnessLength
      instructions :=
        copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength ++
          (V.description ℓ).instructions }
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    have hd := V.computableInPolyTime_description
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode
      fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by
      fun_prop
    have hcopy_gc : ComputableInPolyTime
        (fun ℓ => copyWitnessGateCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength)
        encUnary (encList encGateCode) := by
      unfold copyWitnessGateCodes
      fun_prop
    have hcopy : ComputableInPolyTime
        (fun ℓ => copyWitnessCodes ℓ (V.description ℓ).width (V.description ℓ).witnessLength)
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold copyWitnessCodes
      fun_prop
    fun_prop
  wellFormed ℓ := by
    have hwf := V.wellFormed ℓ
    have hpos := hwf.width_pos
    have hinp := hwf.input_le
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · unfold copyWitnessCodes at hg
      obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (isClassical_copyWitnessGateCodes hinp gc hgc).2
    · have hgm := hwf.instructions g hg
      cases g with
      | gate c =>
        rcases c with ⟨_ | _, _ | _, t, cs⟩
        · exact ⟨hgm.1, hgm.2.1, fun i hi =>
            Nat.lt_of_lt_of_le (hgm.2.2 i hi) (Nat.le_add_right _ _)⟩
        · exact ⟨Nat.lt_of_lt_of_le hgm.1 (Nat.le_add_right _ _), hgm.2⟩
        all_goals exact ⟨hgm.1, hgm.2.1, fun i hi =>
          Nat.lt_of_lt_of_le (hgm.2.2 i hi) (Nat.le_add_right _ _)⟩
      | query q =>
        exact ⟨hgm.1, fun w hw => Nat.lt_of_lt_of_le (hgm.2.1 w hw) (Nat.le_add_right _ _),
          fun c hc => ⟨Nat.lt_of_lt_of_le (hgm.2.2 c hc).1 (Nat.le_add_right _ _),
            (hgm.2.2 c hc).2⟩⟩

private theorem witnessLength_decohereWitness (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (V.decohereWitness.description ℓ).witnessLength = (V.description ℓ).witnessLength := by
  unfold decohereWitness
  rfl

private theorem acceptProb_decohereWitness (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (x : List Bool) (ψ : Qubits (V.decohereWitness.description x.length).witnessLength) :
    V.decohereWitness.acceptProb U x ψ =
      ∑ y : Fin (V.description x.length).witnessLength → Bool,
        ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness x.length))‖ ^ 2 *
          V.acceptProb U x (ket y) := by
  let ℓ := x.length
  let D := V.description ℓ
  let w := D.width
  let m := D.witnessLength
  have hwf := V.wellFormed ℓ
  have hinp : ℓ + m ≤ w := hwf.input_le
  have hle : w ≤ w + m := Nat.le_add_right w m
  let ψ' : Qubits m := WithLp.toLp 2 fun y =>
    ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness ℓ))
  let C : Circuit w := UnitaryOracleCircuit.toCircuit w U D.instructions
  let C' : Circuit (w + m) := UnitaryOracleCircuit.toCircuit (w + m) U
    (copyWitnessCodes ℓ w m ++ D.instructions)
  have hC' : C' = Circuit.ofCodes (w + m) (copyWitnessGateCodes ℓ w m) ++
      Circuit.mapWires (Fin.castLEEmb hle) C := by
    simp only [C', C, UnitaryOracleCircuit.toCircuit_append, copyWitnessCodes,
      UnitaryOracleCircuit.toCircuit_map_gateCode, toCircuit_embed_larger hle U D.instructions
        hwf.instructions]
  let witEmb : Fin m ↪ Fin (w + m) := blockEmb ℓ (by omega)
  have hrun_ket (y : Fin m → Bool) :
      Circuit.eval C' (embedState witEmb (inputState (w + m) x) (ket y)) =
        embedState (Fin.castLEEmb hle)
          (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false)
          (V.run U x (ket y)) := by
    rw [hC', Circuit.eval_append, embedState_ket,
      Circuit.eval_ofCodes_ket (isClassical_copyWitnessGateCodes hinp)]
    set s₀ := glue witEmb y (inputState (w + m) x)
    have hs₀_zero : ∀ i < m, readBit s₀ (w + i) = false := by
      intro i hi
      rw [readBit_of_lt _ (by omega)]
      have hnot : ∀ k : Fin m, witEmb k ≠ ⟨w + i, by omega⟩ := by
        intro k hk
        have hval := congrArg Fin.val hk
        simp only [witEmb, blockEmb_apply_val] at hval
        omega
      dsimp only [s₀]
      rw [glue_of_not _ _ _ hnot, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show x.length ≤ w + i by omega)]
      rfl
    obtain ⟨hlow, hhigh⟩ := classicalRun_copyWitnessGateCodes hinp s₀ hs₀_zero
    have hglue_eq : GateCode.classicalRun (copyWitnessGateCodes ℓ w m) s₀ =
        glue (Fin.castLEEmb hle)
          (glue (V.witnessQubits ℓ) y (inputState w x))
          (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false) := by
      funext j
      by_cases hj : j.val < w
      · have hj' : (Fin.castLEEmb hle) ⟨j.val, hj⟩ = j := Fin.ext rfl
        have h1 := hlow j.val hj
        rw [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt] at h1
        have h1' : GateCode.classicalRun (copyWitnessGateCodes ℓ w m) s₀ j = s₀ j := by
          simpa only [Fin.eta] using h1
        rw [h1', ← hj', glue_apply_emb, hj']
        dsimp only [s₀]
        by_cases hmem : ∃ k : Fin m, ℓ + k.val = j.val
        · obtain ⟨k, hk⟩ := hmem
          have hk1 : witEmb k = j := Fin.ext (by simp [witEmb, blockEmb_apply_val]; omega)
          have hk2 : V.witnessQubits ℓ k = ⟨j.val, hj⟩ :=
            Fin.ext (by simp [witnessQubits, blockEmb_apply_val]; omega)
          conv_lhs => rw [← hk1]
          rw [glue_apply_emb, ← hk2, glue_apply_emb]
        · push Not at hmem
          have hnot1 : ∀ k : Fin m, witEmb k ≠ j := fun k hk =>
            hmem k (by
              have := congrArg Fin.val hk
              simp only [witEmb, blockEmb_apply_val] at this
              omega)
          have hnot2 : ∀ k : Fin m, V.witnessQubits ℓ k ≠ ⟨j.val, hj⟩ := fun k hk =>
            hmem k (by
              have := congrArg Fin.val hk
              simp only [witnessQubits, blockEmb_apply_val] at this
              omega)
          rw [glue_of_not _ _ _ hnot1, glue_of_not _ _ _ hnot2]
          rfl
      · have hnot : ∀ k : Fin w, Fin.castLEEmb hle k ≠ j := fun k hk => by
          have := congrArg Fin.val hk; simp at this; omega
        rw [glue_of_not _ _ _ hnot, dite_eq_left (not_lt.mp hj)]
        have hi : j.val - w < m := by omega
        have hjeq : w + (j.val - w) = j.val := by omega
        have h2 := hhigh (j.val - w) hi
        rw [hjeq, readBit_of_lt _ j.isLt,
          readBit_of_lt _ (by omega : ℓ + (j.val - w) < w + m)] at h2
        rw [show GateCode.classicalRun (copyWitnessGateCodes ℓ w m) s₀ j =
          GateCode.classicalRun (copyWitnessGateCodes ℓ w m) s₀ ⟨j.val, j.isLt⟩ from rfl, h2]
        dsimp only [s₀]
        have hk : witEmb ⟨j.val - w, hi⟩ = ⟨ℓ + (j.val - w), by omega⟩ :=
          Fin.ext (by simp [witEmb, blockEmb_apply_val]; omega)
        rw [← hk, glue_apply_emb]
    rw [hglue_eq, ← embedState_ket, Circuit.eval_mapWires_embedState]
    simp only [run, initialState, C, D, ℓ, w, embedState_ket]
  have hrun_psi :
      Circuit.eval C' (embedState witEmb (inputState (w + m) x) ψ') =
        ∑ y : Fin m → Bool,
          ψ'.ofLp y • embedState (Fin.castLEEmb hle)
            (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false)
            (V.run U x (ket y)) := by
    conv_lhs => rw [← sum_smul_ket ψ']
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, map_smul, hrun_ket]
  have hacc_eq :
      V.decohereWitness.acceptProb U x ψ =
        measureProb (Circuit.eval C' (embedState witEmb (inputState (w + m) x) ψ'))
          (accepting (w + m)) := by
    unfold acceptProb run initialState witnessQubits decohereWitness
    rfl
  rw [hacc_eq, hrun_psi]
  unfold measureProb
  have hterm (z : Fin (w + m) → Bool) :
      ‖(∑ y : Fin m → Bool,
        ψ'.ofLp y • embedState (Fin.castLEEmb hle)
          (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false)
          (V.run U x (ket y))).ofLp z‖ ^ 2 =
      ‖ψ'.ofLp (fun i : Fin m => z ⟨w + i.val, by omega⟩)‖ ^ 2 *
        ‖(V.run U x (ket (fun i : Fin m => z ⟨w + i.val, by omega⟩))).ofLp
          (z ∘ Fin.castLEEmb hle)‖ ^ 2 := by
    set yz : Fin m → Bool := fun i => z ⟨w + i.val, by omega⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single yz]
    · have hagree : AgreeOff (Fin.castLEEmb hle) z
          (fun j : Fin (w + m) => if h : w ≤ j.val then yz ⟨j.val - w, by omega⟩ else false) := by
        intro j hj
        have hjge : w ≤ j.val := by
          by_contra hlt
          exact hj ⟨j.val, not_le.mp hlt⟩ (Fin.ext rfl)
        simp only [dite_eq_left hjge, yz]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply, hagree, ↓reduceIte,
        norm_mul, mul_pow]
    · intro y _ hy
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply]
      have hdis : ¬AgreeOff (Fin.castLEEmb hle) z
          (fun j : Fin (w + m) => if h : w ≤ j.val then y ⟨j.val - w, by omega⟩ else false) := by
        intro hagree
        apply hy
        funext i
        have hnot : ∀ k : Fin w, Fin.castLEEmb hle k ≠ ⟨w + i.val, by omega⟩ := fun k hk => by
          have := congrArg Fin.val hk; simp at this; omega
        have := hagree ⟨w + i.val, by omega⟩ hnot
        simp only [show w ≤ w + i.val by omega, ↓reduceDIte, Nat.add_sub_cancel_left] at this
        exact this.symm
      rw [ite_eq_right hdis, mul_zero]
    · intro hmem; exact absurd (mem_univ yz) hmem
  simp only [hterm]
  let eqv := (Fin.appendEquiv (α := Bool) w m).symm
  have hwpos : 0 < w := hwf.width_pos
  have hsum_reindex :
      ∑ z ∈ accepting (w + m),
        ‖ψ'.ofLp (fun i : Fin m => z ⟨w + i.val, by omega⟩)‖ ^ 2 *
          ‖(V.run U x (ket (fun i : Fin m => z ⟨w + i.val, by omega⟩))).ofLp
            (z ∘ Fin.castLEEmb hle)‖ ^ 2 =
      ∑ p ∈ (accepting w) ×ˢ (univ : Finset (Fin m → Bool)),
        ‖ψ'.ofLp p.2‖ ^ 2 * ‖(V.run U x (ket p.2)).ofLp p.1‖ ^ 2 := by
    refine Finset.sum_bij (fun z _ => eqv z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_product, mem_univ, and_true, mem_accepting hwpos]
      have hz0 := (mem_accepting (by omega : 0 < w + m)).mp hz
      have h0eq : (Fin.castAdd m ⟨0, hwpos⟩ : Fin (w + m)) = ⟨0, by omega⟩ := Fin.ext rfl
      simpa only [eqv, Fin.appendEquiv_symm_apply, h0eq] using hz0
    · intro z₁ _ z₂ _ h
      exact eqv.injective h
    · intro ⟨u, y⟩ hp
      refine ⟨eqv.symm (u, y), ?_, eqv.apply_symm_apply (u, y)⟩
      simp only [Finset.mem_product, mem_univ, and_true, mem_accepting hwpos] at hp
      rw [mem_accepting (by omega : 0 < w + m)]
      have h0 : (Fin.appendEquiv w m (u, y)) ⟨0, by omega⟩ = u ⟨0, hwpos⟩ :=
        Fin.append_left u y ⟨0, hwpos⟩
      simpa only [eqv, Equiv.symm_symm] using h0.trans hp
    · intro z _
      have h1 : (eqv z).1 = z ∘ Fin.castLEEmb hle := by funext i; rfl
      have h2 : (eqv z).2 = fun i : Fin m => z ⟨w + i.val, by omega⟩ := by
        funext i; simp [eqv, Fin.natAdd]
      rw [h1, h2]
  rw [hsum_reindex, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  rfl

end UniformUnitaryOracleVerifierFamily

/-! ### Embedding classical language oracles as unitary oracles -/

/-- The `k`-qubit coherent XOR permutation induced by a classical language oracle `A`:
acts as the identity for `k < 2`, and for `k = a + 2` maps
`|q₀ … q_a, b⟩ ↦ |q₀ … q_a, b ^^ languageOracleBit A q⟩`. -/
@[expose] noncomputable def languageUnitaryPerm (A : Set (List Bool)) :
    (k : ℕ) → Equiv.Perm (Fin k → Bool)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | a + 2 =>
    let f : (Fin (a + 1) → Bool) → Bool := fun q => languageOracleBit A q
    let step : (Fin (a + 2) → Bool) → (Fin (a + 2) → Bool) := fun z =>
      Function.update z (Fin.last (a + 1)) (z (Fin.last (a + 1)) ^^ f (Fin.init z))
    have hinv : Function.Involutive step := fun z => by
      have hinit : Fin.init (step z) = Fin.init z := by
        funext i
        simp [step, Fin.init]
      funext j
      by_cases hj : j = Fin.last (a + 1)
      · subst hj
        simp only [step, Function.update_self, hinit]
        cases z (Fin.last (a + 1)) <;> cases f (Fin.init z) <;> rfl
      · simp [step, Function.update_of_ne hj]
    ⟨step, step, hinv, hinv⟩

/-- Coherent unitary oracle corresponding to a classical language oracle `A : Set (List Bool)`. -/
noncomputable def languageUnitaryOracle (A : Set (List Bool)) : UnitaryOracle :=
  fun k => Gate.ofPerm (languageUnitaryPerm A k)

@[simp] theorem languageUnitaryOracle_apply (A : Set (List Bool)) (k : ℕ) :
    languageUnitaryOracle A k = Gate.ofPerm (languageUnitaryPerm A k) := by
  unfold languageUnitaryOracle
  rfl

theorem languageUnitaryOracle_inv (A : Set (List Bool)) (k : ℕ) :
    (languageUnitaryOracle A k)⁻¹ = languageUnitaryOracle A k := by
  have hinv : Function.Involutive (languageUnitaryPerm A k) := by
    cases k with
    | zero => intro z; rfl
    | succ k' =>
      cases k' with
      | zero => intro z; rfl
      | succ a => exact (languageUnitaryPerm A (a + 2)).left_inv
  have hmul : languageUnitaryOracle A k * languageUnitaryOracle A k = 1 := by
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply]
    simp only [languageUnitaryOracle, Gate.ofPerm_apply]
    rw [Finset.sum_eq_single (languageUnitaryPerm A k x)]
    · rw [hinv x]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · intro z _ hz
      simp [hz]
    · intro hm; exact absurd (mem_univ _) hm
  exact inv_eq_of_mul_eq_one_right hmul

private def translateOracleInstructions (a b : ℕ) (codes : OracleCircuit) :
    UnitaryOracleCircuit :=
  codes.flatMap fun
    | .gate c => [.gate c]
    | .query =>
      if 0 < a ∧ 0 < b then
        [.query ⟨false, none, List.range (a + 1)⟩]
      else []

private theorem eval_languageUnitary_range {a b m : ℕ} (A : Set (List Bool))
    (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ m)
    (hwf : (UnitaryOracleQueryCode.mk false none (List.range (a + 1))).WellFormed m)
    (ψ : Qubits m) :
    ((UnitaryOracleQueryCode.mk false none (List.range (a + 1))).toPlacedGate
      (languageUnitaryOracle A) hwf).eval ψ =
      (xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval ψ := by
  conv_lhs => rw [← sum_smul_ket ψ]
  conv_rhs => rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => congrArg (ψ.ofLp z • ·) ?_
  have hxor : (xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval (ket z) =
      ket (Function.update z ⟨a, by omega⟩
        (z ⟨a, by omega⟩ ^^ languageOracleBit A (fun i : Fin a => z ⟨i.val, by omega⟩))) := by
    obtain ⟨⟨qr, y, w⟩, hz⟩ := (queryRegisters (Fin.castLEEmb hab)).symm.surjective z
    subst hz
    rw [xorQuery_eval_ket]
    congr 1
    funext j
    by_cases hj : j = ⟨a, by omega⟩
    · subst hj
      have hresp : (Fin.castLEEmb hab) (Fin.natAdd a ⟨0, hb⟩) = ⟨a, by omega⟩ := Fin.ext (by simp)
      rw [Function.update_self, ← hresp, queryRegisters_symm_response, queryRegisters_symm_response,
        Pi.add_apply, Bool.add_eq_xor, languageOracleTable]
      simp only [decide_true, Bool.true_and]
      congr 2
      funext i
      have hqi : (Fin.castLEEmb hab) (Fin.castAdd b i) = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [← hqi, queryRegisters_symm_query]
    · rw [Function.update_of_ne hj]
      by_cases hlt : j.val < a
      · have hqi : (Fin.castLEEmb hab) (Fin.castAdd b ⟨j.val, hlt⟩) = j := Fin.ext rfl
        rw [← hqi, queryRegisters_symm_query, queryRegisters_symm_query]
      · by_cases hlt2 : j.val < a + b
        · have hri : (Fin.castLEEmb hab) (Fin.natAdd a ⟨j.val - a, by omega⟩) = j :=
            Fin.ext (by simp; omega)
          have hne0 : j.val - a ≠ 0 := by
            intro h0
            apply hj
            apply Fin.ext
            dsimp only
            omega
          rw [← hri, queryRegisters_symm_response, queryRegisters_symm_response,
            Pi.add_apply, Bool.add_eq_xor, languageOracleTable]
          simp [hne0]
        · have hnot : ¬∃ i, Fin.castLEEmb hab i = j := by
            rintro ⟨i, hi⟩
            have := congrArg Fin.val hi; simp at this; omega
          rw [queryRegisters_symm_workspace _ _ _ _ j hnot,
            queryRegisters_symm_workspace _ _ _ _ j hnot]
  rw [hxor]
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  set emb := UnitaryOracleQueryCode.targetEmb hwf
  have hlen : (List.range (a' + 1 + 1)).length = a' + 2 := List.length_range
  have hgate_eval :
      ((UnitaryOracleQueryCode.mk false none (List.range (a' + 1 + 1))).toPlacedGate
        (languageUnitaryOracle A) hwf).eval (ket z) =
      ket ((splitEquiv emb).symm (languageUnitaryPerm A (List.range (a' + 1 + 1)).length (z ∘ emb),
        (splitEquiv emb z).2)) := by
    simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, languageUnitaryOracle_apply]
    exact PlacedGate.eval_ofPerm_ket _ emb z
  rw [hgate_eval]
  congr 1
  -- Evaluate `languageUnitaryPerm` on `List.range (a' + 2)` via `Fin.cast hlen`.
  have hperm_eq :
      ∀ (k : ℕ) (hk : k = a' + 2) (e : Fin k ↪ Fin m) (he : ∀ i : Fin k, (e i).val = i.val),
      (splitEquiv e).symm (languageUnitaryPerm A k (z ∘ e), (splitEquiv e z).2) =
        Function.update z ⟨a' + 1, by omega⟩
          (z ⟨a' + 1, by omega⟩ ^^
            languageOracleBit A (fun i : Fin (a' + 1) => z ⟨i.val, by omega⟩)) := by
    intro k hk e he
    subst hk
    have hlast : e (Fin.last (a' + 1)) = ⟨a' + 1, by omega⟩ := Fin.ext (he _)
    have hinit_eq : Fin.init (z ∘ e) = fun i : Fin (a' + 1) => z ⟨i.val, by omega⟩ := by
      funext i
      simp only [Fin.init, Function.comp_apply]
      exact congrArg z (Fin.ext (he i.castSucc))
    have hperm : languageUnitaryPerm A (a' + 2) (z ∘ e) =
        Function.update (z ∘ e) (Fin.last (a' + 1))
          (z ⟨a' + 1, by omega⟩ ^^
            languageOracleBit A (fun i : Fin (a' + 1) => z ⟨i.val, by omega⟩)) := by
      simp only [languageUnitaryPerm, Equiv.coe_fn_mk, hinit_eq, Function.comp_apply, hlast]
    rw [hperm, splitEquiv_symm_update, hlast]
  exact hperm_eq _ hlen emb fun i => by simp [emb, UnitaryOracleQueryCode.targetEmb]

private theorem translateOracleInstructions_eval {a b m : ℕ} (A : Set (List Bool))
    (hab : a + b ≤ m) (codes : OracleCircuit) (ψ : Qubits m) :
    Circuit.eval
      (UnitaryOracleCircuit.toCircuit m (languageUnitaryOracle A)
        (translateOracleInstructions a b codes)) ψ =
    Circuit.eval (OracleCircuit.toCircuit m (languageOracleTable A a b) codes) ψ := by
  induction codes generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate c =>
      simp only [translateOracleInstructions, List.flatMap_cons, List.singleton_append,
        UnitaryOracleCircuit.toCircuit, List.filterMap_cons, UnitaryOracleGateCode.toPlacedGate?,
        OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?]
      cases hc : PhaseGateCode.toPlacedGate? m c with
      | none => exact ih ψ
      | some pg =>
        simp only [Circuit.eval_cons]
        exact ih (pg.eval ψ)
    | query =>
      have hcons : translateOracleInstructions a b (.query :: gs) =
          (if 0 < a ∧ 0 < b then [.query ⟨false, none, List.range (a + 1)⟩] else []) ++
            translateOracleInstructions a b gs := rfl
      rw [hcons, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append]
      simp only [OracleCircuit.toCircuit, List.filterMap_cons, OracleGateCode.toPlacedGate?,
        hab, ↓reduceDIte, Circuit.eval_cons]
      by_cases hpos : 0 < a ∧ 0 < b
      · rw [ite_eq_left hpos]
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
          UnitaryOracleGateCode.toPlacedGate?]
        have hwf : (UnitaryOracleQueryCode.mk false none (List.range (a + 1))).WellFormed m :=
          ⟨List.nodup_range, fun w hw => by rw [List.mem_range] at hw; omega,
            fun _ hc => by cases hc⟩
        rw [dite_eq_left hwf, Circuit.eval_cons, Circuit.eval_nil,
          eval_languageUnitary_range A hpos.1 hpos.2 hab hwf ψ]
        exact ih ((xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval ψ)
      · rw [ite_eq_right hpos]
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil]
        have hid : (xorQuery (languageOracleTable A a b) (Fin.castLEEmb hab)).eval ψ = ψ := by
          have hzero : languageOracleTable A a b = fun _ _ => false := by
            funext q i
            by_cases hb : 0 < b
            · have ha0 : a = 0 := by omega
              subst ha0
              simp [languageOracleTable, languageOracleBit]
            · exact absurd i.isLt (by omega)
          rw [hzero]
          ext z
          obtain ⟨⟨q, y, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hab)).symm.surjective z
          rw [xorQuery_eval_apply]
          have : (y + fun _ => false) = y := by funext i; simp [Pi.add_apply, Bool.add_eq_xor]
          rw [this]
        rw [hid]
        exact ih ψ

private def UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily
    (F : UniformOracleCircuitFamily) : UniformUnitaryOracleVerifierFamily where
  description ℓ :=
    { width := (F.description 0 ℓ).width
      witnessLength := 0
      instructions :=
        ((List.range ℓ).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1)).map
            (fun g => .gate (false, g)) ++
          translateOracleInstructions (F.description 0 ℓ).queryWidth
            (F.description 0 ℓ).responseWidth (F.description 0 ℓ).instructions }
  computableInPolyTime_description := by
    open scoped OracleInputSize OracleCircuitDescription UnitaryOracleCircuitDescription in
    have hd := F.computableInPolyTime_description
    have hin : ComputableInPolyTime (fun ℓ : ℕ => OracleInputSize.mk 0 ℓ)
        encUnary encOracleInputSize := by fun_prop
    have hD : ComputableInPolyTime (fun ℓ => F.description 0 ℓ)
        encUnary encOracleCircuitDescription := hd.comp hin
    have hshift : ComputableInPolyTime
        (fun ℓ : ℕ => (List.range ℓ).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapWireCodes
      fun_prop
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode
      fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by
      fun_prop
    have hopt : ComputableInPolyTime
        (fun g : OracleGateCode => match g with | .gate c => some c | .query => none)
        encOracleGateCode (encOption encPhaseGateCode) :=
      ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
    have hstep : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × OracleGateCode =>
          (match p.2 with | .gate c => some c | .query => none).elim
            (if 0 < p.1.1 ∧ 0 < p.1.2 then
              [UnitaryOracleGateCode.query ⟨false, none, List.range (p.1.1 + 1)⟩]
            else [])
            (fun c => [UnitaryOracleGateCode.gate c]))
        (encProd (encProd encUnary encUnary) encOracleGateCode)
        (encList encUnitaryOracleGateCode) := by
      have hc1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × OracleGateCode => decide (0 < p.1.1))
          (encProd (encProd encUnary encUnary) encOracleGateCode) encBool :=
        ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod (by fun_prop))
      have hc2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × OracleGateCode => decide (0 < p.1.2))
          (encProd (encProd encUnary encUnary) encOracleGateCode) encBool :=
        ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod (by fun_prop))
      have hcond : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × OracleGateCode => decide (0 < p.1.1 ∧ 0 < p.1.2))
          (encProd (encProd encUnary encUnary) encOracleGateCode) encBool :=
        (hc1.ite hc2 (.const false)).of_enc_eq fun p => congrArg encBool (by
          by_cases h1 : 0 < p.1.1 <;> by_cases h2 : 0 < p.1.2 <;> simp [h1, h2])
      have hqcode : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × OracleGateCode =>
            [UnitaryOracleGateCode.query ⟨false, none, List.range (p.1.1 + 1)⟩])
          (encProd (encProd encUnary encUnary) encOracleGateCode)
          (encList encUnitaryOracleGateCode) := by
        open scoped UnitaryOracleQueryCode in
        fun_prop
      exact ComputableInPolyTime.optionElimWithInput
        (hopt.comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.ite_decide hcond hqcode (.const []))
        (by fun_prop)
    have htrans : ComputableInPolyTime
        (fun ℓ => translateOracleInstructions (F.description 0 ℓ).queryWidth
          (F.description 0 ℓ).responseWidth (F.description 0 ℓ).instructions)
        encUnary (encList encUnitaryOracleGateCode) := by
      have hfm : ComputableInPolyTime
          (fun ℓ => (F.description 0 ℓ).instructions.flatMap fun g =>
            (match g with | .gate c => some c | .query => none).elim
              (if 0 < (F.description 0 ℓ).queryWidth ∧ 0 < (F.description 0 ℓ).responseWidth then
                [UnitaryOracleGateCode.query ⟨false, none,
                  List.range ((F.description 0 ℓ).queryWidth + 1)⟩]
              else [])
              (fun c => [UnitaryOracleGateCode.gate c]))
          encUnary (encList encUnitaryOracleGateCode) :=
        ComputableInPolyTime.flatMapWith
          (f := fun p : (ℕ × ℕ) × OracleGateCode =>
            (match p.2 with | .gate c => some c | .query => none).elim
              (if 0 < p.1.1 ∧ 0 < p.1.2 then
                [UnitaryOracleGateCode.query ⟨false, none, List.range (p.1.1 + 1)⟩]
              else [])
              (fun c => [UnitaryOracleGateCode.gate c]))
          (par := fun ℓ => ((F.description 0 ℓ).queryWidth, (F.description 0 ℓ).responseWidth))
          (list := fun ℓ => (F.description 0 ℓ).instructions)
          hstep (by fun_prop) (by fun_prop)
      exact hfm.of_enc_eq fun ℓ => congrArg (encList encUnitaryOracleGateCode) (by
        unfold translateOracleInstructions
        congr 1
        funext g
        cases g <;> rfl)
    fun_prop
  wellFormed ℓ := by
    have hwf := F.wellFormed 0 ℓ
    have hle : ℓ + 1 ≤ (F.description 0 ℓ).width := by
      have h := hwf.input_le
      change 2 * 0 + 1 + ℓ + (F.description 0 ℓ).quantumInputWidth ≤ (F.description 0 ℓ).width at h
      omega
    refine ⟨F.width_zero_pos ℓ, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hgc
      rw [List.mem_reverse, List.mem_range] at hi
      exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hmem).2
    · obtain ⟨inst, hinst, hmem⟩ := List.mem_flatMap.mp hg
      have hinst_wf := hwf.instructions inst hinst
      cases inst with
      | gate c =>
        rw [List.mem_singleton.mp hmem]
        exact hinst_wf
      | query =>
        dsimp only at hmem
        split_ifs at hmem with hpos
        · rw [List.mem_singleton.mp hmem]
          refine ⟨List.nodup_range, fun w hw => ?_, fun _ hc => by cases hc⟩
          rw [List.mem_range] at hw
          have hq := hwf.query_le
          omega
        · simp at hmem

private theorem UniformUnitaryOracleVerifierFamily.witnessLength_ofOracleCircuitFamily
    (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description ℓ).witnessLength =
      0 := by
  unfold ofOracleCircuitFamily
  rfl

private theorem readBit_shiftInputRight {ℓ W : ℕ} (hW : ℓ + 1 ≤ W) (x : List Bool)
    (hx : x.length = ℓ) :
    GateCode.classicalRun
        ((List.range ℓ).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1))
        (inputState W x) = inputState W (false :: x) := by
  subst hx
  suffices ∀ (k : ℕ) (hk : k + 1 ≤ W) (X : Fin W → Bool), readBit X k = false →
      readBit (GateCode.classicalRun
        ((List.range k).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1)) X) 0 = false ∧
      (∀ j < k, readBit (GateCode.classicalRun
        ((List.range k).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1)) X) (j + 1) =
          readBit X j) ∧
      (∀ q > k, readBit (GateCode.classicalRun
        ((List.range k).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1)) X) q =
          readBit X q) by
    obtain ⟨h0, hlt, hgt⟩ := this x.length hW (inputState W x) (readBit_inputState_of_le le_rfl)
    refine funext_readBit fun q => ?_
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [h0, readBit_inputState hW 0]; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      by_cases hj : j < x.length
      · rw [hlt j hj, readBit_inputState (by omega) j, readBit_inputState hW (j + 1)]; rfl
      · rw [hgt (j + 1) (by omega), readBit_inputState_of_le (by omega),
          readBit_inputState_of_le (by simp; omega)]
  intro k hk X hzero
  induction k generalizing X with
  | zero =>
    exact ⟨hzero, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    have hsplit : (List.range (k + 1)).reverse.flatMap (fun i => GateCode.swapWireCodes i (i + 1)) =
        GateCode.swapWireCodes k (k + 1) ++
          (List.range k).reverse.flatMap (fun i => GateCode.swapWireCodes i (i + 1)) := by
      simp [List.range_succ]
    rw [hsplit, GateCode.classicalRun_append]
    set Y := GateCode.classicalRun (GateCode.swapWireCodes k (k + 1)) X
    have hYk : readBit Y k = false := by
      rw [GateCode.readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega) X, hzero]
    have hYk1 : readBit Y (k + 1) = readBit X k := by
      simp only [Y, GateCode.swapWireCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        List.all_cons, List.all_nil, Bool.and_true, show k < W by omega, show k + 1 < W by omega,
        show k + 1 ≠ k by omega, and_true, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.xor_false]
      cases readBit X k <;> cases readBit X (k + 1) <;> rfl
    have hYne (q : ℕ) (hqk : q ≠ k) (hqk1 : q ≠ k + 1) : readBit Y q = readBit X q :=
      GateCode.readBit_classicalRun_swapWireCodes_of_ne hqk hqk1 X
    obtain ⟨h0, hlt, hgt⟩ := ih (by omega) Y hYk
    refine ⟨h0, fun j hj => ?_, fun q hq => (hgt q (by omega)).trans (hYne q (by omega) (by omega))⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
    · exact (hlt j hjk).trans (hYne j (by omega) (by omega))
    · exact (hgt (j + 1) (by omega)).trans hYk1

private theorem description_ofOracleCircuitFamily (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    (UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description ℓ =
      { width := (F.description 0 ℓ).width
        witnessLength := 0
        instructions :=
          ((List.range ℓ).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1)).map
              (fun g => .gate (false, g)) ++
            translateOracleInstructions (F.description 0 ℓ).queryWidth
              (F.description 0 ℓ).responseWidth (F.description 0 ℓ).instructions } :=
  rfl

private theorem UniformUnitaryOracleVerifierFamily.acceptProb_ofOracleCircuitFamily
    (F : UniformOracleCircuitFamily) (A : Set (List Bool)) (x : List Bool)
    (y : Fin ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description
      x.length).witnessLength → Bool) :
    (UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).acceptProb
        (languageUnitaryOracle A) x (ket y) =
      F.languageAcceptProb A x := by
  let D := F.description 0 x.length
  have hwf := F.wellFormed 0 x.length
  have hle : x.length + 1 ≤ D.width := by
    have h := hwf.input_le
    change 2 * 0 + 1 + x.length + D.quantumInputWidth ≤ D.width at h
    omega
  have hshift_cl : GateCode.IsClassical D.width
      ((List.range x.length).reverse.flatMap fun i => GateCode.swapWireCodes i (i + 1)) := by
    intro g hg
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hg
    rw [List.mem_reverse, List.mem_range] at hi
    exact GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) g hmem
  have hglue : glue ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).witnessQubits
      x.length) y
      (inputState ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description
        x.length).width x) =
      inputState ((UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F).description
        x.length).width x := by
    funext j
    exact glue_of_not _ _ _ fun i => by
      have h0 : i.val < 0 := (witnessLength_ofOracleCircuitFamily F x.length) ▸ i.isLt
      exact absurd h0 (Nat.not_lt_zero _)
  rw [acceptProb, run, initialState, embedState_ket, hglue,
    UniformOracleCircuitFamily.languageAcceptProb_eq, F.languageRun_eq,
    description_ofOracleCircuitFamily]
  dsimp only
  rw [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode, Circuit.eval_ofCodes_ket hshift_cl,
    readBit_shiftInputRight hle x rfl,
    translateOracleInstructions_eval A hwf.query_le]

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {U : UnitaryOracle}

/-- **`QMA^U`**: decision problems verified by a polynomial-time uniform unitary-oracle quantum
verifier accepting a unit quantum witness state with completeness `2 / 3` and soundness `1 / 3`
[Aaronson and Kuperberg][AaronsonKuperberg2007], Section 2. -/
@[expose] def QMAWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, ∀ a,
    (a ∈ L → ∃ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 ∧ 2 / 3 ≤ V.acceptProb U (enc a) ψ) ∧
    (a ∉ L → ∀ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 → V.acceptProb U (enc a) ψ ≤ 1 / 3)}

/-- **`QCMA^U`**: decision problems verified by a polynomial-time uniform unitary-oracle quantum
verifier restricted to classical bitstring witnesses (supplied as computational basis states
`ket y`), with completeness `2 / 3` and soundness `1 / 3`
[Aaronson and Kuperberg][AaronsonKuperberg2007], Section 2. -/
@[expose] def QCMAWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, ∀ a,
    (a ∈ L → ∃ y : Fin (V.description (enc a).length).witnessLength → Bool,
        2 / 3 ≤ V.acceptProb U (enc a) (ket y)) ∧
    (a ∉ L → ∀ y : Fin (V.description (enc a).length).witnessLength → Bool,
        V.acceptProb U (enc a) (ket y) ≤ 1 / 3)}

/-- **`BQP^U`**: decision problems decided by a witness-free polynomial-time uniform unitary-oracle
quantum circuit family with bounded two-sided error `(2 / 3, 1 / 3)`. -/
@[expose] def BQPWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily,
    (∀ ℓ, (V.description ℓ).witnessLength = 0) ∧
    ∀ a,
      (a ∈ L → 2 / 3 ≤ V.acceptProb U (enc a) (ket fun _ => false)) ∧
      (a ∉ L → V.acceptProb U (enc a) (ket fun _ => false) ≤ 1 / 3)}

/-- **`BQP^U ⊆ QCMA^U`**: a witness-free verifier is a `QCMA^U` verifier with `0` witness bits. -/
theorem BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    BQPWithUnitaryOracle U enc ⊆ QCMAWithUnitaryOracle U enc := by
  rintro L ⟨V, hw, hV⟩
  refine ⟨V, fun a => ⟨fun ha => ⟨fun _ => false, (hV a).1 ha⟩, fun ha y => ?_⟩⟩
  have hy : y = fun _ => false := by
    funext i
    have h0 : i.val < 0 := hw (enc a).length ▸ i.isLt
    exact absurd h0 (Nat.not_lt_zero _)
  rw [hy]
  exact (hV a).2 ha

/-- **`QCMA^U ⊆ QMA^U`**: copying the classical witness bits onto fresh ancillas via CNOT gates
decoheres any quantum witness into a classical mixture of computational-basis witnesses,
preserving completeness on basis witnesses and preserving soundness on every unit quantum state. -/
theorem QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    QCMAWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracle U enc := by
  rintro L ⟨V, hV⟩
  refine ⟨V.decohereWitness, fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hV a).1 ha
    let y' : Fin (V.decohereWitness.description (enc a).length).witnessLength → Bool :=
      y ∘ Fin.cast (V.witnessLength_decohereWitness (enc a).length)
    refine ⟨ket y', norm_ket y', ?_⟩
    rw [V.acceptProb_decohereWitness, Finset.sum_eq_single y]
    · have hcomp : y ∘ Fin.cast (V.witnessLength_decohereWitness (enc a).length) = y' := rfl
      rw [hcomp, ket_apply, ite_eq_left rfl, norm_one, one_pow, one_mul]
      exact hy
    · intro z _ hzy
      have hne : z ∘ Fin.cast (V.witnessLength_decohereWitness (enc a).length) ≠ y' := by
        intro h
        apply hzy
        funext i
        exact congrFun h (Fin.cast (V.witnessLength_decohereWitness (enc a).length).symm i)
      rw [ket_apply, ite_eq_right hne, norm_zero, zero_pow two_ne_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  · rw [V.acceptProb_decohereWitness]
    let eqv : (Fin (V.description (enc a).length).witnessLength → Bool) ≃
        (Fin (V.decohereWitness.description (enc a).length).witnessLength → Bool) :=
      Equiv.arrowCongr
        (Fin.castOrderIso (V.witnessLength_decohereWitness (enc a).length)).symm.toEquiv
        (Equiv.refl Bool)
    calc
      ∑ y : Fin (V.description (enc a).length).witnessLength → Bool,
          ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness (enc a).length))‖ ^ 2 *
            V.acceptProb U (enc a) (ket y)
        ≤ ∑ y : Fin (V.description (enc a).length).witnessLength → Bool,
            ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness (enc a).length))‖ ^ 2 *
              (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ((hV a).2 ha y) (sq_nonneg _)
      _ = (∑ y : Fin (V.description (enc a).length).witnessLength → Bool,
            ‖ψ.ofLp (eqv y)‖ ^ 2) * (1 / 3 : ℝ) := (Finset.sum_mul ..).symm
      _ = (∑ z : Fin (V.decohereWitness.description (enc a).length).witnessLength → Bool,
            ‖ψ.ofLp z‖ ^ 2) * (1 / 3 : ℝ) :=
          congrArg (· * (1 / 3 : ℝ)) (Fintype.sum_equiv eqv _ _ fun _ => rfl)
      _ = 1 / 3 := by
        rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow, one_mul]

/-- **Classical language-oracle embedding (`BQP^A ⊆ BQP^{U_A}`)**: every uniform classical-oracle
quantum circuit family embeds into a witness-free unitary-oracle family querying
`languageUnitaryOracle A`. -/
theorem BQPWithOracle_subset_BQPWithUnitaryOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BQPWithOracle A enc ⊆ BQPWithUnitaryOracle (languageUnitaryOracle A) enc := by
  intro L hL
  obtain ⟨F, hF⟩ := mem_BQPWithOracle.mp hL
  refine ⟨UniformUnitaryOracleVerifierFamily.ofOracleCircuitFamily F,
    fun ℓ => UniformUnitaryOracleVerifierFamily.witnessLength_ofOracleCircuitFamily F ℓ,
    fun a => ?_⟩
  simpa only [UniformUnitaryOracleVerifierFamily.acceptProb_ofOracleCircuitFamily] using hF a

end Cslib.Complexity
