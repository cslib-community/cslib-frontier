/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-!
# Quantum devices and quantum ports

The device layer of quantum UC executions. Wires are named by a type `W`. A device operation
`QOp W` is one `k`-qubit unitary, or one computational-basis measurement, of distinct wires
`Fin k ↪ W`. Embeddings are injective by type, so there are no malformed operations.

A quantum port of another machine is called with a query together with wires of the caller,
lent for the duration of the call (`QCall`). The lent wires may depend on the query: a call of
the query `q` lends `L q` wires. The callee acts on them as its own wires `L q`.

A quantum machine (`QMachine`, in `CslibFrontier.Crypto.Protocols.UC.Quantum.Machine`) is a
`Machine` whose activations import `QPorts W L Q`. The only interpreter is the existing
`ProbOracleComp.runWith`, against the device handler `qHandler`, which reuses the native
`DeviceState.evolve` (with `place`) and `DeviceState.measure`. Machine registers start in `|0⟩`:
`zeroExtend` appends fresh wires to a state.

**Cost model.** Every device operation is one call, whatever its unitary. The budgets built on
these ports therefore bound calls, not time: they are query- and call-bounded notions.

## Main definitions

* `QAction`, `QOp`, `QDevice`, `QOp.map`: device operations on named wires.
* `QCall`, `QPorts`: quantum ports that lend wires, with lending depending on the query.
* `qHandler`: the device handler over `DeviceState`.
* `embedMatrix`, `zeroIndex`, `zeroExtend`: fresh wires in state `|0⟩`.
* `basis`: computational basis states, for computing executions on classical inputs.

## Main results

* `embedMatrix_isometry`, `zeroIndex_injective`: appending fresh wires is an isometry.
* `zeroExtend_basis`, `measure_basis`, `place_ofPerm_ket`, `evolve_basis_ofPerm`: fresh wires,
  readouts and classical reversible gates on basis states.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder

/-! ### Device operations and quantum ports -/

/-- What one device operation does to its `k` wires. One operation is one call of the device,
whatever its unitary: budgets over device calls are not time bounds. -/
inductive QAction (k : ℕ) : Type where
  /-- Apply an arbitrary `k`-qubit unitary, as one call. -/
  | unitary (U : Gate k)
  /-- Measure the `k` wires in the computational basis. -/
  | measure

/-- A unitary returns nothing; a measurement returns its `k` outcome bits. It is reducible, so the
reply type of a concrete operation is reducibly `Unit` or `Fin k → Bool`, and lemmas about readouts
apply to device replies without unfolding. -/
abbrev QAction.Reply {k : ℕ} : QAction k → Type
  | .unitary _ => Unit
  | .measure => Fin k → Bool

/-- One operation on distinct wires of a register whose wires are named by `W`. -/
structure QOp (W : Type) : Type where
  /-- Number of wires acted on. -/
  arity : ℕ
  /-- The wires, in order. -/
  wires : Fin arity ↪ W
  /-- The operation. -/
  action : QAction arity

/-- The device port of a register with wires `W`. -/
abbrev QDevice (W : Type) : QOp W → Type := fun op => op.action.Reply

/-- Rename the wires of an operation. The reply type is unchanged definitionally, and the
definition is reducible, so `QDevice W' (op.map f)` and `QDevice W op` unify. -/
abbrev QOp.map {W W' : Type} (f : W ↪ W') (op : QOp W) : QOp W' :=
  ⟨op.arity, op.wires.trans f, op.action⟩

/-- The caller's view of a quantum port `Q` whose call of the query `q` lends `L q` wires: a query
`q` of `Q` with the caller's wires `e : L q ↪ W`. The reply is `Q`'s classical reply. -/
abbrev QCall {ι : Type} (W : Type) (L : ι → Type) (Q : ι → Type) :
    (Σ q : ι, L q ↪ W) → Type :=
  fun p => Q p.1

/-- The quantum ports of an actor with wires `W`: its device, and one quantum port `Q` of another
machine whose call of `q` lends `L q` wires. -/
abbrev QPorts {ι : Type} (W : Type) (L : ι → Type) (Q : ι → Type) :=
  QDevice W ⊕ₒ QCall W L Q

/-! ### The device handler -/

/-- The device handler of an `N`-wire register entangled with a reference. It reuses the native
`DeviceState.evolve` with `place`, and `DeviceState.measure`. -/
@[expose] noncomputable def qHandler {N : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref] :
    (op : QOp (Fin N)) → StateT (DeviceState N Ref σ) PMF (QDevice (Fin N) op)
  | ⟨_, w, .unitary U⟩ => fun s => PMF.pure ((), s.evolve (place w U))
  | ⟨k, w, .measure⟩ => fun s => s.measure (Outcome := Fin k → Bool) (fun x => x ∘ w)

/-! ### Fresh wires in state `|0⟩` -/

/-- The `0/1` matrix sending the basis vector of `x` to that of `f x`. -/
@[expose] def embedMatrix {X Y : Type} [DecidableEq Y] (f : X → Y) : Matrix Y X ℂ :=
  fun y x => if y = f x then 1 else 0

open Matrix in
/-- The matrix of an injective map is an isometry. -/
theorem embedMatrix_isometry {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) : (embedMatrix f)ᴴ * embedMatrix f = 1 := by
  ext x x'
  simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp [hf.eq_iff]

/-- Append `b` wires in state `0` to a basis index. -/
@[expose] def zeroIndex {a : ℕ} (b : ℕ) (x : Fin a → Bool) : Fin (a + b) → Bool :=
  Fin.append x fun _ => false

/-- Appending wires in state `0` is injective. -/
theorem zeroIndex_injective {a : ℕ} (b : ℕ) : Function.Injective (zeroIndex (a := a) b) :=
  fun x y h => funext fun i => by simpa [zeroIndex] using congrFun h (Fin.castAdd b i)

/-- `ρ ⊗ |0^b⟩⟨0^b|`: the state `ρ` of `a` wires, with `b` fresh wires in state `|0⟩` after them,
as the conjugation of `ρ` by the isometry `zeroIndex b`. Machine registers start this way. -/
@[expose] noncomputable def zeroExtend {a : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState a Ref Unit) (b : ℕ) : DeviceState (a + b) Ref Unit where
  density := densityConj (embedMatrix (Prod.map (zeroIndex b) (id : Ref → Ref))) ρ.density
  isDensityMatrix := ρ.isDensityMatrix.densityConj
    (embedMatrix_isometry ((zeroIndex_injective b).prodMap Function.injective_id))
  serviceState := ()

/-- Appending wires in state `0` to wires in state `0`. -/
@[simp] theorem zeroIndex_zeros {a : ℕ} (b : ℕ) :
    zeroIndex (a := a) b (fun _ => false) = fun _ => false := by
  funext i
  induction i using Fin.addCases <;> simp [zeroIndex]

/-! ### Basis states -/

/-- The computational basis state `|x⟩` of `N` wires, with the trivial reference. -/
@[expose] noncomputable def basis {N : ℕ} (x : Fin N → Bool) : DeviceState N Unit Unit :=
  ⟨pureState (ket (x, ())), isDensityMatrix_pureState (norm_ket _), ()⟩

/-- Appending fresh wires to a basis state gives the basis state with zeros appended. -/
@[simp] theorem zeroExtend_basis {a : ℕ} (x : Fin a → Bool) (b : ℕ) :
    zeroExtend (basis x) b = basis (zeroIndex b x) := by
  apply DeviceState.ext
  · change densityConj _ (pureState _) = pureState _
    rw [densityConj_pureState]
    congr 1
    ext ⟨u, ⟨⟩⟩
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      embedMatrix, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Prod.map_apply, id_eq]
  · rfl

/-- **Reading out a basis state** returns the readout of its bits with certainty, and leaves the
state unchanged. -/
@[simp] theorem measure_basis {N : ℕ} {O : Type} [DecidableEq O] (x : Fin N → Bool)
    (read : (Fin N → Bool) → O) : (basis x).measure read = PMF.pure (read x, basis x) := by
  apply DeviceState.measure_eq_pure_of_branch
  ext ⟨u, _⟩ ⟨v, _⟩
  rw [classicalDensityBranch_apply]
  simp only [basis, pureState_apply, ket_apply, Function.comp_apply, Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

/-- **A classical reversible gate on a basis vector**: a placed permutation gate sends the basis
vector of `x` to that of `y`, whose bits on the gate's wires are the permuted bits of `x` there,
and which agrees with `x` elsewhere. -/
theorem place_ofPerm_ket {N k : ℕ} (w : Fin k ↪ Fin N) (σ : Equiv.Perm (Fin k → Bool))
    (x y : Fin N → Bool) (hy : ∀ i, y (w i) = σ (x ∘ w) i)
    (hoff : ∀ j, (¬∃ i, w i = j) → y j = x j) :
    (place w (Gate.ofPerm σ) : Matrix _ _ ℂ).toEuclideanLin (ket x) = ket y := by
  have hy' : (splitEquiv w).symm (σ (x ∘ w), (splitEquiv w x).2) = y := by
    funext j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [splitEquiv_symm_apply_wire, hy]
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, hoff j hj, splitEquiv_apply_snd]
  rw [← hy', ← PlacedGate.eval_ofPerm_ket σ w x]
  rfl

/-- **A classical reversible gate on a basis state**: `place_ofPerm_ket`, on the device state of a
basis vector. -/
theorem evolve_basis_ofPerm {N k : ℕ} (w : Fin k ↪ Fin N) (σ : Equiv.Perm (Fin k → Bool))
    (x y : Fin N → Bool) (hy : ∀ i, y (w i) = σ (x ∘ w) i)
    (hoff : ∀ j, (¬∃ i, w i = j) → y j = x j) :
    (basis x).evolve (place w (Gate.ofPerm σ)) = basis y := by
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    simp only [basis]
    rw [← prodState_ket x (), densityConj_kronecker_pureState, ← prodState_ket y ()]
    congr 2
    exact place_ofPerm_ket w σ x y hy hoff
  · rfl

end Cslib.Crypto.Protocols.UC.Quantum
