/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Quantum devices and quantum ports

The device layer of quantum UC executions. Wires are named by a type `W`. A device operation
`QOp W` is one `k`-qubit unitary, or one computational-basis measurement, of distinct wires
`Fin k ↪ W`. Embeddings are injective by type, so there are no malformed operations.

A quantum port of another machine is called with a query together with wires of the caller,
lent for the duration of the call (`QCall`). The lent wires may depend on the query: a call of
the query `q` lends `L q` wires. The callee acts on them as its own wires `L q`.

A quantum machine (`QMachine`, in `Quantum/Machine.lean`) is a `Machine` whose activations import
`QPorts W L Q`. Renaming the wires of a program is `relabelDevice` (for device programs) or
`relabel` (for programs that also call ports). The only interpreter is the existing
`ProbOracleComp.runWith`, against the device handler `qHandler`, which reuses the native
`DeviceState.evolve` (with `place`) and `DeviceState.measure`. Machine registers start in `|0⟩`:
`zeroExtend` appends fresh wires to a state.

The device laws rest on one principle: a map of device states that acts on the joint density
matrix by a trace-preserving map `Φ`, commuting with the active-register unitaries and with the
classical readout branches, commutes with the device handler. Two such maps are used: moving the
wires off an embedding into the reference (`QInit.reindex` along `QInit.wireSplit`), and
replacing the reference by `Unit`, keeping only the reduced state of the active register. The
device semantics is used only through the public laws `DeviceState.evolve_density`,
`DeviceState.evolve_serviceState`, `DeviceState.measure_bind`, `place_apply` and
`map_measureDensity_basis_apply`.

**Cost model.** Every device operation is one call, whatever its unitary. The budgets built on
these ports therefore bound calls, not time: they are query- and call-bounded notions.

## Main definitions

* `QAction`, `QOp`, `QDevice`, `QOp.map`: device operations on named wires.
* `QCall`, `QPorts`: quantum ports that lend wires, with lending depending on the query.
* `relabel`, `relabelDevice`: running quantum ports on other wires.
* `qHandler`, `jointHandler`: the device handlers over `DeviceState`.
* `QInit.reindex`, `QInit.Off`, `QInit.wireSplit`: moving wires between a register and its
  reference.
* `embedMatrix`, `zeroIndex`, `zeroExtend`, `noWires`: fresh wires in state `|0⟩`.
* `basis`: computational basis states, for computing executions on classical inputs.

## Main results

* `qHandler_map`: device naturality, an operation on the wires `ι` of a register is the same
  operation on those wires with the other wires moved into the reference.
* `runWith_relabelDevice`: the same for whole device programs.
* `runWith_reference`: the output law of a device program depends only on the reduced state of
  the wires (and the service state), not on the reference.
* `embedMatrix_isometry`, `zeroIndex_injective`: appending fresh wires is an isometry.
* `zeroExtend_basis`, `measure_basis`, `evolve_basis_ofPerm`: fresh wires, readouts and
  classical reversible gates on basis states.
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
@[expose, reducible] def QOp.map {W W' : Type} (f : W ↪ W') (op : QOp W) : QOp W' :=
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

variable {ιQ ιJ : Type} {W W' : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}

/-- The stateless machine running an actor's quantum ports on the wires `f` of a larger register.
Lent wires are renamed with the device. Classical ports `J` pass through unchanged. -/
@[expose] def relabel (f : W ↪ W') : Machine (QPorts W' L Q ⊕ₒ J) (QPorts W L Q ⊕ₒ J) where
  State := PUnit
  init := pure PUnit.unit
  handle
    | .inl (.inl op) => StateT.lift
        (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inl (op.map f))))
    | .inl (.inr ⟨q, e⟩) => StateT.lift
        (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inr ⟨q, e.trans f⟩)))
    | .inr j => StateT.lift (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inr j))

/-- Rename the device calls of a program that uses only a device. -/
@[expose] def relabelDevice {α : Type} (f : W ↪ W') (p : ProbOracleComp (QDevice W) α) :
    ProbOracleComp (QDevice W') α :=
  ProbOracleComp.simulate
    (fun (op : QOp W) => ProbOracleComp.query (spec := QDevice W') (op.map f)) p

/-! ### The device handler -/

/-- The device handler of an `N`-wire register entangled with a reference. It reuses the native
`DeviceState.evolve` with `place`, and `DeviceState.measure`. -/
@[expose] noncomputable def qHandler {N : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref] :
    (op : QOp (Fin N)) → StateT (DeviceState N Ref σ) PMF (QDevice (Fin N) op)
  | ⟨_, w, .unitary U⟩ => fun s => PMF.pure ((), s.evolve (place w U))
  | ⟨k, w, .measure⟩ => fun s => s.measure (Outcome := Fin k → Bool) (fun x => x ∘ w)

/-- The device of a register split into two blocks, the first block's wires first. -/
@[expose] noncomputable def jointHandler {a b : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (op : QOp (Fin a ⊕ Fin b)) : StateT (DeviceState (a + b) Ref σ) PMF (QDevice _ op) :=
  qHandler (op.map finSumFinEquiv.toEmbedding)

/-! ### Moving wires into the reference -/

namespace QInit

/-- Relabel the index of a joint state along an equivalence. -/
@[expose] def reindex {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R'] {σ : Type}
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    DeviceState k R' σ where
  density := s.density.submatrix e e
  isDensityMatrix :=
    ⟨s.isDensityMatrix.posSemidef.submatrix _,
      (e.sum_comp (fun p => s.density p p)).trans s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

/-- The wires off an embedding. -/
abbrev Off {k N : ℕ} (ι : Fin k ↪ Fin N) := {j : Fin N // ¬∃ i, ι i = j}

/-- Split a register into the wires of `ι` and the rest, and move the rest into the reference. -/
@[expose] noncomputable def wireSplit {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) :
    (Fin k → Bool) × ((Off ι → Bool) × R) ≃ (Fin N → Bool) × R :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (splitEquiv ι).symm (Equiv.refl R))

end QInit

/-! ### Device naturality -/

namespace DeviceLaws

open Matrix
open scoped Kronecker

/-- Supported continuations of equal laws agree when they agree pointwise. -/
private theorem bindOnSupport_congr {α β : Type*} {p q : PMF α} (h : p = q)
    {f : ∀ a ∈ p.support, PMF β} {g : ∀ a ∈ q.support, PMF β}
    (hfg : ∀ a (ha : a ∈ p.support) (hb : a ∈ q.support), f a ha = g a hb) :
    p.bindOnSupport f = q.bindOnSupport g := by
  subst h
  congr 1
  funext a ha
  exact hfg a ha ha

/-- Reindexing along an equivalence preserves the trace. -/
private theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β β ℂ)
    (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

/-- Conjugation commutes with reindexing along an equivalence. -/
private theorem densityConj_submatrix {α β : Type*} [Fintype α] [Fintype β] (A M : Matrix α α ℂ)
    (e : β ≃ α) :
    densityConj (A.submatrix e e) (M.submatrix e e) = (densityConj A M).submatrix e e := by
  rw [densityConj_apply, densityConj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv]

/-- A classical readout branch commutes with reindexing along an equivalence. -/
private theorem classicalDensityBranch_submatrix {α β A : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableEq A] (f : β → A) (y : A) (e : α ≃ β)
    (M : Matrix β β ℂ) :
    (classicalDensityBranch f y M).submatrix e e =
      classicalDensityBranch (f ∘ e) y (M.submatrix e e) := by
  ext i j
  simp only [submatrix_apply, classicalDensityBranch_apply, Function.comp_apply]

variable {σ : Type}

/-- A map of device states acting on densities by `Φ` commutes with a unitary, if `Φ` intertwines
the two conjugations. -/
private theorem evolve_map_of_density {m m' : ℕ} {R R' : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R']
    (V : unitaryGroup (Fin m → Bool) ℂ) (V' : unitaryGroup (Fin m' → Bool) ℂ)
    (Φ : Matrix ((Fin m → Bool) × R) ((Fin m → Bool) × R) ℂ →
      Matrix ((Fin m' → Bool) × R') ((Fin m' → Bool) × R') ℂ)
    (hconj : ∀ M, Φ (densityConj ((V : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ)) M) =
      densityConj ((V' : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R' R' ℂ)) (Φ M))
    (T : DeviceState m R σ → DeviceState m' R' σ) (hT : ∀ s, (T s).density = Φ s.density)
    (hTs : ∀ s, (T s).serviceState = s.serviceState) (s : DeviceState m R σ) :
    T (s.evolve V) = (T s).evolve V' := by
  apply DeviceState.ext
  · rw [hT, DeviceState.evolve_density, DeviceState.evolve_density, hconj, hT]
  · simp only [hTs, DeviceState.evolve_serviceState]

/-- A map of device states acting on densities by a trace-preserving, real-homogeneous `Φ` that
carries each readout branch of `read` to the branch of `read'` commutes with the readout. -/
private theorem measure_map_of_density {m m' : ℕ} {R R' O : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R'] [DecidableEq O]
    (read : (Fin m → Bool) → O) (read' : (Fin m' → Bool) → O)
    (Φ : Matrix ((Fin m → Bool) × R) ((Fin m → Bool) × R) ℂ →
      Matrix ((Fin m' → Bool) × R') ((Fin m' → Bool) × R') ℂ)
    (hsmul : ∀ (c : ℝ) M, Φ (c • M) = c • Φ M)
    (htrace : ∀ M, (Φ M).trace = M.trace)
    (hbranch : ∀ y M, Φ (classicalDensityBranch (read ∘ Prod.fst) y M) =
      classicalDensityBranch (read' ∘ Prod.fst) y (Φ M))
    (T : DeviceState m R σ → DeviceState m' R' σ) (hT : ∀ s, (T s).density = Φ s.density)
    (hTs : ∀ s, (T s).serviceState = s.serviceState) (s : DeviceState m R σ) :
    (s.measure read).map (fun p => (p.1, T p.2)) = (T s).measure read' := by
  have hl := DeviceState.measure_bind read s (fun y t => PMF.pure (y, T t))
  have hr := DeviceState.measure_bind read' (T s) (fun y t => PMF.pure (y, t))
  have hr' : ((T s).measure read').bind (fun p => PMF.pure (p.1, p.2)) = (T s).measure read' :=
    PMF.bind_pure _
  refine (hl.trans ?_).trans (hr.symm.trans hr')
  refine bindOnSupport_congr ?_ ?_
  · ext y
    rw [map_measureDensity_basis_apply, map_measureDensity_basis_apply, hT s, ← hbranch, htrace]
  · intro y _ _
    refine congrArg (fun t => PMF.pure (y, t)) (DeviceState.ext ?_ ?_)
    · simp only [hT]
      rw [← hbranch, normalizeDensity_apply, normalizeDensity_apply, hsmul, htrace]
    · simp only [hTs]

@[simp] private theorem reindex_density {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R']
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    (QInit.reindex e s).density = s.density.submatrix e e := rfl

/-- Reindexing back along the inverse equivalence recovers the state. -/
private theorem reindex_symm_reindex {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R']
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    QInit.reindex e.symm (QInit.reindex e s) = s := by
  apply DeviceState.ext
  · simp only [reindex_density, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  · rfl

/-- The inverse of `wireSplit` restricts a basis index to the wires of `ι` and to the others. -/
private theorem wireSplit_symm_apply {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) (x : Fin N → Bool)
    (r : R) :
    (QInit.wireSplit ι).symm (x, r) = (x ∘ ι, (fun j => x j.val, r)) := rfl

/-- **Placement along a composed embedding**: placing `U` on `w.trans ι` is placing it on `w`
with the wires off `ι` moved into the reference. -/
private theorem place_trans_kronecker_one {k' k N : ℕ} {R : Type} [DecidableEq R]
    (w : Fin k' ↪ Fin k) (ι : Fin k ↪ Fin N) (U : Gate k') :
    (place (w.trans ι) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ) =
      ((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ((QInit.Off ι → Bool) × R) _ ℂ)).submatrix
        (QInit.wireSplit ι).symm (QInit.wireSplit ι).symm := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  rw [submatrix_apply, wireSplit_symm_apply, wireSplit_symm_apply, kroneckerMap_apply,
    kroneckerMap_apply, place_apply, place_apply]
  have hiff : (∀ j, (¬∃ i, (w.trans ι) i = j) → x j = y j) ↔
      (∀ j, (¬∃ i, w i = j) → (x ∘ ι) j = (y ∘ ι) j) ∧
        ∀ j : QInit.Off ι, x j.val = y j.val := by
    constructor
    · intro h
      refine ⟨fun j hj => h (ι j) ?_, fun j => h j.val ?_⟩
      · rintro ⟨i, hi⟩
        exact hj ⟨i, ι.injective hi⟩
      · rintro ⟨i, hi⟩
        exact j.property ⟨w i, hi⟩
    · rintro ⟨h₂, h₃⟩ j hj
      by_cases hj' : ∃ i, ι i = j
      · obtain ⟨i, rfl⟩ := hj'
        exact h₂ i (fun ⟨i', hi'⟩ => hj ⟨i', congrArg ι hi'⟩)
      · exact h₃ ⟨j, hj'⟩
  by_cases h₁ : ∀ j, (¬∃ i, (w.trans ι) i = j) → x j = y j
  · obtain ⟨h₂, h₃⟩ := hiff.1 h₁
    have hoff : (fun j : QInit.Off ι => x j.val) = fun j => y j.val := funext h₃
    rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true h₂), hoff]
    by_cases hr : r = r'
    · subst hr
      simp only [Matrix.one_apply_eq]
      rfl
    · rw [Matrix.one_apply_ne hr, Matrix.one_apply_ne (fun h => hr (Prod.ext_iff.1 h).2),
        mul_zero, mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁), zero_mul]
    by_cases h₂ : ∀ j, (¬∃ i, w i = j) → (x ∘ ι) j = (y ∘ ι) j
    · have h₃ : ¬ ∀ j : QInit.Off ι, x j.val = y j.val := fun h₃ => h₁ (hiff.2 ⟨h₂, h₃⟩)
      rw [Matrix.one_apply_ne (fun h => h₃ (fun j => congrFun (Prod.ext_iff.1 h).1 j)),
        mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₂), zero_mul]

/-- The handler step behind `qHandler_map`, in the direction used by `runWith_map_state`. -/
private theorem qHandler_map_reindex {k N : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ι : Fin k ↪ Fin N) (op : QOp (Fin k))
    (t : DeviceState k ((QInit.Off ι → Bool) × Ref) σ) :
    (qHandler op t).map (fun p => (p.1, QInit.reindex (QInit.wireSplit ι).symm p.2)) =
      qHandler (op.map ι) (QInit.reindex (QInit.wireSplit ι).symm t) := by
  obtain ⟨k', w, a⟩ := op
  cases a with
  | unitary U =>
    have h := evolve_map_of_density (place w U) (place (w.trans ι) U)
      (fun M => M.submatrix (QInit.wireSplit ι).symm (QInit.wireSplit ι).symm)
      (fun M => by rw [place_trans_kronecker_one, densityConj_submatrix])
      (QInit.reindex (QInit.wireSplit ι).symm) (fun _ => rfl) (fun _ => rfl) t
    exact (PMF.pure_map _ _).trans (congrArg (fun t => PMF.pure ((), t)) h)
  | measure =>
    exact measure_map_of_density (O := Fin k' → Bool) (fun x => x ∘ w)
      (fun x => x ∘ (w.trans ι))
      (fun M => M.submatrix (QInit.wireSplit ι).symm (QInit.wireSplit ι).symm)
      (fun _ _ => rfl) (fun M => trace_submatrix_equiv M _)
      (fun y M => by rw [classicalDensityBranch_submatrix]; rfl)
      (QInit.reindex (QInit.wireSplit ι).symm) (fun _ => rfl) (fun _ => rfl) t

/-! ### Forgetting the reference -/

/-- The reduced state of the active register, as a density matrix with the trivial reference. -/
private noncomputable def reduceDensity {X R : Type} [Fintype R] (M : Matrix (X × R) (X × R) ℂ) :
    Matrix (X × Unit) (X × Unit) ℂ :=
  (partialTraceRight M).submatrix (Equiv.prodPUnit X) (Equiv.prodPUnit X)

private theorem reduceDensity_trace {X R : Type} [Fintype X] [Fintype R]
    (M : Matrix (X × R) (X × R) ℂ) : (reduceDensity M).trace = M.trace := by
  unfold reduceDensity
  rw [trace_submatrix_equiv, trace_partialTraceRight]

private theorem reduceDensity_smul {X R : Type} [Fintype R] (c : ℝ)
    (M : Matrix (X × R) (X × R) ℂ) : reduceDensity (c • M) = c • reduceDensity M := by
  ext i j
  simp [reduceDensity, partialTraceRight_apply, Finset.smul_sum]

private theorem reduceDensity_branch {X R A : Type} [Fintype X] [DecidableEq X] [Fintype R]
    [DecidableEq R] [DecidableEq A] (f : X → A) (y : A) (M : Matrix (X × R) (X × R) ℂ) :
    reduceDensity (classicalDensityBranch (f ∘ Prod.fst) y M) =
      classicalDensityBranch (f ∘ Prod.fst) y (reduceDensity M) := by
  ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
  simp only [reduceDensity, submatrix_apply, partialTraceRight_apply,
    classicalDensityBranch_apply, Function.comp_apply, Equiv.prodPUnit_apply]
  by_cases h : f x = y ∧ f x' = y <;> simp [h]

private theorem reduceDensity_densityConj {X R : Type} [Fintype X] [Fintype R] [DecidableEq R]
    (V : Matrix X X ℂ) (M : Matrix (X × R) (X × R) ℂ) :
    reduceDensity (densityConj (V ⊗ₖ (1 : Matrix R R ℂ)) M) =
      densityConj (V ⊗ₖ (1 : Matrix Unit Unit ℂ)) (reduceDensity M) := by
  have h1 : V ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      V.submatrix (Equiv.prodPUnit X) (Equiv.prodPUnit X) := by
    ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
    simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, submatrix_apply,
      Equiv.prodPUnit_apply]
  unfold reduceDensity
  rw [h1, densityConj_submatrix, densityConj_apply, densityConj_apply, conjTranspose_kronecker,
    conjTranspose_one, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]

/-- Forget the reference, keeping the reduced state of the active register. -/
private noncomputable def reduce {N : ℕ} {R : Type} [Fintype R] (s : DeviceState N R σ) :
    DeviceState N Unit σ where
  density := reduceDensity s.density
  isDensityMatrix :=
    ⟨(posSemidef_partialTraceRight s.isDensityMatrix.posSemidef).submatrix _,
      (reduceDensity_trace s.density).trans s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

/-- The handler commutes with forgetting the reference. -/
private theorem qHandler_reduce {N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (op : QOp (Fin N)) (s : DeviceState N R σ) :
    (qHandler op s).map (fun p => (p.1, reduce p.2)) = qHandler op (reduce s) := by
  obtain ⟨k, w, a⟩ := op
  cases a with
  | unitary U =>
    have h := evolve_map_of_density (place w U) (place w U)
      (reduceDensity (X := Fin N → Bool) (R := R)) (fun M => reduceDensity_densityConj _ M)
      (reduce (R := R)) (fun _ => rfl) (fun _ => rfl) s
    exact (PMF.pure_map _ _).trans (congrArg (fun t => PMF.pure ((), t)) h)
  | measure =>
    exact measure_map_of_density (O := Fin k → Bool) (fun x => x ∘ w) (fun x => x ∘ w)
      (reduceDensity (X := Fin N → Bool) (R := R)) reduceDensity_smul reduceDensity_trace
      (fun y M => reduceDensity_branch _ y M) (reduce (R := R)) (fun _ => rfl) (fun _ => rfl) s

end DeviceLaws

open DeviceLaws

/-- **Device naturality**: an operation on the wires `ι` of a register is the same operation on a
register of those wires whose reference also holds the other wires. -/
theorem qHandler_map {k N : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref] (ι : Fin k ↪ Fin N)
    (op : QOp (Fin k)) (s : DeviceState N Ref σ) :
    qHandler (op.map ι) s =
      (qHandler op (QInit.reindex (QInit.wireSplit ι) s)).map
        (fun p => (p.1, QInit.reindex (QInit.wireSplit ι).symm p.2)) := by
  have h := qHandler_map_reindex ι op (QInit.reindex (QInit.wireSplit ι) s)
  rw [reindex_symm_reindex] at h
  exact h.symm

/-- A device program run on the wires `ι` of a register is the same program run on those wires,
with the other wires in the reference. -/
theorem runWith_relabelDevice {k N : ℕ} {Ref σ α : Type} [Fintype Ref] [DecidableEq Ref]
    (ι : Fin k ↪ Fin N) (p : ProbOracleComp (QDevice (Fin k)) α) (s : DeviceState N Ref σ) :
    ProbOracleComp.runWith qHandler (relabelDevice ι p) s =
      (ProbOracleComp.runWith qHandler p (QInit.reindex (QInit.wireSplit ι) s)).map
        (fun x => (x.1, QInit.reindex (QInit.wireSplit ι).symm x.2)) := by
  have hsim : ProbOracleComp.runWith qHandler (relabelDevice ι p) s =
      ProbOracleComp.runWith (fun (op : QOp (Fin k)) =>
        (qHandler (op.map ι) : StateT (DeviceState N Ref σ) PMF (QDevice (Fin k) op))) p s := by
    refine (ProbOracleComp.runWith_simulate (spec' := QDevice (Fin k)) qHandler
      (fun op => ProbOracleComp.query (spec := QDevice (Fin N)) (op.map ι)) p s).trans ?_
    congr 1
    funext op t
    exact ProbOracleComp.runWith_query _ _ _
  rw [hsim]
  have h := ProbOracleComp.runWith_map_state qHandler
    (fun (op : QOp (Fin k)) =>
      (qHandler (op.map ι) : StateT (DeviceState N Ref σ) PMF (QDevice (Fin k) op)))
    (QInit.reindex (QInit.wireSplit ι).symm) (fun op t => qHandler_map_reindex ι op t) p
    (QInit.reindex (QInit.wireSplit ι) s)
  rw [reindex_symm_reindex] at h
  exact h.symm

/-- **The reference is unobservable**: the output law of a device program depends only on the
reduced state of the wires and on the service state. In particular a product reference factor, or
a reindexing of the reference, changes nothing. -/
theorem runWith_reference {N : ℕ} {R₁ R₂ σ α : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂]
    [DecidableEq R₂] (p : ProbOracleComp (QDevice (Fin N)) α) (s₁ : DeviceState N R₁ σ)
    (s₂ : DeviceState N R₂ σ) (hρ : partialTraceRight s₁.density = partialTraceRight s₂.density)
    (hσ : s₁.serviceState = s₂.serviceState) :
    (ProbOracleComp.runWith qHandler p s₁).map Prod.fst =
      (ProbOracleComp.runWith qHandler p s₂).map Prod.fst := by
  have h (R : Type) [Fintype R] [DecidableEq R] (s : DeviceState N R σ) :
      (ProbOracleComp.runWith qHandler p s).map Prod.fst =
        (ProbOracleComp.runWith qHandler p (reduce s)).map Prod.fst := by
    rw [← ProbOracleComp.runWith_map_state qHandler qHandler reduce
      (fun op t => qHandler_reduce op t) p s, PMF.map_comp]
    rfl
  rw [h R₁ s₁, h R₂ s₂]
  have hred : reduce s₁ = reduce s₂ := by
    apply DeviceState.ext
    · change reduceDensity s₁.density = reduceDensity s₂.density
      unfold reduceDensity
      rw [hρ]
    · exact hσ
  rw [hred]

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

/-- The state of no wires, with the trivial reference: the initial state of an environment that
has no wires. -/
@[expose] noncomputable def noWires : DeviceState 0 Unit Unit :=
  ⟨1, ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩, ()⟩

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

/-- **A classical reversible gate on a basis state**: a placed permutation gate sends the basis
state `x` to the basis state `y` whose bits on the gate's wires are the permuted bits of `x` there,
and which agrees with `x` elsewhere. -/
theorem evolve_basis_ofPerm {N k : ℕ} (w : Fin k ↪ Fin N) (σ : Equiv.Perm (Fin k → Bool))
    (x y : Fin N → Bool) (hy : ∀ i, y (w i) = σ (x ∘ w) i)
    (hoff : ∀ j, (¬∃ i, w i = j) → y j = x j) :
    (basis x).evolve (place w (Gate.ofPerm σ)) = basis y := by
  have hy' : (splitEquiv w).symm (σ (x ∘ w), (splitEquiv w x).2) = y := by
    funext j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [splitEquiv_symm_apply_wire, hy]
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, hoff j hj, splitEquiv_apply_snd]
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    simp only [basis]
    rw [← prodState_ket x (), densityConj_kronecker_pureState, ← prodState_ket y ()]
    congr 2
    rw [← hy', ← PlacedGate.eval_ofPerm_ket σ w x]
    rfl
  · rfl

end Cslib.Crypto.Protocols.UC.Quantum
