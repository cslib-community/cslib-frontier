/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Game
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Pure-state semantics of closed quantum runs

A closed run is `ProbOracleComp.runWith (closedHandler V) Y s`: a program `Y` over the device of
a register with wires `V` (`ClosedPorts V`), run from a device state `s`, whose density matrix lives
on the register and an untouched reference `Ref`. `QMachine.run` is such a run. This module gives
its pure-state picture, with no oracle and no protocol in it.

**Histories and Kraus operators.** A program is a finite tree of samples, unitaries,
computational-basis measurements and returns. A history `h : History Y` is the list of sample and
measurement outcomes along one branch, in order; a unitary records nothing. Each history has

* a Kraus operator `History.kraus Y h`, the product (latest first) of the placed unitaries and the
  outcome projectors along it: a matrix on the register, defined by recursion on the program, so
  that each unitary appears as a literal factor (`History.kraus_unitary`);
* a weight `History.weight Y h`, the probability of its samples;
* an output `History.output Y h`, the value returned at its leaf.

**The path form.** The law of the output of a closed run from `ρ` gives `b` the mass
`∑ h, [output h = b] · weight h · tr ((K_h ⊗ 1) ρ (K_h ⊗ 1)ᴴ)`
(`map_fst_runWith_closedHandler_apply`), and from a unit vector `ψ` the mass
`∑ h, [output h = b] · weight h · ‖(K_h ⊗ 1) ψ‖²` (`map_fst_runWith_closedHandler_pure_apply`).
The weighted squared norms add up to `‖ψ‖²` (`History.sum_weight_mul_norm_sq`). Comparing two
programs of the same shape that differ in some unitaries, for example oracle gates `O_H` and
`O_{H'}`, reduces to comparing the products `K_h`, factor by factor.

**Mixed initial states.** The output law is affine in the initial density matrix
(`map_fst_runWith_closedHandler_mixture`, `QMachine.run_mixture`). Every device state is a finite
mixture of pure states, by the spectral decomposition of its density matrix
(`exists_density_eq_sum_pureDeviceState`), so a bound on runs from every pure state is a bound on
runs from every state (`map_fst_runWith_closedHandler_of_pure`,
`advantage_runWith_closedHandler_le_of_pure`, `QMachine.advantage_run_le_of_pure`). The reduction
uses the spectral decomposition, not a purification: it needs no reference register beyond `Ref`,
and the runs from the pure states are runs of the same programs on the same device.

## Main definitions

* `ClosedPorts`: the ports of a closed register, which `closedHandler` answers.
* `History`, `History.kraus`, `History.weight`, `History.output`: the classical histories of a
  closed program, with their Kraus operators, sample weights and outputs.
* `pureDeviceState`: the device state `|ψ⟩⟨ψ|` of a unit vector.

## Main results

* `map_fst_runWith_closedHandler_apply`: the path form of a closed run from a density matrix.
* `map_fst_runWith_closedHandler_pure_apply`: the path form from a pure state.
* `History.sum_weight_mul_trace`, `History.sum_weight_mul_norm_sq`: the Kraus operators of a
  program, weighted by their samples, preserve the trace and the squared norm.
* `map_fst_runWith_closedHandler_mixture`, `QMachine.run_mixture`: closed runs are affine in the
  initial density matrix.
* `exists_density_eq_sum_pureDeviceState`: every device state is a finite mixture of pure states.
* `map_fst_runWith_closedHandler_eq_bind_pure`, `map_fst_runWith_closedHandler_of_pure`,
  `QMachine.run_eq_bind_pure`: closed runs from any state are mixtures of runs from pure states.
* `advantage_runWith_closedHandler_le_of_pure`, `QMachine.advantage_run_le_of_pure`: a
  distinguishing bound from every pure state holds from every state.
-/


public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Matrix
open scoped ENNReal NNReal Kronecker ComplexOrder

/-- A call followed by a continuation is a node of the program tree. Rewriting with this puts a
program written in `do` notation in the form that the equations of `History` apply to. -/
theorem _root_.Cslib.ProbOracleComp.query_bind_eq_liftBind {Query : Type} {spec : Query → Type}
    {β : Type} (q : Query) (cont : spec q → ProbOracleComp spec β) :
    ProbOracleComp.query q >>= cont =
      (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp spec β) :=
  rfl

/-- A call alone is a node of the program tree whose continuation returns the reply. -/
theorem _root_.Cslib.ProbOracleComp.query_eq_liftBind {Query : Type} {spec : Query → Type}
    (q : Query) :
    ProbOracleComp.query (spec := spec) q =
      (PFunctor.FreeM.liftBind (Sum.inr q) PFunctor.FreeM.pure : ProbOracleComp spec (spec q)) :=
  rfl

/-- The ports of a closed register with wires `V`: its device, and no other port. `closedHandler V`
answers them. -/
abbrev ClosedPorts (V : Type) : (QOp V ⊕ (Σ g : Empty, (fun _ : Empty => Empty) g ↪ V)) → Type :=
  QPorts V (fun _ : Empty => Empty) OracleSpec.empty

variable {V α : Type}

/-! ### Classical histories -/

/-- The classical histories of a closed program: the outcomes of its samples and of its
measurements along one branch of its tree, in order. A unitary records nothing. -/
@[expose] def History : ProbOracleComp (ClosedPorts V) α → Type
  | .pure _ => Unit
  | .liftBind (.inl n) cont => Σ i : Fin (n + 1), History (cont i)
  | .liftBind (.inr (.inl ⟨_, _, .unitary _⟩)) cont => History (cont ())
  | .liftBind (.inr (.inl ⟨k, _, .measure⟩)) cont => Σ x : Fin k → Bool, History (cont x)
  | .liftBind (.inr (.inr ⟨g, _⟩)) _ => g.elim

/-- A closed program has finitely many histories. -/
instance History.instFintype : (Y : ProbOracleComp (ClosedPorts V) α) → Fintype (History Y)
  | .pure _ => inferInstanceAs (Fintype Unit)
  | .liftBind (.inl n) cont =>
    have := fun i => History.instFintype (cont i)
    inferInstanceAs (Fintype (Σ i : Fin (n + 1), History (cont i)))
  | .liftBind (.inr (.inl ⟨_, _, .unitary _⟩)) cont => History.instFintype (cont ())
  | .liftBind (.inr (.inl ⟨k, _, .measure⟩)) cont =>
    have := fun x => History.instFintype (cont x)
    inferInstanceAs (Fintype (Σ x : Fin k → Bool, History (cont x)))
  | .liftBind (.inr (.inr ⟨g, _⟩)) _ => g.elim

/-- The value a closed program returns along a history. -/
@[expose] def History.output : (Y : ProbOracleComp (ClosedPorts V) α) → History Y → α
  | .pure a, _ => a
  | .liftBind (.inl _) cont, ⟨i, h⟩ => History.output (cont i) h
  | .liftBind (.inr (.inl ⟨_, _, .unitary _⟩)) cont, h => History.output (cont ()) h
  | .liftBind (.inr (.inl ⟨_, _, .measure⟩)) cont, ⟨x, h⟩ => History.output (cont x) h
  | .liftBind (.inr (.inr ⟨g, _⟩)) _, _ => g.elim

/-- The probability of the samples along a history: `1 / (n + 1)` for each uniform sample of
`Fin (n + 1)`. -/
@[expose] noncomputable def History.weight : (Y : ProbOracleComp (ClosedPorts V) α) → History Y → ℝ
  | .pure _, _ => 1
  | .liftBind (.inl n) cont, ⟨i, h⟩ => ((n : ℝ) + 1)⁻¹ * History.weight (cont i) h
  | .liftBind (.inr (.inl ⟨_, _, .unitary _⟩)) cont, h => History.weight (cont ()) h
  | .liftBind (.inr (.inl ⟨_, _, .measure⟩)) cont, ⟨x, h⟩ => History.weight (cont x) h
  | .liftBind (.inr (.inr ⟨g, _⟩)) _, _ => g.elim

/-- The Kraus operator of a history: the product, latest first, of the unitaries and of the
computational-basis projectors of the measurement outcomes along it, placed on the register
`Fin (Wires.card V)` as `closedHandler` places them. A sample contributes no factor; its
probability is in `History.weight`. -/
@[expose] noncomputable def History.kraus [Wires V] :
    (Y : ProbOracleComp (ClosedPorts V) α) → History Y →
      Matrix (Fin (Wires.card V) → Bool) (Fin (Wires.card V) → Bool) ℂ
  | .pure _, _ => 1
  | .liftBind (.inl _) cont, ⟨i, h⟩ => History.kraus (cont i) h
  | .liftBind (.inr (.inl ⟨_, w, .unitary U⟩)) cont, h =>
    History.kraus (cont ()) h *
      (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ)
  | .liftBind (.inr (.inl ⟨_, w, .measure⟩)) cont, ⟨x, h⟩ =>
    History.kraus (cont x) h *
      outcomeProjection (fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) x
  | .liftBind (.inr (.inr ⟨g, _⟩)) _, _ => g.elim

namespace History

/-! #### The equations of each kind of step

These are stated on the nodes `PFunctor.FreeM.pure` and `PFunctor.FreeM.liftBind` of the program
tree, which `simp` rewrites to `pure` and `PFunctor.FreeM.lift _ >>= _`. They are therefore not
`simp` lemmas: use them by name, after rewriting a `do` program with
`ProbOracleComp.query_bind_eq_liftBind` and `ProbOracleComp.query_eq_liftBind`. -/

section Steps

variable {M : Type*} [AddCommMonoid M]

/-- A returned value has one history. -/
theorem sum_pure (a : α)
    (f : History (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) → M) :
    ∑ h, f h = f () :=
  (Fintype.sum_equiv (Equiv.refl _) f (fun h : Unit => f h) fun _ => rfl).trans
    (Fintype.sum_unique (ι := Unit) _)

/-- The histories of a sample followed by `cont` are an outcome `i` and a history of `cont i`. -/
theorem sum_sample (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ClosedPorts V) α)
    (f : History (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp (ClosedPorts V) α) →
      M) :
    ∑ h, f h = ∑ i, ∑ h : History (cont i), f ⟨i, h⟩ :=
  (Fintype.sum_equiv (Equiv.refl _) f (fun h : (Σ i : Fin (n + 1), History (cont i)) => f h)
    fun _ => rfl).trans (Fintype.sum_sigma _)

/-- A unitary adds nothing to the histories. -/
theorem sum_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α)
    (f : History (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) → M) :
    ∑ h, f h = ∑ h : History (cont ()), f h :=
  Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl

/-- The histories of a measurement followed by `cont` are an outcome `x` and a history of
`cont x`. -/
theorem sum_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (f : History (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) → M) :
    ∑ h, f h = ∑ x : Fin k → Bool, ∑ h : History (cont x), f ⟨x, h⟩ :=
  (Fintype.sum_equiv (Equiv.refl _) f (fun h : (Σ x : Fin k → Bool, History (cont x)) => f h)
    fun _ => rfl).trans (Fintype.sum_sigma _)

theorem output_pure (a : α) :
    History.output (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () = a :=
  rfl

theorem output_sample (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ClosedPorts V) α)
    (i : Fin (n + 1)) (h : History (cont i)) :
    History.output (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp (ClosedPorts V) α)
      ⟨i, h⟩ = History.output (cont i) h :=
  rfl

theorem output_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : History (cont ())) :
    History.output (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h = History.output (cont ()) h :=
  rfl

theorem output_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α) (x : Fin k → Bool)
    (h : History (cont x)) :
    History.output (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ = History.output (cont x) h :=
  rfl

theorem weight_pure (a : α) :
    History.weight (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () = 1 :=
  rfl

theorem weight_sample (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ClosedPorts V) α)
    (i : Fin (n + 1)) (h : History (cont i)) :
    History.weight (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp (ClosedPorts V) α)
      ⟨i, h⟩ = ((n : ℝ) + 1)⁻¹ * History.weight (cont i) h :=
  rfl

theorem weight_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : History (cont ())) :
    History.weight (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h = History.weight (cont ()) h :=
  rfl

theorem weight_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α) (x : Fin k → Bool)
    (h : History (cont x)) :
    History.weight (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ = History.weight (cont x) h :=
  rfl

/-- Sample weights are nonnegative. -/
theorem weight_nonneg (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) :
    0 ≤ History.weight Y h := by
  induction Y with
  | pure a => exact zero_le_one
  | liftBind q cont ih =>
    rcases q with n | ⟨k, w, U | _⟩ | ⟨⟨⟩, _⟩
    · obtain ⟨i, h⟩ := h
      exact mul_nonneg (by positivity) (ih i h)
    · exact ih () h
    · obtain ⟨x, h⟩ := h
      exact ih x h

variable [Wires V]

theorem kraus_pure (a : α) :
    History.kraus (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () = 1 :=
  rfl

/-- A sample contributes no factor to the Kraus operator. -/
theorem kraus_sample (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ClosedPorts V) α)
    (i : Fin (n + 1)) (h : History (cont i)) :
    History.kraus (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp (ClosedPorts V) α)
      ⟨i, h⟩ = History.kraus (cont i) h :=
  rfl

/-- A unitary contributes its placed matrix as a factor of the Kraus operator, applied before the
rest of the program. -/
theorem kraus_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : History (cont ())) :
    History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h =
      History.kraus (cont ()) h *
        (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) :=
  rfl

/-- A measurement with outcome `x` contributes the projector onto the basis states that read
`x`. -/
theorem kraus_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α) (x : Fin k → Bool)
    (h : History (cont x)) :
    History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ =
      History.kraus (cont x) h *
        outcomeProjection (fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) x :=
  rfl

end Steps

end History

/-! ### Matrix lemmas -/

/-- Conjugating by a product on the first factor conjugates by each factor in turn. -/
theorem densityConj_mul_kronecker_one {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    densityConj ((A * B) ⊗ₖ (1 : Matrix κ κ ℂ)) ρ =
      densityConj (A ⊗ₖ (1 : Matrix κ κ ℂ)) (densityConj (B ⊗ₖ (1 : Matrix κ κ ℂ)) ρ) := by
  rw [← densityConj_mul, ← mul_kronecker_mul, Matrix.mul_one]

/-- Conjugating a positive matrix keeps its trace real and nonnegative. -/
theorem re_trace_densityConj_nonneg {ι ι' : Type} [Fintype ι] [Fintype ι'] (A : Matrix ι' ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : 0 ≤ (densityConj A ρ).trace.re := by
  rw [densityConj_apply]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same A).trace_nonneg).1

/-- A classical readout branch is the conjugation by its outcome projector. -/
theorem classicalDensityBranch_eq_densityConj {ι A : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] (f : ι → A) (y : A) (ρ : Matrix ι ι ℂ) :
    classicalDensityBranch f y ρ = densityConj (outcomeProjection f y) ρ := by
  ext i j
  rw [classicalDensityBranch_apply, densityConj_apply, outcomeProjection_conjTranspose,
    outcomeProjection_eq_diagonal]
  by_cases hi : f i = y <;> by_cases hj : f j = y <;> simp [diagonal_mul, mul_diagonal, hi, hj]

/-- A unitary on the first factor preserves the trace. -/
theorem trace_densityConj_unitary_kronecker_one {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : unitaryGroup ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (densityConj ((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) ρ).trace = ρ.trace := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using UnitaryGroup.star_mul_self U
  rw [densityConj_apply, trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]

/-- A matrix on the first factor acts on a product vector through its first factor. -/
theorem kronecker_one_toEuclideanLin_prodState {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ κ) :
    (K ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin (prodState ψ φ) =
      prodState (K.toEuclideanLin ψ) φ := by
  ext p
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, prodState_apply]
  rw [show (prodState ψ φ).ofLp = (fun q => ψ.ofLp q.1 * φ.ofLp q.2) from
    funext (prodState_apply ψ φ)]
  simpa only [Matrix.one_mulVec] using
    congrFun (kronecker_mulVec_mul K (1 : Matrix κ κ ℂ) ψ.ofLp φ.ofLp) p

/-- The norm of a matrix on the first factor applied to a product vector. -/
theorem norm_kronecker_one_toEuclideanLin_prodState {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ κ) :
    ‖(K ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin (prodState ψ φ)‖ = ‖K.toEuclideanLin ψ‖ * ‖φ‖ := by
  rw [kronecker_one_toEuclideanLin_prodState, norm_prodState]

/-! ### Pure device states -/

/-- The device state `|ψ⟩⟨ψ|` of a unit vector `ψ` of a register of `N` wires and its reference. -/
@[expose] noncomputable def pureDeviceState {N : ℕ} {Ref : Type} [Fintype Ref]
    (ψ : EuclideanSpace ℂ ((Fin N → Bool) × Ref)) (hψ : ‖ψ‖ = 1) : DeviceState N Ref Unit :=
  ⟨pureState ψ, isDensityMatrix_pureState hψ, ()⟩

@[simp] theorem pureDeviceState_density {N : ℕ} {Ref : Type} [Fintype Ref]
    (ψ : EuclideanSpace ℂ ((Fin N → Bool) × Ref)) (hψ : ‖ψ‖ = 1) :
    (pureDeviceState ψ hψ).density = pureState ψ :=
  rfl

/-- A basis state is the pure state of its basis vector. -/
theorem basis_eq_pureDeviceState {N : ℕ} (x : Fin N → Bool) :
    basis x = pureDeviceState (ket (x, ())) (norm_ket _) :=
  rfl

/-- **Spectral decomposition of a device state**: every device state is a finite mixture of pure
states, those of the eigenvectors of its density matrix, weighted by the eigenvalues. -/
theorem exists_density_eq_sum_pureDeviceState {N : ℕ} {Ref : Type} [Fintype Ref]
    (s : DeviceState N Ref Unit) :
    ∃ (p : PMF ((Fin N → Bool) × Ref))
      (φ : (Fin N → Bool) × Ref → EuclideanSpace ℂ ((Fin N → Bool) × Ref))
      (hφ : ∀ i, ‖φ i‖ = 1),
      s.density = ∑ i, (p i).toReal • (pureDeviceState (φ i) (hφ i)).density := by
  classical
  have hpsd := s.isDensityMatrix.posSemidef
  set hA := hpsd.1
  have hnn : ∀ i, 0 ≤ hA.eigenvalues i := hpsd.eigenvalues_nonneg
  have hsum : ∑ i, hA.eigenvalues i = 1 := by
    have h := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    rw [s.isDensityMatrix.trace_eq_one, Complex.re_sum] at h
    simpa using h.symm
  refine ⟨PMF.ofFintype (fun i => ENNReal.ofReal (hA.eigenvalues i)) ?_,
    fun i => hA.eigenvectorBasis i, fun i => hA.eigenvectorBasis.orthonormal.1 i, ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i, hsum, ENNReal.ofReal_one]
  · simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn _), pureDeviceState_density]
    conv_lhs => rw [hA.spectral_theorem]
    ext a b
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.star_apply,
      IsHermitian.eigenvectorUnitary_apply, Matrix.diagonal_apply, Function.comp_apply,
      Matrix.sum_apply, Matrix.smul_apply, pureState_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.real_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.ofReal_eq_complex_ofReal, RCLike.star_def]
    ring

/-! ### The path form of a closed run -/

section Run

variable [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- One step of a run: a sample. -/
private theorem runWith_liftBind_inl {Query : Type} {spec : Query → Type} {State β : Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp spec β) (s : State) :
    ProbOracleComp.runWith oracle
        (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp spec β) s =
      (ProbComp.unifOracle n).bind fun i => ProbOracleComp.runWith oracle (cont i) s := by
  change ((ProbComp.unifOracle n).map (·, s)).bind
    (fun r => ProbOracleComp.runWith oracle (cont r.1) r.2) = _
  rw [PMF.bind_map]
  rfl

/-- One step of a run: a call answered by the oracle. -/
private theorem runWith_liftBind_inr {Query : Type} {spec : Query → Type} {State β : Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (q : Query)
    (cont : spec q → ProbOracleComp spec β) (s : State) :
    ProbOracleComp.runWith oracle
        (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp spec β) s =
      (oracle q s).bind fun r => ProbOracleComp.runWith oracle (cont r.1) r.2 :=
  rfl

private theorem unifOracle_apply (n : ℕ) (i : Fin (n + 1)) :
    ProbComp.unifOracle n i = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity),
    show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  simp [ProbComp.unifOracle]

variable [DecidableEq α]

/-- The mass that the paths of `Y` give to the output `b` from a matrix `ρ`, which need not be a
state. -/
private noncomputable def mass (Y : ProbOracleComp (ClosedPorts V) α)
    (ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ)
    (b : α) : ℝ≥0∞ :=
  ∑ h : History Y, if History.output Y h = b then
    ENNReal.ofReal (History.weight Y h *
      (densityConj (History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)) ρ).trace.re)
  else 0

private theorem mass_smul (Y : ProbOracleComp (ClosedPorts V) α) {c : ℝ} (hc : 0 ≤ c)
    (ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ)
    (b : α) : mass Y (c • ρ) b = ENNReal.ofReal c * mass Y ρ b := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_ite, mul_zero, LinearMap.map_smul_of_tower, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, ← ENNReal.ofReal_mul hc]
  congr 2
  ring

private theorem mass_zero (Y : ProbOracleComp (ClosedPorts V) α) (b : α) :
    mass (Ref := Ref) Y 0 b = 0 := by
  simp [mass]

private theorem mass_pure (a : α)
    (ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ)
    (b : α) :
    mass (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) ρ b =
      if a = b then ENNReal.ofReal ρ.trace.re else 0 := by
  rw [mass, History.sum_pure, History.output_pure, History.weight_pure, History.kraus_pure,
    one_kronecker_one, densityConj_one, one_mul]

private theorem mass_sample (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ClosedPorts V) α)
    (ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ)
    (b : α) :
    mass (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp (ClosedPorts V) α) ρ b =
      ∑ i, ENNReal.ofReal ((n : ℝ) + 1)⁻¹ * mass (cont i) ρ b := by
  rw [mass, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_sample, History.weight_sample, History.kraus_sample, mul_ite, mul_zero,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]

private theorem mass_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α)
    (ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ)
    (b : α) :
    mass (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ρ b =
      mass (cont ()) (densityConj
        ((place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) ⊗ₖ
          (1 : Matrix Ref Ref ℂ)) ρ) b := by
  rw [mass, History.sum_unitary, mass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_unitary, History.weight_unitary, History.kraus_unitary,
    densityConj_mul_kronecker_one]

private theorem mass_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ)
    (b : α) :
    mass (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ρ b =
      ∑ x, mass (cont x) (classicalDensityBranch
        ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘ Prod.fst) x ρ) b := by
  rw [mass, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_measure, History.weight_measure, History.kraus_measure,
    densityConj_mul_kronecker_one, classicalDensityBranch_eq_densityConj,
    outcomeProjection_comp_fst]

/-- The path form, from any state, with the mass of the paths as an auxiliary definition. -/
private theorem map_fst_runWith_eq_mass (Y : ProbOracleComp (ClosedPorts V) α) :
    ∀ (s : DeviceState (Wires.card V) Ref Unit) (b : α),
      (ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst b = mass Y s.density b := by
  induction Y with
  | pure a =>
    intro s b
    rw [show ProbOracleComp.runWith (closedHandler V)
        (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) s = PMF.pure (a, s) from rfl,
      PMF.pure_map, mass_pure,
      s.isDensityMatrix.trace_eq_one, Complex.one_re, ENNReal.ofReal_one, PMF.pure_apply]
    by_cases hb : b = a
    · simp [hb]
    · simp [hb, Ne.symm hb]
  | liftBind q cont ih =>
    intro s b
    rcases q with n | ⟨k, w, U | _⟩ | ⟨⟨⟩, _⟩
    · -- a sample
      rw [runWith_liftBind_inl, PMF.map_bind, PMF.bind_apply, tsum_fintype, mass_sample]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i s b, unifOracle_apply]
    · -- a unitary
      simp only [runWith_liftBind_inr, closedHandler_unitary, PMF.pure_bind]
      rw [ih () _ b, DeviceState.evolve_density, mass_unitary]
    · -- a measurement
      rw [runWith_liftBind_inr, closedHandler_measure, PMF.map_bind,
        DeviceState.measure_bind _ s
          (fun y t => (ProbOracleComp.runWith (closedHandler V) (cont y) t).map Prod.fst),
        PMF.bindOnSupport_apply, tsum_fintype, mass_measure]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hp := map_measureDensity_basis_apply
        ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘ Prod.fst) s.density
        s.isDensityMatrix x
      split_ifs with h0
      · rw [h0, zero_mul, classicalDensityBranch_eq_zero_of_not_mem_support _ _ s.isDensityMatrix x
          (by rw [PMF.mem_support_iff, not_not]; exact h0), mass_zero]
      · dsimp only
        rw [ih x _ b]
        dsimp only
        rw [hp]
        set t := (classicalDensityBranch
          ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘ Prod.fst) x
            s.density).trace.re
        have ht : 0 < t := by
          rw [hp] at h0
          exact lt_of_not_ge fun hle => h0 (ENNReal.ofReal_eq_zero.mpr hle)
        rw [normalizeDensity_apply, mass_smul _ (inv_nonneg.mpr ht.le), ← mul_assoc,
          ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]

/-- **The path form of a closed run**: from a device state with density matrix `ρ`, the output is
`b` with probability `∑ h, [output h = b] · weight h · tr ((K_h ⊗ 1) ρ (K_h ⊗ 1)ᴴ)`, the sum over
the histories `h` of the program, with `K_h` its Kraus operator on the register. -/
theorem map_fst_runWith_closedHandler_apply (Y : ProbOracleComp (ClosedPorts V) α)
    (s : DeviceState (Wires.card V) Ref Unit) (b : α) :
    (ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst b =
      ∑ h : History Y, if History.output Y h = b then
        ENNReal.ofReal (History.weight Y h *
          (densityConj (History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)) s.density).trace.re)
      else 0 :=
  map_fst_runWith_eq_mass Y s b

/-- **The path form from a pure state**: from `|ψ⟩⟨ψ|`, the output is `b` with probability
`∑ h, [output h = b] · weight h · ‖(K_h ⊗ 1) ψ‖²`. -/
theorem map_fst_runWith_closedHandler_pure_apply (Y : ProbOracleComp (ClosedPorts V) α)
    (ψ : EuclideanSpace ℂ ((Fin (Wires.card V) → Bool) × Ref)) (hψ : ‖ψ‖ = 1) (b : α) :
    (ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst b =
      ∑ h : History Y, if History.output Y h = b then
        ENNReal.ofReal (History.weight Y h *
          ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2)
      else 0 := by
  rw [map_fst_runWith_closedHandler_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [pureDeviceState_density, densityConj_pureState, trace_pureState, Complex.ofReal_re]

omit [DecidableEq α]

/-- **The Kraus operators preserve the trace**: weighted by their samples, the Kraus operators of
the histories of a closed program form a trace-preserving family. -/
theorem History.sum_weight_mul_trace (Y : ProbOracleComp (ClosedPorts V) α) :
    ∀ ρ : Matrix ((Fin (Wires.card V) → Bool) × Ref) ((Fin (Wires.card V) → Bool) × Ref) ℂ,
      ∑ h : History Y, (History.weight Y h : ℂ) *
        (densityConj (History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)) ρ).trace = ρ.trace := by
  induction Y with
  | pure a =>
    intro ρ
    rw [History.sum_pure, History.weight_pure, History.kraus_pure,
      one_kronecker_one, densityConj_one, Complex.ofReal_one, one_mul]
  | liftBind q cont ih =>
    intro ρ
    rcases q with n | ⟨k, w, U | _⟩ | ⟨⟨⟩, _⟩
    · rw [History.sum_sample]
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hi : ∀ i, ∑ h : History (cont i),
          (History.weight (PFunctor.FreeM.liftBind (Sum.inl n) cont :
            ProbOracleComp (ClosedPorts V) α) ⟨i, h⟩ : ℂ) *
            (densityConj (History.kraus (PFunctor.FreeM.liftBind (Sum.inl n) cont :
              ProbOracleComp (ClosedPorts V) α) ⟨i, h⟩ ⊗ₖ (1 : Matrix Ref Ref ℂ)) ρ).trace =
          ((n : ℂ) + 1)⁻¹ * ρ.trace := by
        intro i
        rw [← ih i ρ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [History.weight_sample, History.kraus_sample, Complex.ofReal_mul, mul_assoc]
        push_cast
        rfl
      rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [mul_inv_cancel₀ hn, one_mul]
    · rw [History.sum_unitary]
      have hh : ∀ h : History (cont ()),
          (History.weight (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
            ProbOracleComp (ClosedPorts V) α) h : ℂ) *
            (densityConj (History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl
              ⟨k, w, .unitary U⟩)) cont : ProbOracleComp (ClosedPorts V) α) h ⊗ₖ
                (1 : Matrix Ref Ref ℂ)) ρ).trace =
          (History.weight (cont ()) h : ℂ) *
            (densityConj (History.kraus (cont ()) h ⊗ₖ (1 : Matrix Ref Ref ℂ))
              (densityConj ((place (w.trans (Wires.equiv (W := V)).toEmbedding) U :
                Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) ρ)).trace := by
        intro h
        rw [History.weight_unitary, History.kraus_unitary, densityConj_mul_kronecker_one]
      rw [Finset.sum_congr rfl fun h _ => hh h, ih (), trace_densityConj_unitary_kronecker_one]
    · rw [History.sum_measure]
      have hx : ∀ x : Fin k → Bool, ∑ h : History (cont x),
          (History.weight (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
            ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ : ℂ) *
            (densityConj (History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl
              ⟨k, w, .measure⟩)) cont : ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ ⊗ₖ
                (1 : Matrix Ref Ref ℂ)) ρ).trace =
          (classicalDensityBranch
            ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘ Prod.fst) x
              ρ).trace := by
        intro x
        rw [← ih x]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [History.weight_measure, History.kraus_measure, densityConj_mul_kronecker_one,
          classicalDensityBranch_eq_densityConj, outcomeProjection_comp_fst]
      rw [Finset.sum_congr rfl fun x _ => hx x, sum_trace_classicalDensityBranch]

/-- **The norm identity**: weighted by their samples, the squared norms of the images of a vector
under the Kraus operators of the histories add up to its squared norm. -/
theorem History.sum_weight_mul_norm_sq (Y : ProbOracleComp (ClosedPorts V) α)
    (ψ : EuclideanSpace ℂ ((Fin (Wires.card V) → Bool) × Ref)) :
    ∑ h : History Y, History.weight Y h *
      ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h := History.sum_weight_mul_trace Y (pureState ψ)
  simp only [densityConj_pureState, trace_pureState] at h
  exact_mod_cast h

/-! ### Mixed initial states -/

/-- **A closed run is affine in its initial state**: if the density matrix of `s` is the mixture
`∑ i, p i • (t i).density`, the output law from `s` is the same mixture of the output laws from the
`t i`. -/
theorem map_fst_runWith_closedHandler_mixture (Y : ProbOracleComp (ClosedPorts V) α)
    {ι : Type} [Fintype ι] (p : PMF ι) (t : ι → DeviceState (Wires.card V) Ref Unit)
    (s : DeviceState (Wires.card V) Ref Unit)
    (hs : s.density = ∑ i, (p i).toReal • (t i).density) :
    (ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst =
      p.bind fun i => (ProbOracleComp.runWith (closedHandler V) Y (t i)).map Prod.fst := by
  classical
  ext b
  rw [PMF.bind_apply, tsum_fintype, map_fst_runWith_closedHandler_apply]
  simp only [map_fst_runWith_closedHandler_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : History.output Y h = b
  · simp only [hb, ite_true]
    rw [hs, map_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul_of_tower, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
        mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top i)]
    · intro i _
      rw [LinearMap.map_smul_of_tower, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      exact mul_nonneg (History.weight_nonneg Y h) (mul_nonneg ENNReal.toReal_nonneg
        (re_trace_densityConj_nonneg _ (t i).isDensityMatrix.posSemidef))
  · simp [hb]

/-- **Reduction to pure initial states**: the spectral decomposition of a device state is one
mixture of pure states that serves every closed program at once. -/
theorem map_fst_runWith_closedHandler_eq_bind_pure (s : DeviceState (Wires.card V) Ref Unit) :
    ∃ (p : PMF ((Fin (Wires.card V) → Bool) × Ref))
      (φ : (Fin (Wires.card V) → Bool) × Ref →
        EuclideanSpace ℂ ((Fin (Wires.card V) → Bool) × Ref))
      (hφ : ∀ i, ‖φ i‖ = 1),
      ∀ {β : Type} (Y : ProbOracleComp (ClosedPorts V) β),
        (ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst =
          p.bind fun i =>
            (ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState (φ i) (hφ i))).map
              Prod.fst := by
  obtain ⟨p, φ, hφ, hs⟩ := exists_density_eq_sum_pureDeviceState s
  exact ⟨p, φ, hφ, fun Y => map_fst_runWith_closedHandler_mixture Y p _ s hs⟩

/-- **Bounds from pure states**: a property of output laws that holds from every pure state, and
is closed under finite mixtures, holds from every state. -/
theorem map_fst_runWith_closedHandler_of_pure (Y : ProbOracleComp (ClosedPorts V) α)
    {P : PMF α → Prop}
    (hpure : ∀ (ψ : EuclideanSpace ℂ ((Fin (Wires.card V) → Bool) × Ref)) (hψ : ‖ψ‖ = 1),
      P ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst))
    (hmix : ∀ (p : PMF ((Fin (Wires.card V) → Bool) × Ref))
      (L : (Fin (Wires.card V) → Bool) × Ref → PMF α), (∀ i, P (L i)) → P (p.bind L))
    (s : DeviceState (Wires.card V) Ref Unit) :
    P ((ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst) := by
  obtain ⟨p, φ, hφ, h⟩ := map_fst_runWith_closedHandler_eq_bind_pure s
  rw [h Y]
  exact hmix p _ fun i => hpure (φ i) (hφ i)

/-- **Distinguishing bounds from pure states**: if two closed programs are `ε`-close from every
pure state, they are `ε`-close from every state. -/
theorem advantage_runWith_closedHandler_le_of_pure (Y₁ Y₂ : ProbOracleComp (ClosedPorts V) Bool)
    {ε : ℝ≥0}
    (h : ∀ (ψ : EuclideanSpace ℂ ((Fin (Wires.card V) → Bool) × Ref)) (hψ : ‖ψ‖ = 1),
      Game.advantage
        ((ProbOracleComp.runWith (closedHandler V) Y₁ (pureDeviceState ψ hψ)).map Prod.fst)
        ((ProbOracleComp.runWith (closedHandler V) Y₂ (pureDeviceState ψ hψ)).map Prod.fst) ≤ ε)
    (s : DeviceState (Wires.card V) Ref Unit) :
    Game.advantage ((ProbOracleComp.runWith (closedHandler V) Y₁ s).map Prod.fst)
      ((ProbOracleComp.runWith (closedHandler V) Y₂ s).map Prod.fst) ≤ ε := by
  obtain ⟨p, φ, hφ, hY⟩ := map_fst_runWith_closedHandler_eq_bind_pure s
  rw [hY Y₁, hY Y₂]
  exact Game.advantage_bind_le_nnreal p _ _ fun i => h (φ i) (hφ i)

end Run

/-! ### Machines -/

namespace QMachine

variable {O ιE : Type} {LE : ιE → Type} {E : ιE → Type} {WZ : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Running against a machine is affine in the initial state** of the program's wires. -/
theorem run_mixture (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {ι : Type} [Fintype ι] (p : PMF ι)
    (t : ι → DeviceState (Wires.card WZ) Ref Unit) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (hρ : ρ.density = ∑ i, (p i).toReal • (t i).density) :
    M.run Z ρ = p.bind fun i => M.run Z (t i) := by
  unfold QMachine.run
  refine map_fst_runWith_closedHandler_mixture _ p _ _ ?_
  change densityConj _ ρ.density = ∑ i, (p i).toReal • densityConj _ (t i).density
  rw [hρ, map_sum]
  simp only [LinearMap.map_smul_of_tower]

/-- **Running against a machine from pure states**: the spectral decomposition of the initial
state of the program's wires is one mixture of pure states that serves every machine and every
program on those wires. -/
theorem run_eq_bind_pure (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∃ (p : PMF ((Fin (Wires.card WZ) → Bool) × Ref))
      (φ : (Fin (Wires.card WZ) → Bool) × Ref →
        EuclideanSpace ℂ ((Fin (Wires.card WZ) → Bool) × Ref))
      (hφ : ∀ i, ‖φ i‖ = 1),
      ∀ {O' ιE' β : Type} [Wires O'] {LE' : ιE' → Type} {E' : ιE' → Type}
        (M : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty LE' E')
        (Z : ProbOracleComp (QPorts WZ LE' E') β),
        M.run Z ρ = p.bind fun i => M.run Z (pureDeviceState (φ i) (hφ i)) := by
  obtain ⟨p, φ, hφ, hρ⟩ := exists_density_eq_sum_pureDeviceState ρ
  exact ⟨p, φ, hφ, fun M Z => run_mixture M Z p _ ρ hρ⟩

/-- **Distinguishing runs from pure states**: if two runs on the same program wires are `ε`-close
from every pure state of those wires, they are `ε`-close from every state. -/
theorem advantage_run_le_of_pure {O₁ O₂ : Type} [Wires O₁] [Wires O₂] {ιE₁ ιE₂ : Type}
    {LE₁ : ιE₁ → Type} {E₁ : ιE₁ → Type} {LE₂ : ιE₂ → Type} {E₂ : ιE₂ → Type}
    (M₁ : QMachine O₁ (fun _ : Empty => Empty) OracleSpec.empty LE₁ E₁)
    (M₂ : QMachine O₂ (fun _ : Empty => Empty) OracleSpec.empty LE₂ E₂)
    (Z₁ : ProbOracleComp (QPorts WZ LE₁ E₁) Bool) (Z₂ : ProbOracleComp (QPorts WZ LE₂ E₂) Bool)
    {ε : ℝ≥0}
    (h : ∀ (ψ : EuclideanSpace ℂ ((Fin (Wires.card WZ) → Bool) × Ref)) (hψ : ‖ψ‖ = 1),
      Game.advantage (M₁.run Z₁ (pureDeviceState ψ hψ)) (M₂.run Z₂ (pureDeviceState ψ hψ)) ≤ ε)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.advantage (M₁.run Z₁ ρ) (M₂.run Z₂ ρ) ≤ ε := by
  obtain ⟨p, φ, hφ, hρ⟩ := run_eq_bind_pure ρ
  rw [hρ M₁ Z₁, hρ M₂ Z₂]
  exact Game.advantage_bind_le_nnreal p _ _ fun i => h (φ i) (hφ i)

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
