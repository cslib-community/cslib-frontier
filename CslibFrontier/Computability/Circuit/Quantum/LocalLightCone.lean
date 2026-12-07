/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.LiebRobinson
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
import Mathlib.Tactic.Ring

/-!
# Local quantum circuits and exact causal light cones

This module formalizes layered `G`-local quantum circuits over canonical `Cslib.Quantum.Circuit`,
exact Heisenberg support growth along graph-metric balls, strict causal light-cone zero-commutator
and correlation-factorization theorems, and distance-preserving local-ancilla graph extensions.

To avoid duplicating operator-support infrastructure, qubit operator support
(`Cslib.Quantum.QubitSupportedOn`) is defined directly in terms of
`Cslib.Quantum.ErrorCorrection.IsSupportedOn` via the canonical equivalence
`Cslib.Quantum.qubitConfigEquiv` between `Fin n → Bool` and `QuditConfig n 2`.

## Main definitions

* `Cslib.Quantum.qubitConfigEquiv`, `Cslib.Quantum.qubitToQuditOp`, `Cslib.Quantum.quditToQubitOp`:
  canonical transport between `n`-qubit operators on `Fin n → Bool` and `QuditOp n 2`.
* `Cslib.Quantum.QubitSupportedOn`, `Cslib.Quantum.singleQubitOp`: support of `n`-qubit operators
  reusing `Cslib.Quantum.ErrorCorrection.IsSupportedOn`.
* `Cslib.Quantum.PlacedGate.wireSet`, `Cslib.Quantum.PlacedGate.inv`,
  `Cslib.Quantum.Circuit.inv`: wire sets and adjoint inverses of placed gates and circuits.
* `Cslib.Quantum.PlacedGate.IsLocal`, `Cslib.Quantum.IsLocalLayer`,
  `Cslib.Quantum.LayeredLocalCircuit`: `r`-local gates, parallel layers, and layered circuits on
  an interaction graph `G : SimpleGraph (Fin n)`.
* `Cslib.Quantum.LayeredLocalCircuit.depth`, `Cslib.Quantum.LayeredLocalCircuit.toCircuit`,
  `Cslib.Quantum.LayeredLocalCircuit.reverse`: depth, flattening to `Cslib.Quantum.Circuit`, and
  exact adjoint reversal of layered local circuits.
* `Cslib.Quantum.DistancePreservingExt`, `Cslib.Quantum.localAncillaExt`,
  `Cslib.Quantum.liftToExt`: distance-preserving graph extensions, explicit local-ancilla
  attachments, and observable lifting into extended registers.

## Main results

* `Cslib.Quantum.qubitSupportedOn_iff_entry`, `Cslib.Quantum.qubitSupportedOn_comm_of_disjoint`,
  `Cslib.Quantum.placedGate_qubitSupportedOn`: entrywise characterization, disjoint-support
  commutativity, and wire-set support of placed gates.
* `Cslib.Quantum.layer_heisenberg_supportedOn`,
  `Cslib.Quantum.layeredLocalCircuit_heisenberg_supportedOn`,
  `Cslib.Quantum.layeredLocalCircuit_forward_supportedOn`: exact `r · depth`-ball support growth
  under backward (`Uᴴ A U`) and forward (`U A Uᴴ`) Heisenberg evolution.
* `Cslib.Quantum.layeredLocalCircuit_comm_of_edist_gt`,
  `Cslib.Quantum.layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt`,
  `Cslib.Quantum.layeredLocalCircuit_run_correlator_factorizes`: strict causal light-cone
  zero-commutator theorems and exact factorization of two-point correlators on shallow states
  ([Bravyi, Hastings, Verstraete][BravyiHastingsVerstraete2006],
  [Lieb, Robinson][LiebRobinson1972]).
* `Cslib.Quantum.localAncillaExt_edist_eq`, `Cslib.Quantum.liftToExt_qubitSupportedOn`,
  `Cslib.Quantum.layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt`: exact isometry of
  local-ancilla extensions and light-cone separation for circuits with product ancillas.

## References

* [S. Bravyi, M. B. Hastings, F. Verstraete, *Lieb-Robinson Bounds and the Generation of
  Correlations and Topological Quantum Order*][BravyiHastingsVerstraete2006]
* [E. H. Lieb, D. W. Robinson, *The Finite Group Velocity of Quantum Spin Systems*]
  [LiebRobinson1972]
* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Quantum.ErrorCorrection

/-! ### Canonical qubit-to-qudit equivalence and operator support -/

section QubitSupport

variable {n : ℕ}

/-- Canonical equivalence between `n`-qubit bitstrings `Fin n → Bool` and `n`-qudit
configurations `QuditConfig n 2` (`Fin n → Fin 2`), acting coordinatewise via `finTwoEquiv.symm`. -/
@[expose] def qubitConfigEquiv (n : ℕ) : (Fin n → Bool) ≃ QuditConfig n 2 :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

@[simp] theorem qubitConfigEquiv_apply (x : Fin n → Bool) (i : Fin n) :
    qubitConfigEquiv n x i = finTwoEquiv.symm (x i) :=
  rfl

@[simp] theorem qubitConfigEquiv_symm_apply (x : QuditConfig n 2) (i : Fin n) :
    (qubitConfigEquiv n).symm x i = finTwoEquiv (x i) :=
  rfl

theorem qubitConfigEquiv_apply_eq_iff (y x : Fin n → Bool) (i : Fin n) :
    qubitConfigEquiv n y i = qubitConfigEquiv n x i ↔ y i = x i :=
  finTwoEquiv.symm.injective.eq_iff

theorem qubitConfigEquiv_symm_apply_eq_iff (y x : QuditConfig n 2) (i : Fin n) :
    (qubitConfigEquiv n).symm y i = (qubitConfigEquiv n).symm x i ↔ y i = x i :=
  finTwoEquiv.injective.eq_iff

/-- Transport an `n`-qubit operator on `Fin n → Bool` to a `QuditOp n 2` via `qubitConfigEquiv`. -/
@[expose] def qubitToQuditOp (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : QuditOp n 2 :=
  A.submatrix (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm

/-- Transport a `QuditOp n 2` back to an `n`-qubit operator on `Fin n → Bool`. -/
@[expose] def quditToQubitOp (A : QuditOp n 2) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  A.submatrix (qubitConfigEquiv n) (qubitConfigEquiv n)

@[simp] theorem qubitToQuditOp_apply (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y x : QuditConfig n 2) :
    qubitToQuditOp A y x = A ((qubitConfigEquiv n).symm y) ((qubitConfigEquiv n).symm x) :=
  rfl

@[simp] theorem quditToQubitOp_apply (A : QuditOp n 2) (y x : Fin n → Bool) :
    quditToQubitOp A y x = A (qubitConfigEquiv n y) (qubitConfigEquiv n x) :=
  rfl

@[simp] theorem quditToQubitOp_qubitToQuditOp (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    quditToQubitOp (qubitToQuditOp A) = A := by
  ext y x
  simp only [quditToQubitOp_apply, qubitToQuditOp_apply, Equiv.symm_apply_apply]

@[simp] theorem qubitToQuditOp_quditToQubitOp (A : QuditOp n 2) :
    qubitToQuditOp (quditToQubitOp A) = A := by
  ext y x
  simp only [qubitToQuditOp_apply, quditToQubitOp_apply, Equiv.apply_symm_apply]

theorem qubitToQuditOp_injective : Function.Injective (@qubitToQuditOp n) :=
  Function.LeftInverse.injective quditToQubitOp_qubitToQuditOp

theorem quditToQubitOp_injective : Function.Injective (@quditToQubitOp n) :=
  Function.LeftInverse.injective qubitToQuditOp_quditToQubitOp

@[simp] theorem qubitToQuditOp_zero :
    qubitToQuditOp (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 :=
  rfl

@[simp] theorem quditToQubitOp_zero :
    quditToQubitOp (0 : QuditOp n 2) = 0 :=
  rfl

@[simp] theorem qubitToQuditOp_one :
    qubitToQuditOp (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
  Matrix.submatrix_one_equiv (qubitConfigEquiv n).symm

@[simp] theorem quditToQubitOp_one :
    quditToQubitOp (1 : QuditOp n 2) = 1 :=
  Matrix.submatrix_one_equiv (qubitConfigEquiv n)

theorem qubitToQuditOp_mul (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (A * B) = qubitToQuditOp A * qubitToQuditOp B :=
  (Matrix.submatrix_mul_equiv A B (qubitConfigEquiv n).symm
    (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm).symm

theorem quditToQubitOp_mul (A B : QuditOp n 2) :
    quditToQubitOp (A * B) = quditToQubitOp A * quditToQubitOp B :=
  (Matrix.submatrix_mul_equiv A B (qubitConfigEquiv n)
    (qubitConfigEquiv n) (qubitConfigEquiv n)).symm

theorem qubitToQuditOp_add (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (A + B) = qubitToQuditOp A + qubitToQuditOp B :=
  rfl

theorem quditToQubitOp_add (A B : QuditOp n 2) :
    quditToQubitOp (A + B) = quditToQubitOp A + quditToQubitOp B :=
  rfl

theorem qubitToQuditOp_sub (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (A - B) = qubitToQuditOp A - qubitToQuditOp B :=
  rfl

theorem quditToQubitOp_sub (A B : QuditOp n 2) :
    quditToQubitOp (A - B) = quditToQubitOp A - quditToQubitOp B :=
  rfl

theorem qubitToQuditOp_neg (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (-A) = -qubitToQuditOp A :=
  rfl

theorem quditToQubitOp_neg (A : QuditOp n 2) :
    quditToQubitOp (-A) = -quditToQubitOp A :=
  rfl

theorem qubitToQuditOp_smul (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (c • A) = c • qubitToQuditOp A :=
  rfl

theorem quditToQubitOp_smul (c : ℂ) (A : QuditOp n 2) :
    quditToQubitOp (c • A) = c • quditToQubitOp A :=
  rfl

theorem qubitToQuditOp_conjTranspose (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp Aᴴ = (qubitToQuditOp A)ᴴ :=
  rfl

theorem quditToQubitOp_conjTranspose (A : QuditOp n 2) :
    quditToQubitOp Aᴴ = (quditToQubitOp A)ᴴ :=
  rfl

theorem qubitToQuditOp_mem_unitaryGroup (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp A ∈ unitaryGroup (QuditConfig n 2) ℂ ↔
      A ∈ unitaryGroup (Fin n → Bool) ℂ :=
  submatrix_equiv_mem_unitary

theorem quditToQubitOp_mem_unitaryGroup (A : QuditOp n 2) :
    quditToQubitOp A ∈ unitaryGroup (Fin n → Bool) ℂ ↔
      A ∈ unitaryGroup (QuditConfig n 2) ℂ :=
  submatrix_equiv_mem_unitary

/-- An `n`-qubit operator `A` is supported on `S ⊆ Fin n` if its canonical `QuditOp n 2` transport
satisfies `Cslib.Quantum.ErrorCorrection.IsSupportedOn S`. -/
abbrev QubitSupportedOn (S : Finset (Fin n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  IsSupportedOn S (qubitToQuditOp A)

/-- Entrywise characterization of `QubitSupportedOn S A` directly on bitstrings `Fin n → Bool`. -/
theorem qubitSupportedOn_iff_entry {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    QubitSupportedOn S A ↔
      ∃ B : Matrix (S → Bool) (S → Bool) ℂ,
        ∀ y x : Fin n → Bool,
          A y x = if ∀ j, j ∉ S → y j = x j then
            B (fun j => y j.val) (fun j => x j.val)
          else 0 := by
  let eS : (S → Bool) ≃ (S → Fin 2) := Equiv.piCongrRight fun _ => finTwoEquiv.symm
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.submatrix eS eS, fun y x => ?_⟩
    have hA : A y x = qubitToQuditOp A (qubitConfigEquiv n y) (qubitConfigEquiv n x) := by
      simp only [qubitToQuditOp_apply, Equiv.symm_apply_apply]
    rw [hA, hB, liftOp_apply]
    have hiff : (∀ j, j ∉ S → qubitConfigEquiv n y j = qubitConfigEquiv n x j) ↔
        (∀ j, j ∉ S → y j = x j) := by
      constructor <;> intro h j hj
      · exact (qubitConfigEquiv_apply_eq_iff y x j).mp (h j hj)
      · exact (qubitConfigEquiv_apply_eq_iff y x j).mpr (h j hj)
    rw [if_congr hiff rfl rfl]
    rfl
  · rintro ⟨B, hB⟩
    refine ⟨B.submatrix eS.symm eS.symm, ?_⟩
    ext y x
    rw [qubitToQuditOp_apply, hB, liftOp_apply]
    have hiff : (∀ j, j ∉ S → (qubitConfigEquiv n).symm y j = (qubitConfigEquiv n).symm x j) ↔
        (∀ j, j ∉ S → y j = x j) := by
      constructor <;> intro h j hj
      · exact (qubitConfigEquiv_symm_apply_eq_iff y x j).mp (h j hj)
      · exact (qubitConfigEquiv_symm_apply_eq_iff y x j).mpr (h j hj)
    rw [if_congr hiff rfl rfl]
    rfl

/-- Two qubit operators supported on disjoint subsets commute. -/
theorem qubitSupportedOn_comm_of_disjoint {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    A * B = B * A := by
  apply qubitToQuditOp_injective
  rw [qubitToQuditOp_mul, qubitToQuditOp_mul]
  exact isSupportedOn_comm_of_disjoint hdisj hA hB

/-- Diagonal entries of products of disjoint-support qudit operators factorize on computational
basis states: `(A * B) x x = A x x * B x x`. -/
theorem isSupportedOn_mul_diag_of_disjoint {q : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) (x : QuditConfig n q) :
    (A * B) x x = A x x * B x x := by
  obtain ⟨A₀, rfl⟩ := hA
  obtain ⟨B₀, rfl⟩ := hB
  rw [liftOp_mul_liftOp_apply_of_disjoint hdisj A₀ B₀ x x]
  simp only [liftOp_apply, implies_true, ↓reduceIte]

/-- Diagonal entries of products of disjoint-support qubit operators factorize on computational
basis states: `(A * B) x x = A x x * B x x`. -/
theorem qubitSupportedOn_mul_diag_of_disjoint {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) (x : Fin n → Bool) :
    (A * B) x x = A x x * B x x := by
  have h := isSupportedOn_mul_diag_of_disjoint hdisj hA hB (qubitConfigEquiv n x)
  rw [← qubitToQuditOp_mul] at h
  simpa only [qubitToQuditOp_apply, Equiv.symm_apply_apply] using h

theorem qubitSupportedOn_mono {S T : Finset (Fin n)} (hST : S ⊆ T)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn T A :=
  isSupportedOn_mono hST hA

theorem qubitSupportedOn_one (S : Finset (Fin n)) :
    QubitSupportedOn S (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ⟨1, by rw [qubitToQuditOp_one, liftOp_one]⟩

theorem qubitSupportedOn_zero (S : Finset (Fin n)) :
    QubitSupportedOn S (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  refine ⟨0, ?_⟩
  ext y x
  simp only [qubitToQuditOp_zero, liftOp_apply, Matrix.zero_apply, ite_self]

theorem qubitSupportedOn_add {S : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn S B) :
    QubitSupportedOn S (A + B) := by
  obtain ⟨A₀, hA₀⟩ := hA
  obtain ⟨B₀, hB₀⟩ := hB
  exact ⟨A₀ + B₀, by rw [qubitToQuditOp_add, hA₀, hB₀, liftOp_add]⟩

theorem qubitSupportedOn_smul {S : Finset (Fin n)} (c : ℂ)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn S (c • A) := by
  obtain ⟨A₀, hA₀⟩ := hA
  exact ⟨c • A₀, by rw [qubitToQuditOp_smul, hA₀, liftOp_smul]⟩

theorem qubitSupportedOn_sub {S : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn S B) :
    QubitSupportedOn S (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact qubitSupportedOn_add hA (qubitSupportedOn_smul (-1) hB)

theorem qubitSupportedOn_mul {S T : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    QubitSupportedOn (S ∪ T) (A * B) := by
  unfold QubitSupportedOn
  rw [qubitToQuditOp_mul]
  exact isSupportedOn_mul hA hB

theorem qubitSupportedOn_mul_same {S : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn S B) :
    QubitSupportedOn S (A * B) := by
  simpa only [Finset.union_self] using qubitSupportedOn_mul hA hB

theorem qubitSupportedOn_conjTranspose {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn S Aᴴ := by
  unfold QubitSupportedOn
  rw [qubitToQuditOp_conjTranspose]
  exact isSupportedOn_conjTranspose hA

/-- Conjugating an operator supported on `S` by a unitary supported on a disjoint set `T` leaves
the operator unchanged (`Uᴴ * A * U = A`). -/
theorem conjTranspose_mul_mul_of_disjoint_support {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (U : unitaryGroup (Fin n → Bool) ℂ) {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : QubitSupportedOn T (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hA : QubitSupportedOn S A) :
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = A := by
  have hUU : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.mul_assoc, qubitSupportedOn_comm_of_disjoint hdisj hA hU, ← Matrix.mul_assoc,
    hUU, Matrix.one_mul]

/-- Lift a single-qubit matrix `M : Matrix Bool Bool ℂ` to site `i : Fin n` of an `n`-qubit
register, acting as the identity on every `j ≠ i`, by transporting
`Cslib.Quantum.ErrorCorrection.oneLocalOp` along `qubitConfigEquiv`. -/
@[expose] def singleQubitOp (i : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  quditToQubitOp (oneLocalOp i (M.submatrix finTwoEquiv finTwoEquiv))

theorem qubitToQuditOp_singleQubitOp (i : Fin n) (M : Matrix Bool Bool ℂ) :
    qubitToQuditOp (singleQubitOp i M) = oneLocalOp i (M.submatrix finTwoEquiv finTwoEquiv) :=
  qubitToQuditOp_quditToQubitOp _

@[simp] theorem singleQubitOp_apply (i : Fin n) (M : Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    singleQubitOp i M y x = if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  simp only [singleQubitOp, quditToQubitOp_apply, oneLocalOp, submatrix_apply]
  have hiff : (∀ j, j ≠ i → qubitConfigEquiv n y j = qubitConfigEquiv n x j) ↔
      (∀ j, j ≠ i → y j = x j) := by
    constructor <;> intro h j hj
    · exact finTwoEquiv.symm.injective (h j hj)
    · exact congrArg finTwoEquiv.symm (h j hj)
  rw [if_congr hiff rfl rfl]
  simp only [qubitConfigEquiv, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply]

/-- A single-qubit operator placed on site `i` is supported on `{i}`. -/
theorem qubitSupportedOn_singleQubitOp (i : Fin n) (M : Matrix Bool Bool ℂ) :
    QubitSupportedOn {i} (singleQubitOp i M) := by
  unfold QubitSupportedOn
  rw [qubitToQuditOp_singleQubitOp]
  exact oneLocalOp_isSupportedOn i (M.submatrix finTwoEquiv finTwoEquiv)

theorem singleQubitOp_one (i : Fin n) :
    singleQubitOp i (1 : Matrix Bool Bool ℂ) = 1 := by
  apply qubitToQuditOp_injective
  rw [qubitToQuditOp_singleQubitOp, qubitToQuditOp_one, Matrix.submatrix_one_equiv,
    oneLocalOp_one]

theorem singleQubitOp_add (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    singleQubitOp i (A + B) = singleQubitOp i A + singleQubitOp i B := by
  apply qubitToQuditOp_injective
  rw [qubitToQuditOp_singleQubitOp, qubitToQuditOp_add, qubitToQuditOp_singleQubitOp,
    qubitToQuditOp_singleQubitOp, ← oneLocalOp_add]
  rfl

theorem singleQubitOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    singleQubitOp i (A * B) = singleQubitOp i A * singleQubitOp i B := by
  apply qubitToQuditOp_injective
  rw [qubitToQuditOp_singleQubitOp, qubitToQuditOp_mul, qubitToQuditOp_singleQubitOp,
    qubitToQuditOp_singleQubitOp, oneLocalOp_mul,
    Matrix.submatrix_mul_equiv A B finTwoEquiv finTwoEquiv finTwoEquiv]

theorem singleQubitOp_conjTranspose (i : Fin n) (A : Matrix Bool Bool ℂ) :
    (singleQubitOp i A)ᴴ = singleQubitOp i Aᴴ := by
  apply qubitToQuditOp_injective
  rw [qubitToQuditOp_conjTranspose, qubitToQuditOp_singleQubitOp,
    qubitToQuditOp_singleQubitOp, oneLocalOp_conjTranspose]
  rfl

end QubitSupport

/-! ### Wire sets, gate/circuit inversion, and `G`-local layers -/

section LocalCircuits

variable {n : ℕ}

/-- The finite set of qubit indices on which a placed gate `g` acts. -/
@[expose] def PlacedGate.wireSet (g : PlacedGate n) : Finset (Fin n) :=
  Finset.univ.image g.wires

@[simp] theorem PlacedGate.mem_wireSet (g : PlacedGate n) (q : Fin n) :
    q ∈ g.wireSet ↔ ∃ i : Fin g.arity, g.wires i = q := by
  simp only [PlacedGate.wireSet, Finset.mem_image, Finset.mem_univ, true_and]

theorem PlacedGate.notMem_wireSet (g : PlacedGate n) (q : Fin n) :
    q ∉ g.wireSet ↔ ∀ i : Fin g.arity, g.wires i ≠ q := by
  simp only [PlacedGate.mem_wireSet, not_exists]

theorem PlacedGate.wire_mem_wireSet (g : PlacedGate n) (i : Fin g.arity) :
    g.wires i ∈ g.wireSet :=
  (g.mem_wireSet _).mpr ⟨i, rfl⟩

theorem PlacedGate.card_wireSet (g : PlacedGate n) : g.wireSet.card = g.arity := by
  rw [PlacedGate.wireSet, Finset.card_image_of_injective _ g.wires.injective, Finset.card_univ,
    Fintype.card_fin]

theorem PlacedGate.disjoint_wireSet_iff (g₁ g₂ : PlacedGate n) :
    Disjoint g₁.wireSet g₂.wireSet ↔
      ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i j hij
    exact h (g₁.wire_mem_wireSet i) (hij ▸ g₂.wire_mem_wireSet j)
  · intro h q hq₁ hq₂
    obtain ⟨i, rfl⟩ := (g₁.mem_wireSet q).mp hq₁
    obtain ⟨j, hj⟩ := (g₂.mem_wireSet (g₁.wires i)).mp hq₂
    exact h i j hj.symm

/-- Every placed gate `g` is supported on its wire set `g.wireSet`. -/
theorem placedGate_qubitSupportedOn (g : PlacedGate n) :
    QubitSupportedOn g.wireSet (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [qubitSupportedOn_iff_entry]
  refine ⟨fun u v =>
    (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
      (fun i => u ⟨g.wires i, g.wire_mem_wireSet i⟩)
      (fun i => v ⟨g.wires i, g.wire_mem_wireSet i⟩),
    fun y x => ?_⟩
  rw [PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i, g.wires i = j) → y j = x j) ↔
      (∀ j, j ∉ g.wireSet → y j = x j) := by
    constructor <;> intro h j hj
    · exact h j fun ⟨i, hi⟩ => hj ((g.mem_wireSet j).mpr ⟨i, hi⟩)
    · exact h j fun hmem => hj ((g.mem_wireSet j).mp hmem)
  exact if_congr hiff rfl rfl

/-- If every placed gate of a circuit `C` has wire set contained in `S`, then `C.matrix` is
supported on `S`. -/
theorem circuit_qubitSupportedOn {S : Finset (Fin n)} {C : Circuit n}
    (hC : ∀ g ∈ C, g.wireSet ⊆ S) :
    QubitSupportedOn S (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  induction C with
  | nil =>
    simpa only [Circuit.matrix_nil, OneMemClass.coe_one] using qubitSupportedOn_one S
  | cons g C ih =>
    rw [Circuit.matrix_cons, Submonoid.coe_mul]
    exact qubitSupportedOn_mul_same
      (ih fun g' hg' => hC g' (List.mem_cons_of_mem _ hg'))
      (qubitSupportedOn_mono (hC g List.mem_cons_self) (placedGate_qubitSupportedOn g))

/-- The inverse placed gate `g⁻¹`, acting on the same wires with the inverse unitary `g.gate⁻¹`. -/
@[expose] def PlacedGate.inv (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

@[simp] theorem PlacedGate.wireSet_inv (g : PlacedGate n) : g.inv.wireSet = g.wireSet :=
  rfl

@[simp] theorem PlacedGate.inv_inv (g : PlacedGate n) : g.inv.inv = g := by
  cases g with
  | mk arity gate wires =>
    simp only [PlacedGate.inv, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
    exact _root_.inv_inv gate

theorem PlacedGate.matrix_inv (g : PlacedGate n) : g.inv.matrix = g.matrix⁻¹ := by
  unfold PlacedGate.matrix PlacedGate.inv
  exact map_inv (place g.wires) g.gate

theorem PlacedGate.matrix_inv_coe (g : PlacedGate n) :
    (g.inv.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  rw [PlacedGate.matrix_inv]
  rfl

/-- The inverse circuit, reversing gate order and inverting each placed gate. -/
@[expose] def Circuit.inv (C : Circuit n) : Circuit n :=
  (C.map PlacedGate.inv).reverse

@[simp] theorem Circuit.inv_nil : Circuit.inv ([] : Circuit n) = [] :=
  rfl

theorem Circuit.inv_cons (g : PlacedGate n) (C : Circuit n) :
    Circuit.inv (g :: C) = Circuit.inv C ++ [g.inv] := by
  simp only [Circuit.inv, List.map_cons, List.reverse_cons]

theorem Circuit.inv_append (C D : Circuit n) :
    Circuit.inv (C ++ D) = Circuit.inv D ++ Circuit.inv C := by
  simp only [Circuit.inv, List.map_append, List.reverse_append]

@[simp] theorem Circuit.inv_inv (C : Circuit n) : Circuit.inv (Circuit.inv C) = C := by
  simp only [Circuit.inv, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, PlacedGate.inv_inv, id_eq]

theorem Circuit.matrix_inv (C : Circuit n) :
    Circuit.matrix (Circuit.inv C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil =>
    simp only [Circuit.inv_nil, Circuit.matrix_nil, _root_.inv_one]
  | cons g C ih =>
    rw [Circuit.inv_cons, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, ih, PlacedGate.matrix_inv, Circuit.matrix_cons, _root_.mul_inv_rev]

theorem Circuit.matrix_inv_coe (C : Circuit n) :
    (Circuit.matrix (Circuit.inv C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  rw [Circuit.matrix_inv]
  rfl

/-- A placed gate `g` is **`r`-local** on an interaction graph `G` if every pair of qubits in its
wire set lies at graph distance at most `r`. -/
@[expose] def PlacedGate.IsLocal (G : SimpleGraph (Fin n)) (r : ℕ) (g : PlacedGate n) : Prop :=
  ∀ u ∈ g.wireSet, ∀ v ∈ g.wireSet, G.edist u v ≤ r

theorem PlacedGate.IsLocal.mono {G : SimpleGraph (Fin n)} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {g : PlacedGate n} (hg : g.IsLocal G r₁) : g.IsLocal G r₂ :=
  fun u hu v hv => (hg u hu v hv).trans (by exact_mod_cast hr)

@[simp] theorem PlacedGate.isLocal_inv {G : SimpleGraph (Fin n)} {r : ℕ} {g : PlacedGate n} :
    g.inv.IsLocal G r ↔ g.IsLocal G r :=
  Iff.rfl

theorem PlacedGate.IsLocal.of_arity_le_one {G : SimpleGraph (Fin n)} (r : ℕ) {g : PlacedGate n}
    (ha : g.arity ≤ 1) : g.IsLocal G r := by
  intro u hu v hv
  obtain ⟨i, rfl⟩ := (g.mem_wireSet u).mp hu
  obtain ⟨j, rfl⟩ := (g.mem_wireSet v).mp hv
  have hij : i = j := Fin.ext (by omega)
  rw [hij, SimpleGraph.edist_self]
  exact zero_le

/-- A circuit `L` is an **`r`-local parallel layer** on `G` if its gates act on pairwise disjoint
wire sets and every gate in `L` is `r`-local on `G`. -/
@[expose] def IsLocalLayer (G : SimpleGraph (Fin n)) (r : ℕ) (L : Circuit n) : Prop :=
  L.Pairwise (fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet) ∧ ∀ g ∈ L, g.IsLocal G r

theorem IsLocalLayer.nil (G : SimpleGraph (Fin n)) (r : ℕ) : IsLocalLayer G r ([] : Circuit n) :=
  ⟨List.Pairwise.nil, fun _ h => nomatch h⟩

theorem IsLocalLayer.singleton {G : SimpleGraph (Fin n)} {r : ℕ} {g : PlacedGate n}
    (hg : g.IsLocal G r) : IsLocalLayer G r [g] :=
  ⟨List.pairwise_singleton _ _, fun _ h => by
    rw [List.mem_singleton.mp h]
    exact hg⟩

theorem IsLocalLayer.mono {G : SimpleGraph (Fin n)} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {L : Circuit n}
    (hL : IsLocalLayer G r₁ L) : IsLocalLayer G r₂ L :=
  ⟨hL.1, fun g hg => (hL.2 g hg).mono hr⟩

theorem IsLocalLayer.inv {G : SimpleGraph (Fin n)} {r : ℕ} {L : Circuit n}
    (hL : IsLocalLayer G r L) : IsLocalLayer G r L.inv := by
  refine ⟨?_, ?_⟩
  · rw [Circuit.inv, List.pairwise_reverse, List.pairwise_map]
    exact hL.1.imp fun h => h.symm
  · intro g hg
    rw [Circuit.inv, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact PlacedGate.isLocal_inv.mpr (hL.2 g' hg')

/-- A **layered `r`-local quantum circuit** on a graph `G`: a sequence of `r`-local parallel layers
applied first to last. -/
structure LayeredLocalCircuit (G : SimpleGraph (Fin n)) (r : ℕ) where
  /-- The ordered sequence of parallel `r`-local layers, applied first to last. -/
  layers : List (Circuit n)
  /-- Every layer is a valid `r`-local parallel layer on `G`. -/
  valid : ∀ L ∈ layers, IsLocalLayer G r L

namespace LayeredLocalCircuit

variable {G : SimpleGraph (Fin n)} {r : ℕ}

/-- The layer depth of a layered local circuit. -/
@[expose] def depth (C : LayeredLocalCircuit G r) : ℕ :=
  C.layers.length

/-- The canonical flat `Cslib.Quantum.Circuit` obtained by concatenating all layers in order. -/
@[expose] def toCircuit (C : LayeredLocalCircuit G r) : Circuit n :=
  C.layers.flatten

/-- The empty layered local circuit of depth `0`. -/
@[expose] def empty : LayeredLocalCircuit G r where
  layers := []
  valid := fun _ h => nomatch h

@[simp] theorem depth_empty : (empty (G := G) (r := r)).depth = 0 :=
  rfl

@[simp] theorem toCircuit_empty : (empty (G := G) (r := r)).toCircuit = [] :=
  rfl

/-- A single `r`-local parallel layer viewed as a depth-`1` layered local circuit. -/
@[expose] def ofLayer (L : Circuit n) (hL : IsLocalLayer G r L) : LayeredLocalCircuit G r where
  layers := [L]
  valid := fun L' hL' => by
    rw [List.mem_singleton.mp hL']
    exact hL

@[simp] theorem depth_ofLayer (L : Circuit n) (hL : IsLocalLayer G r L) :
    (ofLayer L hL).depth = 1 :=
  rfl

@[simp] theorem toCircuit_ofLayer (L : Circuit n) (hL : IsLocalLayer G r L) :
    (ofLayer L hL).toCircuit = L := by
  simp only [toCircuit, ofLayer, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Sequential composition of two layered local circuits (`C₁` followed by `C₂`). -/
@[expose] def append (C₁ C₂ : LayeredLocalCircuit G r) : LayeredLocalCircuit G r where
  layers := C₁.layers ++ C₂.layers
  valid := fun L hL => by
    rcases List.mem_append.mp hL with h | h
    · exact C₁.valid L h
    · exact C₂.valid L h

@[simp] theorem depth_append (C₁ C₂ : LayeredLocalCircuit G r) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth :=
  List.length_append

theorem toCircuit_append (C₁ C₂ : LayeredLocalCircuit G r) :
    (C₁.append C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit :=
  List.flatten_append

theorem matrix_append (C₁ C₂ : LayeredLocalCircuit G r) :
    (C₁.append C₂).toCircuit.matrix = C₂.toCircuit.matrix * C₁.toCircuit.matrix := by
  rw [toCircuit_append, Circuit.matrix_append]

/-- The adjoint-reversed layered local circuit, reversing the layer order and inverting every
layer so that its unitary equals `(C.toCircuit.matrix)ᴴ` at the same depth. -/
@[expose] def reverse (C : LayeredLocalCircuit G r) : LayeredLocalCircuit G r where
  layers := (C.layers.map Circuit.inv).reverse
  valid := fun L hL => by
    rw [List.mem_reverse, List.mem_map] at hL
    obtain ⟨L', hL', rfl⟩ := hL
    exact (C.valid L' hL').inv

@[simp] theorem depth_reverse (C : LayeredLocalCircuit G r) : C.reverse.depth = C.depth := by
  simp only [depth, reverse, List.length_reverse, List.length_map]

theorem toCircuit_reverse (C : LayeredLocalCircuit G r) :
    C.reverse.toCircuit = C.toCircuit.inv := by
  cases C with
  | mk layers valid =>
    simp only [toCircuit, reverse]
    clear valid
    induction layers with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.flatten_nil, Circuit.inv_nil]
    | cons L Ls ih =>
      rw [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, ih, List.flatten_cons, Circuit.inv_append]

theorem toCircuit_reverse_matrix (C : LayeredLocalCircuit G r) :
    (C.reverse.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  rw [toCircuit_reverse, Circuit.matrix_inv_coe]

@[simp] theorem reverse_reverse (C : LayeredLocalCircuit G r) : C.reverse.reverse = C := by
  cases C with
  | mk layers valid =>
    simp only [reverse, mk.injEq]
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id layers]
    refine List.map_congr_left fun L _ => ?_
    simp only [Function.comp_apply, Circuit.inv_inv, id_eq]

end LayeredLocalCircuit

end LocalCircuits

/-! ### Exact Heisenberg light-cone support growth -/

section LightCone

variable {n : ℕ}

/-- Partitioning a circuit `L` with pairwise disjoint gate wire sets by any predicate `p` preserves
its unitary matrix: `matrix L = matrix (L.filter (¬ p ·)) * matrix (L.filter p)`. -/
theorem circuit_matrix_eq_filter_mul_filter_of_pairwise (L : Circuit n)
    (hpw : L.Pairwise fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet)
    (p : PlacedGate n → Prop) [DecidablePred p] :
    Circuit.matrix L =
      Circuit.matrix (L.filter fun g => ¬ p g) * Circuit.matrix (L.filter p) := by
  induction L with
  | nil =>
    simp only [List.filter_nil, Circuit.matrix_nil, mul_one]
  | cons g L ih =>
    obtain ⟨hg, hpw'⟩ := List.pairwise_cons.mp hpw
    by_cases hpg : p g
    · simp only [List.filter_cons, hpg, not_true_eq_false, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [Circuit.matrix_cons, Circuit.matrix_cons, ih hpw', mul_assoc]
    · simp only [List.filter_cons, hpg, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hcomm : Circuit.matrix (L.filter p) * g.matrix =
          g.matrix * Circuit.matrix (L.filter p) := by
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul]
        have hS : QubitSupportedOn (Finset.univ \ g.wireSet)
            (Circuit.matrix (L.filter p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
          refine circuit_qubitSupportedOn fun g₁ hg₁ => ?_
          have hdisj : Disjoint g.wireSet g₁.wireSet := hg g₁ (List.mem_of_mem_filter hg₁)
          intro q hq
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, Finset.disjoint_right.mp hdisj hq⟩
        exact qubitSupportedOn_comm_of_disjoint Finset.sdiff_disjoint hS
          (placedGate_qubitSupportedOn g)
      rw [Circuit.matrix_cons, Circuit.matrix_cons, ih hpw', mul_assoc, hcomm, ← mul_assoc]

/-- **Single-layer Heisenberg light-cone growth**: conjugating an operator supported on `S` by an
`r`-local parallel layer `L` expands its support by at most radius `r` in the graph metric `G`. -/
theorem layer_heisenberg_supportedOn {G : SimpleGraph (Fin n)} {r : ℕ} {L : Circuit n}
    (hL : IsLocalLayer G r L) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (graphBall G S r)
      ((Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  classical
  let p : PlacedGate n → Prop := fun g => ¬ Disjoint g.wireSet S
  let Lhit : Circuit n := L.filter p
  let Lmiss : Circuit n := L.filter fun g => ¬ p g
  have hsplit : Circuit.matrix L = Circuit.matrix Lmiss * Circuit.matrix Lhit :=
    circuit_matrix_eq_filter_mul_filter_of_pairwise L hL.1 p
  have hmiss_supp : QubitSupportedOn (Finset.univ \ S)
      (Circuit.matrix Lmiss : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    refine circuit_qubitSupportedOn fun g hg => ?_
    have hdisj : Disjoint g.wireSet S := not_not.mp (of_decide_eq_true (List.mem_filter.mp hg).2)
    intro q hq
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, Finset.disjoint_left.mp hdisj hq⟩
  have hcancel :
      (Circuit.matrix Lmiss : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (Circuit.matrix Lmiss : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = A :=
    conjTranspose_mul_mul_of_disjoint_support Finset.disjoint_sdiff (Circuit.matrix Lmiss)
      hmiss_supp hA
  have hconj_eq :
      (Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Circuit.matrix Lhit : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (Circuit.matrix Lhit : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [hsplit, Submonoid.coe_mul, conjTranspose_mul]
    calc ((Circuit.matrix Lhit : Matrix _ _ ℂ)ᴴ * (Circuit.matrix Lmiss : Matrix _ _ ℂ)ᴴ) * A *
            ((Circuit.matrix Lmiss : Matrix _ _ ℂ) * (Circuit.matrix Lhit : Matrix _ _ ℂ))
        = (Circuit.matrix Lhit : Matrix _ _ ℂ)ᴴ *
            ((Circuit.matrix Lmiss : Matrix _ _ ℂ)ᴴ * A *
              (Circuit.matrix Lmiss : Matrix _ _ ℂ)) *
            (Circuit.matrix Lhit : Matrix _ _ ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (Circuit.matrix Lhit : Matrix _ _ ℂ)ᴴ * A * (Circuit.matrix Lhit : Matrix _ _ ℂ) := by
          rw [hcancel]
  rw [hconj_eq]
  have hhit_supp : QubitSupportedOn (graphBall G S r)
      (Circuit.matrix Lhit : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    refine circuit_qubitSupportedOn fun g hg => ?_
    have hgL : g ∈ L := (List.mem_filter.mp hg).1
    have hnotdisj : ¬ Disjoint g.wireSet S := of_decide_eq_true (List.mem_filter.mp hg).2
    obtain ⟨u, hu_g, hu_S⟩ := Finset.not_disjoint_iff.mp hnotdisj
    intro v hv
    exact (mem_graphBall_iff G S r v).mpr ⟨u, hu_S, hL.2 g hgL u hu_g v hv⟩
  exact qubitSupportedOn_mul_same
    (qubitSupportedOn_mul_same (qubitSupportedOn_conjTranspose hhit_supp)
      (qubitSupportedOn_mono (subset_graphBall G S r) hA))
    hhit_supp

/-- **Exact Heisenberg light-cone support growth**: conjugating an operator supported on `S` by a
layered `r`-local circuit `C` of depth `T` produces an operator supported inside the closed
`r · T`-neighborhood `graphBall G S (r * C.depth)`. -/
theorem layeredLocalCircuit_heisenberg_supportedOn {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (graphBall G S (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  cases C with
  | mk layers valid =>
    revert valid
    induction layers generalizing S A with
    | nil =>
      intro _
      simp only [LayeredLocalCircuit.toCircuit, LayeredLocalCircuit.depth, List.flatten_nil,
        List.length_nil, Circuit.matrix_nil, OneMemClass.coe_one, conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
      exact qubitSupportedOn_mono (subset_graphBall G S (r * 0)) hA
    | cons L Ls ih =>
      intro valid
      have hL : IsLocalLayer G r L := valid L List.mem_cons_self
      have hLs : ∀ L' ∈ Ls, IsLocalLayer G r L' :=
        fun L' hL' => valid L' (List.mem_cons_of_mem _ hL')
      have htail : QubitSupportedOn (graphBall G S (r * Ls.length))
          ((Circuit.matrix Ls.flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
            (Circuit.matrix Ls.flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :=
        ih hA hLs
      have hstep := layer_heisenberg_supportedOn hL htail
      have hmat :
          ((Circuit.matrix (L :: Ls).flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
            (Circuit.matrix (L :: Ls).flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
          (Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            ((Circuit.matrix Ls.flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
              (Circuit.matrix Ls.flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
            (Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        rw [List.flatten_cons, Circuit.matrix_append, Submonoid.coe_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      change QubitSupportedOn (graphBall G S (r * (L :: Ls).length))
          ((Circuit.matrix (L :: Ls).flatten : Matrix _ _ ℂ)ᴴ * A *
            (Circuit.matrix (L :: Ls).flatten : Matrix _ _ ℂ))
      rw [hmat]
      have hsub : graphBall G (graphBall G S (r * Ls.length)) r ⊆
          graphBall G S (r * (L :: Ls).length) := by
        rw [List.length_cons, Nat.mul_succ]
        exact graphBall_graphBall_subset G S (r * Ls.length) r
      exact qubitSupportedOn_mono hsub hstep

/-- **Exact forward light-cone support growth**: `U A Uᴴ` for a layered `r`-local circuit `C`
of depth `T` is supported inside `graphBall G S (r * C.depth)`. -/
theorem layeredLocalCircuit_forward_supportedOn {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (graphBall G S (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * A *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) := by
  have h := layeredLocalCircuit_heisenberg_supportedOn C.reverse hA
  rwa [C.depth_reverse, C.toCircuit_reverse_matrix, conjTranspose_conjTranspose] at h

/-- **Strict causal light-cone zero-commutator theorem**: if the graph distance between `X` and
`Y` strictly exceeds `r · C.depth`, then `Uᴴ A U` commutes with `B`. -/
theorem layeredLocalCircuit_comm_of_edist_gt {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * B =
    B * ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have hdisj : Disjoint (graphBall G X (r * C.depth)) Y := by
    rw [Finset.disjoint_left]
    intro v hv hvY
    obtain ⟨u, huX, huv⟩ := (mem_graphBall_iff G X (r * C.depth) v).mp hv
    exact not_lt_of_ge huv (hdist u huX v hvY)
  exact qubitSupportedOn_comm_of_disjoint hdisj
    (layeredLocalCircuit_heisenberg_supportedOn C hA) hB

/-- **Disjoint light cones beyond distance `2 r · depth`**: when `G.edist u v > 2 r · C.depth`
for all `u ∈ X` and `v ∈ Y`, the `r · C.depth`-balls around `X` and `Y` are disjoint, contain the
Heisenberg-evolved supports of `A` and `B`, and `Uᴴ A U` commutes with `Uᴴ B U`. -/
theorem layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    Disjoint (graphBall G X (r * C.depth)) (graphBall G Y (r * C.depth)) ∧
    QubitSupportedOn (graphBall G X (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∧
    QubitSupportedOn (graphBall G Y (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * B *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∧
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * B *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * B *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have hdisj : Disjoint (graphBall G X (r * C.depth)) (graphBall G Y (r * C.depth)) := by
    refine disjoint_graphBall_of_lt_setEdist G ?_
    rw [lt_setEdist_iff]
    intro u hu v hv
    have hmul : r * C.depth + r * C.depth = 2 * r * C.depth := by ring
    rw [hmul]
    exact hdist u hu v hv
  have hA' := layeredLocalCircuit_heisenberg_supportedOn C hA
  have hB' := layeredLocalCircuit_heisenberg_supportedOn C hB
  exact ⟨hdisj, hA', hB', qubitSupportedOn_comm_of_disjoint hdisj hA' hB'⟩

/-- **Exact correlation factorization outside the causal light cone**: for any state
`|ψ⟩ = C.toCircuit.run x` prepared from a computational basis state `|x⟩` by an `r`-local layered
circuit `C` of depth `T`, two observables `A` (on `X`) and `B` (on `Y`) separated by distance
`> 2 r T` have zero connected correlation: `⟨ψ| A B |ψ⟩ = ⟨ψ| A |ψ⟩ ⟨ψ| B |ψ⟩`
([Bravyi, Hastings, Verstraete][BravyiHastingsVerstraete2006]). -/
theorem layeredLocalCircuit_run_correlator_factorizes {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) (x : Fin n → Bool) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    star (C.toCircuit.run x).ofLp ⬝ᵥ ((A * B) *ᵥ (C.toCircuit.run x).ofLp) =
      (star (C.toCircuit.run x).ofLp ⬝ᵥ (A *ᵥ (C.toCircuit.run x).ofLp)) *
        (star (C.toCircuit.run x).ofLp ⬝ᵥ (B *ᵥ (C.toCircuit.run x).ofLp)) := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C.toCircuit.matrix
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp C.toCircuit.matrix.property
  have hexp : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      star (C.toCircuit.run x).ofLp ⬝ᵥ (M *ᵥ (C.toCircuit.run x).ofLp) = (Uᴴ * M * U) x x := by
    intro M
    have hrun : (C.toCircuit.run x).ofLp = fun y => U y x :=
      funext fun y => Circuit.eval_ket_apply C.toCircuit x y
    rw [hrun]
    simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hexp (A * B), hexp A, hexp B]
  have hprod : Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    calc Uᴴ * (A * B) * U = Uᴴ * A * (1 * (B * U)) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = Uᴴ * A * ((U * Uᴴ) * (B * U)) := by rw [hUU]
      _ = (Uᴴ * A * U) * (Uᴴ * B * U) := by simp only [Matrix.mul_assoc]
  rw [hprod]
  obtain ⟨hdisj, hA', hB', -⟩ := layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt C hA hB hdist
  exact qubitSupportedOn_mul_diag_of_disjoint hdisj hA' hB' x

end LightCone

/-! ### Distance-preserving ancilla extensions -/

section AncillaExtension

/-- A **distance-preserving graph extension** of an interaction graph `G` on `n` system qubits into
a graph on `N` qubits, embedding the system qubits without contracting graph distances. -/
structure DistancePreservingExt {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) where
  /-- The interaction graph on the extended `N`-qubit register. -/
  graph : SimpleGraph (Fin N)
  /-- Embedding of the `n` system qubits into the `N`-qubit extended register. -/
  emb : Fin n ↪ Fin N
  /-- Distances between embedded system qubits are at least their distances in `G`. -/
  edist_le : ∀ u v : Fin n, G.edist u v ≤ graph.edist (emb u) (emb v)

/-- Adjacency relation on `Fin (n + m)` obtained by attaching `m` ancilla qubits so that each
ancilla `k : Fin m` is adjacent solely to its host system qubit `host k : Fin n`. -/
@[expose] def localAncillaAdj {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (x y : Fin (n + m)) : Prop :=
  match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr k => host k = u
  | Sum.inr k, Sum.inl u => host k = u
  | Sum.inr _, Sum.inr _ => False

/-- The extended interaction graph on `Fin (n + m)` with `m` ancillas attached to their hosts. -/
@[expose] def localAncillaGraph {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) : SimpleGraph (Fin (n + m)) where
  Adj := localAncillaAdj G m host
  symm := ⟨fun x y h => by
    unfold localAncillaAdj at h ⊢
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      simp only [hx, hy] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    unfold localAncillaAdj at h
    cases hx : finSumFinEquiv.symm x <;> simp only [hx] at h
    exact G.loopless.irrefl _ h⟩

/-- Projection `Fin (n + m) → Fin n` sending each system qubit to itself and each ancilla to its
host site. -/
@[expose] def localAncillaProj {n m : ℕ} (host : Fin m → Fin n) (x : Fin (n + m)) : Fin n :=
  match finSumFinEquiv.symm x with
  | Sum.inl u => u
  | Sum.inr k => host k

@[simp] theorem localAncillaProj_castAdd {n m : ℕ} (host : Fin m → Fin n) (u : Fin n) :
    localAncillaProj host (Fin.castAdd m u) = u := by
  have h : finSumFinEquiv.symm (Fin.castAdd m u) = Sum.inl u := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [localAncillaProj, h]

@[simp] theorem localAncillaProj_natAdd {n m : ℕ} (host : Fin m → Fin n) (k : Fin m) :
    localAncillaProj host (Fin.natAdd n k) = host k := by
  have h : finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [localAncillaProj, h]

private theorem localAncillaGraph_adj_proj {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    {host : Fin m → Fin n} {x y : Fin (n + m)}
    (h : (localAncillaGraph G m host).Adj x y) :
    G.Adj (localAncillaProj host x) (localAncillaProj host y) ∨
      localAncillaProj host x = localAncillaProj host y := by
  change localAncillaAdj G m host x y at h
  unfold localAncillaAdj at h
  unfold localAncillaProj
  cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
    simp only [hx, hy] at h ⊢
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inr h

private theorem localAncillaGraph_exists_proj_walk {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    {host : Fin m → Fin n} {x y : Fin (n + m)}
    (p : (localAncillaGraph G m host).Walk x y) :
    ∃ q : G.Walk (localAncillaProj host x) (localAncillaProj host y), q.length ≤ p.length := by
  induction p with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | @cons u v w hadj p' ih =>
    obtain ⟨q, hq⟩ := ih
    rcases localAncillaGraph_adj_proj hadj with hG | heq
    · exact ⟨SimpleGraph.Walk.cons hG q, Nat.succ_le_succ hq⟩
    · refine ⟨q.copy heq.symm rfl, ?_⟩
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega

theorem localAncillaGraph_edist_proj_le {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (x y : Fin (n + m)) :
    G.edist (localAncillaProj host x) (localAncillaProj host y) ≤
      (localAncillaGraph G m host).edist x y := by
  by_cases htop : (localAncillaGraph G m host).edist x y = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := (localAncillaGraph G m host).exists_walk_of_edist_ne_top htop
    obtain ⟨q, hq⟩ := localAncillaGraph_exists_proj_walk p
    calc G.edist (localAncillaProj host x) (localAncillaProj host y)
        ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
      _ ≤ (p.length : ℕ∞) := by exact_mod_cast hq
      _ = (localAncillaGraph G m host).edist x y := hp

/-- Explicit distance-preserving extension attaching `m` local ancillas to specified host sites
`host : Fin m → Fin n`. -/
@[expose] def localAncillaExt {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) : DistancePreservingExt G (n + m) where
  graph := localAncillaGraph G m host
  emb := Fin.castAddEmb m
  edist_le := fun u v => by
    have h := localAncillaGraph_edist_proj_le G m host (Fin.castAdd m u) (Fin.castAdd m v)
    simpa only [localAncillaProj_castAdd, Fin.castAddEmb_apply] using h

/-- Every attached local ancilla `Fin.natAdd n k` is adjacent to its host qubit
`Fin.castAdd m (host k)` in `localAncillaExt G m host`. -/
theorem localAncillaExt_adj_host {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (k : Fin m) :
    (localAncillaExt G m host).graph.Adj (Fin.castAdd m (host k)) (Fin.natAdd n k) := by
  change localAncillaAdj G m host (Fin.castAdd m (host k)) (Fin.natAdd n k)
  unfold localAncillaAdj
  have h1 : finSumFinEquiv.symm (Fin.castAdd m (host k)) = Sum.inl (host k) := by
    rw [Equiv.symm_apply_eq]; rfl
  have h2 : finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [h1, h2]

/-- System edges embed into `localAncillaExt G m host`. -/
theorem localAncillaExt_adj_castAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) {u v : Fin n} (h : G.Adj u v) :
    (localAncillaExt G m host).graph.Adj (Fin.castAdd m u) (Fin.castAdd m v) := by
  change localAncillaAdj G m host (Fin.castAdd m u) (Fin.castAdd m v)
  unfold localAncillaAdj
  have h1 : finSumFinEquiv.symm (Fin.castAdd m u) = Sum.inl u := by
    rw [Equiv.symm_apply_eq]; rfl
  have h2 : finSumFinEquiv.symm (Fin.castAdd m v) = Sum.inl v := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [h1, h2]
  exact h

/-- `localAncillaExt` is an exact isometry on system qubits: distances between embedded system
vertices equal their exact distances in `G`. -/
theorem localAncillaExt_edist_eq {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (u v : Fin n) :
    (localAncillaExt G m host).graph.edist (Fin.castAdd m u) (Fin.castAdd m v) = G.edist u v := by
  refine le_antisymm ?_ ((localAncillaExt G m host).edist_le u v)
  by_cases htop : G.edist u v = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
    let f : G →g (localAncillaExt G m host).graph :=
      ⟨Fin.castAdd m, fun h => localAncillaExt_adj_castAdd G m host h⟩
    calc (localAncillaExt G m host).graph.edist (Fin.castAdd m u) (Fin.castAdd m v)
        ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le (p.map f)
      _ = (p.length : ℕ∞) := by rw [SimpleGraph.Walk.length_map]
      _ = G.edist u v := hp

/-- Lift an `n`-qubit observable `A` to the extended `N`-qubit register of a distance-preserving
extension `ext`, acting as `A` on `ext.emb` and as the identity off `ext.emb`. -/
@[expose] def liftToExt {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun y x => if AgreeOff ext.emb y x then A (y ∘ ext.emb) (x ∘ ext.emb) else 0

@[simp] theorem liftToExt_apply {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y x : Fin N → Bool) :
    liftToExt ext A y x = if AgreeOff ext.emb y x then A (y ∘ ext.emb) (x ∘ ext.emb) else 0 :=
  rfl

@[simp] theorem liftToExt_zero {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) :
    liftToExt ext (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
  ext y x
  simp only [liftToExt_apply, Matrix.zero_apply, ite_self]

@[simp] theorem liftToExt_one {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) :
    liftToExt ext (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  ext y x
  simp only [liftToExt_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [AgreeOff.refl, ↓reduceIte]
  · rw [ite_eq_right hyx]
    split_ifs with h h'
    · exact absurd ((glue_comp_of_agreeOff h).symm.trans
        (h' ▸ glue_comp_of_agreeOff (.refl ext.emb x))) hyx
    · rfl
    · rfl

theorem liftToExt_add {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (A + B) = liftToExt ext A + liftToExt ext B := by
  ext y x
  simp only [liftToExt_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem liftToExt_sub {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (A - B) = liftToExt ext A - liftToExt ext B := by
  ext y x
  simp only [liftToExt_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem liftToExt_smul {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (c • A) = c • liftToExt ext A := by
  ext y x
  simp only [liftToExt_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem liftToExt_conjTranspose {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (liftToExt ext A)ᴴ = liftToExt ext Aᴴ := by
  ext y x
  simp only [conjTranspose_apply, liftToExt_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero _

theorem liftToExt_mul {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (A * B) = liftToExt ext A * liftToExt ext B := by
  ext y x
  simp only [liftToExt_apply, Matrix.mul_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  split_ifs with hyx
  · have hiff (z : Fin N → Bool) : AgreeOff ext.emb y z ↔ AgreeOff ext.emb z x :=
      ⟨fun h => h.symm.trans hyx, fun h => hyx.trans h.symm⟩
    simp only [hiff, ← ite_and, and_self]
    exact (sum_agreeOff_comp ext.emb x fun w => A (y ∘ ext.emb) w * B w (x ∘ ext.emb)).symm
  · symm
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) hyx
    · rfl
    · rfl

theorem liftToExt_mem_unitaryGroup {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A ∈ unitaryGroup (Fin n → Bool) ℂ) :
    liftToExt ext A ∈ unitaryGroup (Fin N → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, liftToExt_conjTranspose, ← liftToExt_mul]
  have hAA : A * Aᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hA
  rw [hAA, liftToExt_one]

/-- Lifting the unitary matrix of a system circuit `C` agrees with `Circuit.mapWires ext.emb C`. -/
theorem liftToExt_circuit_matrix {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (C : Circuit n) :
    liftToExt ext (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Circuit.matrix (C.mapWires ext.emb) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  ext y x
  exact (Circuit.matrix_mapWires ext.emb C y x).symm

/-- Lifting an operator supported on `S ⊆ Fin n` yields an operator supported on `S.map ext.emb`. -/
theorem liftToExt_qubitSupportedOn {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (S.map ext.emb) (liftToExt ext A) := by
  rw [qubitSupportedOn_iff_entry] at hA ⊢
  obtain ⟨B, hB⟩ := hA
  refine ⟨fun u v =>
    B (fun i => u ⟨ext.emb i.val, Finset.mem_map_of_mem ext.emb i.property⟩)
      (fun i => v ⟨ext.emb i.val, Finset.mem_map_of_mem ext.emb i.property⟩),
    fun y x => ?_⟩
  rw [liftToExt_apply, hB (y ∘ ext.emb) (x ∘ ext.emb)]
  have hiff : (AgreeOff ext.emb y x ∧ ∀ j, j ∉ S → (y ∘ ext.emb) j = (x ∘ ext.emb) j) ↔
      (∀ j, j ∉ S.map ext.emb → y j = x j) := by
    constructor
    · rintro ⟨hoff, hS⟩ j hj
      by_cases hex : ∃ i, ext.emb i = j
      · obtain ⟨i, rfl⟩ := hex
        have hi : i ∉ S := fun h => hj (Finset.mem_map_of_mem ext.emb h)
        exact hS i hi
      · exact hoff j fun i hi => hex ⟨i, hi⟩
    · intro h
      refine ⟨fun j hj => h j fun hmem => ?_, fun i hi => h (ext.emb i) fun hmem => ?_⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hmem
        exact hj i hi
      · obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp hmem
        exact hi (ext.emb.injective heq ▸ hi')
  rw [← ite_and, if_congr hiff rfl rfl]
  rfl

/-- **Disjoint light cones on a distance-preserving ancilla extension**: if
`G.edist u v > 2 r · C.depth` on system sets `X, Y`, then the `r · C.depth`-balls around
`X.map ext.emb` and `Y.map ext.emb` in `ext.graph` are disjoint, contain the Heisenberg supports of
`liftToExt ext A` and `liftToExt ext B`, and the Heisenberg-evolved observables commute. -/
theorem layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt {n N : ℕ}
    {G : SimpleGraph (Fin n)} {r : ℕ} (ext : DistancePreservingExt G N)
    (C : LayeredLocalCircuit ext.graph r) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    Disjoint (graphBall ext.graph (X.map ext.emb) (r * C.depth))
      (graphBall ext.graph (Y.map ext.emb) (r * C.depth)) ∧
    QubitSupportedOn (graphBall ext.graph (X.map ext.emb) (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext A *
        (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) ∧
    QubitSupportedOn (graphBall ext.graph (Y.map ext.emb) (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext B *
        (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) ∧
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext A *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext B *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext B *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext A *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
  refine layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt C
    (liftToExt_qubitSupportedOn ext hA) (liftToExt_qubitSupportedOn ext hB) ?_
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
  exact lt_of_lt_of_le (hdist u hu v hv) (ext.edist_le u v)

end AncillaExtension

end Cslib.Quantum
