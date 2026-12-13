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
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GraphBall
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.LocalSupport
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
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

* `Cslib.Quantum.qubitConfigEquiv`, `Cslib.Quantum.qubitToQuditOp`: canonical transport between
  `n`-qubit operators on `Fin n → Bool` and `QuditOp n 2`.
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
-/

public section

namespace Cslib.Quantum

open Matrix Finset SimpleGraph Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Canonical qubit-to-qudit equivalence and operator support -/

section QubitSupport

variable {n : ℕ}

/-- Canonical equivalence between `n`-qubit bitstrings `Fin n → Bool` and `n`-qudit
configurations `QuditConfig n 2` (`Fin n → Fin 2`), acting coordinatewise via `finTwoEquiv.symm`. -/
@[expose] def qubitConfigEquiv (n : ℕ) : (Fin n → Bool) ≃ QuditConfig n 2 :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

private theorem qubitConfigEquiv_apply_eq_iff (y x : Fin n → Bool) (i : Fin n) :
    qubitConfigEquiv n y i = qubitConfigEquiv n x i ↔ y i = x i :=
  finTwoEquiv.symm.injective.eq_iff

private theorem qubitConfigEquiv_symm_apply_eq_iff (y x : QuditConfig n 2) (i : Fin n) :
    (qubitConfigEquiv n).symm y i = (qubitConfigEquiv n).symm x i ↔ y i = x i :=
  finTwoEquiv.injective.eq_iff

/-- Transport an `n`-qubit operator on `Fin n → Bool` to a `QuditOp n 2` via `qubitConfigEquiv`. -/
@[expose] def qubitToQuditOp (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : QuditOp n 2 :=
  A.submatrix (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm

private theorem qubitToQuditOp_apply (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y x : QuditConfig n 2) :
    qubitToQuditOp A y x = A ((qubitConfigEquiv n).symm y) ((qubitConfigEquiv n).symm x) :=
  rfl

private theorem qubitToQuditOp_injective : Function.Injective (@qubitToQuditOp n) := by
  intro A B h
  ext y x
  have hxy := congrArg (fun M : QuditOp n 2 => M (qubitConfigEquiv n y) (qubitConfigEquiv n x)) h
  simpa only [qubitToQuditOp_apply, Equiv.symm_apply_apply] using hxy

private theorem qubitToQuditOp_mul (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (A * B) = qubitToQuditOp A * qubitToQuditOp B :=
  (Matrix.submatrix_mul_equiv A B (qubitConfigEquiv n).symm
    (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm).symm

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

/-- Diagonal entries of products of disjoint-support qubit operators factorize on computational
basis states: `(A * B) x x = A x x * B x x`. -/
private theorem qubitSupportedOn_mul_diag_of_disjoint {S T : Finset (Fin n)} (hdisj : Disjoint S T)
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
    QubitSupportedOn S (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have h1 : qubitToQuditOp (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
    Matrix.submatrix_one_equiv (qubitConfigEquiv n).symm
  unfold QubitSupportedOn
  rw [h1]
  exact isSupportedOn_one S

theorem qubitSupportedOn_mul {S T : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    QubitSupportedOn (S ∪ T) (A * B) := by
  unfold QubitSupportedOn
  rw [qubitToQuditOp_mul]
  exact isSupportedOn_mul hA hB

private theorem qubitSupportedOn_mul_same {S : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn S B) :
    QubitSupportedOn S (A * B) := by
  simpa only [Finset.union_self] using qubitSupportedOn_mul hA hB

theorem qubitSupportedOn_conjTranspose {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn S Aᴴ :=
  isSupportedOn_conjTranspose hA

/-- Conjugating an operator supported on `S` by a unitary supported on a disjoint set `T` leaves
the operator unchanged (`Uᴴ * A * U = A`). -/
private theorem conjTranspose_mul_mul_of_disjoint_support {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (U : unitaryGroup (Fin n → Bool) ℂ)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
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
  (oneLocalOp i (M.submatrix finTwoEquiv finTwoEquiv)).submatrix
    (qubitConfigEquiv n) (qubitConfigEquiv n)

@[simp] theorem singleQubitOp_apply (i : Fin n) (M : Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    singleQubitOp i M y x = if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  simp only [singleQubitOp, submatrix_apply, oneLocalOp]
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
  have h : qubitToQuditOp (singleQubitOp i M) =
      oneLocalOp i (M.submatrix finTwoEquiv finTwoEquiv) := by
    ext y x
    simp only [qubitToQuditOp_apply, singleQubitOp, submatrix_apply, Equiv.apply_symm_apply]
  unfold QubitSupportedOn
  rw [h]
  exact oneLocalOp_isSupportedOn i (M.submatrix finTwoEquiv finTwoEquiv)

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

private theorem PlacedGate.wire_mem_wireSet (g : PlacedGate n) (i : Fin g.arity) :
    g.wires i ∈ g.wireSet :=
  (g.mem_wireSet _).mpr ⟨i, rfl⟩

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

private theorem PlacedGate.inv_inv (g : PlacedGate n) : g.inv.inv = g := by
  cases g with
  | mk arity gate wires =>
    simp only [PlacedGate.inv, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
    exact _root_.inv_inv gate

private theorem PlacedGate.matrix_inv (g : PlacedGate n) : g.inv.matrix = g.matrix⁻¹ := by
  unfold PlacedGate.matrix PlacedGate.inv
  exact map_inv (place g.wires) g.gate

/-- The inverse circuit, reversing gate order and inverting each placed gate. -/
@[expose] def Circuit.inv (C : Circuit n) : Circuit n :=
  (C.map PlacedGate.inv).reverse

private theorem Circuit.inv_nil : Circuit.inv ([] : Circuit n) = [] :=
  rfl

private theorem Circuit.inv_cons (g : PlacedGate n) (C : Circuit n) :
    Circuit.inv (g :: C) = Circuit.inv C ++ [g.inv] := by
  simp only [Circuit.inv, List.map_cons, List.reverse_cons]

private theorem Circuit.inv_append (C D : Circuit n) :
    Circuit.inv (C ++ D) = Circuit.inv D ++ Circuit.inv C := by
  simp only [Circuit.inv, List.map_append, List.reverse_append]

private theorem Circuit.inv_inv (C : Circuit n) : Circuit.inv (Circuit.inv C) = C := by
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

private theorem Circuit.matrix_inv_coe (C : Circuit n) :
    (Circuit.matrix (Circuit.inv C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  rw [Circuit.matrix_inv]
  rfl

/-- A placed gate `g` is **`r`-local** on an interaction graph `G` if every pair of qubits in its
wire set lies at graph distance at most `r`. -/
@[expose] def PlacedGate.IsLocal (G : SimpleGraph (Fin n)) (r : ℕ) (g : PlacedGate n) : Prop :=
  ∀ u ∈ g.wireSet, ∀ v ∈ g.wireSet, G.edist u v ≤ r

/-- A circuit `L` is an **`r`-local parallel layer** on `G` if its gates act on pairwise disjoint
wire sets and every gate in `L` is `r`-local on `G`. -/
@[expose] def IsLocalLayer (G : SimpleGraph (Fin n)) (r : ℕ) (L : Circuit n) : Prop :=
  L.Pairwise (fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet) ∧ ∀ g ∈ L, g.IsLocal G r

theorem IsLocalLayer.singleton {G : SimpleGraph (Fin n)} {r : ℕ} {g : PlacedGate n}
    (hg : g.IsLocal G r) : IsLocalLayer G r [g] :=
  ⟨List.pairwise_singleton _ _, fun _ h => by
    rw [List.mem_singleton.mp h]
    exact hg⟩

theorem IsLocalLayer.inv {G : SimpleGraph (Fin n)} {r : ℕ} {L : Circuit n}
    (hL : IsLocalLayer G r L) : IsLocalLayer G r L.inv := by
  refine ⟨?_, ?_⟩
  · rw [Circuit.inv, List.pairwise_reverse, List.pairwise_map]
    exact hL.1.imp fun h => h.symm
  · intro g hg
    rw [Circuit.inv, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact hL.2 g' hg'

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

/-- A single `r`-local parallel layer viewed as a depth-`1` layered local circuit. -/
@[expose] def ofLayer (L : Circuit n) (hL : IsLocalLayer G r L) : LayeredLocalCircuit G r where
  layers := [L]
  valid := fun L' hL' => by
    rw [List.mem_singleton.mp hL']
    exact hL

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

private theorem toCircuit_reverse (C : LayeredLocalCircuit G r) :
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
private theorem circuit_matrix_eq_filter_mul_filter_of_pairwise (L : Circuit n)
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
    sum_ring [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply]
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
private def localAncillaAdj {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (x y : Fin (n + m)) : Prop :=
  match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr k => host k = u
  | Sum.inr k, Sum.inl u => host k = u
  | Sum.inr _, Sum.inr _ => False

/-- The extended interaction graph on `Fin (n + m)` with `m` ancillas attached to their hosts. -/
private def localAncillaGraph {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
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
private def localAncillaProj {n m : ℕ} (host : Fin m → Fin n) (x : Fin (n + m)) : Fin n :=
  match finSumFinEquiv.symm x with
  | Sum.inl u => u
  | Sum.inr k => host k

private theorem localAncillaProj_castAdd {n m : ℕ} (host : Fin m → Fin n) (u : Fin n) :
    localAncillaProj host (Fin.castAdd m u) = u := by
  have h : finSumFinEquiv.symm (Fin.castAdd m u) = Sum.inl u := by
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

private theorem localAncillaGraph_edist_proj_le {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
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
def localAncillaExt {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) : DistancePreservingExt G (n + m) where
  graph := localAncillaGraph G m host
  emb := Fin.castAddEmb m
  edist_le := fun u v => by
    have h := localAncillaGraph_edist_proj_le G m host (Fin.castAdd m u) (Fin.castAdd m v)
    simpa only [localAncillaProj_castAdd, Fin.castAddEmb_apply] using h

/-- The system-qubit embedding of `localAncillaExt G m host` is `Fin.castAddEmb m`. -/
@[simp] theorem localAncillaExt_emb {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) :
    (localAncillaExt G m host).emb = Fin.castAddEmb m := by
  rfl

/-- System vertices in `localAncillaExt G m host` are adjacent iff they are adjacent in `G`. -/
@[simp] theorem localAncillaExt_adj_castAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (u v : Fin n) :
    (localAncillaExt G m host).graph.Adj (Fin.castAdd m u) (Fin.castAdd m v) ↔ G.Adj u v := by
  change localAncillaAdj G m host (Fin.castAdd m u) (Fin.castAdd m v) ↔ G.Adj u v
  unfold localAncillaAdj
  have h1 : finSumFinEquiv.symm (Fin.castAdd m u) = Sum.inl u := (Equiv.symm_apply_eq _).mpr rfl
  have h2 : finSumFinEquiv.symm (Fin.castAdd m v) = Sum.inl v := (Equiv.symm_apply_eq _).mpr rfl
  simp only [h1, h2]

/-- A system vertex `u` is adjacent to ancilla `k` in `localAncillaExt G m host` iff
`host k = u`. -/
@[simp] theorem localAncillaExt_adj_castAdd_natAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (u : Fin n) (k : Fin m) :
    (localAncillaExt G m host).graph.Adj (Fin.castAdd m u) (Fin.natAdd n k) ↔ host k = u := by
  change localAncillaAdj G m host (Fin.castAdd m u) (Fin.natAdd n k) ↔ host k = u
  unfold localAncillaAdj
  have hu : finSumFinEquiv.symm (Fin.castAdd m u) = Sum.inl u := (Equiv.symm_apply_eq _).mpr rfl
  have hk : finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k := (Equiv.symm_apply_eq _).mpr rfl
  simp only [hu, hk]

/-- Ancilla vertices in `localAncillaExt G m host` are never adjacent to one another. -/
@[simp] theorem localAncillaExt_adj_natAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (k₁ k₂ : Fin m) :
    ¬ (localAncillaExt G m host).graph.Adj (Fin.natAdd n k₁) (Fin.natAdd n k₂) := by
  change ¬ localAncillaAdj G m host (Fin.natAdd n k₁) (Fin.natAdd n k₂)
  unfold localAncillaAdj
  have h1 : finSumFinEquiv.symm (Fin.natAdd n k₁) = Sum.inr k₁ := (Equiv.symm_apply_eq _).mpr rfl
  have h2 : finSumFinEquiv.symm (Fin.natAdd n k₂) = Sum.inr k₂ := (Equiv.symm_apply_eq _).mpr rfl
  simp only [h1, h2, not_false_eq_true]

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
      ⟨Fin.castAdd m, fun h => (localAncillaExt_adj_castAdd G m host _ _).mpr h⟩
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

private theorem liftToExt_eq_submatrix_kronecker_one {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext A =
      (A ⊗ₖ (1 : Matrix ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)
        ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool) ℂ)).submatrix
        (splitEquiv ext.emb) (splitEquiv ext.emb) := by
  ext y x
  simp only [liftToExt_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, splitEquiv_apply_fst, splitEquiv_apply_snd]
  have hiff : AgreeOff ext.emb y x ↔
      (fun j : {j : Fin N // ¬∃ i, ext.emb i = j} => y j.val) = fun j => x j.val :=
    ⟨fun h => funext fun j => h j.val fun i hi => j.property ⟨i, hi⟩,
     fun h j hj => congrFun h ⟨j, fun ⟨i, hi⟩ => hj i hi⟩⟩
  by_cases h : AgreeOff ext.emb y x
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Lifting observables to a distance-preserving extension is multiplicative. -/
theorem liftToExt_mul {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (A * B) = liftToExt ext A * liftToExt ext B := by
  rw [liftToExt_eq_submatrix_kronecker_one, liftToExt_eq_submatrix_kronecker_one,
    liftToExt_eq_submatrix_kronecker_one,
    Matrix.submatrix_mul_equiv _ _ (splitEquiv ext.emb) (splitEquiv ext.emb) (splitEquiv ext.emb),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Tensor product of a system state `ψ_sys : Qubits n` and an ancilla state `ψ_anc` on the
complementary wires of a distance-preserving extension `ext`. -/
@[expose] noncomputable def tensorExt {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) : Qubits N :=
  reindexVec (splitEquiv ext.emb).symm (prodState ψ_sys ψ_anc)

/-- Norm of a tensor-product state on a distance-preserving extension. -/
theorem norm_tensorExt {n N : ℕ} {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) :
    ‖tensorExt ext ψ_sys ψ_anc‖ = ‖ψ_sys‖ * ‖ψ_anc‖ := by
  rw [tensorExt, LinearIsometryEquiv.norm_map, norm_prodState]

/-- Applying a lifted observable to a tensor-product state acts on the system factor and leaves
the ancilla factor unchanged. -/
theorem liftToExt_mulVec_tensorExt {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) :
    liftToExt ext A *ᵥ (tensorExt ext ψ_sys ψ_anc).ofLp =
      (tensorExt ext (WithLp.toLp 2 (A *ᵥ ψ_sys.ofLp)) ψ_anc).ofLp := by
  rw [liftToExt_eq_submatrix_kronecker_one, Matrix.submatrix_mulVec_equiv]
  have hcomp : (tensorExt ext ψ_sys ψ_anc).ofLp ∘ (splitEquiv ext.emb).symm =
      (prodState ψ_sys ψ_anc).ofLp := by
    ext p
    simp only [Function.comp_apply, tensorExt, reindexVec_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
  rw [hcomp, kronecker_mulVec_prodState, Matrix.one_mulVec]
  funext x
  simp only [Function.comp_apply, tensorExt, reindexVec_apply, Equiv.symm_symm, prodState_apply]

/-- Lifting an `n`-qubit observable to a distance-preserving extension preserves its L2 operator
norm. -/
theorem norm_liftToExt {n N : ℕ} {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖liftToExt ext A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
    intro v
    let e := splitEquiv ext.emb
    let vSlice (r : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool) : Qubits n :=
      WithLp.toLp 2 fun b => v.ofLp (e.symm (b, r))
    have hv_sq : ‖v‖ ^ 2 = ∑ r, ‖vSlice r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        (Fintype.sum_equiv e.symm (fun p => ‖v.ofLp (e.symm p)‖ ^ 2) _ fun _ => rfl).symm,
        Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun r _ => (EuclideanSpace.norm_sq_eq (vSlice r)).symm
    have hact (b : Fin n → Bool) (r : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool) :
        (liftToExt ext A *ᵥ v.ofLp) (e.symm (b, r)) = (A *ᵥ (vSlice r).ofLp) b := by
      rw [liftToExt_eq_submatrix_kronecker_one, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
        Equiv.apply_symm_apply, Matrix.kronecker_one_mulVec_apply]
      rfl
    have hAv_sq : ‖Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A) v‖ ^ 2 ≤
        (‖A‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, hv_sq, Finset.mul_sum,
        (Fintype.sum_equiv e.symm (fun p => ‖(liftToExt ext A *ᵥ v.ofLp) (e.symm p)‖ ^ 2) _
          fun _ => rfl).symm, Fintype.sum_prod_type_right]
      refine Finset.sum_le_sum fun r _ => ?_
      have hsum : ∑ b : Fin n → Bool, ‖(liftToExt ext A *ᵥ v.ofLp) (e.symm (b, r))‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A (vSlice r)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun b _ => by rw [hact b r]; rfl
      rw [hsum, ← mul_pow]
      have hle := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A) (vSlice r)
      rw [show ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A‖ = ‖A‖ from
        (Matrix.l2_opNorm_def A).symm] at hle
      gcongr
    change ‖Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A) v‖ ≤ ‖A‖ * ‖v‖
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A) v),
      mul_nonneg (norm_nonneg A) (norm_nonneg v)]
  · rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (norm_nonneg (liftToExt ext A))]
    intro v
    let anc0 : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool) := ket (fun _ => false)
    have hanc0 : ‖anc0‖ = 1 := norm_ket _
    have hnorm_v : ‖tensorExt ext v anc0‖ = ‖v‖ := by rw [norm_tensorExt, hanc0, mul_one]
    have hnorm_Av : ‖Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A)
        (tensorExt ext v anc0)‖ =
        ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v‖ := by
      have heq : Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A)
          (tensorExt ext v anc0) =
          tensorExt ext (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v) anc0 :=
        WithLp.ofLp_injective 2 (liftToExt_mulVec_tensorExt ext A v anc0)
      rw [heq, norm_tensorExt, hanc0, mul_one]
    change ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A v‖ ≤ ‖liftToExt ext A‖ * ‖v‖
    rw [← hnorm_Av, ← hnorm_v, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm _ _

end AncillaExtension

end Cslib.Quantum
