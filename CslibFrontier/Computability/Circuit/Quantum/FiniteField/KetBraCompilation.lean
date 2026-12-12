/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.Specializations
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Deformation
import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active-qubit doubled ket–bra compilation over arbitrary ring homomorphisms

This module compiles an exact (possibly uniformly postselected) quantum circuit
`Q : Cslib.Quantum.Circuit N` with entries in a conjugate-closed subring `R ⊆ ℂ`, arbitrary
ancillas, and arbitrarily many 1-qubit gates into a sparse doubled ket–bra Boolean tensor network
(`Cslib.Circuits.Frontier.TensorNetwork`) over any commutative ring `K` via a unital ring
homomorphism `π : R →+* K`:

1. **Inactive-ancilla elimination (`restrictCircuit`, `projProb_filter_active`,
   `projProb_restrictCircuit`):**
   Every qubit untouched by any multi-qubit gate (`arity ≥ 2`) or output/postselection projection
   `O` contributes a unitary factor `V† V = 1` (and every `0`-arity global-phase gate cancels as
   `|λ|² = 1`), leaving `k ≤ r * s₂ + |O|` active qubits completely independent of the ancilla
   count `m`.
2. **1-qubit gate fusion (`fuseOneQubit`, `fuseOneQubit_matrix`, `fuseOneQubit_length`):**
   Walking the active circuit with a 1-qubit unitary buffer absorbs arbitrarily long runs of
   1-qubit gates directly into downstream multi-qubit gates plus one final 1-qubit layer
   (`Cslib.Quantum.singleLayerCircuit`), preserving `Q.matrix` and ring membership `HasEntriesIn R`
   while cutting the gate count to `s₂ + k ≤ (r + 1) * s₂ + |O|`, completely independent of the
   number of 1-qubit gates.
3. **Sparse doubled ket–bra tensor network (`ketBraNetwork`, `compiledKetBraNetwork`,
   `compileExactQuantumCircuit`):**
   Compiling the fused active circuit and its conjugate copy into a loopless Boolean
   `TensorNetwork K Bool V E` via `π : R →+* K` produces a network whose underlying multigraph is
   independent of the input `x`, target projection `target`, and specialization `π`, with:
   * `|V| = 2 * s₂ + 3 * k ≤ (3 * r + 2) * s₂ + 3 * |O|` vertices,
   * `|E| ≤ 4 * r * s₂ + 2 * |O|` edges,
   * `MaxDegreeLE (2 * r)` (for `1 ≤ r`),
   * exact contraction `N.contraction = π (projProb Q x O target)`, hence
     `π α * (if y = f x then 1 else 0)` whenever `‖Π_{out=y, post=b} Q |x, 0^m⟩‖² = α [y = f x]`.

## Main definitions

* `Cslib.Quantum.FiniteField.projProb`: the projected measurement probability
  `⟨x| Q† Π_{O, target} Q |x⟩ = ‖Π_{O, target} Q |x⟩‖₂²` in `ℂ`.
* `Cslib.Quantum.FiniteField.padAncilla`: zero-ancilla padding `|x, 0^m⟩` on `n + m` qubits.
* `Cslib.Quantum.FiniteField.multiQubitCount`,
  `Cslib.Quantum.FiniteField.multiQubitWires`,
  `Cslib.Quantum.FiniteField.activeWires`,
  `Cslib.Quantum.FiniteField.isActiveGate`,
  `Cslib.Quantum.FiniteField.restrictCircuit`: active-qubit identification, gate predicate, and
  restriction.
* `Cslib.Quantum.FiniteField.activeEmb`: canonical order embedding of active qubits.
* `Cslib.Quantum.FiniteField.fuseOneQubit`,
  `Cslib.Quantum.FiniteField.activeFusedCircuit`: active-qubit 1-qubit gate fusion.
* `Cslib.Quantum.FiniteField.KetBraVertex`,
  `Cslib.Quantum.FiniteField.ketBraVertexEquiv`,
  `Cslib.Quantum.FiniteField.KetEdge`,
  `Cslib.Quantum.FiniteField.KetBraEdge`,
  `Cslib.Quantum.FiniteField.ketBraNetwork`,
  `Cslib.Quantum.FiniteField.compiledKetBraNetwork`: the sparse doubled ket–bra Boolean
  tensor network over `K`.

## Main results

* `Cslib.Quantum.FiniteField.projProb_eq_sum_norm_sq`,
  `Cslib.Quantum.FiniteField.projProb_mem`,
  `Cslib.Quantum.FiniteField.projProb_smul_unit`: equality with `‖Π_{O, target} Q |x⟩‖₂²`,
  membership in any conjugate-closed subring `R`, and global-phase invariance.
* `Cslib.Quantum.FiniteField.card_activeWires_le`,
  `Cslib.Quantum.FiniteField.activeEmb_strictMono`,
  `Cslib.Quantum.FiniteField.projProb_filter_active`,
  `Cslib.Quantum.FiniteField.projProb_restrictCircuit`: inactive-ancilla elimination.
* `Cslib.Quantum.FiniteField.fuseOneQubit_nil`,
  `Cslib.Quantum.FiniteField.multiQubitCount_fuseOneQubit`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_matrix`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_length`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_hasEntriesIn`: exact 1-qubit gate fusion.
* `Cslib.Quantum.FiniteField.ketBraNetwork_src`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tgt`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tensor_ket`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tensor_bra`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tensor_glue`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_eq_map`,
  `Cslib.Quantum.FiniteField.contraction_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.loopless_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.maxDegreeLE_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.toMultigraph_ketBraNetwork_eq`: field equations, ring-hom transport,
  contraction, looplessness, degree bound, and multigraph invariance of `ketBraNetwork`.
* `Cslib.Quantum.FiniteField.activeFusedCircuit_hasEntriesIn`,
  `Cslib.Quantum.FiniteField.compiledKetBraNetwork_eq`,
  `Cslib.Quantum.FiniteField.contraction_compiledKetBraNetwork`,
  `Cslib.Quantum.FiniteField.loopless_compiledKetBraNetwork`,
  `Cslib.Quantum.FiniteField.maxDegreeLE_compiledKetBraNetwork`,
  `Cslib.Quantum.FiniteField.card_compiledKetBraVertex_le`,
  `Cslib.Quantum.FiniteField.card_compiledKetBraEdge_le`,
  `Cslib.Quantum.FiniteField.toMultigraph_compiledKetBraNetwork_eq`: standalone API for
  `compiledKetBraNetwork`.
* `Cslib.Quantum.FiniteField.compileExactQuantumCircuit`,
  `Cslib.Quantum.FiniteField.compileExactQuantumCircuit_normalized`: end-to-end exact and uniformly
  postselected quantum circuit compilation on `n + m` qubits with `ℓ` output wires and `p`
  postselection wires.
-/

public section

namespace Cslib.Quantum.FiniteField

open Matrix Cslib.Quantum Cslib.Circuits.Frontier
open scoped Finset

/-! ### Projected measurement probability and exact computation -/

/-- The complex projected measurement probability
`⟨x| Q† Π_{O, target} Q |x⟩ = ∑_{z : ∀ q ∈ O, z q = target q} star (Q z x) * (Q z x)`. -/
noncomputable def projProb {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool) : ℂ :=
  ∑ z : Fin N → Bool,
    if ∀ q ∈ O, z q = target q then
      star ((Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x) *
        (Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x
    else 0

theorem projProb_eq {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb Q x O target =
      ∑ z : Fin N → Bool,
        if ∀ q ∈ O, z q = target q then
          star ((Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x) *
            (Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x
        else 0 := by rfl

/-- `projProb` equals the squared Euclidean norm `‖Π_{O, target} Q |x⟩‖₂²`. -/
theorem projProb_eq_sum_norm_sq {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb Q x O target =
      ((∑ z : Fin N → Bool,
          if ∀ q ∈ O, z q = target q then ‖(Q.run x).ofLp z‖ ^ 2 else 0 : ℝ) : ℂ) := by
  rw [projProb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [Circuit.run, Circuit.eval_ket_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  · simp

/-- If every gate of `Q` has entries in a conjugate-closed subring `R ⊆ ℂ`, then
`projProb Q x O target ∈ R`. -/
theorem projProb_mem {N : ℕ} {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    {Q : Circuit N}
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    (x : Fin N → Bool) (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb Q x O target ∈ R := by
  have hM := HasEntriesIn.circuitMatrix hQ
  rw [projProb]
  refine sum_mem fun z _ => ?_
  split_ifs
  · exact mul_mem (hstar (hM z x)) (hM z x)
  · exact zero_mem R

/-- Global-phase invariance of `projProb`: if two circuit unitaries differ by a scalar multiple `z`
(automatically `‖z‖ = 1` by unitarity), they yield identical `projProb` values. -/
theorem projProb_smul_unit {N : ℕ} {C₁ C₂ : Circuit N} {z : ℂ}
    (h : (C₁.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      z • (C₂.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
    (x : Fin N → Bool) (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb C₁ x O target = projProb C₂ x O target := by
  have hrun : C₁.run x = z • C₂.run x := by
    ext y
    simp only [Circuit.run, Circuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, h,
      Matrix.smul_apply, smul_eq_mul]
  have hz : ‖z‖ = 1 := by
    have hn := congrArg (‖·‖) hrun
    rw [Circuit.norm_run, norm_smul, Circuit.norm_run, mul_one] at hn
    exact hn.symm
  rw [projProb_eq_sum_norm_sq, projProb_eq_sum_norm_sq]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [hrun, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
  · rfl

/-- Padding an `n`-bit input `x` with `m` zero-initialized ancilla qubits `|x, 0^m⟩`. -/
def padAncilla (n m : ℕ) (x : Fin n → Bool) : Fin (n + m) → Bool :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else false

theorem padAncilla_apply (n m : ℕ) (x : Fin n → Bool) (i : Fin (n + m)) :
    padAncilla n m x i = if h : (i : ℕ) < n then x ⟨i, h⟩ else false := by rfl

/-! ### Inactive-ancilla elimination -/

/-- Number of multi-qubit (`arity ≥ 2`) gates in a circuit. -/
@[expose] def multiQubitCount {N : ℕ} (Q : Circuit N) : ℕ :=
  Q.countP fun g => decide (2 ≤ g.arity)

theorem multiQubitCount_eq {N : ℕ} (Q : Circuit N) :
    multiQubitCount Q = Q.countP (fun g => decide (2 ≤ g.arity)) := by rfl

/-- Mapping circuit wires through an embedding preserves the number of multi-qubit gates. -/
theorem multiQubitCount_mapWires {p N : ℕ} (e : Fin p ↪ Fin N)
    (Q : Circuit p) :
    multiQubitCount (Circuit.mapWires e Q) = multiQubitCount Q := by
  rw [multiQubitCount_eq, multiQubitCount_eq, Circuit.mapWires, List.countP_map]
  rfl

/-- Set of all qubits touched by at least one multi-qubit (`arity ≥ 2`) gate. -/
@[expose] def multiQubitWires {N : ℕ} : Circuit N → Finset (Fin N)
  | [] => ∅
  | g :: C =>
      if 2 ≤ g.arity then Finset.univ.image g.wires ∪ multiQubitWires C else multiQubitWires C

theorem mem_multiQubitWires_iff {N : ℕ} {Q : Circuit N} {q : Fin N} :
    q ∈ multiQubitWires Q ↔ ∃ g ∈ Q, 2 ≤ g.arity ∧ ∃ i, g.wires i = q := by
  induction Q with
  | nil => simp [multiQubitWires]
  | cons g C ih =>
    simp only [multiQubitWires, List.mem_cons]
    by_cases h2 : 2 ≤ g.arity
    · simp only [h2, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, ih]
      constructor
      · rintro (⟨i, hi⟩ | ⟨g', hg', h2', hi'⟩)
        · exact ⟨g, Or.inl rfl, h2, i, hi⟩
        · exact ⟨g', Or.inr hg', h2', hi'⟩
      · rintro ⟨g', rfl | hg', h2', hi'⟩
        · exact Or.inl hi'
        · exact Or.inr ⟨g', hg', h2', hi'⟩
    · simp only [h2, ↓reduceIte, ih]
      constructor
      · rintro ⟨g', hg', h2', hi'⟩
        exact ⟨g', Or.inr hg', h2', hi'⟩
      · rintro ⟨g', rfl | hg', h2', hi'⟩
        · exact absurd h2' h2
        · exact ⟨g', hg', h2', hi'⟩

theorem card_multiQubitWires_le {N r : ℕ} {Q : Circuit N} (hr : ∀ g ∈ Q, g.arity ≤ r) :
    (multiQubitWires Q).card ≤ r * multiQubitCount Q := by
  induction Q with
  | nil => simp [multiQubitWires, multiQubitCount]
  | cons g C ih =>
    have hC := ih fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hg : g.arity ≤ r := hr g (List.mem_cons_self ..)
    by_cases h2 : 2 ≤ g.arity
    · have hcnt : multiQubitCount (g :: C) = multiQubitCount C + 1 := by
        simp [multiQubitCount, h2]
      rw [multiQubitWires, ite_eq_left h2, hcnt]
      have himg : (Finset.univ.image g.wires).card ≤ r := by
        calc
          (Finset.univ.image g.wires).card ≤ (Finset.univ : Finset (Fin g.arity)).card :=
            Finset.card_image_le
          _ = g.arity := by simp
          _ ≤ r := hg
      have hunion := Finset.card_union_le (Finset.univ.image g.wires) (multiQubitWires C)
      linarith
    · have hcnt : multiQubitCount (g :: C) = multiQubitCount C := by
        simp [multiQubitCount, h2]
      rw [multiQubitWires, ite_eq_right h2, hcnt]
      exact hC

/-- The active qubits of a circuit `Q` with measured/projected qubits `O`: all qubits touched by
multi-qubit gates together with `O`. -/
@[expose] def activeWires {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) : Finset (Fin N) :=
  multiQubitWires Q ∪ O

theorem activeWires_eq {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    activeWires Q O = multiQubitWires Q ∪ O := by rfl

theorem mem_activeWires_iff {N : ℕ} {Q : Circuit N} {O : Finset (Fin N)} {q : Fin N} :
    q ∈ activeWires Q O ↔ (∃ g ∈ Q, 2 ≤ g.arity ∧ ∃ i, g.wires i = q) ∨ q ∈ O := by
  rw [activeWires, Finset.mem_union, mem_multiQubitWires_iff]

/-- Active qubit count bound: `|activeWires Q O| ≤ r * s₂ + |O|`, independent of ancilla count. -/
theorem card_activeWires_le {N r : ℕ} {Q : Circuit N} (O : Finset (Fin N))
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    (activeWires Q O).card ≤ r * multiQubitCount Q + O.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right (card_multiQubitWires_le hr) _)

/-- Predicate picking active gates (`arity ≥ 1` with all wires inside `A`). -/
@[expose] def isActiveGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N) : Bool :=
  decide (1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A)

theorem isActiveGate_eq {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N) :
    isActiveGate A g = decide (1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A) := by rfl

private lemma filter_active_inactive_disjoint {N : ℕ} {A : Finset (Fin N)} {Q : Circuit N}
    (hmulti : multiQubitWires Q ⊆ A) {g₁ g₂ : PlacedGate N}
    (hg₁ : g₁ ∈ Q.filter (isActiveGate A)) (hg₂ : g₂ ∈ Q.filter (fun g => !isActiveGate A g)) :
    ∀ i j, g₁.wires i ≠ g₂.wires j := by
  intro i j hij
  rw [List.mem_filter] at hg₁ hg₂
  have h1 : 1 ≤ g₁.arity ∧ ∀ i', g₁.wires i' ∈ A := by
    simpa only [isActiveGate, decide_eq_true_eq] using hg₁.2
  have h2 : ¬(1 ≤ g₂.arity ∧ ∀ j', g₂.wires j' ∈ A) := by
    simpa only [isActiveGate, Bool.not_eq_true', decide_eq_false_iff_not] using hg₂.2
  by_cases hge2 : 2 ≤ g₂.arity
  · apply h2
    refine ⟨by omega, fun j' => hmulti ?_⟩
    exact mem_multiQubitWires_iff.mpr ⟨g₂, hg₂.1, hge2, j', rfl⟩
  · have har : g₂.arity = 1 := by
      have hpos : 0 < g₂.arity := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ j))
      omega
    apply h2
    refine ⟨by omega, fun j' => ?_⟩
    have hjj : j' = j := Fin.ext (by omega)
    rw [hjj, ← hij]
    exact h1.2 i

/-- Splitting `Circuit.matrix Q` into its inactive gates followed by its active gates when every
multi-qubit gate wire lies inside `A`. -/
theorem circuit_matrix_split_active {N : ℕ} (A : Finset (Fin N)) (Q : Circuit N)
    (hmulti : multiQubitWires Q ⊆ A) :
    Circuit.matrix Q = Circuit.matrix (Q.filter (fun g => !isActiveGate A g)) *
      Circuit.matrix (Q.filter (isActiveGate A)) := by
  induction Q with
  | nil => simp
  | cons g C ih =>
    have hmultiC : multiQubitWires C ⊆ A := fun q hq => hmulti <| by
      rw [mem_multiQubitWires_iff] at hq ⊢
      obtain ⟨g', hg', h2, hi⟩ := hq
      exact ⟨g', List.mem_cons_of_mem _ hg', h2, hi⟩
    rw [Circuit.matrix_cons, ih hmultiC]
    cases ha : isActiveGate A g
    · simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        Circuit.matrix_cons]
      have hcomm : Circuit.matrix (C.filter (isActiveGate A)) * g.matrix =
          g.matrix * Circuit.matrix (C.filter (isActiveGate A)) := by
        simpa [Circuit.matrix_cons, Circuit.matrix_nil] using
          Circuit.matrix_comm_of_disjoint (C₁ := C.filter (isActiveGate A)) (C₂ := [g])
            fun g' hg' g₂ hg₂ => by
              simp only [List.mem_singleton] at hg₂; subst hg₂
              exact filter_active_inactive_disjoint hmulti
                (by rw [List.mem_filter] at hg' ⊢; exact ⟨List.mem_cons_of_mem _ hg'.1, hg'.2⟩)
                (by rw [List.mem_filter]; exact ⟨List.mem_cons_self .., by simp [ha]⟩)
      rw [mul_assoc, hcomm, ← mul_assoc]
    · simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Circuit.matrix_cons, mul_assoc]

/-- Canonical order embedding of an active-qubit set `A : Finset (Fin N)` into `Fin N`. -/
@[expose] def activeEmb {N : ℕ} (A : Finset (Fin N)) : Fin A.card ↪ Fin N :=
  (A.orderEmbOfFin rfl).toEmbedding

/-- `activeEmb A` is strictly monotone. -/
theorem activeEmb_strictMono {N : ℕ} (A : Finset (Fin N)) : StrictMono (activeEmb A) :=
  (A.orderEmbOfFin rfl).strictMono

theorem activeEmb_mem {N : ℕ} (A : Finset (Fin N)) (i : Fin A.card) :
    activeEmb A i ∈ A :=
  Finset.orderEmbOfFin_mem A rfl i

theorem exists_activeEmb_eq {N : ℕ} (A : Finset (Fin N)) {q : Fin N} (hq : q ∈ A) :
    ∃ i : Fin A.card, activeEmb A i = q := by
  have hr : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) :=
    Finset.range_orderEmbOfFin A rfl
  have hq' : q ∈ Set.range (A.orderEmbOfFin rfl) := hr.symm ▸ hq
  exact hq'

/-- Restrict a placed gate `g` whose wires all lie in `A` to the reduced register `Fin A.card`. -/
@[expose] noncomputable def restrictGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N)
    (hg : ∀ i, g.wires i ∈ A) : PlacedGate A.card :=
  ⟨g.arity, g.gate,
    ⟨fun i => (exists_activeEmb_eq A (hg i)).choose, fun i j hij => by
      have hi := (exists_activeEmb_eq A (hg i)).choose_spec
      have hj := (exists_activeEmb_eq A (hg j)).choose_spec
      exact g.wires.injective (hi.symm.trans ((congrArg (activeEmb A) hij).trans hj))⟩⟩

private lemma mapWires_restrictGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N)
    (hg : ∀ i, g.wires i ∈ A) :
    (restrictGate A g hg).mapWires (activeEmb A) = g := by
  rcases g with ⟨arity, gate, wires⟩
  simp only [PlacedGate.mapWires, restrictGate, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  apply Function.Embedding.ext
  intro i
  exact (exists_activeEmb_eq A (hg i)).choose_spec

/-- Restricting a circuit `Q` to its active gates on the reduced register `Fin A.card`. -/
@[expose] noncomputable def restrictCircuit {N : ℕ} (A : Finset (Fin N)) :
    Circuit N → Circuit A.card
  | [] => []
  | g :: C =>
      if h : 1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A then
        restrictGate A g h.2 :: restrictCircuit A C
      else
        restrictCircuit A C

theorem mapWires_restrictCircuit {N : ℕ} (A : Finset (Fin N)) (Q : Circuit N) :
    Circuit.mapWires (activeEmb A) (restrictCircuit A Q) = Q.filter (isActiveGate A) := by
  induction Q with
  | nil => rfl
  | cons g C ih =>
    simp only [restrictCircuit, List.filter_cons, isActiveGate]
    by_cases h : 1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A
    · simp only [h, implies_true, and_self, ↓reduceDIte, decide_true, ↓reduceIte,
        Circuit.mapWires_cons, mapWires_restrictGate, ih]
    · simp only [h, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

private lemma mem_filter_of_mem_restrictCircuit {N : ℕ} (A : Finset (Fin N)) {Q : Circuit N}
    {g : PlacedGate A.card} (hg : g ∈ restrictCircuit A Q) :
    g.mapWires (activeEmb A) ∈ Q ∧ isActiveGate A (g.mapWires (activeEmb A)) = true := by
  have hmem : g.mapWires (activeEmb A) ∈ Circuit.mapWires (activeEmb A) (restrictCircuit A Q) :=
    List.mem_map_of_mem hg
  rw [mapWires_restrictCircuit, List.mem_filter] at hmem
  exact hmem

theorem restrictCircuit_arity_pos {N : ℕ} (A : Finset (Fin N)) (Q : Circuit N) :
    ∀ g ∈ restrictCircuit A Q, 1 ≤ g.arity := fun _ hg => by
  have h := (mem_filter_of_mem_restrictCircuit A hg).2
  rw [isActiveGate, decide_eq_true_iff] at h
  exact h.1

theorem restrictCircuit_arity_le {N r : ℕ} (A : Finset (Fin N)) {Q : Circuit N}
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    ∀ g ∈ restrictCircuit A Q, g.arity ≤ r :=
  fun _ hg => hr _ (mem_filter_of_mem_restrictCircuit A hg).1

theorem restrictCircuit_multiQubitCount {N : ℕ} (A : Finset (Fin N)) {Q : Circuit N}
    (hmulti : multiQubitWires Q ⊆ A) :
    multiQubitCount (restrictCircuit A Q) = multiQubitCount Q := by
  rw [← multiQubitCount_mapWires (activeEmb A), mapWires_restrictCircuit,
    multiQubitCount, multiQubitCount, List.countP_filter]
  refine List.countP_congr fun g hg => ?_
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · exact fun h => h.1
  · intro h2
    refine ⟨h2, ?_⟩
    rw [isActiveGate, decide_eq_true_iff]
    exact ⟨by omega, fun i => hmulti (mem_multiQubitWires_iff.mpr ⟨g, hg, h2, i, rfl⟩)⟩

theorem restrictCircuit_hasEntriesIn {N : ℕ} {R : Subring ℂ} (A : Finset (Fin N)) {Q : Circuit N}
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ restrictCircuit A Q,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fun _ hg => hQ _ (mem_filter_of_mem_restrictCircuit A hg).1

/-- Filtering out all inactive gates (off `A`) preserves `projProb` identically (`V† V = I`). -/
theorem projProb_filter_active {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O A : Finset (Fin N)) (target : Fin N → Bool)
    (hOA : O ⊆ A) (hmulti : multiQubitWires Q ⊆ A) :
    projProb Q x O target = projProb (Q.filter (isActiveGate A)) x O target := by
  let Q_act : Circuit N := Q.filter (isActiveGate A)
  let Q_inact : Circuit N := Q.filter (fun g => !isActiveGate A g)
  have hsplit : Circuit.matrix Q = Circuit.matrix Q_inact * Circuit.matrix Q_act :=
    circuit_matrix_split_active A Q hmulti
  have hinact_off : ∀ g ∈ Q_inact, ∀ q ∈ O, ∀ i, g.wires i ≠ q := by
    intro g hg q hq i hi
    rw [List.mem_filter] at hg
    have hnot : ¬(1 ≤ g.arity ∧ ∀ i', g.wires i' ∈ A) := by
      simpa only [isActiveGate, Bool.not_eq_true', decide_eq_false_iff_not] using hg.2
    by_cases h2 : 2 ≤ g.arity
    · exact hnot ⟨by omega, fun i' => hmulti (mem_multiQubitWires_iff.mpr ⟨g, hg.1, h2, i', rfl⟩)⟩
    · have har : g.arity = 1 := by
        have hpos : 0 < g.arity := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
        omega
      refine hnot ⟨by omega, fun i' => ?_⟩
      have hii : i' = i := Fin.ext (by omega)
      rw [hii, hi]
      exact hOA hq
  have hinact_agree : ∀ z v : Fin N → Bool,
      (Circuit.matrix Q_inact : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z v ≠ 0 →
      ((∀ q ∈ O, z q = target q) ↔ (∀ q ∈ O, v q = target q)) := by
    intro z v hzv
    have heq : ∀ q ∈ O, z q = v q := fun q hq => by
      by_contra hne
      exact hzv (Circuit.matrix_eq_zero_of_ne (fun g hg i => hinact_off g hg q hq i) hne)
    exact ⟨fun h q hq => (heq q hq) ▸ h q hq, fun h q hq => (heq q hq).symm ▸ h q hq⟩
  have hproj_norm : ∀ (C : Circuit N),
      projProb C x O target =
        ((‖projOutcomes (fun z => ∀ q ∈ O, z q = target q) (C.run x)‖ ^ 2 : ℝ) : ℂ) := fun C => by
    rw [projProb_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [projOutcomes_apply]
    split_ifs <;> simp
  have hrun : Q.run x = Q_inact.eval (Q_act.run x) := by
    simp only [Circuit.run, Circuit.eval, hsplit, unitaryEquiv_mul]
  rw [hproj_norm Q, hproj_norm Q_act, hrun, ← Circuit.eval_projOutcomes _ hinact_agree,
    Circuit.norm_eval]

/-- **Inactive-ancilla elimination:** for any active-qubit superset `A` containing `O` and all
multi-qubit wires of `Q`, all inactive qubits drop out identically (`V† V = I`), preserving
`projProb` exactly on `Fin A.card` qubits. -/
theorem projProb_restrictCircuit {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O A : Finset (Fin N)) (target : Fin N → Bool)
    (hOA : O ⊆ A) (hmulti : multiQubitWires Q ⊆ A) :
    projProb Q x O target =
      projProb (restrictCircuit A Q) (x ∘ activeEmb A)
        (Finset.univ.filter fun i : Fin A.card => activeEmb A i ∈ O)
        (target ∘ activeEmb A) := by
  rw [projProb_filter_active Q x O A target hOA hmulti, projProb, projProb]
  rw [← mapWires_restrictCircuit A Q]
  have hterm : ∀ z : Fin N → Bool,
      (if ∀ q ∈ O, z q = target q then
        star ((Circuit.matrix (Circuit.mapWires (activeEmb A) (restrictCircuit A Q)) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x) *
        (Circuit.matrix (Circuit.mapWires (activeEmb A) (restrictCircuit A Q)) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x
      else 0) =
      if AgreeOff (activeEmb A) z x then
        (if ∀ i ∈ Finset.univ.filter (fun i : Fin A.card => activeEmb A i ∈ O),
            (z ∘ activeEmb A) i = (target ∘ activeEmb A) i then
          star ((Circuit.matrix (restrictCircuit A Q) :
            Matrix (Fin A.card → Bool) (Fin A.card → Bool) ℂ)
              (z ∘ activeEmb A) (x ∘ activeEmb A)) *
          (Circuit.matrix (restrictCircuit A Q) :
            Matrix (Fin A.card → Bool) (Fin A.card → Bool) ℂ)
              (z ∘ activeEmb A) (x ∘ activeEmb A)
        else 0)
      else 0 := fun z => by
    rw [Circuit.matrix_mapWires]
    have hOiff : (∀ q ∈ O, z q = target q) ↔
        ∀ i ∈ Finset.univ.filter (fun i : Fin A.card => activeEmb A i ∈ O),
          (z ∘ activeEmb A) i = (target ∘ activeEmb A) i := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · intro h i hi; exact h _ hi
      · intro h q hq
        obtain ⟨i, rfl⟩ := exists_activeEmb_eq A (hOA hq)
        exact h i hq
    rw [if_congr hOiff rfl rfl]
    split_ifs <;> simp
  simp_rw [hterm]
  exact sum_agreeOff_comp (R := ℂ) (activeEmb A) x (fun z =>
    if ∀ q ∈ Finset.univ.filter (fun i : Fin A.card => activeEmb A i ∈ O),
        z q = (target ∘ activeEmb A) q then
      star ((Circuit.matrix (restrictCircuit A Q) :
        Matrix (Fin A.card → Bool) (Fin A.card → Bool) ℂ) z (x ∘ activeEmb A)) *
      (Circuit.matrix (restrictCircuit A Q) :
        Matrix (Fin A.card → Bool) (Fin A.card → Bool) ℂ) z (x ∘ activeEmb A)
    else 0)

/-! ### 1-qubit gate fusion -/

private lemma hasEntriesIn_singleLayer {d : ℕ} {R : Subring ℂ} {V : Fin d → Gate 1}
    (hV : ∀ i, HasEntriesIn R (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) :
    HasEntriesIn R (singleLayer V : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) := fun y x => by
  rw [singleLayer_apply]
  exact prod_mem fun i _ => hV i _ _

private lemma placed_oneQubit_mul_singleLayer {k : ℕ} (q : Fin k) (U : Gate 1)
    (w : Fin 1 ↪ Fin k) (hw : w 0 = q) (buf : Fin k → Gate 1) :
    place w U * singleLayer buf = singleLayer (Function.update buf q (U * buf q)) := by
  have hU : U = singleLayer (fun _ : Fin 1 => U) := by
    apply Subtype.ext
    ext y x
    rw [singleLayer_apply, Fin.prod_univ_one]
    have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => by rw [Fin.eq_zero i]
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Fin.eq_zero i]
    rw [hy, hx]
  conv_lhs => rw [hU]
  rw [place_singleLayer, singleLayer_mul]
  congr 1
  funext j
  by_cases hj : j = q
  · subst hj
    rw [Function.update_self, ← hw, w.injective.extend_apply]
  · rw [Function.update_of_ne hj,
      Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hj (by rw [← hi, Fin.eq_zero i, hw])), one_mul]

private lemma placed_multiQubit_mul_singleLayer {k d : ℕ} (U : Gate d) (w : Fin d ↪ Fin k)
    (buf : Fin k → Gate 1) :
    place w U * singleLayer buf =
      singleLayer (fun q => if ∃ i, w i = q then 1 else buf q) *
        place w (U * singleLayer (fun i => buf (w i))) := by
  let buf_off : Fin k → Gate 1 := fun q => if ∃ i, w i = q then 1 else buf q
  have hsplit : singleLayer buf =
      singleLayer buf_off * place w (singleLayer (fun i => buf (w i))) := by
    rw [place_singleLayer, singleLayer_mul]
    congr 1
    funext q
    by_cases hq : ∃ i, w i = q
    · obtain ⟨i, rfl⟩ := hq
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [buf_off, ite_eq_left hex, w.injective.extend_apply, one_mul]
    · simp only [buf_off, ite_eq_right hq, Function.extend_apply' _ _ _ hq, mul_one]
  have hcomm : place w U * singleLayer buf_off = singleLayer buf_off * place w U := by
    let L : List (Fin k) := (List.finRange k).filter fun q => decide (¬∃ i, w i = q)
    have hL : singleLayer buf_off =
        Circuit.matrix (L.map fun q => ⟨1, buf q, singleWireEmb q⟩) := by
      rw [singleLayer_map_eq buf L ((List.nodup_finRange k).filter _)]
      congr 1
      funext q
      by_cases hq : ∃ i, w i = q <;> simp [buf_off, L, hq]
    rw [hL]
    exact (Circuit.matrix_comm_gate_of_disjoint (g := ⟨d, U, w⟩) fun g₁ hg₁ i j => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg₁
      have hnq : ¬∃ a, w a = q := by simpa [L] using hq
      exact fun h => hnq ⟨j, by simpa using h.symm⟩).symm
  rw [hsplit, ← mul_assoc, hcomm, mul_assoc, ← map_mul]

/-- Recursive buffer-carrying pass for `fuseOneQubit`. -/
@[expose] noncomputable def fuseLoop {k : ℕ} (buf : Fin k → Gate 1) : Circuit k → Circuit k
  | [] => singleLayerCircuit buf
  | ⟨1, U, w⟩ :: tail =>
      fuseLoop (Function.update buf (w 0) (U * buf (w 0))) tail
  | ⟨arity, U, w⟩ :: tail =>
      ⟨arity, U * singleLayer (fun i => buf (w i)), w⟩ ::
        fuseLoop (fun q => if ∃ i, w i = q then 1 else buf q) tail

/-- **1-qubit gate fusion:** absorbs arbitrarily many 1-qubit gates into adjacent multi-qubit
gates plus a single final 1-qubit layer of `k` gates. -/
@[expose] noncomputable def fuseOneQubit {k : ℕ} (C : Circuit k) : Circuit k :=
  fuseLoop (fun _ => 1) C

/-- Fusing the empty circuit produces the single identity layer on `k` qubits. -/
theorem fuseOneQubit_nil (k : ℕ) :
    fuseOneQubit ([] : Circuit k) = singleLayerCircuit (fun _ => 1) := by rfl

private lemma fuseLoop_multiQubitCount {k : ℕ} (buf : Fin k → Gate 1) (C : Circuit k) :
    multiQubitCount (fuseLoop buf C) = multiQubitCount C := by
  induction C generalizing buf with
  | nil =>
    rw [fuseLoop, multiQubitCount_eq, singleLayerCircuit_eq, List.countP_map,
      multiQubitCount_eq, List.countP_nil, List.countP_eq_zero]
    intro q _
    simp
  | cons g tail ih =>
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 => simpa [fuseLoop, multiQubitCount_eq] using ih buf
    | 1 =>
      simpa [fuseLoop, multiQubitCount_eq] using
        ih (Function.update buf (w 0) (U * buf (w 0)))
    | d + 2 =>
      have h2 : 2 ≤ d + 2 := by omega
      simpa [fuseLoop, multiQubitCount_eq, h2] using
        ih (fun q => if ∃ i, w i = q then 1 else buf q)

/-- 1-qubit gate fusion preserves `multiQubitCount` without requiring `1 ≤ g.arity`. -/
theorem multiQubitCount_fuseOneQubit {k : ℕ} (C : Circuit k) :
    multiQubitCount (fuseOneQubit C) = multiQubitCount C :=
  fuseLoop_multiQubitCount (fun _ => 1) C

private lemma fuseLoop_matrix {k : ℕ} (buf : Fin k → Gate 1) (C : Circuit k) :
    (fuseLoop buf C).matrix = Circuit.matrix C * singleLayer buf := by
  induction C generalizing buf with
  | nil =>
    rw [fuseLoop, ← singleLayer_eq_matrix, Circuit.matrix_nil, one_mul]
  | cons g tail ih =>
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, mul_assoc, ← placed_multiQubit_mul_singleLayer, ← mul_assoc]
    | 1 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, ← placed_oneQubit_mul_singleLayer (w 0) U w rfl, mul_assoc]
    | d + 2 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, mul_assoc, ← placed_multiQubit_mul_singleLayer, ← mul_assoc]

/-- 1-qubit gate fusion preserves the circuit unitary exactly. -/
theorem fuseOneQubit_matrix {k : ℕ} (C : Circuit k) :
    (fuseOneQubit C).matrix = C.matrix := by
  rw [fuseOneQubit, fuseLoop_matrix, singleLayer_one, mul_one]

private lemma fuseLoop_length {k : ℕ} (buf : Fin k → Gate 1) {C : Circuit k}
    (hpos : ∀ g ∈ C, 1 ≤ g.arity) :
    (fuseLoop buf C).length = multiQubitCount C + k := by
  induction C generalizing buf with
  | nil => simp [fuseLoop, multiQubitCount]
  | cons g tail ih =>
    have htail : ∀ g' ∈ tail, 1 ≤ g'.arity := fun g' hg' => hpos g' (List.mem_cons_of_mem _ hg')
    have hg : 1 ≤ g.arity := hpos g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    dsimp only at hg
    match arity with
    | 0 => omega
    | 1 =>
      have hcnt : multiQubitCount (⟨1, U, w⟩ :: tail) = multiQubitCount tail := by
        simp [multiQubitCount]
      rw [fuseLoop, hcnt, ih _ htail]
    | d + 2 =>
      have hcnt : multiQubitCount (⟨d + 2, U, w⟩ :: tail) = multiQubitCount tail + 1 := by
        have h2 : 2 ≤ d + 2 := by omega
        simp [multiQubitCount, h2]
      simp only [fuseLoop, List.length_cons, hcnt, ih _ htail]
      omega

/-- Fused circuit gate count is `s₂ + k`, completely independent of the number of 1-qubit gates. -/
theorem fuseOneQubit_length {k : ℕ} {C : Circuit k} (hpos : ∀ g ∈ C, 1 ≤ g.arity) :
    (fuseOneQubit C).length = multiQubitCount C + k :=
  fuseLoop_length (fun _ => 1) hpos

private lemma fuseLoop_arity_le {k r : ℕ} (hr1 : 1 ≤ r) (buf : Fin k → Gate 1) {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ∀ g ∈ fuseLoop buf C, g.arity ≤ r := by
  induction C generalizing buf with
  | nil =>
    intro g hg
    simp only [fuseLoop, singleLayerCircuit_eq, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    exact hr1
  | cons g tail ih =>
    have htail := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hg : g.arity ≤ r := hr g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    dsimp only at hg
    match arity with
    | 0 =>
      intro g' hg'
      simp only [fuseLoop, List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · exact hg
      · exact ih _ htail g' hmem
    | 1 => exact ih _ htail
    | d + 2 =>
      intro g' hg'
      simp only [fuseLoop, List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · exact hg
      · exact ih _ htail g' hmem

theorem fuseOneQubit_arity_le {k r : ℕ} (hr1 : 1 ≤ r) {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ∀ g ∈ fuseOneQubit C, g.arity ≤ r :=
  fuseLoop_arity_le hr1 (fun _ => 1) hr

private lemma fuseLoop_sum_arity_le {k r : ℕ} (buf : Fin k → Gate 1) {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ((fuseLoop buf C).map PlacedGate.arity).sum ≤ r * multiQubitCount C + k := by
  induction C generalizing buf with
  | nil =>
    simp [fuseLoop, singleLayerCircuit_eq, multiQubitCount, Function.comp_def]
  | cons g tail ih =>
    have htail_r := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hg_r : g.arity ≤ r := hr g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    dsimp only at hg_r
    match arity with
    | 0 =>
      have hcnt : multiQubitCount (⟨0, U, w⟩ :: tail) = multiQubitCount tail := by
        simp [multiQubitCount]
      simp only [fuseLoop, hcnt, List.map_cons, List.sum_cons, zero_add]
      exact ih _ htail_r
    | 1 =>
      have hcnt : multiQubitCount (⟨1, U, w⟩ :: tail) = multiQubitCount tail := by
        simp [multiQubitCount]
      rw [fuseLoop, hcnt]
      exact ih _ htail_r
    | d + 2 =>
      have hcnt : multiQubitCount (⟨d + 2, U, w⟩ :: tail) = multiQubitCount tail + 1 := by
        have h2 : 2 ≤ d + 2 := by omega
        simp [multiQubitCount, h2]
      simp only [fuseLoop, hcnt, List.map_cons, List.sum_cons]
      have hih := ih (fun q => if ∃ i, w i = q then 1 else buf q) htail_r
      linarith

theorem fuseOneQubit_sum_arity_le {k r : ℕ} {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ((fuseOneQubit C).map PlacedGate.arity).sum ≤ r * multiQubitCount C + k :=
  fuseLoop_sum_arity_le (fun _ => 1) hr

private lemma fuseLoop_hasEntriesIn {k : ℕ} {R : Subring ℂ} (buf : Fin k → Gate 1)
    (hbuf : ∀ q, HasEntriesIn R (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    {C : Circuit k}
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ fuseLoop buf C,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
  induction C generalizing buf with
  | nil =>
    intro g hg
    simp only [fuseLoop, singleLayerCircuit_eq, List.mem_map] at hg
    obtain ⟨q, _, rfl⟩ := hg
    exact hbuf q
  | cons g tail ih =>
    have htail := fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    have hg := hC g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 =>
      intro g' hg'
      simp only [fuseLoop, List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · exact hg.mul (hasEntriesIn_singleLayer fun i => hbuf (w i))
      · refine ih _ (fun q => ?_) htail g' hmem
        split_ifs
        · exact HasEntriesIn.one R
        · exact hbuf q
    | 1 =>
      refine ih _ (fun q => ?_) htail
      by_cases hq : q = w 0
      · subst hq
        rw [Function.update_self]
        exact hg.mul (hbuf (w 0))
      · rw [Function.update_of_ne hq]
        exact hbuf q
    | d + 2 =>
      intro g' hg'
      simp only [fuseLoop, List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · exact hg.mul (hasEntriesIn_singleLayer fun i => hbuf (w i))
      · refine ih _ (fun q => ?_) htail g' hmem
        split_ifs
        · exact HasEntriesIn.one R
        · exact hbuf q

theorem fuseOneQubit_hasEntriesIn {k : ℕ} {R : Subring ℂ} {C : Circuit k}
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ fuseOneQubit C,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fuseLoop_hasEntriesIn (fun _ => 1) (fun _ => HasEntriesIn.one R) hC

/-! ### Sparse doubled ket–bra Boolean tensor network -/

/-- Vertices of the doubled ket–bra tensor network for a circuit of `L` gates on `k` qubits:
`L` ket gate vertices, `L` bra gate vertices, and `k` final glue/projection vertices. -/
inductive KetBraVertex (L k : ℕ) where
  | ket (t : Fin L)
  | bra (t : Fin L)
  | glue (q : Fin k)
  deriving DecidableEq

/-- Equivalence between `KetBraVertex L k` and `(Fin L ⊕ Fin L) ⊕ Fin k`. -/
@[expose] def ketBraVertexEquiv (L k : ℕ) : KetBraVertex L k ≃ (Fin L ⊕ Fin L) ⊕ Fin k where
  toFun
    | .ket t => .inl (.inl t)
    | .bra t => .inl (.inr t)
    | .glue q => .inr q
  invFun
    | .inl (.inl t) => .ket t
    | .inl (.inr t) => .bra t
    | .inr q => .glue q
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (t | t) | q <;> rfl

instance instFintypeKetBraVertex (L k : ℕ) : Fintype (KetBraVertex L k) :=
  Fintype.ofEquiv _ (ketBraVertexEquiv L k).symm

theorem card_ketBraVertex (L k : ℕ) :
    Fintype.card (KetBraVertex L k) = 2 * L + k := by
  rw [Fintype.card_congr (ketBraVertexEquiv L k)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Single-copy wire-occurrence edges: one Boolean edge per `(gate index t, local port i)`. -/
abbrev KetEdge {k : ℕ} (C : Circuit k) :=
  Σ t : Fin C.length, Fin (C.get t).arity

/-- Doubled ket–bra edges: a ket copy (`Sum.inl`) and a bra copy (`Sum.inr`). -/
abbrev KetBraEdge {k : ℕ} (C : Circuit k) :=
  KetEdge C ⊕ KetEdge C

private lemma sum_get_arity {k : ℕ} (C : Circuit k) :
    (∑ t : Fin C.length, (C.get t).arity) = (C.map PlacedGate.arity).sum := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simpa [List.length_cons] using
      Fin.sum_univ_succ (fun t : Fin (C.length + 1) => ((g :: C).get t).arity)

private lemma card_ketEdge {k : ℕ} (C : Circuit k) :
    Fintype.card (KetEdge C) = (C.map PlacedGate.arity).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_get_arity C

theorem card_ketBraEdge {k : ℕ} (C : Circuit k) :
    Fintype.card (KetBraEdge C) = 2 * (C.map PlacedGate.arity).sum := by
  rw [Fintype.card_sum, card_ketEdge]
  omega

/-- Local port index of qubit `q` in gate `g`, or `none` if `q` is not wired to `g`. -/
@[expose] noncomputable def wirePort {k : ℕ} (g : PlacedGate k) (q : Fin k) :
    Option (Fin g.arity) :=
  Function.extend g.wires some (fun _ => none) q

private lemma wirePort_eq_some_iff {k : ℕ} (g : PlacedGate k) (q : Fin k) (i : Fin g.arity) :
    wirePort g q = some i ↔ g.wires i = q := by
  unfold wirePort
  constructor
  · intro h
    by_cases hex : ∃ j, g.wires j = q
    · obtain ⟨j, rfl⟩ := hex
      rw [g.wires.injective.extend_apply] at h
      exact congrArg g.wires (Option.some.inj h).symm
    · rw [Function.extend_apply' _ _ _ hex] at h
      cases h
  · rintro rfl
    rw [g.wires.injective.extend_apply]

/-- Most recent gate index `< bound` acting on qubit `q`, or `none` if none exists. -/
@[expose] def prevGate {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) : Option (Fin C.length) :=
  let s := Finset.univ.filter fun t : Fin C.length =>
    (t : ℕ) < bound ∧ ∃ i, (C.get t).wires i = q
  if h : s.Nonempty then some (s.max' h) else none

/-- Earliest gate index `> t` acting on qubit `q`, or `none` if none exists. -/
@[expose] def nextGate {k : ℕ} (C : Circuit k) (q : Fin k) (t : Fin C.length) :
    Option (Fin C.length) :=
  let s := Finset.univ.filter fun u : Fin C.length =>
    t < u ∧ ∃ i, (C.get u).wires i = q
  if h : s.Nonempty then some (s.min' h) else none

private lemma optPick_eq_some_iff {α : Type*} {r : α → α → Prop}
    (hanti : ∀ {a b}, r a b → r b a → a = b) (s : Finset α)
    (pick : s.Nonempty → α) (hmem : ∀ h, pick h ∈ s)
    (hext : ∀ (h : s.Nonempty) y, y ∈ s → r y (pick h)) (x : α) :
    (if h : s.Nonempty then some (pick h) else none) = some x ↔
      x ∈ s ∧ ∀ y ∈ s, r y x := by
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hx => hx ▸ ⟨hmem h, hext h⟩,
      fun ⟨hx, hall⟩ => hanti (hall _ (hmem h)) (hext h x hx)⟩
  · exact ⟨by simp, fun ⟨hx, _⟩ => absurd ⟨x, hx⟩ h⟩

private lemma optPick_eq_none_iff {α : Type*} (s : Finset α) (pick : s.Nonempty → α) :
    (if h : s.Nonempty then some (pick h) else none) = none ↔ ∀ y, y ∉ s := by
  split_ifs with h
  · exact ⟨by simp, fun hall => let ⟨y, hy⟩ := h; absurd hy (hall y)⟩
  · exact ⟨fun _ y hy => h ⟨y, hy⟩, fun _ => rfl⟩

private lemma prevGate_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ)
    (t' : Fin C.length) :
    prevGate C q bound = some t' ↔
      (t' : ℕ) < bound ∧ (∃ i, (C.get t').wires i = q) ∧
        ∀ u : Fin C.length, (u : ℕ) < bound → (∃ i, (C.get u).wires i = q) → u ≤ t' := by
  rw [prevGate, optPick_eq_some_iff le_antisymm _ _ (Finset.max'_mem _)
    (fun _ y hy => Finset.le_max' _ y hy)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, and_assoc]

private lemma prevGate_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    prevGate C q bound = none ↔
      ∀ u : Fin C.length, (u : ℕ) < bound → ∀ i, (C.get u).wires i ≠ q := by
  rw [prevGate, optPick_eq_none_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]

private lemma nextGate_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (t u : Fin C.length) :
    nextGate C q t = some u ↔
      t < u ∧ (∃ i, (C.get u).wires i = q) ∧
        ∀ v : Fin C.length, t < v → (∃ i, (C.get v).wires i = q) → u ≤ v := by
  rw [nextGate, optPick_eq_some_iff (r := fun a b => b ≤ a) (fun h1 h2 => le_antisymm h2 h1) _ _
    (Finset.min'_mem _) (fun _ y hy => Finset.min'_le _ y hy)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, and_assoc]

private lemma nextGate_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (t : Fin C.length) :
    nextGate C q t = none ↔
      ∀ v : Fin C.length, t < v → ∀ i, (C.get v).wires i ≠ q := by
  rw [nextGate, optPick_eq_none_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]

private lemma prevGate_nextGate_duality {k : ℕ} (C : Circuit k) (q : Fin k)
    (t t' : Fin C.length) (ht : ∃ i, (C.get t).wires i = q) :
    prevGate C q t = some t' ↔
      (∃ i', (C.get t').wires i' = q) ∧ nextGate C q t' = some t := by
  rw [prevGate_eq_some_iff, nextGate_eq_some_iff]
  constructor
  · rintro ⟨hlt, ht'q, hmax⟩
    refine ⟨ht'q, hlt, ht, fun v htv hv => ?_⟩
    by_contra hltv
    have hvt : (v : ℕ) < (t : ℕ) := Nat.lt_of_not_le hltv
    exact not_le_of_gt htv (hmax v hvt hv)
  · rintro ⟨ht'q, hlt, _, hmin⟩
    refine ⟨hlt, ht'q, fun u hut hu => ?_⟩
    by_contra hltu
    have ht'u : t' < u := lt_of_not_ge hltu
    exact not_le_of_gt (show u < t from hut) (hmin u ht'u hu)

private lemma lastGate_nextGate_none_duality {k : ℕ} (C : Circuit k) (q : Fin k)
    (t' : Fin C.length) :
    prevGate C q C.length = some t' ↔
      (∃ i', (C.get t').wires i' = q) ∧ nextGate C q t' = none := by
  rw [prevGate_eq_some_iff, nextGate_eq_none_iff]
  constructor
  · rintro ⟨_, ht'q, hmax⟩
    exact ⟨ht'q, fun v htv i hi => not_le_of_gt htv (hmax v v.isLt ⟨i, hi⟩)⟩
  · rintro ⟨ht'q, hnone⟩
    refine ⟨t'.isLt, ht'q, fun u _ ⟨i, hi⟩ => ?_⟩
    by_contra hlt
    exact hnone u (lt_of_not_ge hlt) i hi

/-- Most recent wire-occurrence edge `(gate, port)` on qubit `q` strictly before `bound`. -/
@[expose] noncomputable def prevOcc {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    Option (KetEdge C) :=
  match prevGate C q bound with
  | none => none
  | some t' =>
      match wirePort (C.get t') q with
      | none => none
      | some i' => some ⟨t', i'⟩

private lemma prevOcc_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ)
    (e : KetEdge C) :
    prevOcc C q bound = some e ↔
      prevGate C q bound = some e.1 ∧ (C.get e.1).wires e.2 = q := by
  rcases e with ⟨t', i'⟩
  unfold prevOcc
  constructor
  · intro h
    cases hg : prevGate C q bound with
    | none => rw [hg] at h; cases h
    | some u =>
      rw [hg] at h
      dsimp only at h
      cases hp : wirePort (C.get u) q with
      | none => rw [hp] at h; cases h
      | some j =>
        rw [hp] at h
        cases h
        exact ⟨rfl, (wirePort_eq_some_iff _ _ _).mp hp⟩
  · rintro ⟨hg, hw⟩
    rw [hg]
    dsimp only
    rw [(wirePort_eq_some_iff _ _ _).mpr hw]

private lemma prevOcc_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    prevOcc C q bound = none ↔ prevGate C q bound = none := by
  unfold prevOcc
  cases hg : prevGate C q bound with
  | none => simp
  | some u =>
    have hu : ∃ i, (C.get u).wires i = q := ((prevGate_eq_some_iff C q bound u).mp hg).2.1
    obtain ⟨i, hi⟩ := hu
    dsimp only
    rw [(wirePort_eq_some_iff _ _ _).mpr hi]
    simp

/-- Bit value on qubit `q` immediately before gate `bound`, given initial state `x` and edge
assignment `w`. -/
@[expose] noncomputable def readWire {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) (q : Fin k) (bound : ℕ) : Bool :=
  match prevOcc C q bound with
  | none => x q
  | some e => w e

/-- Input bit assignment for gate `t` read from previous wire occurrences or `x`. -/
@[expose] noncomputable def ketInBits {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) (t : Fin C.length) : Fin (C.get t).arity → Bool :=
  fun i => readWire C x w ((C.get t).wires i) t

/-- Output bit assignment for gate `t` read from the wire-occurrence edges `w`. -/
@[expose] def ketOutBits {k : ℕ} {C : Circuit k} (w : KetEdge C → Bool)
    (t : Fin C.length) : Fin (C.get t).arity → Bool :=
  fun i => w ⟨t, i⟩

/-- Final bit assignment at the end of `C` read from the last occurrence on each qubit or `x`. -/
@[expose] noncomputable def ketFinalBits {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) : Fin k → Bool :=
  fun q => readWire C x w q C.length

private noncomputable def ketProd {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) : ℂ :=
  ∏ t : Fin C.length,
    ((C.get t).gate : Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
      (ketOutBits w t) (ketInBits C x w t)

/-! #### Single-copy sparse path-sum contraction via `List.reverseRecOn` -/

private lemma get_append_left {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (t : Fin (C ++ [g]).length) (h : (t : ℕ) < C.length) :
    (C ++ [g]).get t = C.get ⟨t, h⟩ := by
  simp [List.get_eq_getElem, List.getElem_append_left h]

private lemma get_append_last {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (t : Fin (C ++ [g]).length) (h : (t : ℕ) = C.length) :
    (C ++ [g]).get t = g := by
  simp [List.get_eq_getElem, h]

private def ketEdgeAppendEquiv {k : ℕ} (C : Circuit k) (g : PlacedGate k) :
    KetEdge (C ++ [g]) ≃ KetEdge C ⊕ Fin g.arity where
  toFun e :=
    if h : (e.1 : ℕ) < C.length then
      .inl ⟨⟨e.1, h⟩, Fin.cast (congrArg PlacedGate.arity (get_append_left C g e.1 h)) e.2⟩
    else
      have hlen : (e.1 : ℕ) = C.length := by
        have hlt : (e.1 : ℕ) < C.length + 1 := by simpa using e.1.isLt
        omega
      .inr (Fin.cast (congrArg PlacedGate.arity (get_append_last C g e.1 hlen)) e.2)
  invFun
    | .inl e =>
      have hlt : (e.1 : ℕ) < (C ++ [g]).length := by simp [Nat.lt_succ_of_lt e.1.isLt]
      let t' : Fin (C ++ [g]).length := ⟨e.1, hlt⟩
      ⟨t', Fin.cast (congrArg PlacedGate.arity (get_append_left C g t' e.1.isLt).symm) e.2⟩
    | .inr i =>
      have hlt : C.length < (C ++ [g]).length := by simp
      let t' : Fin (C ++ [g]).length := ⟨C.length, hlt⟩
      ⟨t', Fin.cast (congrArg PlacedGate.arity (get_append_last C g t' rfl).symm) i⟩
  left_inv e := by
    rcases e with ⟨⟨t, ht⟩, i⟩
    by_cases h : t < C.length
    · simp [h]
    · have hlen : t = C.length := by
        have hlt : t < C.length + 1 := by simpa using ht
        omega
      subst hlen
      simp
  right_inv e := by
    rcases e with ⟨⟨t, ht⟩, i⟩ | i
    · simp [ht]
    · simp

private lemma gate_eval_cast {k : ℕ} {g₁ g₂ : PlacedGate k} (h : g₁ = g₂)
    (b₁ a₁ : Fin g₁.arity → Bool) (b₂ a₂ : Fin g₂.arity → Bool)
    (hb : ∀ i : Fin g₁.arity, b₁ i = b₂ (Fin.cast (congrArg PlacedGate.arity h) i))
    (ha : ∀ i : Fin g₁.arity, a₁ i = a₂ (Fin.cast (congrArg PlacedGate.arity h) i)) :
    (g₁.gate : Matrix (Fin g₁.arity → Bool) (Fin g₁.arity → Bool) ℂ) b₁ a₁ =
      (g₂.gate : Matrix (Fin g₂.arity → Bool) (Fin g₂.arity → Bool) ℂ) b₂ a₂ := by
  subst h
  have hb' : b₁ = b₂ := funext hb
  have ha' : a₁ = a₂ := funext ha
  rw [hb', ha']

private lemma wires_cast {k : ℕ} {g₁ g₂ : PlacedGate k} (h : g₁ = g₂) (i : Fin g₁.arity) :
    g₁.wires i = g₂.wires (Fin.cast (congrArg PlacedGate.arity h) i) := by
  subst h; rfl

private lemma readWire_append_le {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (x : Fin k → Bool) (w₀ : KetEdge C → Bool) (b : Fin g.arity → Bool)
    (q : Fin k) {bound : ℕ} (hbound : bound ≤ C.length) :
    readWire (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) q bound =
      readWire C x w₀ q bound := by
  let w : KetEdge (C ++ [g]) → Bool := Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g
  change readWire (C ++ [g]) x w q bound = readWire C x w₀ q bound
  unfold readWire
  cases hocc : prevOcc C q bound with
  | none =>
    have hnone := (prevOcc_eq_none_iff C q bound).mp hocc
    have hnone' : prevGate (C ++ [g]) q bound = none := by
      rw [prevGate_eq_none_iff] at hnone ⊢
      intro u hub i hi
      have huC : (u : ℕ) < C.length := lt_of_lt_of_le hub hbound
      have hget : (C ++ [g]).get u = C.get ⟨u, huC⟩ := get_append_left C g u huC
      rw [wires_cast hget] at hi
      exact hnone ⟨u, huC⟩ hub _ hi
    rw [(prevOcc_eq_none_iff (C ++ [g]) q bound).mpr hnone']
  | some e =>
    obtain ⟨hg, hw⟩ := (prevOcc_eq_some_iff C q bound e).mp hocc
    obtain ⟨hbt, htq, hmax⟩ := (prevGate_eq_some_iff C q bound e.1).mp hg
    let e' : KetEdge (C ++ [g]) := (ketEdgeAppendEquiv C g).symm (.inl e)
    have hocc' : prevOcc (C ++ [g]) q bound = some e' := by
      rw [prevOcc_eq_some_iff, prevGate_eq_some_iff]
      have hget : (C ++ [g]).get e'.1 = C.get e.1 := get_append_left C g e'.1 e.1.isLt
      have hwe' : ((C ++ [g]).get e'.1).wires e'.2 = q := by
        rw [wires_cast hget]
        convert hw using 2
        exact Fin.ext rfl
      refine ⟨⟨hbt, ⟨e'.2, hwe'⟩, fun u hub ⟨i, hi⟩ => ?_⟩, hwe'⟩
      have huC : (u : ℕ) < C.length := lt_of_lt_of_le hub hbound
      have hgetu : (C ++ [g]).get u = C.get ⟨u, huC⟩ := get_append_left C g u huC
      rw [wires_cast hgetu] at hi
      exact hmax ⟨u, huC⟩ hub ⟨_, hi⟩
    rw [hocc']
    simp [w, e']

private lemma ketFinalBits_append {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (x : Fin k → Bool) (w₀ : KetEdge C → Bool) (b : Fin g.arity → Bool) :
    ketFinalBits (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) =
      glue g.wires b (ketFinalBits C x w₀) := by
  let w : KetEdge (C ++ [g]) → Bool := Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g
  funext q
  change readWire (C ++ [g]) x w q (C ++ [g]).length = _
  by_cases hq : ∃ i, g.wires i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb]
    let e' : KetEdge (C ++ [g]) := (ketEdgeAppendEquiv C g).symm (.inr i)
    have hocc : prevOcc (C ++ [g]) (g.wires i) (C ++ [g]).length = some e' := by
      rw [prevOcc_eq_some_iff, prevGate_eq_some_iff]
      have hget : (C ++ [g]).get e'.1 = g := get_append_last C g e'.1 rfl
      have hwe' : ((C ++ [g]).get e'.1).wires e'.2 = g.wires i := by
        rw [wires_cast hget]
        congr 1
      refine ⟨⟨e'.1.isLt, ⟨e'.2, hwe'⟩, fun u _ _ => ?_⟩, hwe'⟩
      have hlen : (u : ℕ) < C.length + 1 := by simpa using u.isLt
      exact Nat.le_of_lt_succ hlen
    rw [readWire, hocc]
    simp [w, e']
  · rw [glue_of_not g.wires b _ (fun i hi => hq ⟨i, hi⟩)]
    have hprev_eq : prevOcc (C ++ [g]) q (C ++ [g]).length = prevOcc (C ++ [g]) q C.length := by
      have hgate : prevGate (C ++ [g]) q (C ++ [g]).length = prevGate (C ++ [g]) q C.length := by
        unfold prevGate
        have hset :
            (Finset.univ.filter fun t : Fin (C ++ [g]).length =>
              (t : ℕ) < (C ++ [g]).length ∧ ∃ i, ((C ++ [g]).get t).wires i = q) =
            (Finset.univ.filter fun t : Fin (C ++ [g]).length =>
              (t : ℕ) < C.length ∧ ∃ i, ((C ++ [g]).get t).wires i = q) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, i, hi⟩
            refine ⟨?_, i, hi⟩
            by_contra hge
            have hlen : (t : ℕ) = C.length := by
              have hlt : (t : ℕ) < C.length + 1 := by simpa using t.isLt
              omega
            have hget : (C ++ [g]).get t = g := get_append_last C g t hlen
            rw [wires_cast hget] at hi
            exact hq ⟨_, hi⟩
          · rintro ⟨_, hi⟩
            exact ⟨t.isLt, hi⟩
        simp only [hset]
      unfold prevOcc
      rw [hgate]
    rw [readWire, hprev_eq]
    exact readWire_append_le C g x w₀ b q le_rfl

private lemma ketProd_append {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (x : Fin k → Bool) (w₀ : KetEdge C → Bool) (b : Fin g.arity → Bool) :
    ketProd (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) =
      (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
        b (ketFinalBits C x w₀ ∘ g.wires) *
      ketProd C x w₀ := by
  let w : KetEdge (C ++ [g]) → Bool := Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g
  change ketProd (C ++ [g]) x w = _
  rw [ketProd, ketProd]
  have hlen : (C ++ [g]).length = C.length + 1 := by simp
  rw [Fintype.prod_equiv (finCongr hlen)
    (fun t : Fin (C ++ [g]).length =>
      (((C ++ [g]).get t).gate :
        Matrix (Fin ((C ++ [g]).get t).arity → Bool) (Fin ((C ++ [g]).get t).arity → Bool) ℂ)
        (ketOutBits w t) (ketInBits (C ++ [g]) x w t))
    (fun t : Fin (C.length + 1) =>
      let t' := (finCongr hlen).symm t
      (((C ++ [g]).get t').gate :
        Matrix (Fin ((C ++ [g]).get t').arity → Bool) (Fin ((C ++ [g]).get t').arity → Bool) ℂ)
        (ketOutBits w t') (ketInBits (C ++ [g]) x w t'))
    (fun t => by
      generalize h : (finCongr hlen).symm (finCongr hlen t) = t'
      rw [Equiv.symm_apply_apply] at h
      subst h
      rfl), Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · let tLast : Fin (C ++ [g]).length := (finCongr hlen).symm (Fin.last C.length)
    have htLast : (tLast : ℕ) = C.length := by simp [tLast]
    have hget : (C ++ [g]).get tLast = g := get_append_last C g tLast htLast
    refine gate_eval_cast hget _ _ _ _ (fun i => ?_) (fun i => ?_)
    · simp only [ketOutBits, w, Function.comp_apply, ketEdgeAppendEquiv, Equiv.coe_fn_mk, tLast,
        finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Sum.elim_inr]
    · simp only [ketInBits, Function.comp_apply, ketFinalBits]
      rw [wires_cast hget, htLast]
      exact readWire_append_le C g x w₀ b _ le_rfl
  · refine Finset.prod_congr rfl fun t _ => ?_
    let t' : Fin (C ++ [g]).length := (finCongr hlen).symm t.castSucc
    have ht' : (t' : ℕ) = (t : ℕ) := by simp [t']
    have hget : (C ++ [g]).get t' = C.get t := get_append_left C g t' (ht' ▸ t.isLt)
    refine gate_eval_cast hget _ _ _ _ (fun i => ?_) (fun i => ?_)
    · have hcast_heq : ∀ {m n p : ℕ} (h1 : m = n) (h2 : m = p) (j : Fin m),
          HEq (Fin.cast h1 j) (Fin.cast h2 j) := fun h1 h2 _ => by
        subst h1; subst h2; rfl
      simp only [ketOutBits, w, Function.comp_apply, ketEdgeAppendEquiv, Equiv.coe_fn_mk, t',
        finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc, t.isLt, ↓reduceDIte,
        Sum.elim_inl]
      exact congrArg w₀ (Sigma.ext (Fin.ext (by simp))
        (hcast_heq (congrArg PlacedGate.arity (hget.trans (congrArg C.get (Fin.ext (by simp)))))
          (congrArg PlacedGate.arity hget) i))
    · simp only [ketInBits]
      rw [wires_cast hget, ht']
      exact readWire_append_le C g x w₀ b _ (le_of_lt t.isLt)

private lemma sum_ketProd_eq_matrix {k : ℕ} (C : Circuit k) (x z : Fin k → Bool) :
    (∑ w : KetEdge C → Bool, if ketFinalBits C x w = z then ketProd C x w else 0) =
      (Circuit.matrix C : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x := by
  induction C using List.reverseRecOn generalizing z with
  | nil =>
    let w0 : KetEdge ([] : Circuit k) → Bool := fun e => Fin.elim0 e.1
    rw [Finset.sum_eq_single w0 (fun w _ hne =>
      absurd (funext fun e => Fin.elim0 e.1) hne) (fun h => absurd (Finset.mem_univ _) h)]
    have hfin : ketFinalBits ([] : Circuit k) x w0 = x := by
      funext q
      simp [ketFinalBits, readWire, prevOcc, prevGate]
    have hprod : ketProd ([] : Circuit k) x w0 = 1 := by
      simp [ketProd]
    rw [hfin, hprod, Circuit.matrix_nil]
    change (if x = z then 1 else 0) = (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x
    rw [Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  | append_singleton C g ih =>
    let eqv : (KetEdge (C ++ [g]) → Bool) ≃ (KetEdge C → Bool) × (Fin g.arity → Bool) :=
      (Equiv.arrowCongr (ketEdgeAppendEquiv C g) (Equiv.refl Bool)).trans
        (Equiv.sumArrowEquivProdArrow (KetEdge C) (Fin g.arity) Bool)
    have hsum := Fintype.sum_equiv eqv.symm
      (fun p : (KetEdge C → Bool) × (Fin g.arity → Bool) =>
        if glue g.wires p.2 (ketFinalBits C x p.1) = z then
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
            p.2 (ketFinalBits C x p.1 ∘ g.wires) * ketProd C x p.1
        else 0)
      (fun w : KetEdge (C ++ [g]) → Bool =>
        if ketFinalBits (C ++ [g]) x w = z then ketProd (C ++ [g]) x w else 0)
      (fun p => by
        have hsymm : eqv.symm p = Sum.elim p.1 p.2 ∘ ketEdgeAppendEquiv C g := by
          rw [Equiv.symm_apply_eq]
          exact Prod.ext (funext fun e => by simp [eqv]) (funext fun i => by simp [eqv])
        rw [hsymm, ketFinalBits_append, ketProd_append])
    have hgate : ∀ u : Fin k → Bool,
        (∑ b : Fin g.arity → Bool,
          if glue g.wires b u = z then
            (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) b (u ∘ g.wires)
          else 0) =
        (g.matrix : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z u := fun u => by
      rw [PlacedGate.matrix_apply]
      have hiff : ∀ b : Fin g.arity → Bool,
          glue g.wires b u = z ↔ AgreeOff g.wires z u ∧ b = z ∘ g.wires := fun b =>
        ⟨fun h => ⟨h ▸ agreeOff_glue g.wires b u, (h ▸ glue_comp g.wires b u).symm⟩,
          fun ⟨ha, hb⟩ => hb ▸ glue_comp_of_agreeOff ha⟩
      simp_rw [hiff]
      have hagree_iff : (∀ q, (¬∃ i, g.wires i = q) → z q = u q) ↔ AgreeOff g.wires z u := by
        simp [AgreeOff]
      rw [if_congr hagree_iff rfl rfl]
      by_cases hagree : AgreeOff g.wires z u <;> simp [hagree]
    rw [← hsum, Fintype.sum_prod_type, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [← hgate, ← ih, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₀ _ => ?_
    rw [Finset.sum_eq_single (ketFinalBits C x w₀)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [↓reduceIte]
      split_ifs <;> simp
    · intro u _ hne
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! #### Doubled ket–bra `TensorNetwork` construction -/

/-- Source vertex of an edge in `ketBraNetwork`. -/
@[expose] def ketBraSrc {k : ℕ} {C : Circuit k} :
    KetBraEdge C → KetBraVertex C.length k
  | .inl e => .ket e.1
  | .inr e => .bra e.1

/-- Target vertex of an edge in `ketBraNetwork`. -/
@[expose] def ketBraTgt {k : ℕ} {C : Circuit k} :
    KetBraEdge C → KetBraVertex C.length k
  | .inl e =>
      match nextGate C ((C.get e.1).wires e.2) e.1 with
      | some u => .ket u
      | none => .glue ((C.get e.1).wires e.2)
  | .inr e =>
      match nextGate C ((C.get e.1).wires e.2) e.1 with
      | some u => .bra u
      | none => .glue ((C.get e.1).wires e.2)

private lemma ketInBits_congr_of_incident {k : ℕ} (C : Circuit k)
    (x : Fin k → Bool) (w₁ w₂ : KetBraEdge C → Bool) (t : Fin C.length)
    (mkE : KetEdge C → KetBraEdge C) (mkV : Fin C.length → KetBraVertex C.length k)
    (htgt : ∀ e : KetEdge C, nextGate C ((C.get e.1).wires e.2) e.1 = some t →
      ketBraTgt (mkE e) = mkV t)
    (hw : ∀ e, ketBraTgt e = mkV t → w₁ e = w₂ e) :
    ketInBits C x (fun e => w₁ (mkE e)) t = ketInBits C x (fun e => w₂ (mkE e)) t := by
  funext i
  simp only [ketInBits, readWire]
  cases hocc : prevOcc C ((C.get t).wires i) t with
  | none => rfl
  | some e =>
    obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C ((C.get t).wires i) t e).mp hocc
    have hnext := ((prevGate_nextGate_duality C ((C.get t).wires i) t e.1 ⟨i, rfl⟩).mp hpg).2
    exact hw (mkE e) (htgt e (hwe.symm ▸ hnext))

private lemma ketFinalBits_congr_of_glue {k : ℕ} (C : Circuit k)
    (x : Fin k → Bool) (w₁ w₂ : KetBraEdge C → Bool) (q : Fin k)
    (mkE : KetEdge C → KetBraEdge C)
    (htgt : ∀ e : KetEdge C, (C.get e.1).wires e.2 = q →
      nextGate C q e.1 = none → ketBraTgt (mkE e) = .glue q)
    (hw : ∀ e, ketBraTgt e = .glue q → w₁ e = w₂ e) :
    ketFinalBits C x (fun e => w₁ (mkE e)) q = ketFinalBits C x (fun e => w₂ (mkE e)) q := by
  simp only [ketFinalBits, readWire]
  cases hocc : prevOcc C q C.length with
  | none => rfl
  | some e =>
    obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C q C.length e).mp hocc
    have hnext := ((lastGate_nextGate_none_duality C q e.1).mp hpg).2
    exact hw (mkE e) (htgt e hwe hnext)

private lemma ketBra_gate_bits_congr {k : ℕ} (C : Circuit k)
    (x : Fin k → Bool) (w₁ w₂ : KetBraEdge C → Bool) (t : Fin C.length)
    (mkE : KetEdge C → KetBraEdge C) (mkV : Fin C.length → KetBraVertex C.length k)
    (hsrc : ∀ i : Fin (C.get t).arity, ketBraSrc (mkE ⟨t, i⟩) = mkV t)
    (htgt : ∀ e : KetEdge C, nextGate C ((C.get e.1).wires e.2) e.1 = some t →
      ketBraTgt (mkE e) = mkV t)
    (hw : ∀ e, ketBraSrc e = mkV t ∨ ketBraTgt e = mkV t → w₁ e = w₂ e) :
    ketOutBits (fun e => w₁ (mkE e)) t = ketOutBits (fun e => w₂ (mkE e)) t ∧
      ketInBits C x (fun e => w₁ (mkE e)) t = ketInBits C x (fun e => w₂ (mkE e)) t :=
  ⟨funext fun i => hw (mkE ⟨t, i⟩) (Or.inl (hsrc i)),
    ketInBits_congr_of_incident C x w₁ w₂ t mkE mkV htgt fun e he => hw e (Or.inr he)⟩

/-- The sparse doubled ket–bra Boolean tensor network over `K` for a circuit `C : Circuit k`
with entries in a conjugate-closed subring `R ⊆ ℂ` specialized via `π : R →+* K`. -/
@[expose] noncomputable def ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    TensorNetwork K Bool (KetBraVertex C.length k) (KetBraEdge C) where
  src := ketBraSrc
  tgt := ketBraTgt
  tensor
    | .ket t, w =>
        let wK : KetEdge C → Bool := fun e => w (.inl e)
        π ⟨((C.get t).gate :
              Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
            (ketOutBits wK t) (ketInBits C x wK t),
          hC (C.get t) (List.get_mem C t) _ _⟩
    | .bra t, w =>
        let wB : KetEdge C → Bool := fun e => w (.inr e)
        π ⟨star (((C.get t).gate :
              Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
            (ketOutBits wB t) (ketInBits C x wB t)),
          hstar (hC (C.get t) (List.get_mem C t) _ _)⟩
    | .glue q, w =>
        let bK := ketFinalBits C x (fun e => w (.inl e)) q
        let bB := ketFinalBits C x (fun e => w (.inr e)) q
        if bK = bB ∧ (q ∈ O → bK = target q) then 1 else 0
  tensor_congr := by
    intro v w₁ w₂ h
    cases v with
    | ket t =>
      obtain ⟨hout, hin⟩ := ketBra_gate_bits_congr C x w₁ w₂ t .inl .ket
        (fun _ => rfl) (fun e hn => by simp only [ketBraTgt, hn]) h
      simp only [hout, hin]
    | bra t =>
      obtain ⟨hout, hin⟩ := ketBra_gate_bits_congr C x w₁ w₂ t .inr .bra
        (fun _ => rfl) (fun e hn => by simp only [ketBraTgt, hn]) h
      simp only [hout, hin]
    | glue q =>
      have hK := ketFinalBits_congr_of_glue C x w₁ w₂ q .inl
        (fun e hwe hn => by simp only [ketBraTgt, hwe, hn]) fun e he => h e (Or.inr he)
      have hB := ketFinalBits_congr_of_glue C x w₁ w₂ q .inr
        (fun e hwe hn => by simp only [ketBraTgt, hwe, hn]) fun e he => h e (Or.inr he)
      simp only [hK, hB]

/-- Source endpoint function of `ketBraNetwork`. -/
theorem ketBraNetwork_src {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).src = ketBraSrc := rfl

/-- Target endpoint function of `ketBraNetwork`. -/
theorem ketBraNetwork_tgt {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).tgt = ketBraTgt := rfl

/-- Ket-vertex tensor entry of `ketBraNetwork`. -/
theorem ketBraNetwork_tensor_ket {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (t : Fin C.length) (w : KetBraEdge C → Bool) :
    (ketBraNetwork C x O target hstar hC π).tensor (.ket t) w =
      π ⟨((C.get t).gate :
            Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
          (ketOutBits (fun e => w (.inl e)) t) (ketInBits C x (fun e => w (.inl e)) t),
        hC (C.get t) (List.get_mem C t) _ _⟩ := rfl

/-- Bra-vertex tensor entry of `ketBraNetwork`. -/
theorem ketBraNetwork_tensor_bra {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (t : Fin C.length) (w : KetBraEdge C → Bool) :
    (ketBraNetwork C x O target hstar hC π).tensor (.bra t) w =
      π ⟨star (((C.get t).gate :
            Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
          (ketOutBits (fun e => w (.inr e)) t) (ketInBits C x (fun e => w (.inr e)) t)),
        hstar (hC (C.get t) (List.get_mem C t) _ _)⟩ := rfl

/-- Glue-vertex tensor entry of `ketBraNetwork`. -/
theorem ketBraNetwork_tensor_glue {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (q : Fin k) (w : KetBraEdge C → Bool) :
    (ketBraNetwork C x O target hstar hC π).tensor (.glue q) w =
      if ketFinalBits C x (fun e => w (.inl e)) q =
          ketFinalBits C x (fun e => w (.inr e)) q ∧
          (q ∈ O → ketFinalBits C x (fun e => w (.inl e)) q = target q)
      then 1 else 0 := rfl

/-- The underlying multigraph of `ketBraNetwork` depends only on `C`, and is completely
independent of the input `x`, projection `(O, target)`, and specialization `π`. -/
theorem toMultigraph_ketBraNetwork_eq {k : ℕ} (C : Circuit k)
    (x₁ x₂ : Fin k → Bool) (O₁ O₂ : Finset (Fin k)) (target₁ target₂ : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (π₁ : R →+* K₁) (π₂ : R →+* K₂) :
    (ketBraNetwork C x₁ O₁ target₁ hstar hC π₁).toMultigraph =
      (ketBraNetwork C x₂ O₂ target₂ hstar hC π₂).toMultigraph := by
  rfl

/-- The sparse doubled ket–bra network is loopless. -/
theorem loopless_ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).Loopless := by
  intro e
  rcases e with e | e <;>
  · simp only [ketBraNetwork, ketBraSrc, ketBraTgt]
    cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
    | none => simp
    | some u =>
      have hlt : e.1 < u := ((nextGate_eq_some_iff _ _ _ _).mp hn).1
      intro heq
      cases heq
      exact lt_irrefl _ hlt

private lemma ncard_le_card_of_subset_finset {α : Type*} {s : Set α} {T : Finset α}
    (hsub : s ⊆ (T : Set α)) : s.ncard ≤ T.card :=
  (Set.ncard_le_ncard hsub T.finite_toSet).trans (Set.ncard_coe_finset T).le

private lemma ketBraTgt_eq_gate_imp {k : ℕ} {C : Circuit k} {e : KetBraEdge C}
    {t : Fin C.length} :
    (ketBraTgt e = .ket t →
      ∃ e' : KetEdge C, e = .inl e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) ∧
    (ketBraTgt e = .bra t →
      ∃ e' : KetEdge C, e = .inr e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) := by
  rcases e with e | e <;>
    simp only [ketBraTgt] <;>
    cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
    | none => simp
    | some u =>
      constructor <;> intro h <;> cases h
      exact ⟨e, rfl, hn⟩

private lemma card_incident_ketBra_gate_le {k r : ℕ} (C : Circuit k) (hr : ∀ g ∈ C, g.arity ≤ r)
    (mkV : Fin C.length → KetBraVertex C.length k) (mkE : KetEdge C → KetBraEdge C)
    (t : Fin C.length)
    (hsrc_char : ∀ e, ketBraSrc e = mkV t → ∃ e' : KetEdge C, e = mkE e' ∧ e'.1 = t)
    (htgt_char : ∀ e, ketBraTgt e = mkV t →
      ∃ e' : KetEdge C, e = mkE e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) :
    ({e : KetBraEdge C | ketBraSrc e = mkV t ∨ ketBraTgt e = mkV t}).ncard ≤ 2 * r := by
  let outEdges : Finset (KetBraEdge C) := Finset.univ.image fun i : Fin (C.get t).arity =>
    mkE ⟨t, i⟩
  let inEdges : Finset (KetBraEdge C) :=
    Finset.univ.biUnion fun i : Fin (C.get t).arity =>
      match prevOcc C ((C.get t).wires i) t with
      | none => ∅
      | some e => {mkE e}
  refine (ncard_le_card_of_subset_finset (T := outEdges ∪ inEdges) ?_).trans ?_
  · intro e he
    rw [Finset.coe_union, Set.mem_union]
    rcases he with hsrc | htgt
    · obtain ⟨⟨t', i'⟩, rfl, ht'⟩ := hsrc_char e hsrc
      dsimp only at ht'
      subst ht'
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩))
    · obtain ⟨e', rfl, hn⟩ := htgt_char e htgt
      obtain ⟨_, ⟨i, hi⟩, _⟩ := (nextGate_eq_some_iff _ _ _ _).mp hn
      have hpg : prevGate C ((C.get t).wires i) t = some e'.1 :=
        (prevGate_nextGate_duality C ((C.get t).wires i) t e'.1 ⟨i, rfl⟩).mpr
          ⟨⟨e'.2, hi.symm⟩, by rw [hi]; exact hn⟩
      have hocc : prevOcc C ((C.get t).wires i) t = some e' :=
        (prevOcc_eq_some_iff _ _ _ _).mpr ⟨hpg, hi.symm⟩
      right
      simp only [Finset.mem_coe, inEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by rw [hocc]; simp⟩
  · have hout : outEdges.card ≤ (C.get t).arity := Finset.card_image_le.trans (by simp)
    have hin : inEdges.card ≤ (C.get t).arity := by
      calc
        inEdges.card ≤ ∑ i : Fin (C.get t).arity,
            (match prevOcc C ((C.get t).wires i) t with
              | none => (∅ : Finset (KetBraEdge C))
              | some e => {mkE e}).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (C.get t).arity, 1 := by
            refine Finset.sum_le_sum fun i _ => ?_
            cases prevOcc C ((C.get t).wires i) t <;> simp
        _ = (C.get t).arity := by simp
    have har : (C.get t).arity ≤ r := hr (C.get t) (List.get_mem C t)
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Every vertex of `ketBraNetwork` has degree at most `2 * r` whenever every gate has
arity `≤ r`. -/
theorem maxDegreeLE_ketBraNetwork {k r : ℕ} (C : Circuit k)
    (hr : ∀ g ∈ C, g.arity ≤ r) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).MaxDegreeLE (2 * r) := by
  intro v
  cases v with
  | ket t =>
    refine card_incident_ketBra_gate_le C hr .ket .inl t ?_ (fun _ => ketBraTgt_eq_gate_imp.1)
    rintro (e | e) hsrc
    · simp only [ketBraSrc, KetBraVertex.ket.injEq] at hsrc
      exact ⟨e, rfl, hsrc⟩
    · simp [ketBraSrc] at hsrc
  | bra t =>
    refine card_incident_ketBra_gate_le C hr .bra .inr t ?_ (fun _ => ketBraTgt_eq_gate_imp.2)
    rintro (e | e) hsrc
    · simp [ketBraSrc] at hsrc
    · simp only [ketBraSrc, KetBraVertex.bra.injEq] at hsrc
      exact ⟨e, rfl, hsrc⟩
  | glue q =>
    let glueEdges : Finset (KetBraEdge C) :=
      match prevOcc C q C.length with
      | none => ∅
      | some e => {Sum.inl e, Sum.inr e}
    refine (ncard_le_card_of_subset_finset (T := glueEdges) ?_).trans ?_
    · intro e he
      rcases he with hsrc | htgt
      · rcases e with e | e <;> simp [ketBraNetwork, ketBraSrc] at hsrc
      · rcases e with e | e <;>
        · simp only [ketBraNetwork, ketBraTgt] at htgt
          cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
          | some u =>
            rw [hn] at htgt
            cases htgt
          | none =>
            rw [hn] at htgt
            cases htgt
            have hpg : prevGate C ((C.get e.1).wires e.2) C.length = some e.1 :=
              (lastGate_nextGate_none_duality C _ e.1).mpr ⟨⟨e.2, rfl⟩, hn⟩
            have hocc : prevOcc C ((C.get e.1).wires e.2) C.length = some e :=
              (prevOcc_eq_some_iff _ _ _ _).mpr ⟨hpg, rfl⟩
            simp only [Finset.mem_coe, glueEdges, hocc, Finset.mem_insert, Finset.mem_singleton]
            tauto
    · cases hocc : prevOcc C q C.length with
      | none => simp [glueEdges, hocc]
      | some e =>
        have hr1 : 1 ≤ r := by
          have := e.2.isLt
          have := hr (C.get e.1) (List.get_mem C e.1)
          omega
        have hle2 : ({Sum.inl e, Sum.inr e} : Finset (KetBraEdge C)).card ≤ 2 :=
          Finset.card_le_two
        simp only [glueEdges, hocc]
        omega

private lemma prod_tensor_ketBraNetwork_complex {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    (w : KetBraEdge C → Bool) :
    (∏ v : KetBraVertex C.length k, (ketBraNetwork C x O target hstar hC R.subtype).tensor v w) =
      if ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
          ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q then
        star (ketProd C x (fun e => w (.inr e))) * ketProd C x (fun e => w (.inl e))
      else 0 := by
  rw [Fintype.prod_equiv (ketBraVertexEquiv C.length k) _
    (fun v => (ketBraNetwork C x O target hstar hC R.subtype).tensor
      ((ketBraVertexEquiv C.length k).symm v) w)
    (fun v => by simp)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hket : (∏ t : Fin C.length,
      (ketBraNetwork C x O target hstar hC R.subtype).tensor (.ket t) w) =
      ketProd C x (fun e => w (.inl e)) := rfl
  have hbra : (∏ t : Fin C.length,
      (ketBraNetwork C x O target hstar hC R.subtype).tensor (.bra t) w) =
      star (ketProd C x (fun e => w (.inr e))) := by
    rw [ketProd, star_prod]
    rfl
  have hglue : (∏ q : Fin k,
      (ketBraNetwork C x O target hstar hC R.subtype).tensor (.glue q) w) =
      if ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
          ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q then 1 else 0 := by
    by_cases hcond :
        ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
        ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q
    · rw [ite_eq_left hcond]
      refine Finset.prod_eq_one fun q _ => ?_
      change (if _ then (1 : ℂ) else 0) = 1
      exact ite_eq_left ⟨congrFun hcond.1 q, hcond.2 q⟩
    · rw [ite_eq_right hcond]
      have hbad : ∃ q : Fin k,
          ¬(ketFinalBits C x (fun e => w (.inl e)) q =
              ketFinalBits C x (fun e => w (.inr e)) q ∧
            (q ∈ O → ketFinalBits C x (fun e => w (.inl e)) q = target q)) := by
        by_contra hall
        push Not at hall
        exact hcond ⟨funext fun q => (hall q).1, fun q hq => (hall q).2 hq⟩
      obtain ⟨q, hq⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      change (if _ then (1 : ℂ) else 0) = 0
      exact ite_eq_right hq
  change ((∏ t : Fin C.length,
      (ketBraNetwork C x O target hstar hC R.subtype).tensor (.ket t) w) *
    (∏ t : Fin C.length,
      (ketBraNetwork C x O target hstar hC R.subtype).tensor (.bra t) w)) *
    (∏ q : Fin k,
      (ketBraNetwork C x O target hstar hC R.subtype).tensor (.glue q) w) = _
  rw [hket, hbra, hglue]
  split_ifs <;> ring

private lemma contraction_ketBraNetwork_complex {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    (ketBraNetwork C x O target hstar hC R.subtype).contraction = projProb C x O target := by
  rw [TensorNetwork.contraction, projProb]
  simp_rw [prod_tensor_ketBraNetwork_complex]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (KetEdge C) (KetEdge C) Bool)
    (fun w : KetBraEdge C → Bool =>
      if ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
          ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q then
        star (ketProd C x (fun e => w (.inr e))) * ketProd C x (fun e => w (.inl e))
      else 0)
    (fun p : (KetEdge C → Bool) × (KetEdge C → Bool) =>
      if ketFinalBits C x p.1 = ketFinalBits C x p.2 ∧
          ∀ q ∈ O, ketFinalBits C x p.1 q = target q then
        star (ketProd C x p.2) * ketProd C x p.1
      else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  symm
  have hrhs : ∀ z : Fin k → Bool,
      (if ∀ q ∈ O, z q = target q then
        star ((Circuit.matrix C : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x) *
          (Circuit.matrix C : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x
      else 0) =
      ∑ wK : KetEdge C → Bool, ∑ wB : KetEdge C → Bool,
        if ∀ q ∈ O, z q = target q then
          (if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
          (if ketFinalBits C x wK = z then ketProd C x wK else 0)
        else 0 := fun z => by
    split_ifs with hz
    · rw [← sum_ketProd_eq_matrix, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wK _ => Finset.sum_congr rfl fun wB _ => ?_
      split_ifs <;> simp
    · simp
  simp_rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun wK _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun wB _ => ?_
  rw [Finset.sum_eq_single (ketFinalBits C x wK)]
  · by_cases hO : ∀ q ∈ O, ketFinalBits C x wK q = target q
    · rw [ite_eq_left hO, ite_eq_left rfl]
      by_cases heq : ketFinalBits C x wK = ketFinalBits C x wB
      · rw [ite_eq_left heq.symm, ite_eq_left ⟨heq, hO⟩]
      · rw [ite_eq_right (Ne.symm heq), ite_eq_right (fun h => heq h.1), zero_mul]
    · rw [ite_eq_right hO, ite_eq_right (fun h => hO h.2)]
  · intro z _ hne
    rw [ite_eq_right (Ne.symm hne), mul_zero, ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Functoriality of `ketBraNetwork` under a ring homomorphism `π : R →+* K`: specializing over
`K` agrees with mapping the `R`-valued network along `π`. -/
theorem ketBraNetwork_eq_map {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    ketBraNetwork C x O target hstar hC π =
      (ketBraNetwork C x O target hstar hC (RingHom.id R)).map π := by
  have ht : ∀ v w, (ketBraNetwork C x O target hstar hC π).tensor v w =
      π ((ketBraNetwork C x O target hstar hC (RingHom.id R)).tensor v w) := by
    intro v w
    cases v with
    | ket t => rfl
    | bra t => rfl
    | glue q =>
      change (if _ then (1 : K) else 0) = π (if _ then (1 : R) else 0)
      split_ifs <;> simp
  unfold ketBraNetwork TensorNetwork.map
  congr 1
  funext v w
  exact ht v w

/-- **Exact contraction of `ketBraNetwork` over an arbitrary ring homomorphism `π : R →+* K`:**
`(ketBraNetwork C x O target hstar hC π).contraction = π (projProb C x O target)`. -/
theorem contraction_ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).contraction =
      π ⟨projProb C x O target, projProb_mem hstar hC x O target⟩ := by
  have hR : (ketBraNetwork C x O target hstar hC (RingHom.id R)).contraction =
      ⟨projProb C x O target, projProb_mem hstar hC x O target⟩ := by
    apply Subtype.ext
    change R.subtype _ = _
    rw [← TensorNetwork.contraction_map R.subtype,
      ← ketBraNetwork_eq_map C x O target hstar hC R.subtype]
    exact contraction_ketBraNetwork_complex C x O target hstar hC
  rw [ketBraNetwork_eq_map, TensorNetwork.contraction_map, hR]

/-! ### End-to-end active-qubit fused doubled ket–bra compilation -/

/-- The active-qubit fused circuit obtained from `Q` by eliminating all inactive qubits off
`activeWires Q O` and fusing all 1-qubit gates. -/
@[expose] noncomputable def activeFusedCircuit {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    Circuit (activeWires Q O).card :=
  fuseOneQubit (restrictCircuit (activeWires Q O) Q)

theorem activeFusedCircuit_def {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    activeFusedCircuit Q O = fuseOneQubit (restrictCircuit (activeWires Q O) Q) := by rfl

/-- Every gate in `activeFusedCircuit Q O` retains entries in `R` whenever `Q`'s gates do. -/
theorem activeFusedCircuit_hasEntriesIn {N : ℕ} {R : Subring ℂ} {Q : Circuit N}
    (O : Finset (Fin N))
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ activeFusedCircuit Q O,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fuseOneQubit_hasEntriesIn (restrictCircuit_hasEntriesIn (activeWires Q O) hQ)

/-- End-to-end compiled doubled ket–bra Boolean tensor network over `K` for a circuit `Q`,
initial basis state `x`, and projection `(O, target)`. -/
@[expose] noncomputable def compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    TensorNetwork K Bool
      (KetBraVertex (activeFusedCircuit Q O).length (activeWires Q O).card)
      (KetBraEdge (activeFusedCircuit Q O)) :=
  ketBraNetwork (activeFusedCircuit Q O) (x ∘ activeEmb (activeWires Q O))
    (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
    (target ∘ activeEmb (activeWires Q O))
    hstar (activeFusedCircuit_hasEntriesIn O hQ) π

/-- Unfolding equation for `compiledKetBraNetwork` in terms of `ketBraNetwork` and
`activeFusedCircuit`. -/
theorem compiledKetBraNetwork_eq {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    compiledKetBraNetwork Q x O target hstar hQ π =
      ketBraNetwork (activeFusedCircuit Q O) (x ∘ activeEmb (activeWires Q O))
        (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
        (target ∘ activeEmb (activeWires Q O))
        hstar (activeFusedCircuit_hasEntriesIn O hQ) π := rfl

/-- The underlying multigraph of `compiledKetBraNetwork` depends only on `Q` and `O`, and is
completely independent of the input `x`, target `target`, and specialization `π`. -/
theorem toMultigraph_compiledKetBraNetwork_eq {N : ℕ} (Q : Circuit N)
    (x₁ x₂ : Fin N → Bool) (O : Finset (Fin N)) (target₁ target₂ : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (π₁ : R →+* K₁) (π₂ : R →+* K₂) :
    (compiledKetBraNetwork Q x₁ O target₁ hstar hQ π₁).toMultigraph =
      (compiledKetBraNetwork Q x₂ O target₂ hstar hQ π₂).toMultigraph := by
  rfl

/-- `compiledKetBraNetwork` is always loopless. -/
theorem loopless_compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (compiledKetBraNetwork Q x O target hstar hQ π).Loopless :=
  loopless_ketBraNetwork _ _ _ _ hstar _ π

/-- Every vertex of `compiledKetBraNetwork` has degree at most `2 * r` when `1 ≤ r` and every
gate of `Q` has arity `≤ r`. -/
theorem maxDegreeLE_compiledKetBraNetwork {N r : ℕ} (hr1 : 1 ≤ r) (Q : Circuit N)
    (hr : ∀ g ∈ Q, g.arity ≤ r) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (compiledKetBraNetwork Q x O target hstar hQ π).MaxDegreeLE (2 * r) :=
  maxDegreeLE_ketBraNetwork _
    (fuseOneQubit_arity_le hr1 (restrictCircuit_arity_le (activeWires Q O) hr))
    _ _ _ hstar _ π

/-- Vertex count bound for `compiledKetBraNetwork`:
`|V| ≤ (3 * r + 2) * multiQubitCount Q + 3 * O.card`, independent of ancillas and 1-qubit gates. -/
theorem card_compiledKetBraVertex_le {N r : ℕ} {Q : Circuit N} (O : Finset (Fin N))
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    Fintype.card (KetBraVertex (activeFusedCircuit Q O).length (activeWires Q O).card) ≤
      (3 * r + 2) * multiQubitCount Q + 3 * O.card := by
  have hAcard := card_activeWires_le O hr
  have hpos := restrictCircuit_arity_pos (activeWires Q O) Q
  have hcnt := restrictCircuit_multiQubitCount (activeWires Q O)
    (by rw [activeWires]; exact Finset.subset_union_left)
  rw [card_ketBraVertex, activeFusedCircuit, fuseOneQubit_length hpos, hcnt]
  linarith

/-- Edge count bound for `compiledKetBraNetwork`:
`|E| ≤ 4 * r * multiQubitCount Q + 2 * O.card`, independent of ancillas and 1-qubit gates. -/
theorem card_compiledKetBraEdge_le {N r : ℕ} {Q : Circuit N} (O : Finset (Fin N))
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    Fintype.card (KetBraEdge (activeFusedCircuit Q O)) ≤
      4 * r * multiQubitCount Q + 2 * O.card := by
  have hAcard := card_activeWires_le O hr
  have hrar := restrictCircuit_arity_le (activeWires Q O) hr
  have hcnt := restrictCircuit_multiQubitCount (activeWires Q O)
    (by rw [activeWires]; exact Finset.subset_union_left)
  rw [card_ketBraEdge, activeFusedCircuit]
  have hsum := fuseOneQubit_sum_arity_le hrar
  rw [hcnt] at hsum
  linarith

/-- Exact contraction of `compiledKetBraNetwork`: equals `π (projProb Q x O target)`. -/
theorem contraction_compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (compiledKetBraNetwork Q x O target hstar hQ π).contraction =
      π ⟨projProb Q x O target, projProb_mem hstar hQ x O target⟩ := by
  rw [compiledKetBraNetwork, contraction_ketBraNetwork]
  congr 1
  apply Subtype.ext
  change projProb (activeFusedCircuit Q O) _ _ _ = projProb Q x O target
  have hfused : projProb (activeFusedCircuit Q O) (x ∘ activeEmb (activeWires Q O))
      (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
      (target ∘ activeEmb (activeWires Q O)) =
      projProb (restrictCircuit (activeWires Q O) Q) (x ∘ activeEmb (activeWires Q O))
      (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
      (target ∘ activeEmb (activeWires Q O)) := by
    simp only [projProb, activeFusedCircuit, fuseOneQubit_matrix]
  rw [hfused]
  exact (projProb_restrictCircuit Q x O (activeWires Q O) target
    Finset.subset_union_right Finset.subset_union_left).symm

/-- **End-to-end exact and uniformly postselected quantum circuit doubled ket–bra compilation:**
for any quantum circuit `Q` on `n + m` qubits with arbitrary ancillas `m`, arbitrary 1-qubit
gates, `s₂ = multiQubitCount Q` multi-qubit gates of arity `≤ r` (`1 ≤ r`), disjoint output and
postselection wires `measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m)` with postselection target
`postTarget : Fin p → Bool`, entries in a conjugate-closed subring `R ⊆ ℂ`, and any unital ring
homomorphism `π : R →+* K`, whenever
`‖Π_{out=y, post=postTarget} Q |x, 0^m⟩‖₂² = α * (if y = f x then 1 else 0)` uniformly across all
`(x, y)` for a fixed `α : R`:
the compiled loopless Boolean tensor network `N := compiledKetBraNetwork ...` has:
1. at most `r * s₂ + (ℓ + p)` active qubits (completely independent of `m`, `x`, `y`),
2. at most `(3 * r + 2) * s₂ + 3 * (ℓ + p)` vertices (independent of `m`, `x`, `y`, and 1-qubit
   gates),
3. at most `4 * r * s₂ + 2 * (ℓ + p)` edges,
4. maximum degree at most `2 * r` for every `(x, y)`, and
5. exact contraction `N.contraction = π α * (if y = f x then 1 else 0)` for every `(x, y)`.
Setting `p = 0` recovers exact unitary computation (`α = 1`), while `p ≥ 1` models genuine uniform
postselection (`0 < α < 1`). -/
theorem compileExactQuantumCircuit {n m ℓ p r : ℕ} (hr1 : 1 ≤ r)
    (Q : Circuit (n + m)) (hr : ∀ g ∈ Q, g.arity ≤ r)
    (measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m)) (postTarget : Fin p → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K)
    (α : R) (f : (Fin n → Bool) → (Fin ℓ → Bool))
    (hexact : ∀ x y,
      projProb Q (padAncilla n m x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y postTarget) (fun _ => false)) =
        (α : ℂ) * (if y = f x then 1 else 0)) :
    let O := Finset.univ.image measWires
    (activeWires Q O).card ≤ r * multiQubitCount Q + (ℓ + p) ∧
    Fintype.card (KetBraVertex (activeFusedCircuit Q O).length (activeWires Q O).card) ≤
      (3 * r + 2) * multiQubitCount Q + 3 * (ℓ + p) ∧
    Fintype.card (KetBraEdge (activeFusedCircuit Q O)) ≤
      4 * r * multiQubitCount Q + 2 * (ℓ + p) ∧
    ∀ x y,
      let target := glue measWires (Sum.elim y postTarget) (fun _ => false)
      let N := compiledKetBraNetwork Q (padAncilla n m x) O target hstar hQ π
      N.Loopless ∧
      N.MaxDegreeLE (2 * r) ∧
      N.contraction = π α * (if y = f x then 1 else 0) := by
  intro O
  have hOcard : O.card ≤ ℓ + p :=
    Finset.card_image_le.trans (by simp)
  refine ⟨(card_activeWires_le O hr).trans (by omega),
    (card_compiledKetBraVertex_le O hr).trans (by omega),
    (card_compiledKetBraEdge_le O hr).trans (by omega), fun x y => ?_⟩
  intro target N
  refine ⟨loopless_compiledKetBraNetwork _ _ _ _ hstar _ π,
    maxDegreeLE_compiledKetBraNetwork hr1 _ hr _ _ _ hstar _ π, ?_⟩
  rw [contraction_compiledKetBraNetwork]
  have heq : (⟨projProb Q (padAncilla n m x) O target,
      projProb_mem hstar hQ _ _ _⟩ : R) = α * (if y = f x then 1 else 0) := by
    apply Subtype.ext
    change projProb Q (padAncilla n m x) O target = _
    rw [hexact x y]
    split_ifs <;> simp
  rw [heq, map_mul]
  split_ifs <;> simp

/-- Normalized indicator corollary over a field `K` for uniformly postselected circuits when
`π α ≠ 0`: `(π α)⁻¹ * N.contraction = if y = f x then 1 else 0` uniformly across all `(x, y)`. -/
theorem compileExactQuantumCircuit_normalized {n m ℓ p : ℕ}
    (Q : Circuit (n + m))
    (measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m)) (postTarget : Fin p → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [Field K] (π : R →+* K)
    {α : R} (hα : π α ≠ 0) (f : (Fin n → Bool) → (Fin ℓ → Bool))
    (hexact : ∀ x y,
      projProb Q (padAncilla n m x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y postTarget) (fun _ => false)) =
        (α : ℂ) * (if y = f x then 1 else 0)) :
    ∀ x y,
      (π α)⁻¹ * (compiledKetBraNetwork Q (padAncilla n m x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y postTarget) (fun _ => false)) hstar hQ π).contraction =
        if y = f x then 1 else 0 := by
  intro x y
  rw [contraction_compiledKetBraNetwork]
  have heq : (⟨projProb Q (padAncilla n m x) (Finset.univ.image measWires)
        (glue measWires (Sum.elim y postTarget) (fun _ => false)),
      projProb_mem hstar hQ _ _ _⟩ : R) = α * (if y = f x then 1 else 0) := by
    apply Subtype.ext
    change projProb Q (padAncilla n m x) (Finset.univ.image measWires)
      (glue measWires (Sum.elim y postTarget) (fun _ => false)) = _
    rw [hexact x y]
    split_ifs <;> simp
  rw [heq, map_mul, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  split_ifs <;> simp

end Cslib.Quantum.FiniteField
