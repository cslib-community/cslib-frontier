/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.Specializations
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Deformation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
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
   1-qubit gates directly into downstream multi-qubit gates plus one final 1-qubit layer,
   preserving `Q.matrix` and ring membership `HasEntriesIn R` while cutting the gate count to
   `s₂ + k ≤ (r + 1) * s₂ + |O|`, completely independent of the number of 1-qubit gates.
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
* `Cslib.Quantum.FiniteField.tensorOneQubit`,
  `Cslib.Quantum.FiniteField.fuseOneQubit`,
  `Cslib.Quantum.FiniteField.activeFusedCircuit`: 1-qubit tensor product and active-qubit 1-qubit
  gate fusion.
* `Cslib.Quantum.FiniteField.KetBraVertex`,
  `Cslib.Quantum.FiniteField.KetEdge`,
  `Cslib.Quantum.FiniteField.KetBraEdge`,
  `Cslib.Quantum.FiniteField.ketBraNetwork`,
  `Cslib.Quantum.FiniteField.compiledKetBraNetwork`: the sparse doubled ket–bra Boolean
  tensor network over `K`.

## Main results

* `Cslib.Quantum.FiniteField.projProb_eq_sum_norm_sq`,
  `Cslib.Quantum.FiniteField.projProb_mem`: equality with `‖Π_{O, target} Q |x⟩‖₂²` and
  membership in any conjugate-closed subring `R`.
* `Cslib.Quantum.FiniteField.card_activeWires_le`,
  `Cslib.Quantum.FiniteField.projProb_filter_active`,
  `Cslib.Quantum.FiniteField.projProb_restrictCircuit`: inactive-ancilla elimination.
* `Cslib.Quantum.FiniteField.fuseOneQubit_matrix`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_length`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_hasEntriesIn`: exact 1-qubit gate fusion.
* `Cslib.Quantum.FiniteField.contraction_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.loopless_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.maxDegreeLE_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.toMultigraph_ketBraNetwork_eq`: contraction, looplessness,
  degree bound, and multigraph invariance of the sparse doubled ket–bra network.
* `Cslib.Quantum.FiniteField.contraction_compiledKetBraNetwork`,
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

/-- Padding an `n`-bit input `x` with `m` zero-initialized ancilla qubits `|x, 0^m⟩`. -/
def padAncilla (n m : ℕ) (x : Fin n → Bool) : Fin (n + m) → Bool :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else false

theorem padAncilla_apply (n m : ℕ) (x : Fin n → Bool) (i : Fin (n + m)) :
    padAncilla n m x i = if h : (i : ℕ) < n then x ⟨i, h⟩ else false := by rfl

/-- Matching `Cslib.Quantum.glue e b d` on `Finset.univ.image e` is equivalent to `z ∘ e = b`. -/
theorem forall_mem_image_glue_iff {ι : Type*} [Fintype ι] {N : ℕ}
    (e : ι ↪ Fin N) (b : ι → Bool) (d z : Fin N → Bool) :
    (∀ q ∈ Finset.univ.image e, z q = glue e b d q) ↔ z ∘ e = b := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, glue_apply_emb, funext_iff, Function.comp_apply]

/-! ### Inactive-ancilla elimination -/

/-- Number of multi-qubit (`arity ≥ 2`) gates in a circuit. -/
def multiQubitCount {N : ℕ} (Q : Circuit N) : ℕ :=
  Q.countP fun g => decide (2 ≤ g.arity)

theorem multiQubitCount_eq {N : ℕ} (Q : Circuit N) :
    multiQubitCount Q = Q.countP (fun g => decide (2 ≤ g.arity)) := by rfl

/-- Multi-qubit gate count is additive under circuit concatenation. -/
theorem multiQubitCount_append {N : ℕ} (C₁ C₂ : Circuit N) :
    multiQubitCount (C₁ ++ C₂) = multiQubitCount C₁ + multiQubitCount C₂ := by
  rw [multiQubitCount_eq, multiQubitCount_eq, multiQubitCount_eq, List.countP_append]

/-- Mapping circuit wires through an embedding preserves the number of multi-qubit gates. -/
theorem multiQubitCount_mapWires {p N : ℕ} (e : Fin p ↪ Fin N)
    (Q : Circuit p) :
    multiQubitCount (Circuit.mapWires e Q) = multiQubitCount Q := by
  rw [multiQubitCount_eq, multiQubitCount_eq, Circuit.mapWires, List.countP_map]
  rfl

/-- Set of all qubits touched by at least one multi-qubit (`arity ≥ 2`) gate. -/
def multiQubitWires {N : ℕ} : Circuit N → Finset (Fin N)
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
def activeWires {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) : Finset (Fin N) :=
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
def isActiveGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N) : Bool :=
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

private lemma placedGate_matrix_mul_eq_ite {N : ℕ} {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) (y x : Fin N → Bool) :
    ((g₁.matrix * g₂.matrix : unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [PlacedGate.matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  split_ifs with hP
  · let z₀ : Fin N → Bool := fun j => if ∃ i, g₁.wires i = j then x j else y j
    rw [Finset.sum_eq_single z₀]
    · have hz1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := fun j hj =>
        (ite_eq_right hj).symm
      have hz2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j := fun j hj => by
        dsimp [z₀]
        split_ifs with h1
        · rfl
        · exact hP j h1 hj
      have hzw1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hzw2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := funext fun j =>
        ite_eq_right fun ⟨i, hi⟩ => hdisj i j hi
      rw [ite_eq_left ⟨hz2, hz1⟩, hzw1, hzw2]
    · intro z _ hz
      refine ite_eq_right fun ⟨h2, h1⟩ => hz (funext fun j => ?_)
      dsimp [z₀]
      split_ifs with hj1
      · obtain ⟨i, rfl⟩ := hj1
        exact h2 _ fun ⟨k, hk⟩ => hdisj i k hk.symm
      · exact (h1 j hj1).symm
    · intro hmem
      exact absurd (Finset.mem_univ z₀) hmem
  · refine Finset.sum_eq_zero fun z _ => ?_
    refine ite_eq_right fun ⟨h2, h1⟩ => hP fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2)

private lemma placedGate_matrix_comm_of_disjoint {N : ℕ} {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [placedGate_matrix_mul_eq_ite hdisj,
    placedGate_matrix_mul_eq_ite (fun i j => (hdisj j i).symm)]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp [mul_comm]

private lemma circuit_matrix_comm_gate_of_disjoint {N : ℕ} {C : Circuit N} {g : PlacedGate N}
    (hdisj : ∀ g₁ ∈ C, ∀ i j, g₁.wires i ≠ g.wires j) :
    Circuit.matrix C * g.matrix = g.matrix * Circuit.matrix C := by
  induction C with
  | nil => simp
  | cons g₁ C ih =>
    rw [Circuit.matrix_cons, mul_assoc,
      placedGate_matrix_comm_of_disjoint (hdisj g₁ List.mem_cons_self),
      ← mul_assoc, ih fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'), mul_assoc]

private lemma circuit_matrix_comm_of_disjoint {N : ℕ} {C₁ C₂ : Circuit N}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₂ with
  | nil => simp
  | cons g₂ C₂ ih =>
    rw [Circuit.matrix_cons, ← mul_assoc,
      ih fun g₁ hg₁ g' hg' => hdisj g₁ hg₁ g' (List.mem_cons_of_mem _ hg'),
      mul_assoc,
      circuit_matrix_comm_gate_of_disjoint fun g₁ hg₁ => hdisj g₁ hg₁ g₂ List.mem_cons_self,
      ← mul_assoc]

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
          circuit_matrix_comm_of_disjoint (C₁ := C.filter (isActiveGate A)) (C₂ := [g])
            fun g' hg' g₂ hg₂ => by
              simp only [List.mem_singleton] at hg₂; subst hg₂
              exact filter_active_inactive_disjoint hmulti
                (by rw [List.mem_filter] at hg' ⊢; exact ⟨List.mem_cons_of_mem _ hg'.1, hg'.2⟩)
                (by rw [List.mem_filter]; exact ⟨List.mem_cons_self .., by simp [ha]⟩)
      rw [mul_assoc, hcomm, ← mul_assoc]
    · simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Circuit.matrix_cons, mul_assoc]

/-- Canonical order embedding of an active-qubit set `A : Finset (Fin N)` into `Fin N`. -/
def activeEmb {N : ℕ} (A : Finset (Fin N)) : Fin A.card ↪ Fin N :=
  (A.orderEmbOfFin rfl).toEmbedding

theorem activeEmb_mem {N : ℕ} (A : Finset (Fin N)) (i : Fin A.card) :
    activeEmb A i ∈ A :=
  Finset.orderEmbOfFin_mem A rfl i

theorem exists_activeEmb_eq {N : ℕ} (A : Finset (Fin N)) {q : Fin N} (hq : q ∈ A) :
    ∃ i : Fin A.card, activeEmb A i = q := by
  have hr : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) :=
    Finset.range_orderEmbOfFin A rfl
  have hq' : q ∈ Set.range (A.orderEmbOfFin rfl) := hr.symm ▸ hq
  exact hq'

private noncomputable def restrictGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N)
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
noncomputable def restrictCircuit {N : ℕ} (A : Finset (Fin N)) : Circuit N → Circuit A.card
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
  have hmap : multiQubitCount (restrictCircuit A Q) =
      multiQubitCount (Circuit.mapWires (activeEmb A) (restrictCircuit A Q)) := by
    rw [multiQubitCount, multiQubitCount, Circuit.mapWires, List.countP_map]
    rfl
  rw [hmap, mapWires_restrictCircuit, multiQubitCount, multiQubitCount, List.countP_filter]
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
    constructor
    · intro h q hq; rw [← heq q hq]; exact h q hq
    · intro h q hq; rw [heq q hq]; exact h q hq
  rw [projProb, projProb, hsplit]
  let U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Circuit.matrix Q_inact
  let V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Circuit.matrix Q_act
  have hU_unit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (Circuit.matrix Q_inact).property
  have hexpand : ∀ z : Fin N → Bool,
      (if ∀ q ∈ O, z q = target q then
        star ((U * V) z x) * (U * V) z x else 0) =
      ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
        (if ∀ q ∈ O, v q = target q then
          (star (U z u) * U z v) * (star (V u x) * V v x) else 0) := fun z => by
    rw [Matrix.mul_apply, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    by_cases hz : ∀ q ∈ O, z q = target q
    · rw [ite_eq_left hz]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hzv : U z v = 0
      · simp [hzv]
      · rw [ite_eq_left ((hinact_agree z v hzv).mp hz), star_mul]
        ring
    · rw [ite_eq_right hz]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases hzv : U z v = 0
      · simp [hzv]
      · rw [ite_eq_right (mt (hinact_agree z v hzv).mpr hz)]
  change (∑ z, if ∀ q ∈ O, z q = target q then star ((U * V) z x) * (U * V) z x else 0) = _
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc
    (∑ u, ∑ z, ∑ v,
        if ∀ q ∈ O, v q = target q then
          (star (U z u) * U z v) * (star (V u x) * V v x) else 0)
        = ∑ u, ∑ v,
            (if ∀ q ∈ O, v q = target q then
              (∑ z, star (U z u) * U z v) * (star (V u x) * V v x) else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · rw [Finset.sum_mul]
            · simp
    _ = ∑ u, ∑ v,
            (if ∀ q ∈ O, v q = target q then
              (if u = v then 1 else 0) * (star (V u x) * V v x) else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            have huv := congrFun (congrFun hU_unit u) v
            rw [Matrix.mul_apply, Matrix.one_apply] at huv
            simp only [Matrix.star_apply] at huv
            rw [huv]
    _ = ∑ v, if ∀ q ∈ O, v q = target q then star (V v x) * V v x else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · simp
            · simp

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

/-- The `d`-qubit tensor product `⨂_{i : Fin d} V i` of 1-qubit unitary gates. -/
noncomputable def tensorOneQubit {d : ℕ} (V : Fin d → Gate 1) : Gate d :=
  ⟨Matrix.of fun y x =>
      ∏ i : Fin d, (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => x i), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hterm : ∀ z : Fin d → Bool,
        (∏ i : Fin d, (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y i) (fun _ => z i)) *
          star (∏ i : Fin d, (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => x i) (fun _ => z i)) =
        ∏ i : Fin d,
          (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => z i) *
            star ((V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => x i) (fun _ => z i)) := fun z => by
      rw [star_prod, Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i b =>
      (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => b) *
        star ((V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => x i) (fun _ => b)))]
    have hcoord : ∀ i : Fin d,
        (∑ b : Bool,
          (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => b) *
            star ((V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => x i) (fun _ => b))) =
        if y i = x i then 1 else 0 := fun i => by
      have hVi : (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          star (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (V i).property
      have h1 := congrFun (congrFun hVi (fun _ => y i)) (fun _ => x i)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have hsum : (∑ z : Fin 1 → Bool,
          (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) z *
            star ((V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => x i) z)) =
          ∑ b : Bool,
            (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => b) *
              star ((V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => x i) (fun _ => b)) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z => by
          have hz : (fun _ : Fin 1 => z 0) = z := funext fun j => by rw [Fin.eq_zero j]
          simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hz]
      rw [← hsum, h1]
      refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
    simp_rw [hcoord]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      have hne : ∃ i : Fin d, y i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)⟩

@[simp] theorem tensorOneQubit_apply {d : ℕ} (V : Fin d → Gate 1) (y x : Fin d → Bool) :
    (tensorOneQubit V : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) y x =
      ∏ i : Fin d,
        (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => x i) := by
  rfl

private lemma gate1_one_apply (a b : Bool) :
    ((1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
      if a = b then 1 else 0 := by
  change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) = _
  rw [Matrix.one_apply]
  exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl

theorem tensorOneQubit_one {d : ℕ} :
    tensorOneQubit (fun _ : Fin d => (1 : Gate 1)) = 1 := by
  apply Subtype.ext
  ext y x
  change (tensorOneQubit (fun _ : Fin d => (1 : Gate 1)) :
      Matrix (Fin d → Bool) (Fin d → Bool) ℂ) y x =
    (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) y x
  rw [tensorOneQubit_apply, Matrix.one_apply]
  simp_rw [gate1_one_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    have hne : ∃ i : Fin d, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem hasEntriesIn_tensorOneQubit {d : ℕ} {R : Subring ℂ} {V : Fin d → Gate 1}
    (hV : ∀ i, HasEntriesIn R (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) :
    HasEntriesIn R (tensorOneQubit V : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) := fun y x => by
  rw [tensorOneQubit_apply]
  exact prod_mem fun i _ => hV i _ _

private def singleWireEmb {k : ℕ} (q : Fin k) : Fin 1 ↪ Fin k :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

private lemma placed_oneQubit_mul_tensorOneQubit {k : ℕ} (q : Fin k) (U : Gate 1)
    (w : Fin 1 ↪ Fin k) (hw : w 0 = q) (buf : Fin k → Gate 1) :
    place w U * tensorOneQubit buf = tensorOneQubit (Function.update buf q (U * buf q)) := by
  apply Subtype.ext
  ext y x
  change ((place w U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
      (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply, tensorOneQubit_apply]
  have hw_eq : w = singleWireEmb q := by
    ext i; rw [Fin.eq_zero i, hw]; rfl
  rw [hw_eq]
  have hplace : ∀ z : Fin k → Bool,
      (place (singleWireEmb q) U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y z =
        if AgreeOff (singleWireEmb q) y z then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => z q)
        else 0 := fun z => by
    rw [place_apply]
    refine if_congr (by simp [AgreeOff]) ?_ rfl
    congr 1
  simp_rw [hplace, ite_mul, zero_mul]
  rw [show (∑ z : Fin k → Bool, if AgreeOff (singleWireEmb q) y z then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => z q) *
          (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x else 0) =
      ∑ b : Bool,
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => b) *
          (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
            (Function.update y q b) x by
    have hsym : ∀ z : Fin k → Bool,
        AgreeOff (singleWireEmb q) y z ↔ AgreeOff (singleWireEmb q) z y :=
      fun z => ⟨AgreeOff.symm, AgreeOff.symm⟩
    simp_rw [hsym]
    rw [sum_agreeOff (singleWireEmb q) y]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun f => ?_
    have hglue : glue (singleWireEmb q) f y = Function.update y q (f 0) := by
      funext j
      by_cases hj : j = q
      · subst hj
        simp only [Function.update_self]
        exact glue_apply_emb (singleWireEmb j) f y 0
      · rw [Function.update_of_ne hj]
        exact glue_of_not (singleWireEmb q) f y (fun _ h => hj h.symm)
    rw [hglue]
    simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Function.update_self]]
  have hterm : ∀ b : Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => b) *
        (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
          (Function.update y q b) x =
      ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => b) *
        (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => x q)) *
      ∏ j ∈ Finset.univ.erase q,
        (buf j : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y j) (fun _ => x j) := by
    intro b
    rw [tensorOneQubit_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
      Function.update_self]
    have herase :
        (∏ j ∈ Finset.univ.erase q,
          (buf j : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => Function.update y q b j) (fun _ => x j)) =
        ∏ j ∈ Finset.univ.erase q,
          (buf j : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y j) (fun _ => x j) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  congr 1
  · rw [Function.update_self]
    change _ = ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) (fun _ => y q) (fun _ => x q)
    rw [Matrix.mul_apply]
    symm
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z => by
      have hz : (fun _ : Fin 1 => z 0) = z := funext fun j => by rw [Fin.eq_zero j]
      simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hz]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma placed_multiQubit_mul_tensorOneQubit {k d : ℕ} (U : Gate d) (w : Fin d ↪ Fin k)
    (buf : Fin k → Gate 1) :
    place w U * tensorOneQubit buf =
      tensorOneQubit (fun q => if ∃ i, w i = q then 1 else buf q) *
        place w (U * tensorOneQubit (fun i => buf (w i))) := by
  let buf_off : Fin k → Gate 1 := fun q => if ∃ i, w i = q then 1 else buf q
  let offSet : Finset (Fin k) := Finset.univ.filter fun q => ¬∃ i, w i = q
  let onSet : Finset (Fin k) := Finset.univ.filter fun q => ∃ i, w i = q
  have hprod_split : ∀ (f : Fin k → ℂ),
      (∏ q : Fin k, f q) = (∏ i : Fin d, f (w i)) * (∏ q ∈ offSet, f q) := fun f => by
    have hdisj : Disjoint onSet offSet := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion : onSet ∪ offSet = Finset.univ := by
      ext q
      simp only [onSet, offSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Classical.em _
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    have himg : onSet = Finset.univ.image w := by
      ext q; simp [onSet]
    rw [himg, Finset.prod_image (fun i _ j _ h => w.injective h)]
  apply Subtype.ext
  ext y x
  change ((place w U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
      (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) y x =
    ((tensorOneQubit buf_off : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
      (place w (U * tensorOneQubit (fun i => buf (w i))) :
        Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) y x
  let fusedG : Matrix (Fin d → Bool) (Fin d → Bool) ℂ :=
    (U * tensorOneQubit (fun i => buf (w i)) : Gate d)
  have hLHS : ((place w U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
      (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) y x =
      fusedG (y ∘ w) (x ∘ w) *
      ∏ q ∈ offSet,
        (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) := by
    rw [Matrix.mul_apply]
    have h1 : ∀ z : Fin k → Bool,
        (place w U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y z *
          (tensorOneQubit buf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x =
        if AgreeOff w z y then
          ((U : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) (y ∘ w) (z ∘ w) *
            (tensorOneQubit (fun i => buf (w i)) :
              Matrix (Fin d → Bool) (Fin d → Bool) ℂ) (z ∘ w) (x ∘ w)) *
          ∏ q ∈ offSet,
            (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
        else 0 := fun z => by
      rw [place_apply]
      have hiff : (∀ q, (¬∃ i, w i = q) → y q = z q) ↔ AgreeOff w z y := by
        simp only [AgreeOff, not_exists]
        exact ⟨fun h q hq => (h q hq).symm, fun h q hq => (h q hq).symm⟩
      rw [if_congr hiff rfl rfl]
      split_ifs with hzy
      · rw [tensorOneQubit_apply, hprod_split, tensorOneQubit_apply]
        have hoff :
            (∏ q ∈ offSet,
              (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z q) (fun _ => x q)) =
            ∏ q ∈ offSet,
              (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) :=
          Finset.prod_congr rfl fun q hq => by
            have hq' : ∀ i, w i ≠ q := by
              have := (Finset.mem_filter.mp hq).2
              exact fun i hi => this ⟨i, hi⟩
            rw [hzy q hq']
        rw [hoff]
        simp only [Function.comp_apply]
        ring
      · exact zero_mul _
    simp_rw [h1]
    rw [sum_agreeOff_comp w y (fun b =>
      ((U : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) (y ∘ w) b *
        (tensorOneQubit (fun i => buf (w i)) :
          Matrix (Fin d → Bool) (Fin d → Bool) ℂ) b (x ∘ w)) *
      ∏ q ∈ offSet,
        (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q))]
    rw [← Finset.sum_mul]
    rfl
  have hRHS : ((tensorOneQubit buf_off : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
      (place w (U * tensorOneQubit (fun i => buf (w i))) :
        Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) y x =
      fusedG (y ∘ w) (x ∘ w) *
      ∏ q ∈ offSet,
        (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) := by
    rw [Matrix.mul_apply]
    let z₀ : Fin k → Bool := glue w (y ∘ w) x
    rw [Finset.sum_eq_single z₀]
    · have h1 : (tensorOneQubit buf_off : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y z₀ =
          ∏ q ∈ offSet,
            (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) := by
        rw [tensorOneQubit_apply, hprod_split]
        have hon : (∏ i : Fin d,
            (buf_off (w i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => y (w i)) (fun _ => z₀ (w i))) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          have hbo : buf_off (w i) = 1 := ite_eq_left ⟨i, rfl⟩
          rw [hbo, gate1_one_apply]
          simp [z₀]
        have hoff : (∏ q ∈ offSet,
            (buf_off q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => z₀ q)) =
            ∏ q ∈ offSet,
              (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hq' : ¬∃ i, w i = q := (Finset.mem_filter.mp hq).2
          have hbo : buf_off q = buf q := ite_eq_right hq'
          have hzq : z₀ q = x q := glue_of_not w _ x (fun i hi => hq' ⟨i, hi⟩)
          rw [hbo, hzq]
        rw [hon, one_mul, hoff]
      have h2 : (place w (U * tensorOneQubit (fun i => buf (w i))) :
          Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z₀ x = fusedG (y ∘ w) (x ∘ w) := by
        rw [place_apply, ite_eq_left (fun q hq => glue_of_not w _ x (fun i hi => hq ⟨i, hi⟩))]
        dsimp only [z₀, fusedG]
        rw [glue_comp]
      rw [h1, h2, mul_comm]
    · intro z _ hne
      rw [place_apply]
      split_ifs with hzx
      · rw [tensorOneQubit_apply, hprod_split]
        have hdiff : ∃ i : Fin d, y (w i) ≠ z (w i) := by
          by_contra hall
          push Not at hall
          apply hne
          funext q
          by_cases hq : ∃ i, w i = q
          · obtain ⟨i, rfl⟩ := hq
            simp only [z₀, glue_apply_emb, Function.comp_apply]
            exact (hall i).symm
          · dsimp only [z₀]
            rw [glue_of_not w _ x (fun i hi => hq ⟨i, hi⟩)]
            exact hzx q hq
        obtain ⟨i, hi⟩ := hdiff
        have hon0 : (∏ j : Fin d,
            (buf_off (w j) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => y (w j)) (fun _ => z (w j))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hbo : buf_off (w i) = 1 := ite_eq_left ⟨i, rfl⟩
          rw [hbo, gate1_one_apply, ite_eq_right hi]
        rw [hon0, zero_mul, zero_mul]
      · exact mul_zero _
    · intro h; exact absurd (Finset.mem_univ z₀) h
  rw [hLHS, hRHS]

private def placeLayer {k : ℕ} (buf : Fin k → Gate 1) : Circuit k :=
  (List.finRange k).map fun q => ⟨1, buf q, singleWireEmb q⟩

private lemma placeLayer_length {k : ℕ} (buf : Fin k → Gate 1) : (placeLayer buf).length = k := by
  simp [placeLayer]

private lemma placeLayer_matrix_aux {k : ℕ} (L : List (Fin k)) (hnd : L.Nodup)
    (buf : Fin k → Gate 1) :
    (Circuit.matrix (L.map fun q => ⟨1, buf q, singleWireEmb q⟩)) =
      tensorOneQubit (fun q => if q ∈ L then buf q else 1) := by
  induction L with
  | nil =>
    simp only [List.map_nil, Circuit.matrix_nil, List.not_mem_nil, ↓reduceIte]
    exact tensorOneQubit_one.symm
  | cons q L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, Circuit.matrix_cons, ih hnd.2]
    have hcomm :
        tensorOneQubit (fun j => if j ∈ L then buf j else 1) *
          (⟨1, buf q, singleWireEmb q⟩ : PlacedGate k).matrix =
        (⟨1, buf q, singleWireEmb q⟩ : PlacedGate k).matrix *
          tensorOneQubit (fun j => if j ∈ L then buf j else 1) := by
      rw [← ih hnd.2]
      simpa [Circuit.matrix_cons, Circuit.matrix_nil] using
        circuit_matrix_comm_of_disjoint
          (C₁ := L.map fun j => (⟨1, buf j, singleWireEmb j⟩ : PlacedGate k))
          (C₂ := [⟨1, buf q, singleWireEmb q⟩])
          fun g' hg' g₂ hg₂ i j heq => by
            simp only [List.mem_singleton] at hg₂; subst hg₂
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hg'
            have hqq : q' = q := heq
            exact hnd.1 (hqq ▸ hq')
    rw [hcomm, PlacedGate.matrix,
      placed_oneQubit_mul_tensorOneQubit q (buf q) (singleWireEmb q) rfl]
    congr 1
    funext j
    by_cases hj : j = q
    · subst hj
      simp [hnd.1]
    · simp [hj]

private lemma placeLayer_matrix {k : ℕ} (buf : Fin k → Gate 1) :
    (placeLayer buf).matrix = tensorOneQubit buf := by
  rw [placeLayer, placeLayer_matrix_aux (List.finRange k) (List.nodup_finRange k) buf]
  congr 1
  funext q
  simp

private noncomputable def fuseLoop {k : ℕ} (buf : Fin k → Gate 1) : Circuit k → Circuit k
  | [] => placeLayer buf
  | ⟨1, U, w⟩ :: tail =>
      fuseLoop (Function.update buf (w 0) (U * buf (w 0))) tail
  | ⟨arity, U, w⟩ :: tail =>
      ⟨arity, U * tensorOneQubit (fun i => buf (w i)), w⟩ ::
        fuseLoop (fun q => if ∃ i, w i = q then 1 else buf q) tail

/-- **1-qubit gate fusion:** absorbs arbitrarily many 1-qubit gates into adjacent multi-qubit
gates plus a single final 1-qubit layer of `k` gates. -/
noncomputable def fuseOneQubit {k : ℕ} (C : Circuit k) : Circuit k :=
  fuseLoop (fun _ => 1) C

private lemma fuseLoop_matrix {k : ℕ} (buf : Fin k → Gate 1) (C : Circuit k) :
    (fuseLoop buf C).matrix = Circuit.matrix C * tensorOneQubit buf := by
  induction C generalizing buf with
  | nil =>
    rw [fuseLoop, placeLayer_matrix, Circuit.matrix_nil, one_mul]
  | cons g tail ih =>
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, mul_assoc, ← placed_multiQubit_mul_tensorOneQubit, ← mul_assoc]
    | 1 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, ← placed_oneQubit_mul_tensorOneQubit (w 0) U w rfl, mul_assoc]
    | d + 2 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, mul_assoc, ← placed_multiQubit_mul_tensorOneQubit, ← mul_assoc]

/-- 1-qubit gate fusion preserves the circuit unitary exactly. -/
theorem fuseOneQubit_matrix {k : ℕ} (C : Circuit k) :
    (fuseOneQubit C).matrix = C.matrix := by
  rw [fuseOneQubit, fuseLoop_matrix, tensorOneQubit_one, mul_one]

private lemma fuseLoop_length {k : ℕ} (buf : Fin k → Gate 1) {C : Circuit k}
    (hpos : ∀ g ∈ C, 1 ≤ g.arity) :
    (fuseLoop buf C).length = multiQubitCount C + k := by
  induction C generalizing buf with
  | nil => simp [fuseLoop, placeLayer_length, multiQubitCount]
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
    simp only [fuseLoop, placeLayer, List.mem_map] at hg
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
    (hpos : ∀ g ∈ C, 1 ≤ g.arity) (hr : ∀ g ∈ C, g.arity ≤ r) :
    ((fuseLoop buf C).map PlacedGate.arity).sum ≤ r * multiQubitCount C + k := by
  induction C generalizing buf with
  | nil =>
    simp [fuseLoop, placeLayer, multiQubitCount, Function.comp_def]
  | cons g tail ih =>
    have htail_pos := fun g' hg' => hpos g' (List.mem_cons_of_mem _ hg')
    have htail_r := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hg_pos : 1 ≤ g.arity := hpos g (List.mem_cons_self ..)
    have hg_r : g.arity ≤ r := hr g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    dsimp only at hg_pos hg_r
    match arity with
    | 0 => omega
    | 1 =>
      have hcnt : multiQubitCount (⟨1, U, w⟩ :: tail) = multiQubitCount tail := by
        simp [multiQubitCount]
      rw [fuseLoop, hcnt]
      exact ih _ htail_pos htail_r
    | d + 2 =>
      have hcnt : multiQubitCount (⟨d + 2, U, w⟩ :: tail) = multiQubitCount tail + 1 := by
        have h2 : 2 ≤ d + 2 := by omega
        simp [multiQubitCount, h2]
      simp only [fuseLoop, hcnt, List.map_cons, List.sum_cons]
      have hih := ih (fun q => if ∃ i, w i = q then 1 else buf q) htail_pos htail_r
      linarith

theorem fuseOneQubit_sum_arity_le {k r : ℕ} {C : Circuit k}
    (hpos : ∀ g ∈ C, 1 ≤ g.arity) (hr : ∀ g ∈ C, g.arity ≤ r) :
    ((fuseOneQubit C).map PlacedGate.arity).sum ≤ r * multiQubitCount C + k :=
  fuseLoop_sum_arity_le (fun _ => 1) hpos hr

private lemma fuseLoop_hasEntriesIn {k : ℕ} {R : Subring ℂ} (buf : Fin k → Gate 1)
    (hbuf : ∀ q, HasEntriesIn R (buf q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    {C : Circuit k}
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ fuseLoop buf C,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
  induction C generalizing buf with
  | nil =>
    intro g hg
    simp only [fuseLoop, placeLayer, List.mem_map] at hg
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
      · exact hg.mul (hasEntriesIn_tensorOneQubit fun i => hbuf (w i))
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
      · exact hg.mul (hasEntriesIn_tensorOneQubit fun i => hbuf (w i))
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

private def ketBraVertexEquiv (L k : ℕ) : KetBraVertex L k ≃ (Fin L ⊕ Fin L) ⊕ Fin k where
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
  Fintype.ofEquiv ((Fin L ⊕ Fin L) ⊕ Fin k)
    { toFun := fun
        | .inl (.inl t) => .ket t
        | .inl (.inr t) => .bra t
        | .inr q => .glue q
      invFun := fun
        | .ket t => .inl (.inl t)
        | .bra t => .inl (.inr t)
        | .glue q => .inr q
      left_inv := fun v => by rcases v with (t | t) | q <;> rfl
      right_inv := fun v => by cases v <;> rfl }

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

private noncomputable def wirePort {k : ℕ} (g : PlacedGate k) (q : Fin k) :
    Option (Fin g.arity) :=
  if h : ∃ i, g.wires i = q then some h.choose else none

private lemma wirePort_eq_some_iff {k : ℕ} (g : PlacedGate k) (q : Fin k) (i : Fin g.arity) :
    wirePort g q = some i ↔ g.wires i = q := by
  unfold wirePort
  constructor
  · intro h
    split_ifs at h with hex
    cases h
    exact hex.choose_spec
  · intro hi
    have hex : ∃ j, g.wires j = q := ⟨i, hi⟩
    rw [dite_eq_left hex]
    exact congrArg some (g.wires.injective (hex.choose_spec.trans hi.symm))

private def prevGate {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) : Option (Fin C.length) :=
  let s := Finset.univ.filter fun t : Fin C.length =>
    (t : ℕ) < bound ∧ ∃ i, (C.get t).wires i = q
  if h : s.Nonempty then some (s.max' h) else none

private def nextGate {k : ℕ} (C : Circuit k) (q : Fin k) (t : Fin C.length) :
    Option (Fin C.length) :=
  let s := Finset.univ.filter fun u : Fin C.length =>
    t < u ∧ ∃ i, (C.get u).wires i = q
  if h : s.Nonempty then some (s.min' h) else none

private lemma prevGate_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ)
    (t' : Fin C.length) :
    prevGate C q bound = some t' ↔
      (t' : ℕ) < bound ∧ (∃ i, (C.get t').wires i = q) ∧
        ∀ u : Fin C.length, (u : ℕ) < bound → (∃ i, (C.get u).wires i = q) → u ≤ t' := by
  unfold prevGate
  set s := Finset.univ.filter fun t : Fin C.length =>
    (t : ℕ) < bound ∧ ∃ i, (C.get t).wires i = q
  constructor
  · intro h
    dsimp only at h
    split_ifs at h with hne
    cases h
    have hmem := Finset.mem_filter.mp (s.max'_mem hne)
    refine ⟨hmem.2.1, hmem.2.2, fun u hub hu =>
      s.le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hub, hu⟩)⟩
  · rintro ⟨htb, htq, hmax⟩
    have htmem : t' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ t', htb, htq⟩
    have hne : s.Nonempty := ⟨t', htmem⟩
    rw [dite_eq_left hne]
    apply congrArg some
    apply le_antisymm
    · have hm := Finset.mem_filter.mp (s.max'_mem hne)
      exact hmax _ hm.2.1 hm.2.2
    · exact s.le_max' t' htmem

private lemma prevGate_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    prevGate C q bound = none ↔
      ∀ u : Fin C.length, (u : ℕ) < bound → ∀ i, (C.get u).wires i ≠ q := by
  unfold prevGate
  set s := Finset.univ.filter fun t : Fin C.length =>
    (t : ℕ) < bound ∧ ∃ i, (C.get t).wires i = q
  constructor
  · intro h u hub i hi
    have hne : s.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hub, i, hi⟩⟩
    rw [dite_eq_left hne] at h
    exact Option.some_ne_none _ h
  · intro h
    have hemp : ¬s.Nonempty := by
      rintro ⟨u, hu⟩
      obtain ⟨_, hub, i, hi⟩ := Finset.mem_filter.mp hu
      exact h u hub i hi
    rw [dite_eq_right hemp]

private lemma nextGate_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (t u : Fin C.length) :
    nextGate C q t = some u ↔
      t < u ∧ (∃ i, (C.get u).wires i = q) ∧
        ∀ v : Fin C.length, t < v → (∃ i, (C.get v).wires i = q) → u ≤ v := by
  unfold nextGate
  set s := Finset.univ.filter fun v : Fin C.length =>
    t < v ∧ ∃ i, (C.get v).wires i = q
  constructor
  · intro h
    dsimp only at h
    split_ifs at h with hne
    cases h
    have hmem := Finset.mem_filter.mp (s.min'_mem hne)
    refine ⟨hmem.2.1, hmem.2.2, fun v htv hv =>
      s.min'_le v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, htv, hv⟩)⟩
  · rintro ⟨htu, huq, hmin⟩
    have humem : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ u, htu, huq⟩
    have hne : s.Nonempty := ⟨u, humem⟩
    rw [dite_eq_left hne]
    apply congrArg some
    apply le_antisymm
    · exact s.min'_le u humem
    · have hm := Finset.mem_filter.mp (s.min'_mem hne)
      exact hmin _ hm.2.1 hm.2.2

private lemma nextGate_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (t : Fin C.length) :
    nextGate C q t = none ↔
      ∀ v : Fin C.length, t < v → ∀ i, (C.get v).wires i ≠ q := by
  unfold nextGate
  set s := Finset.univ.filter fun v : Fin C.length =>
    t < v ∧ ∃ i, (C.get v).wires i = q
  constructor
  · intro h v htv i hi
    have hne : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, htv, i, hi⟩⟩
    rw [dite_eq_left hne] at h
    exact Option.some_ne_none _ h
  · intro h
    have hemp : ¬s.Nonempty := by
      rintro ⟨v, hv⟩
      obtain ⟨_, htv, i, hi⟩ := Finset.mem_filter.mp hv
      exact h v htv i hi
    rw [dite_eq_right hemp]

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

private noncomputable def prevOcc {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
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

private noncomputable def readWire {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) (q : Fin k) (bound : ℕ) : Bool :=
  match prevOcc C q bound with
  | none => x q
  | some e => w e

private noncomputable def ketInBits {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) (t : Fin C.length) : Fin (C.get t).arity → Bool :=
  fun i => readWire C x w ((C.get t).wires i) t

private def ketOutBits {k : ℕ} {C : Circuit k} (w : KetEdge C → Bool)
    (t : Fin C.length) : Fin (C.get t).arity → Bool :=
  fun i => w ⟨t, i⟩

private noncomputable def ketFinalBits {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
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
          exact Prod.ext
            (funext fun e => by simp [eqv])
            (funext fun i => by simp [eqv])
        rw [hsymm, ketFinalBits_append, ketProd_append])
    rw [← hsum, Fintype.sum_prod_type]
    have hgroup :
        (∑ w₀ : KetEdge C → Bool, ∑ b : Fin g.arity → Bool,
          if glue g.wires b (ketFinalBits C x w₀) = z then
            (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
              b (ketFinalBits C x w₀ ∘ g.wires) * ketProd C x w₀
          else 0) =
        ∑ u : Fin k → Bool,
          (∑ b : Fin g.arity → Bool,
            if glue g.wires b u = z then
              (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) b (u ∘ g.wires)
            else 0) *
          (∑ w₀ : KetEdge C → Bool, if ketFinalBits C x w₀ = u then ketProd C x w₀ else 0) := by
      have h1 : ∀ w₀ : KetEdge C → Bool,
          (∑ b : Fin g.arity → Bool,
            if glue g.wires b (ketFinalBits C x w₀) = z then
              (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
                b (ketFinalBits C x w₀ ∘ g.wires) * ketProd C x w₀
            else 0) =
          ∑ u : Fin k → Bool,
            (∑ b : Fin g.arity → Bool,
              if glue g.wires b u = z then
                (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) b (u ∘ g.wires)
              else 0) *
            (if ketFinalBits C x w₀ = u then ketProd C x w₀ else 0) := fun w₀ => by
        rw [Finset.sum_eq_single (ketFinalBits C x w₀)]
        · rw [ite_eq_left rfl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
        · intro u _ hne
          rw [ite_eq_right (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hgroup]
    have hgate : ∀ u : Fin k → Bool,
        (∑ b : Fin g.arity → Bool,
          if glue g.wires b u = z then
            (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) b (u ∘ g.wires)
          else 0) =
        (g.matrix : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z u := fun u => by
      rw [PlacedGate.matrix_apply]
      have hiff : ∀ b : Fin g.arity → Bool,
          glue g.wires b u = z ↔
            (∀ q, (¬∃ i, g.wires i = q) → z q = u q) ∧ b = z ∘ g.wires := fun b => by
        constructor
        · intro h
          refine ⟨fun q hq => ?_, funext fun i => ?_⟩
          · rw [← h]
            exact glue_of_not g.wires b u (fun i hi => hq ⟨i, hi⟩)
          · rw [← h]
            exact (glue_apply_emb g.wires b u i).symm
        · rintro ⟨hagree, rfl⟩
          funext q
          by_cases hq : ∃ i, g.wires i = q
          · obtain ⟨i, rfl⟩ := hq
            exact glue_apply_emb g.wires (z ∘ g.wires) u i
          · rw [glue_of_not g.wires _ u (fun i hi => hq ⟨i, hi⟩)]
            exact (hagree q hq).symm
      simp_rw [hiff]
      by_cases hagree : ∀ q, (¬∃ i, g.wires i = q) → z q = u q
      · rw [ite_eq_left hagree]
        have hcongr : ∀ b : Fin g.arity → Bool,
            (if (∀ q, (¬∃ i, g.wires i = q) → z q = u q) ∧ b = z ∘ g.wires then
              (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) b (u ∘ g.wires)
            else 0) =
            (if b = z ∘ g.wires then
              (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) b (u ∘ g.wires)
            else 0) := fun b => if_congr ⟨fun h => h.2, fun h => ⟨hagree, h⟩⟩ rfl rfl
        simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [ite_eq_right hagree]
        exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => hagree h.1)
    simp_rw [hgate, ih]
    rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul,
      Matrix.mul_apply]

/-! #### Doubled ket–bra `TensorNetwork` construction -/

private def ketBraSrc {k : ℕ} {C : Circuit k} :
    KetBraEdge C → KetBraVertex C.length k
  | .inl e => .ket e.1
  | .inr e => .bra e.1

private def ketBraTgt {k : ℕ} {C : Circuit k} :
    KetBraEdge C → KetBraVertex C.length k
  | .inl e =>
      match nextGate C ((C.get e.1).wires e.2) e.1 with
      | some u => .ket u
      | none => .glue ((C.get e.1).wires e.2)
  | .inr e =>
      match nextGate C ((C.get e.1).wires e.2) e.1 with
      | some u => .bra u
      | none => .glue ((C.get e.1).wires e.2)

/-- The sparse doubled ket–bra Boolean tensor network over `K` for a circuit `C : Circuit k`
with entries in a conjugate-closed subring `R ⊆ ℂ` specialized via `π : R →+* K`. -/
noncomputable def ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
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
      have hout : ketOutBits (fun e => w₁ (.inl e)) t = ketOutBits (fun e => w₂ (.inl e)) t := by
        funext i
        exact h (.inl ⟨t, i⟩) (Or.inl rfl)
      have hin : ketInBits C x (fun e => w₁ (.inl e)) t =
          ketInBits C x (fun e => w₂ (.inl e)) t := by
        funext i
        simp only [ketInBits, readWire]
        cases hocc : prevOcc C ((C.get t).wires i) t with
        | none => rfl
        | some e =>
          obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C ((C.get t).wires i) t e).mp hocc
          have hnext := ((prevGate_nextGate_duality C ((C.get t).wires i) t e.1 ⟨i, rfl⟩).mp hpg).2
          apply h (.inl e)
          right
          simp only [ketBraTgt, hwe, hnext]
      simp only [hout, hin]
    | bra t =>
      have hout : ketOutBits (fun e => w₁ (.inr e)) t = ketOutBits (fun e => w₂ (.inr e)) t := by
        funext i
        exact h (.inr ⟨t, i⟩) (Or.inl rfl)
      have hin : ketInBits C x (fun e => w₁ (.inr e)) t =
          ketInBits C x (fun e => w₂ (.inr e)) t := by
        funext i
        simp only [ketInBits, readWire]
        cases hocc : prevOcc C ((C.get t).wires i) t with
        | none => rfl
        | some e =>
          obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C ((C.get t).wires i) t e).mp hocc
          have hnext := ((prevGate_nextGate_duality C ((C.get t).wires i) t e.1 ⟨i, rfl⟩).mp hpg).2
          apply h (.inr e)
          right
          simp only [ketBraTgt, hwe, hnext]
      simp only [hout, hin]
    | glue q =>
      have hK : ketFinalBits C x (fun e => w₁ (.inl e)) q =
          ketFinalBits C x (fun e => w₂ (.inl e)) q := by
        simp only [ketFinalBits, readWire]
        cases hocc : prevOcc C q C.length with
        | none => rfl
        | some e =>
          obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C q C.length e).mp hocc
          have hnext := ((lastGate_nextGate_none_duality C q e.1).mp hpg).2
          apply h (.inl e)
          right
          simp only [ketBraTgt, hwe, hnext]
      have hB : ketFinalBits C x (fun e => w₁ (.inr e)) q =
          ketFinalBits C x (fun e => w₂ (.inr e)) q := by
        simp only [ketFinalBits, readWire]
        cases hocc : prevOcc C q C.length with
        | none => rfl
        | some e =>
          obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C q C.length e).mp hocc
          have hnext := ((lastGate_nextGate_none_duality C q e.1).mp hpg).2
          apply h (.inr e)
          right
          simp only [ketBraTgt, hwe, hnext]
      simp only [hK, hB]

/-- Joint input-and-edge locality of `ketBraNetwork`: the tensor at vertex `v` depends only on
incident edges and on the inputs at `v`'s wires (`(C.get t).wires i` for `.ket t`/`.bra t`, and
`q` for `.glue q`). -/
theorem ketBraNetwork_tensor_congr_input_edge {k : ℕ} (C : Circuit k)
    (x₁ x₂ : Fin k → Bool) (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K)
    (v : KetBraVertex C.length k) (w₁ w₂ : KetBraEdge C → Bool)
    (hx : match v with
      | .ket t | .bra t =>
          ∀ i : Fin (C.get t).arity, x₁ ((C.get t).wires i) = x₂ ((C.get t).wires i)
      | .glue q => x₁ q = x₂ q)
    (hw : ∀ e, (ketBraNetwork C x₁ O target hstar hC π).src e = v ∨
        (ketBraNetwork C x₁ O target hstar hC π).tgt e = v → w₁ e = w₂ e) :
    (ketBraNetwork C x₁ O target hstar hC π).tensor v w₁ =
      (ketBraNetwork C x₂ O target hstar hC π).tensor v w₂ := by
  cases v with
  | ket t =>
    have hout : ketOutBits (fun e => w₁ (.inl e)) t = ketOutBits (fun e => w₂ (.inl e)) t := by
      funext i
      exact hw (.inl ⟨t, i⟩) (Or.inl rfl)
    have hin : ketInBits C x₁ (fun e => w₁ (.inl e)) t =
        ketInBits C x₂ (fun e => w₂ (.inl e)) t := by
      funext i
      simp only [ketInBits, readWire]
      cases hocc : prevOcc C ((C.get t).wires i) t with
      | none => exact hx i
      | some e =>
        obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C ((C.get t).wires i) t e).mp hocc
        have hnext := ((prevGate_nextGate_duality C ((C.get t).wires i) t e.1 ⟨i, rfl⟩).mp hpg).2
        apply hw (.inl e)
        right
        simp only [ketBraNetwork, ketBraTgt, hwe, hnext]
    simp only [ketBraNetwork, hout, hin]
  | bra t =>
    have hout : ketOutBits (fun e => w₁ (.inr e)) t = ketOutBits (fun e => w₂ (.inr e)) t := by
      funext i
      exact hw (.inr ⟨t, i⟩) (Or.inl rfl)
    have hin : ketInBits C x₁ (fun e => w₁ (.inr e)) t =
        ketInBits C x₂ (fun e => w₂ (.inr e)) t := by
      funext i
      simp only [ketInBits, readWire]
      cases hocc : prevOcc C ((C.get t).wires i) t with
      | none => exact hx i
      | some e =>
        obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C ((C.get t).wires i) t e).mp hocc
        have hnext := ((prevGate_nextGate_duality C ((C.get t).wires i) t e.1 ⟨i, rfl⟩).mp hpg).2
        apply hw (.inr e)
        right
        simp only [ketBraNetwork, ketBraTgt, hwe, hnext]
    simp only [ketBraNetwork, hout, hin]
  | glue q =>
    have hK : ketFinalBits C x₁ (fun e => w₁ (.inl e)) q =
        ketFinalBits C x₂ (fun e => w₂ (.inl e)) q := by
      simp only [ketFinalBits, readWire]
      cases hocc : prevOcc C q C.length with
      | none => exact hx
      | some e =>
        obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C q C.length e).mp hocc
        have hnext := ((lastGate_nextGate_none_duality C q e.1).mp hpg).2
        apply hw (.inl e)
        right
        simp only [ketBraNetwork, ketBraTgt, hwe, hnext]
    have hB : ketFinalBits C x₁ (fun e => w₁ (.inr e)) q =
        ketFinalBits C x₂ (fun e => w₂ (.inr e)) q := by
      simp only [ketFinalBits, readWire]
      cases hocc : prevOcc C q C.length with
      | none => exact hx
      | some e =>
        obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C q C.length e).mp hocc
        have hnext := ((lastGate_nextGate_none_duality C q e.1).mp hpg).2
        apply hw (.inr e)
        right
        simp only [ketBraNetwork, ketBraTgt, hwe, hnext]
    simp only [ketBraNetwork, hK, hB]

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

/-- Every vertex of `ketBraNetwork` has degree at most `2 * r` (when `1 ≤ r` and every gate has
arity `≤ r`). -/
theorem maxDegreeLE_ketBraNetwork {k r : ℕ} (hr1 : 1 ≤ r) (C : Circuit k)
    (hr : ∀ g ∈ C, g.arity ≤ r) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).MaxDegreeLE (2 * r) := by
  intro v
  have hfin_ncard : ∀ (s : Set (KetBraEdge C)) (T : Finset (KetBraEdge C)),
      s ⊆ (T : Set (KetBraEdge C)) → s.ncard ≤ T.card := fun s T hsub => by
    calc
      s.ncard ≤ (T : Set (KetBraEdge C)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
  have hgate_deg : ∀ (mkV : Fin C.length → KetBraVertex C.length k)
      (mkE : KetEdge C → KetBraEdge C) (t : Fin C.length),
      (∀ e, ketBraSrc e = mkV t → ∃ e' : KetEdge C, e = mkE e' ∧ e'.1 = t) →
      (∀ e, ketBraTgt e = mkV t →
        ∃ e' : KetEdge C, e = mkE e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) →
      ({e | (ketBraNetwork C x O target hstar hC π).src e = mkV t ∨
            (ketBraNetwork C x O target hstar hC π).tgt e = mkV t} :
        Set (KetBraEdge C)).ncard ≤ 2 * r := fun mkV mkE t hsrc_char htgt_char => by
    let outEdges : Finset (KetBraEdge C) := Finset.univ.image fun i : Fin (C.get t).arity =>
      mkE ⟨t, i⟩
    let inEdges : Finset (KetBraEdge C) :=
      Finset.univ.biUnion fun i : Fin (C.get t).arity =>
        match prevOcc C ((C.get t).wires i) t with
        | none => ∅
        | some e => {mkE e}
    refine (hfin_ncard _ (outEdges ∪ inEdges) ?_).trans ?_
    · intro e he
      rw [Finset.coe_union, Set.mem_union]
      rcases he with hsrc | htgt
      · obtain ⟨⟨t', i'⟩, rfl, ht'⟩ := hsrc_char e hsrc
        dsimp only at ht'
        subst ht'
        left
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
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
    · have hout : outEdges.card ≤ (C.get t).arity :=
        Finset.card_image_le.trans (by simp)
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
  cases v with
  | ket t =>
    refine hgate_deg .ket .inl t ?_ ?_
    · intro e hsrc
      rcases e with e | e
      · simp only [ketBraSrc, KetBraVertex.ket.injEq] at hsrc
        exact ⟨e, rfl, hsrc⟩
      · simp [ketBraSrc] at hsrc
    · intro e htgt
      rcases e with e | e
      · simp only [ketBraTgt] at htgt
        cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
        | none => rw [hn] at htgt; cases htgt
        | some u => rw [hn] at htgt; cases htgt; exact ⟨e, rfl, hn⟩
      · simp only [ketBraTgt] at htgt
        cases hn : nextGate C ((C.get e.1).wires e.2) e.1 <;> rw [hn] at htgt <;> cases htgt
  | bra t =>
    refine hgate_deg .bra .inr t ?_ ?_
    · intro e hsrc
      rcases e with e | e
      · simp [ketBraSrc] at hsrc
      · simp only [ketBraSrc, KetBraVertex.bra.injEq] at hsrc
        exact ⟨e, rfl, hsrc⟩
    · intro e htgt
      rcases e with e | e
      · simp only [ketBraTgt] at htgt
        cases hn : nextGate C ((C.get e.1).wires e.2) e.1 <;> rw [hn] at htgt <;> cases htgt
      · simp only [ketBraTgt] at htgt
        cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
        | none => rw [hn] at htgt; cases htgt
        | some u => rw [hn] at htgt; cases htgt; exact ⟨e, rfl, hn⟩
  | glue q =>
    let glueEdges : Finset (KetBraEdge C) :=
      match prevOcc C q C.length with
      | none => ∅
      | some e => {Sum.inl e, Sum.inr e}
    refine (hfin_ncard _ glueEdges ?_).trans ?_
    · intro e he
      rcases he with hsrc | htgt
      · rcases e with e | e <;> simp [ketBraNetwork, ketBraSrc] at hsrc
      · rcases e with e | e <;>
        · simp only [ketBraNetwork, ketBraTgt] at htgt
          cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
          | some u => rw [hn] at htgt; cases htgt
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
        have hle2 : ({Sum.inl e, Sum.inr e} : Finset (KetBraEdge C)).card ≤ 2 :=
          Finset.card_le_two
        simp only [glueEdges, hocc]
        omega

private lemma contraction_ketBraNetwork_complex {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    (ketBraNetwork C x O target hstar hC R.subtype).contraction = projProb C x O target := by
  rw [TensorNetwork.contraction, projProb]
  have hprod_split : ∀ w : KetBraEdge C → Bool,
      (∏ v : KetBraVertex C.length k, (ketBraNetwork C x O target hstar hC R.subtype).tensor v w) =
      (if ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
          ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q then
        star (ketProd C x (fun e => w (.inr e))) * ketProd C x (fun e => w (.inl e))
      else 0) := fun w => by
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
  simp_rw [hprod_split]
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
  have hgroup : ∀ (wK wB : KetEdge C → Bool),
      (if ketFinalBits C x wK = ketFinalBits C x wB ∧
          ∀ q ∈ O, ketFinalBits C x wK q = target q then
        star (ketProd C x wB) * ketProd C x wK
      else 0) =
      ∑ z : Fin k → Bool,
        if ∀ q ∈ O, z q = target q then
          (if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
          (if ketFinalBits C x wK = z then ketProd C x wK else 0)
        else 0 := fun wK wB => by
    symm
    rw [Finset.sum_eq_single (ketFinalBits C x wK)]
    · by_cases hO : ∀ q ∈ O, ketFinalBits C x wK q = target q
      · rw [ite_eq_left hO, ite_eq_left rfl]
        by_cases heq : ketFinalBits C x wK = ketFinalBits C x wB
        · rw [ite_eq_left heq.symm, ite_eq_left ⟨heq, hO⟩]
        · rw [ite_eq_right (Ne.symm heq), ite_eq_right (fun h => heq h.1), zero_mul]
      · rw [ite_eq_right hO, ite_eq_right (fun h => hO h.2)]
    · intro z _ hne
      rw [ite_eq_right (Ne.symm hne), mul_zero, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  calc
    (∑ wB, ∑ wK, ∑ z,
        if ∀ q ∈ O, z q = target q then
          (if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
          (if ketFinalBits C x wK = z then ketProd C x wK else 0)
        else 0)
        = ∑ z, if ∀ q ∈ O, z q = target q then
            (∑ wB, if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
            (∑ wK, if ketFinalBits C x wK = z then ketProd C x wK else 0)
          else 0 := by
          have hswap : ∀ wB,
              (∑ wK, ∑ z,
                if ∀ q ∈ O, z q = target q then
                  (if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
                  (if ketFinalBits C x wK = z then ketProd C x wK else 0)
                else 0) =
              ∑ z, if ∀ q ∈ O, z q = target q then
                (if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
                (∑ wK, if ketFinalBits C x wK = z then ketProd C x wK else 0)
              else 0 := fun wB => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : ∀ q ∈ O, z q = target q
            · simp only [ite_eq_left hz, Finset.mul_sum]
            · simp only [ite_eq_right hz, Finset.sum_const_zero]
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : ∀ q ∈ O, z q = target q
          · simp only [ite_eq_left hz, Finset.sum_mul]
          · simp only [ite_eq_right hz, Finset.sum_const_zero]
    _ = ∑ z, if ∀ q ∈ O, z q = target q then
          star ((Circuit.matrix C : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x) *
            (Circuit.matrix C : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x
        else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs
          · have hbra :
                (∑ wB, if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) =
                star (∑ wB, if ketFinalBits C x wB = z then ketProd C x wB else 0) := by
              rw [star_sum]
              refine Finset.sum_congr rfl fun wB _ => by split_ifs <;> simp
            rw [hbra, sum_ketProd_eq_matrix]
          · rfl

private lemma ketBraNetwork_eq_map {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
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
noncomputable def activeFusedCircuit {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    Circuit (activeWires Q O).card :=
  fuseOneQubit (restrictCircuit (activeWires Q O) Q)

theorem activeFusedCircuit_def {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    activeFusedCircuit Q O = fuseOneQubit (restrictCircuit (activeWires Q O) Q) := by rfl

private lemma activeFusedCircuit_hasEntriesIn {N : ℕ} {R : Subring ℂ} {Q : Circuit N}
    (O : Finset (Fin N))
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ activeFusedCircuit Q O,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fuseOneQubit_hasEntriesIn (restrictCircuit_hasEntriesIn (activeWires Q O) hQ)

/-- End-to-end compiled doubled ket–bra Boolean tensor network over `K` for a circuit `Q`,
initial basis state `x`, and projection `(O, target)`. -/
noncomputable def compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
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

theorem compiledKetBraNetwork_def {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    compiledKetBraNetwork Q x O target hstar hQ π =
      ketBraNetwork (activeFusedCircuit Q O) (x ∘ activeEmb (activeWires Q O))
        (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
        (target ∘ activeEmb (activeWires Q O))
        hstar
        (fun g hg => fuseOneQubit_hasEntriesIn (restrictCircuit_hasEntriesIn (activeWires Q O) hQ)
          g (activeFusedCircuit_def Q O ▸ hg))
        π := by
  rfl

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
  maxDegreeLE_ketBraNetwork hr1 _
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
  have hpos := restrictCircuit_arity_pos (activeWires Q O) Q
  have hrar := restrictCircuit_arity_le (activeWires Q O) hr
  have hcnt := restrictCircuit_multiQubitCount (activeWires Q O)
    (by rw [activeWires]; exact Finset.subset_union_left)
  rw [card_ketBraEdge, activeFusedCircuit]
  have hsum := fuseOneQubit_sum_arity_le hpos hrar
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
