/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.ModelTheory.Semantics

/-!
# Symmetric relational threshold circuits

This module defines arbitrary-depth relational threshold circuits `RelCircuit L n` over a
first-order language `L` on `n` vertices (`Fin n`), together with the standard Anderson–Dawar
symmetry condition `RelCircuit.IsSymmetric` (after [AndersonDawar2017]):
every vertex permutation `π : Equiv.Perm (Fin n)` extends to at least one circuit automorphism
`φ : Equiv.Perm (Fin C.size)` commuting with gate operations and child sets and fixing `C.out`
(`RelCircuit.IsAut`).

Unlike bounded-depth classes such as `TC⁰`, `RelCircuit` places no bound on circuit depth. Gates
include constants, equality, relational inputs `R(a₁, …, aₗ)`, negation (NOR on the child set,
reducing to ordinary unary negation on singleton child sets), unbounded fan-in conjunction,
disjunction, majority, and arbitrary threshold gates `Th_t`.

We also retain `RelCircuit.Symmetry` for circuits equipped with an explicit homomorphic
`Equiv.Perm (Fin n)` action (a convenient witness of `RelCircuit.IsSymmetric` via
`Symmetry.isSymmetric`), while developing the stabilizer, support, and invariance theory directly
for arbitrary `RelCircuit.IsSymmetric` circuits: for any gate `g`, its stabilizer projection
`C.autGateStabilizer g = {π | ∃ φ, C.IsAut π φ ∧ φ g = g}` is a subgroup of `Equiv.Perm (Fin n)` of
index at most `C.size` (`RelCircuit.autGateStabilizer_index_le_size`), and two extensions of the
same vertex permutation `π` always agree on gate evaluation (`IsAut.evalGate_eq_of_same_perm`).

We define the alternating pointwise fixing subgroup `altFixingSubgroup S` (even permutations fixing
`S` pointwise) and the notions of `Sym`-support (`RelCircuit.IsSupport`) and `Alt`-support
(`RelCircuit.IsAltSupport`) of a gate (after [AndersonDawar2017]).

## Main definitions

* `Cslib.Circuits.Boolean.SymmetricCircuit.GateOp`: gate operations over `L` on `Fin n`.
* `Cslib.Circuits.Boolean.SymmetricCircuit.GateOp.evalCount`: gate evaluation from child degree and
  true-child count.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit`: finite acyclic arbitrary-depth relational
  threshold circuits on `Fin n`.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.evalGate`,
  `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.eval`: circuit semantics on
  `L.Structure (Fin n)`.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsAut`,
  `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsSymmetric`: standard Anderson–Dawar circuit
  automorphisms and symmetry (after [AndersonDawar2017]; exact section/theorem locators not
  verified offline).
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.Symmetry`: explicit homomorphic
  `Equiv.Perm (Fin n)` symmetry action on a circuit.
* `Cslib.Circuits.Boolean.SymmetricCircuit.altFixingSubgroup`: even permutations fixing a finite
  set pointwise.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.autGateStabilizer`,
  `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsSupport`,
  `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsAltSupport`: gate stabilizer projections,
  `Sym`-supports, and `Alt`-supports.

## Main results

* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsAut.depth_eq`: circuit automorphisms
  preserve intrinsic DAG depth.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsAut.evalGate_inducedStructure`,
  `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.eval_inducedStructure_of_isSymmetric`:
  equivariance and isomorphism invariance of symmetric circuits.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.IsAut.evalGate_eq_of_same_perm`: any two
  automorphisms extending the same vertex permutation evaluate every gate identically.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.autGateStabilizer_index_le_size`: for any
  symmetric circuit, every gate stabilizer projection has index at most `C.size`.
* `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.mem_altSupport_of_op_rel`,
  `Cslib.Circuits.Boolean.SymmetricCircuit.RelCircuit.mem_altSupport_of_op_eq`: input coordinates
  of relational and equality gates lie in every sufficiently small `Alt`-support.
-/

@[expose] public section

universe u v

open FirstOrder Language Structure

namespace Cslib.Circuits.Boolean.SymmetricCircuit

/-! ### Alternating pointwise fixing subgroups -/

/-- The subgroup of even permutations of `α` that fix every element of `S` pointwise. -/
def altFixingSubgroup {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Subgroup (Equiv.Perm α) :=
  fixingSubgroup (Equiv.Perm α) (S : Set α) ⊓ alternatingGroup α

theorem mem_altFixingSubgroup_iff {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {π : Equiv.Perm α} :
    π ∈ altFixingSubgroup S ↔ (∀ x ∈ S, π x = x) ∧ Equiv.Perm.sign π = 1 := by
  simp only [altFixingSubgroup, Subgroup.mem_inf, mem_fixingSubgroup_iff,
    Finset.mem_coe, Equiv.Perm.smul_def, Equiv.Perm.mem_alternatingGroup]

theorem altFixingSubgroup_anti {α : Type*} [Fintype α] [DecidableEq α]
    {S T : Finset α} (hST : S ⊆ T) :
    altFixingSubgroup T ≤ altFixingSubgroup S := by
  intro π hπ
  rw [mem_altFixingSubgroup_iff] at hπ ⊢
  exact ⟨fun x hx => hπ.1 x (hST hx), hπ.2⟩

theorem altFixingSubgroup_empty {α : Type*} [Fintype α] [DecidableEq α] :
    altFixingSubgroup (∅ : Finset α) = alternatingGroup α := by
  ext π
  simp [mem_altFixingSubgroup_iff, Equiv.Perm.mem_alternatingGroup]

theorem mem_altFixingSubgroup_map_iff {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {π γ : Equiv.Perm α} :
    γ ∈ altFixingSubgroup (S.map π.toEmbedding) ↔ π⁻¹ * γ * π ∈ altFixingSubgroup S := by
  simp only [mem_altFixingSubgroup_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, map_mul, map_inv,
    Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨hfix, hsign⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hfix x hx, Equiv.Perm.inv_def, π.symm_apply_apply]
    · rw [hsign, mul_one, inv_mul_cancel]
  · rintro ⟨hfix, hsign⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · have := congrArg π (hfix x hx)
      simpa only [Equiv.Perm.inv_def, π.apply_symm_apply] using this
    · have hmul : (Equiv.Perm.sign π)⁻¹ * Equiv.Perm.sign γ * Equiv.Perm.sign π =
          Equiv.Perm.sign γ := by
        rw [mul_comm _ (Equiv.Perm.sign γ), mul_assoc, inv_mul_cancel, mul_one]
      rwa [hmul] at hsign

/-! ### Relational threshold circuits -/

/-- Operations of an arbitrary-depth relational threshold circuit over a language `L` on `Fin n`. -/
inductive GateOp (L : Language.{u, v}) (n : ℕ) : Type v where
  /-- Constant Boolean gate. -/
  | const (b : Bool)
  /-- Equality test between two vertices of `Fin n`. -/
  | eq (u v : Fin n)
  /-- Relational input atom `R(args 0, …, args (l - 1))`. -/
  | rel {l : ℕ} (R : L.Relations l) (args : Fin l → Fin n)
  /-- Negation (NOR on the child set; unary NOT when the gate has a single child). -/
  | not
  /-- Unbounded fan-in conjunction. -/
  | and
  /-- Unbounded fan-in disjunction. -/
  | or
  /-- Unbounded fan-in majority (at least `⌈d/2⌉ = (d + 1) / 2` true children). -/
  | maj
  /-- Unbounded fan-in threshold gate (at least `t` true children). -/
  | threshold (t : ℕ)

namespace GateOp

/-- Action of a vertex permutation `π : Equiv.Perm (Fin n)` on gate operations. -/
def map {L : Language.{u, v}} {n : ℕ} (π : Equiv.Perm (Fin n)) :
    GateOp L n → GateOp L n
  | .const b => .const b
  | .eq u v => .eq (π u) (π v)
  | .rel R args => .rel R (π ∘ args)
  | .not => .not
  | .and => .and
  | .or => .or
  | .maj => .maj
  | .threshold t => .threshold t

@[simp] theorem map_one {L : Language.{u, v}} {n : ℕ} (o : GateOp L n) :
    o.map 1 = o := by
  cases o <;> rfl

@[simp] theorem map_mul {L : Language.{u, v}} {n : ℕ}
    (π₁ π₂ : Equiv.Perm (Fin n)) (o : GateOp L n) :
    o.map (π₁ * π₂) = (o.map π₂).map π₁ := by
  cases o <;> rfl

/-- Evaluate a gate operation given a structure `A` on `Fin n`, the total number `deg` of children,
and the number `trueCount` of children evaluating to `true`. -/
noncomputable def evalCount {L : Language.{u, v}} {n : ℕ} (A : L.Structure (Fin n))
    (deg trueCount : ℕ) : GateOp L n → Bool
  | .const b => b
  | .eq u v => decide (u = v)
  | .rel R args => @decide (A.RelMap R args) (Classical.propDecidable _)
  | .not => decide (trueCount = 0)
  | .and => decide (trueCount = deg)
  | .or => decide (0 < trueCount)
  | .maj => decide ((deg + 1) / 2 ≤ trueCount)
  | .threshold t => decide (t ≤ trueCount)

end GateOp

/-- An arbitrary-depth finite acyclic relational threshold circuit over `L` on `n` vertices.

Acyclicity is witnessed by `rank : Fin size → ℕ` strictly decreasing along child edges; this
witness need not be preserved by circuit symmetries (whereas the intrinsic DAG depth `depth` is). -/
structure RelCircuit (L : Language.{u, v}) (n : ℕ) : Type v where
  /-- Number of gates in the circuit. -/
  size : ℕ
  /-- Operation of each gate. -/
  op : Fin size → GateOp L n
  /-- Set of child gates feeding into each gate. -/
  children : Fin size → Finset (Fin size)
  /-- Acyclicity rank witness strictly decreasing on children. -/
  rank : Fin size → ℕ
  /-- Every child has strictly smaller rank than its parent. -/
  rank_lt : ∀ g h, h ∈ children g → rank h < rank g
  /-- Designated output gate. -/
  out : Fin size

namespace RelCircuit

variable {L : Language.{u, v}} {n : ℕ}

/-- Intrinsic DAG depth of a gate: `0` for leaves and `1 + max_{h ∈ children g} depth h`
otherwise. -/
def depth (C : RelCircuit L n) (g : Fin C.size) : ℕ :=
  (C.children g).attach.sup fun h => C.depth h.val + 1
termination_by C.rank g
decreasing_by exact C.rank_lt g h.val h.property

theorem depth_eq (C : RelCircuit L n) (g : Fin C.size) :
    C.depth g = (C.children g).sup fun h => C.depth h + 1 := by
  rw [depth]
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun h _ => Finset.le_sup (f := fun x => C.depth x + 1) h.property
  · exact Finset.sup_le fun h hh =>
      Finset.le_sup (f := fun x : {x // x ∈ C.children g} => C.depth x.val + 1)
        (Finset.mem_attach _ ⟨h, hh⟩)

theorem depth_lt_of_mem_children (C : RelCircuit L n) {g h : Fin C.size}
    (hh : h ∈ C.children g) : C.depth h < C.depth g := by
  rw [C.depth_eq g]
  exact Nat.lt_of_succ_le (Finset.le_sup (f := fun x => C.depth x + 1) hh)

/-- Evaluate gate `g` of `C` on an `L`-structure `A` with carrier `Fin n`. -/
noncomputable def evalGate (C : RelCircuit L n) (A : L.Structure (Fin n)) (g : Fin C.size) : Bool :=
  let trueCount :=
    ((C.children g).attach.filter fun h => C.evalGate A h.val = true).card
  (C.op g).evalCount A (C.children g).card trueCount
termination_by C.rank g
decreasing_by all_goals exact C.rank_lt g _ (Subtype.property _)

/-- The number of children of `g` evaluating to `true` on structure `A`. -/
noncomputable def trueChildrenCount (C : RelCircuit L n) (A : L.Structure (Fin n))
    (g : Fin C.size) : ℕ :=
  ((C.children g).filter fun h => C.evalGate A h = true).card

theorem evalGate_eq (C : RelCircuit L n) (A : L.Structure (Fin n)) (g : Fin C.size) :
    C.evalGate A g =
      (C.op g).evalCount A (C.children g).card (C.trueChildrenCount A g) := by
  rw [evalGate]
  dsimp only
  congr 1
  unfold trueChildrenCount
  refine Finset.card_bij (fun h _ => h.val) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hh ⊢
    exact ⟨h.property, hh⟩
  · intro h₁ _ h₂ _ hEq
    exact Subtype.ext hEq
  · intro h hh
    simp only [Finset.mem_filter] at hh
    exact ⟨⟨h, hh.1⟩, by simp [hh.2], rfl⟩

/-- Evaluate the output gate of `C` on an `L`-structure `A` with carrier `Fin n`. -/
noncomputable def eval (C : RelCircuit L n) (A : L.Structure (Fin n)) : Bool :=
  C.evalGate A C.out

@[simp] theorem evalGate_const (C : RelCircuit L n) (A : L.Structure (Fin n)) (g : Fin C.size)
    {b : Bool} (h : C.op g = .const b) : C.evalGate A g = b := by
  rw [evalGate_eq, h]; rfl

theorem evalGate_eq_op (C : RelCircuit L n) (A : L.Structure (Fin n)) (g : Fin C.size)
    {u v : Fin n} (h : C.op g = .eq u v) : C.evalGate A g = decide (u = v) := by
  rw [evalGate_eq, h]; rfl

theorem evalGate_rel (C : RelCircuit L n) (A : L.Structure (Fin n)) (g : Fin C.size)
    {l : ℕ} {R : L.Relations l} {args : Fin l → Fin n} (h : C.op g = .rel R args) :
    C.evalGate A g = true ↔ A.RelMap R args := by
  rw [evalGate_eq, h, GateOp.evalCount]
  exact @decide_eq_true_iff (A.RelMap R args) (Classical.propDecidable _)

theorem evalGate_not_singleton (C : RelCircuit L n) (A : L.Structure (Fin n))
    {g h : Fin C.size} (hop : C.op g = .not) (hc : C.children g = {h}) :
    C.evalGate A g = !C.evalGate A h := by
  rw [evalGate_eq, hop, GateOp.evalCount, trueChildrenCount, hc]
  cases hval : C.evalGate A h <;> simp [hval]

theorem evalGate_and (C : RelCircuit L n) (A : L.Structure (Fin n)) {g : Fin C.size}
    (hop : C.op g = .and) :
    C.evalGate A g = true ↔ ∀ h ∈ C.children g, C.evalGate A h = true := by
  rw [evalGate_eq, hop, GateOp.evalCount, trueChildrenCount, decide_eq_true_iff,
    Finset.card_filter_eq_iff]

theorem evalGate_or (C : RelCircuit L n) (A : L.Structure (Fin n)) {g : Fin C.size}
    (hop : C.op g = .or) :
    C.evalGate A g = true ↔ ∃ h ∈ C.children g, C.evalGate A h = true := by
  rw [evalGate_eq, hop, GateOp.evalCount, trueChildrenCount, decide_eq_true_iff,
    Finset.card_pos, Finset.filter_nonempty_iff]

theorem evalGate_maj (C : RelCircuit L n) (A : L.Structure (Fin n)) {g : Fin C.size}
    (hop : C.op g = .maj) :
    C.evalGate A g = true ↔
      ((C.children g).card + 1) / 2 ≤ C.trueChildrenCount A g := by
  rw [evalGate_eq, hop, GateOp.evalCount, decide_eq_true_iff]

theorem evalGate_threshold (C : RelCircuit L n) (A : L.Structure (Fin n)) {g : Fin C.size}
    {t : ℕ} (hop : C.op g = .threshold t) :
    C.evalGate A g = true ↔ t ≤ C.trueChildrenCount A g := by
  rw [evalGate_eq, hop, GateOp.evalCount, decide_eq_true_iff]

/-! ### Circuit automorphisms and Anderson–Dawar symmetry -/

/-- A gate permutation `φ` is a circuit automorphism of `C` extending vertex permutation `π`
if it commutes with gate operations and child sets and fixes the output gate `C.out`
(after [AndersonDawar2017]). -/
def IsAut (C : RelCircuit L n) (π : Equiv.Perm (Fin n)) (φ : Equiv.Perm (Fin C.size)) : Prop :=
  (∀ g, C.op (φ g) = (C.op g).map π) ∧
    (∀ g, C.children (φ g) = (C.children g).map φ.toEmbedding) ∧
    φ C.out = C.out

/-- Standard Anderson–Dawar symmetry (after [AndersonDawar2017]): every vertex permutation
`π : Equiv.Perm (Fin n)` extends to at least one circuit automorphism of `C`. -/
def IsSymmetric (C : RelCircuit L n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∃ φ : Equiv.Perm (Fin C.size), C.IsAut π φ

theorem isAut_one (C : RelCircuit L n) : C.IsAut 1 1 := by
  refine ⟨fun g => by simp, fun g => ?_, rfl⟩
  ext h
  simp; rfl

theorem IsAut.mul {C : RelCircuit L n} {π₁ π₂ : Equiv.Perm (Fin n)}
    {φ₁ φ₂ : Equiv.Perm (Fin C.size)} (h₁ : C.IsAut π₁ φ₁) (h₂ : C.IsAut π₂ φ₂) :
    C.IsAut (π₁ * π₂) (φ₁ * φ₂) := by
  refine ⟨fun g => ?_, fun g => ?_, ?_⟩
  · change C.op (φ₁ (φ₂ g)) = (C.op g).map (π₁ * π₂)
    rw [h₁.1, h₂.1, GateOp.map_mul]
  · change C.children (φ₁ (φ₂ g)) = (C.children g).map (φ₁ * φ₂).toEmbedding
    rw [h₁.2.1, h₂.2.1]
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨φ₂ h, ⟨h, hh, rfl⟩, rfl⟩
  · change φ₁ (φ₂ C.out) = C.out
    rw [h₂.2.2, h₁.2.2]

theorem IsAut.inv {C : RelCircuit L n} {π : Equiv.Perm (Fin n)} {φ : Equiv.Perm (Fin C.size)}
    (h : C.IsAut π φ) : C.IsAut π⁻¹ φ⁻¹ := by
  refine ⟨fun g => ?_, fun g => ?_, ?_⟩
  · have h1 := h.1 (φ⁻¹ g)
    have h2 : φ (φ⁻¹ g) = g := by rw [Equiv.Perm.inv_def, φ.apply_symm_apply]
    rw [h2] at h1
    have h3 := congrArg (GateOp.map π⁻¹) h1
    simpa [← GateOp.map_mul] using h3.symm
  · have h1 := h.2.1 (φ⁻¹ g)
    have h2 : φ (φ⁻¹ g) = g := by rw [Equiv.Perm.inv_def, φ.apply_symm_apply]
    rw [h2] at h1
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨φ x, ?_, by rw [Equiv.Perm.inv_def, φ.symm_apply_apply]⟩
      rw [h1, Finset.mem_map]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [h1, Finset.mem_map] at hy
      rcases hy with ⟨z, hz, hyz⟩
      have hzx : φ⁻¹ y = z := by
        rw [← hyz, Equiv.coe_toEmbedding, Equiv.Perm.inv_def, φ.symm_apply_apply]
      rwa [hzx]
  · have h1 := congrArg (fun x => φ⁻¹ x) h.2.2
    simpa [Equiv.Perm.inv_def] using h1.symm

theorem IsAut.mem_children_iff {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ : Equiv.Perm (Fin C.size)} (hφ : C.IsAut π φ) (g h : Fin C.size) :
    φ h ∈ C.children (φ g) ↔ h ∈ C.children g := by
  rw [hφ.2.1, Finset.mem_map]
  simp

theorem IsAut.card_children {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ : Equiv.Perm (Fin C.size)} (hφ : C.IsAut π φ) (g : Fin C.size) :
    (C.children (φ g)).card = (C.children g).card := by
  rw [hφ.2.1, Finset.card_map]

/-- Circuit automorphisms preserve intrinsic DAG depth. -/
theorem IsAut.depth_eq {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ : Equiv.Perm (Fin C.size)} (hφ : C.IsAut π φ) (g : Fin C.size) :
    C.depth (φ g) = C.depth g := by
  induction hr : C.rank g using Nat.strong_induction_on generalizing g with
  | ind r ih =>
    rw [C.depth_eq (φ g), C.depth_eq g, hφ.2.1, Finset.sup_map]
    refine Finset.sup_congr rfl fun h hh => ?_
    have hlt : C.rank h < r := hr ▸ C.rank_lt g h hh
    simp only [Equiv.coe_toEmbedding, Function.comp_apply]
    rw [ih (C.rank h) hlt h rfl]

/-- Reindexing `trueChildrenCount` across a circuit automorphism. -/
theorem IsAut.trueChildrenCount_eq {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ : Equiv.Perm (Fin C.size)} (hφ : C.IsAut π φ) (A : L.Structure (Fin n))
    (g : Fin C.size) :
    C.trueChildrenCount A (φ g) =
      ((C.children g).filter fun h => C.evalGate A (φ h) = true).card := by
  unfold trueChildrenCount
  rw [hφ.2.1]
  refine Finset.card_bij (fun h' _ => φ⁻¹ h') ?_ ?_ ?_
  · intro h' hh'
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hh' ⊢
    obtain ⟨⟨h, hh, rfl⟩, htrue⟩ := hh'
    rw [Equiv.Perm.inv_def, φ.symm_apply_apply]
    exact ⟨hh, htrue⟩
  · intro h₁ _ h₂ _ hEq
    exact φ⁻¹.injective hEq
  · intro h hh
    simp only [Finset.mem_filter] at hh
    refine ⟨φ h, ?_, by rw [Equiv.Perm.inv_def, φ.symm_apply_apply]⟩
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨⟨h, hh.1, rfl⟩, hh.2⟩

/-- Equivariance of gate evaluation under a circuit automorphism with respect to Mathlib's
`Equiv.inducedStructure`. -/
theorem IsAut.evalGate_inducedStructure {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ : Equiv.Perm (Fin C.size)} (hφ : C.IsAut π φ) (A : L.Structure (Fin n))
    (g : Fin C.size) :
    C.evalGate (@Equiv.inducedStructure L (Fin n) (Fin n) A π) (φ g) = C.evalGate A g := by
  induction hr : C.rank g using Nat.strong_induction_on generalizing g with
  | ind r ih =>
    have hcount :
        C.trueChildrenCount (@Equiv.inducedStructure L (Fin n) (Fin n) A π) (φ g) =
          C.trueChildrenCount A g := by
      rw [hφ.trueChildrenCount_eq]
      unfold trueChildrenCount
      congr 1
      refine Finset.filter_congr fun h hh => ?_
      have hlt : C.rank h < r := hr ▸ C.rank_lt g h hh
      rw [ih (C.rank h) hlt h rfl]
    rw [C.evalGate_eq (@Equiv.inducedStructure L (Fin n) (Fin n) A π) (φ g),
      C.evalGate_eq A g, hφ.card_children, hcount, hφ.1]
    cases C.op g with
    | const b => rfl
    | eq u v =>
      simp only [GateOp.map, GateOp.evalCount, π.injective.eq_iff]
    | rel R args =>
      simp only [GateOp.map, GateOp.evalCount]
      exact Bool.eq_iff_iff.mpr (by
        rw [@decide_eq_true_iff _ (Classical.propDecidable _),
          @decide_eq_true_iff _ (Classical.propDecidable _)]
        have hcomp : (π.symm : Fin n → Fin n) ∘ (π ∘ args) = args := by
          ext i; simp
        change A.RelMap R (π.symm ∘ (π ∘ args)) ↔ A.RelMap R args
        rw [hcomp])
    | not | and | or | maj | threshold _ => rfl

theorem IsAut.eval_inducedStructure {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ : Equiv.Perm (Fin C.size)} (hφ : C.IsAut π φ) (A : L.Structure (Fin n)) :
    C.eval (@Equiv.inducedStructure L (Fin n) (Fin n) A π) = C.eval A := by
  unfold eval
  conv_lhs => rw [← hφ.2.2]
  exact hφ.evalGate_inducedStructure A C.out

/-- Any circuit automorphism extending the identity permutation preserves every gate's
evaluation. -/
theorem IsAut.evalGate_eq_of_isAut_one {C : RelCircuit L n} {κ : Equiv.Perm (Fin C.size)}
    (hκ : C.IsAut 1 κ) (A : L.Structure (Fin n)) (g : Fin C.size) :
    C.evalGate A (κ g) = C.evalGate A g := by
  have hind : @Equiv.inducedStructure L (Fin n) (Fin n) A (1 : Equiv.Perm (Fin n)) = A := by
    cases A; rfl
  simpa [hind] using hκ.evalGate_inducedStructure A g

/-- Any two circuit automorphisms extending the same vertex permutation evaluate every gate
identically on every input structure. -/
theorem IsAut.evalGate_eq_of_same_perm {C : RelCircuit L n} {π : Equiv.Perm (Fin n)}
    {φ₁ φ₂ : Equiv.Perm (Fin C.size)} (h₁ : C.IsAut π φ₁) (h₂ : C.IsAut π φ₂)
    (A : L.Structure (Fin n)) (g : Fin C.size) :
    C.evalGate A (φ₁ g) = C.evalGate A (φ₂ g) := by
  have hκ : C.IsAut 1 (φ₁ * φ₂⁻¹) := by
    simpa using h₁.mul h₂.inv
  have hact : (φ₁ * φ₂⁻¹) (φ₂ g) = φ₁ g := by
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [← hact]
  exact hκ.evalGate_eq_of_isAut_one A (φ₂ g)

/-- Every symmetric circuit is invariant under vertex permutations of the input structure. -/
theorem eval_inducedStructure_of_isSymmetric {C : RelCircuit L n} (hSym : C.IsSymmetric)
    (A : L.Structure (Fin n)) (π : Equiv.Perm (Fin n)) :
    C.eval (@Equiv.inducedStructure L (Fin n) (Fin n) A π) = C.eval A := by
  obtain ⟨φ, hφ⟩ := hSym π
  exact hφ.eval_inducedStructure A

/-! ### Automorphism group, gate stabilizers, and supports -/

/-- The automorphism group of `C`, as a subgroup of `Equiv.Perm (Fin n) × Equiv.Perm (Fin C.size)`.
-/
def autGroup (C : RelCircuit L n) :
    Subgroup (Equiv.Perm (Fin n) × Equiv.Perm (Fin C.size)) where
  carrier := {p | C.IsAut p.1 p.2}
  one_mem' := C.isAut_one
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := h.inv

/-- The stabilizer projection of a gate `g`: all vertex permutations `π` that extend to some
circuit automorphism fixing `g`. -/
def autGateStabilizer (C : RelCircuit L n) (g : Fin C.size) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | ∃ φ, C.IsAut π φ ∧ φ g = g}
  one_mem' := ⟨1, C.isAut_one, rfl⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨φ₁, h₁, hfix₁⟩ ⟨φ₂, h₂, hfix₂⟩
    refine ⟨φ₁ * φ₂, h₁.mul h₂, ?_⟩
    change φ₁ (φ₂ g) = g
    rw [hfix₂, hfix₁]
  inv_mem' := by
    rintro π ⟨φ, hφ, hfix⟩
    refine ⟨φ⁻¹, hφ.inv, ?_⟩
    have := congrArg (fun x => φ⁻¹ x) hfix
    simpa [Equiv.Perm.inv_def] using this.symm

@[simp] theorem mem_autGateStabilizer_iff (C : RelCircuit L n) (g : Fin C.size)
    (π : Equiv.Perm (Fin n)) :
    π ∈ C.autGateStabilizer g ↔ ∃ φ, C.IsAut π φ ∧ φ g = g :=
  Iff.rfl

/-- For any symmetric circuit `C`, every gate's stabilizer projection has index at most `C.size`
in `Equiv.Perm (Fin n)`. -/
theorem autGateStabilizer_index_le_size {C : RelCircuit L n} (hSym : C.IsSymmetric)
    (g : Fin C.size) :
    (C.autGateStabilizer g).index ≤ C.size := by
  classical
  let G := C.autGroup
  let Stab : Subgroup G :=
    { carrier := {p | p.val.2 g = g}
      one_mem' := rfl
      mul_mem' := fun {p₁ p₂} h₁ h₂ => by
        change p₁.val.2 (p₂.val.2 g) = g
        rw [show p₂.val.2 g = g from h₂]
        exact h₁
      inv_mem' := fun {p} h => by
        change p.val.2⁻¹ g = g
        have := congrArg (fun x => p.val.2⁻¹ x) (show p.val.2 g = g from h)
        simpa [Equiv.Perm.inv_def] using this.symm }
  let injFin : G ⧸ Stab → Fin C.size :=
    Quotient.lift (fun p => p.val.2 g) fun p₁ p₂ hrel => by
      have hmem : p₁⁻¹ * p₂ ∈ Stab := QuotientGroup.leftRel_apply.mp hrel
      change p₁.val.2⁻¹ (p₂.val.2 g) = g at hmem
      have := congrArg p₁.val.2 hmem
      simpa [Equiv.Perm.inv_def] using this.symm
  have hinj : Function.Injective injFin := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ hEq => ?_) hq
    apply QuotientGroup.eq.mpr
    change p₁.val.2⁻¹ (p₂.val.2 g) = g
    change p₁.val.2 g = p₂.val.2 g at hEq
    rw [← hEq, Equiv.Perm.inv_def, p₁.val.2.symm_apply_apply]
  let surjProj : G ⧸ Stab → Equiv.Perm (Fin n) ⧸ C.autGateStabilizer g :=
    Quotient.lift (fun p => (p.val.1 : Equiv.Perm (Fin n) ⧸ C.autGateStabilizer g))
      fun p₁ p₂ hrel => by
      apply QuotientGroup.eq.mpr
      have hmem : p₁⁻¹ * p₂ ∈ Stab := QuotientGroup.leftRel_apply.mp hrel
      exact ⟨(p₁⁻¹ * p₂).val.2, (p₁⁻¹ * p₂).property, hmem⟩
  have hsurj : Function.Surjective surjProj := by
    intro q
    refine Quotient.inductionOn q fun π => ?_
    obtain ⟨φ, hφ⟩ := hSym π
    exact ⟨(⟨(π, φ), hφ⟩ : G), rfl⟩
  have h1 := Fintype.card_le_of_surjective surjProj hsurj
  have h2 := Fintype.card_le_of_injective injFin hinj
  rw [Fintype.card_fin] at h2
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact h1.trans h2

/-- `S` is a (`Sym`-)support of gate `g` if every permutation fixing `S` pointwise lies in
`C.autGateStabilizer g`. -/
def IsSupport (C : RelCircuit L n) (g : Fin C.size) (S : Finset (Fin n)) : Prop :=
  fixingSubgroup (Equiv.Perm (Fin n)) (S : Set (Fin n)) ≤ C.autGateStabilizer g

/-- `S` is an `Alt`-support of gate `g` if every even permutation fixing `S` pointwise lies in
`C.autGateStabilizer g`. -/
def IsAltSupport (C : RelCircuit L n) (g : Fin C.size) (S : Finset (Fin n)) : Prop :=
  altFixingSubgroup S ≤ C.autGateStabilizer g

theorem IsSupport.isAltSupport {C : RelCircuit L n} {g : Fin C.size} {S : Finset (Fin n)}
    (h : C.IsSupport g S) : C.IsAltSupport g S :=
  inf_le_left.trans h

theorem IsAltSupport.mono {C : RelCircuit L n} {g : Fin C.size} {S T : Finset (Fin n)}
    (h : C.IsAltSupport g S) (hST : S ⊆ T) : C.IsAltSupport g T :=
  (altFixingSubgroup_anti hST).trans h

theorem isAltSupport_out_empty {C : RelCircuit L n} (hSym : C.IsSymmetric) :
    C.IsAltSupport C.out ∅ := by
  intro π _
  obtain ⟨φ, hφ⟩ := hSym π
  exact ⟨φ, hφ, hφ.2.2⟩

theorem IsAltSupport.of_isAut {C : RelCircuit L n} {g : Fin C.size} {S : Finset (Fin n)}
    (h : C.IsAltSupport g S) {π : Equiv.Perm (Fin n)} {φ : Equiv.Perm (Fin C.size)}
    (hφ : C.IsAut π φ) :
    C.IsAltSupport (φ g) (S.map π.toEmbedding) := by
  intro γ hγ
  rw [mem_altFixingSubgroup_map_iff] at hγ
  obtain ⟨ψ, hψ, hψ_fix⟩ := h hγ
  refine ⟨φ * ψ * φ⁻¹, ?_, ?_⟩
  · have hmul := (hφ.mul hψ).mul hφ.inv
    have hperm : π * (π⁻¹ * γ * π) * π⁻¹ = γ := by group
    rwa [hperm] at hmul
  · change φ (ψ (φ⁻¹ (φ g))) = φ g
    rw [Equiv.Perm.inv_def, φ.symm_apply_apply, hψ_fix]

/-- Helper: given `S.card + 3 ≤ n` and `x ∉ S`, there is a 3-cycle in `altFixingSubgroup S`
that moves `x`. -/
private theorem exists_threeCycle_mem_altFixingSubgroup {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ S) (hn : S.card + 3 ≤ n) :
    ∃ π ∈ altFixingSubgroup S, π x ≠ x := by
  have hcard : 3 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard2 : 2 ≤ ((Finset.univ \ S).erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ \ S).erase x).card)
  rw [Finset.mem_erase, Finset.mem_sdiff] at hy hz
  let π : Equiv.Perm (Fin n) := Equiv.swap x y * Equiv.swap x z
  refine ⟨π, ?_, ?_⟩
  · rw [mem_altFixingSubgroup_iff]
    refine ⟨fun w hw => ?_, ?_⟩
    · have hwx : w ≠ x := fun h => hx (h ▸ hw)
      have hwy : w ≠ y := fun h => hy.2.2 (h ▸ hw)
      have hwz : w ≠ z := fun h => hz.2.2 (h ▸ hw)
      simp [π, Equiv.swap_apply_of_ne_of_ne, hwx, hwy, hwz]
    · simp [π, Equiv.Perm.sign_swap hy.1.symm, Equiv.Perm.sign_swap hz.1.symm]
  · simp [π, Equiv.swap_apply_of_ne_of_ne hz.1 hyz.symm, hz.1]

private theorem gateOp_rel_args_eq {l : ℕ} {R : L.Relations l} {a b : Fin l → Fin n}
    (h : GateOp.rel R a = GateOp.rel R b) : a = b := by
  injection h

/-- For any relational input gate `rel R args`, every argument coordinate belongs to every
`Alt`-support `S` with `S.card + 3 ≤ n`. -/
theorem mem_altSupport_of_op_rel {C : RelCircuit L n} {g : Fin C.size} {S : Finset (Fin n)}
    (hS : C.IsAltSupport g S) (hn : S.card + 3 ≤ n)
    {l : ℕ} {R : L.Relations l} {args : Fin l → Fin n} (hop : C.op g = .rel R args)
    (i : Fin l) : args i ∈ S := by
  by_contra hnot
  obtain ⟨π, hπ, hmove⟩ := exists_threeCycle_mem_altFixingSubgroup hnot hn
  obtain ⟨φ, hφ, hfix⟩ := hS hπ
  have hop' : C.op (φ g) = C.op g := congrArg C.op hfix
  rw [hφ.1, hop, GateOp.map] at hop'
  have hargs : π ∘ args = args := gateOp_rel_args_eq hop'
  exact hmove (congrFun hargs i)

/-- For any equality gate `eq u v`, both `u` and `v` belong to every `Alt`-support `S` with
`S.card + 3 ≤ n`. -/
theorem mem_altSupport_of_op_eq {C : RelCircuit L n} {g : Fin C.size} {S : Finset (Fin n)}
    (hS : C.IsAltSupport g S) (hn : S.card + 3 ≤ n)
    {u v : Fin n} (hop : C.op g = .eq u v) : u ∈ S ∧ v ∈ S := by
  constructor
  · by_contra hnot
    obtain ⟨π, hπ, hmove⟩ := exists_threeCycle_mem_altFixingSubgroup hnot hn
    obtain ⟨φ, hφ, hfix⟩ := hS hπ
    have hop' : C.op (φ g) = C.op g := congrArg C.op hfix
    rw [hφ.1, hop, GateOp.map] at hop'
    injection hop' with hu _
    exact hmove hu
  · by_contra hnot
    obtain ⟨π, hπ, hmove⟩ := exists_threeCycle_mem_altFixingSubgroup hnot hn
    obtain ⟨φ, hφ, hfix⟩ := hS hπ
    have hop' : C.op (φ g) = C.op g := congrArg C.op hfix
    rw [hφ.1, hop, GateOp.map] at hop'
    injection hop' with _ hv
    exact hmove hv

/-! ### Explicit homomorphic circuit symmetries -/

/-- An explicit homomorphic (rigid) symmetry of a relational threshold circuit `C`: a group
homomorphism from `Equiv.Perm (Fin n)` into permutations of the gates of `C` commuting with gate
operations and child sets, and fixing the output gate.

Every `σ : C.Symmetry` witnesses `C.IsSymmetric` (`Symmetry.isSymmetric`), whereas the converse
does not hold in general (some symmetric circuits have no homomorphic splitting). -/
structure Symmetry (C : RelCircuit L n) where
  /-- Action of vertex permutations on gates. -/
  act : Equiv.Perm (Fin n) →* Equiv.Perm (Fin C.size)
  /-- Gate operations transform equivariantly. -/
  map_op : ∀ π g, C.op (act π g) = (C.op g).map π
  /-- Child sets transform equivariantly. -/
  map_children : ∀ π g, C.children (act π g) = (C.children g).map (act π).toEmbedding
  /-- The output gate is fixed by every vertex permutation. -/
  map_out : ∀ π, act π C.out = C.out

namespace Symmetry

variable {C : RelCircuit L n} (σ : C.Symmetry)

theorem isAut (π : Equiv.Perm (Fin n)) : C.IsAut π (σ.act π) :=
  ⟨σ.map_op π, σ.map_children π, σ.map_out π⟩

theorem isSymmetric (σ : C.Symmetry) : C.IsSymmetric :=
  fun π => ⟨σ.act π, σ.isAut π⟩

end Symmetry

end RelCircuit

end Cslib.Circuits.Boolean.SymmetricCircuit
