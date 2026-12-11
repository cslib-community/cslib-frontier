/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical

/-!
# Circuits on parts of a larger register

A circuit on `m` qubits runs on the qubits `e : Fin m ↪ Fin N` of a larger register
(`Cslib.Quantum.Circuit.mapWires`). Its entries are those of the small circuit on the qubits `e`,
provided the basis strings agree off `e` (`Cslib.Quantum.Circuit.matrix_mapWires`). Copies of one
circuit on pairwise disjoint sets of qubits act independently: an entry of the whole is the product
of the entries of the copies (`Cslib.Quantum.Circuit.matrix_flatMap_mapWires`). This is the tensor
product structure behind running independent copies of a quantum computation in parallel.

For gate codes, relabelling every qubit number (`Cslib.Quantum.GateCode.relabel`, and its shift
specialization `Cslib.Quantum.GateCode.shift`) places the circuit along an embedding or on the block
of qubits `o, …, o + m - 1` (`Cslib.Quantum.GateCode.toPlacedGate?_relabel`,
`Cslib.Quantum.Circuit.ofCodes_map_shift`).

## Main definitions

* `Cslib.Quantum.AgreeOff`: two basis strings agree off the range of an embedding.
* `Cslib.Quantum.glue`: a basis string with part of it replaced.
* `Cslib.Quantum.PlacedGate.mapWires`, `Cslib.Quantum.Circuit.mapWires`: running on a part of a
  larger register.
* `Cslib.Quantum.GateCode.relabel`, `Cslib.Quantum.GateCode.shift`, `Cslib.Quantum.blockEmb`,
  `Cslib.Quantum.wire1`, `Cslib.Quantum.wire2`:
  relabelled and shifted gate codes, blocks of qubits, and one- and two-qubit wire embeddings.

## Main results

* `Cslib.Quantum.sum_agreeOff`: summing over the basis strings that agree with `x` off `e`.
* `Cslib.Quantum.Circuit.matrix_mapWires`: the entries of a circuit on part of a register.
* `Cslib.Quantum.Circuit.matrix_flatMap_mapWires`: copies on disjoint parts act independently.
* `Cslib.Quantum.PlacedGate.matrix_comm_of_disjoint`,
  `Cslib.Quantum.Circuit.matrix_comm_of_disjoint`: placed gates and circuits on disjoint wires
  commute.
* `Cslib.Quantum.GateCode.toPlacedGate?_relabel`, `Cslib.Quantum.Circuit.ofCodes_map_shift`:
  relabelled and shifted gate codes denote circuits mapped along an embedding or on a block.
* `Cslib.Quantum.GateCode.WellFormed.shift`: shifted gate codes are well formed on a larger
  register.
-/

@[expose] public section

namespace Cslib.Quantum

open Finset

variable {ι : Type*} {m N : ℕ}

/-! ### Agreeing off part of a register -/


/-- The basis strings `y` and `x` **agree off** the qubits `e`. -/
def AgreeOff (e : ι ↪ Fin N) (y x : Fin N → Bool) : Prop :=
  ∀ j, (∀ i, e i ≠ j) → y j = x j

instance [Fintype ι] (e : ι ↪ Fin N) (y x : Fin N → Bool) : Decidable (AgreeOff e y x) := by
  unfold AgreeOff; infer_instance

theorem AgreeOff.refl (e : ι ↪ Fin N) (x : Fin N → Bool) : AgreeOff e x x := fun _ _ => rfl

theorem AgreeOff.symm {e : ι ↪ Fin N} {y x : Fin N → Bool} (h : AgreeOff e y x) :
    AgreeOff e x y := fun j hj => (h j hj).symm

theorem AgreeOff.trans {e : ι ↪ Fin N} {z y x : Fin N → Bool} (h₁ : AgreeOff e z y)
    (h₂ : AgreeOff e y x) : AgreeOff e z x := fun j hj => (h₁ j hj).trans (h₂ j hj)

section Glue

variable [Fintype ι]

/-- The basis string `x` with the bits `z` on the qubits `e`. -/
noncomputable def glue (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) : Fin N → Bool :=
  fun j => if h : ∃ i, e i = j then z h.choose else x j

@[simp] theorem glue_apply_emb (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) (i : ι) :
    glue e z x (e i) = z i := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  rw [glue, dite_eq_left h, e.injective h.choose_spec]

theorem glue_of_not (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) {j : Fin N}
    (hj : ∀ i, e i ≠ j) : glue e z x j = x j := by
  rw [glue, dite_eq_right (by simpa using hj)]

@[simp] theorem glue_comp (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) :
    glue e z x ∘ e = z :=
  funext fun i => glue_apply_emb e z x i

theorem agreeOff_glue (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) :
    AgreeOff e (glue e z x) x := fun _ hj => glue_of_not e z x hj

theorem glue_comp_of_agreeOff {e : ι ↪ Fin N} {y x : Fin N → Bool} (h : AgreeOff e y x) :
    glue e (y ∘ e) x = y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨_, rfl⟩ := hj
    simp
  · rw [glue_of_not e _ x (forall_not_of_not_exists hj), h j (forall_not_of_not_exists hj)]

@[simp] theorem glue_glue (e : ι ↪ Fin N) (v₁ v₂ : ι → Bool) (x : Fin N → Bool) :
    glue e v₁ (glue e v₂ x) = glue e v₁ x := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨_, rfl⟩ := hj
    simp
  · rw [glue_of_not e _ _ (forall_not_of_not_exists hj),
      glue_of_not e _ _ (forall_not_of_not_exists hj),
      glue_of_not e _ _ (forall_not_of_not_exists hj)]

@[simp] theorem glue_self (e : ι ↪ Fin N) (x : Fin N → Bool) :
    glue e (x ∘ e) x = x :=
  glue_comp_of_agreeOff (.refl e x)

theorem glue_update_of_not (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) {q : Fin N}
    (hq : ∀ i, e i ≠ q) (b : Bool) :
    Function.update (glue e z x) q b = glue e z (Function.update x q b) := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [Function.update_of_ne (hq i), glue_apply_emb, glue_apply_emb]
  · have hnot := forall_not_of_not_exists hj
    rw [glue_of_not e _ _ hnot]
    by_cases hq' : j = q
    · subst hq'
      simp
    · rw [Function.update_of_ne hq', Function.update_of_ne hq', glue_of_not e _ _ hnot]

/-- **Summing over the basis strings that agree with `x` off `e`** is summing over their bits on
`e`. -/
theorem sum_agreeOff [DecidableEq ι] {R : Type*} [AddCommMonoid R] (e : ι ↪ Fin N)
    (x : Fin N → Bool) (H : (Fin N → Bool) → R) :
    ∑ y, (if AgreeOff e y x then H y else 0) = ∑ z : ι → Bool, H (glue e z x) := by
  rw [← sum_filter]
  refine sum_nbij' (· ∘ e) (glue e · x) (fun _ _ => mem_univ _)
    (fun z _ => mem_filter.mpr ⟨mem_univ _, agreeOff_glue e z x⟩)
    (fun y hy => glue_comp_of_agreeOff (mem_filter.mp hy).2) (fun z _ => glue_comp e z x)
    (fun y hy => by rw [glue_comp_of_agreeOff (mem_filter.mp hy).2])

/-- Summing a function of the bits on `e` over the basis strings that agree with `x` off `e`. -/
theorem sum_agreeOff_comp [DecidableEq ι] {R : Type*} [AddCommMonoid R]
    (e : ι ↪ Fin N) (x : Fin N → Bool) (F : (ι → Bool) → R) :
    ∑ y, (if AgreeOff e y x then F (y ∘ e) else 0) = ∑ z, F z := by
  rw [sum_agreeOff e x fun y => F (y ∘ e)]
  simp

end Glue

/-! ### Circuits on part of a register -/

/-- The placed gate `g` on the qubits `e` of a larger register. -/
def PlacedGate.mapWires (e : Fin m ↪ Fin N) (g : PlacedGate m) : PlacedGate N :=
  ⟨g.arity, g.gate, g.wires.trans e⟩

/-- **The entries of a gate on part of a register** are those of the gate on the qubits `e`, when
the basis strings agree off `e`. -/
theorem PlacedGate.matrix_mapWires (e : Fin m ↪ Fin N) (g : PlacedGate m) (y x : Fin N → Bool) :
    ((g.mapWires e).matrix : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (g.matrix : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  rw [matrix_apply, matrix_apply]
  have hiff : (∀ j, (¬∃ i, (g.mapWires e).wires i = j) → y j = x j) ↔
      AgreeOff e y x ∧ ∀ j, (¬∃ i, g.wires i = j) → (y ∘ e) j = (x ∘ e) j :=
    ⟨fun h => ⟨fun j hj => h j fun ⟨_, hi⟩ => hj _ hi,
      fun j hj => h (e j) fun ⟨i, hi⟩ => hj ⟨i, e.injective hi⟩⟩,
      fun ⟨h₁, h₂⟩ j hj => by
        by_cases hj' : ∃ j', e j' = j
        · obtain ⟨j', rfl⟩ := hj'
          exact h₂ j' fun ⟨i, hi⟩ => hj ⟨i, congrArg e hi⟩
        · exact h₁ j (forall_not_of_not_exists hj')⟩
  rw [if_congr hiff rfl rfl, ite_and]
  rfl

/-- A circuit maps the basis state `|x⟩` to its column `x`. -/
theorem Circuit.eval_ket_apply (C : Circuit m) (x y : Fin m → Bool) :
    (Circuit.eval C (ket x)).ofLp y = (Circuit.matrix C : Matrix _ _ ℂ) y x := by
  simp [Circuit.eval, Matrix.mulVec, dotProduct]

/-- A circuit on `m` qubits with a list of gate codes; the codes of a concatenation of lists. -/
theorem Circuit.ofCodes_flatMap {β : Type*} (l : List β) (f : β → List GateCode) :
    Circuit.ofCodes m (l.flatMap f) = l.flatMap fun b => Circuit.ofCodes m (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.flatMap_cons, Circuit.ofCodes_append, ih]

/-- The circuit `C` on the qubits `e` of a larger register. -/
def Circuit.mapWires (e : Fin m ↪ Fin N) (C : Circuit m) : Circuit N :=
  C.map (PlacedGate.mapWires e)

@[simp] theorem Circuit.mapWires_nil (e : Fin m ↪ Fin N) : Circuit.mapWires e [] = [] := rfl

@[simp] theorem Circuit.mapWires_cons (e : Fin m ↪ Fin N) (g : PlacedGate m) (C : Circuit m) :
    Circuit.mapWires e (g :: C) = g.mapWires e :: Circuit.mapWires e C := rfl

/-- **The entries of a circuit on part of a register** are those of the circuit on the qubits `e`,
when the basis strings agree off `e`. -/
theorem Circuit.matrix_mapWires (e : Fin m ↪ Fin N) (C : Circuit m) (y x : Fin N → Bool) :
    (Circuit.matrix (Circuit.mapWires e C) : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  induction C generalizing y x with
  | nil =>
    simp only [mapWires_nil, matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · simp [hyx, AgreeOff.refl]
    · rw [ite_eq_right hyx]
      split_ifs with h h' <;> first | rfl |
        exact absurd ((glue_comp_of_agreeOff h).symm.trans
          (h' ▸ glue_comp_of_agreeOff (.refl e x))) hyx
  | cons g C ih =>
    simp only [mapWires_cons, matrix_cons, Submonoid.coe_mul, Matrix.mul_apply, ih,
      PlacedGate.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with hyx
    · have hiff (z : Fin N → Bool) : AgreeOff e y z ↔ AgreeOff e z x :=
        ⟨fun h => h.symm.trans hyx, fun h => hyx.trans h.symm⟩
      simp only [hiff, ← ite_and, and_self]
      exact sum_agreeOff_comp e x fun w =>
        (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) w * (g.matrix : Matrix _ _ ℂ) w (x ∘ e)
    · refine sum_eq_zero fun z _ => ?_
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₂.trans h₁) hyx

/-- **Copies of a circuit on disjoint parts of a register act independently**: an entry of the
whole is the product of the entries of the copies, when the basis strings agree off all parts. -/
theorem Circuit.matrix_flatMap_mapWires (C : Circuit m) (L : List (Fin m ↪ Fin N))
    (hL : L.Pairwise fun e e' => ∀ i i', e i ≠ e' i') (y x : Fin N → Bool) :
    (Circuit.matrix (L.flatMap (Circuit.mapWires · C)) : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ e ∈ L, ∀ i, e i ≠ j) → y j = x j then
        (L.map fun e : Fin m ↪ Fin N => (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ ⇑e) (x ∘ ⇑e)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp [OneMemClass.coe_one, Matrix.one_apply, funext_iff]
  | cons e L ih =>
    obtain ⟨he, hL⟩ := List.pairwise_cons.mp hL
    rw [List.flatMap_cons, matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hL, matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    -- the only intermediate basis string is `y` on `e` and `x` elsewhere
    let z₀ (j : Fin N) : Bool := if ∃ i, e i = j then y j else x j
    have hdisj (e' : Fin m ↪ Fin N) (he' : e' ∈ L) (i i' : Fin m) : e' i ≠ e i' :=
      fun h => he e' he' i' i h.symm
    rw [sum_eq_single z₀]
    · have hz₀e : z₀ ∘ e = y ∘ e := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hz₀x : AgreeOff e z₀ x := fun j hj => ite_eq_right (by simpa using hj)
      have hcond : (∀ j, (∀ e' ∈ L, ∀ i, e' i ≠ j) → y j = z₀ j) ↔
          ∀ j, (∀ e' ∈ e :: L, ∀ i, e' i ≠ j) → y j = x j :=
        ⟨fun h j hj => (h j fun e' he' => hj e' (List.mem_cons_of_mem _ he')).trans
            (ite_eq_right fun ⟨i, hi⟩ => hj e List.mem_cons_self i hi),
          fun h j hj => by
            by_cases hj' : ∃ i, e i = j
            · exact (ite_eq_left hj').symm
            · exact (h j (List.forall_mem_cons.mpr ⟨forall_not_of_not_exists hj', hj⟩)).trans
                (ite_eq_right hj').symm⟩
      simp only [hz₀x, true_and, hcond, hz₀e, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀L (e' : Fin m ↪ Fin N) (he' : e' ∈ L) : z₀ ∘ e' = x ∘ e' :=
          funext fun i => ite_eq_right fun ⟨i', hi'⟩ => hdisj e' he' i i' hi'.symm
        rw [List.map_congr_left fun e' he' => by rw [hz₀L e' he'], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz (funext fun j => ?_)
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h₂ (e i) fun e' he' i' => hdisj e' he' i' i).symm.trans (ite_eq_left ⟨i, rfl⟩).symm
      · exact (h₁ j (forall_not_of_not_exists hj)).trans (ite_eq_right hj).symm
    · exact fun h => absurd (mem_univ _) h

/-! ### Disjoint-wire commutation -/

/-- Product entry formula for two placed gates acting on disjoint wire sets. -/
theorem PlacedGate.matrix_mul_apply_of_disjoint {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) (y x : Fin N → Bool) :
    ((g₁.matrix * g₂.matrix : Matrix.unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [PlacedGate.matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  split_ifs with hP
  · let z₀ : Fin N → Bool := glue g₁.wires (x ∘ g₁.wires) y
    rw [Finset.sum_eq_single z₀]
    · have hz1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := fun j hj =>
        (glue_of_not g₁.wires _ y (forall_not_of_not_exists hj)).symm
      have hz2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j := fun j hj => by
        by_cases h1 : ∃ i, g₁.wires i = j
        · obtain ⟨i, rfl⟩ := h1
          exact glue_apply_emb g₁.wires (x ∘ g₁.wires) y i
        · exact (glue_of_not g₁.wires _ y (forall_not_of_not_exists h1)).trans (hP j h1 hj)
      have hzw1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := glue_comp g₁.wires _ y
      have hzw2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := funext fun j =>
        glue_of_not g₁.wires _ y fun i => hdisj i j
      rw [ite_eq_left ⟨hz2, hz1⟩, hzw1, hzw2]
    · intro z _ hz
      refine ite_eq_right fun ⟨h2, h1⟩ => hz (funext fun j => ?_)
      by_cases hj1 : ∃ i, g₁.wires i = j
      · obtain ⟨i, rfl⟩ := hj1
        dsimp only [z₀]
        rw [glue_apply_emb]
        exact h2 _ fun ⟨k, hk⟩ => hdisj i k hk.symm
      · dsimp only [z₀]
        rw [glue_of_not g₁.wires _ y (forall_not_of_not_exists hj1)]
        exact (h1 j hj1).symm
    · exact fun h => absurd (Finset.mem_univ z₀) h
  · refine Finset.sum_eq_zero fun z _ => ite_eq_right fun ⟨h2, h1⟩ =>
      hP fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2)

/-- Two placed gates on disjoint wires have commuting unitary matrices. -/
theorem PlacedGate.matrix_comm_of_disjoint {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_mul_apply_of_disjoint hdisj,
    PlacedGate.matrix_mul_apply_of_disjoint (fun i j => (hdisj j i).symm)]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- A circuit and a placed gate acting on disjoint wire sets have commuting unitary matrices. -/
theorem Circuit.matrix_comm_gate_of_disjoint {C : Circuit N} {g : PlacedGate N}
    (hdisj : ∀ g₁ ∈ C, ∀ i j, g₁.wires i ≠ g.wires j) :
    Circuit.matrix C * g.matrix = g.matrix * Circuit.matrix C := by
  induction C with
  | nil => simp
  | cons g₁ C ih =>
    rw [Circuit.matrix_cons, mul_assoc,
      PlacedGate.matrix_comm_of_disjoint (hdisj g₁ List.mem_cons_self),
      ← mul_assoc, ih fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'), mul_assoc]

/-- Two circuits whose gates act on pairwise disjoint wires have commuting unitary matrices. -/
theorem Circuit.matrix_comm_of_disjoint {C₁ C₂ : Circuit N}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₂ with
  | nil => simp
  | cons g₂ C₂ ih =>
    rw [Circuit.matrix_cons, ← mul_assoc,
      ih fun g₁ hg₁ g' hg' => hdisj g₁ hg₁ g' (List.mem_cons_of_mem _ hg'),
      mul_assoc,
      Circuit.matrix_comm_gate_of_disjoint fun g₁ hg₁ => hdisj g₁ hg₁ g₂ List.mem_cons_self,
      ← mul_assoc]

/-! ### Relabelled and shifted gate codes -/

/-- The gate code with every qubit number relabelled by `ρ`. -/
def GateCode.relabel (ρ : ℕ → ℕ) : GateCode → GateCode
  | (h, t, cs) => (h, ρ t, cs.map ρ)

/-- The gate code `g` with every qubit number increased by `o`. -/
def GateCode.shift (o : ℕ) (g : GateCode) : GateCode := g.relabel (· + o)

@[simp] theorem GateCode.shift_zero (g : GateCode) : g.shift 0 = g := by
  rcases g with ⟨h, t, cs⟩
  simp [GateCode.shift, GateCode.relabel]

/-- The block of qubits `o, …, o + m - 1` of an `N`-qubit register. -/
def blockEmb (o : ℕ) (h : o + m ≤ N) : Fin m ↪ Fin N :=
  ⟨fun i => ⟨i + o, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩

@[simp] theorem blockEmb_apply_val (o : ℕ) (h : o + m ≤ N) (i : Fin m) :
    (blockEmb o h i : ℕ) = i + o := rfl

/-- Single-qubit wire embedding selecting qubit `a` inside an `n`-qubit register. -/
def wire1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wire1_apply {n : ℕ} (a : Fin n) (i : Fin 1) : wire1 a i = a := rfl

/-- Two-qubit wire embedding selecting distinct qubits `a` and `b` inside an `n`-qubit register. -/
def wire2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, fun i j h => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · simp only [hi, hj, ↓reduceIte] at h
      exact absurd h hab
    · simp only [hi, hj, ↓reduceIte] at h
      exact absurd h.symm hab
    · exact Fin.ext (by omega)⟩

@[simp] theorem wire2_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 0 = a := rfl

@[simp] theorem wire2_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 1 = b := rfl

/-- The bits of `glue (blockEmb o h) r X`: those of `r` on the block `o, …, o + m - 1` and those
of `X` elsewhere. -/
theorem glue_blockEmb_apply {o : ℕ} (h : o + m ≤ N) (r : Fin m → Bool) (X : Fin N → Bool)
    (i : Fin N) :
    glue (blockEmb o h) r X i =
      if h' : o ≤ i ∧ (i : ℕ) < o + m then r ⟨i - o, by omega⟩ else X i := by
  split_ifs with h'
  · have : i = blockEmb o h ⟨i - o, by omega⟩ := Fin.ext (Nat.sub_add_cancel h'.1).symm
    conv_lhs => rw [this]
    rw [glue_apply_emb]
  · refine glue_of_not _ _ _ fun j hj => h' ?_
    rw [← hj, blockEmb_apply_val]
    omega

/-- **A relabelled well-formed gate code denotes the gate mapped along the embedding** with which
`ρ` agrees on the source register. -/
theorem GateCode.toPlacedGate?_relabel (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : GateCode} (hg : WellFormed m g) :
    toPlacedGate? N (g.relabel ρ) = (toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  have hlt {i : ℕ} (hi : i < m) : ρ i < N := by rw [hρ ⟨i, hi⟩]; exact (e ⟨i, hi⟩).isLt
  have hinj {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) : ρ i ≠ ρ j := by
    rw [hρ ⟨i, hi⟩, hρ ⟨j, hj⟩, Ne, Fin.val_inj, e.injective.eq_iff, Fin.mk.injEq]; exact hij
  have key {k : ℕ} (U : Gate k) (A : Fin k ↪ Fin m) (A' : Fin k ↪ Fin N)
      (hA : ∀ i, (A' i : ℕ) = ρ (A i)) :
      (⟨k, U, A'⟩ : PlacedGate N) = PlacedGate.mapWires e ⟨k, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => Fin.ext ((hA i).trans (hρ (A i)))
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < m := hg.1
    simp only [relabel, toPlacedGate?, ht, hlt ht, ↓reduceDIte, List.map_nil, Option.map_some,
      Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; rfl
  | (true, _, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < m := hg.2.2 t (List.mem_cons_self ..)
    simp only [relabel, toPlacedGate?, ht, hlt ht, ↓reduceDIte, List.map_nil, Option.map_some,
      Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; rfl
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hw⟩ := hg
    have ht : t < m := hw t (by simp)
    have hc : c < m := hw c (by simp)
    have hct : c ≠ t := by simp at hnd; omega
    simp only [relabel, toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left (show c < m ∧ t < m ∧ c ≠ t from ⟨hc, ht, hct⟩),
      dite_eq_left (show ρ c < N ∧ ρ t < N ∧ ρ c ≠ ρ t from ⟨hlt hc, hlt ht, hinj hc ht hct⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i <;> rfl
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hw⟩ := hg
    have ht : t < m := hw t (by simp)
    have hc₁ : c₁ < m := hw c₁ (by simp)
    have hc₂ : c₂ < m := hw c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true] at hnd
    simp only [relabel, toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left (show c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t by omega),
      dite_eq_left (show ρ c₁ < N ∧ ρ c₂ < N ∧ ρ t < N ∧ ρ c₁ ≠ ρ c₂ ∧ ρ c₁ ≠ ρ t ∧
        ρ c₂ ≠ ρ t from ⟨hlt hc₁, hlt hc₂, hlt ht, hinj hc₁ hc₂ (by omega),
          hinj hc₁ ht (by omega), hinj hc₂ ht (by omega)⟩), Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i <;> rfl
  | (false, _, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

/-- **A shifted well-formed gate code denotes the gate on the shifted block.** -/
theorem GateCode.toPlacedGate?_shift {o : ℕ} (h : o + m ≤ N) {g : GateCode}
    (hg : WellFormed m g) :
    toPlacedGate? N (g.shift o) = (toPlacedGate? m g).map (PlacedGate.mapWires (blockEmb o h)) :=
  toPlacedGate?_relabel (blockEmb o h) (· + o) (fun _ => rfl) hg

/-- Relabelling a well-formed gate code by a function that maps its wires injectively into
`0, …, N - 1` produces a well-formed gate code on `N` qubits. -/
theorem GateCode.WellFormed.relabel {ρ : ℕ → ℕ} {g : GateCode} (hg : WellFormed m g)
    (hρ_lt : ∀ q ∈ g.wires, ρ q < N)
    (hρ_inj : ∀ q₁ ∈ g.wires, ∀ q₂ ∈ g.wires, ρ q₁ = ρ q₂ → q₁ = q₂) :
    WellFormed N (g.relabel ρ) := by
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨hlen, hnd, _⟩ := hg
    refine ⟨by simpa [GateCode.relabel] using hlen,
      by simpa [GateCode.relabel, GateCode.wires, List.map_cons] using hnd.map_on hρ_inj, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨q, hq, rfl⟩
    · exact hρ_lt t List.mem_cons_self
    · exact hρ_lt q (List.mem_cons_of_mem _ hq)
  · obtain ⟨_, rfl⟩ := hg
    exact ⟨hρ_lt t List.mem_cons_self, rfl⟩

/-- A well-formed gate code, shifted by `o`, is well formed on a register of at least `o + m`
qubits. -/
theorem GateCode.WellFormed.shift {o : ℕ} (h : o + m ≤ N) {g : GateCode} (hg : WellFormed m g) :
    WellFormed N (g.shift o) :=
  hg.relabel (fun _ hq => by have := hg.lt_of_mem_wires hq; omega)
    (fun _ _ _ _ hab => Nat.add_right_cancel hab)

/-- **Shifted gate codes denote the circuit on a block**: shifting a well-formed circuit's qubit
numbers by `o` runs it on the qubits `o, …, o + m - 1`. -/
theorem Circuit.ofCodes_map_shift {o : ℕ} (h : o + m ≤ N) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed m g) :
    Circuit.ofCodes N (gs.map (GateCode.shift o)) =
      (Circuit.ofCodes m gs).mapWires (blockEmb o h) := by
  simp only [ofCodes, mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr rfl fun g hg => GateCode.toPlacedGate?_shift h (hgs g hg)

/-- Classical action of a shifted classical gate list `gs.map (shift o)` on a larger register. -/
theorem GateCode.readBit_classicalRun_map_shift {o : ℕ} (ho : o + m ≤ N) {gs : List GateCode}
    (hgs : IsClassical m gs) (X : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun (gs.map (shift o)) X) p =
      if o ≤ p ∧ p < o + m then readBit (classicalRun gs (X ∘ blockEmb o ho)) (p - o)
      else readBit X p := by
  induction gs generalizing X with
  | nil =>
    simp only [List.map_nil, classicalRun_nil]
    split_ifs with hp
    · rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), Function.comp_apply]
      congr 1
      exact Fin.ext (by rw [blockEmb_apply_val]; simp only; omega)
    · rfl
  | cons g gs ih =>
    obtain ⟨⟨hg_cl, hg_wf⟩, hrest⟩ := IsClassical.cons.mp hgs
    have hgw : target g < m ∧ ∀ c ∈ controls g, c < m := by
      rcases g with ⟨_ | _, t, cs⟩
      · exact ⟨hg_wf.2.2 t List.mem_cons_self, fun c hc => hg_wf.2.2 c (List.mem_cons_of_mem _ hc)⟩
      · exact Bool.noConfusion hg_cl
    have hread_emb {i : ℕ} (hi : i < m) : readBit X (i + o) = readBit (X ∘ blockEmb o ho) i := by
      rw [readBit_of_lt _ hi, Function.comp_apply, readBit_of_lt _ (by omega)]
      rfl
    have ht_shift : target (shift o g) = target g + o := by rcases g with ⟨_, _, _⟩; rfl
    have hcs_shift : controls (shift o g) = (controls g).map (· + o) := by
      rcases g with ⟨_, _, _⟩; rfl
    rw [List.map_cons, classicalRun_cons, classicalRun_cons, ih hrest]
    have hstep_emb : classicalStep (shift o g) X ∘ blockEmb o ho =
        classicalStep g (X ∘ blockEmb o ho) := by
      refine funext_readBit fun i => ?_
      by_cases hi : i < m
      · rw [readBit_of_lt _ hi, Function.comp_apply,
          ← readBit_fin (classicalStep (shift o g) X) (blockEmb o ho ⟨i, hi⟩),
          blockEmb_apply_val, readBit_classicalStep, readBit_classicalStep,
          ht_shift, hcs_shift, hread_emb hi]
        have hall : ((controls g).map (· + o)).all (readBit X) =
            (controls g).all (readBit (X ∘ blockEmb o ho)) := by
          rw [List.all_map, Bool.eq_iff_iff]
          simp only [List.all_eq_true, Function.comp_apply]
          exact forall₂_congr fun c hc => by rw [hread_emb (hgw.2 c hc)]
        have hdec : (i + o = target g + o ∧ target g + o < N) ↔
            (i = target g ∧ target g < m) := by omega
        rw [hall, decide_eq_decide.mpr hdec]
      · rw [readBit_of_le _ (not_lt.mp hi), readBit_of_le _ (not_lt.mp hi)]
    split_ifs with hp
    · rw [hstep_emb]
    · rw [readBit_classicalStep, ht_shift,
        decide_eq_false (fun h => hp ⟨by omega, by omega⟩), Bool.false_and, Bool.xor_false]

/-! ### Disjoint-block invariance and deferred-measurement decoherence -/

/-- A placed gate whose wires are disjoint from `e` leaves bits on `e` unchanged and ignores
them. -/
theorem PlacedGate.matrix_glue_of_disjoint (e : Fin m ↪ Fin N) {pg : PlacedGate N}
    (hpg : ∀ j i, pg.wires j ≠ e i) (u : Fin m → Bool) (Z Y : Fin N → Bool) :
    (pg.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) Y (glue e u Z) =
      if Y ∘ e = u then
        (pg.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (glue e (Z ∘ e) Y) Z
      else 0 := by
  rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  have hgl (v : Fin m → Bool) (W : Fin N → Bool) : glue e v W ∘ pg.wires = W ∘ pg.wires :=
    funext fun j => glue_of_not e v W fun i hi => hpg j i hi.symm
  by_cases hYu : Y ∘ e = u
  · rw [ite_eq_left hYu]
    have hcond : (∀ q, (¬∃ j, pg.wires j = q) → Y q = glue e u Z q) ↔
        (∀ q, (¬∃ j, pg.wires j = q) → glue e (Z ∘ e) Y q = Z q) := by
      refine forall_congr' fun q => imp_congr_right fun _ => ?_
      by_cases hqb : ∃ i, e i = q
      · obtain ⟨i, rfl⟩ := hqb
        simp only [glue_apply_emb, Function.comp_apply, ← hYu]
      · have hnot := forall_not_of_not_exists hqb
        rw [glue_of_not e _ _ hnot, glue_of_not e _ _ hnot]
    refine if_congr hcond ?_ rfl
    rw [hgl u Z, hgl (Z ∘ e) Y]
  · rw [ite_eq_right hYu, ite_eq_right]
    intro h
    exact hYu (funext fun i => by
      simpa only [Function.comp_apply, glue_apply_emb] using
        h (e i) fun ⟨j, hj⟩ => hpg j i hj)

/-- A circuit whose gates are disjoint from `e` preserves the bits glued on `e` and acts
independently of them. -/
theorem Circuit.matrix_glue_of_disjoint (e : Fin m ↪ Fin N) {C : Circuit N}
    (hC : ∀ pg ∈ C, ∀ j i, pg.wires j ≠ e i) (u : Fin m → Bool) (Z Y : Fin N → Bool) :
    (Circuit.matrix C : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) Y (glue e u Z) =
      if Y ∘ e = u then
        (Circuit.matrix C : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (glue e (Z ∘ e) Y) Z
      else 0 := by
  induction C generalizing u Z Y with
  | nil =>
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hYu : Y ∘ e = u
    · rw [ite_eq_left hYu]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · subst h
        simp only [glue_glue, glue_self]
      · funext q
        by_cases hqb : ∃ i, e i = q
        · obtain ⟨i, rfl⟩ := hqb
          simpa [glue_apply_emb] using congrFun hYu i
        · have hnot := forall_not_of_not_exists hqb
          have hq := congrFun h q
          rw [glue_of_not e _ _ hnot] at hq ⊢
          exact hq
    · rw [ite_eq_right hYu, ite_eq_right]
      intro h
      exact hYu (by rw [h, glue_comp])
  | cons pg C ih =>
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    have hC' := ih fun g hg => hC g (List.mem_cons_of_mem _ hg)
    have hpg' := PlacedGate.matrix_glue_of_disjoint e (hC pg List.mem_cons_self)
    simp_rw [hpg' u Z, mul_ite, mul_zero, ← Finset.sum_filter]
    have hbij :
        ∑ V ∈ Finset.univ.filter (fun V : Fin N → Bool => V ∘ e = u),
          (Circuit.matrix C : Matrix _ _ ℂ) Y V *
            (pg.matrix : Matrix _ _ ℂ) (glue e (Z ∘ e) V) Z =
        ∑ W ∈ Finset.univ.filter (fun W : Fin N → Bool => W ∘ e = Z ∘ e),
          (if Y ∘ e = u then
            (Circuit.matrix C : Matrix _ _ ℂ) (glue e (Z ∘ e) Y) W * (pg.matrix : Matrix _ _ ℂ) W Z
          else 0) := by
      refine Finset.sum_nbij' (fun V => glue e (Z ∘ e) V) (fun W => glue e u W)
        (fun _ _ => by simp) (fun _ _ => by simp)
        (fun V hV => by rw [glue_glue, ← (Finset.mem_filter.mp hV).2, glue_self])
        (fun W hW => by rw [glue_glue, ← (Finset.mem_filter.mp hW).2, glue_self])
        (fun V hV => ?_)
      have hVu : V = glue e u (glue e (Z ∘ e) V) := by
        rw [glue_glue, ← (Finset.mem_filter.mp hV).2, glue_self]
      conv_lhs => rw [hVu]
      rw [hC' u (glue e (Z ∘ e) V) Y, glue_comp]
      split_ifs <;> simp [glue_glue]
    rw [hbij]
    by_cases hYu : Y ∘ e = u
    · rw [ite_eq_left hYu]
      simp only [hYu, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun W _ => ?_
      by_cases hWZ : W ∘ e = Z ∘ e
      · rw [ite_eq_left hWZ]
      · rw [ite_eq_right hWZ]
        have h0 : (pg.matrix : Matrix _ _ ℂ) W Z = 0 := by
          have := hpg' (Z ∘ e) Z W
          rwa [glue_self, ite_eq_right hWZ] at this
        rw [h0, mul_zero]
    · rw [ite_eq_right hYu]
      simp [hYu]

/-- Invariance of a gate-code circuit `rest` that never touches the block `o .. o + m - 1`. -/
theorem Circuit.eval_ofCodes_glue_of_disjoint {o : ℕ} (ho : o + m ≤ N)
    {rest : List GateCode}
    (hrest_disj : ∀ g ∈ rest,
      (∀ i < m, GateCode.target g ≠ o + i) ∧ ∀ c ∈ GateCode.controls g, ∀ i < m, c ≠ o + i)
    (u : Fin m → Bool) (Z Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N rest) (ket (glue (blockEmb o ho) u Z))).ofLp Y =
      if Y ∘ blockEmb o ho = u then
        (Circuit.eval (Circuit.ofCodes N rest) (ket Z)).ofLp
          (glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y)
      else 0 := by
  rw [Circuit.eval_ket_apply, Circuit.eval_ket_apply]
  refine Circuit.matrix_glue_of_disjoint (blockEmb o ho) (fun pg hpg j i hij => ?_) u Z Y
  obtain ⟨g, hg, hto⟩ := List.mem_filterMap.mp hpg
  have hval : (pg.wires j : ℕ) = o + i.val := by
    simpa [Nat.add_comm] using congrArg Fin.val hij
  have hmem := GateCode.mem_wires_toPlacedGate? hto j
  rcases g with ⟨b, t, cs⟩
  rcases List.mem_cons.mp hmem with h | h
  · exact (hrest_disj _ hg).1 i.val i.isLt (h.symm.trans hval)
  · exact (hrest_disj _ hg).2 _ h i.val i.isLt hval

/-- Fiber-sum Bernoulli mixture identity for a state `Ψ` factoring across a disjoint block
`o .. o + m - 1` (`0 < o`) with unit local state `φ` and branch states `ψT`, `ψF`. -/
theorem measureProb_sum_bernoulli_of_disjoint {o : ℕ} (hm : 0 < m) (ho0 : 0 < o)
    (ho : o + m ≤ N) (X : Fin N → Bool) (φ : Qubits m) (hφ : ‖φ‖ = 1)
    (Ψ ψT ψF : Qubits N)
    (hamp : ∀ Y : Fin N → Bool,
      Ψ.ofLp Y = φ.ofLp (Y ∘ blockEmb o ho) *
        (if (Y ∘ blockEmb o ho) ⟨0, hm⟩ then ψT else ψF).ofLp
          (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y))
    (hzero : ∀ (b : Bool) (W : Fin N → Bool),
      W ∘ blockEmb o ho ≠ X ∘ blockEmb o ho → (if b then ψT else ψF).ofLp W = 0) :
    measureProb Ψ (accepting N) =
      measureProb φ (accepting m) * measureProb ψT (accepting N) +
        (1 - measureProb φ (accepting m)) * measureProb ψF (accepting N) := by
  unfold measureProb
  simp_rw [hamp, norm_mul, mul_pow]
  have h0N : 0 < N := by omega
  have hgl_acc (Y : Fin N → Bool) :
      Y ∈ accepting N ↔ glue (blockEmb o ho) (X ∘ blockEmb o ho) Y ∈ accepting N := by
    rw [mem_accepting h0N, mem_accepting h0N,
      glue_of_not _ _ _ fun i h => by have := congrArg Fin.val h; simp at this; omega]
  have hacc_sum (f : (Fin N → Bool) → ℝ) :
      ∑ Y ∈ accepting N, f Y = ∑ Y : Fin N → Bool, if Y ∈ accepting N then f Y else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext Y
    simp
  rw [hacc_sum, ← Finset.sum_fiberwise Finset.univ (fun Y : Fin N → Bool => Y ∘ blockEmb o ho)]
  have hfiber (u : Fin m → Bool) :
      ∑ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool => Y ∘ blockEmb o ho = u),
        (if Y ∈ accepting N then
          ‖φ.ofLp (Y ∘ blockEmb o ho)‖ ^ 2 *
            ‖(if (Y ∘ blockEmb o ho) ⟨0, hm⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2
        else 0) =
      ‖φ.ofLp u‖ ^ 2 * ∑ W ∈ accepting N, ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp W‖ ^ 2 := by
    have hrew : ∀ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool => Y ∘ blockEmb o ho = u),
        (if Y ∈ accepting N then
          ‖φ.ofLp (Y ∘ blockEmb o ho)‖ ^ 2 *
            ‖(if (Y ∘ blockEmb o ho) ⟨0, hm⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2
        else 0) =
        ‖φ.ofLp u‖ ^ 2 * (if Y ∈ accepting N then
          ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp
            (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2 else 0) := fun Y hY => by
      rw [(Finset.mem_filter.mp hY).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    congr 1
    have hbij :
        ∑ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool => Y ∘ blockEmb o ho = u),
          (if Y ∈ accepting N then
            ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2
          else 0) =
        ∑ W ∈ Finset.univ.filter (fun W : Fin N → Bool => W ∘ blockEmb o ho = X ∘ blockEmb o ho),
          if W ∈ accepting N then ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp W‖ ^ 2 else 0 :=
      Finset.sum_nbij'
        (fun Y => glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)
        (fun W => glue (blockEmb o ho) u W) (fun _ _ => by simp) (fun _ _ => by simp)
        (fun Y hY => by rw [glue_glue, ← (Finset.mem_filter.mp hY).2, glue_self])
        (fun W hW => by rw [glue_glue, ← (Finset.mem_filter.mp hW).2, glue_self])
        (fun Y _ => if_congr (hgl_acc Y) rfl rfl)
    rw [hbij, Finset.sum_filter, hacc_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases hWX : W ∘ blockEmb o ho = X ∘ blockEmb o ho
    · simp [hWX]
    · simp [hWX, hzero (u ⟨0, hm⟩) W hWX]
  rw [Finset.sum_congr rfl fun u _ => hfiber u,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m → Bool => u ⟨0, hm⟩ = true)]
  have hacc_eq : Finset.univ.filter (fun u : Fin m → Bool => u ⟨0, hm⟩ = true) = accepting m := by
    ext u
    simp [mem_accepting hm]
  have hcompl_sum :
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool => ¬u ⟨0, hm⟩ = true), ‖φ.ofLp u‖ ^ 2 =
      1 - ∑ u ∈ accepting m, ‖φ.ofLp u‖ ^ 2 := by
    have hone : ∑ u : Fin m → Bool, ‖φ.ofLp u‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Fin m → Bool => u ⟨0, hm⟩ = true) (fun u => ‖φ.ofLp u‖ ^ 2)
    rw [hacc_eq, hone] at hsplit
    exact eq_sub_of_add_eq' hsplit
  have hbranch (b : Bool) (S : Finset (Fin m → Bool)) (hS : ∀ u ∈ S, u ⟨0, hm⟩ = b) :
      ∑ u ∈ S, ‖φ.ofLp u‖ ^ 2 * ∑ W ∈ accepting N, ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp W‖ ^ 2 =
      (∑ u ∈ S, ‖φ.ofLp u‖ ^ 2) * ∑ W ∈ accepting N, ‖(if b then ψT else ψF).ofLp W‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u hu => by rw [hS u hu]
  rw [hbranch true _ (fun u hu => (Finset.mem_filter.mp hu).2),
    hbranch false _ (fun u hu => Bool.eq_false_iff.mpr (Finset.mem_filter.mp hu).2),
    hacc_eq, hcompl_sum]
  simp only [↓reduceIte, Bool.false_eq_true]

/-- **Single-query deferred-measurement decoherence identity**: running a well-formed circuit `gs`
on a disjoint block `o .. o + m - 1`, copying its answer qubit `o` into a fresh `|0⟩` wire `dst`
via CNOT, and running a subsequent circuit `rest` that never touches `o .. o + m - 1` yields the
exact Bernoulli mixture `p * P(rest | dst = true) + (1 - p) * P(rest | dst = false)`. -/
theorem measureProb_disjoint_oracle_step {o dst : ℕ} {gs rest : List GateCode}
    (hm : 0 < m) (ho0 : 0 < o) (ho : o + m ≤ N) (hdst : dst < N) (hdst_off : ∀ i < m, dst ≠ o + i)
    (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hrest_disj : ∀ g ∈ rest,
      (∀ i < m, GateCode.target g ≠ o + i) ∧ ∀ c ∈ GateCode.controls g, ∀ i < m, c ≠ o + i)
    (X : Fin N → Bool) (hXdst : X ⟨dst, hdst⟩ = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (gs.map (GateCode.shift o) ++ (false, dst, [o]) :: rest)) (ket X)) (accepting N) =
      measureProb (Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)) (accepting m) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest)
          (ket (Function.update X ⟨dst, hdst⟩ true))) (accepting N) +
      (1 - measureProb (Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)) (accepting m)) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (accepting N) := by
  have hne_dst : ∀ i : Fin m, blockEmb o ho i ≠ ⟨dst, hdst⟩ := fun i h =>
    hdst_off i.val i.isLt (by have := congrArg Fin.val h; simp at this; omega)
  have hcnot_cl : GateCode.IsClassical N [(false, dst, [o])] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, GateCode.wellFormed_cnot hdst (by omega) (by simpa using hdst_off 0 hm)⟩
  have hrest_inv := Circuit.eval_ofCodes_glue_of_disjoint ho hrest_disj
  have hsplit : gs.map (GateCode.shift o) ++ (false, dst, [o]) :: rest =
      gs.map (GateCode.shift o) ++ [(false, dst, [o])] ++ rest := by simp
  rw [hsplit, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.eval_append, Circuit.ofCodes_map_shift ho hgs]
  set φ_out : Qubits m := Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)
  have h1 : Circuit.eval ((Circuit.ofCodes m gs).mapWires (blockEmb o ho)) (ket X) =
      ∑ u : Fin m → Bool, φ_out.ofLp u • ket (glue (blockEmb o ho) u X) := by
    ext Y
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hA : AgreeOff (blockEmb o ho) Y X
    · rw [ite_eq_left hA]
      have heq (u : Fin m → Bool) : (Y = glue (blockEmb o ho) u X) ↔ u = Y ∘ blockEmb o ho :=
        ⟨fun h => by rw [h, glue_comp], fun h => by rw [h, glue_comp_of_agreeOff hA]⟩
      simp_rw [heq]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (Circuit.eval_ket_apply _ _ _).symm
    · rw [ite_eq_right hA]
      refine (Finset.sum_eq_zero fun u _ => ?_).symm
      rw [ite_eq_right (fun h : Y = glue (blockEmb o ho) u X => hA (h ▸ agreeOff_glue _ u X)),
        mul_zero]
  let Xb (b : Bool) : Fin N → Bool := if b then Function.update X ⟨dst, hdst⟩ true else X
  have hcnot_u (u : Fin m → Bool) :
      Circuit.eval (Circuit.ofCodes N [(false, dst, [o])]) (ket (glue (blockEmb o ho) u X)) =
        ket (glue (blockEmb o ho) u (Xb (u ⟨0, hm⟩))) := by
    rw [Circuit.eval_ofCodes_ket hcnot_cl]
    congr 1
    have hoN : o < N := by omega
    have hread_o : readBit (glue (blockEmb o ho) u X) o = u ⟨0, hm⟩ := by
      rw [readBit_of_lt _ hoN, show (⟨o, hoN⟩ : Fin N) = blockEmb o ho ⟨0, hm⟩ from
        Fin.ext (by simp), glue_apply_emb]
    have hstep : GateCode.classicalStep (false, dst, [o]) (glue (blockEmb o ho) u X) =
        Function.update (glue (blockEmb o ho) u X) ⟨dst, hdst⟩ (u ⟨0, hm⟩) := by
      simp only [GateCode.classicalStep, GateCode.target_mk, GateCode.controls_mk, hdst,
        ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, hread_o,
        glue_of_not _ _ _ hne_dst, hXdst, Bool.false_xor]
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, hstep,
      glue_update_of_not _ _ _ hne_dst]
    cases u ⟨0, hm⟩
    · simp only [Xb, Bool.false_eq_true, ↓reduceIte]
      rw [Function.update_eq_self_iff.mpr hXdst.symm]
    · rfl
  rw [h1, map_sum, map_sum]
  simp only [map_smul, hcnot_u]
  have hXb_emb (b : Bool) : Xb b ∘ blockEmb o ho = X ∘ blockEmb o ho := by
    funext i
    cases b
    · rfl
    · simp only [Xb, ↓reduceIte, Function.comp_apply, Function.update_of_ne (hne_dst i)]
  refine measureProb_sum_bernoulli_of_disjoint hm ho0 ho X φ_out (Circuit.norm_run _ _) _
    (Circuit.eval (Circuit.ofCodes N rest) (ket (Function.update X ⟨dst, hdst⟩ true)))
    (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (fun Y => ?_) (fun b W hW => ?_)
  · rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrest_inv, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (Y ∘ blockEmb o ho), ite_eq_left (Finset.mem_univ _),
      hXb_emb]
    cases (Y ∘ blockEmb o ho) ⟨0, hm⟩ <;> rfl
  · have h := hrest_inv (X ∘ blockEmb o ho) (Xb b) W
    rw [← hXb_emb b, glue_self, hXb_emb b, ite_eq_right hW] at h
    cases b <;> simpa [Xb] using h

end Cslib.Quantum
