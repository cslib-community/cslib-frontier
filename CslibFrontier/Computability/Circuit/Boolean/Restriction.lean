/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Resolution.Restrict

/-!
# Boolean restrictions: composition, compatibility, and syntactic bridges

This module builds the Boolean-circuit restriction algebra directly on the canonical
`Cslib.BitString.PartialAssignment` representation (`ι → Option Bool`) without introducing
parallel restriction types [Jukna2012], [Hastad1986], [Hastad1998].

1. **Sequential composition (`PartialAssignment.comp`)**: `(ρ₁.comp ρ₂) i = (ρ₁ i).or (ρ₂ i)`
   applies `ρ₁` first and `ρ₂` on remaining free coordinates, forming an idempotent monoid with
   identity `PartialAssignment.empty` whose action on inputs satisfies
   `(ρ₁.comp ρ₂).fill x = ρ₁.fill (ρ₂.fill x)` (`PartialAssignment.fill_comp`),
   `(ρ₁.comp ρ₂).free = ρ₁.free ∩ ρ₂.free`, and `(ρ₁.comp ρ₂).support = ρ₁.support ∪ ρ₂.support`.
2. **Compatibility and join (`PartialAssignment.Compatible`)**: two partial assignments are
   compatible when they never assign opposite constants to the same coordinate. Compatibility is
   equivalent to commutativity of `comp` (`PartialAssignment.compatible_iff_comp_comm`), existence
   of a common extension (`PartialAssignment.compatible_iff_exists_extends`), and nonemptiness of
   the subcube intersection (`PartialAssignment.compatible_iff_exists_agrees`); on compatible
   arguments, `ρ₁.comp ρ₂` is their least upper bound in `PartialAssignment.Extends`
   (`PartialAssignment.extends_comp_iff_of_compatible`).
3. **Single-coordinate and path restrictions (`PartialAssignment.single`,
   `PartialAssignment.ofList`)**: single-variable restrictions and list-ordered branch accumulation
   (`ofList_append`, `ofList_eq_lookup`, `fill_ofList`).
4. **Function restriction and constant collapse (`Circuits.Boolean.restrictFn`,
   `Circuits.Boolean.IsConstAfter`)**: composition law
   `restrictFn (restrictFn f ρ₁) ρ₂ = restrictFn f (ρ₁.comp ρ₂)`, coordinate-dependence shrinkage
   (`dependsOn_restrictFn`), subcube agreement characterization of constant collapse
   (`isConstAfter_iff_forall_agrees`), and equivalence with zero decision-tree complexity
   (`isConstAfter_iff_decisionTree_complexity_eq_zero`).
5. **Syntactic restriction bridges**: monoid action laws for `DecisionTree.restrict`,
   `Formula.restrict`, and `CNF.restrictBy`, together with syntactic DNF restriction
   `DNF.restrictBy` linked to `CNF.restrictBy` by exact De Morgan duality
   (`DNF.negate_restrictBy`, `DNF.eval_restrictBy_fill`, `DNF.restrictBy_comp`).

## Main definitions

* `Cslib.BitString.PartialAssignment.comp`: sequential left-biased composition of partial
  assignments.
* `Cslib.BitString.PartialAssignment.Compatible`: consistency of two partial assignments on shared
  fixed coordinates.
* `Cslib.BitString.PartialAssignment.single`: partial assignment fixing a single coordinate.
* `Cslib.BitString.PartialAssignment.ofList`: partial assignment accumulated from a list of
  coordinate bindings.
* `Cslib.Circuits.Boolean.restrictFn`: restriction of a function on `ι → Bool` by a partial
  assignment.
* `Cslib.Circuits.Boolean.IsConstAfter`: predicate that a function becomes constant after applying
  a restriction.
* `Cslib.Logic.PL.DNF.restrictBy`: syntactic restriction of a DNF formula by a partial assignment.

## Main results

* `Cslib.BitString.PartialAssignment.fill_comp`, `comp_assoc`, `free_comp`, `support_comp`:
  monoid and semantic laws of sequential restriction composition.
* `Cslib.BitString.PartialAssignment.compatible_iff_comp_comm`,
  `extends_comp_iff_of_compatible`, `compatible_iff_exists_agrees`, `Compatible.agrees_comp_iff`:
  equivalence of compatibility with commutativity, common extensions, and subcube intersection.
* `Cslib.BitString.PartialAssignment.ofList_append`, `ofList_eq_lookup`, `fill_ofList`:
  compositional and lookup semantics for branch-accumulated restrictions.
* `Cslib.Circuits.Boolean.restrictFn_comp`, `dependsOn_restrictFn`,
  `isConstAfter_iff_forall_agrees`, `isConstAfter_iff_decisionTree_complexity_eq_zero`:
  function restriction algebra and constant-collapse characterizations.
* `Cslib.DecisionTree.restrict_comp`, `Cslib.Circuits.Formula.restrict_comp`,
  `Cslib.Logic.PL.CNF.restrictBy_comp`, `Cslib.Logic.PL.DNF.negate_restrictBy`,
  `Cslib.Logic.PL.DNF.eval_restrictBy_fill`, `Cslib.Logic.PL.DNF.restrictBy_comp`:
  syntactic composition laws across decision trees, De Morgan formulas, CNFs, and DNFs.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*][Hastad1998]
-/

public section

namespace Cslib.BitString.PartialAssignment

open Function Finset

variable {ι : Type*} {ρ ρ₁ ρ₂ ρ₃ : PartialAssignment ι}

/-! ### Sequential composition -/

/-- Sequential composition `ρ₁.comp ρ₂` of partial assignments: apply `ρ₁` first, then `ρ₂` on
the coordinates left free by `ρ₁`. Equivalently, `(ρ₁.comp ρ₂) i = (ρ₁ i).or (ρ₂ i)`. -/
@[expose] def comp (ρ₁ ρ₂ : PartialAssignment ι) : PartialAssignment ι :=
  fun i => (ρ₁ i).or (ρ₂ i)

/-- Pointwise evaluation of sequential composition. -/
@[simp] theorem comp_apply (ρ₁ ρ₂ : PartialAssignment ι) (i : ι) :
    (ρ₁.comp ρ₂) i = (ρ₁ i).or (ρ₂ i) :=
  rfl

/-- `ρ₁.comp ρ₂` fixes `i` to `b` iff `ρ₁` fixes `i` to `b`, or `ρ₁` leaves `i` free and `ρ₂`
fixes `i` to `b`. -/
theorem comp_eq_some_iff {i : ι} {b : Bool} :
    (ρ₁.comp ρ₂) i = some b ↔ ρ₁ i = some b ∨ (ρ₁ i = none ∧ ρ₂ i = some b) := by
  cases h₁ : ρ₁ i <;> simp [comp, h₁]

/-- Composing on the left with the empty partial assignment is the identity. -/
@[simp] theorem empty_comp (ρ : PartialAssignment ι) : empty.comp ρ = ρ := by
  funext i
  simp [comp]

/-- Composing on the right with the empty partial assignment is the identity. -/
@[simp] theorem comp_empty (ρ : PartialAssignment ι) : ρ.comp empty = ρ := by
  funext i
  cases h : ρ i <;> simp [comp, h]

/-- Sequential composition of partial assignments is associative. -/
theorem comp_assoc (ρ₁ ρ₂ ρ₃ : PartialAssignment ι) :
    (ρ₁.comp ρ₂).comp ρ₃ = ρ₁.comp (ρ₂.comp ρ₃) := by
  funext i
  cases h₁ : ρ₁ i <;> simp [comp, h₁]

/-- Sequential composition is idempotent. -/
@[simp] theorem comp_self (ρ : PartialAssignment ι) : ρ.comp ρ = ρ := by
  funext i
  cases h : ρ i <;> simp [comp, h]

/-- **Semantic composition law**: filling with `ρ₁.comp ρ₂` first fills with `ρ₂` and then with
`ρ₁`. -/
@[simp] theorem fill_comp (ρ₁ ρ₂ : PartialAssignment ι) (x : ι → Bool) :
    (ρ₁.comp ρ₂).fill x = ρ₁.fill (ρ₂.fill x) := by
  funext i
  cases h₁ : ρ₁ i with
  | none => cases h₂ : ρ₂ i <;> simp [fill, comp, h₁, h₂]
  | some b₁ => simp [fill, comp, h₁]

/-- `ρ₁.comp ρ₂` always extends its left factor `ρ₁`. -/
theorem extends_comp_left (ρ₁ ρ₂ : PartialAssignment ι) : (ρ₁.comp ρ₂).Extends ρ₁ :=
  fun i b hi => by simp [comp, hi]

/-- If `ρ₁` extends `ρ₂`, composing `ρ₁` with `ρ₂` on the right changes nothing. -/
theorem comp_of_extends {ρ₁ ρ₂ : PartialAssignment ι} (h : ρ₁.Extends ρ₂) :
    ρ₁.comp ρ₂ = ρ₁ := by
  funext i
  cases h₁ : ρ₁ i with
  | some b => simp [comp, h₁]
  | none =>
    cases h₂ : ρ₂ i with
    | none => simp [comp, h₁, h₂]
    | some b =>
      have := h i b h₂
      simp [h₁] at this

/-- Algebraic characterization of `Extends`: `ρ₁.comp ρ₂ = ρ₂` iff `ρ₂` extends `ρ₁`. -/
theorem comp_eq_right_iff_extends {ρ₁ ρ₂ : PartialAssignment ι} :
    ρ₁.comp ρ₂ = ρ₂ ↔ ρ₂.Extends ρ₁ := by
  constructor
  · intro heq i b hi
    have h := congrFun heq i
    simpa [comp, hi] using h.symm
  · intro h
    funext i
    cases h₁ : ρ₁ i with
    | none => simp [comp, h₁]
    | some b => simp [comp, h₁, h i b h₁]

/-- If `ρ₁` extends `ρ₂`, filling with `ρ₁` after `ρ₂` is the same as filling with `ρ₁`. -/
theorem fill_fill_of_extends_right {ρ₁ ρ₂ : PartialAssignment ι} (h : ρ₁.Extends ρ₂)
    (x : ι → Bool) : ρ₁.fill (ρ₂.fill x) = ρ₁.fill x := by
  rw [← fill_comp, comp_of_extends h]

section CompFinset

variable [DecidableEq ι]

/-- Assigning `S` to `a` on `ρ` equals composing `empty.assign S a` on the left of `ρ`. -/
theorem assign_eq_comp (ρ : PartialAssignment ι) (S : Finset ι) (a : ι → Bool) :
    ρ.assign S a = (empty.assign S a).comp ρ := by
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

variable [Fintype ι]

/-- The free coordinates of `ρ₁.comp ρ₂` are those left free by both `ρ₁` and `ρ₂`. -/
@[simp] theorem free_comp (ρ₁ ρ₂ : PartialAssignment ι) :
    (ρ₁.comp ρ₂).free = ρ₁.free ∩ ρ₂.free := by
  ext i
  simp only [mem_free, mem_inter, comp_apply]
  cases ρ₁ i <;> cases ρ₂ i <;> simp

/-- The support of `ρ₁.comp ρ₂` is the union of the supports of `ρ₁` and `ρ₂`. -/
@[simp] theorem support_comp (ρ₁ ρ₂ : PartialAssignment ι) :
    (ρ₁.comp ρ₂).support = ρ₁.support ∪ ρ₂.support := by
  ext i
  simp only [mem_support, mem_union, comp_apply]
  cases ρ₁ i <;> cases ρ₂ i <;> simp

/-- Assigning free coordinates `S ⊆ ρ.free` agrees with right composition
`ρ.comp (empty.assign S a)`. -/
theorem comp_assign_of_subset_free {S : Finset ι} (hS : S ⊆ ρ.free) (a : ι → Bool) :
    ρ.comp (empty.assign S a) = ρ.assign S a := by
  funext i
  by_cases hi : i ∈ S
  · simp [hi, mem_free.mp (hS hi)]
  · cases hρ : ρ i <;> simp [hi, hρ]

/-- Fixing the coordinates of `S` adds `S` to the support. -/
@[simp] theorem support_assign (ρ : PartialAssignment ι) (S : Finset ι) (a : ι → Bool) :
    (ρ.assign S a).support = ρ.support ∪ S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The support of `outside Y z` is the complement of `Y`. -/
@[simp] theorem support_outside (Y : Finset ι) (z : ι → Bool) :
    (outside Y z).support = Yᶜ := by
  rw [← compl_free, free_outside]

end CompFinset

/-! ### Compatibility and join -/

/-- Two partial assignments are *compatible* if they never fix the same coordinate to opposite
Boolean values [Hastad1998, Section 3]. -/
@[expose] def Compatible (ρ₁ ρ₂ : PartialAssignment ι) : Prop :=
  ∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂

/-- Compatibility of partial assignments over finitely many coordinates is decidable. -/
instance [Fintype ι] (ρ₁ ρ₂ : PartialAssignment ι) : Decidable (ρ₁.Compatible ρ₂) :=
  inferInstanceAs (Decidable (∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂))

/-- Every partial assignment is compatible with itself. -/
@[refl] theorem Compatible.refl (ρ : PartialAssignment ι) : ρ.Compatible ρ :=
  fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)

/-- Compatibility is symmetric. -/
theorem Compatible.symm (h : ρ₁.Compatible ρ₂) : ρ₂.Compatible ρ₁ :=
  fun i b₂ b₁ h₂ h₁ => (h i b₁ b₂ h₁ h₂).symm

/-- The empty partial assignment is compatible with every partial assignment on the left. -/
@[simp] theorem compatible_empty_left (ρ : PartialAssignment ι) : empty.Compatible ρ :=
  fun _ _ _ h => by simp at h

/-- The empty partial assignment is compatible with every partial assignment on the right. -/
@[simp] theorem compatible_empty_right (ρ : PartialAssignment ι) : ρ.Compatible empty :=
  fun _ _ _ _ h => by simp at h

/-- Partial assignments with disjoint supports are compatible. -/
theorem compatible_of_disjoint_support [Fintype ι] (h : Disjoint ρ₁.support ρ₂.support) :
    ρ₁.Compatible ρ₂ := fun i _ _ h₁ h₂ =>
  absurd (mem_support.mpr (by rw [h₂]; rfl))
    (Finset.disjoint_left.mp h (mem_support.mpr (by rw [h₁]; rfl)))

/-- **Compatibility equals commutativity of composition**: two partial assignments are compatible
if and only if `ρ₁.comp ρ₂ = ρ₂.comp ρ₁`. -/
theorem compatible_iff_comp_comm : ρ₁.Compatible ρ₂ ↔ ρ₁.comp ρ₂ = ρ₂.comp ρ₁ := by
  constructor
  · intro h
    funext i
    cases h₁ : ρ₁ i with
    | none => cases h₂ : ρ₂ i <;> simp [comp, h₁, h₂]
    | some b₁ =>
      cases h₂ : ρ₂ i with
      | none => simp [comp, h₁, h₂]
      | some b₂ => simp [comp, h₁, h₂, h i b₁ b₂ h₁ h₂]
  · intro hcomm i b₁ b₂ h₁ h₂
    have h := congrFun hcomm i
    simpa [comp, h₁, h₂] using h

/-- Compatible partial assignments commute under `comp`. -/
theorem Compatible.comp_comm (h : ρ₁.Compatible ρ₂) : ρ₁.comp ρ₂ = ρ₂.comp ρ₁ :=
  compatible_iff_comp_comm.mp h

/-- Partial assignments with disjoint supports commute under `comp`. -/
theorem comp_comm_of_disjoint_support [Fintype ι] (h : Disjoint ρ₁.support ρ₂.support) :
    ρ₁.comp ρ₂ = ρ₂.comp ρ₁ :=
  (compatible_of_disjoint_support h).comp_comm

/-- When `ρ₁` and `ρ₂` are compatible, `ρ₁.comp ρ₂` also extends `ρ₂`. -/
theorem Compatible.extends_comp_right (h : ρ₁.Compatible ρ₂) : (ρ₁.comp ρ₂).Extends ρ₂ := by
  rw [h.comp_comm]
  exact extends_comp_left ρ₂ ρ₁

/-- **Join characterization in the information order**: when `ρ₁` and `ρ₂` are compatible,
`ρ₁.comp ρ₂` is their least upper bound under `Extends`. -/
theorem extends_comp_iff_of_compatible {τ : PartialAssignment ι} (h : ρ₁.Compatible ρ₂) :
    τ.Extends (ρ₁.comp ρ₂) ↔ τ.Extends ρ₁ ∧ τ.Extends ρ₂ :=
  ⟨fun hτ => ⟨hτ.trans (extends_comp_left ρ₁ ρ₂), hτ.trans h.extends_comp_right⟩,
    fun ⟨h₁, h₂⟩ i b hi => (comp_eq_some_iff.mp hi).elim (h₁ i b) fun ⟨_, hρ₂⟩ => h₂ i b hρ₂⟩

/-- Two partial assignments are compatible iff they admit a common extension. -/
theorem compatible_iff_exists_extends :
    ρ₁.Compatible ρ₂ ↔ ∃ τ : PartialAssignment ι, τ.Extends ρ₁ ∧ τ.Extends ρ₂ :=
  ⟨fun h => ⟨ρ₁.comp ρ₂, extends_comp_left ρ₁ ρ₂, h.extends_comp_right⟩,
    fun ⟨_, h₁, h₂⟩ i b₁ b₂ hb₁ hb₂ => Option.some.inj ((h₁ i b₁ hb₁).symm.trans (h₂ i b₂ hb₂))⟩

/-- Two partial assignments are compatible iff some total input agrees with both. -/
theorem compatible_iff_exists_agrees :
    ρ₁.Compatible ρ₂ ↔ ∃ x : ι → Bool, ρ₁.Agrees x ∧ ρ₂.Agrees x := by
  constructor
  · intro h
    refine ⟨(ρ₁.comp ρ₂).fill fun _ => false, ?_, ?_⟩
    · exact (extends_comp_left ρ₁ ρ₂).agrees (agrees_fill _ _)
    · exact h.extends_comp_right.agrees (agrees_fill _ _)
  · rintro ⟨x, h₁, h₂⟩ i b₁ b₂ hb₁ hb₂
    exact (h₁ i b₁ hb₁).symm.trans (h₂ i b₂ hb₂)

/-- An input agrees with the join of two compatible partial assignments iff it agrees with both. -/
theorem Compatible.agrees_comp_iff (h : ρ₁.Compatible ρ₂) (x : ι → Bool) :
    (ρ₁.comp ρ₂).Agrees x ↔ ρ₁.Agrees x ∧ ρ₂.Agrees x :=
  ⟨fun h₁₂ => ⟨(extends_comp_left ρ₁ ρ₂).agrees h₁₂, h.extends_comp_right.agrees h₁₂⟩,
    fun ⟨h₁, h₂⟩ i b hi => (comp_eq_some_iff.mp hi).elim (h₁ i b) fun ⟨_, hρ₂⟩ => h₂ i b hρ₂⟩

/-- Compatibility with `σ` is preserved by composing two partial assignments compatible with `σ`. -/
theorem Compatible.comp_left {σ : PartialAssignment ι} (h₁ : ρ₁.Compatible σ)
    (h₂ : ρ₂.Compatible σ) : (ρ₁.comp ρ₂).Compatible σ :=
  fun i b₁ b₂ h₁₂ hσ =>
    (comp_eq_some_iff.mp h₁₂).elim (fun h => h₁ i b₁ b₂ h hσ) fun ⟨_, h⟩ => h₂ i b₁ b₂ h hσ

/-! ### Single-coordinate and branch-list restrictions -/

section DecidableEq

variable [DecidableEq ι]

/-- Partial assignment fixing a single coordinate `i` to `b` and leaving all others free. -/
@[expose] def single (i : ι) (b : Bool) : PartialAssignment ι :=
  update empty i (some b)

/-- `single i b` fixes coordinate `i` to `b`. -/
@[simp] theorem single_self (i : ι) (b : Bool) : single i b i = some b := by
  simp [single]

/-- `single i b` leaves every coordinate other than `i` free. -/
@[simp] theorem single_of_ne {i j : ι} (h : j ≠ i) (b : Bool) : single i b j = none := by
  simp [single, h]

/-- Filling with `single i b` updates coordinate `i` to `b`. -/
@[simp] theorem fill_single (i : ι) (b : Bool) (x : ι → Bool) :
    (single i b).fill x = update x i b :=
  fill_update_empty i b x

/-- The free coordinates of `single i b` are all coordinates except `i`. -/
@[simp] theorem free_single [Fintype ι] (i : ι) (b : Bool) :
    (single i b).free = univ.erase i := by
  simp [single]

/-- The support of `single i b` is the singleton `{i}`. -/
@[simp] theorem support_single [Fintype ι] (i : ι) (b : Bool) :
    (single i b).support = {i} := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- An input agrees with `single i b` iff its `i`-th bit is `b`. -/
@[simp] theorem agrees_single_iff (i : ι) (b : Bool) (x : ι → Bool) :
    (single i b).Agrees x ↔ x i = b := by
  refine ⟨fun h => h i b (single_self i b), fun hx j c hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    have : b = c := by simpa using hj
    exact this ▸ hx
  · simp [hji] at hj

/-- `ρ` extends `single i b` iff `ρ i = some b`. -/
@[simp] theorem extends_single_iff (ρ : PartialAssignment ι) (i : ι) (b : Bool) :
    ρ.Extends (single i b) ↔ ρ i = some b := by
  refine ⟨fun h => h i b (single_self i b), fun hρ j c hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    have : b = c := by simpa using hj
    exact this ▸ hρ
  · simp [hji] at hj

/-- `single i b` is compatible with `ρ` iff `ρ` does not fix `i` to `!b`. -/
theorem compatible_single_iff (i : ι) (b : Bool) (ρ : PartialAssignment ι) :
    (single i b).Compatible ρ ↔ ρ i ≠ some (!b) := by
  constructor
  · intro h hρ
    have := h i b (!b) (single_self i b) hρ
    cases b <;> cases this
  · intro hρ j b₁ b₂ hj₁ hj₂
    by_cases hji : j = i
    · subst hji
      have : b = b₁ := by simpa using hj₁
      subst this
      cases b <;> cases b₂ <;> simp_all
    · simp [hji] at hj₁

/-- `single i b` is compatible with any partial assignment leaving `i` free. -/
theorem compatible_single_of_eq_none {i : ι} {b : Bool} {ρ : PartialAssignment ι}
    (h : ρ i = none) : (single i b).Compatible ρ :=
  (compatible_single_iff i b ρ).mpr (by simp [h])

/-- Left-composing `single i b` updates coordinate `i` to `some b`. -/
theorem single_comp_eq_update (ρ : PartialAssignment ι) (i : ι) (b : Bool) :
    (single i b).comp ρ = update ρ i (some b) := by
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Right-composing `single i b` onto a restriction leaving `i` free updates `i` to `some b`. -/
theorem comp_single_of_eq_none {ρ : PartialAssignment ι} {i : ι} {b : Bool}
    (h : ρ i = none) : ρ.comp (single i b) = update ρ i (some b) := by
  rw [(compatible_single_of_eq_none h).symm.comp_comm, single_comp_eq_update]

/-- Left-composing `single i b` onto a restriction already fixing `i` to `b` changes nothing. -/
theorem single_comp_of_eq_some {ρ : PartialAssignment ι} {i : ι} {b : Bool}
    (h : ρ i = some b) : (single i b).comp ρ = ρ :=
  comp_eq_right_iff_extends.mpr ((extends_single_iff ρ i b).mpr h)

/-- Build a partial assignment from a list of `(coordinate, value)` bindings; earlier entries take
precedence on duplicate coordinates, matching `comp` (`ofList_append`) and decision-tree branch
accumulation. -/
@[expose] def ofList : List (ι × Bool) → PartialAssignment ι
  | [] => empty
  | (i, b) :: l => update (ofList l) i (some b)

/-- The empty list produces the empty partial assignment. -/
@[simp] theorem ofList_nil : ofList ([] : List (ι × Bool)) = empty :=
  rfl

/-- Consing `(i, b)` updates coordinate `i` to `some b`. -/
@[simp] theorem ofList_cons (i : ι) (b : Bool) (l : List (ι × Bool)) :
    ofList ((i, b) :: l) = update (ofList l) i (some b) :=
  rfl

/-- A singleton list yields `single`. -/
theorem ofList_singleton (i : ι) (b : Bool) : ofList [(i, b)] = single i b :=
  rfl

/-- Concatenating binding lists corresponds to sequential composition `comp`. -/
theorem ofList_append (l₁ l₂ : List (ι × Bool)) :
    ofList (l₁ ++ l₂) = (ofList l₁).comp (ofList l₂) := by
  induction l₁ with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨i, b⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [ih, hji]

/-- Pointwise evaluation of `ofList` is `List.lookup`. -/
theorem ofList_eq_lookup (l : List (ι × Bool)) (i : ι) : ofList l i = l.lookup i := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hij, hij, ih]

/-- For a variable-nodup binding list, every member `(i, b) ∈ l` is fixed to `some b`. -/
theorem ofList_of_mem_of_nodup {l : List (ι × Bool)} (hnd : (l.map Prod.fst).Nodup)
    {i : ι} {b : Bool} (h : (i, b) ∈ l) : ofList l i = some b := by
  induction l with
  | nil => simp at h
  | cons p t ih =>
    rcases p with ⟨j, c⟩
    obtain ⟨hjt, ht⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp h with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hij : i ≠ j := fun heq => hjt (heq ▸ List.mem_map.mpr ⟨(i, b), hmem, rfl⟩)
      simpa [hij] using ih ht hmem

/-- A coordinate is left free by `ofList l` iff it does not appear in `l`. -/
theorem ofList_eq_none_iff {l : List (ι × Bool)} {i : ι} :
    ofList l i = none ↔ i ∉ l.map Prod.fst := by
  rw [ofList_eq_lookup]
  induction l with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hij, hij, ih]

/-- The support of `ofList l` is the set of coordinates appearing in `l`. -/
@[simp] theorem support_ofList [Fintype ι] (l : List (ι × Bool)) :
    (ofList l).support = (l.map Prod.fst).toFinset := by
  ext i
  simp only [mem_support, Option.isSome_iff_ne_none, ne_eq, ofList_eq_none_iff, List.mem_toFinset,
    not_not]

/-- The free coordinates of `ofList l` are those not appearing in `l`. -/
@[simp] theorem free_ofList [Fintype ι] (l : List (ι × Bool)) :
    (ofList l).free = (l.map Prod.fst).toFinsetᶜ := by
  rw [← compl_support, support_ofList]

/-- For a variable-nodup binding list, agreement with `ofList l` is satisfaction of all bindings. -/
theorem agrees_ofList_of_nodup {l : List (ι × Bool)} (hnd : (l.map Prod.fst).Nodup) (x : ι → Bool) :
    (ofList l).Agrees x ↔ ∀ p ∈ l, x p.1 = p.2 := by
  constructor
  · intro h p hp
    exact h p.1 p.2 (ofList_of_mem_of_nodup hnd hp)
  · intro h i b hi
    induction l with
    | nil => simp at hi
    | cons p t ih =>
      rcases p with ⟨j, c⟩
      rcases eq_or_ne i j with rfl | hij
      · have hcb : c = b := by simpa using hi
        exact hcb ▸ h (i, c) List.mem_cons_self
      · exact ih (List.nodup_cons.mp hnd).2 (fun q hq => h q (List.mem_cons_of_mem _ hq))
          (by simpa [hij] using hi)

/-- Filling with `ofList l` folds single-coordinate updates right-to-left (earlier entries win). -/
theorem fill_ofList (l : List (ι × Bool)) (x : ι → Bool) :
    (ofList l).fill x = l.foldr (fun p y => update y p.1 p.2) x := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨i, b⟩
    simp [ih]

end DecidableEq

end Cslib.BitString.PartialAssignment

/-! ### Function restriction and constant collapse -/

namespace Cslib.Circuits.Boolean

open Cslib.BitString

variable {ι β : Type*}

/-- Restrict a function `f` on `ι → Bool` by a partial assignment `ρ`: fix the coordinates in
`ρ.support` and read the remaining coordinates from `x`. -/
@[expose] def restrictFn (f : (ι → Bool) → β) (ρ : PartialAssignment ι) (x : ι → Bool) : β :=
  f (ρ.fill x)

/-- Pointwise evaluation of `restrictFn`. -/
@[simp] theorem restrictFn_apply (f : (ι → Bool) → β) (ρ : PartialAssignment ι) (x : ι → Bool) :
    restrictFn f ρ x = f (ρ.fill x) :=
  rfl

/-- Restricting by the empty partial assignment leaves `f` unchanged. -/
@[simp] theorem restrictFn_empty (f : (ι → Bool) → β) :
    restrictFn f PartialAssignment.empty = f :=
  rfl

/-- **Function restriction composition law**: restricting `f` by `ρ₁` and then by `ρ₂` equals
restricting `f` by `ρ₁.comp ρ₂`. -/
theorem restrictFn_comp (f : (ι → Bool) → β) (ρ₁ ρ₂ : PartialAssignment ι) :
    restrictFn (restrictFn f ρ₁) ρ₂ = restrictFn f (ρ₁.comp ρ₂) := by
  funext x
  simp

/-- On inputs agreeing with `ρ`, `restrictFn f ρ` coincides with `f`. -/
theorem restrictFn_eq_of_agrees {f : (ι → Bool) → β} {ρ : PartialAssignment ι} {x : ι → Bool}
    (h : ρ.Agrees x) : restrictFn f ρ x = f x := by
  rw [restrictFn_apply, PartialAssignment.agrees_iff_fill_eq.mp h]

/-- Restricting only coordinates outside a dependence set `S` leaves `f` unchanged. -/
theorem restrictFn_eq_self_of_dependsOn {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) {ρ : PartialAssignment ι} (hρ : ∀ i ∈ S, ρ i = none) :
    restrictFn f ρ = f := by
  funext x
  exact hf fun i hi => PartialAssignment.fill_of_eq_none (hρ i hi) x

/-- **Support shrinkage under restriction**: if `f` depends only on `S`, then `restrictFn f ρ`
depends only on the coordinates of `S` left free by `ρ`. -/
theorem dependsOn_restrictFn {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) (ρ : PartialAssignment ι) :
    DependsOn (restrictFn f ρ) (S ∩ {i | ρ i = none}) := by
  intro x y hxy
  refine hf fun i hi => ?_
  cases hρ : ρ i with
  | none =>
    rw [PartialAssignment.fill_of_eq_none hρ, PartialAssignment.fill_of_eq_none hρ]
    exact hxy i ⟨hi, hρ⟩
  | some b =>
    rw [PartialAssignment.fill_of_eq_some hρ, PartialAssignment.fill_of_eq_some hρ]

/-- Finite-domain specialization of `dependsOn_restrictFn` in terms of `ρ.free`. -/
theorem dependsOn_restrictFn_inter_free [Fintype ι] {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) (ρ : PartialAssignment ι) :
    DependsOn (restrictFn f ρ) (S ∩ (ρ.free : Set ι)) := by
  have hset : S ∩ (ρ.free : Set ι) = S ∩ {i | ρ i = none} := by
    ext i
    simp [PartialAssignment.mem_free]
  rw [hset]
  exact dependsOn_restrictFn hf ρ

/-- Predicate that `f` collapses to a constant function after applying restriction `ρ`. -/
@[expose] def IsConstAfter (f : (ι → Bool) → β) (ρ : PartialAssignment ι) : Prop :=
  ∃ c : β, ∀ x : ι → Bool, restrictFn f ρ x = c

/-- **Subcube characterization of constant collapse**: `f` becomes constant under `ρ` iff it takes
a single value on all inputs agreeing with `ρ`. -/
theorem isConstAfter_iff_forall_agrees {f : (ι → Bool) → β} {ρ : PartialAssignment ι} :
    IsConstAfter f ρ ↔ ∃ c : β, ∀ x : ι → Bool, ρ.Agrees x → f x = c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x hx => (restrictFn_eq_of_agrees hx).symm.trans (hc x)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x => hc (ρ.fill x) (ρ.agrees_fill x)⟩

/-- `f` becomes constant under `ρ` iff any two inputs in the subcube of `ρ` give the same output. -/
theorem isConstAfter_iff_eq_of_agrees {f : (ι → Bool) → β} {ρ : PartialAssignment ι} :
    IsConstAfter f ρ ↔ ∀ x y : ι → Bool, ρ.Agrees x → ρ.Agrees y → f x = f y := by
  rw [isConstAfter_iff_forall_agrees]
  refine ⟨fun ⟨c, hc⟩ x y hx hy => (hc x hx).trans (hc y hy).symm, fun h => ?_⟩
  exact ⟨f (ρ.fill fun _ => false), fun x hx => h x _ hx (ρ.agrees_fill _)⟩

/-- Constant collapse is upward-closed under `PartialAssignment.Extends`. -/
theorem IsConstAfter.of_extends {f : (ι → Bool) → β} {ρ ρ' : PartialAssignment ι}
    (h : IsConstAfter f ρ) (hext : ρ'.Extends ρ) : IsConstAfter f ρ' := by
  obtain ⟨c, hc⟩ := isConstAfter_iff_forall_agrees.mp h
  exact isConstAfter_iff_forall_agrees.mpr ⟨c, fun x hx => hc x (hext.agrees hx)⟩

/-- Sequential composition law for constant collapse. -/
theorem isConstAfter_restrictFn_iff {f : (ι → Bool) → β} {ρ₁ ρ₂ : PartialAssignment ι} :
    IsConstAfter (restrictFn f ρ₁) ρ₂ ↔ IsConstAfter f (ρ₁.comp ρ₂) := by
  simp [IsConstAfter]

/-- Fixing every coordinate on which `f` depends forces `f` to a constant. -/
theorem isConstAfter_of_dependsOn_isSome {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) {ρ : PartialAssignment ι} (hS : ∀ i ∈ S, (ρ i).isSome) :
    IsConstAfter f ρ := by
  refine ⟨f (ρ.fill fun _ => false), fun x => ?_⟩
  refine dependsOn_restrictFn hf ρ fun i hi => ?_
  have hsome := hS i hi.1
  rw [hi.2] at hsome
  simp at hsome

/-- Over finitely many coordinates, `f` collapses to a constant under `ρ` iff the restricted
function has decision-tree complexity `0`. -/
theorem isConstAfter_iff_decisionTree_complexity_eq_zero [Finite ι] {f : (ι → Bool) → β}
    {ρ : PartialAssignment ι} :
    IsConstAfter f ρ ↔ DecisionTree.complexity (restrictFn f ρ) = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    exact Nat.le_zero.mp
      (DecisionTree.complexity_le_depth (t := DecisionTree.leaf c) fun x => (hc x).symm)
  · intro h0
    obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity (restrictFn f ρ)
    cases t with
    | leaf c => exact ⟨c, fun x => (ht x).symm⟩
    | node _ _ _ => simp [h0] at hd

end Cslib.Circuits.Boolean

/-! ### Decision-tree restriction bridge -/

namespace Cslib.DecisionTree

open Cslib.BitString

variable {ι β : Type*}

/-- Restricting a decision tree by the empty partial assignment leaves it unchanged. -/
@[simp] theorem restrict_empty (t : DecisionTree ι β) :
    t.restrict PartialAssignment.empty = t := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [restrict, ih₀, ih₁]

/-- **Decision-tree syntactic composition law**: restricting a decision tree sequentially by `ρ₁`
and `ρ₂` equals restricting it by `ρ₁.comp ρ₂`. -/
theorem restrict_comp (t : DecisionTree ι β) (ρ₁ ρ₂ : PartialAssignment ι) :
    (t.restrict ρ₁).restrict ρ₂ = t.restrict (ρ₁.comp ρ₂) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrict, PartialAssignment.comp_apply]
    cases h₁ : ρ₁ i with
    | some b => cases b <;> simp [ih₀, ih₁]
    | none =>
      simp only [restrict, Option.none_or]
      cases h₂ : ρ₂ i with
      | some b => cases b <;> simp [ih₀, ih₁]
      | none => simp [ih₀, ih₁]

/-- A restricted decision tree only queries coordinates left free by `ρ`. -/
theorem eq_none_of_mem_queries_restrict [DecidableEq ι] {ρ : PartialAssignment ι}
    {t : DecisionTree ι β} {x : ι → Bool} {i : ι} (hi : i ∈ (t.restrict ρ).queries x) :
    ρ i = none := by
  induction t with
  | leaf b => simp [restrict] at hi
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [restrict] at hi
    cases hρ : ρ j with
    | some b =>
      rw [hρ] at hi
      cases b
      · exact ih₀ (by simpa using hi)
      · exact ih₁ (by simpa using hi)
    | none =>
      rw [hρ] at hi
      simp only [queries_node, Finset.mem_insert] at hi
      rcases hi with rfl | hsub
      · exact hρ
      · cases hx : x j
        · rw [hx] at hsub
          exact ih₀ (by simpa using hsub)
        · rw [hx] at hsub
          exact ih₁ (by simpa using hsub)

/-- Finite-domain form of `eq_none_of_mem_queries_restrict`: queried variables lie in `ρ.free`. -/
theorem queries_restrict_subset_free [Fintype ι] [DecidableEq ι] (ρ : PartialAssignment ι)
    (t : DecisionTree ι β) (x : ι → Bool) : (t.restrict ρ).queries x ⊆ ρ.free :=
  fun _ hi => PartialAssignment.mem_free.mpr (eq_none_of_mem_queries_restrict hi)

end Cslib.DecisionTree

/-! ### De Morgan formula restriction composition bridge -/

namespace Cslib.Circuits.Formula

open Cslib.BitString

variable {n : ℕ}

private theorem mkNot_mkNot_of_const_or_simplified {F : Formula Boolean.signature n}
    (hF : (∃ b, F = const b) ∨ F.IsSimplified) : mkNot (mkNot F) = F := by
  rcases hF with ⟨b, rfl⟩ | hS
  · simp
  · cases hS <;> rfl

private theorem restrict_mkNot {F : Formula Boolean.signature n}
    (hF : (∃ b, F = const b) ∨ F.IsSimplified) (ρ : PartialAssignment (Fin n)) :
    (mkNot F).restrict ρ = mkNot (F.restrict ρ) := by
  rcases hF with ⟨b, rfl⟩ | hS
  · rfl
  · cases hS with
    | input i => rfl
    | not_input i =>
      exact (mkNot_mkNot_of_const_or_simplified (restrict_eq_const_or_isSimplified ρ _)).symm
    | and _ _ => rfl
    | or _ _ => rfl
    | not_and _ _ =>
      exact (mkNot_mkNot_of_const_or_simplified (restrict_eq_const_or_isSimplified ρ _)).symm
    | not_or _ _ =>
      exact (mkNot_mkNot_of_const_or_simplified (restrict_eq_const_or_isSimplified ρ _)).symm

private theorem restrict_mkAnd (F G : Formula Boolean.signature n)
    (ρ : PartialAssignment (Fin n)) :
    (mkAnd F G).restrict ρ = mkAnd (F.restrict ρ) (G.restrict ρ) := by
  rcases eq_const_or_constValue?_eq_none F with ⟨_ | _, rfl⟩ | hF <;>
    rcases eq_const_or_constValue?_eq_none G with ⟨_ | _, rfl⟩ | hG
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [mkAnd, hF, hG]

private theorem restrict_mkOr (F G : Formula Boolean.signature n)
    (ρ : PartialAssignment (Fin n)) :
    (mkOr F G).restrict ρ = mkOr (F.restrict ρ) (G.restrict ρ) := by
  rcases eq_const_or_constValue?_eq_none F with ⟨_ | _, rfl⟩ | hF <;>
    rcases eq_const_or_constValue?_eq_none G with ⟨_ | _, rfl⟩ | hG
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [mkOr, hF, hG]

/-- **De Morgan formula syntactic composition law**: restricting a formula sequentially by `ρ₁`
and `ρ₂` equals restricting it by `ρ₁.comp ρ₂`. -/
theorem restrict_comp (F : Formula Boolean.signature n)
    (ρ₁ ρ₂ : PartialAssignment (Fin n)) :
    (F.restrict ρ₁).restrict ρ₂ = F.restrict (ρ₁.comp ρ₂) := by
  induction F with
  | input i =>
    cases h₁ : ρ₁ i with
    | none => simp [h₁]
    | some b => simp [h₁]
  | gate op args ih =>
    cases op with
    | const b => rfl
    | not =>
      rw [gate_not_eq, restrict_not, restrict_not,
        restrict_mkNot (restrict_eq_const_or_isSimplified ρ₁ _) ρ₂, ih 0]
    | and =>
      rw [gate_and_eq, restrict_and, restrict_and, restrict_mkAnd, ih 0, ih 1]
    | or =>
      rw [gate_or_eq, restrict_or, restrict_or, restrict_mkOr, ih 0, ih 1]

/-- Restricting a De Morgan formula by the empty partial assignment is idempotent. -/
theorem restrict_empty_idem (F : Formula Boolean.signature n) :
    (F.restrict PartialAssignment.empty).restrict PartialAssignment.empty =
      F.restrict PartialAssignment.empty := by
  rw [restrict_comp, PartialAssignment.comp_empty]

end Cslib.Circuits.Formula

/-! ### CNF and DNF restriction bridges -/

namespace Cslib.Logic.PL

open Cslib.BitString

variable {V : Type*}

/-- Restricting a CNF formula by the empty partial assignment leaves it unchanged. -/
@[simp] theorem CNF.restrictBy_empty (φ : CNF V) :
    φ.restrictBy PartialAssignment.empty = φ := by
  unfold CNF.restrictBy
  have h1 :
      (φ.filter fun c =>
        decide (∀ l ∈ c, (PartialAssignment.empty : PartialAssignment V) l.1 ≠ some l.2)) = φ :=
    List.filter_eq_self.mpr fun _ _ => by simp
  rw [h1]
  exact (List.map_congr_left fun c _ => List.filter_eq_self.mpr fun _ _ => by simp).trans
    (List.map_id φ)

/-- **CNF syntactic composition law**: restricting a CNF formula sequentially by `ρ₁` and `ρ₂`
equals restricting it by `ρ₁.comp ρ₂`. -/
theorem CNF.restrictBy_comp (φ : CNF V) (ρ₁ ρ₂ : PartialAssignment V) :
    (φ.restrictBy ρ₁).restrictBy ρ₂ = φ.restrictBy (ρ₁.comp ρ₂) := by
  unfold CNF.restrictBy
  rw [List.filter_map, List.map_map]
  have hfilt :
      (φ.filter fun c => decide (∀ l ∈ c, ρ₁ l.1 ≠ some l.2)).filter
          ((fun c => decide (∀ l ∈ c, ρ₂ l.1 ≠ some l.2)) ∘
            List.filter fun l => decide (ρ₁ l.1 = none)) =
        φ.filter fun c => decide (∀ l ∈ c, (ρ₁.comp ρ₂) l.1 ≠ some l.2) := by
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [Function.comp_apply, decide_eq_true_eq, List.mem_filter, and_imp]
    simp only [PartialAssignment.comp_apply]
    constructor
    · rintro ⟨h₂, h₁⟩ l hl
      cases hρ₁ : ρ₁ l.1 with
      | none => simpa [hρ₁] using h₂ l hl hρ₁
      | some b => simpa [hρ₁] using h₁ l hl
    · intro h
      refine ⟨fun l hl hnone => ?_, fun l hl => ?_⟩
      · simpa [hnone] using h l hl
      · cases hρ₁ : ρ₁ l.1 with
        | none => simp
        | some b => simpa [hρ₁] using h l hl
  rw [hfilt]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, List.filter_filter]
  refine List.filter_congr fun l _ => ?_
  cases h₁ : ρ₁ l.1 <;> cases h₂ : ρ₂ l.1 <;> simp [h₁, h₂]

/-- Syntactic restriction of a DNF formula by a partial assignment `ρ`: terms falsified by `ρ`
(containing a literal `(v, b)` with `ρ v = some (!b)`) are dropped, and literals on variables
fixed by `ρ` are removed from the remaining terms. Dual to `CNF.restrictBy`
(`DNF.negate_restrictBy`). -/
@[expose] def DNF.restrictBy (φ : DNF V) (ρ : PartialAssignment V) : DNF V :=
  (φ.filter fun t => decide (∀ l ∈ t, ρ l.1 ≠ some (!l.2))).map
    (List.filter fun l => decide (ρ l.1 = none))

/-- Membership characterization of `DNF.restrictBy`. -/
@[simp] theorem DNF.mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V} {t : Term V} :
    t ∈ φ.restrictBy ρ ↔
      ∃ u ∈ φ, (∀ l ∈ u, ρ l.1 ≠ some (!l.2)) ∧ u.filter (fun l => decide (ρ l.1 = none)) = t := by
  simp [DNF.restrictBy, and_assoc]

/-- **De Morgan duality for restriction (DNF to CNF)**: negating a restricted DNF equals
restricting its negated CNF. -/
theorem DNF.negate_restrictBy (φ : DNF V) (ρ : PartialAssignment V) :
    (φ.restrictBy ρ).negate = φ.negate.restrictBy ρ := by
  unfold DNF.restrictBy CNF.restrictBy DNF.negate Term.negate
  rw [List.filter_map, List.map_map, List.map_map]
  congr 1
  · funext t
    simp [Function.comp_def, List.filter_map]
  · refine List.filter_congr fun t _ => ?_
    simp only [Function.comp_apply, decide_eq_decide, List.mem_map, forall_exists_index, and_imp]
    exact ⟨fun h _ a ha hEq => hEq ▸ h a ha, fun h a ha => h (a.1, !a.2) a ha rfl⟩

/-- **De Morgan duality for restriction (CNF to DNF)**: negating a restricted CNF equals
restricting its negated DNF. -/
theorem CNF.negate_restrictBy (φ : CNF V) (ρ : PartialAssignment V) :
    (φ.restrictBy ρ).negate = φ.negate.restrictBy ρ := by
  have h := DNF.negate_restrictBy φ.negate ρ
  rw [CNF.negate_negate] at h
  have := congrArg CNF.negate h
  simpa only [DNF.negate_negate] using this.symm

/-- **Semantic evaluation of `DNF.restrictBy`**: evaluating `φ.restrictBy ρ` on `x` equals
evaluating `φ` on `ρ.fill x`. -/
@[simp] theorem DNF.eval_restrictBy_fill (φ : DNF V) (ρ : PartialAssignment V) (x : V → Bool) :
    (φ.restrictBy ρ).eval x = φ.eval (ρ.fill x) := by
  have h := CNF.eval_restrictBy_fill (φ := φ.negate) (ρ := ρ) x
  rw [← DNF.negate_restrictBy, DNF.eval_negate, DNF.eval_negate] at h
  exact Bool.not_inj h

/-- Restricting a DNF formula by the empty partial assignment leaves it unchanged. -/
@[simp] theorem DNF.restrictBy_empty (φ : DNF V) :
    φ.restrictBy PartialAssignment.empty = φ := by
  have h := congrArg CNF.negate (DNF.negate_restrictBy φ PartialAssignment.empty)
  simpa [CNF.restrictBy_empty] using h

/-- **DNF syntactic composition law**: restricting a DNF sequentially by `ρ₁` and `ρ₂` equals
restricting it by `ρ₁.comp ρ₂`. -/
theorem DNF.restrictBy_comp (φ : DNF V) (ρ₁ ρ₂ : PartialAssignment V) :
    (φ.restrictBy ρ₁).restrictBy ρ₂ = φ.restrictBy (ρ₁.comp ρ₂) := by
  have h : ((φ.restrictBy ρ₁).restrictBy ρ₂).negate = (φ.restrictBy (ρ₁.comp ρ₂)).negate := by
    rw [DNF.negate_restrictBy, DNF.negate_restrictBy, DNF.negate_restrictBy, CNF.restrictBy_comp]
  have := congrArg CNF.negate h
  simpa only [DNF.negate_negate] using this

/-- Every literal remaining in `φ.restrictBy ρ` lies on a coordinate left free by `ρ`. -/
theorem DNF.eq_none_of_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V} {t : Term V}
    (ht : t ∈ φ.restrictBy ρ) {l : Literal V} (hl : l ∈ t) : ρ l.1 = none := by
  obtain ⟨u, -, -, rfl⟩ := DNF.mem_restrictBy.mp ht
  exact of_decide_eq_true (List.mem_filter.mp hl).2

/-- Restriction does not increase the number of terms in a DNF. -/
theorem DNF.length_restrictBy_le (φ : DNF V) (ρ : PartialAssignment V) :
    (φ.restrictBy ρ).length ≤ φ.length := by
  unfold DNF.restrictBy
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- Restriction does not increase term width in a DNF. -/
theorem DNF.length_le_of_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V} {k : ℕ}
    (hlen : ∀ t ∈ φ, t.length ≤ k) : ∀ t ∈ φ.restrictBy ρ, t.length ≤ k := by
  intro t ht
  obtain ⟨u, hu, -, rfl⟩ := DNF.mem_restrictBy.mp ht
  exact (List.length_filter_le _ _).trans (hlen u hu)

/-- Restriction preserves variable-nodup terms in a DNF. -/
theorem DNF.nodup_of_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V}
    (hnd : ∀ t ∈ φ, (t.map Prod.fst).Nodup) :
    ∀ t ∈ φ.restrictBy ρ, (t.map Prod.fst).Nodup := by
  intro t ht
  obtain ⟨u, hu, -, rfl⟩ := DNF.mem_restrictBy.mp ht
  exact ((List.filter_sublist (l := u)).map Prod.fst).nodup (hnd u hu)

/-- If restricting `φ` by `ρ` produces an empty surviving term, `φ` collapses to constant `true`. -/
theorem DNF.isConstAfter_of_nil_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V}
    (h : [] ∈ φ.restrictBy ρ) :
    Circuits.Boolean.IsConstAfter (fun x => φ.eval x) ρ :=
  ⟨true, fun x => by
    rw [Circuits.Boolean.restrictFn_apply, ← DNF.eval_restrictBy_fill]
    exact (DNF.eval_eq_true_iff x _).mpr ⟨[], h, rfl⟩⟩

end Cslib.Logic.PL
