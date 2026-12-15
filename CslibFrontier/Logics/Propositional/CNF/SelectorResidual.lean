/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Restrict
import Mathlib.Data.List.Count

/-!
# Anchored selector restrictions of a CNF

This family distinguishes partial selector assignments after restriction, even if the residual
clauses and literals are permuted and the variables are injectively relabelled. Negative literal
multiplicities identify the anchors, and the two polarities at each anchor determine its
selector's state.

The construction and counting argument are adapted from Ilakkuvaselvi Manoharan's
[verified selector family](https://github.com/ilakkmanoharan/LemmaPilot-evidence/blob/a4b6be7d065ab797dac7c3460eab0f260081fbc7/research/pnp-resolution-replay/SatRenamingCache.lean#L484).

## Main results

* `Cslib.Logic.PL.CNF.SelectorResidual.eq_of_renames`: two states with renaming-equivalent
  residuals are equal.
-/

public section

namespace Cslib.Logic.PL.CNF.SelectorResidual

/-- Variables of the anchored selector construction. Each selector has an anchor with a
distinguished negative multiplicity and a marker used to recover the selector's state. -/
inductive Vertex (n : Nat)
  | selector (i : Fin n)
  | anchor (i : Fin n)
  | marker (i : Fin n)
  | tag (i : Fin n) (j : Nat)
  | hub
  | conflictA
  | conflictB
  deriving DecidableEq

/-- A partial assignment of the designated selector variables. -/
abbrev State (n : Nat) := Fin n → Option Bool

private def pos {n : Nat} (v : Vertex n) : Literal (Vertex n) := (v, true)
private def neg {n : Nat} (v : Vertex n) : Literal (Vertex n) := (v, false)

private def tagCount {n : Nat} (i : Fin n) : Nat := 4 + 2 * i.val

private def tags {n : Nat} (i : Fin n) : CNF (Vertex n) :=
  (List.range (tagCount i)).map fun j => [neg (.anchor i), pos (.tag i j)]

private def stem {n : Nat} (i : Fin n) : Clause (Vertex n) := [pos .hub, pos (.anchor i)]

private def markerClause {n : Nat} (i : Fin n) (b : Bool) : Clause (Vertex n) :=
  [(.anchor i, !b), pos (.marker i)]

private def choice {n : Nat} (i : Fin n) (state : Option Bool) : CNF (Vertex n) :=
  match state with
  | none => [pos (.selector i) :: markerClause i false, neg (.selector i) :: markerClause i true]
  | some b => [markerClause i b]

private def block {n : Nat} (i : Fin n) (state : Option Bool) : CNF (Vertex n) :=
  (stem i :: tags i) ++ choice i state

private def bridge (n : Nat) : Clause (Vertex n) := [pos .hub, pos .conflictA]

private def core (n : Nat) : CNF (Vertex n) :=
  [[pos .conflictA, pos .conflictB], [pos .conflictA, neg .conflictB],
    [neg .conflictA, pos .conflictB], [neg .conflictA, neg .conflictB]]

private def expectedResidual {n : Nat} (s : State n) : CNF (Vertex n) :=
  (List.finRange n).flatMap (fun i => block i (s i)) ++ (bridge n :: core n)

private def assigned {n : Nat} (s : State n) : Vertex n → Option Bool
  | .selector i => s i
  | _ => none

/-- The residual of the anchored selector formula under a partial assignment of its selectors. -/
def residual {n : Nat} (s : State n) : CNF (Vertex n) :=
  (expectedResidual (fun _ => none)).restrictBy (assigned s)

private theorem residual_eq_expected {n : Nat} (s : State n) :
    residual s = expectedResidual s := by
  have fixedTags (i : Fin n) : (tags i).restrictBy (assigned s) = tags i := by
    have filter_all (xs : List Nat) : xs.filter (fun _ => true) = xs :=
      List.filter_eq_self.mpr fun _ _ => rfl
    simp [tags, CNF.restrictBy, assigned, pos, neg, List.filter_map, List.map_map,
      Function.comp_def, filter_all]
  have fixedStem (i : Fin n) : CNF.restrictBy [stem i] (assigned s) = [stem i] := by
    simp [CNF.restrictBy, stem, assigned, pos]
  have localChoice (i : Fin n) : (choice i none).restrictBy (assigned s) = choice i (s i) := by
    cases bit : s i with
    | none => simp [choice, markerClause, CNF.restrictBy, assigned, pos, neg, bit]
    | some b => cases b <;> simp [choice, markerClause, CNF.restrictBy, assigned, pos, neg, bit]
  have localBlock (i : Fin n) : (block i none).restrictBy (assigned s) = block i (s i) := by
    change CNF.restrictBy (([stem i] ++ tags i) ++ choice i none) (assigned s) =
      ([stem i] ++ tags i) ++ choice i (s i)
    simp only [CNF.restrictBy_append, fixedStem, fixedTags, localChoice]
  have blocks (indices : List (Fin n)) :
      CNF.restrictBy (indices.flatMap (fun i => block i none)) (assigned s) =
        indices.flatMap (fun i => block i (s i)) := by
    induction indices with
    | nil => rfl
    | cons i indices ih => simp only [List.flatMap_cons, CNF.restrictBy_append, localBlock, ih]
  rw [residual, expectedResidual, expectedResidual, CNF.restrictBy_append, blocks]
  simp [CNF.restrictBy, bridge, core, assigned, pos, neg]

private def degree {n : Nat} (f : CNF (Vertex n)) (l : Literal (Vertex n)) : Nat :=
  (f.map (List.count l)).sum

private theorem degreeCons {n : Nat} (l : Literal (Vertex n)) (c : Clause (Vertex n))
    (f : CNF (Vertex n)) :
    degree (c :: f) l = c.count l + degree f l := rfl

private theorem degreeAppend {n : Nat} (l : Literal (Vertex n)) (f g : CNF (Vertex n)) :
    degree (f ++ g) l = degree f l + degree g l := by
  simp [degree, List.map_append, List.sum_append]

private theorem degreeFlatMap {n : Nat} {α : Type} (l : Literal (Vertex n)) (xs : List α)
    (f : α → CNF (Vertex n)) :
    degree (xs.flatMap f) l = (xs.map fun x => degree (f x) l).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, degreeAppend, ih, List.map_cons, List.sum_cons]

private theorem sumSingle {α : Type} [DecidableEq α] (xs : List α) (unique : xs.Nodup)
    (i : α) (weight : Nat) :
    (xs.map fun j => if j = i then weight else 0).sum = if i ∈ xs then weight else 0 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
      by_cases eq : j = i
      · subst j
        simp [ih tail, fresh]
      · simp [ih tail, eq, Ne.symm eq]

private theorem tagNegDegree {n : Nat} (i : Fin n) (v : Vertex n) :
    degree (tags i) (neg v) = if v = .anchor i then tagCount i else 0 := by
  have each (rows : List Nat) :
      degree (rows.map fun j => [neg (.anchor i), pos (.tag i j)]) (neg v) =
        if v = .anchor i then rows.length else 0 := by
    induction rows with
    | nil => simp [degree]
    | cons j rows ih =>
        by_cases eq : v = .anchor i
        · subst v
          have prev : degree (rows.map fun k => [neg (.anchor i), pos (.tag i k)])
              (neg (.anchor i)) = rows.length := by simpa using ih
          have k : [neg (.anchor i), pos (.tag i j)].count (neg (.anchor i)) = 1 := by
            simp [neg, pos]
          rw [List.map_cons, degreeCons, k, prev]
          simp [Nat.add_comm]
        · simp only [List.map_cons, degreeCons, ih, ite_eq_right eq, List.length_cons]
          have k : [neg (.anchor i), pos (.tag i j)].count (neg v) = 0 := by
            simp [neg, pos, Ne.symm eq]
          omega
  simpa [tags] using each (List.range (tagCount i))

private theorem tagAnchorPosDegree {n : Nat} (i j : Fin n) :
    degree (tags i) (pos (.anchor j)) = 0 := by
  have each (rows : List Nat) :
      degree (rows.map fun k => [neg (.anchor i), pos (.tag i k)]) (pos (.anchor j)) = 0 := by
    induction rows with
    | nil => rfl
    | cons k rows ih =>
        rw [List.map_cons, degreeCons, ih]
        simp [neg, pos]
  exact each _

private def extraNeg : Option Bool → Nat
  | some false => 0
  | _ => 1

private def extraPos : Option Bool → Nat
  | some true => 0
  | _ => 1

private def undecided : Option Bool → Nat
  | none => 1
  | some _ => 0

private theorem blockNegDegree {n : Nat} (i : Fin n) (v : Vertex n) (s : Option Bool) :
    degree (block i s) (neg v) =
      if v = .anchor i then tagCount i + extraNeg s
      else if v = .selector i then undecided s else 0 := by
  unfold block
  rw [degreeAppend, degreeCons, tagNegDegree]
  have stemZero : (stem i).count (neg v) = 0 := by simp [stem, neg, pos]
  rw [stemZero, Nat.zero_add]
  have chosen :
      degree (choice i s) (neg v) =
        if v = .anchor i then extraNeg s else if v = .selector i then undecided s else 0 := by
    have index_eq (j : Fin n) : i = j ↔ j = i := eq_comm
    cases s with
    | none =>
        cases v <;> simp [degree, choice, markerClause, neg, pos, List.count_cons,
          extraNeg, undecided, index_eq]
    | some b =>
        cases b <;> cases v <;> simp [degree, choice, markerClause, neg, pos, List.count_cons,
          extraNeg, undecided, index_eq]
  rw [chosen]
  by_cases h : v = .anchor i <;> simp [h]

private theorem blockAnchorPosDegree {n : Nat} (i j : Fin n) (s : Option Bool) :
    degree (block i s) (pos (.anchor j)) = if i = j then 1 + extraPos s else 0 := by
  unfold block
  rw [degreeAppend, degreeCons, tagAnchorPosDegree, Nat.add_zero]
  have base : (stem i).count (pos (.anchor j)) = if i = j then 1 else 0 := by
    simp [stem, List.count_cons, pos]
  have chosen : degree (choice i s) (pos (.anchor j)) = if i = j then extraPos s else 0 := by
    cases s with
    | none => simp [choice, markerClause, degree, extraPos, List.count_cons, pos, neg]
    | some b =>
        cases b <;> simp [choice, markerClause, degree, extraPos, List.count_cons, pos]
  simp [base, chosen]
  split <;> simp_all

private theorem tailNegBound {n : Nat} (v : Vertex n) :
    degree (bridge n :: core n) (neg v) ≤ 2 := by
  cases v <;> simp [degree, bridge, core, pos, neg]

private theorem anchorNeg {n : Nat} (s : State n) (i : Fin n) :
    degree (expectedResidual s) (neg (.anchor i)) = tagCount i + extraNeg (s i) := by
  have tail : degree (bridge n :: core n) (neg (.anchor i)) = 0 := by
    simp [degree, bridge, core, pos, neg]
  unfold expectedResidual
  rw [degreeAppend, tail, Nat.add_zero, degreeFlatMap]
  have reduce (j : Fin n) : degree (block j (s j)) (neg (.anchor i)) =
      if j = i then tagCount i + extraNeg (s i) else 0 := by
    rw [blockNegDegree]
    by_cases same : j = i
    · subst j
      simp
    · simp [same, Ne.symm same]
  simp only [reduce]
  simpa [List.mem_finRange] using sumSingle (List.finRange n) (List.nodup_finRange n)
    i (tagCount i + extraNeg (s i))

private theorem anchorPos {n : Nat} (s : State n) (i : Fin n) :
    degree (expectedResidual s) (pos (.anchor i)) = 1 + extraPos (s i) := by
  have tail : degree (bridge n :: core n) (pos (.anchor i)) = 0 := by
    simp [degree, bridge, core, pos, neg]
  unfold expectedResidual
  rw [degreeAppend, tail, Nat.add_zero, degreeFlatMap]
  have reduce (j : Fin n) : degree (block j (s j)) (pos (.anchor i)) =
      if j = i then 1 + extraPos (s i) else 0 := by
    rw [blockAnchorPosDegree]
    by_cases same : j = i <;> simp [same]
  simp only [reduce]
  simpa [List.mem_finRange] using sumSingle (List.finRange n) (List.nodup_finRange n)
    i (1 + extraPos (s i))

private theorem notAnchorSmall {n : Nat} (s : State n) (v : Vertex n)
    (notAnchor : ∀ i, v ≠ .anchor i) :
    degree (expectedResidual s) (neg v) ≤ 2 := by
  unfold expectedResidual
  rw [degreeAppend, degreeFlatMap]
  have zeroWhen (notSelector : ∀ i, v ≠ .selector i) :
      (List.map (fun x => degree (block x (s x)) (neg v)) (List.finRange n)).sum = 0 := by
    simp only [blockNegDegree, ite_eq_right (notAnchor _), ite_eq_right (notSelector _)]
    simp
  cases v with
  | selector i =>
      have tail : degree (bridge n :: core n) (neg (.selector i)) = 0 := by
        simp [degree, bridge, core, pos, neg]
      rw [tail, Nat.add_zero]
      have reduce (j : Fin n) :
          degree (block j (s j)) (neg (.selector i)) = if j = i then undecided (s i) else 0 := by
        rw [blockNegDegree]
        by_cases same : j = i
        · subst j
          simp
        · simp [same, Ne.symm same]
      simp only [reduce]
      have count := sumSingle (List.finRange n) (List.nodup_finRange n) i (undecided (s i))
      simp only [List.mem_finRange, ite_true] at count
      rw [count]
      cases s i <;> simp [undecided]
  | anchor i => exact False.elim (notAnchor i rfl)
  | marker _ | tag _ _ | hub | conflictA | conflictB =>
      rw [zeroWhen (by simp), Nat.zero_add]
      exact tailNegBound _

/-- An injective variable relabeling, followed by permutation of clauses and by a
permutation of literals within every clause. Both permutations retain multiplicities. -/
def Renames {V : Type*} (f g : CNF V) : Prop :=
  ∃ r : V → V, Function.Injective r ∧ ∃ ordered : CNF V,
    (f.relabel r).Perm ordered ∧ List.Forall₂ List.Perm ordered g

private theorem flatten_perm_of_forall₂ {V : Type*} {f g : CNF V}
    (order : List.Forall₂ List.Perm f g) : f.flatten.Perm g.flatten := by
  induction order with
  | nil => exact .nil
  | cons head _ tail => exact .append head tail

private theorem flatten_relabel {V : Type*} (f : CNF V) (r : V → V) :
    (f.relabel r).flatten = f.flatten.map (fun l => (r l.1, l.2)) := by
  have clause (c : Clause V) : c.relabel r = c.map (fun l => (r l.1, l.2)) := by
    rfl
  rw [CNF.relabel, List.map_flatten]
  exact congrArg List.flatten (List.map_congr_left fun c _ => clause c)

/-- Matching residuals under an injective relabeling and reordering forces the selector
assignments to agree. -/
theorem eq_of_renames {n : Nat} {s t : State n}
    (iso : Renames (residual s) (residual t)) : s = t := by
  obtain ⟨r, inj, ordered, outer, inner⟩ := iso
  have perm := outer.flatten.trans (flatten_perm_of_forall₂ inner)
  rw [flatten_relabel, residual_eq_expected, residual_eq_expected] at perm
  have relabel_injective : Function.Injective (fun l : Literal (Vertex n) => (r l.1, l.2)) := by
    intro a b h
    change (r a.1, a.2) = (r b.1, b.2) at h
    exact Prod.ext (inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have preserved (v : Vertex n) (sign : Bool) :
      degree (expectedResidual s) (v, sign) = degree (expectedResidual t) (r v, sign) := by
    have count := perm.count_eq (r v, sign)
    rw [List.count_map_of_injective _ _ relabel_injective (v, sign)] at count
    simpa only [degree, List.count_flatten] using count
  funext i
  have negative := preserved (.anchor i) false
  change degree (expectedResidual s) (neg (.anchor i)) =
    degree (expectedResidual t) (neg (r (.anchor i))) at negative
  have identified : ∃ j, r (.anchor i) = .anchor j := by
    classical
    apply Classical.byContradiction
    intro no
    have small := notAnchorSmall t (r (.anchor i)) (fun j eq => no ⟨j, eq⟩)
    rw [← negative, anchorNeg] at small
    simp [tagCount] at small
    omega
  obtain ⟨j, atAnchor⟩ := identified
  rw [atAnchor, anchorNeg, anchorNeg] at negative
  have bitLe (state : Option Bool) : extraNeg state ≤ 1 := by
    cases state with
    | none => decide
    | some b => cases b <;> decide
  have ij : i = j := by
    apply Fin.ext
    have first := bitLe (s i)
    have second := bitLe (t j)
    unfold tagCount at negative
    omega
  subst j
  have positive := preserved (.anchor i) true
  change degree (expectedResidual s) (pos (.anchor i)) =
    degree (expectedResidual t) (pos (r (.anchor i))) at positive
  rw [atAnchor, anchorPos, anchorPos] at positive
  have matchNeg : extraNeg (s i) = extraNeg (t i) := by omega
  have matchPos : extraPos (s i) = extraPos (t i) := by omega
  cases left : s i with
  | none =>
      cases right : t i with
      | none => rfl
      | some b => cases b <;> simp_all [extraNeg, extraPos]
  | some b =>
      cases right : t i with
      | none => cases b <;> simp_all [extraNeg, extraPos]
      | some c => cases b <;> cases c <;> simp_all [extraNeg, extraPos]

/-- The two-selector residual with both selectors false cannot be relabeled to the
residual with the second selector true. -/
example : ¬ Renames (residual (fun _ : Fin 2 => some false))
    (residual (fun i : Fin 2 => some (i == 1))) := by
  intro h
  have second := congrFun (eq_of_renames h) (1 : Fin 2)
  simp at second

end Cslib.Logic.PL.CNF.SelectorResidual
