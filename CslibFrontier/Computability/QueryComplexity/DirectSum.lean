/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.CompositionLowerBound
public import CslibFrontier.Computability.QueryComplexity.Randomized.Promise
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Computability.DecisionTree.Truncate
import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost

/-!
# Direct Sum Theorems for Deterministic and Randomized Decision Trees

This file proves the deterministic and bounded-error randomized direct sum theorems for decision
tree complexity of arbitrary (possibly partial) search relations, following Jain, Klauck, and
Santha [JainKlauckSantha2010] (locators follow `arXiv:1004.0105v1`).

A relation `R : (ι → Bool) → β → Prop` is evaluated on its domain `{x | ∃ y, R x y}` via its
totalization `Cslib.QueryComplexity.totalizeRel`, which accepts every output outside the domain.
Deterministic complexity is expressed directly through `Cslib.DecisionTree.relComplexity`, while
bounded-error randomized complexity `Cslib.QueryComplexity.relRandComplexity` specializes
`Cslib.RandomizedCost.simplexComplexity` to `Cslib.DecisionTree.randomizedCost` (inheriting Yao's
minimax principle directly).

## Main definitions

* `Cslib.QueryComplexity.totalizeRel`: totalization `(∃ y', R x y') → R x y` of a partial relation.
* `Cslib.QueryComplexity.relProj`: `j`-th coordinate projection of a multi-block relation.
* `Cslib.QueryComplexity.IsCoordIndependent`: multi-block relations whose `j`-th projection depends
  only on the `j`-th input block.
* `Cslib.QueryComplexity.tensorRel`: `J`-fold tensor power `R^{⊗ J}` on `J × ι → Bool`.
* `Cslib.QueryComplexity.relRandComplexity`: bounded-error randomized query complexity `R_ε(R)`.

## Main results

* `Cslib.QueryComplexity.sum_relComplexity_relProj_le`: additive deterministic direct sum
  `∑ j, D(R^{(j)}) ≤ D(R)` for coordinate-independent relations.
* `Cslib.QueryComplexity.relComplexity_tensorRel`: exact deterministic direct sum
  `D(R^{⊗ J}) = |J| · D(R)` for tensor powers of arbitrary relations.
* `Cslib.DecisionTree.complexity_tensor`: exact deterministic direct sum `D(f^{⊗ J}) = |J| · D(f)`
  for total functions.
* `Cslib.QueryComplexity.le_relRandComplexity_tensorRel`: randomized direct sum
  `δ² · |J| · R_{ε / (1 - δ) + δ}(R) ≤ R_ε(R^{⊗ J})` for arbitrary relations and `0 < δ < 1`.
* `Cslib.QueryComplexity.le_randomizedComplexity_tensor` and
  `Cslib.QueryComplexity.le_randomizedComplexityOn_tensor`: specializations to total and promise
  functions.

## References

* [R. Jain, H. Klauck, M. Santha, *Optimal Direct Sum Results for Deterministic and Randomized
  Decision Tree Complexity*][JainKlauckSantha2010]
-/

public section

open scoped NNReal

namespace Cslib.QueryComplexity

open Convexity DecisionTree

/-! ## Multi-block relations and relational randomized complexity -/

section Definitions

variable {J ι β X : Type*}

/-- Totalization of a partial relation `R`: outside the domain `{x | ∃ y, R x y}`, every output is
accepted. -/
@[expose] def totalizeRel (R : X → β → Prop) : X → β → Prop :=
  fun x y => (∃ y', R x y') → R x y

@[simp]
private theorem totalizeRel_graph (f : X → β) :
    totalizeRel (fun x y => y = f x) = fun x y => y = f x := by
  ext x y
  exact ⟨fun h => h ⟨f x, rfl⟩, fun h _ => h⟩

/-- The `j`-th output projection `R^{(j)}` of a multi-block relation `R`. -/
@[expose] def relProj (R : (J × ι → Bool) → (J → β) → Prop) (j : J) : (J × ι → Bool) → β → Prop :=
  fun x y => ∃ ys : J → β, ys j = y ∧ R x ys

/-- A multi-block relation `R` is coordinate-independent if each output projection `relProj R j`
depends only on the `j`-th input block `fun i => x (j, i)`. -/
@[expose] def IsCoordIndependent (R : (J × ι → Bool) → (J → β) → Prop) : Prop :=
  ∀ (j : J) (x x' : J × ι → Bool), (∀ i, x (j, i) = x' (j, i)) →
    ∀ y : β, relProj R j x y ↔ relProj R j x' y

/-- The `J`-fold tensor power `R^{⊗ J}` of a relation `R : (ι → Bool) → β → Prop`, indexed over
`J × ι → Bool`. -/
@[expose] def tensorRel (R : (ι → Bool) → β → Prop) (J : Type*) : (J × ι → Bool) → (J → β) → Prop :=
  fun x ys => ∀ j : J, R (fun i => x (j, i)) (ys j)

private theorem tensorRel_graph (f : (ι → Bool) → β) (J : Type*) :
    tensorRel (fun x y => y = f x) J =
      fun (x : J × ι → Bool) (ys : J → β) => ys = fun j => f fun i => x (j, i) := by
  ext
  exact funext_iff.symm

/-- Bounded-error randomized decision tree complexity `R_ε(R)` of a relation `R`, requiring error
probability at most `ε` on every input in the domain of `R`. -/
@[expose] noncomputable def relRandComplexity (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) : ℕ :=
  (DecisionTree.randomizedCost ι β).simplexComplexity ε (totalizeRel R)

/-- For a total function `f`, `relRandComplexity` of its graph agrees with
`randomizedComplexity`. -/
@[simp]
theorem relRandComplexity_graph [Finite ι] (ε : ℝ≥0) (f : (ι → Bool) → β) :
    relRandComplexity ε (fun x y => y = f x) = randomizedComplexity ε f := by
  simp [relRandComplexity, randomizedComplexity,
    RandomizedCost.simplexComplexity, DecisionTree.randomizedCost]

/-- For a promise function `(P, f)`, `relRandComplexity` of `fun x y => x ∈ P ∧ y = f x` agrees
with `randomizedComplexityOn`. -/
theorem relRandComplexity_promise [Finite ι] (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    relRandComplexity ε (fun x y => x ∈ P ∧ y = f x) = randomizedComplexityOn ε P f := by
  have htot : totalizeRel (fun x y => x ∈ P ∧ y = f x) = fun x y => x ∈ P → y = f x := by
    ext x y
    exact ⟨fun h hx => (h ⟨f x, hx, rfl⟩).right, fun h ⟨_, hx, _⟩ => ⟨hx, h hx⟩⟩
  simp only [relRandComplexity, htot, randomizedComplexityOn, RandomizedCost.simplexComplexity]

private theorem exists_solves_totalizeRel [Finite ι] [Nonempty β] (R : (ι → Bool) → β → Prop) :
    ∃ t : DecisionTree ι β, ∀ x, totalizeRel R x (t.eval x) := by
  classical
  have := Fintype.ofFinite ι
  let g : (ι → Bool) → β := fun x =>
    if h : ∃ y, R x y then h.choose else Classical.arbitrary β
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes g
  refine ⟨t, fun x hx => ?_⟩
  rw [ht x]
  dsimp only [g]
  split_ifs
  exact hx.choose_spec

end Definitions

/-! ## Deterministic direct sum theorems -/

section Deterministic

variable {J ι β : Type*}

private theorem depth_prune_le [DecidableEq ι] (t : DecisionTree ι β)
    (ρ : BitString.PartialAssignment ι) : (t.prune ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf _ => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b <;> simp only [DecisionTree.prune, hρ, DecisionTree.depth_node]
      · exact (ih₀ ρ).trans ((Nat.le_max_left _ _).trans (Nat.le_succ _))
      · exact (ih₁ ρ).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))
    | none =>
      simp only [DecisionTree.prune, hρ, DecisionTree.depth_node]
      exact Nat.succ_le_succ (max_le_max (ih₀ _) (ih₁ _))

/-- Minimum-depth projection of a multi-block decision tree onto block `j`: queries outside block
`j` select whichever child has smaller projected depth. -/
private def projTree [DecidableEq J] : DecisionTree (J × ι) (J → β) → J → DecisionTree ι β
  | .leaf b, j => .leaf (b j)
  | .node (i, p) t₀ t₁, j =>
      if i = j then .node p (projTree t₀ j) (projTree t₁ j)
      else if (projTree t₀ j).depth ≤ (projTree t₁ j).depth then projTree t₀ j else projTree t₁ j

private theorem sum_depth_projTree_le [Fintype J] [DecidableEq J]
    (t : DecisionTree (J × ι) (J → β)) :
    ∑ j : J, (projTree t j).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [projTree]
  | node ip t₀ t₁ ih₀ ih₁ =>
    obtain ⟨i, p⟩ := ip
    have hbranch (s : DecisionTree (J × ι) (J → β))
        (hsi : (projTree (.node (i, p) t₀ t₁) i).depth ≤ (projTree s i).depth + 1)
        (hs : s.depth ≤ max t₀.depth t₁.depth)
        (hih : ∑ j : J, (projTree s j).depth ≤ s.depth)
        (hother : ∀ j, j ≠ i → (projTree (.node (i, p) t₀ t₁) j).depth ≤ (projTree s j).depth) :
        ∑ j : J, (projTree (.node (i, p) t₀ t₁) j).depth ≤
          (DecisionTree.node (i, p) t₀ t₁).depth := by
      calc ∑ j : J, (projTree (.node (i, p) t₀ t₁) j).depth
          ≤ ∑ j : J, ((projTree s j).depth + if j = i then 1 else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hji
            · exact hji ▸ hsi
            · simpa using hother j hji
        _ = (∑ j : J, (projTree s j).depth) + 1 := by simp [Finset.sum_add_distrib]
        _ ≤ max t₀.depth t₁.depth + 1 := Nat.add_le_add_right (hih.trans hs) 1
    have hother (s : DecisionTree (J × ι) (J → β))
        (hmin : ∀ j, min (projTree t₀ j).depth (projTree t₁ j).depth ≤ (projTree s j).depth)
        (j : J) (hji : j ≠ i) :
        (projTree (.node (i, p) t₀ t₁) j).depth ≤ (projTree s j).depth := by
      simp only [projTree, hji.symm, ↓reduceIte]
      split_ifs with hle <;> exact (by omega : _ ≤ min _ _).trans (hmin j)
    by_cases h : (projTree t₀ i).depth ≤ (projTree t₁ i).depth
    · exact hbranch t₁ (by simp [projTree, h]) (le_max_right _ _) ih₁
        (hother t₁ fun _ => min_le_right _ _)
    · exact hbranch t₀ (by simp [projTree]; omega) (le_max_left _ _) ih₀
        (hother t₀ fun _ => min_le_left _ _)

private theorem exists_eval_projTree_eq [DecidableEq J] [DecidableEq ι]
    {A : Finset (J × ι)} {t : DecisionTree (J × ι) (J → β)}
    (ht : t.QueriesDistinctFrom A) (j : J) (xj : ι → Bool) :
    ∃ x : J × ι → Bool, (∀ q, x (j, q) = xj q) ∧ (projTree t j).eval xj = t.eval x j := by
  induction t generalizing A with
  | leaf _ => exact ⟨fun pt => xj pt.snd, fun _ => rfl, rfl⟩
  | node ip t₀ t₁ ih₀ ih₁ =>
    obtain ⟨i, p⟩ := ip
    obtain ⟨_, ht₀, ht₁⟩ := ht
    have hpick (b : Bool) (hij : i ≠ j) :
        let s := cond b t₁ t₀
        (∃ x : J × ι → Bool, (∀ q, x (j, q) = xj q) ∧ (projTree s j).eval xj = s.eval x j) →
          s.QueriesDistinctFrom (insert (i, p) A) →
          ∃ x : J × ι → Bool, (∀ q, x (j, q) = xj q) ∧
            (projTree s j).eval xj = (DecisionTree.node (i, p) t₀ t₁).eval x j := by
      intro s ⟨x, hx, hev⟩ hs
      refine ⟨Function.update x (i, p) b, fun q => ?_, ?_⟩
      · rw [Function.update_of_ne fun h => hij (congrArg Prod.fst h).symm, hx]
      · have hsame : s.eval (Function.update x (i, p) b) = s.eval x :=
          s.eval_eq_of_forall_mem_queries fun r hr => Function.update_of_ne
            (fun h => hs.notMem_queries x (by simpa [h] using hr)
              (Finset.mem_insert_self _ _)) b x
        cases b <;> simp_all [s]
    by_cases hij : i = j
    · subst hij
      cases hxp : xj p
      · obtain ⟨x, hx, hev⟩ := ih₀ ht₀
        exact ⟨x, hx, by simp [projTree, hxp, hx p, hev]⟩
      · obtain ⟨x, hx, hev⟩ := ih₁ ht₁
        exact ⟨x, hx, by simp [projTree, hxp, hx p, hev]⟩
    · simp only [projTree, hij, ↓reduceIte]
      split_ifs
      · exact hpick false hij (ih₀ ht₀) ht₀
      · exact hpick true hij (ih₁ ht₁) ht₁

/-- **Deterministic direct sum theorem for coordinate-independent relations**
[JainKlauckSantha2010, Section 3, Theorem 1 (p. 3)]: for every coordinate-independent multi-block
relation `R`, the query complexity of `R` is at least the sum of the query complexities of its
output projections. -/
theorem sum_relComplexity_relProj_le [Fintype J]
    {R : (J × ι → Bool) → (J → β) → Prop} (hR : IsCoordIndependent R) :
    ∑ j : J, DecisionTree.relComplexity (totalizeRel (relProj R j)) ≤
      DecisionTree.relComplexity (totalizeRel R) := by
  classical
  refine DecisionTree.le_relComplexity fun t ht => ?_
  let t' := t.prune BitString.PartialAssignment.empty
  have ht'_dist : t'.QueriesDistinct :=
    DecisionTree.queriesDistinctFrom_prune (fun _ h => absurd h (Finset.notMem_empty _)) t
  have hj_le (j : J) :
      DecisionTree.relComplexity (totalizeRel (relProj R j)) ≤ ((projTree t' j).depth : ℕ∞) := by
    let sj : DecisionTree (J × ι) β := (projTree t' j).mapQueries fun q => (j, q)
    have hsj : sj.Solves (totalizeRel (relProj R j)) := fun z hz => by
      obtain ⟨x, hx, hev⟩ := exists_eval_projTree_eq ht'_dist j (fun q => z (j, q))
      have hz' : ∃ y', relProj R j x y' := by
        obtain ⟨y', hy'⟩ := hz
        exact ⟨y', (hR j z x (fun q => (hx q).symm) y').mp hy'⟩
      have hRx : ∃ ys, R x ys := by
        obtain ⟨_, ys, -, h⟩ := hz'
        exact ⟨ys, h⟩
      refine (hR j x z hx _).mp ⟨t.eval x, ?_, ht x hRx⟩
      have hprune : t'.eval x = t.eval x :=
        t.eval_prune_of_agrees BitString.PartialAssignment.empty
          (BitString.PartialAssignment.agrees_empty x)
      rw [← hprune, ← hev]
      exact (DecisionTree.eval_mapQueries _ _ _).symm
    simpa [sj, DecisionTree.depth_mapQueries] using DecisionTree.relComplexity_le_of_solves hsj
  calc ∑ j : J, DecisionTree.relComplexity (totalizeRel (relProj R j))
      ≤ ∑ j : J, ((projTree t' j).depth : ℕ∞) := Finset.sum_le_sum fun j _ => hj_le j
    _ = ((∑ j : J, (projTree t' j).depth : ℕ) : ℕ∞) := (Nat.cast_sum _ _).symm
    _ ≤ (t.depth : ℕ∞) :=
        Nat.cast_le.mpr ((sum_depth_projTree_le t').trans (depth_prune_le t _))

/-- Prune a multi-block tree to branches reachable from a product `∏ j, S j` of nonempty sets. -/
private noncomputable def pruneToProduct [DecidableEq J] :
    DecisionTree (J × ι) (J → β) → (J → Set (ι → Bool)) → DecisionTree (J × ι) (J → β)
  | .leaf b, _ => .leaf b
  | .node (j, p) t₀ t₁, S =>
      open Classical in
      let S₀ := Function.update S j {x ∈ S j | x p = false}
      let S₁ := Function.update S j {x ∈ S j | x p = true}
      if (S₀ j).Nonempty then
        if (S₁ j).Nonempty then .node (j, p) (pruneToProduct t₀ S₀) (pruneToProduct t₁ S₁)
        else pruneToProduct t₀ S₀
      else pruneToProduct t₁ S₁

private theorem depth_pruneToProduct_le [DecidableEq J] (t : DecisionTree (J × ι) (J → β))
    (S : J → Set (ι → Bool)) : (pruneToProduct t S).depth ≤ t.depth := by
  classical
  induction t generalizing S with
  | leaf _ => exact le_rfl
  | node jp t₀ t₁ ih₀ ih₁ =>
    obtain ⟨j, p⟩ := jp
    simp only [pruneToProduct]
    split_ifs
    · exact Nat.succ_le_succ (max_le_max (ih₀ _) (ih₁ _))
    · exact ((ih₀ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
    · exact ((ih₁ _).trans (le_max_right _ _)).trans (Nat.le_succ _)

private theorem exists_eval_pruneToProduct [DecidableEq J] (t : DecisionTree (J × ι) (J → β))
    (S : J → Set (ι → Bool)) (hS : ∀ i, (S i).Nonempty) (z : J × ι → Bool) :
    ∃ x : J → ι → Bool, (∀ i, x i ∈ S i) ∧
      (∀ i, (fun q => z (i, q)) ∈ S i → x i = fun q => z (i, q)) ∧
      (pruneToProduct t S).eval z = t.eval (Function.uncurry x) := by
  classical
  induction t generalizing S with
  | leaf _ =>
    refine ⟨fun i => if (fun q => z (i, q)) ∈ S i then fun q => z (i, q) else (hS i).choose,
      fun i => by dsimp only; split_ifs with hi <;> [exact hi; exact (hS i).choose_spec],
      fun i hi => by simp [hi], rfl⟩
  | node jp t₀ t₁ ih₀ ih₁ =>
    obtain ⟨j, p⟩ := jp
    let S_ (b : Bool) : J → Set (ι → Bool) := Function.update S j {x ∈ S j | x p = b}
    have hstep (b : Bool) (hb : (S_ b j).Nonempty)
        (ih : ∀ T, (∀ i, (T i).Nonempty) → ∃ x : J → ι → Bool, (∀ i, x i ∈ T i) ∧
          (∀ i, (fun q => z (i, q)) ∈ T i → x i = fun q => z (i, q)) ∧
          (pruneToProduct (cond b t₁ t₀) T).eval z = (cond b t₁ t₀).eval (Function.uncurry x))
        (hz : (fun q => z (j, q)) ∈ S j → z (j, p) = b) :
        ∃ x : J → ι → Bool, (∀ i, x i ∈ S i) ∧
          (∀ i, (fun q => z (i, q)) ∈ S i → x i = fun q => z (i, q)) ∧
          (pruneToProduct (cond b t₁ t₀) (S_ b)).eval z =
            (DecisionTree.node (j, p) t₀ t₁).eval (Function.uncurry x) := by
      have hne (i : J) : (S_ b i).Nonempty := by
        rcases eq_or_ne i j with rfl | hij <;> [exact hb; simpa [S_, hij] using hS i]
      obtain ⟨x, hxS, hxeq, hev⟩ := ih (S_ b) hne
      have hxj : x j ∈ S j ∧ x j p = b := by simpa [S_] using hxS j
      refine ⟨x, fun i => ?_, fun i hi => hxeq i ?_, by
        cases b <;> simpa [Function.uncurry, hxj.2] using hev⟩
      · rcases eq_or_ne i j with rfl | hij <;> [exact hxj.1; simpa [S_, hij] using hxS i]
      · rcases eq_or_ne i j with rfl | hij <;> [simp [S_, hi, hz hi]; simpa [S_, hij] using hi]
    dsimp only [pruneToProduct]
    split_ifs with h0 h1
    · cases hzp : z (j, p)
      · simpa [hzp] using hstep false h0 ih₀ fun _ => hzp
      · simpa [hzp] using hstep true h1 ih₁ fun _ => hzp
    · refine hstep false h0 ih₀ fun hz => ?_
      cases hzp : z (j, p)
      · rfl
      · exact absurd ⟨fun q => z (j, q), by simp [hz, hzp]⟩ h1
    · have h1 : (S_ true j).Nonempty := by
        obtain ⟨w, hw⟩ := hS j
        cases hwp : w p
        · exact absurd ⟨w, by simp [hw, hwp]⟩ h0
        · exact ⟨w, by simp [S_, hw, hwp]⟩
      refine hstep true h1 ih₁ fun hz => ?_
      cases hzp : z (j, p)
      · exact absurd ⟨fun q => z (j, q), by simp [hz, hzp]⟩ h0
      · rfl

private theorem relComplexity_tensorRel_le [Fintype J] [Nonempty β]
    (R : (ι → Bool) → β → Prop) :
    DecisionTree.relComplexity (totalizeRel (tensorRel R J)) ≤
      Fintype.card J * DecisionTree.relComplexity (totalizeRel R) := by
  classical
  by_cases hJ : IsEmpty J
  · have hs : (DecisionTree.leaf fun _ : J => Classical.arbitrary β).Solves
        (totalizeRel (tensorRel R J)) := fun _ _ j => (hJ.false j).elim
    exact (DecisionTree.relComplexity_le_of_solves hs).trans (by simp)
  have : Nonempty J := not_isEmpty_iff.mp hJ
  cases hd : DecisionTree.relComplexity (totalizeRel R) with
  | top =>
    rw [ENat.mul_top (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := J)))]
    exact le_top
  | coe d =>
    obtain ⟨t, ht, htd⟩ := DecisionTree.exists_solves_depth_le_of_relComplexity_le hd.le
    let e := Fintype.equivFin J
    let T := (DecisionTree.seqFin fun k : Fin (Fintype.card J) =>
        t.mapQueries fun q => (e.symm k, q)).map fun bs j => bs (e j)
    have hTs : T.Solves (totalizeRel (tensorRel R J)) := fun z ⟨ys, hys⟩ j => by
      simp only [T, DecisionTree.eval_map, DecisionTree.eval_seqFin, DecisionTree.eval_mapQueries,
        Equiv.symm_apply_apply]
      exact ht _ ⟨ys j, hys j⟩
    have hTle : T.depth ≤ Fintype.card J * d := by
      simpa [T] using DecisionTree.depth_seqFin_le _ fun k => by
        simpa [DecisionTree.depth_mapQueries] using htd
    exact (DecisionTree.relComplexity_le_of_solves hTs).trans (by exact_mod_cast hTle)

private theorem relProj_tensorRel_totalizeRel_iff [Nonempty β]
    (R : (ι → Bool) → β → Prop) (j : J) (x : J × ι → Bool) (y : β) :
    relProj (tensorRel (totalizeRel R) J) j x y ↔ totalizeRel R (fun i => x (j, i)) y := by
  classical
  have htot (w : ι → Bool) : ∃ y, totalizeRel R w y := by
    by_cases h : ∃ y, R w y
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary β, fun h' => absurd h' h⟩
  refine ⟨fun ⟨ys, hysj, hys⟩ => hysj ▸ hys j, fun hy => ?_⟩
  refine ⟨Function.update (fun r => (htot fun i => x (r, i)).choose) j y,
    Function.update_self _ _ _, fun r => ?_⟩
  rcases eq_or_ne r j with rfl | hrj
  · simpa using hy
  · simpa [hrj] using (htot fun i => x (r, i)).choose_spec

private theorem isCoordIndependent_tensorRel_totalizeRel [Nonempty β]
    (R : (ι → Bool) → β → Prop) :
    IsCoordIndependent (tensorRel (totalizeRel R) J) :=
  fun j x x' hxx' y => by
    rw [relProj_tensorRel_totalizeRel_iff, relProj_tensorRel_totalizeRel_iff,
      show (fun i => x (j, i)) = fun i => x' (j, i) from funext hxx']

private theorem relComplexity_relProj_tensorRel_totalizeRel [Nonempty β]
    (R : (ι → Bool) → β → Prop) (j : J) :
    DecisionTree.relComplexity (totalizeRel (relProj (tensorRel (totalizeRel R) J) j)) =
      DecisionTree.relComplexity (totalizeRel R) := by
  classical
  have hrel (x : J × ι → Bool) (y : β) :
      totalizeRel (relProj (tensorRel (totalizeRel R) J) j) x y ↔
        totalizeRel R (fun i => x (j, i)) y := by
    simp only [totalizeRel, relProj_tensorRel_totalizeRel_iff]
    refine ⟨fun h => h ?_, fun h _ => h⟩
    by_cases he : ∃ b, R (fun i => x (j, i)) b
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨Classical.arbitrary β, fun h' => absurd h' he⟩
  refine le_antisymm (DecisionTree.le_relComplexity fun t ht => ?_)
    (DecisionTree.le_relComplexity fun t ht => ?_)
  · simpa [DecisionTree.depth_mapQueries] using DecisionTree.relComplexity_le_of_solves
      (t := t.mapQueries fun i => (j, i)) fun x => by
        rw [hrel, DecisionTree.eval_mapQueries]; exact ht fun i => x (j, i)
  · simpa [DecisionTree.depth_mapQueries] using DecisionTree.relComplexity_le_of_solves
      (t := t.mapQueries fun p : J × ι => p.snd) fun w => by
        have hw := (hrel (fun p => w p.snd) _).mp (ht fun p => w p.snd)
        rwa [DecisionTree.eval_mapQueries]

/-- **Exact deterministic direct sum theorem for tensor powers of relations**
[JainKlauckSantha2010, Section 3, Corollary 1 (p. 5)]: for every (possibly partial) relation `R`
and finite index type `J`, `D(R^{⊗ J}) = |J| · D(R)`. -/
theorem relComplexity_tensorRel [Fintype J] [Nonempty β] (R : (ι → Bool) → β → Prop) :
    DecisionTree.relComplexity (totalizeRel (tensorRel R J)) =
      Fintype.card J * DecisionTree.relComplexity (totalizeRel R) := by
  classical
  refine le_antisymm (relComplexity_tensorRel_le R) ?_
  by_cases hdom : ∃ x y, R x y
  · have hprune : DecisionTree.relComplexity (totalizeRel (tensorRel (totalizeRel R) J)) ≤
        DecisionTree.relComplexity (totalizeRel (tensorRel R J)) := by
      refine DecisionTree.le_relComplexity fun t ht => ?_
      let S : J → Set (ι → Bool) := fun _ => {x | ∃ y, R x y}
      have hS (i : J) : (S i).Nonempty := by obtain ⟨x, y, hxy⟩ := hdom; exact ⟨x, y, hxy⟩
      have hs : (pruneToProduct t S).Solves (totalizeRel (tensorRel (totalizeRel R) J)) := by
        intro z _ j hzj
        obtain ⟨x, hxS, hxeq, hev⟩ := exists_eval_pruneToProduct t S hS z
        rw [hev, ← hxeq j hzj]
        exact ht (Function.uncurry x) ⟨fun i => (hxS i).choose, fun i => (hxS i).choose_spec⟩ j
      exact (DecisionTree.relComplexity_le_of_solves hs).trans
        (Nat.cast_le.mpr (depth_pruneToProduct_le t S))
    calc (Fintype.card J : ℕ∞) * DecisionTree.relComplexity (totalizeRel R)
        = ∑ j : J, DecisionTree.relComplexity
            (totalizeRel (relProj (tensorRel (totalizeRel R) J) j)) := by
          simp [relComplexity_relProj_tensorRel_totalizeRel]
      _ ≤ DecisionTree.relComplexity (totalizeRel (tensorRel (totalizeRel R) J)) :=
          sum_relComplexity_relProj_le (isCoordIndependent_tensorRel_totalizeRel R)
      _ ≤ DecisionTree.relComplexity (totalizeRel (tensorRel R J)) := hprune
  · have hzero : DecisionTree.relComplexity (totalizeRel R) = 0 :=
      nonpos_iff_eq_zero.mp <| DecisionTree.relComplexity_le_of_solves
        (t := .leaf (Classical.arbitrary β)) fun x ⟨y, hy⟩ => absurd ⟨x, y, hy⟩ hdom
    simp [hzero]

/-- **Exact deterministic direct sum theorem for total functions**
[JainKlauckSantha2010, Section 3, Corollary 1 (p. 5)]: evaluating `|J|` independent copies of
`f : (ι → Bool) → β` has deterministic query complexity `|J| · D(f)`. -/
theorem _root_.Cslib.DecisionTree.complexity_tensor [Fintype J] [Finite ι]
    (f : (ι → Bool) → β) :
    DecisionTree.complexity (fun (x : J × ι → Bool) (j : J) => f fun i => x (j, i)) =
      Fintype.card J * DecisionTree.complexity f := by
  have : Nonempty β := ⟨f fun _ => false⟩
  have h := relComplexity_tensorRel (J := J) (fun x y => y = f x)
  rw [tensorRel_graph, totalizeRel_graph, totalizeRel_graph,
    DecisionTree.relComplexity_graph_eq_complexity,
    DecisionTree.relComplexity_graph_eq_complexity] at h
  exact_mod_cast h

end Deterministic

/-! ## Bounded-error randomized direct sum theorems -/

section Randomized

variable {J ι β Ω : Type*}

/-- Simultaneous Markov inequality on `StdSimplex` [JainKlauckSantha2010, Section 4, Theorem 2]:
for two nonnegative observables with expectations bounded by `a` and `b` and any `0 < δ < 1`, some
point in the support satisfies `g ω ≤ a / δ` and `h ω ≤ b / (1 - δ)`. -/
private theorem exists_simultaneous_markov (P : StdSimplex ℝ Ω) {g h : Ω → ℝ} {a b δ : ℝ}
    (hg0 : ∀ ω ∈ P.weights.support, 0 ≤ g ω) (hh0 : ∀ ω ∈ P.weights.support, 0 ≤ h ω)
    (hg : P.weights.sum (fun ω w => w * g ω) ≤ a)
    (hh : P.weights.sum (fun ω w => w * h ω) ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ω ∈ P.weights.support, g ω ≤ a / δ ∧ h ω ≤ b / (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hzeroCase {u v : Ω → ℝ} {c t : ℝ} (hu0 : ∀ ω ∈ P.weights.support, 0 ≤ u ω)
      (hv0 : ∀ ω ∈ P.weights.support, 0 ≤ v ω) (hu : P.weights.sum (fun ω w => w * u ω) ≤ 0)
      (hv : P.weights.sum (fun ω w => w * v ω) ≤ c) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      ∃ ω ∈ P.weights.support, u ω = 0 ∧ v ω ≤ c / t := by
    have hsum0 : ∑ x ∈ P.weights.support, P.weights x * u x = 0 :=
      le_antisymm hu (Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hu0 x hx))
    have hc0 : 0 ≤ c :=
      (Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hv0 x hx)).trans hv
    obtain ⟨ω, hω, hle⟩ := P.exists_mem_support_le_sum_mul v
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x hx => mul_nonneg (P.nonneg x) (hu0 x hx))).mp hsum0 ω hω
    exact ⟨ω, hω, (mul_eq_zero.mp hterm).resolve_left (Finsupp.mem_support_iff.mp hω),
      (hle.trans hv).trans ((le_div_iff₀ ht0).mpr (mul_le_of_le_one_right hc0 ht1))⟩
  have ha0 : 0 ≤ a :=
    (Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hg0 x hx)).trans hg
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hh0 x hx)).trans hh
  rcases ha0.eq_or_lt with rfl | hap
  · obtain ⟨ω, hω, h1, h2⟩ := hzeroCase hg0 hh0 hg hh h1δ (by linarith)
    exact ⟨ω, hω, by simp [h1], h2⟩
  rcases hb0.eq_or_lt with rfl | hbp
  · obtain ⟨ω, hω, h2, h1⟩ := hzeroCase hh0 hg0 hh hg hδ0 hδ1.le
    exact ⟨ω, hω, h1, by simp [h2]⟩
  obtain ⟨ω, hω, hle⟩ := P.exists_mem_support_le_sum_mul fun x =>
    δ / a * g x + (1 - δ) / b * h x
  have hexp : (P.weights.sum fun x w => w * (δ / a * g x + (1 - δ) / b * h x)) ≤ 1 := by
    calc (P.weights.sum fun x w => w * (δ / a * g x + (1 - δ) / b * h x))
        = δ / a * P.weights.sum (fun x w => w * g x) +
            (1 - δ) / b * P.weights.sum (fun x w => w * h x) := by
          simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ δ / a * a + (1 - δ) / b * b :=
          add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
            (mul_le_mul_of_nonneg_left hh (by positivity))
      _ = 1 := by rw [div_mul_cancel₀ _ hap.ne', div_mul_cancel₀ _ hbp.ne']; ring
  have htot := hle.trans hexp
  have h1 : 0 ≤ δ / a * g ω := mul_nonneg (by positivity) (hg0 ω hω)
  have h2 : 0 ≤ (1 - δ) / b * h ω := mul_nonneg (by positivity) (hh0 ω hω)
  exact ⟨ω, hω,
    (le_div_iff₀' hδ0).mpr ((div_le_one hap).mp (by nlinarith [div_mul_eq_mul_div δ a (g ω)])),
    (le_div_iff₀' h1δ).mpr
      ((div_le_one hbp).mp (by nlinarith [div_mul_eq_mul_div (1 - δ) b (h ω)]))⟩

/-- Any input distribution `ν` can be conditioned onto the domain `{x | ∃ y, R x y}` (when
nonempty) without decreasing `simplexDistributionalComplexity` of `totalizeRel R`. -/
private theorem exists_dom_support_distComplexity_ge [Finite ι] [Nonempty β]
    (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) (hdom : ∃ x y, R x y)
    (ν : StdSimplex ℝ (ι → Bool)) :
    ∃ ν' : StdSimplex ℝ (ι → Bool), (∀ x ∈ ν'.weights.support, ∃ y, R x y) ∧
      (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν (totalizeRel R) ≤
        (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν' (totalizeRel R) := by
  classical
  have := Fintype.ofFinite ι
  let M : ℝ := ∑ x : ι → Bool, if ∃ y, R x y then ν.weights x else 0
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => ite_nonneg (ν.nonneg x) le_rfl
  by_cases hM : M = 0
  · obtain ⟨x₀, y₀, hx₀⟩ := hdom
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      ite_nonneg (ν.nonneg x) le_rfl).mp hM
    have herr : ν.errorProb (fun x => totalizeRel R x ((DecisionTree.leaf y₀).eval x)) = 0 :=
      StdSimplex.errorProb_eq_zero_iff.mpr fun x hx hR =>
        (Finsupp.mem_support_iff.mp hx (by simpa [hR] using hterm x (Finset.mem_univ x))).elim
    exact ⟨StdSimplex.single x₀, fun x hx => by
        rcases (by simpa [StdSimplex.single] using hx : x = x₀) with rfl
        exact ⟨y₀, hx₀⟩,
      (RandomizedCost.simplexDistributionalComplexity_le_cost (C := DecisionTree.randomizedCost ι β)
        (m := DecisionTree.leaf y₀) (herr.trans_le ε.coe_nonneg)).trans (Nat.zero_le _)⟩
  · have hM1 : M ≤ 1 := (Finset.sum_le_sum fun x _ => by
      split_ifs <;> [exact le_rfl; exact ν.nonneg x]).trans_eq (by simp)
    let ν' : StdSimplex ℝ (ι → Bool) :=
      { weights := Finsupp.equivFunOnFinite.symm fun x =>
          if ∃ y, R x y then ν.weights x / M else 0
        nonneg := fun x => by dsimp; split_ifs <;> [exact div_nonneg (ν.nonneg x) hM0; exact le_rfl]
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          change ∑ x : ι → Bool, (if ∃ y, R x y then ν.weights x / M else 0) = 1
          rw [show (∑ x : ι → Bool, if ∃ y, R x y then ν.weights x / M else 0) = M / M by
            simp only [M, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp, div_self hM] }
    obtain ⟨t, hterr, htd⟩ := RandomizedCost.exists_simplexDistributionalComplexity_eq
      (C := DecisionTree.randomizedCost ι β) (R := totalizeRel R) (ε := ε) ν'
      (exists_solves_totalizeRel R)
    have hscale : ν.errorProb (fun x => totalizeRel R x (t.eval x)) =
        M * ν'.errorProb (fun x => totalizeRel R x (t.eval x)) := by
      rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ν.weights x * _ = M * ((if ∃ y, R x y then ν.weights x / M else 0) * _)
      by_cases hx : ∃ y, R x y
      · simp [hx, mul_div_cancel₀ _ hM]
      · simp [hx, show totalizeRel R x (t.eval x) from fun h => absurd h hx]
    have hle : ν.errorProb (fun x => totalizeRel R x (t.eval x)) ≤ ε :=
      hscale.le.trans ((mul_le_of_le_one_left StdSimplex.errorProb_nonneg hM1).trans hterr)
    exact ⟨ν', fun x hx => by
        by_contra hno
        exact Finsupp.mem_support_iff.mp hx (by simp [ν', hno]),
      (RandomizedCost.simplexDistributionalComplexity_le_cost
        (C := DecisionTree.randomizedCost ι β) hle).trans htd.le⟩

/-- Restrict a multi-block tree to block `j` by fixing all other blocks to `xrest` and projecting
each leaf to coordinate `j`. -/
private def restrictBlock [DecidableEq J] (j : J) (xrest : {i : J // i ≠ j} → ι → Bool) :
    DecisionTree (J × ι) (J → β) → DecisionTree ι β
  | .leaf b => .leaf (b j)
  | .node (i, p) t₀ t₁ =>
      if h : i = j then .node p (restrictBlock j xrest t₀) (restrictBlock j xrest t₁)
      else cond (xrest ⟨i, h⟩ p) (restrictBlock j xrest t₁) (restrictBlock j xrest t₀)

private def mergeBlock [DecidableEq J] (j : J) (xrest : {i : J // i ≠ j} → ι → Bool)
    (xj : ι → Bool) : J × ι → Bool :=
  fun pt => if h : pt.fst = j then xj pt.snd else xrest ⟨pt.fst, h⟩ pt.snd

private theorem restrictBlock_spec [DecidableEq J] (t : DecisionTree (J × ι) (J → β)) (j : J)
    (xrest : {i : J // i ≠ j} → ι → Bool) (xj : ι → Bool) :
    (restrictBlock j xrest t).cost xj =
        t.weightedCost (fun pt => if pt.fst = j then 1 else 0) (mergeBlock j xrest xj) ∧
      (restrictBlock j xrest t).eval xj = t.eval (mergeBlock j xrest xj) j := by
  induction t with
  | leaf _ => exact ⟨rfl, rfl⟩
  | node ip t₀ t₁ ih₀ ih₁ =>
    obtain ⟨i, p⟩ := ip
    simp only [restrictBlock, DecisionTree.weightedCost_node, DecisionTree.eval_node]
    by_cases hij : i = j
    · subst hij
      cases hxp : xj p <;> simp [DecisionTree.cost_node, mergeBlock, hxp, ih₀, ih₁]
    · cases hxr : xrest ⟨i, hij⟩ p <;> simp [mergeBlock, hij, hxr, ih₀, ih₁]

/-- Truncating `t` at depth `k` with a fallback leaf adds at most `distributionalCost / (k + 1)`
to its distributional error (Markov's inequality on query cost). -/
private theorem errorProb_truncate_le (dflt : β) (t : DecisionTree ι β)
    (ν : StdSimplex ℝ (ι → Bool)) (P : (ι → Bool) → β → Prop) (k : ℕ) :
    ν.errorProb (fun x => P x (((t.truncate k).map (·.getD dflt)).eval x)) ≤
      ν.errorProb (fun x => P x (t.eval x)) + t.distributionalCost ν / ((k : ℝ) + 1) := by
  classical
  have hpath (x : ι → Bool) : (t.path x).length = t.cost x := by
    induction t with
    | leaf _ => rfl
    | node i t₀ t₁ ih₀ ih₁ =>
      cases hx : x i <;> simp [DecisionTree.path, hx, ih₀, ih₁, Nat.add_comm]
  rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
    DecisionTree.distributionalCost_eq_sum]
  dsimp only [Finsupp.sum]
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hpt : (if P x (((t.truncate k).map (·.getD dflt)).eval x) then (0 : ℝ) else 1) ≤
      (if P x (t.eval x) then 0 else 1) + (t.cost x : ℝ) / ((k : ℝ) + 1) := by
    by_cases hc : t.cost x ≤ k
    · simp only [DecisionTree.eval_map, DecisionTree.eval_truncate, hpath, hc, ↓reduceIte,
        Option.getD_some]
      exact le_add_of_nonneg_right (by positivity)
    · have h1 : (1 : ℝ) ≤ (t.cost x : ℝ) / ((k : ℝ) + 1) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hc))
      split_ifs <;> linarith
  simpa only [mul_add, mul_div_assoc] using mul_le_mul_of_nonneg_left hpt (ν.nonneg x)

/-- Product distribution `∏ i : I, ν` as a `StdSimplex`. -/
private noncomputable def piSimplex {I α : Type*} [Fintype I] [Fintype α]
    (ν : StdSimplex ℝ α) : StdSimplex ℝ (I → α) where
  weights := open Classical in Finsupp.equivFunOnFinite.symm fun y => ∏ i : I, ν.weights (y i)
  nonneg _ := open Classical in Finset.prod_nonneg fun _ _ => ν.nonneg _
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ y : I → α, ∏ i : I, ν.weights (y i) = 1
    rw [← Fintype.prod_sum fun (_ : I) (a : α) => ν.weights a]
    simp

/-- Coordinate product distribution `ν^{⊗ J}` on `J × ι → Bool`, factoring at any block `j` into
`piSimplex ν` on `{i : J // i ≠ j}` and `ν` on block `j`. -/
private noncomputable def blockProdSimplex [Fintype J] [Fintype ι]
    (ν : StdSimplex ℝ (ι → Bool)) : StdSimplex ℝ (J × ι → Bool) where
  weights := open Classical in
    Finsupp.equivFunOnFinite.symm fun x => ∏ j : J, ν.weights fun i => x (j, i)
  nonneg _ := open Classical in Finset.prod_nonneg fun _ _ => ν.nonneg _
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ x : J × ι → Bool, ∏ j : J, ν.weights (fun i => x (j, i)) = 1
    have hcv := Fintype.sum_equiv (Equiv.curry J ι Bool)
      (fun x : J × ι → Bool => ∏ j : J, ν.weights fun i => x (j, i))
      (fun y : J → ι → Bool => ∏ j : J, ν.weights (y j)) fun _ => rfl
    rw [hcv, ← Fintype.prod_sum fun (_ : J) (a : ι → Bool) => ν.weights a]
    simp

private theorem blockProdSimplex_disintegrate [Fintype J] [DecidableEq J] [Fintype ι]
    [DecidableEq ι] (ν : StdSimplex ℝ (ι → Bool)) (j : J) (F : (J × ι → Bool) → ℝ) :
    (piSimplex (I := {i : J // i ≠ j}) ν).weights.sum
        (fun xrest wr => wr * ν.weights.sum fun xj wj => wj * F (mergeBlock j xrest xj)) =
      (blockProdSimplex ν).weights.sum fun x w => w * F x := by
  classical
  let e : (({i : J // i ≠ j} → ι → Bool) × (ι → Bool)) ≃ (J × ι → Bool) :=
    { toFun := fun p => mergeBlock j p.fst p.snd
      invFun := fun x => (fun i => fun q => x (i.val, q), fun q => x (j, q))
      left_inv := fun ⟨xr, xj⟩ => Prod.ext
        (funext fun i => funext fun q => by simp [mergeBlock, i.prop])
        (funext fun q => by simp [mergeBlock])
      right_inv := fun x => funext fun ⟨i, q⟩ => by
        by_cases hij : i = j <;> simp [mergeBlock, hij] }
  have hL : (piSimplex (I := {i : J // i ≠ j}) ν).weights.sum
      (fun xrest wr => wr * ν.weights.sum fun xj wj => wj * F (mergeBlock j xrest xj)) =
      ∑ p : ({i : J // i ≠ j} → ι → Bool) × (ι → Bool),
        (∏ i : {i : J // i ≠ j}, ν.weights (p.fst i)) *
          (ν.weights p.snd * F (mergeBlock j p.fst p.snd)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xr _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun xj _ => by simp [piSimplex]
  have hR : (blockProdSimplex ν).weights.sum (fun x w => w * F x) =
      ∑ x : J × ι → Bool, (∏ i : J, ν.weights fun q => x (i, q)) * F x := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    exact Finset.sum_congr rfl fun x _ => by simp [blockProdSimplex]
  rw [hL, hR]
  refine Fintype.sum_equiv e _ _ fun ⟨xr, xj⟩ => ?_
  dsimp only [e]
  rw [← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  congr 1
  · simp [mergeBlock]
  · refine Finset.prod_bij (fun (i : {i : J // i ≠ j}) _ => i.val)
      (fun i _ => Finset.mem_erase.mpr ⟨i.prop, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).left⟩, Finset.mem_univ _, rfl⟩)
      fun i _ => by simp [mergeBlock, i.prop]

private theorem exists_block_expected_cost_le [Fintype J] [DecidableEq J] [Nonempty J]
    (t : DecisionTree (J × ι) (J → β)) (μ : StdSimplex ℝ (J × ι → Bool)) :
    ∃ j : J, (μ.weights.sum fun x w =>
        w * (t.weightedCost (fun pt => if pt.fst = j then 1 else 0) x : ℝ)) ≤
      (t.depth : ℝ) / Fintype.card J := by
  have hpart (x : J × ι → Bool) :
      ∑ j : J, t.weightedCost (fun pt => if pt.fst = j then 1 else 0) x = t.cost x := by
    induction t with
    | leaf _ => simp
    | node ip t₀ t₁ ih₀ ih₁ =>
      cases hx : x ip <;> simp [DecisionTree.cost_node, hx, ← ih₀, ← ih₁, Finset.sum_add_distrib]
  have hsum : ∑ j : J, (μ.weights.sum fun x w =>
      w * (t.weightedCost (fun pt => if pt.fst = j then 1 else 0) x : ℝ)) ≤ t.depth := by
    calc _ = μ.weights.sum fun x w => w *
            ∑ j : J, (t.weightedCost (fun pt => if pt.fst = j then 1 else 0) x : ℝ) := by
          simp only [Finsupp.sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ t.depth := StdSimplex.sum_mul_le_of_forall_le fun x _ => by
          exact_mod_cast (hpart x).le.trans (t.cost_le_depth x)
  by_contra! h
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] at hlt
  exact hlt.not_ge hsum

/-- Given a deterministic tree `t₀` of depth at most `c` with `ν^{⊗ J}`-error at most `ε` on
`R^{⊗ J}` (where `ν` is supported on `dom(R)`), extract a single-block tree of depth at most
`⌊c / (δ² |J|)⌋` with `ν`-error at most `ε / (1 - δ) + δ` on `R`. -/
private theorem exists_single_block_tree [Fintype J] [Nonempty J]
    [Fintype ι] [Nonempty β] {R : (ι → Bool) → β → Prop} {ν : StdSimplex ℝ (ι → Bool)}
    (hν : ∀ x ∈ ν.weights.support, ∃ y, R x y) (t₀ : DecisionTree (J × ι) (J → β))
    {c : ℕ} (ht₀d : t₀.depth ≤ c) {ε δ : ℝ} (ht₀e : (blockProdSimplex ν).errorProb
      (fun x => totalizeRel (tensorRel R J) x (t₀.eval x)) ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ s : DecisionTree ι β, s.depth ≤ ⌊(c : ℝ) / (δ ^ 2 * Fintype.card J)⌋₊ ∧
      ν.errorProb (fun xj => totalizeRel R xj (s.eval xj)) ≤ ε / (1 - δ) + δ := by
  classical
  have hJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨j, hj⟩ := exists_block_expected_cost_le t₀ (blockProdSimplex ν)
  let P := piSimplex (I := {i : J // i ≠ j}) ν
  let g (xr : {i : J // i ≠ j} → ι → Bool) : ℝ := (restrictBlock j xr t₀).distributionalCost ν
  let h (xr : {i : J // i ≠ j} → ι → Bool) : ℝ :=
    ν.errorProb fun xj => totalizeRel (tensorRel R J) (mergeBlock j xr xj)
      (t₀.eval (mergeBlock j xr xj))
  have hg : P.weights.sum (fun xr w => w * g xr) ≤ (c : ℝ) / Fintype.card J := by
    calc _ = (blockProdSimplex ν).weights.sum fun x w =>
            w * (t₀.weightedCost (fun pt => if pt.fst = j then 1 else 0) x : ℝ) := by
          rw [← blockProdSimplex_disintegrate ν j]
          exact Finsupp.sum_congr fun xr _ => by
            simp only [g, DecisionTree.distributionalCost_eq_sum,
              fun xj => (restrictBlock_spec t₀ j xr xj).left]
      _ ≤ (c : ℝ) / Fintype.card J :=
          hj.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht₀d) hJ.le)
  have hh : P.weights.sum (fun xr w => w * h xr) ≤ ε :=
    (show P.weights.sum (fun xr w => w * h xr) = _ by
      simpa only [P, h, StdSimplex.errorProb_eq_sum] using
        blockProdSimplex_disintegrate ν j fun x =>
          if totalizeRel (tensorRel R J) x (t₀.eval x) then (0 : ℝ) else 1).le.trans ht₀e
  obtain ⟨xr, hxr, hcost, herr⟩ := exists_simultaneous_markov P
    (fun _ _ => DecisionTree.distributionalCost_nonneg _ _)
    (fun _ _ => StdSimplex.errorProb_nonneg) hg hh hδ0 hδ1
  have hxr_dom (i : {i : J // i ≠ j}) : ∃ y, R (xr i) y :=
    hν (xr i) (Finsupp.mem_support_iff.mpr fun hz => Finsupp.mem_support_iff.mp hxr <|
      (show P.weights xr = ∏ r, ν.weights (xr r) by simp [P, piSimplex]).trans
        (Finset.prod_eq_zero (Finset.mem_univ i) hz))
  let t₁ := restrictBlock j xr t₀
  have ht₁e : ν.errorProb (fun xj => totalizeRel R xj (t₁.eval xj)) ≤ ε / (1 - δ) := by
    refine le_trans ?_ herr
    simp only [StdSimplex.errorProb_eq_sum]
    refine Finset.sum_le_sum fun xj hxj => mul_le_mul_of_nonneg_left ?_ (ν.nonneg xj)
    by_cases h2 : totalizeRel (tensorRel R J) (mergeBlock j xr xj) (t₀.eval (mergeBlock j xr xj))
    · have h1 : totalizeRel R xj (t₁.eval xj) := fun _ => by
        rw [(restrictBlock_spec t₀ j xr xj).right]
        simpa [mergeBlock] using h2 ⟨fun r =>
          if hr : r = j then (hν xj hxj).choose else (hxr_dom ⟨r, hr⟩).choose, fun r => by
            rcases eq_or_ne r j with rfl | hr
            · simpa [mergeBlock] using (hν xj hxj).choose_spec
            · simpa [mergeBlock, hr] using (hxr_dom ⟨r, hr⟩).choose_spec⟩ j
      simp [h1, h2]
    · split_ifs <;> norm_num
  set k : ℕ := ⌊(c : ℝ) / (δ ^ 2 * Fintype.card J)⌋₊
  refine ⟨(t₁.truncate k).map (·.getD (Classical.arbitrary β)),
    by simpa using t₁.depth_truncate_le k,
    (errorProb_truncate_le _ t₁ ν (totalizeRel R) k).trans (add_le_add ht₁e ?_)⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  calc t₁.distributionalCost ν
      ≤ (c : ℝ) / Fintype.card J / δ := hcost
    _ = δ * ((c : ℝ) / (δ ^ 2 * Fintype.card J)) := by field_simp
    _ ≤ δ * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hδ0.le

/-- **Bounded-error randomized direct sum theorem for relations**
[JainKlauckSantha2010, Section 4, Theorem 2 (p. 5)]: for every (possibly partial) relation
`R : (ι → Bool) → β → Prop`, nonempty finite block index type `J`, error parameter `ε : ℝ≥0`, and
`0 < δ < 1`, `δ² · |J| · R_{ε / (1 - δ) + δ}(R) ≤ R_ε(R^{⊗ J})`. -/
theorem le_relRandComplexity_tensorRel [Fintype J] [Nonempty J] [Finite ι] [Nonempty β]
    (R : (ι → Bool) → β → Prop) (ε : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * Fintype.card J *
        (relRandComplexity
          ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩ R : ℝ) ≤
      relRandComplexity ε (tensorRel R J) := by
  classical
  have := Fintype.ofFinite ι
  let ε' : ℝ≥0 := ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩
  by_cases hdom : ∃ x y, R x y
  · have hdJ : 0 < δ ^ 2 * (Fintype.card J : ℝ) := by
      have : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    set c : ℕ := relRandComplexity ε (tensorRel R J)
    set k : ℕ := ⌊(c : ℝ) / (δ ^ 2 * Fintype.card J)⌋₊
    suffices hk : relRandComplexity ε' R ≤ k from
      (le_div_iff₀' hdJ).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity)))
    rw [relRandComplexity,
      RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le
        (exists_solves_totalizeRel R)]
    intro ν₀
    obtain ⟨ν, hν, hνle⟩ := exists_dom_support_distComplexity_ge ε' R hdom ν₀
    obtain ⟨μ, hμerr, hμd⟩ := RandomizedCost.exists_simplexComplexity_eq
      (C := DecisionTree.randomizedCost (J × ι) (J → β)) (R := totalizeRel (tensorRel R J))
      (ε := ε) (exists_solves_totalizeRel (tensorRel R J))
    obtain ⟨t₀, ht₀supp, ht₀err⟩ := StdSimplex.exists_errorProb_le
      (fun (t : DecisionTree (J × ι) (J → β)) x => totalizeRel (tensorRel R J) x (t.eval x))
      μ (blockProdSimplex ν) hμerr
    have ht₀d : t₀.depth ≤ c := (StdSimplex.le_maxCost ht₀supp).trans hμd.le
    obtain ⟨s, hsd, hse⟩ := exists_single_block_tree hν t₀ ht₀d ht₀err hδ0 hδ1
    exact hνle.trans <| (RandomizedCost.simplexDistributionalComplexity_le_cost
      (C := DecisionTree.randomizedCost ι β) hse).trans hsd
  · have h0 : relRandComplexity ε' R = 0 := Nat.eq_zero_of_le_zero <| by
      refine (RandomizedCost.simplexComplexity_le_maxCost
        (C := DecisionTree.randomizedCost ι β)
        (μ := StdSimplex.single (.leaf (Classical.arbitrary β))) fun x => ?_).trans
        (by simp [DecisionTree.randomizedCost])
      rw [StdSimplex.errorProb_single_of_pos fun ⟨y, hy⟩ => absurd ⟨x, y, hy⟩ hdom]
      exact ε'.coe_nonneg
    change δ ^ 2 * Fintype.card J * (relRandComplexity ε' R : ℝ) ≤ _
    simp [h0]

/-- **Bounded-error randomized direct sum theorem for total functions**
[JainKlauckSantha2010, Section 4, Theorem 2 (p. 5)]: for every `f : (ι → Bool) → β`, nonempty finite
index type `J`, `ε : ℝ≥0`, and `0 < δ < 1`,
`δ² · |J| · R_{ε / (1 - δ) + δ}(f) ≤ R_ε(f^{⊗ J})`. -/
theorem le_randomizedComplexity_tensor [Fintype J] [Nonempty J] [Finite ι]
    (f : (ι → Bool) → β) (ε : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * Fintype.card J *
        (randomizedComplexity
          ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩ f : ℝ) ≤
      randomizedComplexity ε (fun (x : J × ι → Bool) (j : J) => f fun i => x (j, i)) := by
  have : Nonempty β := ⟨f fun _ => false⟩
  have h := le_relRandComplexity_tensorRel (J := J) (fun x y => y = f x) ε hδ0 hδ1
  let ε' : ℝ≥0 := ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩
  rw [relRandComplexity_graph ε' f, tensorRel_graph, relRandComplexity_graph] at h
  exact h

/-- **Bounded-error randomized direct sum theorem for promise functions**
[JainKlauckSantha2010, Section 4, Theorem 2 (p. 5)]: for every promise domain `P : Set (ι → Bool)`
and target `f : (ι → Bool) → β`,
`δ² · |J| · R_{ε / (1 - δ) + δ}(f|_P) ≤ R_ε(f^{⊗ J}|_{P^J})`. -/
theorem le_randomizedComplexityOn_tensor [Fintype J] [Nonempty J] [Finite ι]
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) (ε : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * Fintype.card J *
        (randomizedComplexityOn
          ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩ P f : ℝ) ≤
      randomizedComplexityOn ε {x : J × ι → Bool | ∀ j, (fun i => x (j, i)) ∈ P}
        (fun x j => f fun i => x (j, i)) := by
  have : Nonempty β := ⟨f fun _ => false⟩
  have hrel : tensorRel (fun x y => x ∈ P ∧ y = f x) J =
      fun (x : J × ι → Bool) (ys : J → β) =>
        x ∈ {z : J × ι → Bool | ∀ j, (fun i => z (j, i)) ∈ P} ∧
          ys = fun j => f fun i => x (j, i) := by
    ext x ys
    simp [tensorRel, forall_and, funext_iff]
  have h := le_relRandComplexity_tensorRel (J := J) (fun x y => x ∈ P ∧ y = f x) ε hδ0 hδ1
  let ε' : ℝ≥0 := ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩
  rw [relRandComplexity_promise ε' P f, hrel, relRandComplexity_promise] at h
  exact h

end Randomized

end Cslib.QueryComplexity
