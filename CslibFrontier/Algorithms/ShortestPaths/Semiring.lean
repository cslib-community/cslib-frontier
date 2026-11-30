/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.Last
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.Data.List.Append
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.OfFn
import Mathlib.Order.Bounds.Basic

/-!
# Algebraic path algorithms over idempotent and closed semirings

Formalizes the algebraic path framework of Lehmann [Lehmann1977] and Mohri [Mohri2002] over
additively idempotent semirings (`IsAddIdempotent`), zero-closed semirings (`IsZeroClosed`), and
Kleene algebras (`KleeneAlgebra`), unifying all-pairs shortest paths (`MinTropical R`), Warshall's
Boolean transitive closure (`BoolSemiring`, [Warshall1962]), widest-path / bottleneck capacities
(`Bottleneck R`), and Kleene-star matrix closure (`fwStarStep`, `kleeneClosure`).

## Model

A weighted digraph on a vertex type `V` over a semiring `S` is a matrix `W : Matrix V V S`. A walk
starting at `i` is a list `l : List V` of vertices visited after `i`; it ends at `l.getLastD i`,
has `l.length` edges, and has weight `walkWeight W i l`, the ordered product of its edge entries.

* **Idempotent semirings (`IsAddIdempotent S`):** a `Prop`-valued mixin recording `a + a = a`.
  Because it does not impose an order instance on `S`, it applies simultaneously to `MinTropical R`
  (whose existing `LinearOrder` is opposite to the join order `a + b = b`) and to every Mathlib
  `IdemSemiring` / `KleeneAlgebra` without any order diamond.
* **Cycle absorption (`CycleAbsorbed W`):** every closed walk `l` at `i` satisfies
  `1 + walkWeight W i l = 1`. Over `MinTropical R`, this is `NoNegCycle W`; over any zero-closed
  semiring (`IsZeroClosed S`, meaning `∀ a : S, 1 + a = 1`), it holds for every matrix `W`.
* **Matrix powering and Floyd–Warshall:** for any semiring `S`, `(W ^ m) i j` is the sum of
  `walkWeight W i l` over all `m`-edge walks `l` from `i` to `j` (`pow_apply_eq_sum_walksOfLen`).
  Over any `[Semiring S] [IsAddIdempotent S]`, `((1 + W) ^ k) i j` is the sum over all walks of
  length at most `k` (`one_add_pow_apply_eq_sum_walksLe`), and under `CycleAbsorbed W` both
  `(1 + W) ^ k` (`k ≥ card V - 1`) and `ks.foldl fwStep (withOneDiag W)` (`∀ v, v ∈ ks`) equal
  `simpleWalkSum W i j` (`one_add_pow_apply_eq_simpleWalkSum`,
  `foldl_fwStep_apply_eq_simpleWalkSum`). None of these require commutativity of multiplication.
* **Kleene-star closure (Lehmann [Lehmann1977]):** over any `[KleeneAlgebra S]`,
  `kleeneClosure ks W := 1 + ks.foldl fwStarStep W` (with `fwStarStep D k i j = D i j + D i k *
  (D k k)∗ * D k j`) satisfies the matrix Kleene-star fixed-point and left/right induction laws
  (`one_add_mul_kleeneClosure`, `one_add_kleeneClosure_mul`, `kleeneClosure_mul_le`,
  `mul_kleeneClosure_le`) and collapses to `fwStep` whenever `D k k ≤ 1` or `CycleAbsorbed W`.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.IsAddIdempotent`, `IsZeroClosed`: idempotent and zero-closed
  semiring mixins.
* `Cslib.Algorithms.ShortestPaths.walkWeight`, `CycleAbsorbed`, `withOneDiag`, `fwStep`,
  `fwStarStep`, `kleeneClosure`: walks, cycle absorption, Floyd–Warshall and Lehmann pivot steps.
* `Cslib.Algorithms.ShortestPaths.walksOfLen`, `walksLe`, `simpleWalks`, `simpleWalkSum`: finite
  walk collections and the sum of simple walk weights.
* `Cslib.Algorithms.ShortestPaths.BoolSemiring`, `adjMatrix`: the Boolean `(∨, ∧)` reachability
  semiring.
* `Cslib.Algorithms.ShortestPaths.Bottleneck`: the `(max, min)` widest-path / bottleneck semiring.

## Main results

* `Cslib.Algorithms.ShortestPaths.pow_apply_eq_sum_walksOfLen`: `(W ^ m) i j` sums `m`-edge walks
  over any semiring `S`.
* `Cslib.Algorithms.ShortestPaths.one_add_pow_apply_eq_sum_walksLe`: `((1 + W) ^ k) i j` sums walks
  of length at most `k` over any idempotent semiring.
* `Cslib.Algorithms.ShortestPaths.exists_nodup_walk_absorb`,
  `Cslib.Algorithms.ShortestPaths.cycleAbsorbed_of_forall_length_le`,
  `Cslib.Algorithms.ShortestPaths.cycleAbsorbed_iff_one_add_pow_diag`: cycle absorption, simple-walk
  reduction, and finite-power characterization.
* `Cslib.Algorithms.ShortestPaths.one_add_pow_apply_eq_simpleWalkSum`,
  `Cslib.Algorithms.ShortestPaths.foldl_fwStep_apply_eq_simpleWalkSum`,
  `Cslib.Algorithms.ShortestPaths.foldl_fwStep_eq_one_add_pow`: algebraic correctness of matrix
  powering and Floyd–Warshall under `CycleAbsorbed W` (and unconditionally under `IsZeroClosed S`).
* `Cslib.Algorithms.ShortestPaths.one_add_mul_kleeneClosure`,
  `Cslib.Algorithms.ShortestPaths.one_add_kleeneClosure_mul`,
  `Cslib.Algorithms.ShortestPaths.kleeneClosure_mul_le`,
  `Cslib.Algorithms.ShortestPaths.mul_kleeneClosure_le`,
  `Cslib.Algorithms.ShortestPaths.kleeneClosure_eq_of_cycleAbsorbed`: Lehmann's matrix Kleene-star
  theorem over an arbitrary `KleeneAlgebra`.
* `Cslib.Algorithms.ShortestPaths.foldl_fwStep_adjMatrix_eq_true_iff_reflTransGen`,
  `Cslib.Algorithms.ShortestPaths.one_add_pow_adjMatrix_eq_true_iff_reflTransGen`: Warshall's
  Boolean transitive closure theorem.
* `Cslib.Algorithms.ShortestPaths.isLUB_foldl_fwStep_bottleneck`,
  `Cslib.Algorithms.ShortestPaths.isLUB_one_add_pow_bottleneck`: all-pairs widest-path optimality
  over `Bottleneck R`.

## References

* [D. J. Lehmann, *Algebraic Structures for Transitive Closure*][Lehmann1977] (locators not
  re-verified against primary PDF).
* [M. Mohri, *Semiring Frameworks and Algorithms for Shortest-Distance Problems*][Mohri2002]
  (locators not re-verified against primary PDF).
* [S. Warshall, *A Theorem on Boolean Matrices*][Warshall1962] (locators not re-verified against
  primary PDF).
-/

public section

open scoped Computability

namespace Cslib.Algorithms.ShortestPaths

/-! ### Idempotent and zero-closed semirings -/

/-- A `Prop`-valued mixin recording that addition is idempotent (`a + a = a`). Unlike Mathlib's
`IdemSemiring`, this carries no order instance, so it applies both to `MinTropical R` (whose order
is dual to the join order) and to every `IdemSemiring` without order diamonds. -/
class IsAddIdempotent (S : Type*) [Add S] : Prop where
  /-- Addition is idempotent. -/
  add_idem : ∀ a : S, a + a = a

instance {S : Type*} [IdemSemiring S] : IsAddIdempotent S where
  add_idem := _root_.add_idem

/-- A semiring is **zero-closed** (or 0-closed / absorptive, [Mohri2002]) if `1 + a = 1` for every
element `a`. Every zero-closed semiring is additively idempotent and satisfies cycle absorption for
every weight matrix. -/
class IsZeroClosed (S : Type*) [Add S] [One S] : Prop where
  /-- The multiplicative identity absorbs every element under addition. -/
  one_add : ∀ a : S, 1 + a = 1

instance (priority := 100) {S : Type*} [Semiring S] [IsZeroClosed S] : IsAddIdempotent S where
  add_idem a := by
    calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
      _ = 1 * a := by rw [IsZeroClosed.one_add 1]
      _ = a := one_mul a

section IdemAdd

variable {S : Type*}

private theorem add_self_idem [Add S] [IsAddIdempotent S] (a : S) : a + a = a :=
  IsAddIdempotent.add_idem a

private theorem absorb_left [AddCommMonoid S] [IsAddIdempotent S] (a b : S) :
    (a + b) + a = a + b := by
  rw [add_right_comm, add_self_idem]

private theorem absorb_right [AddCommMonoid S] [IsAddIdempotent S] (a b : S) :
    (a + b) + b = a + b := by
  rw [add_assoc, add_self_idem]

private theorem absorb_trans [AddSemigroup S] {a b c : S} (hab : a + b = a) (hbc : b + c = b) :
    a + c = a := by
  rw [← hab, add_assoc, hbc]

private theorem absorb_add [AddCommMonoid S] {a b c : S} (hb : a + b = a) (hc : a + c = a) :
    a + (b + c) = a := by
  rw [← add_assoc, hb, hc]

private theorem absorb_mul [Semiring S] [IsAddIdempotent S] {a a' b b' : S}
    (ha : a + a' = a) (hb : b + b' = b) : a * b + a' * b' = a * b := by
  calc a * b + a' * b' = (a + a') * (b + b') + a' * b' := by rw [ha, hb]
    _ = a * b + a * b' + (a' * b + (a' * b' + a' * b')) := by
      rw [add_mul, mul_add, mul_add, add_assoc (a * b + a * b'), add_assoc (a' * b)]
    _ = (a + a') * (b + b') := by
      rw [add_self_idem, add_mul, mul_add, mul_add]
    _ = a * b := by rw [ha, hb]

private theorem sum_union_of_add_idem {ι : Type*} [DecidableEq ι] [AddCommMonoid S]
    [IsAddIdempotent S] (A B : Finset ι) (f : ι → S) :
    (∑ x ∈ A, f x) + (∑ x ∈ B, f x) = ∑ x ∈ A ∪ B, f x := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_union, add_assoc, ih]
    by_cases hab : a ∈ A ∪ B
    · rw [Finset.insert_eq_of_mem hab, ← Finset.add_sum_erase _ _ hab, ← add_assoc, add_self_idem]
    · rw [Finset.sum_insert hab]

private theorem sum_absorb_of_mem {ι : Type*} [AddCommMonoid S] [IsAddIdempotent S]
    {s : Finset ι} (f : ι → S) {a : ι} (ha : a ∈ s) :
    (∑ x ∈ s, f x) + f a = ∑ x ∈ s, f x := by
  classical
  rw [← Finset.add_sum_erase _ _ ha, add_comm (f a), add_assoc, add_self_idem, add_comm]

private theorem absorb_sum {ι : Type*} [AddCommMonoid S] {s : Finset ι} {b : S} {f : ι → S}
    (h : ∀ x ∈ s, b + f x = b) : b + ∑ x ∈ s, f x = b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc, h a (Finset.mem_insert_self a s),
      ih fun x hx => h x (Finset.mem_insert_of_mem hx)]

end IdemAdd

/-! ### Walks, weights, and matrix steps -/

section Walks

variable {V : Type*}

/-- The weight of the walk that starts at `i` and then visits the vertices of `l` in order: the
product of its edge entries. Over `MinTropical R` this is the sum of the edge weights; over
`BoolSemiring` it is whether every edge is present; over `Bottleneck R` it is the minimum edge
capacity along the walk. -/
@[expose] def walkWeight {α : Type*} [Mul α] [One α] (W : Matrix V V α) : V → List V → α
  | _, [] => 1
  | i, v :: l => W i v * walkWeight W v l

@[simp] theorem walkWeight_nil {α : Type*} [Mul α] [One α] (W : Matrix V V α) (i : V) :
    walkWeight W i [] = 1 := rfl

@[simp] theorem walkWeight_cons {α : Type*} [Mul α] [One α] (W : Matrix V V α) (i v : V)
    (l : List V) : walkWeight W i (v :: l) = W i v * walkWeight W v l := rfl

/-- The weight of a concatenation of walks. -/
theorem walkWeight_append {α : Type*} [Monoid α] (W : Matrix V V α) (i : V) (l₁ l₂ : List V) :
    walkWeight W i (l₁ ++ l₂) = walkWeight W i l₁ * walkWeight W (l₁.getLastD i) l₂ := by
  induction l₁ generalizing i with
  | nil => simp
  | cons v l ih => simp only [List.cons_append, walkWeight_cons, ih, List.getLastD_cons, mul_assoc]

/-- Relabelling the vertices of a walk. -/
theorem walkWeight_submatrix {U : Type*} {α : Type*} [Mul α] [One α] (W : Matrix V V α)
    (e : U → V) :
    ∀ (u : U) (l : List U), walkWeight (W.submatrix e e) u l = walkWeight W (e u) (l.map e)
  | _, [] => rfl
  | u, v :: l => by
    simp only [walkWeight_cons, List.map_cons, Matrix.submatrix_apply, walkWeight_submatrix W e v l]

/-- `W` with every diagonal entry replaced by `1`: the weight matrix with an identity loop at every
vertex. -/
@[expose] def withOneDiag [DecidableEq V] {α : Type*} [One α] (W : Matrix V V α) : Matrix V V α :=
  fun i j => if i = j then 1 else W i j

/-- One round of Floyd–Warshall with pivot `k`: `D' i j = D i j + D i k * D k j`. -/
@[expose] def fwStep {α : Type*} [Add α] [Mul α] (D : Matrix V V α) (k : V) : Matrix V V α :=
  fun i j => D i j + D i k * D k j

/-- One round of Lehmann's closed-semiring closure algorithm with pivot `k`:
`D' i j = D i j + D i k * (D k k)∗ * D k j`. -/
@[expose] def fwStarStep {α : Type*} [Add α] [Mul α] [KStar α] (D : Matrix V V α) (k : V) :
    Matrix V V α :=
  fun i j => D i j + D i k * (D k k)∗ * D k j

/-- Lehmann's matrix Kleene-star closure over pivot list `ks`: `1 + ks.foldl fwStarStep W`. -/
@[expose] def kleeneClosure [DecidableEq V] {α : Type*} [Add α] [Mul α] [Zero α] [One α]
    [KStar α] (ks : List V) (W : Matrix V V α) : Matrix V V α :=
  1 + ks.foldl fwStarStep W

/-- `W` is **cycle-absorbed** (0-closed on cycles, [Mohri2002]): every closed walk is absorbed by
`1` under semiring addition. Over `MinTropical R` this is `NoNegCycle W`; over any zero-closed
semiring it holds automatically. -/
@[expose] def CycleAbsorbed {S : Type*} [Add S] [Mul S] [One S] (W : Matrix V V S) : Prop :=
  ∀ (i : V) (l : List V), l.getLastD i = i → 1 + walkWeight W i l = 1

/-- Every matrix over a zero-closed semiring is cycle-absorbed. -/
theorem cycleAbsorbed_of_zeroClosed {S : Type*} [Add S] [Mul S] [One S] [IsZeroClosed S]
    (W : Matrix V V S) : CycleAbsorbed W :=
  fun _ _ _ => IsZeroClosed.one_add _

/-- Relabelling vertices preserves cycle absorption. -/
theorem CycleAbsorbed.submatrix {U S : Type*} [Add S] [Mul S] [One S] {W : Matrix V V S}
    (hW : CycleAbsorbed W) (e : U ≃ V) : CycleAbsorbed (W.submatrix e e) := by
  intro u l hl
  rw [walkWeight_submatrix]
  exact hW (e u) (l.map e) (by rw [List.getLastD_map, hl])

/-- A walk that revisits a vertex splits as a prefix `p` ending at `u`, a nonempty closed walk `c`
at `u`, and a suffix `s`. -/
private theorem exists_split_of_not_nodup (i : V) (l : List V) (h : ¬ (i :: l).Nodup) :
    ∃ (u : V) (p c s : List V), l = p ++ c ++ s ∧ p.getLastD i = u ∧ c ≠ [] ∧
      c.getLastD u = u := by
  obtain ⟨u, hu⟩ := List.exists_duplicate_iff_not_nodup.mpr h
  obtain ⟨p, c, s, hsplit⟩ :=
    (List.duplicate_iff_sublist.mp hu).exists_eq_append_cons_append_cons
  have hlast (xs : List V) (v : V) : (xs ++ [u]).getLastD v = u := by
    rw [List.getLastD_append]
    rfl
  cases p with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
    exact ⟨_, [], c ++ [_], s, by simp [List.append_assoc], rfl, by simp, hlast c _⟩
  | cons j p =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
    exact ⟨u, p ++ [u], c ++ [u], s, by simp [List.append_assoc], hlast p _, by simp, hlast c u⟩

private theorem getLastD_split {i u : V} {p c s : List V} (hp : p.getLastD i = u)
    (hcu : c.getLastD u = u) : (p ++ c ++ s).getLastD i = (p ++ s).getLastD i := by
  rw [List.getLastD_append, List.getLastD_append, List.getLastD_append, hp, hcu]

private theorem walkWeight_split_absorb {S : Type*} [Semiring S] {W : Matrix V V S}
    {i u : V} {p c s : List V} (hp : p.getLastD i = u) (hcu : c.getLastD u = u)
    (hc : 1 + walkWeight W u c = 1) :
    walkWeight W i (p ++ s) + walkWeight W i (p ++ c ++ s) = walkWeight W i (p ++ s) := by
  rw [walkWeight_append W i p s, hp, walkWeight_append W i (p ++ c) s,
    List.getLastD_append, hp, hcu, walkWeight_append W i p c, hp]
  calc walkWeight W i p * walkWeight W u s +
        walkWeight W i p * walkWeight W u c * walkWeight W u s
      = walkWeight W i p * (1 + walkWeight W u c) * walkWeight W u s := by
          rw [mul_add, mul_one, add_mul]
    _ = walkWeight W i p * walkWeight W u s := by rw [hc, mul_one]

/-- **Algebraic cycle removal.** Under cycle absorption, every walk is absorbed by a walk with the
same endpoints and no repeated vertex. Does not require commutativity of multiplication. -/
theorem exists_nodup_walk_absorb {S : Type*} [Semiring S] [IsAddIdempotent S]
    {W : Matrix V V S} (hW : CycleAbsorbed W) (i : V) (l : List V) :
    ∃ l' : List V, (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      walkWeight W i l' + walkWeight W i l = walkWeight W i l' := by
  induction l using (_root_.measure List.length).wf.induction with
  | h l ih =>
    by_cases hnd : (i :: l).Nodup
    · exact ⟨l, hnd, rfl, add_self_idem _⟩
    · obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup i l hnd
      have hcpos : 0 < c.length := List.length_pos_iff.2 hc
      obtain ⟨l', hnd', hlast, habs⟩ :=
        ih (p ++ s) (show (p ++ s).length < (p ++ c ++ s).length by
          simp only [List.length_append]; omega)
      refine ⟨l', hnd', by rw [hlast, getLastD_split hp hcu], ?_⟩
      exact absorb_trans habs (walkWeight_split_absorb hp hcu (hW u c hcu))

/-- Closed walks are absorbed by `1` as soon as closed walks of length at most `card V` are. -/
theorem cycleAbsorbed_of_forall_length_le [Fintype V] {S : Type*} [Semiring S]
    {W : Matrix V V S}
    (h : ∀ (i : V) (l : List V), l.length ≤ Fintype.card V → l.getLastD i = i →
      1 + walkWeight W i l = 1) : CycleAbsorbed W := by
  intro i l hl
  induction l using (_root_.measure List.length).wf.induction generalizing i with
  | h l ih =>
    by_cases hnd : l.Nodup
    · exact h i l hnd.length_le_card hl
    · rcases l with _ | ⟨v, l'⟩
      · exact absurd List.nodup_nil hnd
      obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup v l' hnd
      have hp' : (v :: p).getLastD i = u := by rw [List.getLastD_cons, hp]
      have hcpos : 0 < c.length := List.length_pos_iff.2 hc
      have hshort : ((v :: p) ++ s).length < ((v :: p) ++ c ++ s).length := by
        simp only [List.length_append]; omega
      have hcycle : c.length < ((v :: p) ++ c ++ s).length := by
        simp only [List.length_append, List.length_cons]; omega
      have h1 : 1 + walkWeight W i ((v :: p) ++ s) = 1 :=
        ih ((v :: p) ++ s) hshort i (by rw [← getLastD_split hp' hcu]; exact hl)
      have h2 : 1 + walkWeight W u c = 1 := ih c hcycle u hcu
      change 1 + walkWeight W i ((v :: p) ++ c ++ s) = 1
      calc 1 + walkWeight W i ((v :: p) ++ c ++ s)
          = (1 + walkWeight W i ((v :: p) ++ s)) + walkWeight W i ((v :: p) ++ c ++ s) := by
              rw [h1]
        _ = 1 + (walkWeight W i ((v :: p) ++ s) + walkWeight W i ((v :: p) ++ c ++ s)) := by
              rw [add_assoc]
        _ = 1 + walkWeight W i ((v :: p) ++ s) := by
              rw [walkWeight_split_absorb hp' hcu h2]
        _ = 1 := h1

/-- Under cycle absorption, `1 + W` replaces the diagonal by `1`. -/
theorem one_add_eq_withOneDiag_of_cycleAbsorbed [DecidableEq V] {S : Type*} [Semiring S]
    {W : Matrix V V S} (hW : CycleAbsorbed W) : 1 + W = withOneDiag W := by
  ext i j
  rw [Matrix.add_apply]
  by_cases h : i = j
  · subst h
    simp only [withOneDiag, Matrix.one_apply_eq, ↓reduceIte]
    simpa [walkWeight] using hW i [i] rfl
  · simp [withOneDiag, Matrix.one_apply_ne h, h]

end Walks

/-! ### Finite walk collections, matrix powers, and Floyd–Warshall -/

section MatrixPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All vertex lists of exact length `m`. -/
private def allListsOfLen (m : ℕ) : Finset (List V) :=
  (Finset.univ : Finset (Fin m → V)).image List.ofFn

private theorem mem_allListsOfLen {m : ℕ} {l : List V} :
    l ∈ allListsOfLen m ↔ l.length = m := by
  simp only [allListsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro h
    refine ⟨fun k => l[k.val]'(h ▸ k.isLt), ?_⟩
    apply List.ext_getElem (by rw [List.length_ofFn, h])
    intro n hn _
    simp

/-- All walks from `i` to `j` of exact length `m`. -/
def walksOfLen (m : ℕ) (i j : V) : Finset (List V) :=
  (allListsOfLen m).filter fun l => l.getLastD i = j

theorem mem_walksOfLen {m : ℕ} {i j : V} {l : List V} :
    l ∈ walksOfLen m i j ↔ l.length = m ∧ l.getLastD i = j := by
  simp only [walksOfLen, Finset.mem_filter, mem_allListsOfLen]

/-- All walks from `i` to `j` of length at most `k`. -/
def walksLe (k : ℕ) (i j : V) : Finset (List V) :=
  (Finset.range (k + 1)).biUnion fun m => walksOfLen m i j

theorem mem_walksLe {k : ℕ} {i j : V} {l : List V} :
    l ∈ walksLe k i j ↔ l.length ≤ k ∧ l.getLastD i = j := by
  simp only [walksLe, Finset.mem_biUnion, Finset.mem_range, mem_walksOfLen, Nat.lt_succ_iff]
  exact ⟨fun ⟨_, hm, hl, hlast⟩ => ⟨hl ▸ hm, hlast⟩,
    fun ⟨hle, hlast⟩ => ⟨l.length, hle, rfl, hlast⟩⟩

/-- All simple walks from `i` to `j` (no repeated vertex, including the start `i`). -/
def simpleWalks (i j : V) : Finset (List V) :=
  (walksLe (Fintype.card V - 1) i j).filter fun l => (i :: l).Nodup

theorem mem_simpleWalks {i j : V} {l : List V} :
    l ∈ simpleWalks i j ↔ (i :: l).Nodup ∧ l.getLastD i = j := by
  simp only [simpleWalks, Finset.mem_filter, mem_walksLe]
  refine ⟨fun ⟨⟨_, hlast⟩, hnd⟩ => ⟨hnd, hlast⟩, fun ⟨hnd, hlast⟩ => ⟨⟨?_, hlast⟩, hnd⟩⟩
  have h := hnd.length_le_card
  simp only [List.length_cons] at h
  omega

/-- The sum of weights of all simple walks from `i` to `j`. -/
@[expose] def simpleWalkSum {S : Type*} [AddCommMonoid S] [Mul S] [One S]
    (W : Matrix V V S) (i j : V) : S :=
  ∑ l ∈ simpleWalks i j, walkWeight W i l

private theorem pairwiseDisjoint_image_cons (f : V → Finset (List V)) :
    Set.PairwiseDisjoint (Finset.univ : Finset V) fun v => (f v).image (List.cons v) := by
  intro u _ v _ huv
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hu hv
  simp only [Finset.mem_image] at hu hv
  obtain ⟨_, _, rfl⟩ := hu
  obtain ⟨_, _, hcons⟩ := hv
  exact huv (List.cons.inj hcons).1.symm

/-- **Exact walk-sum expansion of matrix powers** (over any semiring `S`, not necessarily idempotent
or commutative): `(W ^ m) i j` is the sum of `walkWeight W i l` over all `m`-edge walks from `i`
to `j`. -/
theorem pow_apply_eq_sum_walksOfLen {S : Type*} [Semiring S] (W : Matrix V V S) :
    ∀ (m : ℕ) (i j : V), (W ^ m) i j = ∑ l ∈ walksOfLen m i j, walkWeight W i l
  | 0, i, j => by
    rw [pow_zero]
    rcases eq_or_ne i j with rfl | hij
    · have hset : walksOfLen 0 i i = {[]} := by
        ext l
        simp only [mem_walksOfLen, List.length_eq_zero_iff, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ List.getLastD_nil⟩⟩
      simp [hset]
    · have hset : walksOfLen 0 i j = ∅ := by
        ext l
        simp only [mem_walksOfLen, List.length_eq_zero_iff, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact hij
      simp [Matrix.one_apply_ne hij, hset]
  | m + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    have hset : walksOfLen (m + 1) i j =
        Finset.univ.biUnion fun v : V => (walksOfLen m v j).image (List.cons v) := by
      ext l
      simp only [mem_walksOfLen, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
      constructor
      · rintro ⟨hlen, hlast⟩
        cases l with
        | nil => simp at hlen
        | cons v l =>
          exact ⟨v, l, ⟨Nat.succ.inj hlen, List.getLastD_cons ▸ hlast⟩, rfl⟩
      · rintro ⟨v, l, ⟨hlen, hlast⟩, rfl⟩
        exact ⟨by simp [hlen], by rw [List.getLastD_cons, hlast]⟩
    rw [hset, Finset.sum_biUnion (pairwiseDisjoint_image_cons fun v => walksOfLen m v j)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      pow_apply_eq_sum_walksOfLen W m v j, Finset.mul_sum]
    rfl

/-- **Bounded-length walk-sum expansion of `(1 + W) ^ k`** over any additively idempotent semiring:
`((1 + W) ^ k) i j` is the sum of `walkWeight W i l` over all walks from `i` to `j` with at most
`k` edges. -/
theorem one_add_pow_apply_eq_sum_walksLe {S : Type*} [Semiring S] [IsAddIdempotent S]
    (W : Matrix V V S) :
    ∀ (k : ℕ) (i j : V), ((1 + W) ^ k) i j = ∑ l ∈ walksLe k i j, walkWeight W i l
  | 0, i, j => by
    have hset : walksLe 0 i j = walksOfLen 0 i j := by
      ext l
      simp [mem_walksLe, mem_walksOfLen]
    rw [pow_zero, hset, ← pow_zero W, pow_apply_eq_sum_walksOfLen]
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [Matrix.add_apply, add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ v : V, (1 : Matrix V V S) i v * ((1 + W) ^ k) v j) = ((1 + W) ^ k) i j := by
      rw [← Matrix.mul_apply, one_mul]
    rw [h1, one_add_pow_apply_eq_sum_walksLe W k i j]
    have h2 : (∑ v : V, W i v * ((1 + W) ^ k) v j) =
        ∑ l ∈ Finset.univ.biUnion (fun v : V => (walksLe k v j).image (List.cons v)),
          walkWeight W i l := by
      rw [Finset.sum_biUnion (pairwiseDisjoint_image_cons fun v => walksLe k v j)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
        one_add_pow_apply_eq_sum_walksLe W k v j, Finset.mul_sum]
      rfl
    rw [h2, sum_union_of_add_idem]
    congr 1
    ext l
    simp only [Finset.mem_union, mem_walksLe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and]
    constructor
    · rintro (⟨hle, hlast⟩ | ⟨v, l', ⟨hle, hlast⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hle, hlast⟩
      · exact ⟨Nat.succ_le_succ hle, by rw [List.getLastD_cons, hlast]⟩
    · rintro ⟨hle, hlast⟩
      cases l with
      | nil => exact Or.inl ⟨Nat.zero_le k, hlast⟩
      | cons v l' =>
        exact Or.inr ⟨v, l', ⟨Nat.le_of_succ_le_succ hle, List.getLastD_cons ▸ hlast⟩, rfl⟩

section CycleAbsorbedResults

variable {S : Type*} [Semiring S] [IsAddIdempotent S] {W : Matrix V V S}

/-- Under cycle absorption, `simpleWalkSum W i j` absorbs the weight of every walk from `i` to `j`.
-/
theorem simpleWalkSum_absorb_walkWeight (hW : CycleAbsorbed W) {i j : V} (l : List V)
    (hl : l.getLastD i = j) :
    simpleWalkSum W i j + walkWeight W i l = simpleWalkSum W i j := by
  obtain ⟨l', hnd', hlast', habs⟩ := exists_nodup_walk_absorb hW i l
  have hmem : l' ∈ simpleWalks i j := mem_simpleWalks.mpr ⟨hnd', hlast'.trans hl⟩
  exact absorb_trans (sum_absorb_of_mem (walkWeight W i) hmem) habs

omit [IsAddIdempotent S] in
/-- **Algebraic path criterion.** `D i j = simpleWalkSum W i j` if `simpleWalkSum W i j` absorbs
`D i j` and `D i j` absorbs every simple walk from `i` to `j`. -/
theorem eq_simpleWalkSum_of_absorb {D : Matrix V V S} {i j : V}
    (hsound : simpleWalkSum W i j + D i j = simpleWalkSum W i j)
    (hcomplete : ∀ l, (i :: l).Nodup → l.getLastD i = j →
      D i j + walkWeight W i l = D i j) :
    D i j = simpleWalkSum W i j := by
  have h1 : D i j + simpleWalkSum W i j = D i j :=
    absorb_sum fun l hl => hcomplete l (mem_simpleWalks.mp hl).1 (mem_simpleWalks.mp hl).2
  rw [← h1, add_comm, hsound]

/-- **All-pairs path sums as matrix powers.** Over any idempotent semiring, under `CycleAbsorbed W`,
`((1 + W) ^ k) i j = simpleWalkSum W i j` for every `k ≥ card V - 1`. -/
theorem one_add_pow_apply_eq_simpleWalkSum (hW : CycleAbsorbed W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    ((1 + W) ^ k) i j = simpleWalkSum W i j := by
  rw [one_add_pow_apply_eq_sum_walksLe]
  have hsub : simpleWalks i j ⊆ walksLe k i j := fun l hl => by
    obtain ⟨hnd, hlast⟩ := mem_simpleWalks.mp hl
    have hlen := hnd.length_le_card
    simp only [List.length_cons] at hlen
    exact mem_walksLe.mpr ⟨by omega, hlast⟩
  have h1 : simpleWalkSum W i j + ∑ l ∈ walksLe k i j, walkWeight W i l = simpleWalkSum W i j :=
    absorb_sum fun l hl => simpleWalkSum_absorb_walkWeight hW l (mem_walksLe.mp hl).2
  have h2 : (∑ l ∈ walksLe k i j, walkWeight W i l) + simpleWalkSum W i j =
      ∑ l ∈ walksLe k i j, walkWeight W i l :=
    absorb_sum fun l hl => sum_absorb_of_mem (walkWeight W i) (hsub hl)
  rw [← h2, add_comm, h1]

/-- Under cycle absorption, the powers of `1 + W` stabilize at `card V - 1`. -/
theorem one_add_pow_eq_of_cycleAbsorbed (hW : CycleAbsorbed W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) :
    (1 + W) ^ k = (1 + W) ^ (Fintype.card V - 1) := by
  ext i j
  rw [one_add_pow_apply_eq_simpleWalkSum hW hk, one_add_pow_apply_eq_simpleWalkSum hW le_rfl]

/-- Under cycle absorption, `(withOneDiag W ^ k) i j = simpleWalkSum W i j` for `k ≥ card V - 1`. -/
theorem withOneDiag_pow_apply_eq_simpleWalkSum (hW : CycleAbsorbed W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    (withOneDiag W ^ k) i j = simpleWalkSum W i j :=
  one_add_eq_withOneDiag_of_cycleAbsorbed hW ▸ one_add_pow_apply_eq_simpleWalkSum hW hk i j

/-- **Algebraic cycle-absorption test.** `W` is cycle-absorbed iff `1` absorbs every diagonal entry
of `(1 + W) ^ card V`. -/
theorem cycleAbsorbed_iff_one_add_pow_diag :
    CycleAbsorbed W ↔ ∀ i, 1 + ((1 + W) ^ Fintype.card V) i i = 1 := by
  constructor
  · intro hW i
    rw [one_add_pow_apply_eq_sum_walksLe]
    exact absorb_sum fun l hl => hW i l (mem_walksLe.mp hl).2
  · intro h
    refine cycleAbsorbed_of_forall_length_le fun i l hlen hl => ?_
    have hi := h i
    rw [one_add_pow_apply_eq_sum_walksLe] at hi
    exact absorb_trans hi (sum_absorb_of_mem (walkWeight W i) (mem_walksLe.mpr ⟨hlen, hl⟩))

/-! #### Generalized Floyd–Warshall over idempotent semirings -/

private structure SemiringFWInv (W : Matrix V V S) (P : Set V) (D : Matrix V V S) : Prop where
  sound : ∀ i j, simpleWalkSum W i j + D i j = simpleWalkSum W i j
  complete : ∀ i (l : List V), (i :: l).Nodup → (∀ v ∈ l.dropLast, v ∈ P) →
    D i (l.getLastD i) + walkWeight W i l = D i (l.getLastD i)

private theorem simpleWalkSum_absorb_mul (hW : CycleAbsorbed W) (i k j : V) :
    simpleWalkSum W i j + simpleWalkSum W i k * simpleWalkSum W k j = simpleWalkSum W i j := by
  simp only [simpleWalkSum, Finset.mul_sum, Finset.sum_mul]
  refine absorb_sum fun l₂ hl₂ => absorb_sum fun l₁ hl₁ => ?_
  have h1 := (mem_simpleWalks.mp hl₁).2
  have h2 := (mem_simpleWalks.mp hl₂).2
  rw [← h1, ← walkWeight_append]
  exact simpleWalkSum_absorb_walkWeight hW (l₁ ++ l₂) (by rw [List.getLastD_append, h1, h2])

private theorem semiringFWInv_withOneDiag (hW : CycleAbsorbed W) :
    SemiringFWInv W ∅ (withOneDiag W) where
  sound i j := by
    rcases eq_or_ne i j with rfl | h
    · simpa [withOneDiag] using simpleWalkSum_absorb_walkWeight hW [] rfl
    · simpa [withOneDiag, h] using simpleWalkSum_absorb_walkWeight hW [j] rfl
  complete i l hnd hP := by
    match l, hnd, hP with
    | [], _, _ => simp [withOneDiag, add_self_idem]
    | [v], hnd, _ =>
      have hne : i ≠ v := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      simp [withOneDiag, hne, add_self_idem]
    | v :: _ :: _, _, hP => exact absurd (hP v (by simp)) (Set.notMem_empty _)

private theorem SemiringFWInv.step (hW : CycleAbsorbed W) {P : Set V} {D : Matrix V V S}
    (h : SemiringFWInv W P D) (k : V) : SemiringFWInv W (insert k P) (fwStep D k) where
  sound i j := by
    dsimp only [fwStep]
    exact absorb_add (h.sound i j)
      (absorb_trans (simpleWalkSum_absorb_mul hW i k j) (absorb_mul (h.sound i k) (h.sound k j)))
  complete i l hnd hP := by
    dsimp only [fwStep]
    by_cases hk : k ∈ l
    · obtain ⟨s, u, rfl⟩ := List.append_of_mem hk
      have hlast₁ : (s ++ [k]).getLastD i = k := by simp
      have hnd₂ : (k :: u).Nodup := hnd.sublist (by simp)
      have hP₁ : ∀ v ∈ (s ++ [k]).dropLast, v ∈ P := fun v hv => by
        rw [List.dropLast_concat] at hv
        have hvk : v ≠ k := fun he =>
          (List.nodup_append.1 (List.nodup_cons.1 hnd).2).2.2 k (he ▸ hv) k List.mem_cons_self rfl
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_append_left _ hv
        exact (Set.mem_insert_iff.1 (hP v hmem)).resolve_left hvk
      have hP₂ : ∀ v ∈ u.dropLast, v ∈ P := fun v hv => by
        have hvk : v ≠ k := fun he => (List.nodup_cons.1 hnd₂).1 (he ▸ List.dropLast_subset _ hv)
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil (by rintro rfl; simp at hv)]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
        exact (Set.mem_insert_iff.1 (hP v hmem)).resolve_left hvk
      have h1 := hlast₁ ▸ h.complete i (s ++ [k]) (hnd.sublist (by simp)) hP₁
      have h2 := h.complete k u hnd₂ hP₂
      rw [List.append_cons, List.getLastD_append, hlast₁, walkWeight_append, hlast₁, add_assoc,
        absorb_mul h1 h2]
    · have hP' : ∀ v ∈ l.dropLast, v ∈ P := by
        intro v hv
        have hvk : v ≠ k := fun h' => hk (h' ▸ List.dropLast_subset _ hv)
        simpa [hvk] using hP v hv
      rw [add_right_comm, h.complete i l hnd hP']

private theorem SemiringFWInv.foldl (hW : CycleAbsorbed W) {P : Set V} {D : Matrix V V S}
    (h : SemiringFWInv W P D) (ks : List V) :
    SemiringFWInv W (P ∪ {v | v ∈ ks}) (ks.foldl fwStep D) := by
  induction ks generalizing P D with
  | nil => simpa using h
  | cons k ks ih =>
    have e : P ∪ {v | v ∈ k :: ks} = insert k P ∪ {v | v ∈ ks} :=
      Set.ext fun _ => by simp [or_left_comm, or_assoc]
    rw [List.foldl_cons, e]
    exact ih (h.step hW k)

/-- **Algebraic Floyd–Warshall correctness** ([Mohri2002], [Lehmann1977]): over any additively
idempotent semiring, if `W` is cycle-absorbed and `ks` contains every vertex, then running `fwStep`
over `ks` from `withOneDiag W` yields `simpleWalkSum W`. -/
theorem foldl_fwStep_apply_eq_simpleWalkSum (hW : CycleAbsorbed W) {ks : List V}
    (hks : ∀ v, v ∈ ks) (i j : V) :
    (ks.foldl fwStep (withOneDiag W)) i j = simpleWalkSum W i j := by
  have h := (semiringFWInv_withOneDiag hW).foldl hW ks
  exact eq_simpleWalkSum_of_absorb (h.sound i j) fun l hnd hl =>
    hl ▸ h.complete i l hnd fun v _ => by simp [hks v]

/-- Under cycle absorption, Floyd–Warshall and matrix powering produce the exact same matrix. -/
theorem foldl_fwStep_eq_one_add_pow (hW : CycleAbsorbed W) {ks : List V} (hks : ∀ v, v ∈ ks) :
    ks.foldl fwStep (withOneDiag W) = (1 + W) ^ (Fintype.card V - 1) := by
  ext i j
  rw [foldl_fwStep_apply_eq_simpleWalkSum hW hks, one_add_pow_apply_eq_simpleWalkSum hW le_rfl]

end CycleAbsorbedResults

end MatrixPaths

/-! ### Lehmann's algorithm over arbitrary Kleene algebras -/

section KleeneClosure

variable {V : Type*} {S : Type*} [KleeneAlgebra S]

/-- When `D k k ≤ 1`, `(D k k)∗ = 1` and Lehmann's pivot step collapses to `fwStep`. -/
theorem fwStarStep_eq_fwStep_of_le_one {D : Matrix V V S} {k : V} (hk : D k k ≤ 1) :
    fwStarStep D k = fwStep D k := by
  ext i j
  simp [fwStarStep, fwStep, kstar_eq_one.mpr hk]

/-- Over a zero-closed Kleene algebra, Lehmann's pivot step coincides unconditionally with `fwStep`.
-/
theorem fwStarStep_eq_fwStep_of_zeroClosed [IsZeroClosed S] (D : Matrix V V S) (k : V) :
    fwStarStep D k = fwStep D k :=
  fwStarStep_eq_fwStep_of_le_one (add_eq_left_iff_le.mp (IsZeroClosed.one_add _))

/-- Pivot-set invariant of Lehmann's algorithm: `D` contains `W`, is closed under splicing at every
pivot in `P`, and is least among all such matrices. -/
private structure LehmannInv (W : Matrix V V S) (P : Set V) (D : Matrix V V S) : Prop where
  le_self : ∀ i j, W i j ≤ D i j
  splice : ∀ p ∈ P, ∀ i j, D i p * D p j ≤ D i j
  least : ∀ Y : Matrix V V S, (∀ i j, W i j ≤ Y i j) →
    (∀ p ∈ P, ∀ i j, Y i p * Y p j ≤ Y i j) → ∀ i j, D i j ≤ Y i j

private theorem lehmannInv_empty (W : Matrix V V S) : LehmannInv W ∅ W where
  le_self _ _ := le_rfl
  splice _ hp := hp.elim
  least _ hW _ := hW

private theorem LehmannInv.step {W : Matrix V V S} {P : Set V} {D : Matrix V V S}
    (h : LehmannInv W P D) (k : V) : LehmannInv W (insert k P) (fwStarStep D k) where
  le_self i j := (h.le_self i j).trans le_self_add
  splice p hp i j := by
    dsimp only [fwStarStep]
    rw [add_mul, mul_add, mul_add]
    have h1 : D i k * (D k k)∗ * D k j ≤ D i j + D i k * (D k k)∗ * D k j := le_add_self
    rcases Set.mem_insert_iff.mp hp with hpk | hpP
    · subst hpk
      have hk1 : D i p * D p j ≤ D i p * (D p p)∗ * D p j := by
        calc D i p * D p j = D i p * 1 * D p j := by rw [mul_one]
          _ ≤ D i p * (D p p)∗ * D p j := by gcongr; exact one_le_kstar
      have hk2 : D i p * (D p p * (D p p)∗ * D p j) ≤ D i p * (D p p)∗ * D p j := by
        calc D i p * (D p p * (D p p)∗ * D p j)
            = D i p * (D p p * (D p p)∗) * D p j := by simp only [mul_assoc]
          _ ≤ D i p * (D p p)∗ * D p j := by gcongr; exact mul_kstar_le_kstar
      have hk3 : D i p * (D p p)∗ * D p p * D p j ≤ D i p * (D p p)∗ * D p j := by
        calc D i p * (D p p)∗ * D p p * D p j
            = D i p * ((D p p)∗ * D p p) * D p j := by simp only [mul_assoc]
          _ ≤ D i p * (D p p)∗ * D p j := by gcongr; exact kstar_mul_le_kstar
      have hk4 : D i p * (D p p)∗ * D p p * (D p p * (D p p)∗ * D p j) ≤
          D i p * (D p p)∗ * D p j := by
        calc D i p * (D p p)∗ * D p p * (D p p * (D p p)∗ * D p j)
            = D i p * (((D p p)∗ * D p p) * (D p p * (D p p)∗)) * D p j := by
                simp only [mul_assoc]
          _ ≤ D i p * ((D p p)∗ * (D p p)∗) * D p j := by
                gcongr
                · exact kstar_mul_le_kstar
                · exact mul_kstar_le_kstar
          _ = D i p * (D p p)∗ * D p j := by rw [kstar_mul_kstar]
      exact add_le (add_le (hk1.trans h1) (hk2.trans h1)) (add_le (hk3.trans h1) (hk4.trans h1))
    · have hp1 : D i p * D p j ≤ D i j + D i k * (D k k)∗ * D k j :=
        (h.splice p hpP i j).trans le_self_add
      have hp2 : D i p * (D p k * (D k k)∗ * D k j) ≤ D i k * (D k k)∗ * D k j := by
        calc D i p * (D p k * (D k k)∗ * D k j)
            = (D i p * D p k) * (D k k)∗ * D k j := by simp only [mul_assoc]
          _ ≤ D i k * (D k k)∗ * D k j := by gcongr; exact h.splice p hpP i k
      have hp3 : D i k * (D k k)∗ * D k p * D p j ≤ D i k * (D k k)∗ * D k j := by
        calc D i k * (D k k)∗ * D k p * D p j
            = D i k * (D k k)∗ * (D k p * D p j) := by simp only [mul_assoc]
          _ ≤ D i k * (D k k)∗ * D k j := by gcongr; exact h.splice p hpP k j
      have hp4 : D i k * (D k k)∗ * D k p * (D p k * (D k k)∗ * D k j) ≤
          D i k * (D k k)∗ * D k j := by
        calc D i k * (D k k)∗ * D k p * (D p k * (D k k)∗ * D k j)
            = D i k * ((D k k)∗ * (D k p * D p k) * (D k k)∗) * D k j := by
                simp only [mul_assoc]
          _ ≤ D i k * ((D k k)∗ * D k k * (D k k)∗) * D k j := by
                gcongr; exact h.splice p hpP k k
          _ ≤ D i k * ((D k k)∗ * (D k k)∗) * D k j := by
                gcongr; exact kstar_mul_le_kstar
          _ = D i k * (D k k)∗ * D k j := by rw [kstar_mul_kstar]
      exact add_le (add_le hp1 (hp2.trans h1)) (add_le (hp3.trans h1) (hp4.trans h1))
  least Y hWY hY i j := by
    have hDY : ∀ u v, D u v ≤ Y u v :=
      h.least Y hWY fun p hp => hY p (Set.mem_insert_of_mem k hp)
    dsimp only [fwStarStep]
    refine add_le (hDY i j) ?_
    calc D i k * (D k k)∗ * D k j
        ≤ Y i k * (Y k k)∗ * Y k j := by
          gcongr
          · exact hDY i k
          · exact hDY k k
          · exact hDY k j
      _ = Y i k * ((Y k k)∗ * Y k j) := mul_assoc _ _ _
      _ ≤ Y i k * Y k j := by gcongr; exact kstar_mul_le_self (hY k (Set.mem_insert k P) k j)
      _ ≤ Y i j := hY k (Set.mem_insert k P) i j

private theorem LehmannInv.foldl {W : Matrix V V S} {P : Set V} {D : Matrix V V S}
    (h : LehmannInv W P D) (ks : List V) :
    LehmannInv W (P ∪ {v | v ∈ ks}) (ks.foldl fwStarStep D) := by
  induction ks generalizing P D with
  | nil => simpa using h
  | cons k ks ih =>
    have e : P ∪ {v | v ∈ k :: ks} = insert k P ∪ {v | v ∈ ks} :=
      Set.ext fun _ => by simp [or_left_comm, or_assoc]
    rw [List.foldl_cons, e]
    exact ih (h.step k)

private theorem fwStarStep_mul_vec_le {D : Matrix V V S} {x : V → S}
    (hx : ∀ i j, D i j * x j ≤ x i) (k : V) (i j : V) :
    fwStarStep D k i j * x j ≤ x i := by
  dsimp only [fwStarStep]
  rw [add_mul]
  refine add_le (hx i j) ?_
  calc D i k * (D k k)∗ * D k j * x j
      = D i k * ((D k k)∗ * (D k j * x j)) := by simp only [mul_assoc]
    _ ≤ D i k * ((D k k)∗ * x k) := by gcongr; exact hx k j
    _ ≤ D i k * x k := by gcongr; exact kstar_mul_le_self (hx k k)
    _ ≤ x i := hx i k

private theorem foldl_fwStarStep_mul_vec_le {W : Matrix V V S} {x : V → S}
    (hx : ∀ i j, W i j * x j ≤ x i) (ks : List V) (i j : V) :
    (ks.foldl fwStarStep W) i j * x j ≤ x i := by
  induction ks generalizing W with
  | nil => exact hx i j
  | cons k ks ih => exact ih (fwStarStep_mul_vec_le hx k)

private theorem vec_mul_fwStarStep_le {D : Matrix V V S} {x : V → S}
    (hx : ∀ i j, x i * D i j ≤ x j) (k : V) (i j : V) :
    x i * fwStarStep D k i j ≤ x j := by
  dsimp only [fwStarStep]
  rw [mul_add]
  refine add_le (hx i j) ?_
  calc x i * (D i k * (D k k)∗ * D k j)
      = ((x i * D i k) * (D k k)∗) * D k j := by simp only [mul_assoc]
    _ ≤ (x k * (D k k)∗) * D k j := by gcongr; exact hx i k
    _ ≤ x k * D k j := by gcongr; exact mul_kstar_le_self (hx k k)
    _ ≤ x j := hx k j

private theorem vec_mul_foldl_fwStarStep_le {W : Matrix V V S} {x : V → S}
    (hx : ∀ i j, x i * W i j ≤ x j) (ks : List V) (i j : V) :
    x i * (ks.foldl fwStarStep W) i j ≤ x j := by
  induction ks generalizing W with
  | nil => exact hx i j
  | cons k ks ih => exact ih (vec_mul_fwStarStep_le hx k)

private theorem sum_le_of_forall {ι : Type*} {s : Finset ι} {f : ι → S} {c : S}
    (h : ∀ x ∈ s, f x ≤ c) : ∑ x ∈ s, f x ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private theorem le_sum_of_mem {ι : Type*} {s : Finset ι} (f : ι → S) {a : ι} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x :=
  add_eq_left_iff_le.mp (sum_absorb_of_mem f ha)

/-- `1 ≤ kleeneClosure ks W` entrywise. -/
theorem one_le_kleeneClosure [DecidableEq V] (ks : List V) (W : Matrix V V S) (i j : V) :
    (1 : Matrix V V S) i j ≤ kleeneClosure ks W i j :=
  le_self_add

/-- `W ≤ kleeneClosure ks W` entrywise. -/
theorem le_kleeneClosure [DecidableEq V] (ks : List V) (W : Matrix V V S) (i j : V) :
    W i j ≤ kleeneClosure ks W i j :=
  ((lehmannInv_empty W).foldl ks).le_self i j |>.trans le_add_self

section FintypeKleene

variable [Fintype V] [DecidableEq V]

/-- **Lehmann's left induction law** ([Lehmann1977]): if `W * X ≤ X` entrywise, then
`kleeneClosure ks W * X ≤ X` entrywise. -/
theorem kleeneClosure_mul_le {ks : List V} {W X : Matrix V V S}
    (hX : ∀ i j, (W * X) i j ≤ X i j) (i j : V) :
    (kleeneClosure ks W * X) i j ≤ X i j := by
  have hcol : ∀ u v, W u v * X v j ≤ X u j := fun u v =>
    (le_sum_of_mem (fun k => W u k * X k j) (Finset.mem_univ v)).trans (hX u j)
  rw [kleeneClosure, add_mul, one_mul, Matrix.add_apply]
  refine add_le le_rfl (sum_le_of_forall fun k _ => ?_)
  exact foldl_fwStarStep_mul_vec_le hcol ks i k

/-- **Lehmann's right induction law** ([Lehmann1977]): if `X * W ≤ X` entrywise, then
`X * kleeneClosure ks W ≤ X` entrywise. -/
theorem mul_kleeneClosure_le {ks : List V} {W X : Matrix V V S}
    (hX : ∀ i j, (X * W) i j ≤ X i j) (i j : V) :
    (X * kleeneClosure ks W) i j ≤ X i j := by
  have hrow : ∀ u v, X i u * W u v ≤ X i v := fun u v =>
    (le_sum_of_mem (fun k => X i k * W k v) (Finset.mem_univ u)).trans (hX i v)
  rw [kleeneClosure, mul_add, mul_one, Matrix.add_apply]
  refine add_le le_rfl (sum_le_of_forall fun k _ => ?_)
  exact vec_mul_foldl_fwStarStep_le hrow ks k j

omit [DecidableEq V] in
private theorem foldl_fwStarStep_mul_le {ks : List V} (hks : ∀ v, v ∈ ks) (W : Matrix V V S)
    (a b : V) : (ks.foldl fwStarStep W * W) a b ≤ ks.foldl fwStarStep W a b :=
  let hinv := (lehmannInv_empty W).foldl ks
  sum_le_of_forall fun p _ => by
    calc (ks.foldl fwStarStep W) a p * W p b
        ≤ (ks.foldl fwStarStep W) a p * (ks.foldl fwStarStep W) p b := by
          gcongr; exact hinv.le_self p b
      _ ≤ (ks.foldl fwStarStep W) a b := hinv.splice p (Set.mem_union_right _ (hks p)) a b

/-- **Lehmann's left fixed-point equation** ([Lehmann1977]): for any pivot list `ks` covering `V`,
`1 + W * kleeneClosure ks W = kleeneClosure ks W`. -/
theorem one_add_mul_kleeneClosure {ks : List V} (hks : ∀ v, v ∈ ks) (W : Matrix V V S) :
    1 + W * kleeneClosure ks W = kleeneClosure ks W := by
  set D := ks.foldl fwStarStep W
  have hinv := (lehmannInv_empty W).foldl ks
  have hsplice : ∀ p i j, D i p * D p j ≤ D i j := fun p =>
    hinv.splice p (Set.mem_union_right _ (hks p))
  have hWD : ∀ i j, (W * D) i j ≤ D i j := fun i j =>
    sum_le_of_forall fun p _ => by
      calc W i p * D p j ≤ D i p * D p j := by gcongr; exact hinv.le_self i p
        _ ≤ D i j := hsplice p i j
  have hDW : ∀ i j, (D * W) i j ≤ D i j := foldl_fwStarStep_mul_le hks W
  have hDD : ∀ i j, (D * D) i j ≤ D i j := fun i j =>
    sum_le_of_forall fun p _ => hsplice p i j
  ext i j
  apply le_antisymm
  · rw [kleeneClosure, mul_add, mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    exact add_le le_self_add (add_le ((hinv.le_self i j).trans le_add_self)
      ((hWD i j).trans le_add_self))
  · have hD_le : ∀ u v, D u v ≤ (W * kleeneClosure ks W) u v := by
      refine hinv.least (W * kleeneClosure ks W) (fun u v => ?_) (fun p _ u v => ?_)
      · calc W u v = (W * (1 : Matrix V V S)) u v := by rw [mul_one]
          _ ≤ (W * kleeneClosure ks W) u v := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            refine Finset.sum_le_sum fun k _ => ?_
            gcongr
            exact one_le_kleeneClosure ks W k v
      · have hle_DM : ∀ a b, (kleeneClosure ks W * W) a b ≤ D a b := fun a b => by
          rw [kleeneClosure, add_mul, one_mul, Matrix.add_apply]
          exact add_le (hinv.le_self a b) (hDW a b)
        have h1 : (W * kleeneClosure ks W) u p * (W * kleeneClosure ks W) p v ≤
            ((W * kleeneClosure ks W) * (W * kleeneClosure ks W)) u v :=
          le_sum_of_mem (fun k => (W * kleeneClosure ks W) u k * (W * kleeneClosure ks W) k v)
            (Finset.mem_univ p)
        refine h1.trans ?_
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kleeneClosure ks W) W (kleeneClosure ks W)]
        have h2 : ∀ a b, (kleeneClosure ks W * W * kleeneClosure ks W) a b ≤
            kleeneClosure ks W a b := fun a b => by
          calc (kleeneClosure ks W * W * kleeneClosure ks W) a b
              = ∑ k, (kleeneClosure ks W * W) a k * kleeneClosure ks W k b := Matrix.mul_apply ..
            _ ≤ ∑ k, D a k * (1 + D) k b := by
                refine Finset.sum_le_sum fun k _ => ?_
                gcongr
                · exact hle_DM a k
                · exact le_rfl
            _ = (D + D * D) a b := by rw [← Matrix.mul_apply, mul_add, mul_one]
            _ ≤ D a b := by rw [Matrix.add_apply]; exact add_le le_rfl (hDD a b)
            _ ≤ kleeneClosure ks W a b := le_add_self
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_le_sum fun k _ => ?_
        gcongr
        exact h2 k v
    rw [kleeneClosure, Matrix.add_apply, Matrix.add_apply]
    exact add_le le_self_add ((hD_le i j).trans le_add_self)

/-- **Lehmann's right fixed-point equation** ([Lehmann1977]): for any pivot list `ks` covering `V`,
`1 + kleeneClosure ks W * W = kleeneClosure ks W`. -/
theorem one_add_kleeneClosure_mul {ks : List V} (hks : ∀ v, v ∈ ks) (W : Matrix V V S) :
    1 + kleeneClosure ks W * W = kleeneClosure ks W := by
  set M := kleeneClosure ks W
  ext i j
  apply le_antisymm
  · have hMW : ∀ u v, (M * W) u v ≤ M u v := fun u v => by
      change ((1 + ks.foldl fwStarStep W) * W) u v ≤ (1 + ks.foldl fwStarStep W) u v
      rw [add_mul, one_mul, Matrix.add_apply, Matrix.add_apply]
      exact add_le ((((lehmannInv_empty W).foldl ks).le_self u v).trans le_add_self)
        ((foldl_fwStarStep_mul_le hks W u v).trans le_add_self)
    rw [Matrix.add_apply]
    exact add_le (one_le_kleeneClosure ks W i j) (hMW i j)
  · have hfix : 1 + W * M = M := one_add_mul_kleeneClosure hks W
    have hWM : ∀ a b, (W * M) a b ≤ M a b := fun a b => by
      nth_rw 2 [← hfix]
      rw [Matrix.add_apply]
      exact le_add_self
    have hstep : ∀ u v, (W * (1 + M * W)) u v ≤ (1 + M * W) u v := fun u v => by
      rw [mul_add, mul_one, Matrix.add_apply, Matrix.add_apply]
      have hW_le_MW : W u v ≤ (M * W) u v := by
        calc W u v = ((1 : Matrix V V S) * W) u v := by rw [one_mul]
          _ ≤ (M * W) u v := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            refine Finset.sum_le_sum fun k _ => ?_
            gcongr
            exact one_le_kleeneClosure ks W u k
      have hWMW : (W * (M * W)) u v ≤ (M * W) u v := by
        rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_le_sum fun k _ => ?_
        gcongr
        exact hWM u k
      exact add_le (hW_le_MW.trans le_add_self) (hWMW.trans le_add_self)
    have hM_le := kleeneClosure_mul_le (ks := ks) hstep i j
    calc M i j = (M * (1 : Matrix V V S)) i j := by rw [mul_one]
      _ ≤ (M * (1 + M * W)) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_le_sum fun k _ => ?_
        gcongr
        rw [Matrix.add_apply]
        exact le_self_add
      _ ≤ (1 + M * W) i j := hM_le

end FintypeKleene

/-- Every walk weight (of any length, including cyclic walks) lies below `kleeneClosure ks W`. -/
theorem walkWeight_le_kleeneClosure [DecidableEq V] {ks : List V} (hks : ∀ v, v ∈ ks)
    (W : Matrix V V S) :
    ∀ (i : V) (l : List V), walkWeight W i l ≤ kleeneClosure ks W i (l.getLastD i)
  | i, [] => by
    simpa [walkWeight] using one_le_kleeneClosure ks W i i
  | i, v :: l => by
    let : Fintype V := ⟨ks.toFinset, fun x => List.mem_toFinset.mpr (hks x)⟩
    rw [walkWeight_cons, List.getLastD_cons]
    have hfix := one_add_mul_kleeneClosure hks W
    calc W i v * walkWeight W v l
        ≤ W i v * kleeneClosure ks W v (l.getLastD v) := by
          gcongr; exact walkWeight_le_kleeneClosure hks W v l
      _ ≤ (W * kleeneClosure ks W) i (l.getLastD v) :=
          le_sum_of_mem (fun k => W i k * kleeneClosure ks W k (l.getLastD v)) (Finset.mem_univ v)
      _ ≤ (1 + W * kleeneClosure ks W) i (l.getLastD v) := le_add_self
      _ = kleeneClosure ks W i (l.getLastD v) := by rw [hfix]

/-- Under cycle absorption, Lehmann's `kleeneClosure` agrees with `ks.foldl fwStep (withOneDiag W)`.
-/
theorem kleeneClosure_eq_of_cycleAbsorbed [DecidableEq V] {ks : List V} (hks : ∀ v, v ∈ ks)
    {W : Matrix V V S} (hW : CycleAbsorbed W) :
    kleeneClosure ks W = ks.foldl fwStep (withOneDiag W) := by
  let : Fintype V := ⟨ks.toFinset, fun x => List.mem_toFinset.mpr (hks x)⟩
  set F := ks.foldl fwStep (withOneDiag W)
  have hF : ∀ i j, F i j = simpleWalkSum W i j := foldl_fwStep_apply_eq_simpleWalkSum hW hks
  have h1F : ∀ i j, (1 : Matrix V V S) i j ≤ F i j := fun i j => by
    rcases eq_or_ne i j with rfl | hne
    · rw [Matrix.one_apply_eq, hF]
      exact le_sum_of_mem (walkWeight W i) (mem_simpleWalks.mpr ⟨List.nodup_singleton i, rfl⟩)
    · rw [Matrix.one_apply_ne hne]
      exact zero_le
  have hWF : ∀ i j, (W * F) i j ≤ F i j := fun i j => by
    rw [Matrix.mul_apply, hF]
    refine sum_le_of_forall fun u _ => ?_
    rw [hF, simpleWalkSum, Finset.mul_sum]
    refine sum_le_of_forall fun l hl => ?_
    have hlast := (mem_simpleWalks.mp hl).2
    exact add_eq_left_iff_le.mp
      (simpleWalkSum_absorb_walkWeight hW (u :: l) (by rw [List.getLastD_cons, hlast]))
  ext i j
  apply le_antisymm
  · calc kleeneClosure ks W i j
        = (kleeneClosure ks W * (1 : Matrix V V S)) i j := by rw [mul_one]
      _ ≤ (kleeneClosure ks W * F) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_le_sum fun k _ => ?_
        gcongr
        exact h1F k j
      _ ≤ F i j := kleeneClosure_mul_le hWF i j
  · rw [hF, simpleWalkSum]
    exact sum_le_of_forall fun l hl =>
      (mem_simpleWalks.mp hl).2 ▸ walkWeight_le_kleeneClosure hks W i l

end KleeneClosure

/-! ### Instantiation 1: Boolean reachability semiring (Warshall transitive closure) -/

/-- The Boolean reachability semiring `(Bool, ∨, ∧, false, true)`. Wrapped as a structure because
Mathlib equips bare `Bool` with its `BooleanRing` (`+ = xor`). -/
@[ext]
structure BoolSemiring where
  /-- The underlying Boolean value. -/
  val : Bool
  deriving @[expose] DecidableEq

namespace BoolSemiring

instance : IdemCommSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  add_assoc a b c := BoolSemiring.ext (Bool.or_assoc a.val b.val c.val)
  zero_add a := BoolSemiring.ext (Bool.false_or a.val)
  add_zero a := BoolSemiring.ext (Bool.or_false a.val)
  add_comm a b := BoolSemiring.ext (Bool.or_comm a.val b.val)
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => exact BoolSemiring.ext (Bool.false_or a.val).symm
    | succ n => exact BoolSemiring.ext (Bool.or_self a.val).symm
  left_distrib a b c := BoolSemiring.ext (Bool.and_or_distrib_left a.val b.val c.val)
  right_distrib a b c := BoolSemiring.ext (Bool.and_or_distrib_right a.val b.val c.val)
  zero_mul a := BoolSemiring.ext (Bool.false_and a.val)
  mul_zero a := BoolSemiring.ext (Bool.and_false a.val)
  mul_assoc a b c := BoolSemiring.ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := BoolSemiring.ext (Bool.true_and a.val)
  mul_one a := BoolSemiring.ext (Bool.and_true a.val)
  mul_comm a b := BoolSemiring.ext (Bool.and_comm a.val b.val)
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := BoolSemiring.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val || b.val⟩
  le_sup_left a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; cases a <;> cases b <;> decide
  le_sup_right a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; cases a <;> cases b <;> decide
  sup_le a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> decide
  bot := ⟨false⟩
  bot_le a := by rcases a with ⟨a⟩; cases a <;> decide
  add_eq_sup _ _ := rfl

instance : DecidableLE BoolSemiring :=
  fun a b => inferInstanceAs (Decidable (a.val ≤ b.val))

@[simp] theorem zero_val : (0 : BoolSemiring).val = false := rfl
@[simp] theorem one_val : (1 : BoolSemiring).val = true := rfl
@[simp] theorem add_val (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := rfl
@[simp] theorem mul_val (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := rfl
@[simp] theorem sup_val (a b : BoolSemiring) : (a ⊔ b).val = (a.val || b.val) := rfl

instance : IsZeroClosed BoolSemiring where
  one_add a := BoolSemiring.ext (Bool.true_or a.val)

instance : KleeneAlgebra BoolSemiring where
  kstar _ := 1
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar a := by rcases a with ⟨a⟩; cases a <;> decide
  kstar_mul_le_kstar a := by rcases a with ⟨a⟩; cases a <;> decide
  mul_kstar_le_self _ b _ := by change b * 1 ≤ b; simp
  kstar_mul_le_self _ b _ := by change 1 * b ≤ b; simp

theorem sum_val_eq_true_iff {ι : Type*} {s : Finset ι} {f : ι → BoolSemiring} :
    (∑ x ∈ s, f x).val = true ↔ ∃ x ∈ s, (f x).val = true := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, ih]

end BoolSemiring

/-- Adjacency matrix over `BoolSemiring` associated with a Boolean relation `r : V → V → Bool`. -/
@[expose] def adjMatrix {V : Type*} (r : V → V → Bool) : Matrix V V BoolSemiring :=
  fun i j => ⟨r i j⟩

private theorem reflTransGen_iff_exists_walk_adjMatrix {V : Type*} (r : V → V → Bool) (i j : V) :
    Relation.ReflTransGen (fun u v => r u v = true) i j ↔
      ∃ l : List V, l.getLastD i = j ∧ (walkWeight (adjMatrix r) i l).val = true := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hl, hw⟩ := ih
      refine ⟨l ++ [c], by simp, ?_⟩
      rw [walkWeight_append, hl, walkWeight_cons, walkWeight_nil, mul_one, BoolSemiring.mul_val,
        hw]
      exact hbc
  · rintro ⟨l, hl, hw⟩
    induction l generalizing i with
    | nil =>
      simp only [List.getLastD_nil] at hl
      rw [hl]
    | cons v l ih =>
      simp only [walkWeight_cons, BoolSemiring.mul_val, Bool.and_eq_true, adjMatrix] at hw
      exact Relation.ReflTransGen.head hw.1 (ih v (List.getLastD_cons ▸ hl) hw.2)

/-- Over `BoolSemiring`, `simpleWalkSum W i j` is `true` iff some walk from `i` to `j` has weight
`true`. -/
theorem simpleWalkSum_boolSemiring_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V BoolSemiring) (i j : V) :
    (simpleWalkSum W i j).val = true ↔
      ∃ l : List V, l.getLastD i = j ∧ (walkWeight W i l).val = true := by
  rw [simpleWalkSum, BoolSemiring.sum_val_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hw⟩
    exact ⟨l, (mem_simpleWalks.mp hl).2, hw⟩
  · rintro ⟨l, hl, hw⟩
    obtain ⟨l', hnd', hlast', habs⟩ :=
      exists_nodup_walk_absorb (cycleAbsorbed_of_zeroClosed W) i l
    have hval := congrArg BoolSemiring.val habs
    simp only [BoolSemiring.add_val, hw, Bool.or_true] at hval
    exact ⟨l', mem_simpleWalks.mpr ⟨hnd', hlast'.trans hl⟩, hval.symm⟩

/-- **Warshall's transitive closure theorem** ([Warshall1962]): running `fwStep` over any pivot list
covering `V` from `withOneDiag (adjMatrix r)` decides reflexive-transitive reachability
`Relation.ReflTransGen`. -/
theorem foldl_fwStep_adjMatrix_eq_true_iff_reflTransGen {V : Type*} [DecidableEq V]
    (r : V → V → Bool) {ks : List V} (hks : ∀ v, v ∈ ks) (i j : V) :
    ((ks.foldl fwStep (withOneDiag (adjMatrix r))) i j).val = true ↔
      Relation.ReflTransGen (fun u v => r u v = true) i j := by
  let : Fintype V := ⟨ks.toFinset, fun x => List.mem_toFinset.mpr (hks x)⟩
  rw [foldl_fwStep_apply_eq_simpleWalkSum (cycleAbsorbed_of_zeroClosed _) hks,
    simpleWalkSum_boolSemiring_eq_true_iff, reflTransGen_iff_exists_walk_adjMatrix]

/-- Matrix powering over `BoolSemiring` decides reflexive-transitive reachability for every
`k ≥ card V - 1`. -/
theorem one_add_pow_adjMatrix_eq_true_iff_reflTransGen {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Bool) {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    (((1 + adjMatrix r) ^ k) i j).val = true ↔
      Relation.ReflTransGen (fun u v => r u v = true) i j := by
  rw [one_add_pow_apply_eq_simpleWalkSum (cycleAbsorbed_of_zeroClosed _) hk,
    simpleWalkSum_boolSemiring_eq_true_iff, reflTransGen_iff_exists_walk_adjMatrix]

/-! ### Instantiation 2: Widest-path / bottleneck semiring `(max, min)` -/

/-- The bottleneck (widest-path) semiring over a bounded linear order `R`:
`0 = ⊥` (zero capacity / no edge), `1 = ⊤` (unlimited capacity), `a + b = max a b` (choose the
wider path), `a * b = min a b` (bottleneck capacity of a path). -/
@[ext]
structure Bottleneck (R : Type*) where
  /-- The underlying capacity value. -/
  val : R
  deriving @[expose] DecidableEq

namespace Bottleneck

variable {R : Type*} [LinearOrder R] [OrderBot R] [OrderTop R]

instance : IdemCommSemiring (Bottleneck R) where
  zero := ⟨⊥⟩
  one := ⟨⊤⟩
  add a b := ⟨a.val ⊔ b.val⟩
  mul a b := ⟨a.val ⊓ b.val⟩
  add_assoc a b c := Bottleneck.ext (sup_assoc a.val b.val c.val)
  zero_add a := Bottleneck.ext (bot_sup_eq a.val)
  add_zero a := Bottleneck.ext (sup_bot_eq a.val)
  add_comm a b := Bottleneck.ext (sup_comm a.val b.val)
  nsmul n a := if n = 0 then ⟨⊥⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => exact Bottleneck.ext (bot_sup_eq a.val).symm
    | succ n => exact Bottleneck.ext (sup_idem a.val).symm
  left_distrib a b c := Bottleneck.ext (inf_sup_left a.val b.val c.val)
  right_distrib a b c := Bottleneck.ext (inf_sup_right a.val b.val c.val)
  zero_mul a := Bottleneck.ext (bot_inf_eq a.val)
  mul_zero a := Bottleneck.ext (inf_bot_eq a.val)
  mul_assoc a b c := Bottleneck.ext (inf_assoc a.val b.val c.val)
  one_mul a := Bottleneck.ext (top_inf_eq a.val)
  mul_one a := Bottleneck.ext (inf_top_eq a.val)
  mul_comm a b := Bottleneck.ext (inf_comm a.val b.val)
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := Bottleneck.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val ⊔ b.val⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le _ _ _ := sup_le
  bot := ⟨⊥⟩
  bot_le a := bot_le (a := a.val)
  add_eq_sup _ _ := rfl

instance [DecidableLE R] : DecidableLE (Bottleneck R) :=
  fun a b => inferInstanceAs (Decidable (a.val ≤ b.val))

@[simp] theorem zero_val : (0 : Bottleneck R).val = ⊥ := rfl
@[simp] theorem one_val : (1 : Bottleneck R).val = ⊤ := rfl
@[simp] theorem add_val (a b : Bottleneck R) : (a + b).val = a.val ⊔ b.val := rfl
@[simp] theorem mul_val (a b : Bottleneck R) : (a * b).val = a.val ⊓ b.val := rfl
@[simp] theorem sup_val (a b : Bottleneck R) : (a ⊔ b).val = a.val ⊔ b.val := rfl

instance : IsZeroClosed (Bottleneck R) where
  one_add a := Bottleneck.ext (top_sup_eq a.val)

instance : KleeneAlgebra (Bottleneck R) where
  kstar _ := 1
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar a := show a.val ⊓ ⊤ ≤ ⊤ by simp
  kstar_mul_le_kstar a := show ⊤ ⊓ a.val ≤ ⊤ by simp
  mul_kstar_le_self _ b _ := show b.val ⊓ ⊤ ≤ b.val by simp
  kstar_mul_le_self _ b _ := show ⊤ ⊓ b.val ≤ b.val by simp

theorem exists_sum_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → Bottleneck R) :
    ∃ x ∈ s, ∑ i ∈ s, f i = f x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simp⟩
  | @cons a s ha hs ih =>
    obtain ⟨b, hb, hsum⟩ := ih
    rw [Finset.sum_cons, hsum]
    rcases le_total (f a).val (f b).val with h | h
    · exact ⟨b, Finset.mem_cons_of_mem hb, Bottleneck.ext (sup_eq_right.mpr h)⟩
    · exact ⟨a, Finset.mem_cons_self a s, Bottleneck.ext (sup_eq_left.mpr h)⟩

end Bottleneck

/-- Over `Bottleneck R`, `(simpleWalkSum W i j).val` is the greatest bottleneck capacity among all
walks from `i` to `j` (and `⊥` if no walk exists). -/
theorem isLUB_simpleWalkSum_bottleneck {V R : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder R] [OrderBot R] [OrderTop R] (W : Matrix V V (Bottleneck R)) (i j : V) :
    IsLUB {x : R | ∃ l : List V, l.getLastD i = j ∧ (walkWeight W i l).val = x}
      (simpleWalkSum W i j).val := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact add_eq_left_iff_le.mp
      (simpleWalkSum_absorb_walkWeight (cycleAbsorbed_of_zeroClosed W) l hl)
  · intro b hb
    by_cases hne : (simpleWalks i j).Nonempty
    · obtain ⟨l, hl, heq⟩ := Bottleneck.exists_sum_eq hne (walkWeight W i)
      rw [simpleWalkSum, heq]
      exact hb ⟨l, (mem_simpleWalks.mp hl).2, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [simpleWalkSum, hne]

/-- **All-pairs widest paths via Floyd–Warshall:** `ks.foldl fwStep (withOneDiag W)` computes the
maximum bottleneck capacity between every pair of vertices. -/
theorem isLUB_foldl_fwStep_bottleneck {V R : Type*} [DecidableEq V]
    [LinearOrder R] [OrderBot R] [OrderTop R] (W : Matrix V V (Bottleneck R)) {ks : List V}
    (hks : ∀ v, v ∈ ks) (i j : V) :
    IsLUB {x : R | ∃ l : List V, l.getLastD i = j ∧ (walkWeight W i l).val = x}
      ((ks.foldl fwStep (withOneDiag W)) i j).val := by
  let : Fintype V := ⟨ks.toFinset, fun x => List.mem_toFinset.mpr (hks x)⟩
  rw [foldl_fwStep_apply_eq_simpleWalkSum (cycleAbsorbed_of_zeroClosed W) hks]
  exact isLUB_simpleWalkSum_bottleneck W i j

/-- **All-pairs widest paths via matrix powering:** `(1 + W) ^ k` computes the maximum bottleneck
capacity between every pair of vertices for every `k ≥ card V - 1`. -/
theorem isLUB_one_add_pow_bottleneck {V R : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder R] [OrderBot R] [OrderTop R] (W : Matrix V V (Bottleneck R)) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    IsLUB {x : R | ∃ l : List V, l.getLastD i = j ∧ (walkWeight W i l).val = x}
      (((1 + W) ^ k) i j).val := by
  rw [one_add_pow_apply_eq_simpleWalkSum (cycleAbsorbed_of_zeroClosed W) hk]
  exact isLUB_simpleWalkSum_bottleneck W i j

end Cslib.Algorithms.ShortestPaths
