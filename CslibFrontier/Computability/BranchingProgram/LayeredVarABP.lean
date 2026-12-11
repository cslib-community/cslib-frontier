/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Algebraic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Ring-independent layered variable algebraic branching programs

A *layered variable algebraic branching program* (`LayeredVarABP σ`) is a ring-independent layered
directed graph with layers `0, 1, …, length`, a single source vertex in layer `0` (`sourceUnit`), a
single sink vertex in layer `length` (`sinkUnit`), and at most one directed edge between each pair
of vertices in consecutive layers, labelled by `Option σ` (`none` for an absent edge of weight `0`,
and `some x` for an edge labelled by variable `x : σ`).

Because the combinatorial graph carries no coefficient-ring data, a single `LayeredVarABP σ`
evaluates uniformly over every commutative semiring `R` to a homogeneous polynomial of degree
`length` in `MvPolynomial σ R` (`LayeredVarABP.eval`), and over every semiring `S` with edge-weight
assignment `w : σ → S` to a scalar `LayeredVarABP.evalAt w` equal to the `(source, sink)` entry of
the layer matrix product `LayeredVarABP.layerProdAt`. Consequently, evaluation commutes with every
ring homomorphism (`LayeredVarABP.eval_map`), every algebra specialization
(`LayeredVarABP.aeval_eval`), and every variable renaming (`LayeredVarABP.eval_rename`).

## Main definitions

* `Cslib.BranchingPrograms.LayeredVarABP`: ring-independent layered variable ABP.
* `Cslib.BranchingPrograms.LayeredVarABP.width`, `vertexCount`, `edgeCount`: width, vertex count,
  and edge count.
* `Cslib.BranchingPrograms.LayeredVarABP.stepMatrixAt`, `prefixVecAt`, `layerProdAt`, `evalAt`:
  weighted matrix-product semantics over any semiring `S`.
* `Cslib.BranchingPrograms.LayeredVarABP.stepMatrix`, `prefixVec`, `layerProd`, `eval`:
  polynomial semantics in `MvPolynomial σ R` over any commutative semiring `R`.
* `Cslib.BranchingPrograms.LayeredVarABP.Path`: source-to-sink vertex tuples.
* `Cslib.BranchingPrograms.LayeredVarABP.rename`, `reverse`, `zero`, `singleVar`, `monomial`,
  `concat`, `add`, `padWidth`: structural combinators.
* `Cslib.BranchingPrograms.LayeredVarABP.toABP`: exact conversion into `Cslib.BranchingPrograms.ABP`
  preserving node count, edge count, and evaluation.

## Main results

* `Cslib.BranchingPrograms.LayeredVarABP.eval_map`: universal base-change law
  `MvPolynomial.map φ (A.eval (R := R)) = A.eval (R := S)`.
* `Cslib.BranchingPrograms.LayeredVarABP.aeval_eval`, `aeval_eval_eq_layerProdAt`: algebra
  specialization equals scalar matrix-product evaluation.
* `Cslib.BranchingPrograms.LayeredVarABP.eval_rename`: polynomial evaluation commutes with variable
  renaming.
* `Cslib.BranchingPrograms.LayeredVarABP.eval_eq_sum_paths`: path-sum characterization of `eval`.
* `Cslib.BranchingPrograms.LayeredVarABP.isHomogeneous_eval`, `totalDegree_eval_le`: `A.eval` is
  homogeneous of degree `A.length`.
* `Cslib.BranchingPrograms.LayeredVarABP.eval_reverse`, `eval_monomial`, `eval_concat`,
  `eval_add`, `eval_padWidth`: exact algebraic semantics of the combinators.
* `Cslib.BranchingPrograms.LayeredVarABP.edgeCount_toABP`, `eval_toABP`, `eval_toABP_X`: exact
  size and semantic preservation under `toABP`.
-/

public section

namespace Cslib.BranchingPrograms

universe u v w

/-- A ring-independent layered directed graph algebraic branching program with `Option σ` edge
labels (at most one edge between consecutive-layer vertices; `none` denotes an absent edge of
weight `0`, and `some x` denotes an edge labelled by `x : σ`). -/
structure LayeredVarABP (σ : Type u) where
  /-- Number of edge layers (equal to the homogeneous degree of the computed polynomial). -/
  length : ℕ
  /-- Number of vertices in each layer `0, …, length`. -/
  layerSize : Fin (length + 1) → ℕ
  /-- Layer `0` has a single source vertex. -/
  sourceUnit : layerSize ⟨0, Nat.zero_lt_succ length⟩ = 1
  /-- Layer `length` has a single sink vertex. -/
  sinkUnit : layerSize ⟨length, Nat.lt_succ_self length⟩ = 1
  /-- Edge label from vertex `u` in layer `k` to vertex `v` in layer `k + 1`. -/
  edgeLabel : (k : Fin length) →
    Fin (layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) →
    Fin (layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) → Option σ

namespace LayeredVarABP

variable {σ : Type u}

private theorem edgeLabel_congr (A : LayeredVarABP σ) {k₁ k₂ : Fin A.length} (hk : k₁ = k₂)
    {u₁ : Fin (A.layerSize ⟨k₁.val, Nat.lt_succ_of_lt k₁.isLt⟩)}
    {u₂ : Fin (A.layerSize ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩)}
    {v₁ : Fin (A.layerSize ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩)}
    {v₂ : Fin (A.layerSize ⟨k₂.val + 1, Nat.succ_lt_succ k₂.isLt⟩)}
    (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val) :
    A.edgeLabel k₁ u₁ v₁ = A.edgeLabel k₂ u₂ v₂ := by
  subst hk
  rw [Fin.ext hu, Fin.ext hv]

/-! ### Canonical source and sink vertices -/

/-- The unique source vertex in layer `0`. -/
@[expose]
def source (A : LayeredVarABP σ) : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩) :=
  ⟨0, A.sourceUnit.symm ▸ Nat.zero_lt_one⟩

/-- The unique sink vertex in layer `A.length`. -/
@[expose]
def sink (A : LayeredVarABP σ) : Fin (A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩) :=
  ⟨0, A.sinkUnit.symm ▸ Nat.zero_lt_one⟩

/-- The index of `A.source` is `0`. -/
@[simp]
theorem source_val (A : LayeredVarABP σ) : A.source.val = 0 := by rfl

/-- The index of `A.sink` is `0`. -/
@[simp]
theorem sink_val (A : LayeredVarABP σ) : A.sink.val = 0 := by rfl

/-- Every vertex in layer `0` equals `A.source`. -/
theorem eq_source (A : LayeredVarABP σ)
    (u : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩)) : u = A.source := by
  apply Fin.ext
  have hu : u.val < 1 := Nat.lt_of_lt_of_eq u.isLt A.sourceUnit
  rw [source_val]
  omega

/-- Every vertex in layer `A.length` equals `A.sink`. -/
theorem eq_sink (A : LayeredVarABP σ)
    (v : Fin (A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩)) : v = A.sink := by
  apply Fin.ext
  have hv : v.val < 1 := Nat.lt_of_lt_of_eq v.isLt A.sinkUnit
  rw [sink_val]
  omega

theorem sum_sourceLayer {M : Type*} [AddCommMonoid M] (A : LayeredVarABP σ)
    (f : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩) → M) :
    (∑ u, f u) = f A.source := by
  refine Finset.sum_eq_single A.source ?_ ?_
  · intro u _ hu
    exact absurd (A.eq_source u) hu
  · intro h
    exact absurd (Finset.mem_univ A.source) h

@[simp]
theorem sum_sinkLayer {M : Type*} [AddCommMonoid M] (A : LayeredVarABP σ)
    (f : Fin (A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩) → M) :
    (∑ v, f v) = f A.sink := by
  refine Finset.sum_eq_single A.sink ?_ ?_
  · intro v _ hv
    exact absurd (A.eq_sink v) hv
  · intro h
    exact absurd (Finset.mem_univ A.sink) h

/-! ### Structural measures -/

/-- The width of `A`: the maximum layer size across all `A.length + 1` layers. -/
def width (A : LayeredVarABP σ) : ℕ :=
  Finset.univ.sup A.layerSize

/-- Defining equation for `width`. -/
theorem width_eq (A : LayeredVarABP σ) : A.width = Finset.univ.sup A.layerSize := by rfl

/-- Every layer size is at most `A.width`. -/
theorem layerSize_le_width (A : LayeredVarABP σ) (k : Fin (A.length + 1)) :
    A.layerSize k ≤ A.width :=
  Finset.le_sup (f := A.layerSize) (Finset.mem_univ k)

/-- `A.width ≤ w` iff every layer has at most `w` vertices. -/
theorem width_le_iff (A : LayeredVarABP σ) {w : ℕ} :
    A.width ≤ w ↔ ∀ k : Fin (A.length + 1), A.layerSize k ≤ w := by
  simp only [width, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Every `LayeredVarABP` has width at least `1` (from its source layer). -/
theorem one_le_width (A : LayeredVarABP σ) : 1 ≤ A.width := by
  rw [← A.sourceUnit]
  exact A.layerSize_le_width ⟨0, Nat.zero_lt_succ A.length⟩

/-- Every `LayeredVarABP` has positive width. -/
theorem width_pos (A : LayeredVarABP σ) : 0 < A.width :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one A.one_le_width

instance instNeZeroWidth (A : LayeredVarABP σ) : NeZero A.width :=
  ⟨Nat.ne_of_gt A.width_pos⟩

/-- Total number of vertices across all `A.length + 1` layers. -/
def vertexCount (A : LayeredVarABP σ) : ℕ :=
  ∑ k : Fin (A.length + 1), A.layerSize k

/-- Defining equation for `vertexCount`. -/
theorem vertexCount_eq (A : LayeredVarABP σ) :
    A.vertexCount = ∑ k : Fin (A.length + 1), A.layerSize k := by rfl

/-- Every `LayeredVarABP` has at least one vertex. -/
theorem one_le_vertexCount (A : LayeredVarABP σ) : 1 ≤ A.vertexCount := by
  rw [vertexCount_eq]
  calc 1 = A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩ := A.sourceUnit.symm
    _ ≤ ∑ k : Fin (A.length + 1), A.layerSize k :=
        Finset.single_le_sum (f := A.layerSize) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨0, Nat.zero_lt_succ A.length⟩ : Fin (A.length + 1)))

/-- Upper bound `A.vertexCount ≤ (A.length + 1) * A.width`. -/
theorem vertexCount_le (A : LayeredVarABP σ) :
    A.vertexCount ≤ (A.length + 1) * A.width := by
  calc A.vertexCount
      = ∑ k : Fin (A.length + 1), A.layerSize k := A.vertexCount_eq
    _ ≤ ∑ _k : Fin (A.length + 1), A.width :=
        Finset.sum_le_sum fun k _ => A.layerSize_le_width k
    _ = (A.length + 1) * A.width := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Total number of present (`isSome`) edges across all layers of `A`. -/
def edgeCount (A : LayeredVarABP σ) : ℕ :=
  ∑ k : Fin A.length,
    ∑ u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
      ∑ v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
        if (A.edgeLabel k u v).isSome then 1 else 0

/-- Defining equation for `edgeCount`. -/
theorem edgeCount_eq (A : LayeredVarABP σ) :
    A.edgeCount =
      ∑ k : Fin A.length,
        ∑ u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
          ∑ v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
            if (A.edgeLabel k u v).isSome then 1 else 0 := by rfl

/-- Exact bipartite upper bound on `edgeCount` from consecutive layer sizes. -/
theorem edgeCount_le_sum_mul (A : LayeredVarABP σ) :
    A.edgeCount ≤
      ∑ k : Fin A.length,
        A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
          A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
  rw [edgeCount_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ∑ u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
        ∑ v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
          (if (A.edgeLabel k u v).isSome then 1 else 0)
      ≤ ∑ _u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
          ∑ _v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩), 1 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs <;> omega
    _ = A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
          A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Width-squared upper bound `A.edgeCount ≤ A.length * A.width ^ 2`. -/
theorem edgeCount_le_length_mul_width_sq (A : LayeredVarABP σ) :
    A.edgeCount ≤ A.length * A.width ^ 2 := by
  refine A.edgeCount_le_sum_mul.trans ?_
  calc ∑ k : Fin A.length,
        A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
          A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      ≤ ∑ _k : Fin A.length, A.width * A.width :=
        Finset.sum_le_sum fun k _ =>
          Nat.mul_le_mul (A.layerSize_le_width _) (A.layerSize_le_width _)
    _ = A.length * A.width ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]

/-! ### Weighted matrix-product semantics over any semiring -/

section WeightedEval

variable {S : Type v} [Semiring S]

/-- Weighted transition matrix of layer `k` under edge-weight assignment `w : σ → S`. -/
def stepMatrixAt (w : σ → S) (A : LayeredVarABP σ) (k : Fin A.length) :
    Matrix (Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) S :=
  Matrix.of fun u v => Option.elim (A.edgeLabel k u v) 0 w

@[simp]
theorem stepMatrixAt_apply (w : σ → S) (A : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    A.stepMatrixAt w k u v = Option.elim (A.edgeLabel k u v) 0 w := by rfl

/-- Prefix path-weight vector at layer `j ≤ A.length` under weights `w : σ → S`. -/
def prefixVecAt (w : σ → S) (A : LayeredVarABP σ) :
    (j : ℕ) → (hj : j ≤ A.length) → Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩) → S
  | 0, _, _ => 1
  | j + 1, hj, v =>
      ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        prefixVecAt w A j (Nat.le_of_succ_le hj) u *
          Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 w

@[simp]
theorem prefixVecAt_zero (w : σ → S) (A : LayeredVarABP σ)
    (u : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩)) :
    A.prefixVecAt w 0 (Nat.zero_le A.length) u = 1 := by rfl

@[simp]
theorem prefixVecAt_succ (w : σ → S) (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length)
    (v : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩)) :
    A.prefixVecAt w (j + 1) hj v =
      ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        A.prefixVecAt w j (Nat.le_of_succ_le hj) u *
          Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 w := by rfl

/-- One step of `prefixVecAt` is row-vector times `stepMatrixAt`. -/
theorem prefixVecAt_succ_eq_vecMul (w : σ → S) (A : LayeredVarABP σ) {j : ℕ}
    (hj : j + 1 ≤ A.length) :
    A.prefixVecAt w (j + 1) hj =
      Matrix.vecMul (A.prefixVecAt w j (Nat.le_of_succ_le hj))
        (A.stepMatrixAt w ⟨j, hj⟩) := by
  funext v
  simp only [prefixVecAt_succ, Matrix.vecMul, dotProduct, stepMatrixAt_apply]

/-- Product of transition matrices from layer `0` to layer `j ≤ A.length`. -/
def layerProdAt (w : σ → S) (A : LayeredVarABP σ) :
    (j : ℕ) → (hj : j ≤ A.length) →
    Matrix (Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩))
      (Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) S
  | 0, _ => 1
  | j + 1, hj => layerProdAt w A j (Nat.le_of_succ_le hj) * A.stepMatrixAt w ⟨j, hj⟩

@[simp]
theorem layerProdAt_zero (w : σ → S) (A : LayeredVarABP σ) :
    A.layerProdAt w 0 (Nat.zero_le A.length) = 1 := by rfl

@[simp]
theorem layerProdAt_succ (w : σ → S) (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length) :
    A.layerProdAt w (j + 1) hj =
      A.layerProdAt w j (Nat.le_of_succ_le hj) * A.stepMatrixAt w ⟨j, hj⟩ := by rfl

/-- The source row of `layerProdAt` coincides with `prefixVecAt`. -/
theorem layerProdAt_source_eq_prefixVecAt (w : σ → S) (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      A.layerProdAt w j hj A.source v = A.prefixVecAt w j hj v
  | 0, _, v => by
      have hv : A.source = v := (A.eq_source v).symm
      simp only [layerProdAt_zero, Matrix.one_apply, hv, ite_true, prefixVecAt_zero]
  | j + 1, hj, v => by
      simp only [layerProdAt_succ, Matrix.mul_apply, stepMatrixAt_apply, prefixVecAt_succ,
        layerProdAt_source_eq_prefixVecAt w A j (Nat.le_of_succ_le hj)]

/-- Scalar evaluation of `A` at edge weights `w : σ → S`. -/
def evalAt (w : σ → S) (A : LayeredVarABP σ) : S :=
  A.prefixVecAt w A.length le_rfl A.sink

/-- Defining equation for `evalAt` via `prefixVecAt`. -/
theorem evalAt_eq_prefixVecAt (w : σ → S) (A : LayeredVarABP σ) :
    A.evalAt w = A.prefixVecAt w A.length le_rfl A.sink := by rfl

/-- `evalAt` is the `(source, sink)` entry of the full layer matrix product `layerProdAt`. -/
theorem evalAt_eq_layerProdAt (w : σ → S) (A : LayeredVarABP σ) :
    A.evalAt w = A.layerProdAt w A.length le_rfl A.source A.sink :=
  (A.layerProdAt_source_eq_prefixVecAt w A.length le_rfl A.sink).symm

/-- Every length-`0` layered ABP evaluates to `1` (the single empty path). -/
theorem evalAt_of_length_zero (w : σ → S) (A : LayeredVarABP σ) (h0 : A.length = 0) :
    A.evalAt w = 1 := by
  cases A with
  | mk length layerSize sourceUnit sinkUnit edgeLabel =>
      dsimp only at h0
      subst h0
      rfl

/-- Every length-`1` layered ABP evaluates to its unique source-to-sink edge weight. -/
theorem evalAt_of_length_one (w : σ → S) (A : LayeredVarABP σ) (h1 : A.length = 1) :
    A.evalAt w =
      Option.elim
        (A.edgeLabel ⟨0, h1.symm ▸ Nat.zero_lt_one⟩ A.source
          (A.sink.cast (congrArg A.layerSize (Fin.ext h1)))) 0 w := by
  cases A with
  | mk length layerSize sourceUnit sinkUnit edgeLabel =>
      dsimp only at h1
      subst h1
      simp only [evalAt_eq_prefixVecAt, prefixVecAt_succ, prefixVecAt_zero, one_mul, Fin.cast_refl]
      exact sum_sourceLayer ⟨1, layerSize, sourceUnit, sinkUnit, edgeLabel⟩ _

/-- Over an empty variable type `σ`, every ABP of positive length evaluates to `0`. -/
theorem evalAt_eq_zero_of_isEmpty [IsEmpty σ] (w : σ → S) (A : LayeredVarABP σ)
    (hpos : 1 ≤ A.length) : A.evalAt w = 0 := by
  cases A with
  | mk length layerSize sourceUnit sinkUnit edgeLabel =>
      dsimp only at hpos
      cases length with
      | zero => omega
      | succ L =>
          simp only [evalAt_eq_prefixVecAt, prefixVecAt_succ]
          refine Finset.sum_eq_zero fun u _ => ?_
          cases h : edgeLabel ⟨L, Nat.lt_succ_self L⟩ u _ with
          | none => simp only [Option.elim, mul_zero]
          | some x => exact IsEmpty.elim ‹IsEmpty σ› x

/-- `stepMatrixAt` commutes with every semiring homomorphism. -/
theorem map_stepMatrixAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S)
    (A : LayeredVarABP σ) (k : Fin A.length) :
    (A.stepMatrixAt w k).map φ = A.stepMatrixAt (φ ∘ w) k := by
  ext u v
  cases h : A.edgeLabel k u v <;>
    simp only [Matrix.map_apply, stepMatrixAt_apply, h, Option.elim, map_zero, Function.comp_apply]

/-- `prefixVecAt` commutes with every semiring homomorphism. -/
theorem map_prefixVecAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      φ (A.prefixVecAt w j hj v) = A.prefixVecAt (φ ∘ w) j hj v
  | 0, _, _ => by simp only [prefixVecAt_zero, map_one]
  | j + 1, hj, v => by
      simp only [prefixVecAt_succ, map_sum, map_mul,
        map_prefixVecAt φ w A j (Nat.le_of_succ_le hj)]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases h : A.edgeLabel ⟨j, hj⟩ u v <;>
        simp only [Option.elim, map_zero, Function.comp_apply]

/-- `layerProdAt` commutes with every semiring homomorphism. -/
theorem map_layerProdAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length),
      (A.layerProdAt w j hj).map φ = A.layerProdAt (φ ∘ w) j hj
  | 0, _ => by
      ext u v
      by_cases h : u = v <;>
        simp only [layerProdAt_zero, Matrix.map_apply, Matrix.one_apply, h, ite_true, ite_false,
          map_one, map_zero]
  | j + 1, hj => by
      ext u v
      simp only [layerProdAt_succ, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Matrix.map_apply (f := φ), map_layerProdAt φ w A j (Nat.le_of_succ_le hj),
        ← Matrix.map_apply (f := φ), map_stepMatrixAt]

/-- Naturality of `evalAt` under every semiring homomorphism `φ : S →+* T`. -/
theorem map_evalAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S) (A : LayeredVarABP σ) :
    φ (A.evalAt w) = A.evalAt (φ ∘ w) :=
  A.map_prefixVecAt φ w A.length le_rfl A.sink

end WeightedEval

/-! ### Universal polynomial semantics over any commutative semiring -/

section PolyEval

variable {R : Type v} [CommSemiring R]

/-- Polynomial transition matrix of layer `k` over `MvPolynomial σ R`. -/
noncomputable def stepMatrix (A : LayeredVarABP σ) (k : Fin A.length) :
    Matrix (Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) (MvPolynomial σ R) :=
  A.stepMatrixAt (MvPolynomial.X (R := R)) k

@[simp]
theorem stepMatrix_apply (A : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    A.stepMatrix (R := R) k u v = Option.elim (A.edgeLabel k u v) 0 MvPolynomial.X := by rfl

/-- Prefix polynomial vector at layer `j ≤ A.length` in `MvPolynomial σ R`. -/
noncomputable def prefixVec (A : LayeredVarABP σ) (j : ℕ) (hj : j ≤ A.length) :
    Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩) → MvPolynomial σ R :=
  A.prefixVecAt (MvPolynomial.X (R := R)) j hj

@[simp]
theorem prefixVec_zero (A : LayeredVarABP σ)
    (u : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩)) :
    A.prefixVec (R := R) 0 (Nat.zero_le A.length) u = 1 := by rfl

@[simp]
theorem prefixVec_succ (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length)
    (v : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩)) :
    A.prefixVec (R := R) (j + 1) hj v =
      ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        A.prefixVec (R := R) j (Nat.le_of_succ_le hj) u *
          Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 MvPolynomial.X := by rfl

/-- Matrix product of polynomial transition matrices from layer `0` to layer `j`. -/
noncomputable def layerProd (A : LayeredVarABP σ) (j : ℕ) (hj : j ≤ A.length) :
    Matrix (Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩))
      (Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) (MvPolynomial σ R) :=
  A.layerProdAt (MvPolynomial.X (R := R)) j hj

@[simp]
theorem layerProd_zero (A : LayeredVarABP σ) :
    A.layerProd (R := R) 0 (Nat.zero_le A.length) = 1 := by rfl

@[simp]
theorem layerProd_succ (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length) :
    A.layerProd (R := R) (j + 1) hj =
      A.layerProd (R := R) j (Nat.le_of_succ_le hj) * A.stepMatrix (R := R) ⟨j, hj⟩ := by rfl

/-- The source row of `layerProd` equals `prefixVec`. -/
theorem layerProd_source_eq_prefixVec (A : LayeredVarABP σ) (j : ℕ) (hj : j ≤ A.length)
    (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    A.layerProd (R := R) j hj A.source v = A.prefixVec (R := R) j hj v :=
  A.layerProdAt_source_eq_prefixVecAt MvPolynomial.X j hj v

/-- The multivariate polynomial in `MvPolynomial σ R` computed by `A`. -/
noncomputable def eval (A : LayeredVarABP σ) : MvPolynomial σ R :=
  A.evalAt (MvPolynomial.X (R := R))

/-- `A.eval` is `A.evalAt MvPolynomial.X`. -/
theorem eval_eq_evalAt (A : LayeredVarABP σ) :
    A.eval (R := R) = A.evalAt (MvPolynomial.X (R := R)) := by rfl

/-- `A.eval` is the `(source, sink)` entry of `A.layerProd`. -/
theorem eval_eq_layerProd (A : LayeredVarABP σ) :
    A.eval (R := R) = A.layerProd (R := R) A.length le_rfl A.source A.sink :=
  A.evalAt_eq_layerProdAt (MvPolynomial.X (R := R))

/-- Every length-`0` layered ABP computes the constant polynomial `1`. -/
theorem eval_of_length_zero (A : LayeredVarABP σ) (h0 : A.length = 0) :
    A.eval (R := R) = 1 :=
  A.evalAt_of_length_zero MvPolynomial.X h0

/-- Every length-`1` layered ABP computes `0` or a single variable `X x`. -/
theorem eval_of_length_one (A : LayeredVarABP σ) (h1 : A.length = 1) :
    A.eval (R := R) =
      Option.elim
        (A.edgeLabel ⟨0, h1.symm ▸ Nat.zero_lt_one⟩ A.source
          (A.sink.cast (congrArg A.layerSize (Fin.ext h1))))
        0 MvPolynomial.X :=
  A.evalAt_of_length_one MvPolynomial.X h1

/-- Over an empty variable type `σ`, every ABP of positive length computes `0`. -/
theorem eval_eq_zero_of_isEmpty [IsEmpty σ] (A : LayeredVarABP σ) (hpos : 1 ≤ A.length) :
    A.eval (R := R) = 0 :=
  A.evalAt_eq_zero_of_isEmpty MvPolynomial.X hpos

/-- Universal base-change law: `A.eval` commutes with every ring homomorphism `φ : R →+* S`. -/
theorem eval_map {S : Type w} [CommSemiring S] (φ : R →+* S) (A : LayeredVarABP σ) :
    MvPolynomial.map φ (A.eval (R := R)) = A.eval (R := S) := by
  simpa only [eval_eq_evalAt, Function.comp_def, MvPolynomial.map_X] using
    A.map_evalAt (MvPolynomial.map φ) (MvPolynomial.X (R := R))

/-- Specialization law: evaluating `A.eval` in an `R`-algebra `S` at `v : σ → S` equals
`A.evalAt v`. -/
theorem aeval_eval {S : Type w} [CommSemiring S] [Algebra R S] (v : σ → S)
    (A : LayeredVarABP σ) :
    MvPolynomial.aeval v (A.eval (R := R)) = A.evalAt v := by
  simpa only [eval_eq_evalAt, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
    MvPolynomial.aeval_X] using
    A.map_evalAt (MvPolynomial.aeval v).toRingHom (MvPolynomial.X (R := R))

/-- Matrix-product specialization law: `MvPolynomial.aeval v A.eval` equals the `(source, sink)`
entry of the scalar matrix product `A.layerProdAt v`. -/
theorem aeval_eval_eq_layerProdAt {S : Type w} [CommSemiring S] [Algebra R S] (v : σ → S)
    (A : LayeredVarABP σ) :
    MvPolynomial.aeval v (A.eval (R := R)) =
      A.layerProdAt v A.length le_rfl A.source A.sink :=
  (A.aeval_eval v).trans (A.evalAt_eq_layerProdAt v)

/-- Ring evaluation law: `MvPolynomial.eval v A.eval = A.evalAt v`. -/
theorem eval_eval (v : σ → R) (A : LayeredVarABP σ) :
    MvPolynomial.eval v (A.eval (R := R)) = A.evalAt v := by
  simpa only [eval_eq_evalAt, Function.comp_def, MvPolynomial.eval_X] using
    A.map_evalAt (MvPolynomial.eval v) (MvPolynomial.X (R := R))

end PolyEval

/-! ### Path-sum characterization, homogeneity, and total degree -/

/-- A source-to-sink path of vertices choosing one vertex from each layer `0, …, A.length`. -/
abbrev Path (A : LayeredVarABP σ) : Type :=
  (k : Fin (A.length + 1)) → Fin (A.layerSize k)

private def extPath (A : LayeredVarABP σ) {j : ℕ} (hj : j ≤ A.length)
    (p : (i : Fin j) → Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩))
    (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    (i : Fin (j + 1)) →
      Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hj)⟩) :=
  Fin.lastCases v p

private theorem extPath_castSucc (A : LayeredVarABP σ) {j : ℕ} (hj : j ≤ A.length)
    (p : (i : Fin j) → Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩))
    (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) (k : Fin j) :
    extPath A hj p v k.castSucc = p k := by
  simp only [extPath, Fin.lastCases_castSucc]

private theorem extPath_last (A : LayeredVarABP σ) {j : ℕ} (hj : j ≤ A.length)
    (p : (i : Fin j) → Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩))
    (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    extPath A hj p v (Fin.last j) = v := by
  simp only [extPath, Fin.lastCases_last]

private def splitPrefixEquiv (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length) :
    ((i : Fin (j + 1)) →
        Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩)) ≃
      (_ : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩)) ×
        ((i : Fin j) →
          Fin (A.layerSize
            ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hj))⟩)) where
  toFun p := ⟨p (Fin.last j), fun i => p i.castSucc⟩
  invFun q := Fin.lastCases q.1 q.2
  left_inv p := by
    funext i
    exact Fin.lastCases (by simp only [Fin.lastCases_last])
      (fun k => by simp only [Fin.lastCases_castSucc]) i
  right_inv q := by
    cases q with
    | mk _ p =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem extPath_castSucc_succ_val (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length)
    (p : (i : Fin (j + 1)) →
      Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩))
    (v : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩)) (k : Fin j) :
    (extPath A hj p v k.castSucc.succ).val =
      (extPath A (Nat.le_of_succ_le hj) (fun i => p i.castSucc) (p (Fin.last j)) k.succ).val := by
  have h1 : extPath A hj p v k.castSucc.succ = p k.succ :=
    extPath_castSucc A hj p v k.succ
  rw [h1]
  refine Fin.lastCases (motive := fun x =>
      (p x).val = (extPath A (Nat.le_of_succ_le hj) (fun i => p i.castSucc) (p (Fin.last j)) x).val)
    ?_ ?_ k.succ
  · rw [extPath_last]
  · intro r
    rw [extPath_castSucc]

private theorem prefixVecAt_eq_sum_paths {S : Type v} [CommSemiring S] (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      A.prefixVecAt w j hj v =
        ∑ p : (i : Fin j) →
            Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩),
          ∏ k : Fin j,
            Option.elim
              (A.edgeLabel ⟨k.val, Nat.lt_of_lt_of_le k.isLt hj⟩ (p k) (extPath A hj p v k.succ))
              0 w
  | 0, _, _ => by
      simp only [prefixVecAt_zero, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
        Finset.prod_empty]
  | j + 1, hj, v => by
      symm
      refine (Fintype.sum_equiv (splitPrefixEquiv A hj) _
        (fun q => (∏ k : Fin j, Option.elim
          (A.edgeLabel ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hj)⟩ (q.2 k)
            (extPath A (Nat.le_of_succ_le hj) q.2 q.1 k.succ)) 0 w) *
          Option.elim (A.edgeLabel ⟨j, hj⟩ q.1 v) 0 w) fun p => ?_).trans ?_
      · rw [Fin.prod_univ_castSucc]
        dsimp only [splitPrefixEquiv, Equiv.coe_fn_mk]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => ?_
          congr 1
          exact edgeLabel_congr A rfl rfl (extPath_castSucc_succ_val A hj p v k)
        · congr 1
          refine edgeLabel_congr A (Fin.ext (by simp only [Fin.val_last])) rfl ?_
          exact congrArg Fin.val (extPath_last A hj p v)
      · rw [Fintype.sum_sigma, prefixVecAt_succ]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only
        rw [← Finset.sum_mul, prefixVecAt_eq_sum_paths w A j (Nat.le_of_succ_le hj) u]

/-- Path-sum characterization of `evalAt`: the sum over all source-to-sink vertex paths of the
product of edge weights along the path. -/
theorem evalAt_eq_sum_paths {S : Type v} [CommSemiring S] (w : σ → S) (A : LayeredVarABP σ) :
    A.evalAt w =
      ∑ p : A.Path,
        ∏ k : Fin A.length, Option.elim (A.edgeLabel k (p k.castSucc) (p k.succ)) 0 w := by
  rw [evalAt_eq_prefixVecAt, prefixVecAt_eq_sum_paths]
  let e : ((i : Fin A.length) → Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ≃ A.Path :=
    { toFun := fun p => extPath A le_rfl p A.sink
      invFun := fun p i => p i.castSucc
      left_inv := fun p => by
        funext i
        exact extPath_castSucc A le_rfl p A.sink i
      right_inv := fun p => by
        funext i
        exact Fin.lastCases (by simp only [extPath_last]; exact (A.eq_sink _).symm)
          (fun k => by simp only [extPath_castSucc]) i }
  refine Fintype.sum_equiv e _ _ fun p => Finset.prod_congr rfl fun k _ => ?_
  simp only [e, Equiv.coe_fn_mk, extPath_castSucc]

/-- Path-sum characterization of `eval` in `MvPolynomial σ R`. -/
theorem eval_eq_sum_paths {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    A.eval (R := R) =
      ∑ p : A.Path,
        ∏ k : Fin A.length,
          Option.elim (A.edgeLabel k (p k.castSucc) (p k.succ)) 0 MvPolynomial.X :=
  A.evalAt_eq_sum_paths MvPolynomial.X

private theorem isHomogeneous_prefixVec {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (A.prefixVec (R := R) j hj v).IsHomogeneous j
  | 0, _, _ => MvPolynomial.isHomogeneous_one σ R
  | j + 1, hj, v => by
      rw [prefixVec_succ]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ => ?_
      cases h : A.edgeLabel ⟨j, hj⟩ u v with
      | none =>
          simp only [Option.elim, mul_zero]
          exact MvPolynomial.isHomogeneous_zero σ R (j + 1)
      | some x =>
          simp only [Option.elim]
          exact (isHomogeneous_prefixVec A j (Nat.le_of_succ_le hj) u).mul
            (MvPolynomial.isHomogeneous_X R x)

/-- Every `LayeredVarABP` computes a homogeneous polynomial of degree `A.length`. -/
theorem isHomogeneous_eval {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    (A.eval (R := R)).IsHomogeneous A.length :=
  A.isHomogeneous_prefixVec A.length le_rfl A.sink

/-- The total degree of `A.eval` is at most `A.length`. -/
theorem totalDegree_eval_le {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    (A.eval (R := R)).totalDegree ≤ A.length :=
  (A.isHomogeneous_eval (R := R)).totalDegree_le

/-! ### Suffix evaluation and layer reversal -/

private theorem sub_succ_lt {L d : ℕ} (hd : d + 1 ≤ L) : L - (d + 1) < L := by omega

private theorem sub_succ_add_one {L d : ℕ} (hd : d + 1 ≤ L) : L - (d + 1) + 1 = L - d := by omega

private theorem sub_eq_succ_sub {L j : ℕ} (hj : j + 1 ≤ L) : L - j = (L - (j + 1)) + 1 := by omega

/-- Suffix path-weight vector at distance `d ≤ A.length` from the sink (layer `A.length - d`). -/
private def suffixVecAt {S : Type v} [Semiring S] (w : σ → S) (A : LayeredVarABP σ) :
    (d : ℕ) → (hd : d ≤ A.length) →
    Fin (A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) → S
  | 0, _, _ => 1
  | d + 1, hd, u =>
      ∑ v : Fin (A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩),
        Option.elim
          (A.edgeLabel ⟨A.length - (d + 1), sub_succ_lt hd⟩ u
            (v.cast (congrArg A.layerSize (Fin.ext (sub_succ_add_one hd).symm)))) 0 w *
          suffixVecAt w A d (Nat.le_of_succ_le hd) v

private theorem suffixVecAt_congr {S : Type v} [Semiring S] (w : σ → S) (A : LayeredVarABP σ)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ A.length)
    (u : Fin (A.layerSize ⟨A.length - d₁, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)) :
    suffixVecAt w A d₁ h₁ u =
      suffixVecAt w A d₂ (hd ▸ h₁)
        (u.cast (congrArg (fun d => A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)
          hd)) := by
  subst hd
  rfl

private theorem sum_prefixVecAt_mul_suffixVecAt {S : Type v} [Semiring S] (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length),
      (∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩),
          A.prefixVecAt w j hj u *
            suffixVecAt w A (A.length - j) (Nat.sub_le _ _)
              (u.cast (congrArg A.layerSize (Fin.ext (Nat.sub_sub_self hj).symm)))) =
        suffixVecAt w A A.length le_rfl
          (A.source.cast (congrArg A.layerSize (Fin.ext (Nat.sub_self A.length).symm)))
  | 0, _ => by
      simp only [prefixVecAt_zero, one_mul, sum_sourceLayer, Nat.sub_zero]
  | j + 1, hj => by
      rw [← sum_prefixVecAt_mul_suffixVecAt w A j (Nat.le_of_succ_le hj)]
      have hcast : ∀ (v : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩)),
          A.prefixVecAt w (j + 1) hj v *
            suffixVecAt w A (A.length - (j + 1)) (Nat.sub_le _ _)
              (v.cast (congrArg A.layerSize (Fin.ext (Nat.sub_sub_self hj).symm))) =
          ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
            A.prefixVecAt w j (Nat.le_of_succ_le hj) u *
              (Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 w *
                suffixVecAt w A (A.length - (j + 1)) (Nat.sub_le _ _)
                  (v.cast (congrArg A.layerSize (Fin.ext (Nat.sub_sub_self hj).symm)))) := by
        intro v
        simp only [prefixVecAt_succ, Finset.sum_mul, mul_assoc]
      simp_rw [hcast]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [suffixVecAt_congr w A (sub_eq_succ_sub hj)]
      simp only [suffixVecAt]
      let e : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩) ≃
          Fin (A.layerSize ⟨A.length - (A.length - (j + 1)), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) :=
        finCongr (congrArg A.layerSize (Fin.ext (Nat.sub_sub_self hj).symm))
      refine Fintype.sum_equiv e _ _ fun v => ?_
      congr 2
      exact edgeLabel_congr A (Fin.ext (by dsimp only; omega)) rfl rfl

private theorem evalAt_eq_suffixVecAt {S : Type v} [Semiring S] (w : σ → S)
    (A : LayeredVarABP σ) :
    A.evalAt w =
      suffixVecAt w A A.length le_rfl
        (A.source.cast (congrArg A.layerSize (Fin.ext (Nat.sub_self A.length).symm))) := by
  rw [evalAt_eq_prefixVecAt]
  have h := sum_prefixVecAt_mul_suffixVecAt w A A.length le_rfl
  rw [sum_sinkLayer, suffixVecAt_congr w A (Nat.sub_self A.length)] at h
  simpa only [suffixVecAt, mul_one] using h

/-- Layer reversal of `A`: reverses the order of layers and direction of every edge. -/
@[expose]
def reverse (A : LayeredVarABP σ) : LayeredVarABP σ where
  length := A.length
  layerSize k := A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  sourceUnit := A.sinkUnit
  sinkUnit := by simpa only [Nat.sub_self] using A.sourceUnit
  edgeLabel k u v :=
    A.edgeLabel ⟨A.length - (k.val + 1), by have := k.isLt; omega⟩ v
      (u.cast (congrArg A.layerSize (Fin.ext (by have := k.isLt; dsimp only; omega))))

@[simp]
theorem length_reverse (A : LayeredVarABP σ) : A.reverse.length = A.length := rfl

@[simp]
theorem layerSize_reverse (A : LayeredVarABP σ) (k : Fin (A.length + 1)) :
    A.reverse.layerSize k = A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ :=
  rfl

/-- Layer reversal preserves `width`. -/
@[simp]
theorem width_reverse (A : LayeredVarABP σ) : A.reverse.width = A.width := by
  apply Nat.le_antisymm
  · rw [width_le_iff]
    intro k
    exact A.layerSize_le_width ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  · rw [width_le_iff]
    intro k
    have hk : (⟨A.length - (A.length - k.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ :
        Fin (A.length + 1)) = k := Fin.ext (by have := k.isLt; dsimp only; omega)
    have hle := A.reverse.layerSize_le_width
      (⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (A.reverse.length + 1))
    simpa only [reverse, hk] using hle

/-- Layer reversal preserves `vertexCount`. -/
@[simp]
theorem vertexCount_reverse (A : LayeredVarABP σ) : A.reverse.vertexCount = A.vertexCount := by
  simp only [vertexCount_eq, reverse]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  congr 1
  exact Fin.ext (by have := k.isLt; simp only [Fin.revPerm_apply, Fin.val_rev]; omega)

/-- Layer reversal preserves `edgeCount`. -/
@[simp]
theorem edgeCount_reverse (A : LayeredVarABP σ) : A.reverse.edgeCount = A.edgeCount := by
  simp only [edgeCount_eq]
  change (∑ k : Fin A.length, ∑ u, ∑ v, if (A.reverse.edgeLabel k u v).isSome then 1 else 0) = _
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  rw [Finset.sum_comm]
  have hk := k.isLt
  have hrev : Fin.rev k = ⟨A.length - (k.val + 1), by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev])
  let eu : Fin (A.reverse.layerSize ⟨k.val, Nat.lt_succ_of_lt hk⟩) ≃
      Fin (A.layerSize ⟨(Fin.rev k).val + 1, Nat.succ_lt_succ (Fin.rev k).isLt⟩) :=
    finCongr (congrArg A.layerSize (Fin.ext (by simp only [Fin.val_rev]; omega)))
  let ev : Fin (A.reverse.layerSize ⟨k.val + 1, Nat.succ_lt_succ hk⟩) ≃
      Fin (A.layerSize ⟨(Fin.rev k).val, Nat.lt_succ_of_lt (Fin.rev k).isLt⟩) :=
    finCongr (congrArg A.layerSize (Fin.ext (by simp only [Fin.val_rev])))
  refine Fintype.sum_equiv ev _ _ fun v => Fintype.sum_equiv eu _ _ fun u => ?_
  dsimp only [reverse, eu, ev, finCongr_apply, Fin.revPerm_apply]
  congr 3

private theorem prefixVecAt_reverse {S : Type v} [CommSemiring S] (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (d : ℕ) (hd : d ≤ A.reverse.length)
      (u : Fin (A.reverse.layerSize ⟨d, Nat.lt_succ_of_le hd⟩)),
      A.reverse.prefixVecAt w d hd u = suffixVecAt w A d hd u
  | 0, _, _ => by rfl
  | d + 1, hd, u => by
      rw [prefixVecAt_succ]
      simp only [suffixVecAt]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [prefixVecAt_reverse w A d (Nat.le_of_succ_le hd) v, mul_comm]
      rfl

/-- Layer reversal preserves `evalAt` over every commutative semiring. -/
@[simp]
theorem evalAt_reverse {S : Type v} [CommSemiring S] (w : σ → S) (A : LayeredVarABP σ) :
    A.reverse.evalAt w = A.evalAt w := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_reverse w A A.length le_rfl A.reverse.sink).trans <| by
    rw [evalAt_eq_suffixVecAt]
    congr 1

/-- Layer reversal preserves `eval` over every commutative semiring. -/
@[simp]
theorem eval_reverse {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    A.reverse.eval (R := R) = A.eval (R := R) :=
  A.evalAt_reverse MvPolynomial.X

/-! ### Variable renaming -/

/-- Rename all edge variables along `f : σ → τ`, preserving the underlying layered graph. -/
@[expose]
def rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) : LayeredVarABP τ where
  length := A.length
  layerSize := A.layerSize
  sourceUnit := A.sourceUnit
  sinkUnit := A.sinkUnit
  edgeLabel k u v := (A.edgeLabel k u v).map f

@[simp]
theorem length_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).length = A.length := rfl

@[simp]
theorem layerSize_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).layerSize = A.layerSize := rfl

@[simp]
theorem edgeLabel_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    (A.rename f).edgeLabel k u v = (A.edgeLabel k u v).map f := rfl

@[simp]
theorem width_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).width = A.width := by rfl

@[simp]
theorem vertexCount_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).vertexCount = A.vertexCount := by rfl

@[simp]
theorem edgeCount_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).edgeCount = A.edgeCount := by
  simp only [edgeCount_eq, rename, Option.isSome_map]

@[simp]
theorem rename_id (A : LayeredVarABP σ) : A.rename id = A := by
  cases A
  simp only [rename, Option.map_id_fun, id_eq]

theorem rename_comp {τ : Type v} {υ : Type w} (g : τ → υ) (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).rename g = A.rename (g ∘ f) := by
  cases A
  simp only [rename, Option.map_map]

private theorem prefixVecAt_rename {τ : Type v} {S : Type w} [Semiring S] (f : σ → τ)
    (w : τ → S) (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (A.rename f).prefixVecAt w j hj v = A.prefixVecAt (w ∘ f) j hj v
  | 0, _, _ => by rfl
  | j + 1, hj, v => by
      unfold prefixVecAt
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [prefixVecAt_rename f w A j (Nat.le_of_succ_le hj) u]
      dsimp only [rename]
      cases h : A.edgeLabel ⟨j, hj⟩ u v <;>
        simp only [Option.map_none, Option.map_some, Option.elim, Function.comp_apply]

/-- Weighted evaluation of `A.rename f` at `w` equals evaluation of `A` at `w ∘ f`. -/
@[simp]
theorem evalAt_rename {τ : Type v} {S : Type w} [Semiring S] (f : σ → τ) (w : τ → S)
    (A : LayeredVarABP σ) :
    (A.rename f).evalAt w = A.evalAt (w ∘ f) :=
  prefixVecAt_rename f w A A.length le_rfl A.sink

/-- Polynomial evaluation commutes with variable renaming `f : σ → τ`. -/
theorem eval_rename {R : Type v} [CommSemiring R] {τ : Type w} (f : σ → τ)
    (A : LayeredVarABP σ) :
    MvPolynomial.rename f (A.eval (R := R)) = (A.rename f).eval (R := R) := by
  rw [eval_eq_evalAt, eval_eq_evalAt, evalAt_rename]
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
    MvPolynomial.rename_X] using
    A.map_evalAt (MvPolynomial.rename f (R := R)).toRingHom (MvPolynomial.X (R := R))

/-! ### Constructors: `zero`, `singleVar`, and `monomial` -/

/-- Width-`1`, length-`L` edgeless layered ABP. Evaluates to `0` for `1 ≤ L` and to `1` for
`L = 0` (the unique empty path). -/
@[expose]
def zero (L : ℕ) : LayeredVarABP σ where
  length := L
  layerSize := fun _ => 1
  sourceUnit := rfl
  sinkUnit := rfl
  edgeLabel := fun _ _ _ => none

@[simp]
theorem length_zero (L : ℕ) : (zero L : LayeredVarABP σ).length = L := rfl

@[simp]
theorem layerSize_zero (L : ℕ) (k : Fin (L + 1)) :
    (zero L : LayeredVarABP σ).layerSize k = 1 := rfl

@[simp]
theorem edgeLabel_zero (L : ℕ) (k : Fin L) (u v : Fin 1) :
    (zero L : LayeredVarABP σ).edgeLabel k u v = none := rfl

@[simp]
theorem width_zero (L : ℕ) : (zero L : LayeredVarABP σ).width = 1 :=
  Nat.le_antisymm ((width_le_iff _).mpr fun _ => le_rfl) (zero L).one_le_width

@[simp]
theorem vertexCount_zero (L : ℕ) : (zero L : LayeredVarABP σ).vertexCount = L + 1 := by
  simp only [vertexCount_eq, zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

@[simp]
theorem edgeCount_zero (L : ℕ) : (zero L : LayeredVarABP σ).edgeCount = 0 := by
  simp only [edgeCount_eq, zero, Option.isSome_none, Bool.false_eq_true, ite_false,
    Finset.sum_const_zero]

/-- For positive length `1 ≤ L`, `zero L` evaluates to `0` under every weight assignment. -/
theorem evalAt_zero {S : Type v} [Semiring S] (w : σ → S) {L : ℕ} (hL : 1 ≤ L) :
    (zero L : LayeredVarABP σ).evalAt w = 0 := by
  cases L with
  | zero => omega
  | succ L =>
      simp only [evalAt_eq_prefixVecAt, zero, prefixVecAt_succ, Option.elim, mul_zero,
        Finset.sum_const_zero]

/-- For positive length `1 ≤ L`, `zero L` computes the zero polynomial. -/
theorem eval_zero {R : Type v} [CommSemiring R] {L : ℕ} (hL : 1 ≤ L) :
    (zero L : LayeredVarABP σ).eval (R := R) = 0 :=
  evalAt_zero MvPolynomial.X hL

/-- Length-`1`, width-`1` layered ABP computing a single variable `x : σ`. -/
@[expose]
def singleVar (x : σ) : LayeredVarABP σ where
  length := 1
  layerSize := fun _ => 1
  sourceUnit := rfl
  sinkUnit := rfl
  edgeLabel := fun _ _ _ => some x

@[simp]
theorem length_singleVar (x : σ) : (singleVar x).length = 1 := rfl

@[simp]
theorem layerSize_singleVar (x : σ) (k : Fin 2) : (singleVar x).layerSize k = 1 := rfl

@[simp]
theorem edgeLabel_singleVar (x : σ) (k : Fin 1) (u v : Fin 1) :
    (singleVar x).edgeLabel k u v = some x := rfl

@[simp]
theorem width_singleVar (x : σ) : (singleVar x).width = 1 :=
  Nat.le_antisymm ((width_le_iff _).mpr fun _ => le_rfl) (singleVar x).one_le_width

@[simp]
theorem vertexCount_singleVar (x : σ) : (singleVar x).vertexCount = 2 := by
  simp only [vertexCount_eq, singleVar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

@[simp]
theorem edgeCount_singleVar (x : σ) : (singleVar x).edgeCount = 1 := by
  simp only [edgeCount_eq, singleVar, Option.isSome_some, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

@[simp]
theorem evalAt_singleVar {S : Type v} [Semiring S] (w : σ → S) (x : σ) :
    (singleVar x).evalAt w = w x := by
  simpa only [singleVar, Option.elim] using (singleVar x).evalAt_of_length_one w rfl

@[simp]
theorem eval_singleVar {R : Type v} [CommSemiring R] (x : σ) :
    (singleVar x).eval (R := R) = MvPolynomial.X x :=
  evalAt_singleVar MvPolynomial.X x

/-- Width-`1` layered ABP computing the product of the variables in `xs : List σ`. -/
@[expose]
def monomial (xs : List σ) : LayeredVarABP σ where
  length := xs.length
  layerSize := fun _ => 1
  sourceUnit := rfl
  sinkUnit := rfl
  edgeLabel := fun k _ _ => some xs[k]

@[simp]
theorem length_monomial (xs : List σ) : (monomial xs).length = xs.length := rfl

@[simp]
theorem layerSize_monomial (xs : List σ) (k : Fin (xs.length + 1)) :
    (monomial xs).layerSize k = 1 := rfl

@[simp]
theorem edgeLabel_monomial (xs : List σ) (k : Fin xs.length) (u v : Fin 1) :
    (monomial xs).edgeLabel k u v = some xs[k] := rfl

@[simp]
theorem width_monomial (xs : List σ) : (monomial xs).width = 1 :=
  Nat.le_antisymm ((width_le_iff _).mpr fun _ => le_rfl) (monomial xs).one_le_width

@[simp]
theorem vertexCount_monomial (xs : List σ) : (monomial xs).vertexCount = xs.length + 1 := by
  simp only [vertexCount_eq, monomial, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

@[simp]
theorem edgeCount_monomial (xs : List σ) : (monomial xs).edgeCount = xs.length := by
  simp only [edgeCount_eq, monomial, Option.isSome_some, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private theorem prefixVecAt_monomial {S : Type v} [Semiring S] (w : σ → S) (xs : List σ) :
    ∀ (j : ℕ) (hj : j ≤ (monomial xs).length)
      (v : Fin ((monomial xs).layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (monomial xs).prefixVecAt w j hj v = ((xs.take j).map w).prod
  | 0, _, _ => by
      rw [prefixVecAt_zero]
      simp only [List.take_zero, List.map_nil, List.prod_nil]
  | j + 1, hj, _ => by
      rw [prefixVecAt_succ]
      have hih := prefixVecAt_monomial w xs j (Nat.le_of_succ_le hj)
      simp_rw [hih]
      change (∑ _ : Fin 1, ((xs.take j).map w).prod * w xs[j]) = _
      rw [Finset.univ_unique, Finset.sum_singleton, List.take_add_one,
        List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]

@[simp]
theorem evalAt_monomial {S : Type v} [Semiring S] (w : σ → S) (xs : List σ) :
    (monomial xs).evalAt w = (xs.map w).prod := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_monomial w xs (monomial xs).length le_rfl (monomial xs).sink).trans (by
    simp only [length_monomial, List.take_length])

@[simp]
theorem eval_monomial {R : Type v} [CommSemiring R] (xs : List σ) :
    (monomial xs).eval (R := R) = (xs.map MvPolynomial.X).prod :=
  evalAt_monomial MvPolynomial.X xs

/-! ### Series composition (`concat`) -/

/-- Series composition of `A` and `B`, identifying `A.sink` with `B.source`. -/
@[expose]
def concat (A B : LayeredVarABP σ) : LayeredVarABP σ where
  length := A.length + B.length
  layerSize k :=
    if h : k.val ≤ A.length then A.layerSize ⟨k.val, Nat.lt_succ_of_le h⟩
    else B.layerSize ⟨k.val - A.length, by have := k.isLt; omega⟩
  sourceUnit := by simp only [Nat.zero_le, dite_true, A.sourceUnit]
  sinkUnit := by
    dsimp only
    split_ifs with h
    · have hB : B.length = 0 := by omega
      simpa only [hB, Nat.add_zero] using A.sinkUnit
    · simpa only [Nat.add_sub_cancel_left] using B.sinkUnit
  edgeLabel k u v :=
    if hk : k.val < A.length then
      A.edgeLabel ⟨k.val, hk⟩
        (u.cast (by dsimp only; simp only [Nat.le_of_lt hk, dite_true]))
        (v.cast (by dsimp only; simp only [Nat.succ_le_of_lt hk, dite_true]))
    else
      B.edgeLabel ⟨k.val - A.length, by have := k.isLt; omega⟩
        (u.cast (by
          dsimp only
          split_ifs with hle
          · have heq : (⟨k.val, Nat.lt_succ_of_le hle⟩ : Fin (A.length + 1)) =
                ⟨A.length, Nat.lt_succ_self A.length⟩ := Fin.ext (by dsimp only; omega)
            have h0 : (⟨k.val - A.length, by have := k.isLt; omega⟩ : Fin (B.length + 1)) =
                ⟨0, Nat.zero_lt_succ B.length⟩ := Fin.ext (by dsimp only; omega)
            rw [heq, h0, A.sinkUnit, B.sourceUnit]
          · rfl))
        (v.cast (by
          have hgt : ¬ k.val + 1 ≤ A.length := by omega
          dsimp only
          simp only [hgt, dite_false]
          exact congrArg B.layerSize (Fin.ext (by dsimp only; omega))))

@[simp]
theorem length_concat (A B : LayeredVarABP σ) : (A.concat B).length = A.length + B.length := rfl

theorem layerSize_concat_of_le (A B : LayeredVarABP σ) (k : Fin (A.length + B.length + 1))
    (hk : k.val ≤ A.length) :
    (A.concat B).layerSize k = A.layerSize ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
  simp only [concat, hk, dite_true]

theorem layerSize_concat_of_ge (A B : LayeredVarABP σ) (k : Fin (A.length + B.length + 1))
    (hk : A.length ≤ k.val) :
    (A.concat B).layerSize k = B.layerSize ⟨k.val - A.length, by have := k.isLt; omega⟩ := by
  dsimp only [concat]
  split_ifs with hle
  · have heq : (⟨k.val, Nat.lt_succ_of_le hle⟩ : Fin (A.length + 1)) =
        ⟨A.length, Nat.lt_succ_self A.length⟩ := Fin.ext (by dsimp only; omega)
    have h0 : (⟨k.val - A.length, by have := k.isLt; omega⟩ : Fin (B.length + 1)) =
        ⟨0, Nat.zero_lt_succ B.length⟩ := Fin.ext (by dsimp only; omega)
    rw [heq, h0, A.sinkUnit, B.sourceUnit]
  · rfl

/-- Width of a series composition equals `max A.width B.width`. -/
@[simp]
theorem width_concat (A B : LayeredVarABP σ) : (A.concat B).width = max A.width B.width := by
  apply Nat.le_antisymm
  · rw [width_le_iff]
    intro k
    by_cases hk : k.val ≤ A.length
    · rw [layerSize_concat_of_le A B k hk]
      exact (A.layerSize_le_width _).trans (le_max_left _ _)
    · rw [layerSize_concat_of_ge A B k (Nat.le_of_not_ge hk)]
      exact (B.layerSize_le_width _).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [width_le_iff]
      intro k
      have hk := k.isLt
      have h := (A.concat B).layerSize_le_width
        (⟨k.val, by omega⟩ : Fin (A.length + B.length + 1))
      rwa [layerSize_concat_of_le A B ⟨k.val, by omega⟩ (Nat.le_of_lt_succ hk)] at h
    · rw [width_le_iff]
      intro k
      have hk := k.isLt
      have h := (A.concat B).layerSize_le_width
        (⟨A.length + k.val, by omega⟩ : Fin (A.length + B.length + 1))
      rw [layerSize_concat_of_ge A B ⟨A.length + k.val, by omega⟩ (Nat.le_add_right _ _)] at h
      simpa only [Nat.add_sub_cancel_left] using h

/-- Vertex count of `A.concat B` identifies the single shared vertex `A.sink = B.source`. -/
theorem vertexCount_concat (A B : LayeredVarABP σ) :
    (A.concat B).vertexCount + 1 = A.vertexCount + B.vertexCount := by
  simp only [vertexCount_eq]
  change (∑ k : Fin (A.length + B.length + 1), (A.concat B).layerSize k) + 1 = _
  rw [show (∑ k : Fin (A.length + B.length + 1), (A.concat B).layerSize k) =
      ∑ k : Fin ((A.length + 1) + B.length),
        (A.concat B).layerSize (k.cast (Nat.add_right_comm A.length 1 B.length)) from
      (Fintype.sum_equiv (finCongr (Nat.add_right_comm A.length 1 B.length)) _ _ fun _ => rfl).symm]
  rw [Fin.sum_univ_add]
  have hA : ∑ k : Fin (A.length + 1),
      (A.concat B).layerSize
        ((Fin.castAdd B.length k).cast (Nat.add_right_comm A.length 1 B.length)) =
      ∑ k : Fin (A.length + 1), A.layerSize k :=
    Finset.sum_congr rfl fun k _ => layerSize_concat_of_le A B _ (Nat.le_of_lt_succ k.isLt)
  have hB : (∑ k : Fin B.length,
      (A.concat B).layerSize
        ((Fin.natAdd (A.length + 1) k).cast (Nat.add_right_comm A.length 1 B.length))) + 1 =
      ∑ k : Fin (B.length + 1), B.layerSize k := by
    rw [Fin.sum_univ_succ, add_comm]
    congr 1
    · exact B.sourceUnit.symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact (layerSize_concat_of_ge A B
        ((Fin.natAdd (A.length + 1) k).cast (Nat.add_right_comm A.length 1 B.length))
        (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)).trans
        (congrArg B.layerSize
          (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)))
  rw [hA, add_assoc, hB]

private theorem edgeLabel_concat_left (A B : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin ((A.concat B).layerSize
      ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩))
    (v : Fin ((A.concat B).layerSize
      ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩)) :
    (A.concat B).edgeLabel ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ u v =
      A.edgeLabel k
        (u.cast (layerSize_concat_of_le A B
          ⟨k.val, by have := k.isLt; omega⟩ (Nat.le_of_lt k.isLt)))
        (v.cast (layerSize_concat_of_le A B ⟨k.val + 1, by have := k.isLt; omega⟩ k.isLt)) := by
  change (if hk : k.val < A.length then A.edgeLabel ⟨k.val, hk⟩ _ _ else _) = _
  simp only [k.isLt, dite_true]
  exact edgeLabel_congr A rfl rfl rfl

private theorem concat_right_layerSize (A B : LayeredVarABP σ) {t : ℕ} (ht : t ≤ B.length) :
    (A.concat B).layerSize
        ⟨A.length + t, Nat.lt_succ_of_le (Nat.add_le_add_left ht A.length)⟩ =
      B.layerSize ⟨t, Nat.lt_succ_of_le ht⟩ := by
  have h := layerSize_concat_of_ge A B
    ⟨A.length + t, Nat.lt_succ_of_le (Nat.add_le_add_left ht A.length)⟩
    (Nat.le_add_right A.length t)
  exact h.trans (congrArg B.layerSize (Fin.ext (Nat.add_sub_cancel_left A.length t)))

private theorem edgeLabel_concat_right (A B : LayeredVarABP σ) (k : Fin B.length)
    (u : Fin ((A.concat B).layerSize
      ⟨A.length + k.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left k.isLt A.length)⟩))
    (v : Fin ((A.concat B).layerSize
      ⟨A.length + k.val + 1, Nat.succ_lt_succ (Nat.add_lt_add_left k.isLt A.length)⟩)) :
    (A.concat B).edgeLabel ⟨A.length + k.val, Nat.add_lt_add_left k.isLt A.length⟩ u v =
      B.edgeLabel k
        (u.cast (concat_right_layerSize A B (Nat.le_of_lt k.isLt)))
        (v.cast (concat_right_layerSize A B k.isLt)) := by
  have hge : ¬ A.length + k.val < A.length := by omega
  change (if hk : A.length + k.val < A.length then _ else B.edgeLabel _ _ _) = _
  simp only [hge, dite_false]
  exact edgeLabel_congr B (Fin.ext (Nat.add_sub_cancel_left A.length k.val)) rfl rfl

/-- Edge count of `A.concat B` equals `A.edgeCount + B.edgeCount`. -/
@[simp]
theorem edgeCount_concat (A B : LayeredVarABP σ) :
    (A.concat B).edgeCount = A.edgeCount + B.edgeCount := by
  simp only [edgeCount_eq]
  change (∑ k : Fin (A.length + B.length), ∑ u, ∑ v,
      if ((A.concat B).edgeLabel k u v).isSome then 1 else 0) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    let eu := finCongr (layerSize_concat_of_le A B ⟨k.val, by omega⟩ (Nat.le_of_lt hk))
    let ev := finCongr (layerSize_concat_of_le A B ⟨k.val + 1, by omega⟩ hk)
    refine Fintype.sum_equiv eu _ _ fun u => Fintype.sum_equiv ev _ _ fun v => ?_
    dsimp only [eu, ev, finCongr_apply]
    change (if ((A.concat B).edgeLabel ⟨k.val, _⟩ u v).isSome then 1 else 0) = _
    rw [edgeLabel_concat_left A B k u v]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    let eu := finCongr (concat_right_layerSize A B (Nat.le_of_lt k.isLt))
    let ev := finCongr (concat_right_layerSize A B k.isLt)
    refine Fintype.sum_equiv eu _ _ fun u => Fintype.sum_equiv ev _ _ fun v => ?_
    dsimp only [eu, ev, finCongr_apply]
    change (if ((A.concat B).edgeLabel ⟨A.length + k.val, _⟩ u v).isSome then 1 else 0) = _
    rw [edgeLabel_concat_right A B k u v]
    rfl

private theorem prefixVecAt_concat_left {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length)
      (v : Fin ((A.concat B).layerSize
        ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_add_right A.length B.length))⟩)),
      (A.concat B).prefixVecAt w j (hj.trans (Nat.le_add_right A.length B.length)) v =
        A.prefixVecAt w j hj (v.cast (layerSize_concat_of_le A B ⟨j, by omega⟩ hj))
  | 0, _, _ => by rfl
  | j + 1, hj, v => by
      have hstep := prefixVecAt_succ w (A.concat B)
        (hj := hj.trans (Nat.le_add_right A.length B.length)) v
      rw [hstep, prefixVecAt_succ]
      let eu := finCongr (layerSize_concat_of_le A B ⟨j, by omega⟩ (Nat.le_of_succ_le hj))
      refine Fintype.sum_equiv eu _ _ fun u => ?_
      rw [prefixVecAt_concat_left w A B j (Nat.le_of_succ_le hj) u,
        edgeLabel_concat_left A B ⟨j, hj⟩ u v]
      rfl

private theorem prefixVecAt_concat_right {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) :
    ∀ (t : ℕ) (ht : t ≤ B.length)
      (v : Fin ((A.concat B).layerSize
        ⟨A.length + t, Nat.lt_succ_of_le (Nat.add_le_add_left ht A.length)⟩)),
      (A.concat B).prefixVecAt w (A.length + t) (Nat.add_le_add_left ht A.length) v =
        A.evalAt w * B.prefixVecAt w t ht (v.cast (concat_right_layerSize A B ht))
  | 0, _, v => by
      change (A.concat B).prefixVecAt w A.length _ v = _
      rw [prefixVecAt_concat_left w A B A.length le_rfl v]
      have hv : v.cast (layerSize_concat_of_le A B ⟨A.length, by omega⟩ le_rfl) = A.sink :=
        A.eq_sink _
      simp only [prefixVecAt_zero, mul_one, evalAt_eq_prefixVecAt, hv]
  | t + 1, ht, v => by
      change (A.concat B).prefixVecAt w (A.length + t + 1) _ v = _
      have hstep := prefixVecAt_succ w (A.concat B) (j := A.length + t)
        (hj := Nat.add_le_add_left ht A.length) v
      rw [hstep, prefixVecAt_succ, Finset.mul_sum]
      let eu := finCongr (concat_right_layerSize A B (Nat.le_of_succ_le ht))
      refine Fintype.sum_equiv eu _ _ fun u => ?_
      rw [prefixVecAt_concat_right w A B t (Nat.le_of_succ_le ht) u, mul_assoc,
        edgeLabel_concat_right A B ⟨t, ht⟩ u v]
      rfl

/-- Series composition multiplies evaluations over every semiring. -/
@[simp]
theorem evalAt_concat {S : Type v} [Semiring S] (w : σ → S) (A B : LayeredVarABP σ) :
    (A.concat B).evalAt w = A.evalAt w * B.evalAt w := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_concat_right w A B B.length le_rfl (A.concat B).sink).trans <| by
    simp only [evalAt_eq_prefixVecAt, B.eq_sink]

/-- Series composition multiplies computed polynomials. -/
@[simp]
theorem eval_concat {R : Type v} [CommSemiring R] (A B : LayeredVarABP σ) :
    (A.concat B).eval (R := R) = A.eval (R := R) * B.eval (R := R) :=
  evalAt_concat MvPolynomial.X A B

/-! ### Parallel sum (`add`) for equal length `≥ 2` -/

/-- Parallel sum of two equal-length `LayeredVarABP`s of length at least `2` (sharing the source
and sink while taking the disjoint union of every interior layer). Note that `2 ≤ A.length` is
sharp: without parallel edges, a length-`1` ABP can only compute `0` or a single variable `X x`. -/
@[expose]
def add (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    LayeredVarABP σ where
  length := A.length
  layerSize k :=
    if k.val = 0 ∨ k.val = A.length then 1
    else A.layerSize k + B.layerSize (k.cast (congrArg (· + 1) hlen))
  sourceUnit := by simp only [true_or, ite_true]
  sinkUnit := by simp only [or_true, ite_true]
  edgeLabel k u v :=
    let kB : Fin B.length := k.cast hlen
    if h0 : k.val = 0 then
      have hvlt : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ +
          B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩ := by
        have hv := v.isLt
        have hne : ¬ (k.val + 1 = 0 ∨ k.val + 1 = A.length) := by omega
        dsimp only at hv
        simp only [hne, ite_false] at hv
        exact hv
      if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
        A.edgeLabel k (A.source.cast (congrArg A.layerSize (Fin.ext h0.symm))) ⟨v.val, hv⟩
      else
        B.edgeLabel kB
          (B.source.cast (congrArg B.layerSize (Fin.ext (by simp only [kB, Fin.val_cast, h0]))))
          ⟨v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, by omega⟩
    else if hL : k.val + 1 = A.length then
      have hult : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ +
          B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩ := by
        have hu := u.isLt
        have hk := k.isLt
        have hne : ¬ (k.val = 0 ∨ k.val = A.length) := by omega
        dsimp only at hu
        simp only [hne, ite_false] at hu
        exact hu
      if hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        A.edgeLabel k ⟨u.val, hu⟩ (A.sink.cast (congrArg A.layerSize (Fin.ext hL.symm)))
      else
        B.edgeLabel kB ⟨u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, by omega⟩
          (B.sink.cast
            (congrArg B.layerSize (Fin.ext (by simp only [kB, Fin.val_cast]; omega))))
    else
      have hult : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ +
          B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩ := by
        have hu := u.isLt
        have hk := k.isLt
        have hne : ¬ (k.val = 0 ∨ k.val = A.length) := by omega
        dsimp only at hu
        simp only [hne, ite_false] at hu
        exact hu
      have hvlt : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ +
          B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩ := by
        have hv := v.isLt
        have hne : ¬ (k.val + 1 = 0 ∨ k.val + 1 = A.length) := by omega
        dsimp only at hv
        simp only [hne, ite_false] at hv
        exact hv
      if hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
          A.edgeLabel k ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else none
      else
        if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then none
        else B.edgeLabel kB ⟨u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, by omega⟩
          ⟨v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, by omega⟩

@[simp]
theorem length_add (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).length = A.length := rfl

theorem layerSize_add_interior (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.length + 1)) (h0 : k.val ≠ 0) (hL : k.val ≠ A.length) :
    (A.add B hlen h2).layerSize k =
      A.layerSize k + B.layerSize (k.cast (congrArg (· + 1) hlen)) := by
  simp only [add, h0, hL, or_self, ite_false]

/-- Width of a parallel sum is at most `A.width + B.width`. -/
theorem width_add_le (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).width ≤ A.width + B.width := by
  rw [width_le_iff]
  intro k
  by_cases h : k.val = 0 ∨ k.val = A.length
  · simp only [add, h, ite_true]
    have hA := A.one_le_width
    have hB := B.one_le_width
    omega
  · push Not at h
    rw [layerSize_add_interior A B hlen h2 k h.1 h.2]
    exact Nat.add_le_add (A.layerSize_le_width k) (B.layerSize_le_width _)

/-- Vertex count of `A.add B` identifies both the source and the sink. -/
theorem vertexCount_add (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).vertexCount + 2 = A.vertexCount + B.vertexCount := by
  simp only [vertexCount_eq]
  have hB : ∑ k : Fin (B.length + 1), B.layerSize k =
      ∑ k : Fin (A.length + 1), B.layerSize (k.cast (congrArg (· + 1) hlen)) :=
    (Fintype.sum_equiv (finCongr (congrArg (· + 1) hlen)) _ _ fun _ => rfl).symm
  have htwo : (∑ k : Fin (A.length + 1), if k.val = 0 ∨ k.val = A.length then 1 else 0) = 2 := by
    have hsplit : ∀ k : Fin (A.length + 1),
        (if k.val = 0 ∨ k.val = A.length then 1 else 0) =
          (if k = ⟨0, Nat.zero_lt_succ A.length⟩ then 1 else 0) +
          (if k = ⟨A.length, Nat.lt_succ_self A.length⟩ then 1 else 0) := by
      intro k
      by_cases h0 : k = ⟨0, Nat.zero_lt_succ A.length⟩
      · subst h0
        have hne : (0 : ℕ) ≠ A.length := by omega
        have hne' : (⟨0, Nat.zero_lt_succ A.length⟩ : Fin (A.length + 1)) ≠
            ⟨A.length, Nat.lt_succ_self A.length⟩ := fun h => hne (congrArg Fin.val h)
        simp only [true_or, ite_true, hne', ite_false, Nat.add_zero]
      · by_cases hL : k = ⟨A.length, Nat.lt_succ_self A.length⟩
        · subst hL
          simp only [or_true, ite_true, h0, ite_false, Nat.zero_add]
        · have h0' : k.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hL' : k.val ≠ A.length := fun h => hL (Fin.ext h)
          simp only [h0', hL', or_self, ite_false, h0, hL, Nat.add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ k : Fin (A.length + 1), (A.add B hlen h2).layerSize k) + 2 =
    (∑ k : Fin (A.length + 1), A.layerSize k) + (∑ k : Fin (B.length + 1), B.layerSize k)
  calc (∑ k : Fin (A.length + 1), (A.add B hlen h2).layerSize k) + 2
      = (∑ k : Fin (A.length + 1), (A.add B hlen h2).layerSize k) +
          ∑ k : Fin (A.length + 1), if k.val = 0 ∨ k.val = A.length then 1 else 0 := by
          rw [htwo]
    _ = ∑ k : Fin (A.length + 1),
          ((A.add B hlen h2).layerSize k + if k.val = 0 ∨ k.val = A.length then 1 else 0) :=
          Finset.sum_add_distrib.symm
    _ = ∑ k : Fin (A.length + 1),
          (A.layerSize k + B.layerSize (k.cast (congrArg (· + 1) hlen))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases h : k.val = 0 ∨ k.val = A.length
          · have h1 : (A.add B hlen h2).layerSize k = 1 := by simp only [add, h, ite_true]
            have hA : A.layerSize k = 1 := h.elim
              (fun h0 => (congrArg A.layerSize (Fin.ext h0)).trans A.sourceUnit)
              (fun hL => (congrArg A.layerSize (Fin.ext hL)).trans A.sinkUnit)
            have hB' : B.layerSize (k.cast (congrArg (· + 1) hlen)) = 1 := h.elim
              (fun h0 => (congrArg B.layerSize (Fin.ext (by simp only [Fin.val_cast, h0]))).trans
                B.sourceUnit)
              (fun hL => (congrArg B.layerSize
                (Fin.ext (by simp only [Fin.val_cast, hL, hlen]))).trans B.sinkUnit)
            simp only [h1, hA, hB', h, ite_true]
          · simp only [add, h, ite_false, Nat.add_zero]
    _ = (∑ k : Fin (A.length + 1), A.layerSize k) + ∑ k : Fin (B.length + 1), B.layerSize k := by
          rw [Finset.sum_add_distrib, ← hB]

private theorem add_sum_split {M : Type*} [AddCommMonoid M] {a b n : ℕ} (hn : n = a + b)
    (f : Fin n → M) :
    (∑ x : Fin n, f x) =
      (∑ x : Fin a, f ⟨x.val, hn.symm ▸ Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a b)⟩) +
      (∑ y : Fin b, f ⟨a + y.val, hn.symm ▸ Nat.add_lt_add_left y.isLt a⟩) := by
  subst hn
  rw [Fin.sum_univ_add]
  rfl

private theorem sum_fin_of_eq_one {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1)
    (f : Fin n → M) : (∑ x : Fin n, f x) = f ⟨0, hn.symm ▸ Nat.zero_lt_one⟩ := by
  subst hn
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rfl

private theorem edgeLabel_add_zero_left (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val = 0)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v =
      A.edgeLabel (k.cast (length_add A B hlen h2))
        (A.source.cast (congrArg A.layerSize (Fin.ext (by rw [Fin.val_cast]; exact h0.symm))))
        ⟨v.val, hv⟩ := by
  change (if h0' : k.val = 0 then
      if hv' : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
        A.edgeLabel k (A.source.cast (congrArg A.layerSize (Fin.ext h0'.symm))) ⟨v.val, hv'⟩
      else _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true hv)]
  rfl

private theorem edgeLabel_add_zero_right (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val = 0)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hv : ¬ v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
    (hvB : v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ <
      B.layerSize ⟨(k.cast ((length_add A B hlen h2).trans hlen)).val + 1,
        Nat.succ_lt_succ (k.cast ((length_add A B hlen h2).trans hlen)).isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v =
      B.edgeLabel (k.cast ((length_add A B hlen h2).trans hlen))
        (B.source.cast (congrArg B.layerSize (Fin.ext (by rw [Fin.val_cast]; exact h0.symm))))
        ⟨v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hvB⟩ := by
  change (if h0' : k.val = 0 then
      if hv' : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then _
      else B.edgeLabel (k.cast hlen) _ _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_right_of_eq_false (eq_false hv)]
  rfl

private theorem edgeLabel_add_last_left (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 = A.length)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v =
      A.edgeLabel (k.cast (length_add A B hlen h2)) ⟨u.val, hu⟩
        (A.sink.cast (congrArg A.layerSize
          (Fin.ext (by simp only [Fin.val_cast]; exact hL.symm)))) := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then
      if hu' : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        A.edgeLabel k ⟨u.val, hu'⟩ _ else _ else _) = _
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hL),
    dite_eq_left_of_eq_true (eq_true hu)]
  rfl

private theorem edgeLabel_add_last_right (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 = A.length)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : ¬ u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (huB : u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ <
      B.layerSize ⟨(k.cast ((length_add A B hlen h2).trans hlen)).val,
        Nat.lt_succ_of_lt (k.cast ((length_add A B hlen h2).trans hlen)).isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v =
      B.edgeLabel (k.cast ((length_add A B hlen h2).trans hlen))
        ⟨u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, huB⟩
        (B.sink.cast (congrArg B.layerSize
          (Fin.ext (by simp only [Fin.val_cast]; exact hlen.symm.trans hL.symm)))) := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then
      if hu' : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then _
      else B.edgeLabel (k.cast hlen) _ _ else _) = _
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hL),
    dite_eq_right_of_eq_false (eq_false hu)]
  rfl

private theorem edgeLabel_add_mid_ll (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 ≠ A.length)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v =
      A.edgeLabel (k.cast (length_add A B hlen h2)) ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then _ else
      if hu' : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        if hv' : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
          A.edgeLabel k ⟨u.val, hu'⟩ ⟨v.val, hv'⟩ else none
      else _) = _
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hL),
    dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
  rfl

private theorem edgeLabel_add_mid_lr (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 ≠ A.length)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (hv : ¬ v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v = none := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then _ else
      if hu' : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        if hv' : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then _ else none
      else _) = none
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hL),
    dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]

private theorem edgeLabel_add_mid_rl (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 ≠ A.length)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : ¬ u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v = none := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then _ else
      if hu' : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then _ else
        if hv' : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then none else _) = none
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hL),
    dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)]

private theorem edgeLabel_add_mid_rr (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 ≠ A.length)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : ¬ u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (hv : ¬ v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
    (huB : u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ <
      B.layerSize ⟨(k.cast ((length_add A B hlen h2).trans hlen)).val,
        Nat.lt_succ_of_lt (k.cast ((length_add A B hlen h2).trans hlen)).isLt⟩)
    (hvB : v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ <
      B.layerSize ⟨(k.cast ((length_add A B hlen h2).trans hlen)).val + 1,
        Nat.succ_lt_succ (k.cast ((length_add A B hlen h2).trans hlen)).isLt⟩) :
    (A.add B hlen h2).edgeLabel k u v =
      B.edgeLabel (k.cast ((length_add A B hlen h2).trans hlen))
        ⟨u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, huB⟩
        ⟨v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hvB⟩ := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then _ else
      if hu' : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then _ else
        if hv' : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then _ else
          B.edgeLabel (k.cast hlen) _ _) = _
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hL),
    dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
  rfl

private theorem layerSize_add_interior_eq (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) {i : ℕ} (hi : i < (A.add B hlen h2).length + 1)
    (hiA : i < A.length + 1) (hiB : i < B.length + 1) (h0 : i ≠ 0) (hL : i ≠ A.length) :
    (A.add B hlen h2).layerSize ⟨i, hi⟩ = A.layerSize ⟨i, hiA⟩ + B.layerSize ⟨i, hiB⟩ :=
  (layerSize_add_interior A B hlen h2 ⟨i, hiA⟩ h0 hL).trans
    (congrArg (A.layerSize _ + B.layerSize ·) (Fin.ext rfl))

private theorem edgeCount_add_layer_zero (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val = 0) :
    let kA : Fin A.length := k.cast (length_add A B hlen h2)
    let kB : Fin B.length := k.cast ((length_add A B hlen h2).trans hlen)
    (∑ u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
        ∑ v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
          if ((A.add B hlen h2).edgeLabel k u v).isSome then 1 else 0) =
      (∑ u : Fin (A.layerSize ⟨kA.val, Nat.lt_succ_of_lt kA.isLt⟩),
        ∑ v : Fin (A.layerSize ⟨kA.val + 1, Nat.succ_lt_succ kA.isLt⟩),
          if (A.edgeLabel kA u v).isSome then 1 else 0) +
      (∑ u : Fin (B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩),
        ∑ v : Fin (B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩),
          if (B.edgeLabel kB u v).isSome then 1 else 0) := by
  intro kA kB
  have hu1 : (A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 1 := by
    simp only [add, h0, true_or, ite_true]
  have huA : A.layerSize ⟨kA.val, Nat.lt_succ_of_lt kA.isLt⟩ = 1 :=
    (congrArg A.layerSize (Fin.ext (by simp only [kA, Fin.val_cast, h0]))).trans A.sourceUnit
  have huB : B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩ = 1 :=
    (congrArg B.layerSize (Fin.ext (by simp only [kB, Fin.val_cast, h0]))).trans B.sourceUnit
  have hvsplit := layerSize_add_interior_eq A B hlen h2 (Nat.succ_lt_succ k.isLt)
    (Nat.succ_lt_succ kA.isLt) (Nat.succ_lt_succ kB.isLt) (Nat.succ_ne_zero k.val) (by omega)
  rw [sum_fin_of_eq_one hu1, sum_fin_of_eq_one huA, sum_fin_of_eq_one huB, add_sum_split hvsplit]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [edgeLabel_add_zero_left A B hlen h2 k h0 _ _ v.isLt]
    congr 3
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hge : ¬ A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ + v.val <
        A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := Nat.not_lt_of_le (Nat.le_add_right _ _)
    rw [edgeLabel_add_zero_right A B hlen h2 k h0 _ _ hge
      (by simpa only [kA, kB, Fin.val_cast, Nat.add_sub_cancel_left] using v.isLt)]
    congr 3
    exact edgeLabel_congr B rfl (by simp only [Fin.val_cast, source_val])
      (Nat.add_sub_cancel_left _ _)

private theorem edgeCount_add_layer_last (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 = A.length) :
    let kA : Fin A.length := k.cast (length_add A B hlen h2)
    let kB : Fin B.length := k.cast ((length_add A B hlen h2).trans hlen)
    (∑ u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
        ∑ v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
          if ((A.add B hlen h2).edgeLabel k u v).isSome then 1 else 0) =
      (∑ u : Fin (A.layerSize ⟨kA.val, Nat.lt_succ_of_lt kA.isLt⟩),
        ∑ v : Fin (A.layerSize ⟨kA.val + 1, Nat.succ_lt_succ kA.isLt⟩),
          if (A.edgeLabel kA u v).isSome then 1 else 0) +
      (∑ u : Fin (B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩),
        ∑ v : Fin (B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩),
          if (B.edgeLabel kB u v).isSome then 1 else 0) := by
  intro kA kB
  have hv1 : (A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = 1 := by
    simp only [add, hL, or_true, ite_true]
  have hvA : A.layerSize ⟨kA.val + 1, Nat.succ_lt_succ kA.isLt⟩ = 1 :=
    (congrArg A.layerSize (Fin.ext (by simp only [kA, Fin.val_cast, hL]))).trans A.sinkUnit
  have hvB : B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩ = 1 :=
    (congrArg B.layerSize (Fin.ext (by simp only [kB, Fin.val_cast, hL, hlen]))).trans B.sinkUnit
  have husplit := layerSize_add_interior_eq A B hlen h2 (Nat.lt_succ_of_lt k.isLt)
    (Nat.lt_succ_of_lt kA.isLt) (Nat.lt_succ_of_lt kB.isLt) h0 (Nat.ne_of_lt k.isLt)
  rw [add_sum_split husplit]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_fin_of_eq_one hv1, sum_fin_of_eq_one hvA,
      edgeLabel_add_last_left A B hlen h2 k h0 hL _ _ u.isLt]
    congr 3
  · refine Finset.sum_congr rfl fun u _ => ?_
    have hge : ¬ A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + u.val <
        A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Nat.not_lt_of_le (Nat.le_add_right _ _)
    rw [sum_fin_of_eq_one hv1, sum_fin_of_eq_one hvB,
      edgeLabel_add_last_right A B hlen h2 k h0 hL _ _ hge
        (by simpa only [kA, kB, Fin.val_cast, Nat.add_sub_cancel_left] using u.isLt)]
    congr 3
    exact edgeLabel_congr B rfl (Nat.add_sub_cancel_left _ _)
      (by simp only [Fin.val_cast, sink_val])

private theorem edgeCount_add_layer_mid (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 ≠ A.length) :
    let kA : Fin A.length := k.cast (length_add A B hlen h2)
    let kB : Fin B.length := k.cast ((length_add A B hlen h2).trans hlen)
    (∑ u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
        ∑ v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
          if ((A.add B hlen h2).edgeLabel k u v).isSome then 1 else 0) =
      (∑ u : Fin (A.layerSize ⟨kA.val, Nat.lt_succ_of_lt kA.isLt⟩),
        ∑ v : Fin (A.layerSize ⟨kA.val + 1, Nat.succ_lt_succ kA.isLt⟩),
          if (A.edgeLabel kA u v).isSome then 1 else 0) +
      (∑ u : Fin (B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩),
        ∑ v : Fin (B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩),
          if (B.edgeLabel kB u v).isSome then 1 else 0) := by
  intro kA kB
  have husplit := layerSize_add_interior_eq A B hlen h2 (Nat.lt_succ_of_lt k.isLt)
    (Nat.lt_succ_of_lt kA.isLt) (Nat.lt_succ_of_lt kB.isLt) h0 (Nat.ne_of_lt k.isLt)
  have hvsplit := layerSize_add_interior_eq A B hlen h2 (Nat.succ_lt_succ k.isLt)
    (Nat.succ_lt_succ kA.isLt) (Nat.succ_lt_succ kB.isLt) (Nat.succ_ne_zero k.val) hL
  rw [add_sum_split husplit]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [add_sum_split hvsplit]
    conv_lhs =>
      rhs
      rw [Finset.sum_eq_zero fun y _ => by
        rw [edgeLabel_add_mid_lr A B hlen h2 k h0 hL _ _ u.isLt
          (Nat.not_lt_of_le (Nat.le_add_right _ _))]
        rfl]
    rw [Nat.add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [edgeLabel_add_mid_ll A B hlen h2 k h0 hL _ _ u.isLt v.isLt]
    rfl
  · refine Finset.sum_congr rfl fun u _ => ?_
    have hgeu : ¬ A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + u.val <
        A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Nat.not_lt_of_le (Nat.le_add_right _ _)
    rw [add_sum_split hvsplit]
    conv_lhs =>
      lhs
      rw [Finset.sum_eq_zero fun x _ => by
        rw [edgeLabel_add_mid_rl A B hlen h2 k h0 hL _ _ hgeu x.isLt]
        rfl]
    rw [Nat.zero_add]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hgev : ¬ A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ + v.val <
        A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := Nat.not_lt_of_le (Nat.le_add_right _ _)
    rw [edgeLabel_add_mid_rr A B hlen h2 k h0 hL _ _ hgeu hgev
      (by simpa only [kA, kB, Fin.val_cast, Nat.add_sub_cancel_left] using u.isLt)
      (by simpa only [kA, kB, Fin.val_cast, Nat.add_sub_cancel_left] using v.isLt)]
    congr 3
    exact edgeLabel_congr B rfl (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _)

/-- Edge count of `A.add B` equals `A.edgeCount + B.edgeCount`. -/
@[simp]
theorem edgeCount_add (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).edgeCount = A.edgeCount + B.edgeCount := by
  simp only [edgeCount_eq]
  have hA : (∑ k : Fin A.length, ∑ u, ∑ v, if (A.edgeLabel k u v).isSome then 1 else 0) =
      ∑ k : Fin (A.add B hlen h2).length,
        let kA : Fin A.length := k.cast (length_add A B hlen h2)
        ∑ u : Fin (A.layerSize ⟨kA.val, Nat.lt_succ_of_lt kA.isLt⟩),
          ∑ v : Fin (A.layerSize ⟨kA.val + 1, Nat.succ_lt_succ kA.isLt⟩),
            if (A.edgeLabel kA u v).isSome then 1 else 0 :=
    (Fintype.sum_equiv (finCongr (length_add A B hlen h2)) _ _ fun _ => rfl).symm
  have hB : (∑ k : Fin B.length, ∑ u, ∑ v, if (B.edgeLabel k u v).isSome then 1 else 0) =
      ∑ k : Fin (A.add B hlen h2).length,
        let kB : Fin B.length := k.cast ((length_add A B hlen h2).trans hlen)
        ∑ u : Fin (B.layerSize ⟨kB.val, Nat.lt_succ_of_lt kB.isLt⟩),
          ∑ v : Fin (B.layerSize ⟨kB.val + 1, Nat.succ_lt_succ kB.isLt⟩),
            if (B.edgeLabel kB u v).isSome then 1 else 0 :=
    (Fintype.sum_equiv (finCongr ((length_add A B hlen h2).trans hlen)) _ _ fun _ => rfl).symm
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h0 : k.val = 0
  · exact edgeCount_add_layer_zero A B hlen h2 k h0
  · by_cases hL : k.val + 1 = A.length
    · exact edgeCount_add_layer_last A B hlen h2 k h0 hL
    · exact edgeCount_add_layer_mid A B hlen h2 k h0 hL

private theorem add_sub_lt_layerSize_right (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < A.length)
    (v : Fin ((A.add B hlen h2).layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩))
    (hv : ¬ v.val < A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩) :
    v.val - A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩ <
      B.layerSize ⟨j, Nat.lt_succ_of_lt (hlen ▸ hjL)⟩ := by
  have hsz : (A.add B hlen h2).layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩ =
      A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩ +
      B.layerSize ⟨j, Nat.lt_succ_of_lt (hlen ▸ hjL)⟩ :=
    (layerSize_add_interior A B hlen h2 ⟨j, Nat.lt_succ_of_lt hjL⟩
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1)) (Nat.ne_of_lt hjL)).trans
      (congrArg (A.layerSize _ + B.layerSize ·) (Fin.ext rfl))
  have hv2 : v.val < A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩ +
      B.layerSize ⟨j, Nat.lt_succ_of_lt (hlen ▸ hjL)⟩ := Nat.lt_of_lt_of_eq v.isLt hsz
  omega

private theorem prefixVecAt_add_one {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length)
    (hjL : 1 < A.length) (v : Fin ((A.add B hlen h2).layerSize ⟨1, Nat.lt_succ_of_lt hjL⟩)) :
    (A.add B hlen h2).prefixVecAt w 1 (Nat.le_of_lt hjL) v =
      if hv : v.val < A.layerSize ⟨1, Nat.lt_succ_of_lt hjL⟩ then
        A.prefixVecAt w 1 (Nat.le_of_lt hjL) ⟨v.val, hv⟩
      else
        B.prefixVecAt w 1 (hlen ▸ Nat.le_of_lt hjL)
          ⟨v.val - A.layerSize ⟨1, Nat.lt_succ_of_lt hjL⟩,
            add_sub_lt_layerSize_right A B hlen h2 le_rfl hjL v hv⟩ := by
  have hstep := prefixVecAt_succ w (A.add B hlen h2) (j := 0) (hj := Nat.le_of_lt hjL) v
  rw [hstep, sum_sourceLayer, prefixVecAt_zero, one_mul]
  split_ifs with hv
  · rw [prefixVecAt_succ, sum_sourceLayer, prefixVecAt_zero, one_mul,
      edgeLabel_add_zero_left A B hlen h2 ⟨0, Nat.le_of_lt hjL⟩ rfl _ _ hv]
    rfl
  · have hvB : v.val - A.layerSize ⟨1, Nat.lt_succ_of_lt hjL⟩ <
        B.layerSize ⟨((⟨0, Nat.le_of_lt hjL⟩ : Fin (A.add B hlen h2).length).cast
            ((length_add A B hlen h2).trans hlen)).val + 1,
          Nat.succ_lt_succ
            ((⟨0, Nat.le_of_lt hjL⟩ : Fin (A.add B hlen h2).length).cast
              ((length_add A B hlen h2).trans hlen)).isLt⟩ :=
      Nat.lt_of_lt_of_eq (add_sub_lt_layerSize_right A B hlen h2 le_rfl hjL v hv)
        (congrArg B.layerSize (Fin.ext rfl))
    rw [prefixVecAt_succ, sum_sourceLayer, prefixVecAt_zero, one_mul,
      edgeLabel_add_zero_right A B hlen h2 ⟨0, Nat.le_of_lt hjL⟩ rfl _ _ hv hvB]
    rfl

private theorem prefixVecAt_add_step {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length)
    (j : ℕ) (hjL : j + 2 < A.length)
    (hih : ∀ v : Fin ((A.add B hlen h2).layerSize
        ⟨j + 1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hjL)⟩),
      (A.add B hlen h2).prefixVecAt w (j + 1) (Nat.le_of_lt (Nat.lt_of_succ_lt hjL)) v =
        if hv : v.val < A.layerSize ⟨j + 1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hjL)⟩ then
          A.prefixVecAt w (j + 1) (Nat.le_of_lt (Nat.lt_of_succ_lt hjL)) ⟨v.val, hv⟩
        else
          B.prefixVecAt w (j + 1) (hlen ▸ Nat.le_of_lt (Nat.lt_of_succ_lt hjL))
            ⟨v.val - A.layerSize ⟨j + 1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hjL)⟩,
              add_sub_lt_layerSize_right A B hlen h2 (Nat.succ_le_succ (Nat.zero_le j))
                (Nat.lt_of_succ_lt hjL) v hv⟩)
    (v : Fin ((A.add B hlen h2).layerSize ⟨j + 2, Nat.lt_succ_of_lt hjL⟩)) :
    (A.add B hlen h2).prefixVecAt w (j + 2) (Nat.le_of_lt hjL) v =
      if hv : v.val < A.layerSize ⟨j + 2, Nat.lt_succ_of_lt hjL⟩ then
        A.prefixVecAt w (j + 2) (Nat.le_of_lt hjL) ⟨v.val, hv⟩
      else
        B.prefixVecAt w (j + 2) (hlen ▸ Nat.le_of_lt hjL)
          ⟨v.val - A.layerSize ⟨j + 2, Nat.lt_succ_of_lt hjL⟩,
            add_sub_lt_layerSize_right A B hlen h2
              (Nat.succ_le_succ (Nat.zero_le _)) hjL v hv⟩ := by
  have hjL' : j + 1 < A.length := Nat.lt_of_succ_lt hjL
  have husplit : (A.add B hlen h2).layerSize ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩ =
      A.layerSize ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩ +
      B.layerSize ⟨j + 1, Nat.lt_succ_of_lt (hlen ▸ hjL')⟩ :=
    (layerSize_add_interior A B hlen h2 ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩
      (Nat.succ_ne_zero j) (Nat.ne_of_lt hjL')).trans
      (congrArg (A.layerSize _ + B.layerSize ·) (Fin.ext rfl))
  have h0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have hL : j + 1 + 1 ≠ A.length := Nat.ne_of_lt hjL
  rw [prefixVecAt_succ w (A.add B hlen h2) (j := j + 1) (hj := Nat.le_of_lt hjL) v,
    add_sum_split husplit]
  split_ifs with hv
  · conv_lhs =>
      rhs
      rw [Finset.sum_eq_zero fun y _ => by
        rw [edgeLabel_add_mid_rl A B hlen h2 ⟨j + 1, hjL'⟩ h0 hL _ _
          (Nat.not_lt_of_le (Nat.le_add_right _ _)) hv]
        simp only [Option.elim, mul_zero]]
    rw [add_zero, prefixVecAt_succ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hih, edgeLabel_add_mid_ll A B hlen h2 ⟨j + 1, hjL'⟩ h0 hL _ _ u.isLt hv]
    simp only [u.isLt, dite_true]
    rfl
  · conv_lhs =>
      lhs
      rw [Finset.sum_eq_zero fun x _ => by
        rw [edgeLabel_add_mid_lr A B hlen h2 ⟨j + 1, hjL'⟩ h0 hL _ _ x.isLt hv]
        simp only [Option.elim, mul_zero]]
    rw [zero_add, prefixVecAt_succ]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hge : ¬ A.layerSize ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩ + u.val <
        A.layerSize ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩ := Nat.not_lt_of_le (Nat.le_add_right _ _)
    let k0 : Fin (A.add B hlen h2).length := ⟨j + 1, hjL'⟩
    have huB : A.layerSize ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩ + u.val -
        A.layerSize ⟨j + 1, Nat.lt_succ_of_lt hjL'⟩ <
        B.layerSize ⟨(k0.cast ((length_add A B hlen h2).trans hlen)).val,
          Nat.lt_succ_of_lt (k0.cast ((length_add A B hlen h2).trans hlen)).isLt⟩ := by
      simpa only [Nat.add_sub_cancel_left, k0, Fin.val_cast] using u.isLt
    have hvB : v.val - A.layerSize ⟨j + 2, Nat.lt_succ_of_lt hjL⟩ <
        B.layerSize ⟨(k0.cast ((length_add A B hlen h2).trans hlen)).val + 1,
          Nat.succ_lt_succ (k0.cast ((length_add A B hlen h2).trans hlen)).isLt⟩ :=
      Nat.lt_of_lt_of_eq
        (add_sub_lt_layerSize_right A B hlen h2 (Nat.succ_le_succ (Nat.zero_le _)) hjL v hv)
        (congrArg B.layerSize (Fin.ext rfl))
    rw [hih, edgeLabel_add_mid_rr A B hlen h2 k0 h0 hL _ _ hge hv huB hvB]
    simp only [hge, dite_false]
    congr 1
    · congr 1
      exact Fin.ext (Nat.add_sub_cancel_left _ _)
    · congr 1
      exact edgeLabel_congr B (Fin.ext rfl) (Nat.add_sub_cancel_left _ _) rfl

private theorem prefixVecAt_add_interior {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjL : j < A.length)
      (v : Fin ((A.add B hlen h2).layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩)),
      (A.add B hlen h2).prefixVecAt w j (Nat.le_of_lt hjL) v =
        if hv : v.val < A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩ then
          A.prefixVecAt w j (Nat.le_of_lt hjL) ⟨v.val, hv⟩
        else
          B.prefixVecAt w j (hlen ▸ Nat.le_of_lt hjL)
            ⟨v.val - A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩,
              add_sub_lt_layerSize_right A B hlen h2 hj1 hjL v hv⟩
  | 0, hj1, _, _ => by omega
  | 1, _, hjL, v => prefixVecAt_add_one w A B hlen h2 hjL v
  | j + 2, _, hjL, v =>
      prefixVecAt_add_step w A B hlen h2 j hjL
        (prefixVecAt_add_interior w A B hlen h2 (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
          (Nat.lt_of_succ_lt hjL)) v

/-- Parallel sum adds evaluations over every semiring. -/
@[simp]
theorem evalAt_add {S : Type v} [Semiring S] (w : σ → S) (A B : LayeredVarABP σ)
    (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).evalAt w = A.evalAt w + B.evalAt w := by
  obtain ⟨L, hL⟩ : ∃ L, A.length = L + 1 := ⟨A.length - 1, by omega⟩
  have h1L : 1 ≤ L := by omega
  have hLlt : L < A.length := by omega
  have hL0 : L ≠ 0 := by omega
  have husplit : (A.add B hlen h2).layerSize ⟨L, Nat.lt_succ_of_lt hLlt⟩ =
      A.layerSize ⟨L, Nat.lt_succ_of_lt hLlt⟩ +
      B.layerSize ⟨L, Nat.lt_succ_of_lt (hlen ▸ hLlt)⟩ :=
    (layerSize_add_interior A B hlen h2 ⟨L, Nat.lt_succ_of_lt hLlt⟩ hL0 (Nat.ne_of_lt hLlt)).trans
      (congrArg (A.layerSize _ + B.layerSize ·) (Fin.ext rfl))
  have hstep : ∀ (P : LayeredVarABP σ) (hPL : P.length = L + 1),
      P.evalAt w =
        ∑ u : Fin (P.layerSize ⟨L, Nat.lt_succ_of_lt (hPL.symm ▸ Nat.lt_succ_self L)⟩),
          P.prefixVecAt w L (hPL.symm ▸ Nat.le_succ L) u *
            Option.elim (P.edgeLabel ⟨L, hPL.symm ▸ Nat.lt_succ_self L⟩ u
              (P.sink.cast (congrArg P.layerSize (Fin.ext hPL)))) 0 w := by
    intro P hPL
    cases P with
    | mk len ls su tu el =>
        dsimp only at hPL
        subst hPL
        rfl
  rw [hstep (A.add B hlen h2) hL, hstep A hL, hstep B (hlen.symm.trans hL), add_sum_split husplit]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [prefixVecAt_add_interior w A B hlen h2 L h1L hLlt,
      edgeLabel_add_last_left A B hlen h2 ⟨L, hLlt⟩ hL0 hL.symm _ _ u.isLt]
    simp only [u.isLt, dite_true]
    rfl
  · refine Finset.sum_congr rfl fun u _ => ?_
    have hge : ¬ A.layerSize ⟨L, Nat.lt_succ_of_lt hLlt⟩ + u.val <
        A.layerSize ⟨L, Nat.lt_succ_of_lt hLlt⟩ := Nat.not_lt_of_le (Nat.le_add_right _ _)
    let k0 : Fin (A.add B hlen h2).length := ⟨L, hLlt⟩
    have huB : A.layerSize ⟨L, Nat.lt_succ_of_lt hLlt⟩ + u.val -
        A.layerSize ⟨L, Nat.lt_succ_of_lt hLlt⟩ <
        B.layerSize ⟨(k0.cast ((length_add A B hlen h2).trans hlen)).val,
          Nat.lt_succ_of_lt (k0.cast ((length_add A B hlen h2).trans hlen)).isLt⟩ := by
      simpa only [Nat.add_sub_cancel_left, k0, Fin.val_cast] using u.isLt
    rw [prefixVecAt_add_interior w A B hlen h2 L h1L hLlt,
      edgeLabel_add_last_right A B hlen h2 k0 hL0 hL.symm _ _ hge huB]
    simp only [hge, dite_false]
    congr 1
    · congr 1
      exact Fin.ext (Nat.add_sub_cancel_left _ _)
    · congr 1
      exact edgeLabel_congr B (Fin.ext rfl) (Nat.add_sub_cancel_left _ _)
        (by simp only [Fin.val_cast, sink_val])

/-- Parallel sum adds computed polynomials. -/
@[simp]
theorem eval_add {R : Type v} [CommSemiring R] (A B : LayeredVarABP σ)
    (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).eval (R := R) = A.eval (R := R) + B.eval (R := R) :=
  evalAt_add MvPolynomial.X A B hlen h2

/-! ### Width padding (`padWidth`) -/

/-- Pad every interior layer of `A` to size `max (A.layerSize k) w` by adding isolated vertices,
leaving the source, sink, edges, and evaluation unchanged. -/
@[expose]
def padWidth (A : LayeredVarABP σ) (w : ℕ) : LayeredVarABP σ where
  length := A.length
  layerSize k := if k.val = 0 ∨ k.val = A.length then 1 else max (A.layerSize k) w
  sourceUnit := by simp only [true_or, ite_true]
  sinkUnit := by simp only [or_true, ite_true]
  edgeLabel k u v :=
    if hu : u.val < A.layerSize k.castSucc then
      if hv : v.val < A.layerSize k.succ then
        A.edgeLabel k ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else none
    else none

@[simp]
theorem length_padWidth (A : LayeredVarABP σ) (w : ℕ) : (A.padWidth w).length = A.length := rfl

theorem layerSize_padWidth_interior (A : LayeredVarABP σ) (w : ℕ) (k : Fin (A.length + 1))
    (h0 : k.val ≠ 0) (hL : k.val ≠ A.length) :
    (A.padWidth w).layerSize k = max (A.layerSize k) w := by
  simp only [padWidth, h0, hL, or_self, ite_false]

private theorem layerSize_le_padWidth (A : LayeredVarABP σ) (w : ℕ)
    (k : Fin (A.length + 1)) : A.layerSize k ≤ (A.padWidth w).layerSize k := by
  dsimp only [padWidth]
  split_ifs with h
  · rcases h with h0 | hL
    · rw [show k = ⟨0, Nat.zero_lt_succ A.length⟩ from Fin.ext h0, A.sourceUnit]
    · rw [show k = ⟨A.length, Nat.lt_succ_self A.length⟩ from Fin.ext hL, A.sinkUnit]
  · exact le_max_left _ _

/-- Width of `A.padWidth w` is at most `max A.width w`. -/
theorem width_padWidth_le (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).width ≤ max A.width w := by
  rw [width_le_iff]
  intro k
  dsimp only [padWidth]
  split_ifs with h
  · exact A.one_le_width.trans (le_max_left _ _)
  · exact max_le_max (A.layerSize_le_width k) le_rfl

/-- For `2 ≤ A.length` and `A.width ≤ w`, `A.padWidth w` has width exactly `w`. -/
theorem width_padWidth_of_le (A : LayeredVarABP σ) {w : ℕ} (h2 : 2 ≤ A.length)
    (hw : A.width ≤ w) : (A.padWidth w).width = w := by
  apply Nat.le_antisymm
  · exact (A.width_padWidth_le w).trans (max_le hw le_rfl)
  · have h := (A.padWidth w).layerSize_le_width (⟨1, by omega⟩ : Fin (A.length + 1))
    rw [layerSize_padWidth_interior A w ⟨1, by omega⟩ (by simp) (by dsimp only; omega)] at h
    exact (le_max_right _ _).trans h

private theorem sum_fin_pad {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : Fin b → M) (hzero : ∀ x : Fin b, ¬ x.val < a → f x = 0) :
    (∑ x : Fin b, f x) = ∑ x : Fin a, f ⟨x.val, Nat.lt_of_lt_of_le x.isLt hab⟩ := by
  have hsplit := add_sum_split (a := a) (b := b - a) (n := b) (by omega) f
  rw [hsplit]
  have h0 : (∑ y : Fin (b - a), f ⟨a + y.val, by have := y.isLt; omega⟩) = 0 :=
    Finset.sum_eq_zero fun y _ => hzero _ (by dsimp only; omega)
  rw [h0, add_zero]

private theorem edgeLabel_padWidth_of_lt (A : LayeredVarABP σ) (w : ℕ)
    (k : Fin (A.padWidth w).length)
    (u : Fin ((A.padWidth w).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.padWidth w).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :
    (A.padWidth w).edgeLabel k u v = A.edgeLabel k ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  change (if hu' : u.val < A.layerSize k.castSucc then
      if hv' : v.val < A.layerSize k.succ then A.edgeLabel k ⟨u.val, hu'⟩ ⟨v.val, hv'⟩
      else none else none) = _
  have hu' : u.val < A.layerSize k.castSucc := hu
  have hv' : v.val < A.layerSize k.succ := hv
  simp only [hu', hv', dite_true]

private theorem edgeLabel_padWidth_of_not_lt_left (A : LayeredVarABP σ) (w : ℕ)
    (k : Fin (A.padWidth w).length)
    (u : Fin ((A.padWidth w).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.padWidth w).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hu : ¬ u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) :
    (A.padWidth w).edgeLabel k u v = none := by
  change (if hu' : u.val < A.layerSize k.castSucc then _ else none) = none
  have hu' : ¬ u.val < A.layerSize k.castSucc := hu
  simp only [hu', dite_false]

private theorem edgeLabel_padWidth_of_not_lt_right (A : LayeredVarABP σ) (w : ℕ)
    (k : Fin (A.padWidth w).length)
    (u : Fin ((A.padWidth w).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.padWidth w).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
    (hv : ¬ v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :
    (A.padWidth w).edgeLabel k u v = none := by
  by_cases hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  · change (if hu' : u.val < A.layerSize k.castSucc then
        if hv' : v.val < A.layerSize k.succ then _ else none else none) = none
    have hu' : u.val < A.layerSize k.castSucc := hu
    have hv' : ¬ v.val < A.layerSize k.succ := hv
    simp only [hu', hv', dite_true, dite_false]
  · exact edgeLabel_padWidth_of_not_lt_left A w k u v hu

/-- Width padding adds only isolated vertices and preserves `edgeCount`. -/
@[simp]
theorem edgeCount_padWidth (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).edgeCount = A.edgeCount := by
  simp only [edgeCount_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ≤
      (A.padWidth w).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ :=
    layerSize_le_padWidth A w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have h2 : A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ≤
      (A.padWidth w).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ :=
    layerSize_le_padWidth A w ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  rw [sum_fin_pad h1]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_fin_pad h2]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [edgeLabel_padWidth_of_lt A w k _ _ u.isLt v.isLt]
    · intro v hv
      rw [edgeLabel_padWidth_of_not_lt_right A w k _ _ hv]
      rfl
  · intro u hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [edgeLabel_padWidth_of_not_lt_left A w k _ _ hu]
    rfl

private theorem prefixVecAt_padWidth {S : Type v} [Semiring S] (f : σ → S)
    (A : LayeredVarABP σ) (w : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ A.length)
      (v : Fin ((A.padWidth w).layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (A.padWidth w).prefixVecAt f j hj v =
        if hv : v.val < A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩ then
          A.prefixVecAt f j hj ⟨v.val, hv⟩
        else 0
  | 0, _, v => by
      have hv : v.val < A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩ := by
        have hv2 : v.val < 1 := Nat.lt_of_lt_of_eq v.isLt (A.padWidth w).sourceUnit
        rw [A.sourceUnit]
        exact hv2
      simp only [prefixVecAt_zero, hv, dite_true]
  | j + 1, hj, v => by
      have hstep := prefixVecAt_succ f (A.padWidth w) (j := j) (hj := hj) v
      rw [hstep]
      split_ifs with hv
      · have hle : A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ ≤
            (A.padWidth w).layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ :=
          layerSize_le_padWidth A w ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩
        rw [sum_fin_pad hle, prefixVecAt_succ]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [prefixVecAt_padWidth f A w j (Nat.le_of_succ_le hj),
            edgeLabel_padWidth_of_lt A w ⟨j, hj⟩ _ _ u.isLt hv]
          simp only [u.isLt, dite_true]
          rfl
        · intro u hu
          rw [edgeLabel_padWidth_of_not_lt_left A w ⟨j, hj⟩ u v hu]
          simp only [Option.elim, mul_zero]
      · refine Finset.sum_eq_zero fun u _ => ?_
        rw [edgeLabel_padWidth_of_not_lt_right A w ⟨j, hj⟩ u v hv]
        simp only [Option.elim, mul_zero]

/-- Width padding preserves `evalAt`. -/
@[simp]
theorem evalAt_padWidth {S : Type v} [Semiring S] (f : σ → S) (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).evalAt f = A.evalAt f := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_padWidth f A w A.length le_rfl (A.padWidth w).sink).trans <| by
    have hv : (A.padWidth w).sink.val < A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩ := by
      rw [A.sinkUnit, sink_val]
      exact Nat.zero_lt_one
    simp only [hv, dite_true, evalAt_eq_prefixVecAt, A.eq_sink]

/-- Width padding preserves `eval`. -/
@[simp]
theorem eval_padWidth {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).eval (R := R) = A.eval (R := R) :=
  evalAt_padWidth MvPolynomial.X A w

/-! ### Exact bridge to `Cslib.BranchingPrograms.ABP` -/

section ToABP

private def addNodes {L : Type*} {n : ℕ} (P : LabelledBP L n) :
    {m : ℕ} → (Fin m → List (L × Fin n)) → LabelledBP L (n + m)
  | 0, _ => P
  | m + 1, edges =>
      (addNodes P (edges ∘ Fin.castSucc)).node
        ((edges (Fin.last m)).map (Prod.map id (Fin.castAdd m)))

private theorem edgeCount_addNodes {L : Type*} {n : ℕ} (P : LabelledBP L n) :
    ∀ {m : ℕ} (edges : Fin m → List (L × Fin n)),
      (addNodes P edges).edgeCount = P.edgeCount + ∑ i : Fin m, (edges i).length
  | 0, _ => by simp only [addNodes, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  | m + 1, edges => by
      simp only [addNodes, LabelledBP.edgeCount, List.length_map,
        edgeCount_addNodes P (edges ∘ Fin.castSucc), Fin.sum_univ_castSucc, Function.comp_apply,
        Nat.add_assoc]

private theorem sums_addNodes_castAdd {L A : Type*} [Semiring A] (w : L → A) {n : ℕ}
    (P : LabelledBP L n) :
    ∀ {m : ℕ} (edges : Fin m → List (L × Fin n)) (v : Fin n),
      (addNodes P edges).sums w (Fin.castAdd m v) = P.sums w v
  | 0, _, _ => rfl
  | m + 1, edges, v => by
      exact (LabelledBP.sums_node_castSucc w _ _ (Fin.castAdd m v)).trans
        (sums_addNodes_castAdd w P (edges ∘ Fin.castSucc) v)

private theorem sums_addNodes_natAdd {L A : Type*} [Semiring A] (w : L → A) {n : ℕ}
    (P : LabelledBP L n) :
    ∀ {m : ℕ} (edges : Fin m → List (L × Fin n)) (i : Fin m),
      (addNodes P edges).sums w (Fin.natAdd n i) =
        ((edges i).map fun e => w e.1 * P.sums w e.2).sum
  | 0, _, i => i.elim0
  | m + 1, edges, i =>
      Fin.lastCases
        (by
          refine (LabelledBP.sums_node_last w _ _).trans ?_
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun e _ => ?_
          simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq,
            sums_addNodes_castAdd])
        (fun i =>
          (LabelledBP.sums_node_castSucc w _ _ (Fin.natAdd n i)).trans
            (sums_addNodes_natAdd w P (edges ∘ Fin.castSucc) i))
        i

private theorem source_addNodes_of_eq_one {L : Type*} {n m : ℕ} (P : LabelledBP L n)
    (hm : m = 1) (edges : Fin m → List (L × Fin n)) :
    (addNodes P edges).source = Fin.natAdd n ⟨0, hm.symm ▸ Nat.zero_lt_one⟩ := by
  subst hm
  apply Fin.ext
  simp only [addNodes, LabelledBP.source, Fin.val_last, Fin.val_natAdd, Nat.add_zero]

private theorem edgeCount_cast_bp {L : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (P : LabelledBP L n₁) :
    (h ▸ P).edgeCount = P.edgeCount := by
  subst h
  rfl

private theorem value_cast_bp {L : Type*} {A : Type*} [Semiring A] (w : L → A) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (P : LabelledBP L n₁) :
    (h ▸ P).value w = P.value w := by
  subst h
  rfl

/-- Number of nodes in the last `d + 1` layers (layers `A.length - d` through `A.length`). -/
private def suffixNodes {N : ℕ} (A : LayeredVarABP (Fin N)) :
    (d : ℕ) → d ≤ A.length → ℕ
  | 0, _ => 1
  | d + 1, hd =>
      suffixNodes A d (Nat.le_of_succ_le hd) +
        A.layerSize ⟨A.length - (d + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

private theorem suffixNodes_eq_sum {N : ℕ} (A : LayeredVarABP (Fin N)) :
    ∀ (d : ℕ) (hd : d ≤ A.length),
      suffixNodes A d hd =
        ∑ i : Fin (d + 1), A.layerSize ⟨A.length - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  | 0, _ => by
      rw [Fin.sum_univ_one]
      simpa only [suffixNodes, Fin.val_zero, Nat.sub_zero] using A.sinkUnit.symm
  | d + 1, hd => by
      simp only [suffixNodes, suffixNodes_eq_sum A d (Nat.le_of_succ_le hd), Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]

private theorem suffixNodes_length {N : ℕ} (A : LayeredVarABP (Fin N)) :
    suffixNodes A A.length le_rfl = A.vertexCount := by
  rw [suffixNodes_eq_sum]
  exact A.vertexCount_reverse

/-- Index of vertex `v` in layer `A.length - d` inside `toABPPrefix A d hd`. -/
private def layerNode {N : ℕ} (A : LayeredVarABP (Fin N)) :
    (d : ℕ) → (hd : d ≤ A.length) →
    Fin (A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) → Fin (suffixNodes A d hd)
  | 0, _, v => v.cast A.sinkUnit
  | d + 1, hd, v => Fin.natAdd (suffixNodes A d (Nat.le_of_succ_le hd)) v

/-- Build the `ABP` corresponding to the suffix of `A` from layer `A.length - d` to the sink. -/
private noncomputable def toABPPrefix (F : Type*) [Semiring F] {N : ℕ}
    (A : LayeredVarABP (Fin N)) :
    (d : ℕ) → (hd : d ≤ A.length) → ABP F N (suffixNodes A d hd)
  | 0, _ => LabelledBP.target
  | d + 1, hd =>
      addNodes (toABPPrefix F A d (Nat.le_of_succ_le hd)) fun u =>
        (List.finRange (A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)).filterMap
          fun v =>
            (A.edgeLabel ⟨A.length - (d + 1), sub_succ_lt hd⟩ u
              (v.cast (congrArg A.layerSize (Fin.ext (sub_succ_add_one hd).symm)))).map fun i =>
                (ABP.Label.test i Polynomial.X, layerNode A d (Nat.le_of_succ_le hd) v)

/-- Convert a `LayeredVarABP (Fin N)` into an exact `Cslib.BranchingPrograms.ABP F N A.vertexCount`
over any semiring `F`, preserving node count, edge count, and evaluation. -/
noncomputable def toABP (F : Type*) [Semiring F] {N : ℕ} (A : LayeredVarABP (Fin N)) :
    ABP F N A.vertexCount :=
  suffixNodes_length A ▸ toABPPrefix F A A.length le_rfl

private theorem length_filterMap_option {α β : Type*} (l : List α) (g : α → Option β) :
    (l.filterMap g).length = (l.map fun a => if (g a).isSome then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      cases h : g a <;>
        simp only [List.filterMap_cons, h, List.map_cons, List.sum_cons, Option.isSome_none,
          Option.isSome_some, Bool.false_eq_true, ite_false, ite_true, List.length_cons,
          Nat.zero_add, Nat.add_comm 1, ih]

private theorem edgeCount_toABPPrefix (F : Type*) [Semiring F] {N : ℕ}
    (A : LayeredVarABP (Fin N)) :
    ∀ (d : ℕ) (hd : d ≤ A.length),
      (toABPPrefix F A d hd).edgeCount =
        ∑ i : Fin d,
          ∑ u : Fin (A.layerSize ⟨A.length - (i.val + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩),
            ∑ v : Fin (A.layerSize ⟨A.length - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩),
              if (A.edgeLabel ⟨A.length - (i.val + 1), sub_succ_lt (Nat.le_trans i.isLt hd)⟩ u
                (v.cast (congrArg A.layerSize
                  (Fin.ext (sub_succ_add_one (Nat.le_trans i.isLt hd)).symm)))).isSome
              then 1 else 0
  | 0, _ => by simp only [toABPPrefix, LabelledBP.edgeCount, Finset.univ_eq_empty, Finset.sum_empty]
  | d + 1, hd => by
      dsimp only [toABPPrefix, suffixNodes]
      rw [edgeCount_addNodes, edgeCount_toABPPrefix F A d (Nat.le_of_succ_le hd),
        Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [length_filterMap_option, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun v _ => ?_
      simp only [Option.isSome_map]
      congr 3

/-- `toABP` preserves the exact edge count. -/
@[simp]
theorem edgeCount_toABP (F : Type*) [Semiring F] {N : ℕ} (A : LayeredVarABP (Fin N)) :
    (A.toABP F).edgeCount = A.edgeCount := by
  rw [toABP, edgeCount_cast_bp, edgeCount_toABPPrefix, edgeCount_eq]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have hk := k.isLt
  have hrev : Fin.rev k = ⟨A.length - (k.val + 1), by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev])
  let eu : Fin (A.layerSize ⟨A.length - (k.val + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) ≃
      Fin (A.layerSize ⟨(Fin.rev k).val, Nat.lt_succ_of_lt (Fin.rev k).isLt⟩) :=
    finCongr (congrArg A.layerSize (Fin.ext (by simp only [Fin.val_rev])))
  let ev : Fin (A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) ≃
      Fin (A.layerSize ⟨(Fin.rev k).val + 1, Nat.succ_lt_succ (Fin.rev k).isLt⟩) :=
    finCongr (congrArg A.layerSize (Fin.ext (by simp only [Fin.val_rev]; omega)))
  refine Fintype.sum_equiv eu _ _ fun u => Fintype.sum_equiv ev _ _ fun v => ?_
  dsimp only [eu, ev, finCongr_apply, Fin.revPerm_apply]
  congr 3

private theorem sum_map_filterMap_option {α β S : Type*} [AddCommMonoid S] (l : List α)
    (g : α → Option β) (f : β → S) :
    ((l.filterMap g).map f).sum = (l.map fun a => Option.elim (g a) 0 f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      cases h : g a <;>
        simp only [List.filterMap_cons, h, List.map_cons, List.sum_cons, Option.elim, zero_add, ih]

private theorem sums_toABPPrefix {F : Type*} [CommSemiring F] {S : Type*} [CommSemiring S]
    [Algebra F S] {N : ℕ} (A : LayeredVarABP (Fin N)) (x : Fin N → S) :
    ∀ (d : ℕ) (hd : d ≤ A.length)
      (u : Fin (A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)),
      (toABPPrefix F A d hd).sums (fun l => l.value x) (layerNode A d hd u) =
        suffixVecAt x A d hd u
  | 0, _, _ => rfl
  | d + 1, hd, u => by
      change (addNodes (toABPPrefix F A d (Nat.le_of_succ_le hd)) fun u' =>
          (List.finRange (A.layerSize ⟨A.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)).filterMap
            fun v =>
              (A.edgeLabel ⟨A.length - (d + 1), sub_succ_lt hd⟩ u'
                (v.cast (congrArg A.layerSize (Fin.ext (sub_succ_add_one hd).symm)))).map fun i =>
                  (ABP.Label.test i Polynomial.X, layerNode A d (Nat.le_of_succ_le hd) v)).sums
        (fun l => l.value x) (Fin.natAdd (suffixNodes A d (Nat.le_of_succ_le hd)) u) =
        suffixVecAt x A (d + 1) hd u
      rw [sums_addNodes_natAdd, suffixVecAt, sum_map_filterMap_option, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun v _ => ?_
      cases h : A.edgeLabel ⟨A.length - (d + 1), sub_succ_lt hd⟩ u
          (v.cast (congrArg A.layerSize (Fin.ext (sub_succ_add_one hd).symm))) with
      | none => simp only [Option.map_none, Option.elim, zero_mul]
      | some i =>
          simp only [Option.map_some, Option.elim]
          rw [sums_toABPPrefix A x d (Nat.le_of_succ_le hd) v]
          simp only [ABP.Label.value, Polynomial.aeval_X]

/-- `toABP` preserves evaluation at every point `x : Fin N → S` in every `F`-algebra `S`. -/
@[simp]
theorem eval_toABP {F : Type*} [CommSemiring F] {S : Type*} [CommSemiring S] [Algebra F S]
    {N : ℕ} (A : LayeredVarABP (Fin N)) (x : Fin N → S) :
    (A.toABP F).eval x = A.evalAt x := by
  rw [ABP.eval, toABP, value_cast_bp, LabelledBP.value, evalAt_eq_suffixVecAt]
  cases A with
  | mk len ls su tu el =>
      cases len with
      | zero => rfl
      | succ L =>
          dsimp only [toABPPrefix, suffixNodes]
          rw [source_addNodes_of_eq_one _ (by simpa only [Nat.sub_self] using su)]
          exact sums_toABPPrefix ⟨L + 1, ls, su, tu, el⟩ x (L + 1) le_rfl _

/-- Over `MvPolynomial (Fin N) R`, evaluating `A.toABP R` at the variables `MvPolynomial.X`
recovers `A.eval (R := R)` identically. -/
theorem eval_toABP_X {R : Type*} [CommSemiring R] {N : ℕ} (A : LayeredVarABP (Fin N)) :
    (A.toABP R).eval (MvPolynomial.X (R := R)) = A.eval (R := R) :=
  eval_toABP A (MvPolynomial.X (R := R))

end ToABP

end LayeredVarABP

end Cslib.BranchingPrograms
