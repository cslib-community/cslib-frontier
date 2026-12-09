/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Static Arbitrary-Alphabet Cell-Probe Model for Polynomial Evaluation

This file defines Yao's static cell-probe model [Yao1981], [Miltersen1999] over arbitrary cell
alphabet size `W : ℕ` (`Fin W`) together with the algebraic evaluation problems (univariate
polynomial evaluation, multivariate Reed–Muller evaluation, rectangular Vandermonde matrices, and
nonlinear low-rank plus adaptive-sparse approximations) used throughout the hypergraph
cell-sampling, strong direct-product, and all-characteristic tradeoff modules in this directory.

Unlike `Cslib.CellProbe.StaticScheme` (`CslibFrontier/Computability/CellProbe/StaticLocalPRG.lean`),
which fixes word alphabets to powers of two `Fin (2 ^ w)` for bit-width accounting, exact field-word
cell-probe tradeoffs over finite fields `F` of arbitrary prime-power order `q = p ^ t` require cell
alphabet `W = Fintype.card F`. `UpperBounds.lean` provides a faithful embedding from read-only
`Cslib.CellProbe.StaticScheme D Q A S w` into `StaticScheme D Q A S (2 ^ w) t`.

## Main definitions

* `Cslib.DataStructure.CellProbe.StaticPolyEval.ProbeTree`: adaptive read-only cell-probe decision
  tree over `S` memory cells of alphabet `Fin W`, with `eval`, `depth`, `probedCells`, and
  compositional combinators `map`, `shift`, `readTupleThen`, and `readTuple`.
* `Cslib.DataStructure.CellProbe.StaticPolyEval.StaticScheme`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.RandStaticScheme`: deterministic and public-coin
  randomized static cell-probe schemes.
* `Cslib.DataStructure.CellProbe.StaticPolyEval.HasInterpThreshold`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.traceCapacity`: unique-interpolation threshold `r`
  of a finite code and hypergraph trace capacity `Φ_𝒬(u)`.
* `Cslib.DataStructure.CellProbe.StaticPolyEval.SolvesBatchExact`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.batchCorrectCount`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.batchAccuracy`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.randBatchAccuracy`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.SolvesPointExact`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.pointCorrectCount`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.pointAccuracy`: exact and distributional batch and
  single-point accuracy notions.
* `Cslib.DataStructure.CellProbe.StaticPolyEval.polyEval`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.rmExponents`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.rmEval`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.vandermondeMatrix`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.matrixNNZ`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.NonlinearRigidityApprox`,
  `Cslib.DataStructure.CellProbe.StaticPolyEval.nonlinearApproxAccuracy`: univariate/multivariate
  polynomial evaluation, rectangular Vandermonde matrices, and nonlinear rigidity approximations.

## References

* [A. C.-C. Yao, *Should Tables Be Sorted?*][Yao1981]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
-/

public section

namespace Cslib.DataStructure.CellProbe.StaticPolyEval

open scoped BigOperators

/-! ### Adaptive cell-probe decision trees over alphabet `Fin W` -/

/-- Adaptive read-only cell-probe decision tree over `S` memory cells of alphabet `Fin W`,
returning `A`. -/
inductive ProbeTree (S W : ℕ) (A : Type*) where
  /-- Return a constant answer without making further probes. -/
  | leaf : A → ProbeTree S W A
  /-- Probe cell `i : Fin S` and branch on its `Fin W` content. -/
  | probe : Fin S → (Fin W → ProbeTree S W A) → ProbeTree S W A

namespace ProbeTree

/-- Evaluate a `ProbeTree` on memory `m : Fin S → Fin W`. -/
@[expose] def eval {S W : ℕ} {A : Type*} : ProbeTree S W A → (Fin S → Fin W) → A
  | .leaf a, _ => a
  | .probe i next, m => (next (m i)).eval m

/-- Worst-case probe depth of a `ProbeTree`. -/
@[expose] def depth {S W : ℕ} {A : Type*} : ProbeTree S W A → ℕ
  | .leaf _ => 0
  | .probe _ next => 1 + Finset.univ.sup (fun v => (next v).depth)

/-- Exact set of memory cells probed during the execution of `ProbeTree` on memory `m`. -/
@[expose] def probedCells {S W : ℕ} {A : Type*} :
    ProbeTree S W A → (Fin S → Fin W) → Finset (Fin S)
  | .leaf _, _ => ∅
  | .probe i next, m => insert i ((next (m i)).probedCells m)

/-- Post-compose the output of a `ProbeTree` with `f : A → B`. -/
@[expose] def map {S W : ℕ} {A B : Type*} (f : A → B) :
    ProbeTree S W A → ProbeTree S W B
  | .leaf a => .leaf (f a)
  | .probe i next => .probe i (fun v => map f (next v))

@[simp]
theorem eval_map {S W : ℕ} {A B : Type*} (f : A → B) :
    ∀ (T : ProbeTree S W A) (m : Fin S → Fin W), (T.map f).eval m = f (T.eval m)
  | .leaf _, _ => rfl
  | .probe i next, m => eval_map f (next (m i)) m

@[simp]
theorem depth_map {S W : ℕ} {A B : Type*} (f : A → B) :
    ∀ (T : ProbeTree S W A), (T.map f).depth = T.depth
  | .leaf _ => rfl
  | .probe _ next => by
    simp only [map, depth]
    congr 1
    refine Finset.sup_congr rfl fun v _ => depth_map f (next v)

/-- Embed a `ProbeTree` on the first `n` cells into `n + r` cells via `Fin.castAdd r`. -/
@[expose] def shift {n r W : ℕ} {A : Type*} :
    ProbeTree n W A → ProbeTree (n + r) W A
  | .leaf a => .leaf a
  | .probe i next => .probe (Fin.castAdd r i) (fun v => shift (next v))

@[simp]
theorem eval_shift {n r W : ℕ} {A : Type*} :
    ∀ (T : ProbeTree n W A) (m : Fin (n + r) → Fin W),
      (T.shift (r := r)).eval m = T.eval (fun j => m (Fin.castAdd r j))
  | .leaf _, _ => rfl
  | .probe i next, m => eval_shift (next (m (Fin.castAdd r i))) m

@[simp]
theorem depth_shift {n r W : ℕ} {A : Type*} :
    ∀ (T : ProbeTree n W A), (T.shift (r := r)).depth = T.depth
  | .leaf _ => rfl
  | .probe _ next => by
    simp only [shift, depth]
    congr 1
    refine Finset.sup_congr rfl fun v _ => depth_shift (next v)

/-- Non-adaptively read a fixed `k`-tuple of cells `cells : Fin k → Fin S`, then execute a
continuation `ProbeTree` depending on the `k` observed cell values. -/
@[expose] def readTupleThen {S W : ℕ} {A : Type*} :
    ∀ {k : ℕ}, (Fin k → Fin S) → ((Fin k → Fin W) → ProbeTree S W A) → ProbeTree S W A
  | 0, _, cont => cont Fin.elim0
  | _ + 1, cells, cont =>
      .probe (cells 0) (fun v =>
        readTupleThen (fun i => cells i.succ) (fun vs => cont (Fin.cons v vs)))

theorem eval_readTupleThen {S W : ℕ} {A : Type*} :
    ∀ {k : ℕ} (cells : Fin k → Fin S) (cont : (Fin k → Fin W) → ProbeTree S W A)
      (m : Fin S → Fin W),
      (readTupleThen cells cont).eval m = (cont (fun i => m (cells i))).eval m
  | 0, cells, cont, m => by
    have hfun : (fun i : Fin 0 => m (cells i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [readTupleThen, hfun]
  | _ + 1, cells, cont, m => by
    simp only [readTupleThen, eval]
    rw [eval_readTupleThen (fun i => cells i.succ) (fun vs => cont (Fin.cons (m (cells 0)) vs)) m]
    congr 2
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
    · intro j
      simp only [Fin.cons_succ]

theorem depth_readTupleThen_le {S W : ℕ} {A : Type*} :
    ∀ {k s : ℕ} (cells : Fin k → Fin S) (cont : (Fin k → Fin W) → ProbeTree S W A),
      (∀ y, (cont y).depth ≤ s) → (readTupleThen cells cont).depth ≤ k + s
  | 0, s, _, cont, h => by
    simpa only [readTupleThen, zero_add] using h Fin.elim0
  | k + 1, s, cells, cont, h => by
    simp only [readTupleThen, depth]
    have hsup : Finset.univ.sup (fun v =>
        (readTupleThen (fun i => cells i.succ)
          (fun vs => cont (Fin.cons v vs))).depth) ≤ k + s :=
      Finset.sup_le fun v _ => depth_readTupleThen_le _ _ fun vs => h (Fin.cons v vs)
    omega

/-- Non-adaptively read a fixed `k`-tuple of cells and apply a decoder `f`. -/
@[expose] def readTuple {S W : ℕ} {A : Type*} {k : ℕ}
    (cells : Fin k → Fin S) (f : (Fin k → Fin W) → A) : ProbeTree S W A :=
  readTupleThen cells (fun y => .leaf (f y))

@[simp]
theorem eval_readTuple {S W : ℕ} {A : Type*} {k : ℕ}
    (cells : Fin k → Fin S) (f : (Fin k → Fin W) → A) (m : Fin S → Fin W) :
    (readTuple cells f).eval m = f (fun i => m (cells i)) := by
  unfold readTuple
  rw [eval_readTupleThen]
  rfl

theorem depth_readTuple_le {S W : ℕ} {A : Type*} {k : ℕ}
    (cells : Fin k → Fin S) (f : (Fin k → Fin W) → A) :
    (readTuple cells f).depth ≤ k := by
  unfold readTuple
  simpa only [add_zero] using
    depth_readTupleThen_le (s := 0) cells (fun y => .leaf (f y)) fun _ => le_rfl

end ProbeTree

/-! ### Static cell-probe schemes and accuracy measures -/

/-- A deterministic adaptive static cell-probe data structure with `S` cells of alphabet `Fin W`,
database type `D`, query type `Q`, answer type `A`, and worst-case probe budget `t`. -/
structure StaticScheme (D Q A : Type*) (S W t : ℕ) where
  /-- Preprocessing map encoding each database into `S` cells of alphabet `Fin W`. -/
  encode : D → (Fin S → Fin W)
  /-- Adaptive cell-probe decision tree answering each query `q : Q`. -/
  query : Q → ProbeTree S W A
  /-- Worst-case probe depth bound `≤ t` for every query. -/
  depth_le : ∀ q, (query q).depth ≤ t

/-- A public-coin randomized static cell-probe scheme indexed by a finite seed space `Ω`. -/
structure RandStaticScheme (Ω D Q A : Type*) (S W t : ℕ) where
  /-- Deterministic static scheme selected by public random seed `ω : Ω`. -/
  inst : Ω → StaticScheme D Q A S W t

/-- A code `C : Finset (α → β)` has unique-interpolation threshold `r` if any two distinct
codewords agree on strictly fewer than `r` coordinates. -/
@[expose] def HasInterpThreshold {α β : Type*} [Fintype α] [DecidableEq β]
    (C : Finset (α → β)) (r : ℕ) : Prop :=
  ∀ f₁ ∈ C, ∀ f₂ ∈ C, f₁ ≠ f₂ → (Finset.univ.filter (fun x => f₁ x = f₂ x)).card < r

/-- The trace capacity `Φ_𝒬(u)` of a query family `𝒬 ⊆ 𝒫(α)`: the maximum number of queries
`A ∈ 𝒬` completely contained in a subset `U ⊆ α` of cardinality at most `u`. -/
@[expose] noncomputable def traceCapacity {α : Type*} [Fintype α] [DecidableEq α]
    (𝒬 : Finset (Finset α)) (u : ℕ) : ℕ :=
  (Finset.univ.filter (fun U : Finset α => U.card ≤ u)).sup
    (fun U => (𝒬.filter (fun A => A ⊆ U)).card)

/-- Exact batch evaluation on a query hypergraph `𝒬 ⊆ 𝒫(α)`. -/
@[expose] def SolvesBatchExact {D α β : Type*} {S W t : ℕ}
    (ds : StaticScheme D (Finset α) (α → β) S W t)
    (evalFn : D → α → β) (𝒬 : Finset (Finset α)) : Prop :=
  ∀ d, ∀ A ∈ 𝒬, ∀ x ∈ A, (ds.query A).eval (ds.encode d) x = evalFn d x

/-- Number of `(d, A) ∈ D × 𝒬` pairs on which `ds` answers the entire batch `A` correctly. -/
@[expose] noncomputable def batchCorrectCount {D α β : Type*} [Fintype D] [DecidableEq β]
    {S W t : ℕ}
    (ds : StaticScheme D (Finset α) (α → β) S W t)
    (evalFn : D → α → β) (𝒬 : Finset (Finset α)) : ℕ :=
  (((Finset.univ : Finset D) ×ˢ 𝒬).filter
    (fun p => ∀ x ∈ p.2, (ds.query p.2).eval (ds.encode p.1) x = evalFn p.1 x)).card

/-- Distributional batch accuracy on uniform `(d, A) ∈ D × 𝒬`. -/
@[expose] noncomputable def batchAccuracy {D α β : Type*} [Fintype D] [DecidableEq β]
    {S W t : ℕ}
    (ds : StaticScheme D (Finset α) (α → β) S W t)
    (evalFn : D → α → β) (𝒬 : Finset (Finset α)) : ℝ :=
  (batchCorrectCount ds evalFn 𝒬 : ℝ) / ((Fintype.card D * 𝒬.card : ℕ) : ℝ)

/-- Public-coin randomized batch accuracy averaged uniformly over `Ω`. -/
@[expose] noncomputable def randBatchAccuracy {Ω D α β : Type*} [Fintype Ω] [Fintype D]
    [DecidableEq β] {S W t : ℕ}
    (rds : RandStaticScheme Ω D (Finset α) (α → β) S W t)
    (evalFn : D → α → β) (𝒬 : Finset (Finset α)) : ℝ :=
  (∑ ω : Ω, batchAccuracy (rds.inst ω) evalFn 𝒬) / (Fintype.card Ω : ℝ)

/-- Exact single-point evaluation of `evalFn : D → α → β`. -/
@[expose] def SolvesPointExact {D α β : Type*} {S W t : ℕ}
    (ds : StaticScheme D α β S W t) (evalFn : D → α → β) : Prop :=
  ∀ d x, (ds.query x).eval (ds.encode d) = evalFn d x

/-- Number of `(d, x) ∈ D × α` pairs answered correctly by a single-point scheme. -/
@[expose] noncomputable def pointCorrectCount {D α β : Type*} [Fintype D] [Fintype α]
    [DecidableEq β] {S W t : ℕ}
    (ds : StaticScheme D α β S W t) (evalFn : D → α → β) : ℕ :=
  ((Finset.univ : Finset (D × α)).filter
    (fun p => (ds.query p.2).eval (ds.encode p.1) = evalFn p.1 p.2)).card

/-- Distributional single-point accuracy on uniform `(d, x) ∈ D × α`. -/
@[expose] noncomputable def pointAccuracy {D α β : Type*} [Fintype D] [Fintype α]
    [DecidableEq β] {S W t : ℕ}
    (ds : StaticScheme D α β S W t) (evalFn : D → α → β) : ℝ :=
  (pointCorrectCount ds evalFn : ℝ) / ((Fintype.card D * Fintype.card α : ℕ) : ℝ)

/-! ### Polynomial evaluation, Reed–Muller codes, and Vandermonde rigidity objects -/

/-- Evaluation of the degree `< n` univariate polynomial with coefficient vector `a : Fin n → F`. -/
@[expose] def polyEval {F : Type*} [CommSemiring F] {n : ℕ} (a : Fin n → F) (x : F) : F :=
  ∑ i : Fin n, a i * x ^ (i : ℕ)

/-- Monomial exponents in `ℓ` variables of total degree at most `d`. -/
@[expose] def rmExponents (ℓ d : ℕ) : Finset (Fin ℓ → ℕ) :=
  (Fintype.piFinset (fun _ : Fin ℓ => Finset.range (d + 1))).filter
    (fun e => (∑ i : Fin ℓ, e i) ≤ d)

/-- Evaluation of a multivariate Reed–Muller polynomial of total degree `≤ d` in `ℓ` variables. -/
@[expose] def rmEval {F : Type*} [CommSemiring F] {ℓ d : ℕ}
    (c : rmExponents ℓ d → F) (x : Fin ℓ → F) : F :=
  ∑ e : rmExponents ℓ d, c e * ∏ i : Fin ℓ, x i ^ (e.val i)

/-- The rectangular Vandermonde matrix `V_{x, i} = x^i` over `F` (distinct from Mathlib's square
`Matrix.vandermonde`). -/
@[expose] def vandermondeMatrix (F : Type*) [CommSemiring F] (n : ℕ) : Matrix F (Fin n) F :=
  Matrix.of (fun x i => x ^ (i : ℕ))

/-- Number of nonzero entries of a finite matrix `B`, defined via canonical `Matrix.diffCount` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity`. -/
noncomputable abbrev matrixNNZ {α β F : Type*} [Zero F] (B : Matrix α β F) : ℕ :=
  Matrix.diffCount B 0

/-- For finite matrices, `matrixNNZ B` counts positions `(x, j)` with `B x j ≠ 0`. -/
theorem matrixNNZ_eq_card_filter {α β F : Type*} [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (B : Matrix α β F) :
    matrixNNZ B = ((Finset.univ : Finset (α × β)).filter (fun p => B p.1 p.2 ≠ 0)).card :=
  Matrix.diffCount_eq_card_filter B 0

/-- When `A = L + B`, the nonzero count of `B` equals `Matrix.diffCount A L`. -/
theorem matrixNNZ_eq_diffCount_of_eq_add {α β F : Type*} [Finite α] [Finite β] [AddGroup F]
    {A L B : Matrix α β F} (h : A = L + B) :
    matrixNNZ B = Matrix.diffCount A L := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [matrixNNZ_eq_card_filter, Matrix.diffCount_eq_card_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Matrix.add_apply, ne_eq, add_eq_left]

/-- An `(r, s)`-nonlinear low-rank plus adaptive-sparse approximation of polynomial evaluation:
`r` arbitrary summary functions `summary : (Fin n → F) → (Fin r → F)` together with an adaptive
`s`-probe decision tree over the `n` input coefficients depending on `x` and the summary vector. -/
structure NonlinearRigidityApprox (F : Type*) [Fintype F] (n r s : ℕ) where
  /-- Arbitrary (possibly nonlinear) summary map computing `r` field words from the input. -/
  summary : (Fin n → F) → (Fin r → F)
  /-- Adaptive `s`-probe decision tree over the `n` input coefficients given `x` and summary `y`. -/
  localTree : F → (Fin r → F) → ProbeTree n (Fintype.card F) F
  /-- Worst-case probe depth bound `≤ s` for every query `x` and summary `y`. -/
  depth_le : ∀ x y, (localTree x y).depth ≤ s

/-- Distributional accuracy of a `NonlinearRigidityApprox` on uniform `(a, x) ∈ F^n × F`. -/
@[expose] noncomputable def nonlinearApproxAccuracy {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] {n r s : ℕ} (approx : NonlinearRigidityApprox F n r s) : ℝ :=
  (((Finset.univ : Finset ((Fin n → F) × F)).filter
      (fun p =>
        (approx.localTree p.2 (approx.summary p.1)).eval
          (fun j => Fintype.equivFin F (p.1 j)) = polyEval p.1 p.2)).card : ℝ) /
    ((Fintype.card (Fin n → F) * Fintype.card F : ℕ) : ℝ)

end Cslib.DataStructure.CellProbe.StaticPolyEval
