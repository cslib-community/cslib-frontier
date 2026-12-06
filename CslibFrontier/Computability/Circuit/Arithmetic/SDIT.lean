/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Algorithms.Matching.Tutte
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Symbolic Determinant Identity Testing (Edmonds' problem, `SDIT ∈ P`)

*Symbolic Determinant Identity Testing* (`SDIT`, [Edmonds][Edmonds1967], [Lovász][Lovasz1979],
[Kabanets and Impagliazzo][KabanetsImpagliazzo2004]) asks whether an `n × n` matrix of homogeneous
linear forms over `ℤ` in formal indeterminates `X₀, X₁, …` is symbolically nonsingular (`det ≠ 0`),
or equivalently (under deterministic complement closure `compl_mem_P`) whether its symbolic
determinant vanishes identically (`SDITSingular`).

An instance `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix` specifies its dimension `dim` in unary
(`encUnary`, matching the input scale `Ω(n)` of an `n × n` matrix and ruling out succinct
exponentially large empty matrices) together with a sparse list of additive linear terms
`coeff • X var` at cell `(row, col)` (`Cslib.Circuits.Arithmetic.SymbolicMatrixTerm`, encoded in
binary via `encSymbolicLinearMatrix`). Multiple terms at the same cell `(row, col)` sum, and terms
with `row ≥ dim` or `col ≥ dim` are ignored by `toMatrix` and `evalMatrix`.

This module establishes:

* Linear degree bound (`SymbolicLinearMatrix.totalDegree_toMatrix_le`) and determinantal
  representation (`SymbolicLinearMatrix.hasDeterminantalRepresentation_det_toMatrix`).
* Equivalence of `SDIT ∈ P` and `SDITSingular ∈ P` (`SDITInP_iff_SDITSingular_mem_P`), and
  point-evaluation characterization over `ℤ` (`mem_SDIT_iff_exists_det_evalMatrix_ne_zero`).
* **Correctness of Tutte's reduction from Perfect Matching to `SDIT`**
  (`SymbolicLinearMatrix.ofTutte_mem_SDIT_iff`): for any finite simple graph `G` on `Fin n`, its
  skew-symmetric symbolic Tutte matrix `ofTutte G` lies in `SDIT` if and only if `G` has a perfect
  matching [Tutte1947], [Lovasz1979]. (This proves the many-one language equivalence; a
  polynomial-time TM certificate for computing `ofTutte` is outside this module's scope.)

## Main definitions

* `Cslib.Circuits.Arithmetic.SymbolicMatrixTerm`,
  `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix`,
  `Cslib.Circuits.Arithmetic.encSymbolicMatrixTerm`,
  `Cslib.Circuits.Arithmetic.encSymbolicLinearMatrix`: encoded symbolic linear matrices over `ℤ`.
* `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.toMatrix`,
  `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.evalMatrix`: formal polynomial matrix and integer
  point evaluation.
* `Cslib.Circuits.Arithmetic.SDIT`, `Cslib.Circuits.Arithmetic.SDITSingular`,
  `Cslib.Circuits.Arithmetic.SDITInP`: Edmonds' problem and the open conjecture `SDIT ∈ P`
  [Edmonds1967], [KabanetsImpagliazzo2004].
* `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.ofTutte`: the symbolic Tutte matrix of a
  `SimpleGraph (Fin n)`.

## Main results

* `Cslib.Circuits.Arithmetic.SDITInP_iff_SDITSingular_mem_P`: `SDIT ∈ P` iff `SDITSingular ∈ P`.
* `Cslib.Circuits.Arithmetic.mem_SDIT_iff_exists_det_evalMatrix_ne_zero`: symbolic nonsingularity
  holds iff some integer point evaluation is nonsingular.
* `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.ofTutte_mem_SDIT_iff`: `ofTutte G ∈ SDIT` iff `G`
  admits a perfect matching.

## References

* [J. Edmonds, *Systems of distinct representatives and linear algebra*][Edmonds1967]
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [L. Lovász, *On determinants, matchings, and random algorithms*][Lovasz1979]
* [W. T. Tutte, *The factorization of linear graphs*][Tutte1947]
-/

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity MvPolynomial Turing.MultiTapeTM

/-- A single additive linear term `coeff • X var` placed at entry `(row, col)` of a symbolic linear
matrix. -/
@[ext]
public structure SymbolicMatrixTerm where
  /-- Zero-based row index. -/
  row : ℕ
  /-- Zero-based column index. -/
  col : ℕ
  /-- Formal variable index `X var`. -/
  var : ℕ
  /-- Integer coefficient. -/
  coeff : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SymbolicMatrixTerm` as a framed tuple `(row, col, var, coeff)`, with
`row`, `col`, `var` in binary (`encNat`) and `coeff` in signed binary (`encIntBin`). -/
enc_structure encSymbolicMatrixTerm : SymbolicMatrixTerm where
  row : encNat,
  col : encNat,
  var : encNat,
  coeff : encIntBin

/-- An encoded `dim × dim` matrix of homogeneous linear forms over `ℤ`. The matrix dimension `dim`
is encoded in unary so input length is at least `dim` (matching dense `dim × dim` matrix input scale
up to polynomial factors). Multiple terms at the same cell sum; terms with `row ≥ dim` or
`col ≥ dim` are ignored. -/
@[ext]
public structure SymbolicLinearMatrix where
  /-- Matrix dimension `n`. -/
  dim : ℕ
  /-- Additive linear terms `coeff • X var` summed at each cell `(row, col)`. -/
  terms : List SymbolicMatrixTerm
  deriving DecidableEq, Repr, Inhabited

/-- Canonical encoding of `SymbolicLinearMatrix` as a framed pair `(dim, terms)`, with `dim` in
unary (`encUnary`) and `terms` as a framed list (`encList encSymbolicMatrixTerm`). -/
enc_structure encSymbolicLinearMatrix : SymbolicLinearMatrix where
  dim : encUnary,
  terms : (encList encSymbolicMatrixTerm)

namespace SymbolicLinearMatrix

/-- Evaluates `A` at integer assignment `α : ℕ → ℤ`, producing a `dim × dim` integer matrix. Terms
at the same `(row, col)` sum; terms with `row ≥ A.dim` or `col ≥ A.dim` are ignored. -/
@[expose] public def evalMatrix (A : SymbolicLinearMatrix) (α : ℕ → ℤ) :
    Matrix (Fin A.dim) (Fin A.dim) ℤ :=
  Matrix.of fun i j =>
    (A.terms.map fun t => if t.row = i.val ∧ t.col = j.val then t.coeff * α t.var else 0).sum

/-- The formal `dim × dim` polynomial matrix over `MvPolynomial ℕ ℤ` represented by `A`. Terms at
the same `(row, col)` sum; terms with `row ≥ A.dim` or `col ≥ A.dim` are ignored. -/
@[expose] public noncomputable def toMatrix (A : SymbolicLinearMatrix) :
    Matrix (Fin A.dim) (Fin A.dim) (MvPolynomial ℕ ℤ) :=
  Matrix.of fun i j =>
    (A.terms.map fun t => if t.row = i.val ∧ t.col = j.val then C t.coeff * X t.var else 0).sum

private theorem totalDegree_listSum_le {σ R : Type*} [CommSemiring R] {k : ℕ}
    (l : List (MvPolynomial σ R)) (hl : ∀ p ∈ l, p.totalDegree ≤ k) :
    l.sum.totalDegree ≤ k := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact totalDegree_add_le (hl p List.mem_cons_self)
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- Every entry of `A.toMatrix` is a linear form (total degree at most `1`). -/
public theorem totalDegree_toMatrix_le (A : SymbolicLinearMatrix) (i j : Fin A.dim) :
    (A.toMatrix i j).totalDegree ≤ 1 := by
  refine totalDegree_listSum_le _ fun p hp => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hp
  split_ifs
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_X_le _)
  · simp

/-- `A.toMatrix.det` has a determinantal representation of size `A.dim`. -/
public theorem hasDeterminantalRepresentation_det_toMatrix (A : SymbolicLinearMatrix) :
    HasDeterminantalRepresentation A.toMatrix.det A.dim :=
  ⟨A.toMatrix, A.totalDegree_toMatrix_le, rfl⟩

/-- Pointwise evaluation of `A.toMatrix` at `α` equals `A.evalMatrix α`. -/
public theorem map_eval_toMatrix (A : SymbolicLinearMatrix) (α : ℕ → ℤ) :
    A.toMatrix.map (MvPolynomial.eval α) = A.evalMatrix α := by
  ext i j
  simp only [Matrix.map_apply, toMatrix, evalMatrix, Matrix.of_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs <;> simp

/-- The determinant of `A.evalMatrix α` equals the evaluation of `A.toMatrix.det` at `α`. -/
public theorem det_evalMatrix (A : SymbolicLinearMatrix) (α : ℕ → ℤ) :
    (A.evalMatrix α).det = MvPolynomial.eval α A.toMatrix.det := by
  rw [← A.map_eval_toMatrix α, RingHom.map_det, RingHom.mapMatrix_apply]

end SymbolicLinearMatrix

/-- **Symbolic Determinant Nonsingularity (`SDIT`, Edmonds' problem)** [Edmonds1967], [Lovasz1979]:
symbolic linear matrices over `ℤ` whose formal determinant is not identically zero. -/
@[expose] public def SDIT : Set SymbolicLinearMatrix :=
  {A | A.toMatrix.det ≠ 0}

/-- **Symbolic Determinant Vanishing (`SDITSingular`)**: symbolic linear matrices over `ℤ` whose
formal determinant is identically zero (`SDITᶜ`). -/
@[expose] public def SDITSingular : Set SymbolicLinearMatrix :=
  {A | A.toMatrix.det = 0}

/-- `SDITSingular` is the exact set complement of `SDIT`. -/
@[simp] public theorem compl_SDIT : SDITᶜ = SDITSingular := by
  ext A
  simp [SDIT, SDITSingular]

/-- **Deterministic Symbolic Determinant Identity Testing (`SDIT ∈ P`)**, as a hypothesis
[Edmonds1967], [KabanetsImpagliazzo2004]: `SDIT` is decidable in deterministic polynomial time. -/
@[expose] public def SDITInP : Prop :=
  SDIT ∈ Complexity.P encSymbolicLinearMatrix

/-- By closure of `P` under complement, `SDIT ∈ P` is equivalent to `SDITSingular ∈ P`. -/
public theorem SDITInP_iff_SDITSingular_mem_P :
    SDITInP ↔ SDITSingular ∈ Complexity.P encSymbolicLinearMatrix := by
  unfold SDITInP
  rw [← compl_SDIT]
  exact ⟨compl_mem_P, fun h => by simpa only [compl_compl] using compl_mem_P h⟩

/-- Over the infinite integral domain `ℤ`, `A ∈ SDIT` holds iff `A.evalMatrix α` is nonsingular at
some integer assignment `α : ℕ → ℤ`. -/
public theorem mem_SDIT_iff_exists_det_evalMatrix_ne_zero (A : SymbolicLinearMatrix) :
    A ∈ SDIT ↔ ∃ α : ℕ → ℤ, (A.evalMatrix α).det ≠ 0 := by
  simp only [SDIT, Set.mem_ofPred_eq, SymbolicLinearMatrix.det_evalMatrix]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun α => by simpa using hall α)
  · rintro ⟨α, hα⟩ h0
    exact hα (by simp [h0])

namespace SymbolicLinearMatrix

/-- The skew-symmetric **symbolic Tutte matrix** of a simple graph `G` on `Fin n` [Tutte1947],
[Lovasz1979]: for each directed adjacency `(u, v)`, variable `n * min u v + max u v` enters with
sign `+1` when `u < v` and `-1` when `v < u`. -/
@[expose] public def ofTutte {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SymbolicLinearMatrix where
  dim := n
  terms :=
    (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v =>
        { row := u.val
          col := v.val
          var := n * min u.val v.val + max u.val v.val
          coeff := if G.Adj u v then (if u < v then 1 else -1) else 0 }

private def pairCode (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v => n * min u.val v.val + max u.val v.val,
    fun u v => by simp [min_comm, max_comm]⟩

private theorem pairCode_injective (n : ℕ) : Function.Injective (pairCode n) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have hn : 0 < n := u₁.pos
  have hmax₁ : max u₁.val v₁.val < n := max_lt u₁.isLt v₁.isLt
  have hmax₂ : max u₂.val v₂.val < n := max_lt u₂.isLt v₂.isLt
  simp only [pairCode, Sym2.lift_mk] at h
  have hmin : min u₁.val v₁.val = min u₂.val v₂.val := by
    have hdiv := congrArg (· / n) h
    simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt hmax₁, Nat.div_eq_of_lt hmax₂] using hdiv
  have hmax : max u₁.val v₁.val = max u₂.val v₂.val := by
    have hmod := congrArg (· % n) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hmax₁, Nat.mod_eq_of_lt hmax₂] using hmod
  have hpair (u v : Fin n) :
      s(u, v) = s((⟨min u.val v.val, min_lt_iff.2 (.inl u.isLt)⟩ : Fin n),
        ⟨max u.val v.val, max_lt u.isLt v.isLt⟩) := by
    rcases le_total u.val v.val with huv | huv
    · simp [min_eq_left huv, max_eq_right huv]
    · rw [Sym2.eq_swap]
      simp [min_eq_right huv, max_eq_left huv]
  rw [hpair u₁ v₁, hpair u₂ v₂]
  simp [hmin, hmax]

private theorem evalMatrix_ofTutte_eq_tutteEval {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (α : ℕ → ℤ) :
    (ofTutte G).evalMatrix α = Cslib.Algorithms.Matching.tutteEval G (α ∘ pairCode n) := by
  refine Matrix.ext fun i j => ?_
  dsimp only [ofTutte] at i j ⊢
  simp only [evalMatrix, Matrix.of_apply, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_apply, ← Fin.sum_univ_def, Fin.val_inj,
    Cslib.Algorithms.Matching.tutteEval_apply, pairCode, Sym2.lift_mk]
  rw [Finset.sum_eq_single i
    (fun u _ hu => Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hu h.1)
    (fun hi => (hi (Finset.mem_univ i)).elim)]
  rw [Finset.sum_eq_single j
    (fun _ _ hv => ite_eq_right fun h => hv h.2)
    (fun hj => (hj (Finset.mem_univ j)).elim)]
  simp only [and_self, ↓reduceIte]
  split_ifs <;> ring

/-- **Correctness of Tutte's symbolic determinant reduction to `SDIT`** [Tutte1947], [Lovasz1979]:
for every simple graph `G` on `Fin n`, `ofTutte G ∈ SDIT` iff `G` has a perfect matching (many-one
language equivalence; no polynomial-time TM certificate for `ofTutte` is claimed here). -/
public theorem ofTutte_mem_SDIT_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ofTutte G ∈ SDIT ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
  constructor
  · rintro ⟨α, hne⟩
    rw [evalMatrix_ofTutte_eq_tutteEval] at hne
    exact Cslib.Algorithms.Matching.exists_isPerfectMatching_of_det_tutteEval_ne_zero G hne
  · rintro ⟨M, hM⟩
    obtain ⟨r, hr⟩ : ∃ r : Sym2 (Fin n) → ℤ, (Cslib.Algorithms.Matching.tutteEval G r).det ≠ 0 := by
      have hdet := Cslib.Algorithms.Matching.det_tutteMatrix_ne_zero (R := ℤ) G hM
      by_contra hall
      push Not at hall
      exact hdet (MvPolynomial.funext fun r => by
        simpa [← Cslib.Algorithms.Matching.det_tutteEval] using hall r)
    refine ⟨Function.extend (pairCode n) r 0, ?_⟩
    rw [evalMatrix_ofTutte_eq_tutteEval]
    have hcomp : Function.extend (pairCode n) r 0 ∘ pairCode n = r :=
      funext fun e => (pairCode_injective n).extend_apply r 0 e
    rwa [hcomp]

end SymbolicLinearMatrix

end Cslib.Circuits.Arithmetic
