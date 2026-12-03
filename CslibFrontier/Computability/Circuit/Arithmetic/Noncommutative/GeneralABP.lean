/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import CslibFrontier.Computability.BranchingProgram.Labelled
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.ABP
import CslibFrontier.Computability.Automata.Weighted.Hankel
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan

/-!
# Nisan's lower bounds for general non-commutative ABPs

A *general non-commutative ABP* is a directed acyclic graph with a source and a sink whose edges
are labelled by affine forms in the variables `X`; it computes the sum, over the paths from the
source to the sink, of the products of the labels in path order. Here it is a labelled branching
program `LabelledBP (NoncommAffineForm K X) s` whose labels are weighted by
`NoncommAffineForm.value` in the free algebra: its `s` vertices are listed in topological order,
the sink first and the source last, and parallel edges are allowed. Its *size* is the number `s`
of vertices, not the number of edges.

Reading a letter acts linearly on the coefficients of the polynomials computed from the vertices:
for an edge label `c + ∑ x, a x • x`, the coefficient of `x w` in `label * q` is
`c · coeff (x w) q + a x · coeff w q`, and the vertices are in topological order, so a matrix on
the vertices maps the vector of coefficients of `w` to the vector of coefficients of `x w`. Hence
the coefficients of the value are the series of a linear representation with the vertices as
states (`LabelledBP.exists_rep`). Every Nisan matrix `M_{k,m}(p)` is a submatrix of the Hankel
matrix of that series, whose rank is at most the number of states. If `p` is homogeneous of degree
`d`, all its rows lie in the image of one linear map from `K^Q`, where `Q` is the state type, so the
sum of the ranks over `k ≤ d` is at most `|Q|` (`sum_rank_nisanMatrix_le_finrank`). With Nisan's
construction of a homogeneous layered ABP of size `∑_{k ≤ d} rank M_k(f)`, which is a general ABP
with the same number of vertices, this gives the exact size.

## Main definitions

* `Cslib.Circuits.Arithmetic.NoncommAffineForm`, `NoncommAffineForm.value`: affine forms and their
  values in the free algebra.

## Main results

* `Cslib.Circuits.Arithmetic.rank_nisanMatrix_le_card`: a linear representation of the
  coefficients of `p` with state type `Q` gives `rank M_{k,m}(p) ≤ |Q|`.
* `Cslib.Circuits.Arithmetic.sum_rank_nisanMatrix_le_card`: for homogeneous `p` of degree `d`,
  `∑_{k ≤ d} rank M_k(p) ≤ |Q|`.
* `Cslib.BranchingPrograms.LabelledBP.exists_rep`: a general ABP with `s` vertices gives a linear
  representation with `s` states, the constant term included.
* `Cslib.BranchingPrograms.LabelledBP.rank_nisanMatrix_value_le`: every Nisan matrix of the
  polynomial computed by a general ABP with `s` vertices has rank at most `s`.
* `Cslib.BranchingPrograms.LabelledBP.exists_noncommABP_size_le`: if that polynomial is nonzero and
  homogeneous of degree `d ≥ 1`, some homogeneous layered ABP of size at most `s` computes it.
* `Cslib.Circuits.Arithmetic.NoncommABP.exists_labelledBP_value_eq`: a homogeneous layered ABP is a
  general ABP with the same number of vertices.
* `Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_value_eq`: Nisan's theorem for general ABPs.

**Scope.** The bounds of this file are on the finite blocks `M_{k,m}(p)` and, for homogeneous `p`,
on the sum of the blocks with `k + m = d`. For a polynomial that is not homogeneous the bound on a
single block can be smaller than the rank of the whole Hankel matrix, which
`Cslib.Automata.Weighted.Rep.cRank_hankel_le` bounds by the number of states. The other half of
Fliess's theorem, a representation with as many states as that rank, is not stated. The exact size
excludes `f = 0` and degree `0`, where the sum of the ranks need not be the least size: it is `0`
for `f = 0`, although every program has a vertex, and `1` for a nonzero constant, although the
one-vertex program computes only `1`.

**Differences from the sources.** [Nisan1991NonCommutative] works over the reals; the exact size
here holds over every field, and the bounds on a single block over every commutative ring with the
strong rank condition. The second stage of the proof sketch of its Lemma 1 (1) makes a general ABP
homogeneous with a size increase of at most a factor `d`; there is no increase here.
[FournierMalodSzustermanTavenas2019], Appendix A, first removes the constant edges and then uses
Fliess's theorem; here the matrices of the representation are read off the program directly.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative], §2
  (Definition 1 and Lemma 1, whose proof passes through non-homogeneous ABPs with edges labelled by
  constants or variables) and §3 (Theorem 1).
* [H. Fournier, G. Malod, M. Szusterman and S. Tavenas, *Nonnegative rank measures and monotone
  algebraic branching programs*][FournierMalodSzustermanTavenas2019], Theorem 1 and the remark in
  the introduction that a minimal general ABP for a homogeneous polynomial can be taken
  homogeneous (proof sketch in Appendix A).
* [N. Fijalkow, G. Lagarde and P. Ohlmann, *Tight bounds using Hankel matrix for arithmetic
  circuits with unique parse trees*][FijalkowLagardeOhlmann2018], §2: Fliess's theorem
  (Theorem 7) and Nisan's theorem from it.
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Cslib.Automata.Weighted Cslib.BranchingPrograms Matrix

variable {K X : Type*}

/-- An affine form `c + ∑ x, a x • x` in the variables `X`: the label of an edge of a general
non-commutative ABP. -/
structure NoncommAffineForm (K X : Type*) where
  /-- The constant term `c`. -/
  const : K
  /-- The coefficient `a x` of each variable `x`. -/
  linear : X → K

/-- The affine form as a non-commutative polynomial. -/
@[expose] noncomputable def NoncommAffineForm.value [CommSemiring K] [Fintype X]
    (l : NoncommAffineForm K X) : FreeAlgebra K X :=
  algebraMap K (FreeAlgebra K X) l.const + ∑ x, l.linear x • ι K x

/-- The coefficient of a word beginning with `x` in an affine form times `q`. -/
private theorem coeff_of_mul_value_mul [CommSemiring K] [Fintype X] (l : NoncommAffineForm K X)
    (q : FreeAlgebra K X) (x : X) (w : FreeMonoid X) :
    coeff (FreeMonoid.of x * w) (l.value * q) =
      l.const * coeff (FreeMonoid.of x * w) q + l.linear x * coeff w q := by
  have h (y : X) : coeff (FreeMonoid.of x * w) (ι K y * q) =
      coeff (FreeMonoid.of x) (ι K y) * coeff w q :=
    coeff_mul_mul_of_isHomogeneous q _ _ (isHomogeneous_ι y)
  rw [NoncommAffineForm.value, add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul,
    smul_eq_mul, map_sum, Finset.sum_eq_single x]
  · rw [smul_mul_assoc, map_smul, h, coeff_ι, Finsupp.single_eq_same, one_mul, smul_eq_mul]
  · intro y _ hy
    rw [smul_mul_assoc, map_smul, h, coeff_ι,
      Finsupp.single_eq_of_ne fun e => hy (FreeMonoid.of_injective e).symm, zero_mul, smul_zero]
  · simp

/-- A linear representation of the coefficients of `p` with state type `Q` factors every Nisan
matrix of `p` through `Q`, so `rank M_{k,m}(p) ≤ |Q|` ([FijalkowLagardeOhlmann2018], the lower
bound of Theorem 7, on a finite block of the Hankel matrix). -/
theorem rank_nisanMatrix_le_card [CommRing K] [StrongRankCondition K] {Q : Type*} [Fintype Q]
    {r : Rep K X Q} {p : FreeAlgebra K X}
    (h : r.series = fun o => coeff (FreeMonoid.ofList o) p) (k m : ℕ) :
    (nisanMatrix k m p).rank ≤ Fintype.card Q := by
  have hM : nisanMatrix k m p =
      (Matrix.of fun u v : List X => r.series (u ++ v)).submatrix
        (List.ofFn : (Fin k → X) → List X) (List.ofFn : (Fin m → X) → List X) := by
    ext u v
    rw [nisanMatrix_apply, submatrix_apply, of_apply, h]
    rfl
  rw [hM, ← Matrix.cRank_toNat_eq_rank, ← Cardinal.toNat_natCast (Fintype.card Q)]
  exact Cardinal.toNat_le_toNat ((Matrix.cRank_submatrix_le _ _ _).trans r.cRank_hankel_le)
    Cardinal.natCast_lt_aleph0

/-- For `p` homogeneous of degree `d`, a linear representation of the coefficients of `p` with state
type `Q` gives `∑_{k ≤ d} rank M_k(p) ≤ |Q|` ([FijalkowLagardeOhlmann2018], §2, Nisan's theorem
from Theorem 7). -/
theorem sum_rank_nisanMatrix_le_card [Field K] [Finite X] {Q : Type*} [Fintype Q] {r : Rep K X Q}
    {p : FreeAlgebra K X} (h : r.series = fun o => coeff (FreeMonoid.ofList o) p) {d : ℕ}
    (hp : p.IsHomogeneous d) :
    ∑ k ∈ Finset.range (d + 1), (nisanMatrix k (d - k) p).rank ≤ Fintype.card Q := by
  classical
  -- the rows of `p` are the images of row vectors under the column vectors of the representation
  let φ : (Q → K) →ₗ[K] (FreeMonoid X → K) :=
    (Matrix.of fun (v : FreeMonoid X) q => r.tail v.toList q).mulVecLin
  refine (sum_rank_nisanMatrix_le_finrank hp (LinearMap.range φ) fun u => ?_).trans
    ((LinearMap.finrank_range_le φ).trans_eq (Module.finrank_fintype_fun_eq_card K))
  refine ⟨r.lam ᵥ* (u.toList.map r.mu).prod, funext fun v => ?_⟩
  have := congrFun h (u.toList ++ v.toList)
  rw [Rep.series, Rep.tail_append, dotProduct_mulVec, dotProduct_comm] at this
  rw [nisanRow_apply]
  exact this

/-- A homogeneous layered ABP is a general ABP with the same number of vertices: an edge keeps its
linear form, as an affine form with constant term `0`. -/
theorem NoncommABP.exists_labelledBP_value_eq [CommSemiring K] [Fintype X] {d : ℕ}
    (A : NoncommABP K X d) :
    ∃ P : LabelledBP (NoncommAffineForm K X) A.size,
      P.value NoncommAffineForm.value = A.polynomial := by
  -- the layers `k, …, d`, listed from layer `d` on, so that layer `k` is the last block of vertices
  have key : ∀ m k, k + m = d → ∃ (n : ℕ) (P : LabelledBP (NoncommAffineForm K X) n)
      (ν : Fin (A.width k) → Fin n), n = ∑ j ∈ Finset.range (m + 1), A.width (k + j) ∧
        (∀ i, (ν i : ℕ) + A.width k = n + i) ∧
          ∀ i, P.sums NoncommAffineForm.value (ν i) = A.suf k m i := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have h1 : A.width k = 1 := by rw [show k = d by omega, A.width_deg]
      refine ⟨1, .target, fun _ => 0, by simp [h1], fun i => ?_, fun i => by
        rw [LabelledBP.sums_target, A.suf_zero]⟩
      have := i.isLt
      simp only [Fin.val_zero]
      omega
    | succ m ih =>
      intro k hk
      obtain ⟨n, P, ν, hn, hν, hP⟩ := ih (k + 1) (by omega)
      refine ⟨n + A.width k, P.addLayer fun i => List.ofFn fun j =>
        (⟨0, fun x => A.weight k x i j⟩, ν j), Fin.natAdd n, ?_, fun i => ?_, fun i => ?_⟩
      · rw [Finset.sum_range_succ', hn]
        simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
      · simp only [Fin.val_natAdd]
        omega
      · rw [LabelledBP.sums_addLayer_natAdd, A.suf_succ, List.map_ofFn, List.sum_ofFn]
        exact Finset.sum_congr rfl fun j _ => by
          simp [hP, NoncommAffineForm.value, NoncommABP.edge]
  obtain ⟨n, P, ν, hn, hν, hP⟩ := key d 0 (Nat.zero_add d)
  have hsource : (P.source : ℕ) + 1 = n := by cases P <;> rfl
  obtain rfl : n = A.size := hn.trans (Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add])
  refine ⟨P, ?_⟩
  have h0 := A.width_zero
  let i₀ : Fin (A.width 0) := ⟨0, by omega⟩
  have hν₀ : ν i₀ = P.source := Fin.ext (by have := hν i₀; simp only [i₀] at this ⊢; omega)
  rw [A.polynomial_eq_sum_pre_mul_suf 0 d (Nat.zero_add d),
    Fintype.sum_eq_single i₀ fun i hi => absurd (Fin.ext (by simp only [i₀]; omega)) hi,
    A.pre_zero, one_mul, ← hP, hν₀]
  rfl

end Cslib.Circuits.Arithmetic

namespace Cslib.BranchingPrograms.LabelledBP

open FreeAlgebra Cslib.Automata.Weighted Cslib.Circuits.Arithmetic Matrix

variable {K X : Type*} [Fintype X] {s : ℕ}

/-- Prefixing a letter acts linearly on the coefficients of the polynomials computed from the
vertices. -/
private theorem exists_letterMatrix [CommSemiring K] (P : LabelledBP (NoncommAffineForm K X) s) :
    ∃ mu : X → Matrix (Fin s) (Fin s) K, ∀ x w,
      mu x *ᵥ (fun v => coeff w (P.sums NoncommAffineForm.value v)) =
        fun v => coeff (FreeMonoid.of x * w) (P.sums NoncommAffineForm.value v) := by
  induction P with
  | target =>
    refine ⟨fun _ => 0, fun x w => funext fun v => ?_⟩
    rw [zero_mulVec, sums_target, coeff_one, Finsupp.single_eq_of_ne fun h => by
      simpa using congrArg (fun u => u.toList.length) h]
    rfl
  | @node n P edges ih =>
    obtain ⟨mu, h⟩ := ih
    -- the rows on the old vertices: an old vertex keeps its row, and the row of the new vertex
    -- combines those of the heads of its edges; no row uses the new vertex
    let rows (x : X) : Fin (n + 1) → Fin n → K :=
      Fin.lastCases (motive := fun _ => Fin n → K)
        (∑ i : Fin edges.length, (edges[i.val].1.const • mu x edges[i.val].2 +
          edges[i.val].1.linear x • Pi.single edges[i.val].2 1))
        fun v => mu x v
    refine ⟨fun x => Matrix.of fun v => Fin.snoc (rows x v) 0, fun x w => funext ?_⟩
    have happly (r : Fin n → K) : (Fin.snoc r 0 : Fin (n + 1) → K) ⬝ᵥ
          (fun v => coeff w ((P.node edges).sums NoncommAffineForm.value v)) =
        r ⬝ᵥ fun v => coeff w (P.sums NoncommAffineForm.value v) := by
      simp [dotProduct, Fin.sum_univ_castSucc]
    refine fun v => (happly (rows x v)).trans ?_
    induction v using Fin.lastCases with
    | cast v =>
      simp only [rows, Fin.lastCases_castSucc, sums_node_castSucc]
      exact congrFun (h x w) v
    | last =>
      simp only [rows, Fin.lastCases_last, sums_node_last, sum_dotProduct]
      rw [← Fin.sum_univ_fun_getElem, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
        coeff_of_mul_value_mul, ← congrFun (h x w) edges[i.val].2, smul_eq_mul, smul_eq_mul]
      rfl

/-- A general non-commutative ABP with `s` vertices gives a linear representation of the
coefficients of the polynomial it computes, constant term included, with the vertices as states. -/
theorem exists_rep [CommRing K] (P : LabelledBP (NoncommAffineForm K X) s) :
    ∃ r : Rep K X (Fin s),
      r.series = fun o => coeff (FreeMonoid.ofList o) (P.value NoncommAffineForm.value) := by
  obtain ⟨mu, h⟩ := exists_letterMatrix P
  let r : Rep K X (Fin s) :=
    ⟨Pi.single P.source 1, mu, fun v => coeff 1 (P.sums NoncommAffineForm.value v)⟩
  have htail (o : List X) :
      r.tail o = fun v => coeff (FreeMonoid.ofList o) (P.sums NoncommAffineForm.value v) := by
    induction o with
    | nil => rfl
    | cons x o ih =>
      rw [Rep.tail, ih, FreeMonoid.ofList_cons]
      exact h x (FreeMonoid.ofList o)
  refine ⟨r, funext fun o => ?_⟩
  rw [Rep.series, htail]
  exact (single_dotProduct ..).trans (one_mul _)

/-- Every Nisan matrix of the polynomial computed by a general non-commutative ABP with `s`
vertices has rank at most `s`. -/
theorem rank_nisanMatrix_value_le [CommRing K] [StrongRankCondition K]
    (P : LabelledBP (NoncommAffineForm K X) s) (k m : ℕ) :
    (nisanMatrix k m (P.value NoncommAffineForm.value)).rank ≤ s := by
  obtain ⟨r, h⟩ := P.exists_rep
  exact (rank_nisanMatrix_le_card h k m).trans_eq (Fintype.card_fin s)

/-- **Homogenization without blow-up** ([FournierMalodSzustermanTavenas2019], the remark in the
introduction and Appendix A). If a general non-commutative ABP with `s` vertices computes a nonzero
homogeneous polynomial of degree `d ≥ 1`, then so does a homogeneous layered ABP of size at most
`s`. -/
theorem exists_noncommABP_size_le [Field K] (P : LabelledBP (NoncommAffineForm K X) s) {d : ℕ}
    (hd : (P.value NoncommAffineForm.value).IsHomogeneous d)
    (h0 : P.value NoncommAffineForm.value ≠ 0) (hd0 : d ≠ 0) :
    ∃ A : NoncommABP K X d, A.polynomial = P.value NoncommAffineForm.value ∧ A.size ≤ s := by
  obtain ⟨r, h⟩ := P.exists_rep
  obtain ⟨A, hA, hs⟩ := (NoncommABP.isLeast_size hd h0 hd0).1
  exact ⟨A, hA, hs.trans_le ((sum_rank_nisanMatrix_le_card h hd).trans_eq (Fintype.card_fin s))⟩

/-- **Nisan's theorem for general ABPs** ([Nisan1991NonCommutative], Theorem 1;
[FournierMalodSzustermanTavenas2019], Theorem 1 and the remark on general ABPs). The least number of
vertices of a general non-commutative ABP computing a nonzero homogeneous `f` of degree `d ≥ 1` is
`∑_{k ≤ d} rank M_k(f)`. -/
theorem isLeast_nodes_value_eq [Field K] {f : FreeAlgebra K X} {d : ℕ} (hd : f.IsHomogeneous d)
    (h0 : f ≠ 0) (hd0 : d ≠ 0) :
    IsLeast {s | ∃ P : LabelledBP (NoncommAffineForm K X) s, P.value NoncommAffineForm.value = f}
      (∑ k ∈ Finset.range (d + 1), (nisanMatrix k (d - k) f).rank) := by
  constructor
  · obtain ⟨A, hA, hs⟩ := (NoncommABP.isLeast_size hd h0 hd0).1
    obtain ⟨P, hP⟩ := A.exists_labelledBP_value_eq
    rw [← hs]
    exact ⟨P, hP.trans hA⟩
  · rintro s ⟨P, rfl⟩
    obtain ⟨r, h⟩ := P.exists_rep
    exact (sum_rank_nisanMatrix_le_card h hd).trans_eq (Fintype.card_fin s)

end Cslib.BranchingPrograms.LabelledBP
