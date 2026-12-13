/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NoncommABP
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ROABPGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Certified quasipolynomial-time matrix hitting-set generator for non-commutative ABPs

This module gives a computable, native multi-tape quasipolynomial-time matrix hitting-set generator
`genNoncommABPHittingSet n d W` producing tuples of `n` matrices of size `(d + 1) × (d + 1)` over
`ℕ` (casting into any field `F` via `tupleToMatrices F n d`) that hit every nonzero polynomial
computed by a homogeneous layered non-commutative algebraic branching program (`NoncommABP`) of
degree `d` and width at most `W` over any field of characteristic zero.

## Construction

1. **Computable superdiagonal lift (`genSuperdiagTuple`):** given a `d`-coordinate point
   `pt : List ℕ`, forms the `n`-tuple of `(d + 1) × (d + 1)` integer matrices whose `x`-th matrix
   has entry `(pt.getD i 0) ^ x` at `(i, i + 1)` and `0` elsewhere. Casting entries into any
   `[Field F]` recovers `superdiagPoint (pointToVec F d pt)` exactly
   (`tupleToMatrices_genSuperdiagTuple`).
2. **Hitting-set transfer (`genNoncommABPHittingSet`):** maps `genSuperdiagTuple n d` over the
   certified ROABP hitting-set generator `genROABPHittingSet d W (n - 1)` from
   `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABPGenerator.lean`. Over any
   `[Field F]`, this reproduces `noncommABPHittingSet F n d W` verbatim
   (`toFinset_map_genNoncommABPHittingSet`); over `[Field F] [CharZero F]`, transferring
   `exists_mem_noncommABPHittingSet_lift_ne_zero` yields
   `exists_mem_genNoncommABPHittingSet_lift_ne_zero`.
3. **Native multi-tape quasipolynomial runtime (`exists_computableInO_genNoncommABPHittingSet`):**
   certifies that mapping `genSuperdiagTuple n d` over a binary-encoded point list runs in
   polynomial time (`ComputableInPolyTime`) on unary `(n, d)` and `encNatPointList` (since each
   coordinate is raised to unary exponent `x < n`), then composes this polynomial-time post-pass
   with `exists_computableInO_genROABPHittingSet` at `(d, W, n - 1)`. Because raising a
   quasipolynomial bound `(n + d + W + 2) ^ (C₁ * (Nat.clog 2 d + 1))` to any constant polynomial
   degree `D` remains `(n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))`, the composed generator runs in
   native multi-tape `ComputableInO` time, workspace, and encoded output length
   `(n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))` (and hence
   `(n * d * W + 2) ^ (2 * C * (Nat.clog 2 d + 1))` for `1 ≤ n, d, W` via
   `additive_quasipoly_le_mul`).

## Comparison with Forbes–Shpilka Corollary 4.7

* **Transfer vs. underlying ROABP generator:** The matrix superdiagonal reduction follows
  [ForbesShpilka2013], §4 (Construction 4.1, Lemmas 4.2–4.5, Theorem 4.6). Corollary 4.7 of
  [ForbesShpilka2013] instantiates Theorem 4.6 with Forbes–Shpilka's own known-order ROABP
  hitting-set generator, whereas `genNoncommABPHittingSet` instantiates Theorem 4.6 with the
  library's AGKS unknown-order ROABP generator `genROABPHittingSet`
  ([AgrawalGurjarKorwarSaxena2015], Theorem 1).
* **Asymptotic order:** Both constructions yield explicit matrix hitting sets of quasipolynomial
  size and native multi-tape generation time `poly(n, d, W)^{O(⌈lg d⌉ + 1)}` (here
  `(n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))`, with a larger constant `C` in the exponent from the
  AGKS prime threshold `2 d² W⁸ + n` and binary bit-length padding).
* **Field and homogeneity assumptions:** [ForbesShpilka2013] works over any sufficiently large
  field (characteristic zero or sufficiently large positive characteristic) and reduces general ABPs
  to homogeneous layered ABPs; this module inherits `[CharZero F]` and homogeneous layered
  `NoncommABP F (Fin n) d` from
  `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/NoncommABP.lean` and
  `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABP.lean`.

## Main definitions

* `Cslib.Circuits.Arithmetic.encNoncommABPParams`,
  `Cslib.Circuits.Arithmetic.encNatMatrixTupleList`: documented unary parameter-triple and binary
  matrix-tuple-list encodings.
* `Cslib.Circuits.Arithmetic.genSuperdiagTuple`: computable integer version of `superdiagPoint`.
* `Cslib.Circuits.Arithmetic.genNoncommABPHittingSet`: computable quasipolynomial matrix
  hitting-set generator for non-commutative ABPs.
* `Cslib.Circuits.Arithmetic.tupleToMatrices`: casts a generated `List (List (List ℕ))` tuple into
  `Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F`.

## Main results

* `Cslib.Circuits.Arithmetic.length_genNoncommABPHittingSet_le`: explicit quasipolynomial bound on
  the number of emitted matrix tuples.
* `Cslib.Circuits.Arithmetic.toFinset_map_genNoncommABPHittingSet`: exact equality with
  `noncommABPHittingSet F n d W` over any field `F`.
* `Cslib.Circuits.Arithmetic.exists_mem_genNoncommABPHittingSet_lift_ne_zero`: hitting-set
  correctness for nonzero homogeneous layered `NoncommABP F (Fin n) d` over any
  `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.exists_computableInO_genNoncommABPHittingSet`: native multi-tape
  quasipolynomial time, workspace, and encoded-output bounds on unary `(n, d, W)`.

## References

* [M. A. Forbes, A. Shpilka, *Quasipolynomial-time identity testing of non-commutative and
  read-once oblivious algebraic branching programs*][ForbesShpilka2013] (arXiv:1209.2408v2), §4,
  Construction 4.1, Lemmas 4.2–4.5, Theorem 4.6 (pp. 22–24), and Corollary 4.7 (p. 25)
  (locator not re-verified against primary PDF)
* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015], arXiv:1406.7535v1, Theorem 1 (p. 2)
  (locator not re-verified against primary PDF)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-! ### Encodings and computable matrix generator definitions -/

/-- Unary encoding of a non-commutative ABP parameter triple `(n, d, W)`. -/
abbrev encNoncommABPParams : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- Binary encoding of a list of `n`-tuples of `(d + 1) × (d + 1)` matrices over `ℕ`. -/
abbrev encNatMatrixTupleList : List (List (List (List ℕ))) ↪ List Bool :=
  encList (encList (encList (encList encNat)))

/-- Computable `(d + 1) × (d + 1)` integer superdiagonal matrix for variable index `x` and
coordinate list `pt`: entry `(pt.getD i 0) ^ x` at `(i, i + 1)` and `0` elsewhere. -/
private def genSuperdiagMatrix (d : ℕ) (pt : List ℕ) (x : ℕ) : List (List ℕ) :=
  (List.range (d + 1)).map fun i =>
    (List.range (d + 1)).map fun j =>
      if j = i + 1 then (pt.getD i 0) ^ x else 0

/-- Computable `n`-tuple of `(d + 1) × (d + 1)` superdiagonal integer matrices for `pt`. -/
def genSuperdiagTuple (n d : ℕ) (pt : List ℕ) : List (List (List ℕ)) :=
  (List.range n).map fun x => genSuperdiagMatrix d pt x

/-- Computable quasipolynomial matrix hitting-set generator for homogeneous layered non-commutative
ABPs of degree `d` and width at most `W` in `n` variables. -/
def genNoncommABPHittingSet (n d W : ℕ) : List (List (List (List ℕ))) :=
  (genROABPHittingSet d W (n - 1)).map (genSuperdiagTuple n d)

/-- Cast a generated `List (List (List ℕ))` matrix tuple into a tuple of `(d + 1) × (d + 1)`
matrices over any semiring `F`, defaulting missing entries to `0`. -/
@[expose]
def tupleToMatrices (F : Type*) [Semiring F] (n d : ℕ) (T : List (List (List ℕ))) :
    Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  fun x => Matrix.of fun i j => (((T.getD x.val []).getD i.val []).getD j.val 0 : F)

/-! ### Dimensions, cardinality, and exact bridge to `noncommABPHittingSet` -/

/-- Every matrix emitted by `genSuperdiagMatrix d pt x` has `d + 1` rows. -/
private theorem length_genSuperdiagMatrix (d : ℕ) (pt : List ℕ) (x : ℕ) :
    (genSuperdiagMatrix d pt x).length = d + 1 := by
  dsimp only [genSuperdiagMatrix]
  simp

/-- Every row of `genSuperdiagMatrix d pt x` has length `d + 1`. -/
private theorem length_row_of_mem_genSuperdiagMatrix {d : ℕ} {pt : List ℕ} {x : ℕ} {row : List ℕ}
    (hrow : row ∈ genSuperdiagMatrix d pt x) : row.length = d + 1 := by
  dsimp only [genSuperdiagMatrix] at hrow
  simp only [List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨i, -, rfl⟩
  simp

/-- Every tuple emitted by `genSuperdiagTuple n d pt` contains `n` matrices. -/
@[simp]
theorem length_genSuperdiagTuple (n d : ℕ) (pt : List ℕ) :
    (genSuperdiagTuple n d pt).length = n := by
  dsimp only [genSuperdiagTuple]
  simp

/-- Every matrix tuple emitted by `genNoncommABPHittingSet n d W` consists of `n` matrices, each of
size `(d + 1) × (d + 1)`. -/
theorem dims_of_mem_genNoncommABPHittingSet {n d W : ℕ} {T : List (List (List ℕ))}
    (hT : T ∈ genNoncommABPHittingSet n d W) :
    T.length = n ∧ ∀ M ∈ T, M.length = d + 1 ∧ ∀ row ∈ M, row.length = d + 1 := by
  dsimp only [genNoncommABPHittingSet] at hT
  rcases List.mem_map.1 hT with ⟨pt, -, rfl⟩
  refine ⟨length_genSuperdiagTuple n d pt, fun M hM => ?_⟩
  dsimp only [genSuperdiagTuple] at hM
  simp only [List.mem_map, List.mem_range] at hM
  rcases hM with ⟨x, -, rfl⟩
  exact ⟨length_genSuperdiagMatrix d pt x, fun row hrow =>
    length_row_of_mem_genSuperdiagMatrix hrow⟩

/-- `genNoncommABPHittingSet n d W` emits the same number of tuples as
`genROABPHittingSet d W (n - 1)`. -/
@[simp]
theorem length_genNoncommABPHittingSet (n d W : ℕ) :
    (genNoncommABPHittingSet n d W).length = (genROABPHittingSet d W (n - 1)).length := by
  dsimp only [genNoncommABPHittingSet]
  simp

/-- Explicit quasipolynomial upper bound on the number of matrix tuples emitted by
`genNoncommABPHittingSet n d W`. -/
theorem length_genNoncommABPHittingSet_le (n d W : ℕ) :
    (genNoncommABPHittingSet n d W).length ≤
      (Nat.clog 2 d + 1) * roabpPrime d W (n - 1) ^ Nat.clog 2 d *
        (d * (n - 1) *
          (d * (n - 1) * roabpPrime d W (n - 1) + 1 + roabpPrime d W (n - 1)) ^ Nat.clog 2 d +
          1) := by
  rw [length_genNoncommABPHittingSet]
  exact length_genROABPHittingSet_le d W (n - 1)

/-- Casting `genSuperdiagTuple n d pt` into any field `F` agrees exactly with
`superdiagPoint (pointToVec F d pt)`. -/
theorem tupleToMatrices_genSuperdiagTuple {F : Type*} [Field F] (n d : ℕ) (pt : List ℕ) :
    tupleToMatrices F n d (genSuperdiagTuple n d pt) =
      superdiagPoint (pointToVec F d pt) := by
  funext x
  ext i j
  have hx : x.val < (genSuperdiagTuple n d pt).length := by
    rw [length_genSuperdiagTuple]
    exact x.isLt
  have hi : i.val < (genSuperdiagMatrix d pt x.val).length := by
    rw [length_genSuperdiagMatrix]
    exact i.isLt
  have hj : j.val < ((List.range (d + 1)).map
      fun j' => if j' = i.val + 1 then (pt.getD i.val 0) ^ x.val else 0).length := by
    simpa only [List.length_map, List.length_range] using j.isLt
  simp only [tupleToMatrices, Matrix.of_apply, superdiagPoint_apply, pointToVec,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hx]
  simp only [Option.getD_some, genSuperdiagTuple, List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.getD_some, genSuperdiagMatrix, List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem hj]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD]
  · simp

/-- Exact membership equivalence between `noncommABPHittingSet F n d W` and the matrix tuples
produced by `genNoncommABPHittingSet n d W` cast into any field `F`. -/
theorem mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet {F : Type*} [Field F]
    {n d W : ℕ} {P : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F} :
    P ∈ noncommABPHittingSet F n d W ↔
      ∃ T ∈ genNoncommABPHittingSet n d W, tupleToMatrices F n d T = P := by
  rw [mem_noncommABPHittingSet]
  simp only [genNoncommABPHittingSet, List.mem_map,
    mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet]
  constructor
  · rintro ⟨a, ⟨pt, hpt, rfl⟩, rfl⟩
    exact ⟨genSuperdiagTuple n d pt, ⟨pt, hpt, rfl⟩, tupleToMatrices_genSuperdiagTuple n d pt⟩
  · rintro ⟨T, ⟨pt, hpt, rfl⟩, rfl⟩
    exact ⟨pointToVec F d pt, ⟨pt, hpt, rfl⟩, (tupleToMatrices_genSuperdiagTuple n d pt).symm⟩

/-- Over any field `F`, mapping `tupleToMatrices F n d` over `genNoncommABPHittingSet n d W`
produces `noncommABPHittingSet F n d W` verbatim. -/
theorem toFinset_map_genNoncommABPHittingSet {F : Type*} [Field F] (n d W : ℕ)
    [DecidableEq (Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F)] :
    ((genNoncommABPHittingSet n d W).map (tupleToMatrices F n d)).toFinset =
      noncommABPHittingSet F n d W := by
  ext P
  simp only [List.mem_toFinset, List.mem_map,
    mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet]

/-- **Certified matrix hitting-set correctness for homogeneous layered non-commutative ABPs:**
over any field `F` of characteristic zero, every nonzero polynomial computed by a homogeneous
layered `NoncommABP F (Fin n) d` of width at most `W` evaluates to a nonzero matrix on some
`n`-tuple of `(d + 1) × (d + 1)` matrices emitted by `genNoncommABPHittingSet n d W`. -/
theorem exists_mem_genNoncommABPHittingSet_lift_ne_zero {F : Type*} [Field F] [CharZero F]
    {n d W : ℕ} (A : NoncommABP F (Fin n) d) (hW : ∀ k ≤ d, A.width k ≤ W)
    (hA : A.polynomial ≠ 0) :
    ∃ T ∈ genNoncommABPHittingSet n d W,
      T.length = n ∧
        (∀ M ∈ T, M.length = d + 1 ∧ ∀ row ∈ M, row.length = d + 1) ∧
        FreeAlgebra.lift F (tupleToMatrices F n d T) A.polynomial ≠ 0 := by
  obtain ⟨P, hP, hne⟩ := exists_mem_noncommABPHittingSet_lift_ne_zero A hW hA
  obtain ⟨T, hT, rfl⟩ := mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet.1 hP
  obtain ⟨hTn, hTd⟩ := dims_of_mem_genNoncommABPHittingSet hT
  exact ⟨T, hT, hTn, hTd, hne⟩

/-! ### Native multi-tape quasipolynomial running-time certificate -/

private theorem computableInPolyTime_genSuperdiagMatrix :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => genSuperdiagMatrix q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) (encList encNat)) encUnary)
      (encList (encList encNat)) := by
  let enc0 := encProd (encProd (encProd encUnary encUnary) (encList encNat)) encUnary
  let enc1 := encProd enc0 encUnary
  let enc2 := encProd enc1 encUnary
  have hrows : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => List.range (q.1.1.2 + 1)) enc0 (encList encUnary) := by
    polytime
  have hcols : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => List.range (r.1.1.1.2 + 1))
      enc1 (encList encUnary) := by
    polytime
  have hcond : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => decide (s.2 = s.1.2 + 1))
      enc2 encBool := by
    polytime
  have hget : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2.getD s.1.2 0)
      enc2 encNat :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have hpow : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => (s.1.1.1.2.getD s.1.2 0) ^ s.1.1.2)
      enc2 encNat :=
    ComputableInPolyTime.binary_pow' hget (by polytime)
  have hentry : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        if s.2 = s.1.2 + 1 then (s.1.1.1.2.getD s.1.2 0) ^ s.1.1.2 else 0)
      enc2 encNat := by
    have hite := ComputableInPolyTime.ite hcond hpow (.const 0)
    exact hite.of_enc_eq fun s => by simp
  exact ComputableInPolyTime.mapWithInput hrows (ComputableInPolyTime.mapWithInput hcols hentry)

private theorem computableInPolyTime_mapGenSuperdiagTuple :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => q.2.map (genSuperdiagTuple q.1.1 q.1.2))
      (encProd (encProd encUnary encUnary) encNatPointList) encNatMatrixTupleList := by
  let enc0 := encProd (encProd encUnary encUnary) encNatPointList
  let enc1 := encProd enc0 (encList encNat)
  have hpts : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => q.2) enc0 encNatPointList := by
    polytime
  have hrange : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => List.range r.1.1.1)
      enc1 (encList encUnary) := by
    polytime
  have harg : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => ((s.1.1.1, s.1.2), s.2))
      (encProd enc1 encUnary)
      (encProd (encProd (encProd encUnary encUnary) (encList encNat)) encUnary) := by
    polytime
  have hmat := computableInPolyTime_genSuperdiagMatrix.comp harg
  exact ComputableInPolyTime.mapWithInput hpts (ComputableInPolyTime.mapWithInput hrange hmat)

private theorem exists_computableInO_stage1 :
    ∃ C₁ : ℕ, ComputableInO
      (fun q : ℕ × ℕ × ℕ =>
        ((q.1, q.2.1), genROABPHittingSet q.2.1 q.2.2 (q.1 - 1)))
      encNoncommABPParams
      (encProd (encProd encUnary encUnary) encNatPointList)
      (fun q => (q.1 + q.2.1 + q.2.2 + 2) ^ (C₁ * (Nat.clog 2 q.2.1 + 1)))
      (fun q => (q.1 + q.2.1 + q.2.2 + 2) ^ (C₁ * (Nat.clog 2 q.2.1 + 1))) := by
  obtain ⟨C₀, hroabp⟩ := exists_computableInO_genROABPHittingSet
  have hprep_pt : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ => (q.2.1, q.2.2, q.1 - 1)) encNoncommABPParams encROABPParams := by
    polytime
  obtain ⟨Tp, Sp, hTp, hSp, hprep⟩ := hprep_pt.exists_computableInO
  obtain ⟨cp, dp, hTp_le⟩ := hTp.exists_le
  obtain ⟨cps, dps, hSp_le⟩ := hSp.exists_le
  have hpts := hroabp.comp hprep
  have hnd_pt : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ => (q.1, q.2.1)) encNoncommABPParams (encProd encUnary encUnary) := by
    polytime
  obtain ⟨Tn, Sn, hTn, hSn, hnd⟩ := hnd_pt.exists_computableInO
  obtain ⟨cn, dn, hTn_le⟩ := hTn.exists_le
  obtain ⟨cns, dns, hSn_le⟩ := hSn.exists_le
  set D := max (max dp dps) (max dn dns)
  set K := cp + cps + cn + cns + 2
  refine ⟨C₀ + 2 * D, (hnd.prod hpts).mono K (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨n, d, W⟩
    generalize hQ : n + d + W + 2 = Q
    set L1 := Nat.clog 2 d + 1
    have hQ2 : 2 ≤ Q := by omega
    have hL1 : 1 ≤ L1 := Nat.succ_pos _
    have hlen : (encNoncommABPParams (n, d, W)).length + 1 ≤ Q ^ 2 := by
      have h2Q : (encNoncommABPParams (n, d, W)).length + 1 ≤ 2 * Q := by
        have h : (encNoncommABPParams (n, d, W)).length + 1 ≤ 2 * (n + d + W + 2) := by
          enc_len [encNoncommABPParams]
        omega
      exact h2Q.trans (Nat.mul_le_mul_right Q hQ2 |>.trans_eq (sq Q).symm)
    have hpow_len {e : ℕ} (he : e ≤ D) :
        ((encNoncommABPParams (n, d, W)).length + 1) ^ e ≤ Q ^ ((C₀ + 2 * D) * L1) := by
      calc ((encNoncommABPParams (n, d, W)).length + 1) ^ e
          ≤ (Q ^ 2) ^ e := Nat.pow_le_pow_left hlen e
        _ = Q ^ (2 * e) := by rw [← pow_mul]
        _ ≤ Q ^ (2 * D) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ Q ^ ((C₀ + 2 * D) * L1) :=
            Nat.pow_le_pow_right (by omega)
              ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hL1))
    have hroabp_le : (d + W + (n - 1) + 2) ^ (C₀ * L1) ≤ Q ^ ((C₀ + 2 * D) * L1) := by
      calc (d + W + (n - 1) + 2) ^ (C₀ * L1)
          ≤ Q ^ (C₀ * L1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ Q ^ ((C₀ + 2 * D) * L1) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right L1 (Nat.le_add_right _ _))
    have h1 := (hTn_le (n, d, W)).trans (Nat.mul_le_mul_left _ (hpow_len (by omega)))
    have h2 := (hTp_le (n, d, W)).trans (Nat.mul_le_mul_left _ (hpow_len (by omega)))
    have h3 := (hSn_le (n, d, W)).trans (Nat.mul_le_mul_left _ (hpow_len (by omega)))
    have h4 := (hSp_le (n, d, W)).trans (Nat.mul_le_mul_left _ (hpow_len (by omega)))
    set P := Q ^ ((C₀ + 2 * D) * L1)
    have hK : cn * P + (cp * P + P) ≤ K * (P + 1) := by
      calc cn * P + (cp * P + P) = (cn + cp + 1) * P := by ring
        _ ≤ K * (P + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ P)
    have hKs : cns * P + (cps * P + P) ≤ K * (P + 1) := by
      calc cns * P + (cps * P + P) = (cns + cps + 1) * P := by ring
        _ ≤ K * (P + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ P)
    dsimp only [L1] at hroabp_le
    dsimp only
    omega

/-- **Native multi-tape quasipolynomial time, workspace, and output-length certificate for
`genNoncommABPHittingSet`:** on unary `(n, d, W)`, `genNoncommABPHittingSet n d W` (with
binary-encoded integer matrix entries) is computable in `ComputableInO` time and space
`O((n + d + W + 2) ^ (C * (Nat.clog 2 d + 1)))` for an absolute constant `C`. For positive
parameters `1 ≤ n, d, W`, `additive_quasipoly_le_mul (n := d) (w := W) (δ := n)` bounds this by
`(n * d * W + 2) ^ (2 * C * (Nat.clog 2 d + 1))`. -/
theorem exists_computableInO_genNoncommABPHittingSet :
    ∃ C : ℕ, ComputableInO
      (fun q : ℕ × ℕ × ℕ => genNoncommABPHittingSet q.1 q.2.1 q.2.2)
      encNoncommABPParams encNatMatrixTupleList
      (fun q => (q.1 + q.2.1 + q.2.2 + 2) ^ (C * (Nat.clog 2 q.2.1 + 1)))
      (fun q => (q.1 + q.2.1 + q.2.2 + 2) ^ (C * (Nat.clog 2 q.2.1 + 1))) := by
  obtain ⟨C₁, hstage1⟩ := exists_computableInO_stage1
  obtain ⟨c₁, hlen1⟩ := hstage1.length_le
  obtain ⟨Tm, Sm, hTm, hSm, hmap⟩ := computableInPolyTime_mapGenSuperdiagTuple.exists_computableInO
  obtain ⟨ct, dt, hTm_le⟩ := hTm.exists_le
  obtain ⟨cs, ds, hSm_le⟩ := hSm.exists_le
  set D := max dt ds
  set M := (2 * (c₁ + 1)) ^ D
  set K := (ct + cs + 1) * M + 1
  refine ⟨C₁ * (D + 1), (hmap.comp hstage1).mono K (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨n, d, W⟩
    generalize hQ : n + d + W + 2 = Q
    set L1 := Nat.clog 2 d + 1
    set B := Q ^ (C₁ * L1)
    set mid := ((n, d), genROABPHittingSet d W (n - 1))
    set midLen := (encProd (encProd encUnary encUnary) encNatPointList mid).length
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hmid : midLen + 1 ≤ 2 * (c₁ + 1) * B := by
      have hl := hlen1 (n, d, W)
      dsimp only at hl
      rw [hQ] at hl
      calc midLen + 1 ≤ c₁ * (B + 1) + 1 := Nat.add_le_add_right hl 1
        _ ≤ c₁ * (2 * B) + 2 * B :=
            Nat.add_le_add (Nat.mul_le_mul_left c₁ (by omega)) (by omega)
        _ = 2 * (c₁ + 1) * B := by ring
    set P := Q ^ (C₁ * (D + 1) * L1)
    have hpow {e : ℕ} (he : e ≤ D) : (midLen + 1) ^ e ≤ M * P := by
      have hBpow : B ^ e ≤ P := by
        dsimp only [B, P]
        rw [← pow_mul]
        refine Nat.pow_le_pow_right (by omega) ?_
        calc C₁ * L1 * e = C₁ * e * L1 := by ring
          _ ≤ C₁ * (D + 1) * L1 :=
              Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left C₁ (by omega))
      calc (midLen + 1) ^ e ≤ (2 * (c₁ + 1) * B) ^ e := Nat.pow_le_pow_left hmid e
        _ = (2 * (c₁ + 1)) ^ e * B ^ e := mul_pow _ _ e
        _ ≤ M * P := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) hBpow
    have hB_le : B ≤ P :=
      Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right L1 (Nat.le_mul_of_pos_right C₁ (Nat.succ_pos D)))
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hbound {c : ℕ} (hc : c ≤ ct + cs) : B + c * (M * P) ≤ K * (P + 1) := by
      calc B + c * (M * P) ≤ M * P + c * (M * P) :=
            Nat.add_le_add (hB_le.trans (Nat.le_mul_of_pos_left P hM1)) le_rfl
        _ = (c + 1) * M * P := by ring
        _ ≤ K * (P + 1) :=
            Nat.mul_le_mul ((Nat.mul_le_mul_right M (by omega)).trans (Nat.le_succ _))
              (Nat.le_succ P)
    have ht := (hTm_le mid).trans (Nat.mul_le_mul_left ct (hpow (le_max_left dt ds)))
    have hs := (hSm_le mid).trans (Nat.mul_le_mul_left cs (hpow (le_max_right dt ds)))
    have hKt := hbound (Nat.le_add_right ct cs)
    have hKs := hbound (Nat.le_add_left cs ct)
    omega

/-! ### Boundary and non-vacuity checks -/

-- Boundary check (`d = 0`): for degree `0`, `genNoncommABPHittingSet n 0 W` emits at most one
-- tuple and every matrix in an emitted tuple is the `1 × 1` zero matrix `[[0]]`.
private example (n W : ℕ) :
    (genNoncommABPHittingSet n 0 W).length ≤ 1 ∧
      ∀ T ∈ genNoncommABPHittingSet n 0 W, T = (List.range n).map fun _ => [[0]] := by
  refine ⟨by simpa using length_genNoncommABPHittingSet_le n 0 W, fun T hT => ?_⟩
  dsimp only [genNoncommABPHittingSet] at hT
  rcases List.mem_map.1 hT with ⟨pt, -, rfl⟩
  dsimp only [genSuperdiagTuple, genSuperdiagMatrix]
  simp

-- Non-vacuity check (`n = 2, d = 1, W = 1` over `ℚ`): `genNoncommABPHittingSet 2 1 1` hits the
-- nonzero degree-1 width-1 homogeneous non-commutative ABP computing `ι ℚ 1` (exercising the
-- nontrivial `x = 1` power `(pt.getD 0 0) ^ 1`).
private example :
    ∃ T ∈ genNoncommABPHittingSet 2 1 1,
      T.length = 2 ∧
        (∀ M ∈ T, M.length = 2 ∧ ∀ row ∈ M, row.length = 2) ∧
        FreeAlgebra.lift ℚ (tupleToMatrices ℚ 2 1 T) (FreeAlgebra.ι ℚ (1 : Fin 2)) ≠ 0 := by
  let A : NoncommABP ℚ (Fin 2) 1 :=
    { width := fun _ => 1
      width_zero := rfl
      width_deg := rfl
      weight := fun _ x => Matrix.of fun _ _ => if x = 1 then 1 else 0 }
  have hpoly : A.polynomial = FreeAlgebra.ι ℚ (1 : Fin 2) := by
    simp [NoncommABP.polynomial, NoncommABP.pre_succ, NoncommABP.pre_zero, NoncommABP.edge, A]
  have hne : A.polynomial ≠ 0 := by
    rw [hpoly]
    intro h0
    have h1 := congrArg (FreeAlgebra.coeff (FreeMonoid.of (1 : Fin 2))) h0
    simp [FreeAlgebra.coeff_ι] at h1
  simpa only [hpoly] using
    exists_mem_genNoncommABPHittingSet_lift_ne_zero (W := 1) A (fun _ _ => le_rfl) hne

end Cslib.Circuits.Arithmetic
