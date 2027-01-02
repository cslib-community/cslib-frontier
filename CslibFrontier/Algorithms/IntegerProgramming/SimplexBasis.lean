/-
Copyright (c) 2027 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.IntegerProgramming.LPOptimization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Rat.DotProduct
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive rational affine-basis builder and vertex-simplex Cramer bounds

Provides `SimplexRoundResult`, edge-difference matrices (`edgeMatrix`, `edgeTable`) with
vertex-simplex determinant and inverse Cramer bounds, ordered-field LP-duality lifting, and the
initial affine-basis builder `buildSimplex` (with internal LCM denominator clearing and primitive
integer Bareiss kernel extraction) for Lenstra's (1983) / Schrijver's (1986, Section 18.4)
constructive rational simplex rounding.

## Main definitions

* `SimplexRoundResult`, `SimplexRoundResult.enc`: tagged output (`empty`, `hyperplane`,
  `fullSimplex`) and its `enc_inductive` multi-tape binary encoding.
* `IsPrimitiveIntList`, `edgeMatrix`, `edgeTable`, `vertBitCap`, `vecWithinBits`,
  `lpExtremeProbe`, `buildSimplex`.

## Main results

* `IntLPSystem.IsVertex.exists_common_den`, `clearRow_getD`, `abs_edgeMatrix_det_ge`,
  `abs_edgeMatrix_det_le`, `abs_det_edgeMatrix_set`, `fullSimplex_spec_of_vertices`,
  `fullSimplex_entry_bounds`, `IntLPSystem.lift_abs_dotProduct_sub_le`,
  `buildSimplex_eq_empty_iff`, `buildSimplex_hyperplane_spec`, `buildSimplex_hyperplane_over`,
  `buildSimplex_hyperplane_bounds`, `buildSimplex_fullSimplex_spec`,
  `buildSimplex_fullSimplex_bounds`, `computableInPolyTime_buildSimplex`.

## Attribution

Greenfield formalization in `cslib-frontier` (Apache-2.0); no external Lean repositories copied.
Supports the constructive simplex rounding mirroring Edward Lockhart's simplex-sandwich
construction in `CslibFrontier/Foundations/Geometry/Flatness.lean`
(`https://github.com/cslib-community/cslib-frontier`, commit
`5b0d2ec5d2afd4884e1cd41c92831dd7e9209a92`, Apache-2.0). Builds read-only on Apache-2.0 modules by
Edward Lockhart, Brandon Weeks, Samuel Schlesinger, Christian Reitwiessner, Erik Demaine, Anton
Kovsharov, Karn Seth, and OpenAI.

## References

* [H. W. Lenstra Jr., *Integer Programming with a Fixed Number of Variables*][Lenstra1983]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 18.4
* [O. Regev, *Lattices in Computer Science, Lecture 5: Integer Programming*][Regev2004IP], Sec. 1
* [D. N. Dadush, *Integer Programming, Lattice Algorithms, and Deterministic Volume
  Estimation*][Dadush2012Thesis], Section 7.1 (pp. 221-223)
-/

public section

namespace Cslib.Algorithms.IntegerProgramming

open Finset Matrix Cslib.Complexity Cslib.LinearAlgebra
open Mathlib.Tactic.Matrix (ofList ofList_apply)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Nat

/-! ### 1. Result type, encodings, predicates, and edge-difference matrices -/

/-- Output of constructive rational simplex basis building and rounding on an `IntLPSystem`. -/
inductive SimplexRoundResult where
  /-- The rational polytope of `S` is empty. -/
  | empty
  /-- The polytope lies in the affine hyperplane `normal ⬝ᵥ x = rhs` (`normal` primitive). -/
  | hyperplane (normal : List ℤ) (rhs : ℚ)
  /-- Full-dimensional rational vertex simplex with base `origin`, edges `basis`, and `basisInv`. -/
  | fullSimplex (origin : List ℚ) (basis : RatTable) (basisInv : RatTable)
  deriving DecidableEq, Repr

namespace SimplexRoundResult

/-- Binary encoding of `SimplexRoundResult` via `enc_inductive`. -/
enc_inductive enc : SimplexRoundResult where
  | empty
  | hyperplane : (encList encIntBin), encRat
  | fullSimplex : (encList encRat), RatTable.enc, RatTable.enc

attribute [nolint defsWithUnderscore] enc_toSum enc_elim

end SimplexRoundResult

/-- `w : List ℤ` is primitive in dimension `d` if `w.length = d` and its entries have gcd `1`. -/
def IsPrimitiveIntList (d : ℕ) (w : List ℤ) : Prop :=
  w.length = d ∧ Finset.univ.gcd (fun j : Fin d => (w.getD j.val 0).natAbs) = 1

/-- Defining equivalence for `IsPrimitiveIntList`. -/
theorem isPrimitiveIntList_iff (d : ℕ) (w : List ℤ) :
    IsPrimitiveIntList d w ↔
      w.length = d ∧ Finset.univ.gcd (fun j : Fin d => (w.getD j.val 0).natAbs) = 1 := by rfl

/-- Every primitive integer list has a nonzero entry (and positive dimension). -/
theorem IsPrimitiveIntList.exists_ne_zero {d : ℕ} {w : List ℤ} (hw : IsPrimitiveIntList d w) :
    ∃ j : Fin d, w.getD j.val 0 ≠ 0 := by
  by_contra h
  push Not at h
  exact Nat.zero_ne_one <| (Finset.gcd_eq_zero_iff.mpr fun j _ => by
    simp only [h j, Int.natAbs_zero]).symm.trans hw.2

/-- Edge-difference matrix `M : Matrix (Fin d) (Fin d) ℚ` whose column `j` is `vs[j] - v₀`. -/
@[expose] def edgeMatrix (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => (vs.getD j.val []).getD i.val 0 - v₀.getD i.val 0

/-- Entry evaluation of `edgeMatrix`. -/
@[simp, scoped grind =]
theorem edgeMatrix_apply (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) (i j : Fin d) :
    edgeMatrix d v₀ vs i j = (vs.getD j.val []).getD i.val 0 - v₀.getD i.val 0 := rfl

/-- When `vs.length = d`, `edgeMatrix d v₀ vs` has columns `ofList d vs[j] - ofList d v₀`. -/
theorem edgeMatrix_of_vertices {d : ℕ} {v₀ : List ℚ} {vs : List (List ℚ)} (hvs : vs.length = d) :
    edgeMatrix d v₀ vs = Matrix.of fun i j : Fin d =>
      ofList d (vs[j.val]'(hvs.symm ▸ j.isLt)) i - ofList d v₀ i := Matrix.ext fun i j => by
  rw [edgeMatrix_apply, Matrix.of_apply, ofList_apply, ofList_apply,
    List.getD_eq_getElem vs [] (hvs.symm ▸ j.isLt)]

/-- Explicit row-major `RatTable` representation of `edgeMatrix d v₀ vs`. -/
def edgeTable (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) : RatTable :=
  RowTable.tabulate d d fun i j => (vs.getD j []).getD i 0 - v₀.getD i 0

/-- Defining equation for `edgeTable`. -/
theorem edgeTable_eq (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) :
    edgeTable d v₀ vs = RowTable.tabulate d d fun i j => (vs.getD j []).getD i 0 - v₀.getD i 0 :=
  by rfl

/-- Row count of `edgeTable d v₀ vs`. -/
@[simp, scoped grind =]
theorem edgeTable_numRows (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) :
    (edgeTable d v₀ vs).numRows = d := by rfl

/-- Column count of `edgeTable d v₀ vs`. -/
@[simp, scoped grind =]
theorem edgeTable_numCols (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) :
    (edgeTable d v₀ vs).numCols = d := by rfl

/-- `edgeTable d v₀ vs` is always well-formed. -/
theorem edgeTable_wellFormed (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) :
    (edgeTable d v₀ vs).WellFormed := RowTable.wellFormed_tabulate _ _ _

/-- In-bounds entry evaluation of `edgeTable d v₀ vs`. -/
@[simp, scoped grind =]
theorem edgeTable_entry {d i j : ℕ} (v₀ : List ℚ) (vs : List (List ℚ)) (hi : i < d) (hj : j < d) :
    (edgeTable d v₀ vs).entry i j = (vs.getD j []).getD i 0 - v₀.getD i 0 :=
  RowTable.entry_tabulate_of_lt _ hi hj

/-- Exact entrywise inverse identity for `ratMatrixInvViaSolve (edgeTable d v₀ vs)`. -/
theorem edgeTable_inv_entry {d : ℕ} {v₀ : List ℚ} {vs : List (List ℚ)}
    (hdet : (edgeMatrix d v₀ vs).det ≠ 0) (a b : Fin d) :
    (ratMatrixInvViaSolve (edgeTable d v₀ vs)).entry a.val b.val = (edgeMatrix d v₀ vs)⁻¹ a b :=
  ratMatrixInvViaSolve_entry (edgeMatrix d v₀ vs) hdet (edgeTable d v₀ vs) rfl rfl
    (edgeTable_wellFormed d v₀ vs) (fun i j => edgeTable_entry v₀ vs i.isLt j.isLt) a b

/-- Row `j` of `ratMatrixInvViaSolve (edgeTable d v₀ vs)` equals row `j` of `(edgeMatrix)⁻¹`. -/
theorem edgeTable_inv_row {d : ℕ} {v₀ : List ℚ} {vs : List (List ℚ)}
    (hdet : (edgeMatrix d v₀ vs).det ≠ 0) (j : Fin d) :
    ofList d (normalizedRatRow (ratMatrixInvViaSolve (edgeTable d v₀ vs)) j.val) =
      fun i : Fin d => (edgeMatrix d v₀ vs)⁻¹ j i := funext fun i => by
  rw [ofList_apply, normalizedRatRow,
    List.getD_eq_getElem _ 0 (by simp [ratMatrixInvViaSolve, edgeTable, i.isLt]),
    List.getElem_map, List.getElem_range, edgeTable_inv_entry hdet j i]

/-! ### 2. Internal LCM/kernel helpers, bit-cap predicate, and LP probing -/

private def ratListLcm (l : List ℚ) : ℕ := l.foldl (fun g q => Nat.lcm g q.den) 1

private def scaledIntCoord (L : ℕ) (q : ℚ) : ℤ := q.num * ((L / q.den : ℕ) : ℤ)

private def scaledIntList (d : ℕ) (v : List ℚ) : List ℤ :=
  let L := ratListLcm v
  (List.range d).map fun j => scaledIntCoord L (v.getD j 0)

private def intListGcd (l : List ℤ) : ℕ := l.foldl (fun g z => Nat.gcd g z.natAbs) 0

private def normalizeIntVec (l : List ℤ) : List ℤ :=
  let g := intListGcd l
  if g = 0 then l else l.map fun z => z / (g : ℤ)

private def primitiveKernelVec (M : RatTable) : List ℤ :=
  normalizeIntVec (scaledIntList M.numCols ((ratKernelBasis M).headD []))

/-- Polynomial bit-length cap `d^2 + d * (|enc S| + 1) + 2` covering every vertex of `S`. -/
def vertBitCap (S : IntLPSystem) : ℕ :=
  S.numVars * S.numVars + S.numVars * ((IntLPSystem.enc S).length + 1) + 2

/-- Defining equation for `vertBitCap`. -/
theorem vertBitCap_eq (S : IntLPSystem) :
    vertBitCap S = S.numVars * S.numVars + S.numVars * ((IntLPSystem.enc S).length + 1) + 2 :=
  by rfl

/-- Boolean check that `v` has length `d` and every numerator/denominator has `Nat.size ≤ cap`. -/
def vecWithinBits (cap d : ℕ) (v : List ℚ) : Bool :=
  decide (v.length = d) &&
    v.all fun q => decide (q.num.natAbs.size ≤ cap) && decide (q.den.size ≤ cap)

/-- Defining equation for `vecWithinBits`. -/
theorem vecWithinBits_eq (cap d : ℕ) (v : List ℚ) :
    vecWithinBits cap d v = (decide (v.length = d) &&
      v.all fun q => decide (q.num.natAbs.size ≤ cap) && decide (q.den.size ≤ cap)) := by rfl

/-- Propositional characterization of `vecWithinBits cap d v = true`. -/
theorem vecWithinBits_iff (cap d : ℕ) (v : List ℚ) :
    vecWithinBits cap d v = true ↔
      v.length = d ∧ ∀ q ∈ v, q.num.natAbs.size ≤ cap ∧ q.den.size ≤ cap := by
  simp [vecWithinBits]

/-- Bidirectional LP vertex probe maximizing `+w` and `-w` over `S` until `ok` holds. -/
def lpExtremeProbe (S : IntLPSystem) (w : List ℤ) (ok : List ℚ → Bool) : Option (List ℚ) :=
  match lpMaxVertex S w with
  | some v =>
    if ok v then some v
    else match lpMaxVertex S (w.map Neg.neg) with
      | some u => if ok u then some u else none
      | none => none
  | none => none

/-- Defining equation for `lpExtremeProbe`. -/
theorem lpExtremeProbe_eq (S : IntLPSystem) (w : List ℤ) (ok : List ℚ → Bool) :
    lpExtremeProbe S w ok = match lpMaxVertex S w with
      | some v => if ok v then some v else match lpMaxVertex S (w.map Neg.neg) with
          | some u => if ok u then some u else none
          | none => none
      | none => none := by rfl

private theorem objVec_map_neg (d : ℕ) (w : List ℤ) :
    objVec d (w.map Neg.neg) = -objVec d w := funext fun j => by
  simp only [objVec_apply, Pi.neg_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j.val]? <;> simp

/-- `lpExtremeProbe S w ok = some v` implies `ok v = true` and `v` came from `lpMaxVertex`. -/
theorem lpExtremeProbe_eq_some {S : IntLPSystem} {w : List ℤ} {ok : List ℚ → Bool} {v : List ℚ}
    (h : lpExtremeProbe S w ok = some v) :
    ok v = true ∧ (lpMaxVertex S w = some v ∨ lpMaxVertex S (w.map Neg.neg) = some v) := by
  unfold lpExtremeProbe at h
  cases h1 : lpMaxVertex S w with
  | none => simp [h1] at h
  | some v1 =>
    simp only [h1] at h
    split_ifs at h with hc1
    · exact Option.some.inj h ▸ ⟨hc1, Or.inl rfl⟩
    · cases h2 : lpMaxVertex S (w.map Neg.neg) with
      | none => simp [h2] at h
      | some v2 =>
        simp only [h2] at h
        split_ifs at h with hc2
        exact Option.some.inj h ▸ ⟨hc2, Or.inr rfl⟩

/-- `lpExtremeProbe S w ok = none` on bounded feasible `S` yields max/min vertices failing `ok`. -/
theorem lpExtremeProbe_eq_none {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    (hP : ∃ x, S.Satisfies x) {w : List ℤ} {ok : List ℚ → Bool}
    (h : lpExtremeProbe S w ok = none) :
    ∃ vMax vMin : List ℚ,
      vMax.length = S.numVars ∧ S.IsVertex (ofList S.numVars vMax) ∧ ok vMax = false ∧
      (∀ x, S.Satisfies x →
        objVec S.numVars w ⬝ᵥ x ≤ objVec S.numVars w ⬝ᵥ ofList S.numVars vMax) ∧
      vMin.length = S.numVars ∧ S.IsVertex (ofList S.numVars vMin) ∧ ok vMin = false ∧
      (∀ x, S.Satisfies x →
        objVec S.numVars w ⬝ᵥ ofList S.numVars vMin ≤ objVec S.numVars w ⬝ᵥ x) := by
  obtain ⟨vMax, h1, hl1, hv1, ho1⟩ :=
    lpMaxVertex_spec (hB.mulVec_eq_zero hP) hP w (hB.bddAbove_dotProduct _)
  obtain ⟨vMin, h2, hl2, hv2, ho2⟩ :=
    lpMaxVertex_spec (hB.mulVec_eq_zero hP) hP (w.map Neg.neg) (hB.bddAbove_dotProduct _)
  simp only [lpExtremeProbe, h1, h2] at h
  split_ifs at h with hc1 hc2
  refine ⟨vMax, vMin, hl1, hv1, Bool.eq_false_iff.mpr hc1, ho1, hl2, hv2,
    Bool.eq_false_iff.mpr hc2, fun x hx => ?_⟩
  have hopt := ho2 x hx
  rw [objVec_map_neg, neg_dotProduct, neg_dotProduct] at hopt
  linarith

/-! ### 3. Common-denominator LCM, encoding bounds, and vertex-simplex Cramer bounds -/

private theorem foldl_lcm_spec (init : ℕ) (hi : 1 ≤ init) (l : List ℚ) :
    let L := l.foldl (fun g q => Nat.lcm g q.den) init
    1 ≤ L ∧ init ∣ L ∧ (∀ q ∈ l, q.den ∣ L) ∧ (∀ Δ, init ∣ Δ → (∀ q ∈ l, q.den ∣ Δ) → L ∣ Δ) := by
  induction l generalizing init with
  | nil => exact ⟨hi, dvd_rfl, fun _ h => absurd h List.not_mem_nil, fun _ h _ => h⟩
  | cons q qs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.lcm init q.den) (Nat.lcm_pos hi q.den_pos)
    exact ⟨h1, (Nat.dvd_lcm_left init q.den).trans h2,
      fun r hr => (List.mem_cons.mp hr).elim
        (fun h => h ▸ (Nat.dvd_lcm_right init q.den).trans h2) (h3 r),
      fun Δ hΔ hqs => h4 Δ (Nat.lcm_dvd hΔ (hqs q List.mem_cons_self))
        fun r hr => hqs r (List.mem_cons_of_mem q hr)⟩

private theorem ratListLcm_pos (l : List ℚ) : 1 ≤ ratListLcm l := (foldl_lcm_spec 1 le_rfl l).1

private theorem scaledIntCoord_cast_lcm (v : List ℚ) (j : ℕ) :
    (scaledIntCoord (ratListLcm v) (v.getD j 0) : ℚ) = (ratListLcm v : ℚ) * v.getD j 0 := by
  by_cases hj : j < v.length
  · obtain ⟨e, he⟩ := (foldl_lcm_spec 1 le_rfl v).2.2.1 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem v 0 hj, scaledIntCoord, ratListLcm, he,
      Nat.mul_div_cancel_left e v[j].den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  · rw [List.getD_eq_default v 0 (not_lt.mp hj)]
    simp [scaledIntCoord]

private theorem ratListLcm_scaled_bound {d : ℕ} {v : List ℚ} (hl : v.length ≤ d)
    {Δ : ℤ} {z : Fin d → ℤ} (hΔ : Δ ≠ 0) (hz : ∀ i, (Δ : ℚ) * ofList d v i = z i) :
    ratListLcm v ≤ Δ.natAbs ∧
      ∀ k : Fin d, |scaledIntCoord (ratListLcm v) (v.getD k.val 0)| ≤ |z k| :=
  have hL : ratListLcm v ≤ Δ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ)
    ((foldl_lcm_spec 1 le_rfl v).2.2.2 Δ.natAbs (one_dvd _) fun r hr =>
      let ⟨k, hk, h⟩ := List.getElem_of_mem hr
      Int.natCast_dvd.mp ((show r = Rat.divInt (z ⟨k, hk.trans_le hl⟩) Δ by
        rw [← h, Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr hΔ), mul_comm,
          ← List.getD_eq_getElem v 0 hk, ← ofList_apply d v ⟨k, hk.trans_le hl⟩, hz]) ▸
        Rat.den_dvd (z ⟨k, hk.trans_le hl⟩) Δ))
  ⟨hL, fun k => Int.cast_le (R := ℚ).mp <| by
    rw [Int.cast_abs, Int.cast_abs, scaledIntCoord_cast_lcm, ← ofList_apply d, ← hz k, abs_mul,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) _), ← Int.cast_abs, Int.abs_eq_natAbs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (abs_nonneg _)⟩

private theorem abs_int_diff_le {Q a b : ℕ} {x y : ℤ}
    (ha : a ≤ Q) (hb : b ≤ Q) (hx : |x| ≤ (Q : ℤ)) (hy : |y| ≤ (Q : ℤ)) :
    |(a : ℤ) * x - (b : ℤ) * y| ≤ (2 * Q ^ 2 : ℤ) :=
  have hm {c : ℕ} {z : ℤ} (hc : c ≤ Q) (hz : |z| ≤ (Q : ℤ)) : |(c : ℤ) * z| ≤ (Q : ℤ) ^ 2 := by
    rw [abs_mul, Int.abs_natCast, sq]
    exact mul_le_mul (Int.ofNat_le.mpr hc) hz (abs_nonneg _) (by positivity)
  by linarith [abs_sub ((a : ℤ) * x) ((b : ℤ) * y), hm ha hx, hm hb hy]

/-- Every `IntLPSystem` obeys `S.EntryBound (2 ^ (IntLPSystem.enc S).length)`. -/
theorem IntLPSystem.entryBound_two_pow_enc (S : IntLPSystem) :
    S.EntryBound (2 ^ (IntLPSystem.enc S).length) := by
  rw [IntLPSystem.entryBound_iff]
  have hrow (i : Fin S.rows.length) :
      (encLinearInequality S.rows[i.val]).length ≤ (IntLPSystem.enc S).length :=
    (length_le_encList_of_mem encLinearInequality (List.getElem_mem i.isLt)).trans
      (Nat.le_trans (Nat.le_add_left _ _) (IntLPSystem.length_enc_eq S).symm.le)
  have hle {z : ℤ} (h : (encIntBin z).length ≤ (IntLPSystem.enc S).length) :
      |z| ≤ ((2 ^ (IntLPSystem.enc S).length : ℕ) : ℤ) := by
    rw [length_encIntBin] at h
    exact Int.abs_eq_natAbs z ▸ Int.ofNat_le.mpr
      ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨fun i j => ?_, fun i => IntLPSystem.rhs_apply S i ▸
    hle ((length_le_encProd_right _ _ (S.rows[i.val].coeffs, S.rows[i.val].bound)).trans
      (encLinearInequality_apply _ ▸ hrow i))⟩
  rw [IntLPSystem.matrix_apply]
  by_cases hj : j.val < S.rows[i.val].coeffs.length
  · exact List.getD_eq_getElem _ 0 hj ▸ hle ((length_le_encList_of_mem encIntBin
      (List.getElem_mem hj)).trans ((length_le_encProd_left _ _
        (S.rows[i.val].coeffs, S.rows[i.val].bound)).trans (encLinearInequality_apply _ ▸ hrow i)))
  · rw [List.getD_eq_default _ 0 (not_lt.mp hj)]
    positivity

private theorem size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  rw [Nat.size_eq_log_two_add_one (Nat.two_pow_pos k).ne', Nat.log_pow Nat.one_lt_two]

/-- The Cramer vertex bound `d! * (2^|enc S|)^d` fits within `vertBitCap S` bits. -/
theorem size_cramer_le_vertBitCap (S : IntLPSystem) :
    (S.numVars.factorial * (2 ^ (IntLPSystem.enc S).length) ^ S.numVars).size ≤ vertBitCap S := by
  have h1 := Nat.size_mul_le S.numVars.factorial ((2 ^ (IntLPSystem.enc S).length) ^ S.numVars)
  have h3 := size_two_pow (IntLPSystem.enc S).length ▸
    Nat.size_pow_le (2 ^ (IntLPSystem.enc S).length) S.numVars
  unfold vertBitCap
  have := Nat.size_factorial_le S.numVars
  have := Nat.mul_le_mul_left S.numVars (Nat.size_le_self S.numVars)
  omega

/-- Every length-`d` vertex of `S` passes `vecWithinBits (vertBitCap S) S.numVars`. -/
theorem vecWithinBits_of_isVertex {S : IntLPSystem} {v : List ℚ}
    (hlen : v.length = S.numVars) (hv : S.IsVertex (ofList S.numVars v)) :
    vecWithinBits (vertBitCap S) S.numVars v = true := by
  simp only [vecWithinBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hlen, true_and]
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hc := hv.cramer_bound (IntLPSystem.entryBound_two_pow_enc S) ⟨j, hlen ▸ hj⟩
  rw [ofList_apply, List.getD_eq_getElem v 0 hj] at hc
  exact ⟨(Nat.size_le_size hc.1).trans (size_cramer_le_vertBitCap S),
    (Nat.size_le_size hc.2).trans (size_cramer_le_vertBitCap S)⟩

/-- Entrywise scaling equation for `clearRow q` at any coordinate `j : Fin d`. -/
theorem clearRow_getD {d : ℕ} (q : List ℚ) (j : Fin d) :
    ((clearRow q).getD j.val 0 : ℚ) = (rowDenomProd q : ℚ) * ofList d q j := by
  by_cases hj : j.val < q.length
  · rw [clearRow, List.getD_eq_getElem _ 0 (by simpa using hj), List.getElem_map,
      ofList_apply, List.getD_eq_getElem q 0 hj, cast_clearRow_mem (List.getElem_mem hj)]
  · rw [clearRow, List.getD_eq_default _ 0 (by simpa using not_lt.mp hj), ofList_apply,
      List.getD_eq_default q 0 (not_lt.mp hj), Int.cast_zero, mul_zero]

private theorem int_cramer_solution {n : ℕ} (B : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℚ) (hdetQ : (A.map (Int.castRingHom ℚ)).det ≠ 0)
    (hAx : A.map (Int.castRingHom ℚ) *ᵥ x = fun a => (Int.castRingHom ℚ) (b a))
    (hA : ∀ a c, |A a c| ≤ (B : ℤ)) (hb : ∀ a, |b a| ≤ (B : ℤ)) :
    A.det ≠ 0 ∧ A.det.natAbs ≤ n.factorial * B ^ n ∧
      (∀ i, (A.det : ℚ) * x i = (Matrix.cramer A b i : ℚ)) ∧
      (∀ i, |Matrix.cramer A b i| ≤ (n.factorial * B ^ n : ℤ)) := by
  have hdet : A.det ≠ 0 := fun h0 =>
    hdetQ (by simpa [RingHom.mapMatrix_apply, h0] using ((Int.castRingHom ℚ).map_det A).symm)
  refine ⟨hdet, Int.ofNat_le.mp <| by
      simpa [Fintype.card_fin, nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hA,
    fun i => by
      simpa only [Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul] using
        (congrFun (Matrix.map_cramer_eq_det_smul (Int.castRingHom ℚ) hAx) i).symm,
    fun i => by simpa [Fintype.card_fin] using Matrix.abs_cramer_le hA hb i⟩

/-- Every vertex `v` with `S.EntryBound M` admits common denominator `Δ ≤ d! * M^d`. -/
theorem IntLPSystem.IsVertex.exists_common_den {S : IntLPSystem} {M : ℕ} {v : Fin S.numVars → ℚ}
    (hv : S.IsVertex v) (hM : S.EntryBound M) :
    ∃ (Δ : ℕ) (z : Fin S.numVars → ℤ),
      1 ≤ Δ ∧ Δ ≤ S.numVars.factorial * M ^ S.numVars ∧
      (∀ i : Fin S.numVars, (Δ : ℚ) * v i = (z i : ℚ)) ∧
      (∀ i : Fin S.numVars, |z i| ≤ (S.numVars.factorial * M ^ S.numVars : ℤ)) := by
  obtain ⟨σ, hσT, hσ_li⟩ :=
    Cslib.ForMathlib.Matrix.exists_basis_tightRows ((IntLPSystem.isVertex_iff_matrix S v).mp hv)
  obtain ⟨hM1, hM2⟩ := (IntLPSystem.entryBound_iff S M).mp hM
  let B : Matrix (Fin S.numVars) (Fin S.numVars) ℤ := S.matrix.submatrix σ id
  let bB : Fin S.numVars → ℤ := fun a => S.rows[(σ a).val].bound
  have hB_map : B.map (Int.castRingHom ℚ) = fun a => S.matrixQ (σ a) :=
    Matrix.ext fun a c => by simp [B, IntLPSystem.matrixQ_apply, IntLPSystem.matrix_apply]
  have hBv : B.map (Int.castRingHom ℚ) *ᵥ v = fun a => (Int.castRingHom ℚ) (bB a) :=
    funext fun a => hB_map ▸ by
      simpa [bB, mulVec, dotProduct, IntLPSystem.rhsQ_apply] using Matrix.mem_tightRows.mp (hσT a)
  obtain ⟨hdet, hdet_le, hcr, hcr_le⟩ := int_cramer_solution M B bB v
    (hB_map ▸ isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hσ_li)))
    hBv (fun a c => hM1 (σ a) c) (fun a => by simpa only [IntLPSystem.rhs_apply] using hM2 (σ a))
  refine ⟨B.det.natAbs, fun i => B.det.sign * Matrix.cramer B bB i, Int.natAbs_pos.mpr hdet,
    hdet_le, fun i => ?_, fun i => ?_⟩
  · rw [← Int.cast_natCast, (by exact_mod_cast (Int.sign_mul_self B.det).symm :
      ((B.det.natAbs : ℤ) : ℚ) = (B.det.sign : ℚ) * (B.det : ℚ)), mul_assoc, hcr i, Int.cast_mul]
  · rw [abs_mul, Int.abs_eq_natAbs, Int.natAbs_sign_of_ne_zero hdet, Nat.cast_one, one_mul]
    exact hcr_le i

/-- Homogeneous `(d + 1) × (d + 1)` determinant lower bound for a nonsingular vertex simplex. -/
theorem abs_edgeMatrix_det_ge {S : IntLPSystem} {M_ent : ℕ} (hM : S.EntryBound M_ent)
    {v : Fin (S.numVars + 1) → Fin S.numVars → ℚ} (hv : ∀ k, S.IsVertex (v k))
    (hdet : (Matrix.of fun i j : Fin S.numVars => v j.succ i - v 0 i).det ≠ 0) :
    0 < ((S.numVars.factorial * M_ent ^ S.numVars : ℕ) : ℚ) ^ (S.numVars + 1) ∧
      1 / ((S.numVars.factorial * M_ent ^ S.numVars : ℕ) : ℚ) ^ (S.numVars + 1) ≤
        |(Matrix.of fun i j : Fin S.numVars => v j.succ i - v 0 i).det| := by
  choose Δ z hΔ_pos hΔ_le hzv _ using fun k => (hv k).exists_common_den hM
  let H : Matrix (Fin (S.numVars + 1)) (Fin (S.numVars + 1)) ℚ :=
    Matrix.of fun t => Fin.cons 1 (v t)
  let Hint : Matrix (Fin (S.numVars + 1)) (Fin (S.numVars + 1)) ℤ :=
    Matrix.of fun t => Fin.cons (Δ t : ℤ) (z t)
  let E : Matrix (Fin (S.numVars + 1)) (Fin (S.numVars + 1)) ℚ :=
    Matrix.of fun a b => if a = b then 1 else if b = 0 then -1 else 0
  have hE_det : E.det = 1 := by
    simp [Matrix.det_of_isLowerTriangular E fun i j hij => by
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [E, ne_of_lt hij', show j ≠ 0 from fun h => absurd (h ▸ hij') (Nat.not_lt_zero _)], E]
  have hEH : E * H = Matrix.of (Fin.cons (Fin.cons (1 : ℚ) (v 0)) fun i =>
      Fin.cons 0 fun j => v i.succ j - v 0 j) := Matrix.ext fun a b => by
    cases a using Fin.cases with
    | zero =>
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk => by simp [E, hk, Ne.symm hk])
        (by simp)]
      simp [E, H]
    | succ i =>
      rw [Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_eq_single i (fun k _ hk => by simp [E, Fin.succ_inj, Ne.symm hk]) (by simp)]
      refine Fin.cases (by simp [E, H, Fin.succ_ne_zero]) (fun j => ?_) b
      simp only [E, H, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
      ring
  have hH_det : H.det = (Matrix.of fun i j : Fin S.numVars => v j.succ i - v 0 i).det := by
    rw [← one_mul H.det, ← hE_det, ← Matrix.det_mul, hEH, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact (Matrix.det_transpose _).symm
  have hHint_det : (Hint.det : ℚ) = (∏ t, (Δ t : ℚ)) *
      (Matrix.of fun i j : Fin S.numVars => v j.succ i - v 0 i).det := by
    rw [show (Hint.det : ℚ) = (Hint.map (Int.castRingHom ℚ)).det by
      simpa only [Int.coe_castRingHom, RingHom.mapMatrix_apply] using
        (Int.castRingHom ℚ).map_det Hint,
      show Hint.map (Int.castRingHom ℚ) = Matrix.diagonal (fun t => (Δ t : ℚ)) * H from
        Matrix.ext fun t => Fin.cases (by simp [Hint, H, Matrix.diagonal_mul])
          (fun j => by simp [Hint, H, Matrix.diagonal_mul, hzv]),
      Matrix.det_mul, Matrix.det_diagonal, hH_det]
  have hprod_pos : (0 : ℚ) < ∏ t, (Δ t : ℚ) :=
    Finset.prod_pos fun t _ => Nat.cast_pos.mpr (hΔ_pos t)
  have hQ_pos : (0 : ℚ) < ((S.numVars.factorial * M_ent ^ S.numVars : ℕ) : ℚ) ^ (S.numVars + 1) :=
    pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (hΔ_pos 0) (hΔ_le 0))) _
  have hprod_le : (∏ t : Fin (S.numVars + 1), (Δ t : ℚ)) ≤
      ((S.numVars.factorial * M_ent ^ S.numVars : ℕ) : ℚ) ^ (S.numVars + 1) := by
    exact_mod_cast (Finset.prod_le_prod fun t _ => hΔ_le t).trans_eq (by simp)
  have h1 : (1 : ℚ) ≤ (∏ t, (Δ t : ℚ)) *
      |(Matrix.of fun i j : Fin S.numVars => v j.succ i - v 0 i).det| := by
    rw [← abs_of_pos hprod_pos, ← abs_mul, ← hHint_det, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h0 =>
      mul_ne_zero hprod_pos.ne' hdet (by rw [← hHint_det, h0, Int.cast_zero])
  exact ⟨hQ_pos, (div_le_iff₀ hQ_pos).mpr <| by
    nlinarith [abs_nonneg (Matrix.of fun i j : Fin S.numVars => v j.succ i - v 0 i).det]⟩

/-- Leibniz/Hadamard upper bound on the edge-difference determinant from `|v k i| ≤ B`. -/
theorem abs_edgeMatrix_det_le {d : ℕ} {v : Fin (d + 1) → Fin d → ℚ} {B : ℚ}
    (hB : ∀ k i, |v k i| ≤ B) :
    |(Matrix.of fun i j : Fin d => v j.succ i - v 0 i).det| ≤ (d.factorial : ℚ) * (2 * B) ^ d := by
  simpa [Fintype.card_fin, nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs)
    (A := Matrix.of fun i j : Fin d => v j.succ i - v 0 i) fun i j =>
      (abs_sub (v j.succ i) (v 0 i)).trans (by linarith [hB j.succ i, hB 0 i])

/-- Replacing vertex `j` by `v'` scales `|(edgeMatrix d v₀ vs).det|` by `|(M⁻¹(v' - v₀)) j|`. -/
theorem abs_det_edgeMatrix_set {d : ℕ} {v₀ v' : List ℚ} {vs : List (List ℚ)}
    (hvs_len : d ≤ vs.length) (hdet : (edgeMatrix d v₀ vs).det ≠ 0) (j : Fin d) :
    |(edgeMatrix d v₀ (vs.set j.val v')).det| =
      |((edgeMatrix d v₀ vs)⁻¹ *ᵥ (ofList d v' - ofList d v₀)) j| * |(edgeMatrix d v₀ vs).det| := by
  let M := edgeMatrix d v₀ vs
  let y : Fin d → ℚ := M⁻¹ *ᵥ (ofList d v' - ofList d v₀)
  have hMy : M *ᵥ y = ofList d v' - ofList d v₀ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hlen' : d ≤ (vs.set j.val v').length := List.length_set.symm ▸ hvs_len
  have hM'_eq : edgeMatrix d v₀ (vs.set j.val v') =
      M.updateCol j (fun i => ∑ l : Fin d, y l • M i l) := Matrix.ext fun i c => by
    by_cases hcj : c = j
    · subst hcj
      rw [Matrix.updateCol_self, show (∑ l : Fin d, y l • M i l) = (M *ᵥ y) i by
          simp [mulVec, dotProduct, mul_comm], hMy, edgeMatrix_apply,
        List.getD_eq_getElem _ [] (c.isLt.trans_le hlen'),
        List.getElem_set_self (c.isLt.trans_le hlen')]
      simp [ofList_apply]
    · rw [Matrix.updateCol_ne hcj, edgeMatrix_apply]
      dsimp only [M]
      rw [edgeMatrix_apply, List.getD_eq_getElem _ [] (c.isLt.trans_le hlen'),
        List.getD_eq_getElem vs [] (c.isLt.trans_le hvs_len),
        List.getElem_set_ne (Fin.val_ne_of_ne hcj).symm]
  rw [hM'_eq, Matrix.det_updateCol_sum, smul_eq_mul, abs_mul]

/-- Structural, vertex, and exact inverse spec for `(v₀, edgeTable d v₀ vs, Minv)`. -/
theorem fullSimplex_spec_of_vertices {S : IntLPSystem} {v₀ : List ℚ} {vs : List (List ℚ)}
    (hv₀_len : v₀.length = S.numVars) (hv₀ : S.IsVertex (ofList S.numVars v₀))
    (hvs_len : vs.length = S.numVars) (hvs : ∀ v ∈ vs, S.IsVertex (ofList S.numVars v))
    (hdet : (edgeMatrix S.numVars v₀ vs).det ≠ 0) :
    let d := S.numVars
    let M := edgeTable d v₀ vs
    let Minv := ratMatrixInvViaSolve M
    let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => M.entry i.val j.val
    let Ainv : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => Minv.entry i.val j.val
    v₀.length = d ∧ M.numRows = d ∧ M.numCols = d ∧ M.WellFormed ∧
      Minv.numRows = d ∧ Minv.numCols = d ∧ Minv.WellFormed ∧
      S.IsVertex (ofList d v₀) ∧
      (∀ j : Fin d, S.IsVertex (ofList d v₀ + fun i => M.entry i.val j.val)) ∧
      A.det ≠ 0 ∧ A * Ainv = 1 ∧ Ainv * A = 1 := by
  dsimp only
  have hA : (Matrix.of fun i j : Fin S.numVars => (edgeTable S.numVars v₀ vs).entry i.val j.val) =
      edgeMatrix S.numVars v₀ vs := Matrix.ext fun i j => edgeTable_entry v₀ vs i.isLt j.isLt
  have hAinv : (Matrix.of fun i j : Fin S.numVars =>
        (ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)).entry i.val j.val) =
      (edgeMatrix S.numVars v₀ vs)⁻¹ := Matrix.ext fun j i => edgeTable_inv_entry hdet j i
  refine ⟨hv₀_len, rfl, rfl, edgeTable_wellFormed _ _ _,
    rfl, rfl, RowTable.wellFormed_tabulate _ _ _, hv₀, fun j => ?_, hA ▸ hdet,
    hA ▸ hAinv ▸ Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    hA ▸ hAinv ▸ Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)⟩
  have hcol : ofList S.numVars v₀ +
      (fun i : Fin S.numVars => (edgeTable S.numVars v₀ vs).entry i.val j.val) =
      ofList S.numVars (vs[j.val]'(hvs_len.symm ▸ j.isLt)) := funext fun i => by
    rw [Pi.add_apply, edgeTable_entry v₀ vs i.isLt j.isLt, ofList_apply, ofList_apply,
      List.getD_eq_getElem vs [] (hvs_len.symm ▸ j.isLt)]
    ring
  exact hcol ▸ hvs _ (List.getElem_mem (hvs_len.symm ▸ j.isLt))

private theorem edgeMatrix_inv_cramer_bound {S : IntLPSystem} {M_ent : ℕ} (hM : S.EntryBound M_ent)
    {v₀ : List ℚ} {vs : List (List ℚ)} (hv₀ : S.IsVertex (ofList S.numVars v₀))
    (hvs_len : vs.length = S.numVars) (hvs : ∀ v ∈ vs, S.IsVertex (ofList S.numVars v))
    (hdet : (edgeMatrix S.numVars v₀ vs).det ≠ 0) (j i : Fin S.numVars) :
    let Q := S.numVars.factorial * M_ent ^ S.numVars
    ((ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)).entry j.val i.val).num.natAbs ≤
        S.numVars.factorial * (2 * Q ^ 2) ^ S.numVars ∧
      ((ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)).entry j.val i.val).den ≤
        S.numVars.factorial * (2 * Q ^ 2) ^ S.numVars := by
  intro Q
  let v : Fin S.numVars → Fin S.numVars → ℚ :=
    fun a => ofList S.numVars (vs[a.val]'(hvs_len.symm ▸ a.isLt))
  obtain ⟨Δ₀, z₀, hΔ₀, hΔ₀_le, hz₀, hz₀_le⟩ := hv₀.exists_common_den hM
  choose Δ z hΔ hΔ_le hz hz_le using fun a : Fin S.numVars =>
    (hvs _ (List.getElem_mem (hvs_len.symm ▸ a.isLt)) : S.IsVertex (v a)).exists_common_den hM
  let Dmat : Matrix (Fin S.numVars) (Fin S.numVars) ℤ :=
    Matrix.of fun a b => (Δ₀ : ℤ) * z a b - (Δ a : ℤ) * z₀ b
  let rhs : Fin S.numVars → ℤ := Pi.single j ((Δ₀ * Δ j : ℕ) : ℤ)
  have hscaled : Dmat.map (Int.castRingHom ℚ) =
      Matrix.diagonal (fun a => (Δ₀ : ℚ) * (Δ a : ℚ)) * (edgeMatrix S.numVars v₀ vs)ᵀ :=
    Matrix.ext fun a b => by
      rw [edgeMatrix_of_vertices hvs_len]
      simp only [Matrix.map_apply, Int.coe_castRingHom, Dmat, Matrix.of_apply, Int.cast_sub,
        Int.cast_mul, Int.cast_natCast, Matrix.diagonal_mul, Matrix.transpose_apply, ← hz a b,
        ← hz₀ b]
      ring
  have hDy : Dmat.map (Int.castRingHom ℚ) *ᵥ (fun b => (edgeMatrix S.numVars v₀ vs)⁻¹ j b) =
      fun a => (Int.castRingHom ℚ) (rhs a) := by
    rw [hscaled, ← mulVec_mulVec]
    ext a
    have hinv := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)) j) a
    rw [Matrix.mulVec_diagonal, show ((edgeMatrix S.numVars v₀ vs)ᵀ *ᵥ
        fun b => (edgeMatrix S.numVars v₀ vs)⁻¹ j b) a = if j = a then 1 else 0 by
      simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply]
        at hinv ⊢
      rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _, hinv]]
    by_cases haj : a = j <;> simp [rhs, haj, Ne.symm]
  obtain ⟨hD_ne, hD_le, hcr, hcr_le⟩ := int_cramer_solution (2 * Q ^ 2) Dmat rhs
    (fun b => (edgeMatrix S.numVars v₀ vs)⁻¹ j b)
    (by rw [hscaled, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
        exact mul_ne_zero (Finset.prod_pos fun a _ =>
          mul_pos (Nat.cast_pos.mpr hΔ₀) (Nat.cast_pos.mpr (hΔ a))).ne' hdet)
    hDy (fun a b => abs_int_diff_le (Q := Q) hΔ₀_le (hΔ_le a) (hz_le a b) (hz₀_le b))
    (fun a => by
      by_cases haj : a = j
      · subst haj
        have h2 : Δ₀ * Δ a ≤ Q * Q := Nat.mul_le_mul hΔ₀_le (hΔ_le a)
        simpa only [rhs, Pi.single_eq_same, Int.abs_natCast] using
          Int.ofNat_le.mpr (show Δ₀ * Δ a ≤ 2 * Q ^ 2 by nlinarith)
      · simp [rhs, haj])
  rw [show (ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)).entry j.val i.val =
      Rat.divInt (Matrix.cramer Dmat rhs i) Dmat.det by
    rw [edgeTable_inv_entry hdet j i, Rat.divInt_eq_div,
      eq_div_iff (Int.cast_ne_zero.mpr hD_ne), mul_comm, hcr i]]
  exact ⟨(Rat.natAbs_num_divInt_le _ _ hD_ne).trans (by
      exact_mod_cast (Int.abs_eq_natAbs _ ▸ hcr_le i)),
    (Rat.den_divInt_le _ _ hD_ne).trans hD_le⟩

/-- Combined `O(d^2 log(d M))` entry bounds for `v₀`, `edgeTable d v₀ vs`, and its inverse. -/
theorem fullSimplex_entry_bounds {S : IntLPSystem} {M_ent : ℕ} (hM : S.EntryBound M_ent)
    {v₀ : List ℚ} {vs : List (List ℚ)} (hv₀ : S.IsVertex (ofList S.numVars v₀))
    (hvs_len : vs.length = S.numVars) (hvs : ∀ v ∈ vs, S.IsVertex (ofList S.numVars v))
    (hdet : (edgeMatrix S.numVars v₀ vs).det ≠ 0) :
    let d := S.numVars
    let Q := d.factorial * M_ent ^ d
    let M := edgeTable d v₀ vs
    let Minv := ratMatrixInvViaSolve M
    (∀ i : Fin d, (v₀.getD i.val 0).num.natAbs ≤ Q ∧ (v₀.getD i.val 0).den ≤ Q) ∧
      (∀ i j : Fin d, (M.entry i.val j.val).num.natAbs ≤ 2 * Q ^ 2 ∧
        (M.entry i.val j.val).den ≤ Q ^ 2) ∧
      (∀ j i : Fin d, (Minv.entry j.val i.val).num.natAbs ≤ d.factorial * (2 * Q ^ 2) ^ d ∧
        (Minv.entry j.val i.val).den ≤ d.factorial * (2 * Q ^ 2) ^ d) := by
  dsimp only
  refine ⟨fun i => by simpa [ofList_apply] using hv₀.cramer_bound hM i, fun i j => ?_,
    fun j i => edgeMatrix_inv_cramer_bound hM hv₀ hvs_len hvs hdet j i⟩
  have h1 := hv₀.cramer_bound hM i
  have hj : j.val < vs.length := hvs_len.symm ▸ j.isLt
  have h2 := (hvs _ (List.getElem_mem hj)).cramer_bound hM i
  rw [show (edgeTable S.numVars v₀ vs).entry i.val j.val =
      ofList S.numVars (vs[j.val]'hj) i - ofList S.numVars v₀ i by
    rw [edgeTable_entry v₀ vs i.isLt j.isLt, ofList_apply, ofList_apply,
      List.getD_eq_getElem vs [] hj]]
  exact ⟨(Rat.natAbs_num_sub_le _ _).trans <|
      (Nat.add_le_add (Nat.mul_le_mul h2.1 h1.2) (Nat.mul_le_mul h1.1 h2.2)).trans_eq (by ring),
    (Rat.den_sub_le _ _).trans ((Nat.mul_le_mul h2.2 h1.2).trans_eq (sq _).symm)⟩

/-- LP-duality transfer of `|c ⬝ᵥ (x - v₀)| ≤ B` from `ℚ` to any linearly ordered field `K`. -/
theorem IntLPSystem.lift_abs_dotProduct_sub_le (S : IntLPSystem) (c v₀ : Fin S.numVars → ℚ)
    {B : ℚ} (hbd : ∀ z, S.Satisfies z → |c ⬝ᵥ (z - v₀)| ≤ B)
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : Fin S.numVars → K}
    (hx : S.matrix.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (S.rhs i : K)) :
    |(fun j => (c j : K)) ⬝ᵥ (x - fun j => (v₀ j : K))| ≤ (B : K) := by
  have hdual {y : Fin S.rows.length → ℚ} (hy0 : 0 ≤ y) :
      (fun j => ((y ᵥ* S.matrixQ) j : K)) ⬝ᵥ x ≤ ((y ⬝ᵥ S.rhsQ : ℚ) : K) := by
    rw [show (fun j => ((y ᵥ* S.matrixQ) j : K)) =
        (fun i => (y i : K)) ᵥ* S.matrix.map (Int.cast : ℤ → K) from funext fun j => by
      simp [vecMul, dotProduct, Matrix.map_apply, IntLPSystem.matrixQ_apply,
        IntLPSystem.matrix_apply], ← Matrix.dotProduct_mulVec]
    simpa [dotProduct, IntLPSystem.rhsQ_apply, IntLPSystem.rhs_apply] using
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (Rat.cast_nonneg.mpr (hy0 i))
  by_cases hP : ∃ z, S.Satisfies z
  · have hlift (d : Fin S.numVars → ℚ) (α : ℚ) (hα : ∀ z, S.Satisfies z → d ⬝ᵥ z ≤ α) :
        (fun j => (d j : K)) ⬝ᵥ x ≤ (α : K) := by
      obtain ⟨y, hy0, hyA, hyb⟩ := Matrix.exists_dual_le_of_forall_le S.matrixQ S.rhsQ d α
        (let ⟨z, hz⟩ := hP; ⟨z, (IntLPSystem.satisfies_iff_mulVec_le S z).mp hz⟩)
        (fun z hz => hα z ((IntLPSystem.satisfies_iff_mulVec_le S z).mpr hz))
      exact (hyA ▸ hdual hy0).trans (Rat.cast_le.mpr hyb)
    have hup := hlift c (B + c ⬝ᵥ v₀) fun z hz => by
      linarith [(abs_le.mp (hbd z hz)).2, dotProduct_sub c z v₀]
    have hlo := hlift (-c) (B - c ⬝ᵥ v₀) fun z hz => by
      linarith [(abs_le.mp (hbd z hz)).1, dotProduct_sub c z v₀, neg_dotProduct c z]
    rw [show (fun j => ((-c) j : K)) ⬝ᵥ x = -((fun j => (c j : K)) ⬝ᵥ x) by
      simp [dotProduct, ← Finset.sum_neg_distrib]] at hlo
    rw [show (fun j => (c j : K)) ⬝ᵥ (x - fun j => (v₀ j : K)) =
        (fun j => (c j : K)) ⬝ᵥ x - ((c ⬝ᵥ v₀ : ℚ) : K) by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib], abs_le]
    push_cast at hup hlo
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff S.matrixQ S.rhsQ).mp
      fun ⟨z, hz⟩ => hP ⟨z, (IntLPSystem.satisfies_iff_mulVec_le S z).mpr hz⟩
    exact absurd (by simpa [hyA] using hdual hy0)
      (not_le_of_gt (by simpa using Rat.cast_lt (K := K).mpr hyb))

/-! ### 4. Primitive kernel vector specification and Bareiss entry bound -/

private theorem foldl_gcd_eq (init : ℕ) (l : List ℤ) :
    l.foldl (fun g z => Nat.gcd g z.natAbs) init =
      Nat.gcd init (l.foldl (fun g z => Nat.gcd g z.natAbs) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons z zs ih => rw [List.foldl_cons, List.foldl_cons, Nat.gcd_zero_left, ih, ih z.natAbs,
      Nat.gcd_assoc]

private theorem intListGcd_eq_finset_gcd (d : ℕ) (l : List ℤ) (hl : l.length = d) :
    intListGcd l = Finset.univ.gcd (fun j : Fin d => (l.getD j.val 0).natAbs) := by
  induction l generalizing d with
  | nil => exact hl ▸ by simp [intListGcd]
  | cons z zs ih =>
    cases d with
    | zero => simp at hl
    | succ d' =>
      rw [intListGcd, List.foldl_cons, Nat.gcd_zero_left, foldl_gcd_eq, ← intListGcd,
        ih d' (by simpa using hl), Fin.univ_succ, Finset.gcd_cons, Finset.map_eq_image,
        Finset.gcd_image]
      rfl

private theorem normalizeIntVec_spec {d : ℕ} {l : List ℤ} (hl : l.length = d)
    (hne : ∃ j : Fin d, l.getD j.val 0 ≠ 0) :
    1 ≤ intListGcd l ∧ IsPrimitiveIntList d (normalizeIntVec l) ∧
      ∀ j : Fin d, l.getD j.val 0 = (intListGcd l : ℤ) * (normalizeIntVec l).getD j.val 0 := by
  have hg_pos : 1 ≤ intListGcd l := Nat.pos_of_ne_zero fun hg0 => by
    obtain ⟨j, hj⟩ := hne
    exact hj (Int.natAbs_eq_zero.mp
      ((Finset.gcd_eq_zero_iff.mp (intListGcd_eq_finset_gcd d l hl ▸ hg0)) j (Finset.mem_univ j)))
  have hg_ne : intListGcd l ≠ 0 := Nat.ne_of_gt hg_pos
  have hmul (j : Fin d) :
      l.getD j.val 0 = (intListGcd l : ℤ) * (normalizeIntVec l).getD j.val 0 := by
    have hj : j.val < l.length := hl.symm ▸ j.isLt
    have hdvd : intListGcd l ∣ (l[j.val]).natAbs :=
      intListGcd_eq_finset_gcd d l hl ▸ List.getD_eq_getElem l 0 hj ▸
        Finset.gcd_dvd (f := fun k : Fin d => (l.getD k.val 0).natAbs) (Finset.mem_univ j)
    rw [List.getD_eq_getElem l 0 hj, normalizeIntVec, ite_eq_right hg_ne,
      List.getD_eq_getElem _ 0 (by simpa using hj), List.getElem_map]
    exact (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hdvd)).symm
  refine ⟨hg_pos, ⟨by simp [normalizeIntVec, hg_ne, hl], (Nat.mul_left_cancel hg_pos <| by
    have habs (j : Fin d) :
        (l.getD j.val 0).natAbs = intListGcd l * ((normalizeIntVec l).getD j.val 0).natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs (hmul j)
    simpa only [← habs, ← intListGcd_eq_finset_gcd d l hl, normalize_eq, mul_one] using
      Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin d))) (a := intListGcd l)
        (f := fun j : Fin d => ((normalizeIntVec l).getD j.val 0).natAbs)).symm⟩, hmul⟩

private theorem kernelVec_basic {M : RatTable} (hlt : M.numRows < M.numCols) :
    let st := bareissElim (clearDenoms M)
    let q := (ratKernelBasis M).headD []
    q.length = M.numCols ∧ ofList M.numCols q ≠ 0 ∧ M.toMatrix *ᵥ ofList M.numCols q = 0 ∧
      ∃ j₀ : Fin M.numCols, j₀.val ∉ st.pivotCols ∧ q = buildKernelVec st j₀.val := by
  intro st q
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  obtain ⟨-, -, -, -, hrank, -, -, -, -, -, hklen, hkli, hkspan⟩ := rationalElim_spec M
  have hker_pos : 0 < (ratKernelBasis M).length := by
    have h1 : (ratKernelBasis M).length = M.numCols - M.toMatrix.rank := hrank ▸ hklen
    have := Matrix.rank_le_height M.toMatrix
    omega
  obtain ⟨q₀, qs, hcons⟩ := List.exists_cons_of_length_pos hker_pos
  have hq0 : q = (ratKernelBasis M)[0]'hker_pos := by simp [q, hcons]
  have hnp_pos : 0 < (computeNonPivotCols M.numCols st.pivotCols).length := by
    simpa [ratKernelBasis, rationalElim, st] using hker_pos
  let j₀ : Fin M.numCols := ⟨(computeNonPivotCols M.numCols st.pivotCols)[0]'hnp_pos, by
    simpa [computeNonPivotCols] using (List.mem_filter.mp (List.getElem_mem hnp_pos)).1⟩
  have hq_build : q = buildKernelVec st j₀.val :=
    hq0.trans (List.getElem_map (buildKernelVec st) (i := 0) (h := by simpa using hnp_pos))
  refine ⟨by
      rw [hq_build, buildKernelVec, List.length_map, List.length_range, hinv.dims.2]
      rfl,
    fun h0 => hkli.ne_zero ⟨0, hker_pos⟩ (funext fun j =>
      (ofList_apply M.numCols _ _).symm.trans (hq0 ▸ congrFun h0 ⟨j.val, j.isLt⟩)),
    ?_, j₀, by simpa [j₀, computeNonPivotCols] using
      (List.mem_filter.mp (List.getElem_mem hnp_pos)).2, hq_build⟩
  have hmem : (fun j : Fin M.numCols => (rationalElim M).kernelBasis[0].getD j.val 0) ∈
      LinearMap.ker M.toMatrix.mulVecLin := hkspan ▸ Submodule.subset_span ⟨⟨0, hker_pos⟩, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
  exact (funext fun j => by rw [hq0, ofList_apply] : ofList M.numCols q = _) ▸ hmem

private theorem primitiveKernelVec_scaled_eq {M : RatTable} (hlt : M.numRows < M.numCols) :
    let q := (ratKernelBasis M).headD []
    let g := intListGcd (scaledIntList M.numCols q)
    1 ≤ g ∧ IsPrimitiveIntList M.numCols (primitiveKernelVec M) ∧
      ∀ j : Fin M.numCols, (g : ℤ) * (primitiveKernelVec M).getD j.val 0 =
        scaledIntCoord (ratListLcm q) (q.getD j.val 0) := by
  intro q g
  obtain ⟨-, hq_ne, -, -⟩ := kernelVec_basic hlt
  have hget (j : Fin M.numCols) : (scaledIntList M.numCols q).getD j.val 0 =
      scaledIntCoord (ratListLcm q) (q.getD j.val 0) := by
    rw [scaledIntList, List.getD_eq_getElem _ 0 (by simp [j.isLt]), List.getElem_map,
      List.getElem_range]
  have hc_ne : ∃ j : Fin M.numCols, (scaledIntList M.numCols q).getD j.val 0 ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hq_ne
    refine ⟨j, fun h0 => mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ratListLcm_pos q))) hj ?_⟩
    rw [ofList_apply, ← scaledIntCoord_cast_lcm, ← hget j, h0, Int.cast_zero]
  obtain ⟨hg_pos, hprim, hmul⟩ := normalizeIntVec_spec (by simp [scaledIntList]) hc_ne
  exact ⟨hg_pos, hprim, fun j => (hmul j).symm.trans (hget j)⟩

private theorem primitiveKernelVec_spec {M : RatTable} (hlt : M.numRows < M.numCols) :
    IsPrimitiveIntList M.numCols (primitiveKernelVec M) ∧
      M.toMatrix *ᵥ objVec M.numCols (primitiveKernelVec M) = 0 := by
  obtain ⟨-, -, hq_ker, -⟩ := kernelVec_basic hlt
  obtain ⟨hg_pos, hprim, hsc⟩ := primitiveKernelVec_scaled_eq hlt
  refine ⟨hprim, funext fun i => ?_⟩
  let q := (ratKernelBasis M).headD []
  have hscale : (intListGcd (scaledIntList M.numCols q) : ℚ) *
        (M.toMatrix *ᵥ objVec M.numCols (primitiveKernelVec M)) i =
      (ratListLcm q : ℚ) * (M.toMatrix *ᵥ ofList M.numCols q) i := by
    simp only [mulVec, dotProduct, Finset.mul_sum, objVec_apply, ofList_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (intListGcd (scaledIntList M.numCols q) : ℚ) *
        ((primitiveKernelVec M).getD j.val 0 : ℚ) = (ratListLcm q : ℚ) * q.getD j.val 0 :=
      (show _ = (scaledIntCoord (ratListLcm q) (q.getD j.val 0) : ℚ) by
        exact_mod_cast hsc j).trans (scaledIntCoord_cast_lcm q j.val)
    rw [mul_left_comm (intListGcd (scaledIntList M.numCols q) : ℚ), hj]
    ring
  rw [congrFun hq_ker i, Pi.zero_apply, mul_zero] at hscale
  exact (mul_eq_zero.mp hscale).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos))

private theorem primitiveKernelVec_entry_bound {M : RatTable} {B : ℕ} (hlt : M.numRows < M.numCols)
    (hM : ∀ (a : Fin M.numRows) (c : Fin M.numCols),
      (M.entry a.val c.val).den = 1 ∧ |(M.entry a.val c.val).num| ≤ (B : ℤ)) (j : Fin M.numCols) :
    |(primitiveKernelVec M).getD j.val 0| ≤ (M.numCols.factorial * (B + 1) ^ M.numCols : ℤ) := by
  let st := bareissElim (clearDenoms M)
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  obtain ⟨hq_len, -, -, j₀, -, hq_build⟩ := kernelVec_basic hlt
  have hbd := bareissInv_entry_bound hinv (B := B) fun a c => by
    have hrp : rowDenomProd (normalizedRatRow M a.val) = 1 := le_antisymm
      ((rowDenomProd_le_pow (b := 0) fun r hr => let ⟨k, hk, h⟩ := List.mem_map.mp hr
        h ▸ (hM ⟨a.val, a.isLt⟩ ⟨k, List.mem_range.mp hk⟩).1.le).trans_eq (by simp))
      (rowDenomProd_pos _)
    rw [RowTable.toMatrix_apply, RowTable.entry]
    simp only [clearDenoms, List.getD_map_range _ [] (show a.val < M.numRows from a.isLt)]
    rw [clearRow, hrp]
    simpa [normalizedRatRow, List.getElem?_range (show c.val < M.numCols from c.isLt),
      (hM ⟨a.val, a.isLt⟩ ⟨c.val, c.isLt⟩).1] using (hM ⟨a.val, a.isLt⟩ ⟨c.val, c.isLt⟩).2
  have hu (c : Fin M.numCols) : ∃ uc : ℤ,
      (st.pivotDet : ℚ) * ofList M.numCols ((ratKernelBasis M).headD []) c = (uc : ℚ) ∧
        |uc| ≤ (stageEntryBound M.numRows M.numCols B : ℤ) := by
    rw [hq_build, ofList_apply, buildKernelVec, List.getD_map_range _ 0 (hinv.dims.2.symm ▸ c.isLt)]
    cases hf : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c.val) with
    | some p => exact ⟨-st.table.entry p.1 j₀.val, by
        simpa [Rat.divInt_eq_div] using mul_div_cancel₀ (-st.table.entry p.1 j₀.val : ℚ)
          (Int.cast_ne_zero.mpr hinv.pivotDet_ne_zero),
        (abs_neg _).trans_le (hbd.1 ⟨p.1, hinv.row_lt p.1
          (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1⟩ j₀)⟩
    | none => exact if hcj : c = j₀ then ⟨st.pivotDet, by simp [hcj], hbd.2⟩
        else ⟨0, by simp [hcj, Fin.val_inj], by positivity⟩
  choose u hu_eq hu_le using hu
  obtain ⟨hg_pos, -, hsc⟩ := primitiveKernelVec_scaled_eq hlt
  exact (((le_mul_of_one_le_left (abs_nonneg _) (Int.ofNat_le.mpr hg_pos)).trans_eq
    (by rw [← Int.abs_natCast, ← abs_mul, hsc j])).trans <|
    ((ratListLcm_scaled_bound hq_len.le hinv.pivotDet_ne_zero hu_eq).2 j).trans (hu_le j)).trans <|
    Int.ofNat_le.mpr <| Nat.mul_le_mul (Nat.factorial_le (by omega))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

/-! ### 5. Initial affine-basis builder (`buildSimplex`) and specifications -/

private def ratIntDot (d : ℕ) (w : List ℤ) (v : List ℚ) : ℚ :=
  Mathlib.Tactic.Matrix.ListMatrix.dotProduct d (w.map (Int.cast : ℤ → ℚ)) v

private theorem ratIntDot_eq_dotProduct (d : ℕ) (w : List ℤ) (v : List ℚ) :
    ratIntDot d w v = objVec d w ⬝ᵥ ofList d v := by
  rw [ratIntDot, Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq]
  exact congrArg (· ⬝ᵥ ofList d v) (funext fun j => by
    simp only [ofList_apply, objVec_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[j.val]? <;> simp)

private abbrev diffInt (v₀ v : List ℚ) (j : ℕ) : ℤ :=
  (ratListLcm v₀ : ℤ) * scaledIntCoord (ratListLcm v) (v.getD j 0) -
    (ratListLcm v : ℤ) * scaledIntCoord (ratListLcm v₀) (v₀.getD j 0)

private abbrev diffTable (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) : RatTable :=
  ⟨vs.length, d, vs.map fun v => (List.range d).map fun j => (diffInt v₀ v j : ℚ)⟩

private theorem diffTable_entry_int (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ))
    {i j : ℕ} (hi : i < vs.length) (hj : j < d) :
    (diffTable d v₀ vs).entry i j = (diffInt v₀ vs[i] j : ℚ) := by
  simp only [RowTable.entry, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.getElem?_range hj]

private theorem diffTable_entry (d : ℕ) (v₀ : List ℚ) (vs : List (List ℚ))
    {i j : ℕ} (hi : i < vs.length) (hj : j < d) :
    (diffTable d v₀ vs).entry i j =
      ((ratListLcm v₀ : ℚ) * (ratListLcm vs[i] : ℚ)) * (vs[i].getD j 0 - v₀.getD j 0) := by
  rw [diffTable_entry_int d v₀ vs hi hj]
  simp only [diffInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, scaledIntCoord_cast_lcm]
  ring

private def buildStep (S : IntLPSystem) (cap : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) :
    List (List ℚ) :=
  if S.numVars ≤ vs.length then vs
  else
    let w := primitiveKernelVec (diffTable S.numVars v₀ vs)
    let val₀ := ratIntDot S.numVars w v₀
    match lpExtremeProbe S w fun v =>
        vecWithinBits cap S.numVars v && decide (ratIntDot S.numVars w v ≠ val₀) with
    | some v => v :: vs
    | none => vs

/-- Initial affine-basis builder returning `.empty`, `.hyperplane w rhs`, or `.fullSimplex`. -/
def buildSimplex (S : IntLPSystem) : SimplexRoundResult :=
  match lpFeasibleVertex S with
  | none => .empty
  | some v₀ =>
    let d := S.numVars
    let vs₀ := (buildStep S (vertBitCap S) v₀)^[d] []
    if vs₀.length = d then
      let M := edgeTable d v₀ vs₀
      .fullSimplex v₀ M (ratMatrixInvViaSolve M)
    else
      let w := primitiveKernelVec (diffTable d v₀ vs₀)
      .hyperplane w (ratIntDot d w v₀)

private theorem diffTable_kernel_orth {d : ℕ} (v₀ : List ℚ) (vs : List (List ℚ))
    (hlt : vs.length < d) :
    ∀ v ∈ vs, objVec d (primitiveKernelVec (diffTable d v₀ vs)) ⬝ᵥ
      (ofList d v - ofList d v₀) = 0 := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hfac : ((ratListLcm v₀ : ℚ) * (ratListLcm vs[i] : ℚ)) *
        (objVec d (primitiveKernelVec (diffTable d v₀ vs)) ⬝ᵥ (ofList d vs[i] - ofList d v₀)) =
      0 := (show _ = ((diffTable d v₀ vs).toMatrix *ᵥ
        objVec d (primitiveKernelVec (diffTable d v₀ vs))) ⟨i, hi⟩ by
    simp only [mulVec, dotProduct, Finset.mul_sum, Pi.sub_apply, objVec_apply, ofList_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RowTable.toMatrix_apply, diffTable_entry d v₀ vs hi j.isLt]
    ring).trans (congrFun (primitiveKernelVec_spec (M := diffTable d v₀ vs) hlt).2 ⟨i, hi⟩)
  exact (mul_eq_zero.mp hfac).resolve_left <|
    mul_ne_zero (Nat.cast_pos.mpr (ratListLcm_pos v₀)).ne'
      (Nat.cast_pos.mpr (ratListLcm_pos vs[i])).ne'

private theorem linearIndependent_cons_of_orth {d : ℕ} {v₀ v : List ℚ} {vs : List (List ℚ)}
    {w : List ℤ}
    (hvs_li : LinearIndependent ℚ (fun i : Fin vs.length => ofList d vs[i.val] - ofList d v₀))
    (hworth : ∀ u ∈ vs, objVec d w ⬝ᵥ (ofList d u - ofList d v₀) = 0)
    (hneq : ratIntDot d w v ≠ ratIntDot d w v₀) :
    LinearIndependent ℚ (fun i : Fin (v :: vs).length =>
      ofList d (v :: vs)[i.val] - ofList d v₀) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  change ∑ i : Fin (vs.length + 1), c i • (ofList d (v :: vs)[i.val] - ofList d v₀) = 0 at hc
  have hdot : c 0 * (objVec d w ⬝ᵥ (ofList d v - ofList d v₀)) = 0 := by
    have h0 := congrArg (objVec d w ⬝ᵥ ·) hc
    rw [dotProduct_zero, dotProduct_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
      simp only [dotProduct_smul, smul_eq_mul, Fin.val_succ, List.getElem_cons_succ,
        hworth _ (List.getElem_mem i.isLt), mul_zero], add_zero] at h0
    simpa only [dotProduct_smul, smul_eq_mul, Fin.val_zero, List.getElem_cons_zero] using h0
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hdot).resolve_right <| by
    rw [dotProduct_sub, ← ratIntDot_eq_dotProduct, ← ratIntDot_eq_dotProduct]
    exact sub_ne_zero.mpr hneq
  refine Fin.cases hc0 fun i => ?_
  rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
  exact (Fintype.linearIndependent_iff.mp hvs_li) (fun i => c i.succ) hc i

private def BuildInv (S : IntLPSystem) (v₀ : List ℚ) (vs : List (List ℚ)) : Prop :=
  vs.length ≤ S.numVars ∧ (∀ v ∈ vs, v.length = S.numVars) ∧
    (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
    LinearIndependent ℚ (fun i : Fin vs.length =>
      ofList S.numVars vs[i.val] - ofList S.numVars v₀)

private theorem buildStep_spec {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} (hv₀ : S.IsVertex (ofList S.numVars v₀))
    {vs : List (List ℚ)} (hinv : BuildInv S v₀ vs) :
    let vs' := buildStep S (vertBitCap S) v₀ vs
    BuildInv S v₀ vs' ∧ (vs' = vs ∨ vs'.length = vs.length + 1) ∧
      (vs.length < S.numVars → vs' = vs →
        ∀ x, S.Satisfies x →
          objVec S.numVars (primitiveKernelVec (diffTable S.numVars v₀ vs)) ⬝ᵥ x =
            ratIntDot S.numVars (primitiveKernelVec (diffTable S.numVars v₀ vs)) v₀) := by
  dsimp only
  unfold buildStep
  split_ifs with hfull
  · exact ⟨hinv, Or.inl rfl, fun h => by omega⟩
  · have hlt : vs.length < S.numVars := Nat.lt_of_not_ge hfull
    dsimp only
    let w := primitiveKernelVec (diffTable S.numVars v₀ vs)
    cases hp : lpExtremeProbe S w (fun v => vecWithinBits (vertBitCap S) S.numVars v &&
        decide (ratIntDot S.numVars w v ≠ ratIntDot S.numVars w v₀)) with
    | some u =>
      obtain ⟨hok, hsrc⟩ := lpExtremeProbe_eq_some hp
      have hker := hB.mulVec_eq_zero ⟨ofList S.numVars v₀, hv₀.satisfies⟩
      have huv : u.length = S.numVars ∧ S.IsVertex (ofList S.numVars u) := hsrc.elim
        (fun h => ⟨(lpMaxVertex_of_eq_some hker h).1, (lpMaxVertex_of_eq_some hker h).2.1⟩)
        (fun h => ⟨(lpMaxVertex_of_eq_some hker h).1, (lpMaxVertex_of_eq_some hker h).2.1⟩)
      exact ⟨⟨by simpa using hlt,
          fun v hv' => (List.mem_cons.mp hv').elim (· ▸ huv.1) (hinv.2.1 v),
          fun v hv' => (List.mem_cons.mp hv').elim (· ▸ huv.2) (hinv.2.2.1 v),
          linearIndependent_cons_of_orth hinv.2.2.2 (diffTable_kernel_orth v₀ vs hlt)
            (decide_eq_true_eq.mp (Bool.and_eq_true _ _ ▸ hok).2)⟩,
        Or.inr rfl, fun _ heq => by simpa using congrArg List.length heq⟩
    | none =>
      obtain ⟨vMax, vMin, hl1, hv1, hf1, ho1, hl2, hv2, hf2, ho2⟩ :=
        lpExtremeProbe_eq_none hB ⟨ofList S.numVars v₀, hv₀.satisfies⟩ hp
      simp only [vecWithinBits_of_isVertex hl1 hv1, vecWithinBits_of_isVertex hl2 hv2,
        Bool.true_and, decide_eq_false_iff_not, not_not] at hf1 hf2
      exact ⟨hinv, Or.inl rfl, fun _ _ x hx => le_antisymm
        ((ho1 x hx).trans_eq (by rw [← ratIntDot_eq_dotProduct, hf1]))
        ((show ratIntDot S.numVars w v₀ = objVec S.numVars w ⬝ᵥ ofList S.numVars vMin by
          rw [← ratIntDot_eq_dotProduct, hf2]).trans_le (ho2 x hx))⟩

private theorem buildStep_iterate_spec {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} (hv₀ : S.IsVertex (ofList S.numVars v₀)) (n : ℕ) (hn : n ≤ S.numVars) :
    let vs := (buildStep S (vertBitCap S) v₀)^[n] []
    BuildInv S v₀ vs ∧ (vs.length = n ∨ buildStep S (vertBitCap S) v₀ vs = vs) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, BuildInv, List.length_nil]
    exact ⟨⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, linearIndependent_empty_type⟩, Or.inl trivial⟩
  | succ k ih =>
    obtain ⟨hinv, hlen_or⟩ := ih (Nat.le_of_succ_le hn)
    simp only [Function.iterate_succ_apply']
    obtain ⟨hinv', hstep_or, _⟩ := buildStep_spec hB hv₀ hinv
    exact ⟨hinv', hlen_or.elim (fun hlk => hstep_or.elim
      (fun heq => Or.inr (by rw [heq, heq])) (fun hinc => Or.inl (by omega)))
      (fun hfix => Or.inr (by rw [hfix, hfix]))⟩

private theorem buildSimplex_unpack_hyperplane {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {w : List ℤ} {rhs : ℚ} (hres : buildSimplex S = .hyperplane w rhs) :
    ∃ (v₀ : List ℚ) (vs : List (List ℚ)),
      v₀.length = S.numVars ∧ S.IsVertex (ofList S.numVars v₀) ∧ vs.length < S.numVars ∧
      (∀ v ∈ vs, v.length = S.numVars) ∧ (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
      w = primitiveKernelVec (diffTable S.numVars v₀ vs) ∧ rhs = ratIntDot S.numVars w v₀ ∧
      ∀ x, S.Satisfies x → objVec S.numVars w ⬝ᵥ x = rhs := by
  unfold buildSimplex at hres
  cases hv₀ : lpFeasibleVertex S with
  | none => simp [hv₀] at hres
  | some v₀ =>
    obtain ⟨hv₀_len, hv₀_vert⟩ :=
      lpFeasibleVertex_of_eq_some (hB.mulVec_eq_zero ⟨_, (lpFeasibleVertex_satisfies hv₀).2⟩) hv₀
    simp only [hv₀] at hres
    set vs := (buildStep S (vertBitCap S) v₀)^[S.numVars] []
    obtain ⟨hinv, hlen_or⟩ := buildStep_iterate_spec hB hv₀_vert S.numVars le_rfl
    split_ifs at hres with hfull
    obtain ⟨rfl, rfl⟩ := SimplexRoundResult.hyperplane.inj hres
    exact ⟨v₀, vs, hv₀_len, hv₀_vert, Nat.lt_of_le_of_ne hinv.1 hfull, hinv.2.1, hinv.2.2.1, rfl,
      rfl, (buildStep_spec hB hv₀_vert hinv).2.2 (Nat.lt_of_le_of_ne hinv.1 hfull)
        (hlen_or.resolve_left hfull)⟩

private theorem buildSimplex_unpack_full {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {M Minv : RatTable} (hres : buildSimplex S = .fullSimplex v₀ M Minv) :
    ∃ vs : List (List ℚ),
      v₀.length = S.numVars ∧ S.IsVertex (ofList S.numVars v₀) ∧
      vs.length = S.numVars ∧ (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
      M = edgeTable S.numVars v₀ vs ∧ Minv = ratMatrixInvViaSolve M ∧
      (edgeMatrix S.numVars v₀ vs).det ≠ 0 := by
  unfold buildSimplex at hres
  cases hv₀ : lpFeasibleVertex S with
  | none => simp [hv₀] at hres
  | some v₀' =>
    obtain ⟨hv₀_len, hv₀_vert⟩ :=
      lpFeasibleVertex_of_eq_some (hB.mulVec_eq_zero ⟨_, (lpFeasibleVertex_satisfies hv₀).2⟩) hv₀
    simp only [hv₀] at hres
    set vs₀ := (buildStep S (vertBitCap S) v₀')^[S.numVars] []
    obtain ⟨hinv₀, -⟩ := buildStep_iterate_spec hB hv₀_vert S.numVars le_rfl
    split_ifs at hres with hfull
    obtain ⟨rfl, rfl, rfl⟩ := SimplexRoundResult.fullSimplex.inj hres
    refine ⟨vs₀, hv₀_len, hv₀_vert, hfull, hinv₀.2.2.1, rfl, rfl, ?_⟩
    rw [← Matrix.det_transpose, show (edgeMatrix S.numVars v₀' vs₀)ᵀ =
        Matrix.of fun j : Fin S.numVars =>
          ofList S.numVars (vs₀[j.val]'(hfull.symm ▸ j.isLt)) - ofList S.numVars v₀' from by
      rw [edgeMatrix_of_vertices hfull]
      rfl]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp
        (hinv₀.2.2.2.comp (finCongr hfull.symm) (finCongr hfull.symm).injective)))

/-- Unconditional emptiness characterization of `buildSimplex S`. -/
theorem buildSimplex_eq_empty_iff (S : IntLPSystem) :
    buildSimplex S = .empty ↔ ¬∃ x, S.Satisfies x := by
  rw [← lpFeasibleVertex_eq_none_iff S, buildSimplex]
  cases lpFeasibleVertex S with
  | none => simp
  | some _ =>
    dsimp only
    split_ifs <;> simp

/-- Hyperplane soundness of `buildSimplex S`: primitive normal `w` and exact equality on `P`. -/
theorem buildSimplex_hyperplane_spec {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {w : List ℤ} {rhs : ℚ} (hres : buildSimplex S = .hyperplane w rhs) :
    IsPrimitiveIntList S.numVars w ∧ ∀ x, S.Satisfies x → objVec S.numVars w ⬝ᵥ x = rhs := by
  obtain ⟨v₀, vs, -, -, hlt, -, -, rfl, rfl, heq⟩ := buildSimplex_unpack_hyperplane hB hres
  exact ⟨(primitiveKernelVec_spec (M := diffTable S.numVars v₀ vs) hlt).1, heq⟩

/-- Hyperplane soundness of `buildSimplex S` lifted over any linearly ordered field `K`. -/
theorem buildSimplex_hyperplane_over {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {w : List ℤ} {rhs : ℚ} (hres : buildSimplex S = .hyperplane w rhs)
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : Fin S.numVars → K}
    (hx : S.matrix.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (S.rhs i : K)) :
    (fun j : Fin S.numVars => (w.getD j.val 0 : K)) ⬝ᵥ x = (rhs : K) := by
  obtain ⟨v₀, vs, -, -, -, -, -, rfl, rfl, heq⟩ := buildSimplex_unpack_hyperplane hB hres
  have h0 := S.lift_abs_dotProduct_sub_le
    (objVec S.numVars (primitiveKernelVec (diffTable S.numVars v₀ vs))) (ofList S.numVars v₀)
    (B := 0) (fun z hz => by
      rw [dotProduct_sub, heq z hz, ← ratIntDot_eq_dotProduct, sub_self, abs_zero]) hx
  rw [Rat.cast_zero, abs_nonpos_iff, dotProduct_sub, sub_eq_zero] at h0
  simpa [dotProduct, ratIntDot_eq_dotProduct, objVec_apply, ofList_apply] using h0

/-- `O(d^2 log(d M))` entry bit-length bounds on `normal` and `rhs` for `buildSimplex S`. -/
theorem buildSimplex_hyperplane_bounds {S : IntLPSystem} {D : ℚ} {M_ent : ℕ}
    (hB : S.HasBoxBound D) (hM : S.EntryBound M_ent)
    {w : List ℤ} {rhs : ℚ} (hres : buildSimplex S = .hyperplane w rhs) :
    let d := S.numVars
    let Q := d.factorial * M_ent ^ d
    (∀ j : Fin d, |w.getD j.val 0| ≤ (d.factorial * (2 * Q ^ 2 + 1) ^ d : ℤ)) ∧
      rhs.num.natAbs ≤ d * d.factorial * (2 * Q ^ 2 + 1) ^ d * Q ∧ rhs.den ≤ Q := by
  intro d Q
  obtain ⟨v₀, vs, hv₀_len, hv₀, hlt, hvs_len, hvs, rfl, rfl, -⟩ :=
    buildSimplex_unpack_hyperplane hB hres
  have hlcm {v : List ℚ} (hl : v.length ≤ d) (hv : S.IsVertex (ofList d v)) :
      ratListLcm v ≤ Q ∧ ∀ k : Fin d, |scaledIntCoord (ratListLcm v) (v.getD k.val 0)| ≤ Q :=
    let ⟨Δ, z, hΔ, hΔ_le, hz, hz_le⟩ := hv.exists_common_den hM
    let ⟨hL, hbd⟩ := ratListLcm_scaled_bound hl (by omega) (by simpa using hz)
    ⟨(Int.natAbs_natCast Δ ▸ hL).trans hΔ_le, fun k => (hbd k).trans (hz_le k)⟩
  obtain ⟨hL₀_le, hL₀_bd⟩ := hlcm hv₀_len.le hv₀
  have hw_bd := primitiveKernelVec_entry_bound (M := diffTable d v₀ vs) (B := 2 * Q ^ 2) hlt
    fun a k =>
      let ⟨hLa_le, hLa_bd⟩ := hlcm (hvs_len _ (List.getElem_mem a.isLt)).le
        (hvs _ (List.getElem_mem a.isLt))
      diffTable_entry_int d v₀ vs a.isLt k.isLt ▸ ⟨Rat.den_intCast _,
        Rat.num_intCast _ ▸ abs_int_diff_le hL₀_le hLa_le (hLa_bd k) (hL₀_bd k)⟩
  let numInt : ℤ := ∑ j : Fin d, (primitiveKernelVec (diffTable d v₀ vs)).getD j.val 0 *
    scaledIntCoord (ratListLcm v₀) (v₀.getD j.val 0)
  have hL₀_ne : (ratListLcm v₀ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ratListLcm_pos v₀))
  have hrhs : ratIntDot d (primitiveKernelVec (diffTable d v₀ vs)) v₀ =
      Rat.divInt numInt (ratListLcm v₀) := by
    rw [ratIntDot_eq_dotProduct, Rat.divInt_eq_div, Int.cast_natCast,
      eq_div_iff (by exact_mod_cast hL₀_ne), mul_comm, dotProduct, Finset.mul_sum]
    simp only [numInt, Int.cast_sum, Int.cast_mul, objVec_apply, ofList_apply, mul_left_comm,
      scaledIntCoord_cast_lcm]
  refine ⟨hw_bd, hrhs ▸ (Rat.natAbs_num_divInt_le numInt _ hL₀_ne).trans (Int.ofNat_le.mp <|
      Int.abs_eq_natAbs _ ▸ (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ => (abs_mul _ _).trans_le
          (mul_le_mul (hw_bd j) (hL₀_bd j) (abs_nonneg _) (by positivity))).trans_eq <| by
          simp [Q, d]
          ring),
    hrhs ▸ by simpa using (Rat.den_divInt_le numInt _ hL₀_ne).trans hL₀_le⟩

/-- Structural, vertex, and exact inverse specification of `buildSimplex S = .fullSimplex ...`. -/
theorem buildSimplex_fullSimplex_spec {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {M Minv : RatTable} (hres : buildSimplex S = .fullSimplex v₀ M Minv) :
    let d := S.numVars
    let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => M.entry i.val j.val
    let Ainv : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => Minv.entry i.val j.val
    v₀.length = d ∧ M.numRows = d ∧ M.numCols = d ∧ M.WellFormed ∧
      Minv.numRows = d ∧ Minv.numCols = d ∧ Minv.WellFormed ∧
      S.IsVertex (ofList d v₀) ∧
      (∀ j : Fin d, S.IsVertex (ofList d v₀ + fun i => M.entry i.val j.val)) ∧
      A.det ≠ 0 ∧ A * Ainv = 1 ∧ Ainv * A = 1 := by
  obtain ⟨vs, hv₀_len, hv₀, hvs_len, hvs_vert, rfl, rfl, hdet⟩ := buildSimplex_unpack_full hB hres
  exact fullSimplex_spec_of_vertices hv₀_len hv₀ hvs_len hvs_vert hdet

/-- `O(d^2 log(d M))` entry bit-length bounds for `buildSimplex S = .fullSimplex v₀ M Minv`. -/
theorem buildSimplex_fullSimplex_bounds {S : IntLPSystem} {D : ℚ} {M_ent : ℕ}
    (hB : S.HasBoxBound D) (hM : S.EntryBound M_ent)
    {v₀ : List ℚ} {M Minv : RatTable} (hres : buildSimplex S = .fullSimplex v₀ M Minv) :
    let d := S.numVars
    let Q := d.factorial * M_ent ^ d
    (∀ i : Fin d, (v₀.getD i.val 0).num.natAbs ≤ Q ∧ (v₀.getD i.val 0).den ≤ Q) ∧
      (∀ i j : Fin d, (M.entry i.val j.val).num.natAbs ≤ 2 * Q ^ 2 ∧
        (M.entry i.val j.val).den ≤ Q ^ 2) ∧
      (∀ j i : Fin d, (Minv.entry j.val i.val).num.natAbs ≤ d.factorial * (2 * Q ^ 2) ^ d ∧
        (Minv.entry j.val i.val).den ≤ d.factorial * (2 * Q ^ 2) ^ d) := by
  obtain ⟨vs, -, hv₀, hvs_len, hvs_vert, rfl, rfl, hdet⟩ := buildSimplex_unpack_full hB hres
  exact fullSimplex_entry_bounds hM hv₀ hvs_len hvs_vert hdet

/-! ### 6. Multi-tape Turing machine polynomial-time certificates -/

section PolyTime

open scoped IntLPSystem Cslib.LinearAlgebra.RatTable SimplexRoundResult

attribute [local irreducible] encRat encIntBin encNat encUnary encLinearInequality
  IntLPSystem.enc RatTable.enc SimplexRoundResult.enc

variable {α : Type} {encIn : α ↪ List Bool}

private theorem length_encNat_le_of_le_two_pow {n k : ℕ} (h : n ≤ 2 ^ k) :
    (encNat n).length ≤ k + 1 :=
  (encNat_apply n ▸ Nat.size_eq_bits_len n ▸ Nat.size_le_size h).trans_eq (size_two_pow k)

/-- Bit-length bound on `encList encRat v` whenever `vecWithinBits cap d v = true`. -/
theorem length_encList_vecWithinBits {cap d : ℕ} {v : List ℚ}
    (hv : vecWithinBits cap d v = true) :
    (encList encRat v).length ≤ d * (2 * (3 * cap + 3) + 1) := by
  simp only [vecWithinBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  refine (length_encList_le encRat v (b := 3 * cap + 3) fun q hq => ?_).trans (by rw [hv.1])
  have := hv.2 q hq
  have := length_encRat q
  omega

@[local fun_prop]
private theorem nat_size_poly {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => (f a).size) encIn encUnary :=
  (length_bits.comp (natBits.comp hf)).of_enc_eq fun a =>
    congrArg encUnary (Nat.size_eq_bits_len (f a)).symm

/-- `vertBitCap` is unary-computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_vertBitCap {S : α → IntLPSystem}
    (hS : ComputableInPolyTime S encIn IntLPSystem.enc) :
    ComputableInPolyTime (fun a => vertBitCap (S a)) encIn encUnary := by
  dsimp only [vertBitCap]
  polytime

/-- `vecWithinBits` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_vecWithinBits {cap d : α → ℕ} {v : α → List ℚ}
    (hcap : ComputableInPolyTime cap encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun a => vecWithinBits (cap a) (d a) (v a)) encIn encBool := by
  dsimp only [vecWithinBits]
  polytime

/-- `edgeTable` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_edgeTable {d : α → ℕ} {v₀ : α → List ℚ} {vs : α → List (List ℚ)}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hv₀ : ComputableInPolyTime v₀ encIn (encList encRat))
    (hvs : ComputableInPolyTime vs encIn encRatMatrixRows) :
    ComputableInPolyTime (fun a => edgeTable (d a) (v₀ a) (vs a)) encIn RatTable.enc := by
  dsimp only [edgeTable, RowTable.tabulate]
  polytime

@[local fun_prop]
private theorem ratListLcm_poly {l : α → List ℚ}
    (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratListLcm (l a)) encIn encNat :=
  (foldl_inv (encA := encRat) (encB := encNat) id' (.const 1) (by polytime)
    (fun r acc => acc ∣ rowDenomProd r) (fun _ => one_dvd _)
    (fun _ _ _ hq hacc => Nat.lcm_dvd hacc (den_dvd_rowDenomProd hq))
    rowDenomProd_computableInPolyTime.polyBounded_length
    fun r _ h => length_encNat_mono (Nat.le_of_dvd (rowDenomProd_pos r) h)).comp hl

@[local fun_prop]
private theorem intListGcd_poly {l : α → List ℤ}
    (hl : ComputableInPolyTime l encIn (encList encIntBin)) :
    ComputableInPolyTime (fun a => intListGcd (l a)) encIn encNat :=
  (foldl_inv (encA := encIntBin) (encB := encNat) id' (.const 0) (by polytime)
    (fun l acc => acc ≤ 2 ^ (encList encIntBin l).length) (fun _ => Nat.zero_le _)
    (fun l acc z hz hacc => if hz0 : z.natAbs = 0 then by simpa [hz0] using hacc else
      (Nat.gcd_le_right acc (Nat.pos_of_ne_zero hz0)).trans ((Nat.lt_size_self _).le.trans
        (Nat.pow_le_pow_right (by omega) (by
          have := length_encIntBin z ▸ length_le_encList_of_mem encIntBin hz
          omega))))
    (PolyBounded.self.add (.const 1)) fun _ _ h => length_encNat_le_of_le_two_pow h).comp hl

@[local fun_prop]
private theorem scaledIntCoord_poly {L : α → ℕ} {q : α → ℚ}
    (hL : ComputableInPolyTime L encIn encNat) (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun a => scaledIntCoord (L a) (q a)) encIn encIntBin := by
  dsimp only [scaledIntCoord]
  polytime

@[local fun_prop]
private theorem primitiveKernelVec_poly {M : α → RatTable}
    (hM : ComputableInPolyTime M encIn RatTable.enc) :
    ComputableInPolyTime (fun a => primitiveKernelVec (M a)) encIn (encList encIntBin) := by
  dsimp only [primitiveKernelVec, normalizeIntVec, scaledIntList]
  polytime

/-- `lpExtremeProbe` is computable in polynomial time when its predicate `ok` is. -/
@[fun_prop]
theorem computableInPolyTime_lpExtremeProbe {S : α → IntLPSystem} {w : α → List ℤ}
    {ok : α → List ℚ → Bool} (hS : ComputableInPolyTime S encIn IntLPSystem.enc)
    (hw : ComputableInPolyTime w encIn (encList encIntBin))
    (hok : ComputableInPolyTime (fun p : α × List ℚ => ok p.1 p.2)
      (encProd encIn (encList encRat)) encBool) :
    ComputableInPolyTime (fun a => lpExtremeProbe (S a) (w a) (ok a)) encIn encOptRatVec := by
  dsimp only [lpExtremeProbe]
  option_match_to_elim
  polytime

@[local fun_prop]
private theorem buildStep_poly :
    ComputableInPolyTime
      (fun p : (IntLPSystem × List ℚ) × List (List ℚ) =>
        buildStep p.1.1 (vertBitCap p.1.1) p.1.2 p.2)
      (encProd (encProd IntLPSystem.enc (encList encRat)) encRatMatrixRows) encRatMatrixRows := by
  dsimp only [buildStep, ratIntDot]
  option_match_to_elim
  polytime

private theorem buildStep_preserves_cap (S : IntLPSystem) (cap : ℕ) (v₀ : List ℚ)
    (vs : List (List ℚ)) (hlen : vs.length ≤ S.numVars)
    (hcap : ∀ v ∈ vs, vecWithinBits cap S.numVars v = true) :
    (buildStep S cap v₀ vs).length ≤ S.numVars ∧
      ∀ v ∈ buildStep S cap v₀ vs, vecWithinBits cap S.numVars v = true := by
  dsimp only [buildStep]
  split_ifs with hfull
  · exact ⟨hlen, hcap⟩
  · cases hp : lpExtremeProbe S (primitiveKernelVec (diffTable S.numVars v₀ vs)) _ with
    | none => exact ⟨hlen, hcap⟩
    | some v => exact ⟨by simpa using Nat.lt_of_not_ge hfull, fun u hu =>
        (List.mem_cons.mp hu).elim
          (· ▸ (Bool.and_eq_true _ _ ▸ (lpExtremeProbe_eq_some hp).1).1) (hcap u)⟩

@[local fun_prop]
private theorem buildVertices_poly {S : α → IntLPSystem} {v₀ : α → List ℚ}
    (hS : ComputableInPolyTime S encIn IntLPSystem.enc)
    (hv₀ : ComputableInPolyTime v₀ encIn (encList encRat)) :
    ComputableInPolyTime
      (fun a => (buildStep (S a) (vertBitCap (S a)) (v₀ a))^[((S a).numVars)] [])
      encIn encRatMatrixRows := by
  let encP := encProd IntLPSystem.enc (encList encRat)
  have hpoly : PolyBounded (fun p : IntLPSystem × List ℚ => (encP p).length)
      (fun p => p.1.numVars * (2 * (p.1.numVars * (2 * (3 * vertBitCap p.1 + 3) + 1)) + 1)) := by
    have hL := PolyBounded.self.mono (size := fun p : IntLPSystem × List ℚ => (encP p).length)
      fun p => length_le_encProd_left _ _ p
    have hd := hL.mono fun p => IntLPSystem.numVars_le_length_enc p.1
    dsimp only [vertBitCap]
    growth_poly
  exact (iterateWith_spec (encPar := encP) (par := id) (count := fun p => p.1.numVars)
    (init := fun _ => []) (step := fun p vs => buildStep p.1 (vertBitCap p.1) p.2 vs)
    id' (by polytime) (by polytime) buildStep_poly
    (fun p _ vs => vs.length ≤ p.1.numVars ∧
      ∀ v ∈ vs, vecWithinBits (vertBitCap p.1) p.1.numVars v = true)
    (fun _ => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩)
    (fun p _ vs _ h => buildStep_preserves_cap p.1 (vertBitCap p.1) p.2 vs h.1 h.2)
    hpoly (fun p _ vs _ ⟨hlen, hcap⟩ => length_encList_le_mul (encList encRat) hlen
      fun v hv => length_encList_vecWithinBits (hcap v hv))).1.comp (hS.prod hv₀)

/-- `buildSimplex` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_buildSimplex :
    ComputableInPolyTime buildSimplex IntLPSystem.enc SimplexRoundResult.enc := by
  unfold buildSimplex
  dsimp only [ratIntDot]
  option_match_to_elim
  polytime

end PolyTime

end Cslib.Algorithms.IntegerProgramming
