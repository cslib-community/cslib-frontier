/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.RatModPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic polynomial-time Raz–Shpilka layered ABP PIT and equivalence over `ℚ`

This module certifies deterministic polynomial-time (`ComputableInPolyTime`) polynomial identity
testing and equivalence over the rational numbers `ℚ` for homogeneous layered non-commutative
arithmetic branching programs (`NoncommABP`), via modular prime-avoidance reductions using
`RazShpilkaPIT.RatModPolyTime`. General (unlayered) rational ABPs and rational non-commutative
formulas remain tracked in `#891`.

## Main definitions

* `Cslib.Circuits.Arithmetic.encRatMat`, `encRatMatList`, `encRatMatLayers`: framed binary
  rational matrix encodings via `encRat`.
* `Cslib.Circuits.Arithmetic.NoncommABPRatData`, `encNoncommABPRatData`,
  `NoncommABPRatPairData`, `encNoncommABPRatPairData`: serialized rational layered ABPs and pairs
  (unary structural fields via `encUnary`, binary rational weights via `encRat`).
* `Cslib.Circuits.Arithmetic.NoncommABPPITRat`, `NoncommABPEquivRat`,
  `razShpilkaRatDataIsZero`, `razShpilkaRatDataEquiv`: languages and polynomial-time deciders.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero_polyTime`: correctness and polynomial-time
  computability for rational layered non-commutative ABP PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv_polyTime`: correctness and polynomial-time
  computability for rational layered non-commutative ABP equivalence.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD ratDenCoprimeMod_polyTime ratModNat_polyTime
  rowDenCoprime_polyTime matDenCoprime_polyTime razShpilkaNatIsZero_polyTime

/-! ### Layered non-commutative ABP PIT and equivalence over `ℚ` -/

section LayeredRat

/-- Encoding of a rational matrix `List (List ℚ)` with binary entries via `encRat`. -/
abbrev encRatMat : List (List ℚ) ↪ List Bool :=
  encList (encList encRat)

/-- Encoding of a list of rational matrices `List (List (List ℚ))` via `encRatMat`. -/
abbrev encRatMatList : List (List (List ℚ)) ↪ List Bool :=
  encList encRatMat

/-- Encoding of layered rational transition weights `List (List (List (List ℚ)))` via
`encRatMatList`. -/
abbrev encRatMatLayers : List (List (List (List ℚ))) ↪ List Bool :=
  encList encRatMatList

/-- Serializable representation of a layered non-commutative ABP over `ℚ`. -/
structure NoncommABPRatData where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Homogeneous degree `d`. -/
  degree : ℕ
  /-- Layer widths `[w₀, …, w_d]`. -/
  widths : List ℕ
  /-- Layer-major rational transition matrices `weights[k][x][i][j]`. -/
  weights : List (List (List (List ℚ)))
  deriving Repr

/-- Encoding of `NoncommABPRatData`: structural `ℕ` fields (`numVars`, `degree`, `widths`) in
unary via `encUnary`, rational transition weights in binary via `encRat`. -/
enc_structure encNoncommABPRatData : NoncommABPRatData where
  numVars : encUnary,
  degree : encUnary,
  widths : (encList encUnary),
  weights : encRatMatLayers

/-- Serializable pair of layered non-commutative ABPs sharing `(numVars, degree)` over `ℚ`. -/
structure NoncommABPRatPairData where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Shared homogeneous degree `d`. -/
  degree : ℕ
  /-- Left ABP layer widths. -/
  lhsWidths : List ℕ
  /-- Left ABP rational transition matrices. -/
  lhsWeights : List (List (List (List ℚ)))
  /-- Right ABP layer widths. -/
  rhsWidths : List ℕ
  /-- Right ABP rational transition matrices. -/
  rhsWeights : List (List (List (List ℚ)))
  deriving Repr

/-- Encoding of `NoncommABPRatPairData`: structural `ℕ` fields in unary via `encUnary`, rational
transition weights in binary via `encRat`. -/
enc_structure encNoncommABPRatPairData : NoncommABPRatPairData where
  numVars : encUnary,
  degree : encUnary,
  lhsWidths : (encList encUnary),
  lhsWeights : encRatMatLayers,
  rhsWidths : (encList encUnary),
  rhsWeights : encRatMatLayers

private example (D : NoncommABPRatData) (P : NoncommABPRatPairData) :
    encNoncommABPRatData D =
      encProd encUnary (encProd encUnary (encProd (encList encUnary) encRatMatLayers))
        (D.numVars, D.degree, D.widths, D.weights) ∧
    encNoncommABPRatPairData P =
      encProd encUnary (encProd encUnary (encProd (encList encUnary)
        (encProd encRatMatLayers (encProd (encList encUnary) encRatMatLayers))))
        (P.numVars, P.degree, P.lhsWidths, P.lhsWeights, P.rhsWidths, P.rhsWeights) :=
  ⟨rfl, rfl⟩

attribute [local aesop safe apply (rule_sets := [PolyTime])] encNoncommABPRatData_mk_polyTime

/-- Layer width function of a serialized `NoncommABPRatData`, forcing source and sink widths `1`. -/
@[expose] def NoncommABPRatData.widthAt (D : NoncommABPRatData) (k : ℕ) : ℕ :=
  if k = 0 ∨ k = D.degree then 1 else D.widths.getD k 0

/-- Interpret a serialized `NoncommABPRatData` as a formal `NoncommABP ℚ (Fin D.numVars)
D.degree`. -/
@[expose] def NoncommABPRatData.toNoncommABP (D : NoncommABPRatData) :
    NoncommABP ℚ (Fin D.numVars) D.degree where
  width := D.widthAt
  width_zero := by simp [NoncommABPRatData.widthAt]
  width_deg := by simp [NoncommABPRatData.widthAt]
  weight k x := Matrix.of fun i j =>
    (((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0

/-- Dimension and boundary well-formedness predicate for `NoncommABPRatData`. -/
structure NoncommABPRatData.WellFormed (D : NoncommABPRatData) : Prop where
  /-- Width table has one entry for each layer `0, …, degree`. -/
  widths_length : D.widths.length = D.degree + 1
  /-- Source layer has width `1`. -/
  width_zero : D.widths.getD 0 0 = 1
  /-- Sink layer has width `1`. -/
  width_deg : D.widths.getD D.degree 0 = 1
  /-- Weight table has one transition layer per degree step. -/
  weights_length : D.weights.length = D.degree
  /-- Every layer `k < degree` has `numVars` matrices of shape `width k × width (k + 1)`. -/
  layer_shapes : ∀ k < D.degree,
    (D.weights.getD k []).length = D.numVars ∧
    ∀ x ∈ D.weights.getD k [],
      x.length = D.widths.getD k 0 ∧ ∀ r ∈ x, r.length = D.widths.getD (k + 1) 0

private def NoncommABPRatData.checkWellFormed (D : NoncommABPRatData) : Bool :=
  (D.widths.length == D.degree + 1) &&
  (D.widths.getD 0 0 == 1) &&
  (D.widths.getD D.degree 0 == 1) &&
  (D.weights.length == D.degree) &&
  (List.range D.degree).all fun k =>
    let wk := D.widths.getD k 0
    let wk1 := D.widths.getD (k + 1) 0
    let layer := D.weights.getD k []
    (layer.length == D.numVars) &&
    layer.all fun x => (x.length == wk) && x.all fun r => r.length == wk1

private theorem NoncommABPRatData.checkWellFormed_eq_true_iff (D : NoncommABPRatData) :
    D.checkWellFormed = true ↔ D.WellFormed := by
  dsimp only [NoncommABPRatData.checkWellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun h => ⟨⟨⟨⟨h.widths_length, h.width_zero⟩, h.width_deg⟩, h.weights_length⟩,
      h.layer_shapes⟩⟩

private theorem NoncommABPRatData.widthAt_eq {D : NoncommABPRatData} (hwf : D.WellFormed)
    (k : ℕ) : D.toNoncommABP.width k = D.widths.getD k 0 := by
  dsimp only [NoncommABPRatData.toNoncommABP, NoncommABPRatData.widthAt]
  split_ifs with h
  · rcases h with rfl | rfl
    · exact hwf.width_zero.symm
    · exact hwf.width_deg.symm
  · rfl

/-- Language of well-formed rational layered ABPs computing the zero polynomial in
`FreeAlgebra ℚ (Fin D.numVars)`. -/
@[expose] def NoncommABPPITRat : Set NoncommABPRatData :=
  { D | D.WellFormed ∧ D.toNoncommABP.polynomial = 0 }

/-- Left rational layered ABP of a pair. -/
abbrev NoncommABPRatPairData.lhs (P : NoncommABPRatPairData) : NoncommABPRatData :=
  ⟨P.numVars, P.degree, P.lhsWidths, P.lhsWeights⟩

/-- Right rational layered ABP of a pair. -/
abbrev NoncommABPRatPairData.rhs (P : NoncommABPRatPairData) : NoncommABPRatData :=
  ⟨P.numVars, P.degree, P.rhsWidths, P.rhsWeights⟩

/-- Language of well-formed rational layered ABP pairs computing the same polynomial over `ℚ`. -/
@[expose] def NoncommABPEquivRat : Set NoncommABPRatPairData :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial }

private abbrev NoncommABPRatData.toNoncommABPWith {R : Type*} [CommSemiring R] (f : ℚ → R)
    (D : NoncommABPRatData) : NoncommABP R (Fin D.numVars) D.degree where
  width := D.widthAt
  width_zero := D.toNoncommABP.width_zero
  width_deg := D.toNoncommABP.width_deg
  weight k x := Matrix.of fun i j =>
    f ((((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0)

private def NoncommABPRatData.checkDenCoprime (p : ℕ) (D : NoncommABPRatData) : Bool :=
  D.weights.all fun layer =>
    layer.all fun mat => mat.all fun row => row.all fun q => q.den % p != 0

private def NoncommABPRatData.reduceWeights (p : ℕ) (D : NoncommABPRatData) :
    List (List (List (List ℕ))) :=
  D.weights.map fun layer =>
    layer.map fun mat => mat.map fun row => row.map fun q => ratModNat p q

private def layeredCutoff (L : ℕ) : ℕ :=
  (6 * ((L + 1) ^ 3 + 1)) ^ 2 + 1

private def razShpilkaRatModStep (D : NoncommABPRatData) (p : ℕ) : Bool :=
  !(decide (Nat.Prime p) && D.checkDenCoprime p) ||
    razShpilkaNatIsZero p D.numVars D.degree D.widths (D.reduceWeights p)

/-- Deterministic polynomial-time PIT decider for `NoncommABPRatData` over `ℚ`. -/
def razShpilkaRatDataIsZero (D : NoncommABPRatData) : Bool :=
  D.checkWellFormed &&
  (List.range (layeredCutoff (encNoncommABPRatData D).length)).all fun p =>
    razShpilkaRatModStep D p

private theorem reduceWeights_entry (p : ℕ) (D : NoncommABPRatData) (k x l j : ℕ) :
    ((((D.reduceWeights p).getD k []).getD x []).getD l []).getD j 0 =
      ratModNat p ((((D.weights.getD k []).getD x []).getD l []).getD j 0) := by
  dsimp only [NoncommABPRatData.reduceWeights]
  rw [show ([] : List (List (List ℕ))) = [].map _ from rfl, List.getD_map,
    show ([] : List (List ℕ)) = [].map _ from rfl, List.getD_map,
    show ([] : List ℕ) = [].map _ from rfl, List.getD_map,
    ← ratModNat_zero p, List.getD_map]

private def NoncommABPRatData.entryList (D : NoncommABPRatData) : List ℚ :=
  D.weights.flatten.flatten.flatten

private theorem checkDenCoprime_layered_iff (p : ℕ) (D : NoncommABPRatData) :
    D.checkDenCoprime p = true ↔ ∀ q ∈ D.entryList, q.den % p ≠ 0 := by
  simp only [NoncommABPRatData.checkDenCoprime, NoncommABPRatData.entryList,
    List.all_eq_true, bne_iff_ne, ne_eq, List.mem_flatten]
  constructor
  · rintro h q ⟨row, ⟨mat, ⟨layer, hl, hm⟩, hr⟩, hq⟩
    exact h layer hl mat hm row hr q hq
  · intro h layer hl mat hm row hr q hq
    exact h q ⟨row, ⟨mat, ⟨layer, hl, hm⟩, hr⟩, hq⟩

private theorem layered_entry_mem_entryList {D : NoncommABPRatData} (hwf : D.WellFormed)
    {k : ℕ} (hk : k < D.degree) (x : Fin D.numVars)
    (i : Fin (D.widthAt k)) (j : Fin (D.widthAt (k + 1))) :
    ((((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0) ∈ D.entryList := by
  have hk_len : k < D.weights.length := hwf.weights_length.symm ▸ hk
  have hlayer := hwf.layer_shapes k hk
  have hx_len : x.val < (D.weights.getD k []).length := hlayer.1.symm ▸ x.isLt
  have hmat := hlayer.2 ((D.weights.getD k []).getD x.val []) (List.getD_mem [] hx_len)
  have hi_len : i.val < ((D.weights.getD k []).getD x.val []).length := by
    rw [hmat.1, ← D.widthAt_eq hwf k]
    exact i.isLt
  have hrow := hmat.2 (((D.weights.getD k []).getD x.val []).getD i.val [])
    (List.getD_mem [] hi_len)
  have hj_len : j.val < (((D.weights.getD k []).getD x.val []).getD i.val []).length := by
    rw [hrow, ← D.widthAt_eq hwf (k + 1)]
    exact j.isLt
  refine List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr
    ⟨_, List.getD_mem [] hk_len, List.getD_mem [] hx_len⟩, List.getD_mem [] hi_len⟩,
    List.getD_mem 0 hj_len⟩

private theorem layered_int_pre_map {R : Type*} [CommRing R] {D : NoncommABPRatData}
    (hwf : D.WellFormed) {S : ℕ} (f : ℚ → R)
    (hf : ∀ q ∈ D.entryList, (clearInt S q : R) = (S : R) * f q)
    {k : ℕ} (hk : k ≤ D.degree) (l : Fin (D.widthAt k)) :
    intFreeAlgebraMap R ((D.toNoncommABPWith (clearInt S)).pre k l) =
      algebraMap R (FreeAlgebra R (Fin D.numVars)) ((S : R) ^ k) *
        (D.toNoncommABPWith f).pre k l := by
  induction k with
  | zero =>
    rw [NoncommABP.pre_zero, NoncommABP.pre_zero, map_one, pow_zero, map_one, one_mul]
  | succ k ih =>
    rw [NoncommABP.pre_succ, NoncommABP.pre_succ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hedge : intFreeAlgebraMap R ((D.toNoncommABPWith (clearInt S)).edge k i l) =
        algebraMap R (FreeAlgebra R (Fin D.numVars)) (S : R) *
          (D.toNoncommABPWith f).edge k i l := by
      simp only [NoncommABP.edge, Matrix.of_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Algebra.smul_def, map_mul, intFreeAlgebraMap_algebraMap,
        show intFreeAlgebraMap R (ι ℤ x) = ι R x from FreeAlgebra.lift_ι_apply _ _,
        hf _ (layered_entry_mem_entryList hwf hk x i l), map_mul, Algebra.smul_def, mul_assoc]
    rw [map_mul, ih (Nat.le_of_succ_le hk) i, hedge, pow_succ, map_mul, mul_assoc,
      ← mul_assoc ((D.toNoncommABPWith f).pre k i), ← Algebra.commutes (S : R), mul_assoc,
      mul_assoc]

private theorem layered_int_pre_natAbs_le {D : NoncommABPRatData} (hwf : D.WellFormed)
    {S M W : ℕ} (hS_dvd : ∀ q ∈ D.entryList, q.den ∣ S)
    (hM : ∀ q ∈ D.entryList, q.num.natAbs ≤ M)
    (hW : ∀ k ≤ D.degree, D.widthAt k ≤ W) :
    ∀ k ≤ D.degree, ∀ (w : FreeMonoid (Fin D.numVars)) (l : Fin (D.widthAt k)),
      (coeff w ((D.toNoncommABPWith (clearInt S)).pre k l)).natAbs ≤ (W * S * M) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ w l
    rw [NoncommABP.pre_zero, coeff_one, pow_zero]
    by_cases hw : (1 : FreeMonoid (Fin D.numVars)) = w <;> simp [hw]
  | succ k ih =>
    intro hkd w l
    by_cases hlen : w.toList.length = k + 1
    · obtain ⟨v, hv⟩ := FreeMonoid.exists_ofFn_eq w hlen
      rw [← hv, (Fin.snoc_init_self v).symm, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
      refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
        S * M * (W * S * M) ^ k) fun i _ => ?_).trans ?_)
      · rw [Int.natAbs_mul]
        have hq := layered_entry_mem_entryList hwf hkd (v (Fin.last k)) i l
        exact (Nat.mul_le_mul (ih (Nat.le_of_succ_le hkd) _ i)
          (clearInt_spec (hS_dvd _ hq) (hM _ hq)).2.1).trans (le_of_eq (mul_comm _ _))
      · rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, pow_succ']
        exact (Nat.mul_le_mul_right _ (hW k (Nat.le_of_succ_le hkd))).trans (le_of_eq (by ring))
    · simp [((D.toNoncommABPWith (clearInt S)).isHomogeneous_pre (k + 1) l).coeff_eq_zero hlen]

private theorem layered_clearing_witness {D : NoncommABPRatData} (hwf : D.WellFormed)
    (w : FreeMonoid (Fin D.numVars)) :
    ∃ z : ℤ,
      ((listDenProd D.entryList) ^ D.degree : ℚ) * coeff w D.toNoncommABP.polynomial = (z : ℚ) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ listDenProd D.entryList →
        (z : ZMod p) =
          (listDenProd D.entryList : ZMod p) ^ D.degree *
            coeff w (D.toNoncommABPWith (ratToZMod p)).polynomial) ∧
      listDenProd D.entryList * z.natAbs < 2 ^ ((encNoncommABPRatData D).length + 1) ^ 3 := by
  set L := (encNoncommABPRatData D).length
  have hentry_len : (encList encRat D.entryList).length ≤ L :=
    (length_encList_flatten_le encRat _).trans <|
      (length_encList_flatten_le (encList encRat) _).trans <|
        (length_encList_flatten_le (encList (encList encRat)) _).trans <| by
          enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields,
            encRatMatLayers, encRatMatList, encRatMat]
  set S := listDenProd D.entryList
  obtain ⟨_, hS_dvd, hM⟩ := entryList_clearing_setup (L := L)
    fun q hq => (length_le_encList_of_mem encRat hq).trans hentry_len
  have hW : ∀ k ≤ D.degree, D.widthAt k ≤ L + 1 := fun k _ =>
    (D.widthAt_eq hwf k ▸ getD_nat_le_length_encList_unary D.widths k).trans
      (by enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields])
  set sink : Fin (D.widthAt D.degree) := ⟨0, by simp [NoncommABPRatData.widthAt]⟩
  have hmap : ∀ (R : Type) [CommRing R] (f : ℚ → R),
      (∀ q ∈ D.entryList, (clearInt S q : R) = (S : R) * f q) →
      ((coeff w (D.toNoncommABPWith (clearInt S)).polynomial : ℤ) : R) =
        (S : R) ^ D.degree * coeff w (D.toNoncommABPWith f).polynomial := fun R _ f hf => by
    have h := congrArg (coeff w) (layered_int_pre_map hwf f hf le_rfl sink)
    rwa [coeff_intFreeAlgebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul,
      ← NoncommABP.polynomial_eq_pre_deg, ← NoncommABP.polynomial_eq_pre_deg] at h
  have hS_pow : S ≤ 2 ^ (L * L) :=
    (listDenProd_le_two_pow fun q hq => (length_le_encList_of_mem encRat hq).trans hentry_len).trans
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right L ((length_le_length_encList encRat D.entryList).trans hentry_len)))
  have hstep : (L + 1) * S * 2 ^ L ≤ 2 ^ ((L + 1) ^ 2) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le hS_pow) le_rfl).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hz_pow : (coeff w (D.toNoncommABPWith (clearInt S)).polynomial).natAbs ≤
      2 ^ (L * (L + 1) ^ 2) := by
    rw [NoncommABP.polynomial_eq_pre_deg]
    refine (layered_int_pre_natAbs_le hwf hS_dvd (fun q hq => (hM q hq).1) hW
      D.degree le_rfl w sink).trans ((Nat.pow_le_pow_left hstep _).trans ?_)
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _
      (by enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields]))
  refine ⟨coeff w (D.toNoncommABPWith (clearInt S)).polynomial,
    (hmap ℚ id fun q hq => (clearInt_spec (hS_dvd q hq) (hM q hq).1).1.symm).symm,
    fun p _ hpS => hmap (ZMod p) (ratToZMod p) fun q hq =>
      (clearInt_spec (hS_dvd q hq) (hM q hq).1).2.2 p hpS,
    ((Nat.mul_le_mul hS_pow hz_pow).trans (le_of_eq (pow_add 2 _ _).symm)).trans_lt
      (Nat.pow_lt_pow_right (by omega) (by nlinarith))⟩

private theorem razShpilkaRatDataIsZero_correct (D : NoncommABPRatData) (hwf : D.WellFormed) :
    (∀ p, p < layeredCutoff (encNoncommABPRatData D).length → p.Prime →
      D.checkDenCoprime p = true →
      razShpilkaNatIsZero p D.numVars D.degree D.widths (D.reduceWeights p) = true) ↔
    D.toNoncommABP.polynomial = 0 :=
  rat_pit_iff_of_clearing_witness D.toNoncommABP.polynomial
    (fun p => (D.toNoncommABPWith (ratToZMod p)).polynomial)
    (fun p => razShpilkaNatIsZero p D.numVars D.degree D.widths (D.reduceWeights p))
    D.checkDenCoprime (listDenProd D.entryList) (listDenProd_pos D.entryList)
    (fun p hp => (checkDenCoprime_layered_iff p D).trans
      (@not_dvd_listDenProd_iff p ⟨hp⟩ D.entryList).symm)
    (fun p _ hcop => by
      rw [razShpilkaNatIsZero_eq (A := D.toNoncommABPWith (ratToZMod p)) D.widths
        (D.reduceWeights p) (fun k _ => D.widthAt_eq hwf k) (fun k hk x l j => by
          rw [reduceWeights_entry]
          exact natCast_ratModNat
            ((checkDenCoprime_layered_iff p D).mp hcop _
              (layered_entry_mem_entryList hwf hk x l j)))]
      change (razShpilkaLayerAt (D.toNoncommABPWith (ratToZMod p)) D.degree).1.isEmpty = true ↔ _
      exact (razShpilka_inv _ _).pivots_isEmpty_iff_polynomial_eq_zero)
    (layered_clearing_witness hwf)

/-- Correctness of `razShpilkaRatDataIsZero`: returns `true` iff `D ∈ NoncommABPPITRat`. -/
theorem razShpilkaRatDataIsZero_eq_true_iff (D : NoncommABPRatData) :
    razShpilkaRatDataIsZero D = true ↔ D ∈ NoncommABPPITRat := by
  dsimp only [razShpilkaRatDataIsZero, razShpilkaRatModStep, NoncommABPPITRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, D.checkWellFormed_eq_true_iff, rat_all_primes_eq_true_iff]
  exact and_congr_right (razShpilkaRatDataIsZero_correct D)

@[local fun_prop]
private theorem checkDenCoprime_layered_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {D : α → NoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encNoncommABPRatData) :
    ComputableInPolyTime (fun z => (D z).checkDenCoprime (p z)) encIn encBool := by
  unfold NoncommABPRatData.checkDenCoprime
  polytime

@[local fun_prop]
private theorem razShpilkaRatModStep_polyTime :
    ComputableInPolyTime (fun q : NoncommABPRatData × ℕ => razShpilkaRatModStep q.1 q.2)
      (encProd encNoncommABPRatData encUnary) encBool :=
  bool_or.comp ((bool_not.comp (bool_and.comp
    ((unary_decide_prime.comp (snd encNoncommABPRatData encUnary)).prod (by polytime)))).prod
    (by polytime [NoncommABPRatData.reduceWeights]))

/-- Polynomial-time computability of `razShpilkaRatDataIsZero`. -/
theorem razShpilkaRatDataIsZero_polyTime :
    ComputableInPolyTime razShpilkaRatDataIsZero encNoncommABPRatData encBool := by
  have hlen := encoding_length encNoncommABPRatData
  have hcut : ComputableInPolyTime
      (fun D => layeredCutoff (encNoncommABPRatData D).length)
      encNoncommABPRatData encUnary := by
    polytime [layeredCutoff]
  polytime [razShpilkaRatDataIsZero, NoncommABPRatData.checkWellFormed]

private def NoncommABPRatPairData.subWidthAt (P : NoncommABPRatPairData) (k : ℕ) : ℕ :=
  if (k == 0) || (k == P.degree) then 1 else P.lhsWidths.getD k 0 + P.rhsWidths.getD k 0

private def NoncommABPRatPairData.subEntryZero (P : NoncommABPRatPairData) (x i j : ℕ) : ℚ :=
  let wA1 := P.lhsWidths.getD 1 0
  let valA := (((P.lhsWeights.getD 0 []).getD x []).getD i []).getD j 0
  if P.degree == 1 then
    valA - (((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD 0 0
  else if j < wA1 then valA
  else -(((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD (j - wA1) 0

private def NoncommABPRatPairData.subEntryPos (P : NoncommABPRatPairData) (k x i j : ℕ) : ℚ :=
  let wA := P.lhsWidths.getD k 0
  let wA1 := P.lhsWidths.getD (k + 1) 0
  let valA := (((P.lhsWeights.getD k []).getD x []).getD i []).getD j 0
  let valB := (((P.rhsWeights.getD k []).getD x []).getD (i - wA) []).getD
    (if k + 1 == P.degree then 0 else j - wA1) 0
  if k + 1 == P.degree then if i < wA then valA else valB
  else if i < wA then if j < wA1 then valA else 0
  else if j < wA1 then 0 else valB

private def NoncommABPRatPairData.subEntry (P : NoncommABPRatPairData) (k x i j : ℕ) : ℚ :=
  if k == 0 then P.subEntryZero x i j else P.subEntryPos k x i j

private def NoncommABPRatPairData.subDataWidths (P : NoncommABPRatPairData) : List ℕ :=
  (List.range (P.degree + 1)).map P.subWidthAt

private def NoncommABPRatPairData.subDataWeights (P : NoncommABPRatPairData) :
    List (List (List (List ℚ))) :=
  (List.range P.degree).map fun k =>
    (List.range P.numVars).map fun x =>
      (List.range (P.subWidthAt k)).map fun i =>
        (List.range (P.subWidthAt (k + 1))).map fun j => P.subEntry k x i j

private abbrev NoncommABPRatPairData.subData (P : NoncommABPRatPairData) : NoncommABPRatData :=
  ⟨P.numVars, P.degree, P.subDataWidths, P.subDataWeights⟩

/-- Deterministic polynomial-time equivalence decider for `NoncommABPRatPairData` over `ℚ`. -/
def razShpilkaRatDataEquiv (P : NoncommABPRatPairData) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    if P.degree == 0 then true else razShpilkaRatDataIsZero P.subData

private theorem subDataRat_wellFormed (P : NoncommABPRatPairData) : P.subData.WellFormed := by
  refine ⟨by simp [NoncommABPRatPairData.subDataWidths], ?_, ?_,
    by simp [NoncommABPRatPairData.subDataWeights], fun k hk => ?_⟩
  · simp [NoncommABPRatPairData.subDataWidths, NoncommABPRatPairData.subWidthAt]
  · simp [NoncommABPRatPairData.subDataWidths, NoncommABPRatPairData.subWidthAt]
  · have hk' : k < P.degree := hk
    dsimp only [NoncommABPRatPairData.subDataWidths, NoncommABPRatPairData.subDataWeights]
    rw [getD_range_map_lt _ _ hk', getD_range_map_lt _ _ (Nat.lt_succ_of_le hk'.le),
      getD_range_map_lt _ _ (Nat.succ_lt_succ hk')]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp

private theorem polynomial_subDataRat {P : NoncommABPRatPairData} (hd : 1 ≤ P.degree)
    (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed) :
    P.subData.toNoncommABP.polynomial =
      (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).polynomial := by
  have hsub_wf := subDataRat_wellFormed P
  have hw_dat : ∀ m ≤ P.degree, P.subData.toNoncommABP.width m = P.subWidthAt m := fun m hm =>
    (P.subData.widthAt_eq hsub_wf m).trans (getD_range_map_lt _ _ (Nat.lt_succ_of_le hm))
  refine noncommABP_polynomial_eq_of_eq_on P.subData.toNoncommABP
    (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd) (fun m hm => ?_)
    (fun k hk x l hlD _ j hjD _ => ?_)
  · rw [hw_dat m hm, NoncommABP.sub_width, P.lhs.widthAt_eq hL m, P.rhs.widthAt_eq hR m]
    dsimp only [NoncommABPRatPairData.subWidthAt]
    by_cases hm0 : m = 0 <;> by_cases hmd : m = P.degree <;> simp [hm0, hmd]
  · have hk' : k < P.degree := hk
    have hx' : x.val < P.numVars := x.isLt
    have hk_w : P.subData.toNoncommABP.weight k x ⟨l, hlD⟩ ⟨j, hjD⟩ = P.subEntry k x.val l j := by
      change (((P.subDataWeights.getD k []).getD x.val []).getD l []).getD j 0 = _
      dsimp only [NoncommABPRatPairData.subDataWeights]
      rw [getD_range_map_lt _ _ hk', getD_range_map_lt _ _ hx',
        getD_range_map_lt _ _ (hw_dat k hk'.le ▸ hlD),
        getD_range_map_lt _ _ (hw_dat (k + 1) hk' ▸ hjD)]
    rw [hk_w]
    by_cases hk0 : k = 0
    · subst hk0
      obtain rfl : l = 0 := Nat.lt_one_iff.mp
        (by simpa [NoncommABPRatPairData.subWidthAt, hw_dat 0 (Nat.zero_le _)] using hlD)
      by_cases hd1 : P.degree = 1
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp
          (by simpa [NoncommABPRatPairData.subWidthAt, hd1, hw_dat 1 hk'] using hjD)
        rw [NoncommABP.sub_weight_zero_of_deg_eq_one _ _ hd hd1]
        dsimp only [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryZero,
          NoncommABPRatData.toNoncommABP, Matrix.of_apply, Fin.cast]
        simp [hd1]
      · rw [NoncommABP.sub_weight_zero_of_deg_ne_one _ _ hd hd1]
        dsimp only [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryZero,
          NoncommABPRatData.toNoncommABP, Matrix.of_apply]
        simp [beq_false_of_ne hd1, Ne.symm hd1, NoncommABPRatData.widthAt]
    · by_cases hkd : k + 1 = P.degree
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp (by
          rw [hw_dat (k + 1) hk'] at hjD
          simpa [NoncommABPRatPairData.subWidthAt, hkd] using hjD)
        rw [NoncommABP.sub_weight_last _ _ hd hk0 hkd]
        dsimp only [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryPos,
          NoncommABPRatData.toNoncommABP, Matrix.of_apply, Fin.cast]
        simp [beq_false_of_ne hk0, hk0, hkd, Nat.ne_of_lt hk', NoncommABPRatData.widthAt]
      · rw [NoncommABP.sub_weight_mid _ _ hd hk0 (Nat.lt_of_le_of_ne hk' hkd)]
        dsimp only [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryPos,
          NoncommABPRatData.toNoncommABP, Matrix.of_apply]
        simp [beq_false_of_ne hk0, beq_false_of_ne hkd, hk0, hkd, Nat.ne_of_lt hk',
          NoncommABPRatData.widthAt]

/-- Correctness of `razShpilkaRatDataEquiv`: returns `true` iff `P ∈ NoncommABPEquivRat`. -/
theorem razShpilkaRatDataEquiv_eq_true_iff (P : NoncommABPRatPairData) :
    razShpilkaRatDataEquiv P = true ↔ P ∈ NoncommABPEquivRat := by
  dsimp only [razShpilkaRatDataEquiv, NoncommABPEquivRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff]
  by_cases hd0 : P.degree = 0
  · simp only [hd0, beq_self_eq_true, ↓reduceIte, and_true]
    have hpoly : ∀ C : NoncommABPRatData, C.degree = 0 → C.toNoncommABP.polynomial = 1 := by
      rintro ⟨n, d, ws, wts⟩ hC0
      dsimp only at hC0
      subst hC0
      rw [NoncommABP.polynomial_eq_pre_deg, NoncommABP.pre_zero]
    exact ⟨fun ⟨hL, hR⟩ => ⟨hL, hR, (hpoly P.lhs hd0).trans (hpoly P.rhs hd0).symm⟩,
      fun ⟨hL, hR, _⟩ => ⟨hL, hR⟩⟩
  · have hd1 : 1 ≤ P.degree := Nat.pos_of_ne_zero hd0
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte,
      razShpilkaRatDataIsZero_eq_true_iff]
    refine ⟨fun ⟨⟨hL, hR⟩, _, hzero⟩ =>
      ⟨hL, hR, by rwa [polynomial_subDataRat hd1 hL hR, polynomial_sub, sub_eq_zero] at hzero⟩,
      fun ⟨hL, hR, heq⟩ => ⟨⟨hL, hR⟩, subDataRat_wellFormed P,
        by rwa [polynomial_subDataRat hd1 hL hR, polynomial_sub, sub_eq_zero]⟩⟩

@[local fun_prop]
private theorem subWidthAt_polyTime {α : Type} {encIn : α ↪ List Bool}
    {P : α → NoncommABPRatPairData} {k : α → ℕ}
    (hP : ComputableInPolyTime P encIn encNoncommABPRatPairData)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subWidthAt (k z)) encIn encUnary := by
  polytime [NoncommABPRatPairData.subWidthAt]

@[local fun_prop]
private theorem subEntry_polyTime {α : Type} {encIn : α ↪ List Bool}
    {P : α → NoncommABPRatPairData} {k x i j : α → ℕ}
    (hP : ComputableInPolyTime P encIn encNoncommABPRatPairData)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subEntry (k z) (x z) (i z) (j z)) encIn encRat := by
  polytime [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryZero,
    NoncommABPRatPairData.subEntryPos]

/-- Polynomial-time computability of `razShpilkaRatDataEquiv`. -/
theorem razShpilkaRatDataEquiv_polyTime :
    ComputableInPolyTime razShpilkaRatDataEquiv encNoncommABPRatPairData encBool := by
  have h1 : ComputableInPolyTime (fun P : NoncommABPRatPairData => P.lhs.checkWellFormed)
      encNoncommABPRatPairData encBool := by
    polytime [NoncommABPRatPairData.lhs, NoncommABPRatData.checkWellFormed]
  have h2 : ComputableInPolyTime (fun P : NoncommABPRatPairData => P.rhs.checkWellFormed)
      encNoncommABPRatPairData encBool := by
    polytime [NoncommABPRatPairData.rhs, NoncommABPRatData.checkWellFormed]
  have his := razShpilkaRatDataIsZero_polyTime.comp (by
    polytime [NoncommABPRatPairData.subData, NoncommABPRatPairData.subDataWidths,
      NoncommABPRatPairData.subDataWeights] :
      ComputableInPolyTime NoncommABPRatPairData.subData
        encNoncommABPRatPairData encNoncommABPRatData)
  have hfun : (fun P : NoncommABPRatPairData =>
      if P.degree == 0 then true else razShpilkaRatDataIsZero P.subData) =
      fun P => (P.degree == 0) || razShpilkaRatDataIsZero P.subData :=
    funext fun P => by cases P.degree == 0 <;> simp
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod (hfun ▸ bool_or.comp ((by
    polytime : ComputableInPolyTime (fun P : NoncommABPRatPairData => P.degree == 0)
      encNoncommABPRatPairData encBool).prod his)))

end LayeredRat

end Cslib.Circuits.Arithmetic
