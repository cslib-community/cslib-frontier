/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial-time unimodular basis completion, affine hyperplane slicing, and 0D/1D ILP solvers

Constructive lattice-slicing primitives for fixed-dimension integer linear programming
(H. W. Lenstra Jr. 1983; [Schrijver1986], Section 18.4): polynomial-time extended integer Bézout,
primitive vector normalization, unimodular basis completion `(U, U⁻¹)` with exponential-in-`d`
entry bounds, affine hyperplane slicing with exact solution bijection and linear bit-length growth,
and direct 0D/1D integer inequality solvers.

## Main definitions

* `tableToMatrix`: `m × n` integer matrix view of an `IntTable`.
* `BezoutResult`, `intBezout`: polynomial-time extended integer Bézout solver.
* `vecGcd`, `primitiveVec`: entrywise GCD and primitive vector normalization.
* `UnimodularCompletion`, `unimodularComplete`: constructive unimodular completion `(U, U⁻¹)`.
* `SatisfiesRows`, `AffineSliceState`, `AffineSliceState.Satisfies`,
  `AffineSliceState.HasBoxBound`, `sliceSystem`, `sliceSystemEquiv`:
  affine hyperplane slicing state, satisfaction, box bounds, reduction, and bijection.
* `solveDimZero`, `solveDimOne`: exact polynomial-time 0D and 1D integer inequality solvers.

## Main results

* `intBezout_eq`, `abs_intBezout_coeffA_le`, `abs_intBezout_coeffB_le`,
  `computableInPolyTime_intBezout`: extended integer Bézout identity, bounds, and polytime.
* `vecGcd_primitiveVec`, `computableInPolyTime_vecGcd`, `computableInPolyTime_primitiveVec`:
  primitive normalization and polytime certificates.
* `unimodularComplete_mul_inv`, `unimodularComplete_inv_mul`, `abs_det_unimodularComplete`,
  `unimodularComplete_vecMul`, `unimodularComplete_inv_lastRow`,
  `abs_entry_unimodularComplete_le`, `computableInPolyTime_unimodularComplete`: unimodular
  completion inverse, determinant, alignment, entry bound, and polytime.
* `sliceSystem_rows_eq`, `length_coeffs_of_mem_sliceSystem_rows`, `satisfiesRows_iff_mulVec_le`,
  `AffineSliceState.satisfies_iff_mulVec_le`, `satisfiesRows_sliceSystem_cast_iff`,
  `satisfiesRows_sliceSystem_iff`, `sliceSystem_liftVec`, `sliceSystem_boxBound_transfer`,
  `sliceSystem_hasBoxBound`, `sliceSystem_row_size_le`, `sliceSystem_lift_size_le`,
  `computableInPolyTime_sliceSystem`: hyperplane slicing defining equations, ordered-ring and
  integer satisfaction equivalence, lifting, box transfer, bit-length growth, and polytime.
* `solveDimZero_eq_true_iff`, `computableInPolyTime_solveDimZero`, `solveDimOne_sound`,
  `solveDimOne_complete`, `solveDimOne_isSome_iff`, `abs_solveDimOne_le`,
  `computableInPolyTime_solveDimOne`: exact 0D/1D integer feasibility, bounds, and polytime.

## References

* Extends the classical unimodular completion proof `exists_unimodular_with_first_col` by Edward
  Lockhart in `CslibFrontier/Foundations/Geometry/Flatness.lean`
  (`https://github.com/cslib-community/cslib-frontier`, commit
  `35ee00efc6e17e57b32e117a8d82a95febf53a48`, Apache-2.0) to a polynomial-time constructive
  algorithm computing `(U, U⁻¹)` with bounded entries.
* Reuses `Turing.MultiTapeTM.BinaryGcd.modInv` (OpenAI, Samuel Schlesinger, Karn Seth,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Gcd.lean`),
  `Cslib.RowTable` / `Cslib.tabulateTable` (OpenAI, Samuel Schlesinger, Karn Seth, Anton Kovsharov,
  `CslibFrontier/Foundations/Data/Matrix/RowTable.lean`,
  `CslibFrontier/Computability/PolyTime/Int/Table.lean`), signed Euclidean division (Anton
  Kovsharov, `CslibFrontier/Computability/PolyTime/Int/ExactDiv.lean`), signed-binary length bounds
  (Brandon Weeks,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/IntBinary/Length.lean`),
  polynomial growth automation and list combinators (Erik Demaine, Christian Reitwiessner, Samuel
  Schlesinger,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/List.lean`), and
  `enc_len` (Christian Reitwiessner, Samuel Schlesinger, `CslibFrontier/Tactic/EncLen.lean`).
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 18.4.
-/

public section

namespace Cslib.Algorithms.IntegerProgramming

open Cslib Cslib.Complexity Cslib.LinearAlgebra Matrix Mathlib.Tactic.Matrix
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable Matrix

attribute [local irreducible] encIntBin encNat encUnary IntTable.enc encLinearInequality

/-! ### Matrix conversion helper -/

/-- Interpret an `IntTable` as an `m × n` integer matrix via zero-defaulted `RowTable.entry`. -/
@[expose] def tableToMatrix (T : IntTable) (m n : ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => T.entry i.val j.val

/-- Entry projection of `tableToMatrix`. -/
@[simp, scoped grind =] theorem tableToMatrix_apply (T : IntTable) (m n : ℕ)
    (i : Fin m) (j : Fin n) : tableToMatrix T m n i j = T.entry i.val j.val := rfl

/-- Converting `RowTable.ofMatrix M` via `tableToMatrix` recovers `M`. -/
@[simp, scoped grind =] theorem tableToMatrix_ofMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    tableToMatrix (RowTable.ofMatrix M) m n = M :=
  Matrix.ext fun i j => RowTable.entry_ofMatrix_of_lt M i.isLt j.isLt

/-! ### Part 1: Polynomial-time extended integer Bézout -/

/-- Extended Euclidean output `(coeffA, coeffB, gcd)` with `coeffA * a + coeffB * b = gcd`. -/
@[ext] structure BezoutResult where
  /-- Bézout coefficient multiplying `a`. -/
  coeffA : ℤ
  /-- Bézout coefficient multiplying `b`. -/
  coeffB : ℤ
  /-- Greatest common divisor `Nat.gcd a.natAbs b.natAbs`. -/
  gcd : ℕ
  deriving DecidableEq, Repr

namespace BezoutResult
/-- Signed-binary / binary-natural multi-tape encoding of `BezoutResult`. -/
enc_structure enc : BezoutResult where coeffA : encIntBin, coeffB : encIntBin, gcd : encNat
end BezoutResult

open scoped BezoutResult
attribute [local irreducible] BezoutResult.enc

/-- Extended integer Bézout solver atop `BinaryGcd.modInv`: computes `(u, v, g)` with
`u * a + v * b = g = Nat.gcd a.natAbs b.natAbs`, `|u| ≤ max 1 |b|`, and `|v| ≤ max 1 |a|`. -/
def intBezout (a b : ℤ) : BezoutResult :=
  if b = 0 then ⟨a.sign, 0, a.natAbs⟩
  else if a = 0 then ⟨0, b.sign, b.natAbs⟩
  else
    let g := Nat.gcd a.natAbs b.natAbs
    let t := BinaryGcd.modInv a.natAbs b.natAbs
    ⟨a.sign * (t : ℤ), b.sign * (((g : ℤ) - (a.natAbs : ℤ) * (t : ℤ)) / (b.natAbs : ℤ)), g⟩

/-- The `gcd` field of `intBezout a b` is `Nat.gcd a.natAbs b.natAbs`. -/
@[simp, scoped grind =] theorem intBezout_gcd (a b : ℤ) :
    (intBezout a b).gcd = Nat.gcd a.natAbs b.natAbs := by
  unfold intBezout
  split_ifs <;> simp [*]

private theorem abs_sign_le_one (z : ℤ) : |z.sign| ≤ 1 := by rcases z with (_ | n) | n <;> simp

private theorem mul_ediv_bezout_aux {n m : ℕ} (hm : 0 < m) :
    (m : ℤ) * (((Nat.gcd n m : ℤ) - (n : ℤ) * (BinaryGcd.modInv n m : ℤ)) / (m : ℤ)) =
      (Nat.gcd n m : ℤ) - (n : ℤ) * (BinaryGcd.modInv n m : ℤ) :=
  Int.mul_ediv_cancel' <| by
    have hmod : n * BinaryGcd.modInv n m ≡ Nat.gcd n m [MOD m] := by
      simpa only [Nat.gcd_comm] using BinaryGcd.mul_modInv_modEq_gcd n hm
    simpa only [Nat.cast_mul] using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)

/-- **Bézout identity:** `(intBezout a b).coeffA * a + (intBezout a b).coeffB * b = gcd`. -/
theorem intBezout_eq (a b : ℤ) :
    (intBezout a b).coeffA * a + (intBezout a b).coeffB * b = ((intBezout a b).gcd : ℤ) := by
  unfold intBezout
  split_ifs with hb ha
  · simp [hb]
  · simp [ha]
  · dsimp only
    have hdiv := mul_ediv_bezout_aux (n := a.natAbs) (Int.natAbs_pos.mpr hb)
    set t := (BinaryGcd.modInv a.natAbs b.natAbs : ℤ)
    set q := ((Nat.gcd a.natAbs b.natAbs : ℤ) - (a.natAbs : ℤ) * t) / (b.natAbs : ℤ)
    linear_combination t * Int.sign_mul_self a + q * Int.sign_mul_self b + hdiv

/-- First Bézout coefficient magnitude bound `|(intBezout a b).coeffA| ≤ max 1 |b|`. -/
theorem abs_intBezout_coeffA_le (a b : ℤ) : |(intBezout a b).coeffA| ≤ max 1 |b| := by
  unfold intBezout
  split_ifs with hb ha
  · exact (abs_sign_le_one a).trans (le_max_left _ _)
  · simp
  · dsimp only
    have ht : (BinaryGcd.modInv a.natAbs b.natAbs : ℤ) ≤ |b| :=
      Int.abs_eq_natAbs b ▸ Int.ofNat_le.mpr (BinaryGcd.modInv_lt (Int.natAbs_pos.mpr hb)).le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (BinaryGcd.modInv a.natAbs b.natAbs))]
    nlinarith [abs_sign_le_one a, le_max_right (1 : ℤ) |b|,
      Nat.cast_nonneg (α := ℤ) (BinaryGcd.modInv a.natAbs b.natAbs)]
scoped grind_pattern abs_intBezout_coeffA_le => (intBezout a b).coeffA

/-- Second Bézout coefficient magnitude bound `|(intBezout a b).coeffB| ≤ max 1 |a|`. -/
theorem abs_intBezout_coeffB_le (a b : ℤ) : |(intBezout a b).coeffB| ≤ max 1 |a| := by
  unfold intBezout
  split_ifs with hb ha
  · simp
  · exact (abs_sign_le_one b).trans (le_max_left _ _)
  · dsimp only
    have hbp := Int.natAbs_pos.mpr hb
    have hm : (0 : ℤ) < b.natAbs := Int.natCast_pos.mpr hbp
    have hmv := mul_ediv_bezout_aux (n := a.natAbs) hbp
    have hv₀ : |((Nat.gcd a.natAbs b.natAbs : ℤ) -
        (a.natAbs : ℤ) * (BinaryGcd.modInv a.natAbs b.natAbs : ℤ)) / (b.natAbs : ℤ)| ≤ |a| :=
      (abs_le.mpr ⟨by nlinarith [Int.ofNat_le.mpr (BinaryGcd.modInv_lt (a := a.natAbs) hbp).le,
            Nat.cast_nonneg (α := ℤ) (Nat.gcd a.natAbs b.natAbs)],
        by nlinarith [Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha),
            Int.ofNat_le.mpr (Nat.gcd_le_right a.natAbs hbp),
            Nat.cast_nonneg (α := ℤ) (BinaryGcd.modInv a.natAbs b.natAbs)]⟩).trans_eq
        (Int.abs_eq_natAbs a).symm
    rw [abs_mul]
    exact (one_mul |a| ▸ mul_le_mul (abs_sign_le_one b) hv₀ (abs_nonneg _) zero_le_one).trans
      (le_max_right _ _)
scoped grind_pattern abs_intBezout_coeffB_le => (intBezout a b).coeffB

/-- Extended integer Bézout is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_intBezout : ComputableInPolyTime
    (fun p : ℤ × ℤ => intBezout p.1 p.2) (encProd encIntBin encIntBin) BezoutResult.enc := by
  polytime [intBezout]

/-! ### Part 2: Entrywise GCD, primitive normalization, and unimodular basis completion -/

/-- Greatest common divisor of the absolute values of all entries of an integer list. -/
def vecGcd (w : List ℤ) : ℕ := w.foldl (fun acc z => Nat.gcd acc z.natAbs) 0

private theorem foldl_gcd_eq (w : List ℤ) (init : ℕ) :
    w.foldl (fun acc z => Nat.gcd acc z.natAbs) init = Nat.gcd init (vecGcd w) := by
  induction w generalizing init with
  | nil => simp [vecGcd]
  | cons a ws ih =>
    simp only [List.foldl_cons, vecGcd, Nat.gcd_zero_left] at ih ⊢
    rw [ih (Nat.gcd init a.natAbs), ih a.natAbs, Nat.gcd_assoc]

/-- The entrywise GCD of the empty vector is `0`. -/
@[simp, scoped grind =] theorem vecGcd_nil : vecGcd [] = 0 := by rfl

/-- Recursive decomposition of `vecGcd` on `a :: ws`. -/
@[simp, scoped grind =] theorem vecGcd_cons (a : ℤ) (ws : List ℤ) :
    vecGcd (a :: ws) = Nat.gcd a.natAbs (vecGcd ws) := by
  simpa only [vecGcd, List.foldl_cons, Nat.gcd_zero_left] using foldl_gcd_eq ws a.natAbs

/-- Append decomposition of `vecGcd`. -/
theorem vecGcd_append (u v : List ℤ) : vecGcd (u ++ v) = Nat.gcd (vecGcd u) (vecGcd v) := by
  induction u with
  | nil => simp
  | cons a us ih => simp only [List.cons_append, vecGcd_cons, ih, Nat.gcd_assoc]

/-- `vecGcd w` divides every entry of `w` in `ℤ`. -/
theorem vecGcd_dvd_of_mem {w : List ℤ} {z : ℤ} (hz : z ∈ w) : (vecGcd w : ℤ) ∣ z := by
  induction w with
  | nil => cases hz
  | cons a ws ih =>
    rw [vecGcd_cons]
    exact (List.mem_cons.mp hz).elim (fun h => h ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
      fun h => (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (ih h)

/-- `vecGcd w = 0` iff every entry of `w` is `0`. -/
theorem vecGcd_eq_zero_iff (w : List ℤ) : vecGcd w = 0 ↔ ∀ z ∈ w, z = 0 := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    simp only [vecGcd_cons, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, List.mem_cons,
      forall_eq_or_imp, ih]

/-- Computing `vecGcd` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_vecGcd :
    ComputableInPolyTime vecGcd (encList encIntBin) encNat := by
  unfold vecGcd
  refine foldl_inv (encL := encList encIntBin) (list := id) (init := fun _ => 0)
    (step := fun acc z => Nat.gcd acc z.natAbs) (by polytime) (by polytime) (by polytime)
    (inv := fun w acc => acc < 2 ^ (encList encIntBin w).length)
    (fun w => Nat.two_pow_pos _) (fun w acc z hz hacc => ?_) PolyBounded.self
    fun _ _ hacc => by simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hacc
  rcases eq_or_ne acc 0 with rfl | hne
  · rw [Nat.gcd_zero_left]
    have hlen : z.natAbs.size + 1 ≤ (encList encIntBin w).length :=
      length_encIntBin z ▸ length_le_encList_of_mem encIntBin hz
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hne)).trans_lt hacc

/-- Normalize an integer list to a primitive vector by dividing every entry by `vecGcd w`. -/
def primitiveVec (w : List ℤ) : List ℤ :=
  if vecGcd w = 0 then w else w.map fun z => z / (vecGcd w : ℤ)

/-- Defining equation for `primitiveVec`. -/
theorem primitiveVec_eq (w : List ℤ) :
    primitiveVec w = if vecGcd w = 0 then w else w.map fun z => z / (vecGcd w : ℤ) := by rfl

/-- `primitiveVec` preserves list length. -/
@[simp, scoped grind =] theorem length_primitiveVec (w : List ℤ) :
    (primitiveVec w).length = w.length := by
  rw [primitiveVec_eq]
  split_ifs <;> simp

/-- Entry lookup of `primitiveVec w`. -/
@[scoped grind =] theorem getD_primitiveVec (w : List ℤ) (i : ℕ) :
    (primitiveVec w).getD i 0 =
      if vecGcd w = 0 then w.getD i 0 else w.getD i 0 / (vecGcd w : ℤ) := by
  rw [primitiveVec_eq]
  split_ifs
  · rfl
  · cases h : w[i]? <;> simp [List.getD_eq_getElem?_getD, h]

/-- Reconstruct `w` from `vecGcd w` and `primitiveVec w`. -/
theorem getD_eq_vecGcd_mul_primitiveVec (w : List ℤ) (i : ℕ) :
    w.getD i 0 = (vecGcd w : ℤ) * (primitiveVec w).getD i 0 := by
  rw [getD_primitiveVec]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact (List.getD_mem_or w i 0).elim ((vecGcd_eq_zero_iff w).mp h0 _) id
  · exact (List.getD_mem_or w i 0).elim
      (fun hm => (Int.mul_ediv_cancel' (vecGcd_dvd_of_mem hm)).symm)
      fun hz => by rw [hz, Int.zero_ediv, mul_zero]

private theorem vecGcd_map_mul (g : ℕ) (u : List ℤ) :
    vecGcd (u.map fun z => (g : ℤ) * z) = g * vecGcd u := by
  induction u with
  | nil => simp
  | cons a us ih =>
    simp only [List.map_cons, vecGcd_cons, ih, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

/-- Every nonzero integer vector normalizes to a primitive vector (`vecGcd = 1`). -/
theorem vecGcd_primitiveVec {w : List ℤ} (hw : vecGcd w ≠ 0) : vecGcd (primitiveVec w) = 1 := by
  have hmap : (primitiveVec w).map (fun z => (vecGcd w : ℤ) * z) = w :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem _ 0 (by simpa using hi),
        ← List.getD_eq_getElem w 0 (by simpa using hi)]
      exact (getD_eq_vecGcd_mul_primitiveVec w i).symm
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hw) (by rw [← vecGcd_map_mul, hmap, mul_one])

/-- Primitive normalization never increases any entry's absolute value. -/
theorem abs_getD_primitiveVec_le (w : List ℤ) (i : ℕ) :
    |(primitiveVec w).getD i 0| ≤ |w.getD i 0| := by
  rw [getD_primitiveVec]
  split_ifs
  · exact le_rfl
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast Int.natAbs_ediv_le_natAbs _ _
scoped grind_pattern abs_getD_primitiveVec_le => (primitiveVec w).getD i 0

/-- Primitive normalization is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_primitiveVec :
    ComputableInPolyTime primitiveVec (encList encIntBin) (encList encIntBin) := by
  polytime [primitiveVec]

/-! #### Constructive unimodular basis completion -/

/-- Output of constructive unimodular basis completion: unimodular `mat` and its inverse `inv`. -/
@[ext] structure UnimodularCompletion where
  /-- Unimodular integer matrix `U ∈ GL_d(ℤ)`. -/
  mat : IntTable
  /-- Exact integer inverse `U⁻¹ ∈ GL_d(ℤ)`. -/
  inv : IntTable
  deriving DecidableEq, Repr

namespace UnimodularCompletion
/-- Multi-tape binary encoding of `UnimodularCompletion`. -/
enc_structure enc : UnimodularCompletion where mat : IntTable.enc, inv : IntTable.enc
end UnimodularCompletion

open scoped UnimodularCompletion
attribute [local irreducible] UnimodularCompletion.enc

private structure UnimodularState where
  step : ℕ
  vec : List ℤ
  mat : IntTable
  inv : IntTable
  deriving DecidableEq, Repr

private enc_structure encUnimodularState : UnimodularState where
  step : encUnary, vec : (encList encIntBin), mat : IntTable.enc, inv : IntTable.enc

private def updateVecPair (vec : List ℤ) (t : ℕ) (g : ℤ) : List ℤ :=
  (List.range vec.length).map fun j =>
    if j = t then 0 else if j = t + 1 then g else vec.getD j 0

private def updateMatCols (mat : IntTable) (t : ℕ) (p q u v : ℤ) : IntTable :=
  RowTable.tabulate mat.numRows mat.numCols fun i j =>
    if j = t then q * mat.entry i t - p * mat.entry i (t + 1)
    else if j = t + 1 then u * mat.entry i t + v * mat.entry i (t + 1)
    else mat.entry i j

private def updateMatRows (inv : IntTable) (t : ℕ) (p q u v : ℤ) : IntTable :=
  RowTable.tabulate inv.numRows inv.numCols fun i j =>
    if i = t then v * inv.entry t j - u * inv.entry (t + 1) j
    else if i = t + 1 then p * inv.entry t j + q * inv.entry (t + 1) j
    else inv.entry i j

private def unimodularInit (w : List ℤ) : UnimodularState :=
  let eye := RowTable.tabulate w.length w.length fun i j => if i = j then (1 : ℤ) else 0
  ⟨0, w, eye, eye⟩

private def unimodularStep (s : UnimodularState) : UnimodularState :=
  if (intBezout (s.vec.getD s.step 0) (s.vec.getD (s.step + 1) 0)).gcd = 0 then
    ⟨s.step + 1, s.vec, s.mat, s.inv⟩
  else
    let bz := intBezout (s.vec.getD s.step 0) (s.vec.getD (s.step + 1) 0)
    let g : ℤ := bz.gcd
    ⟨s.step + 1, updateVecPair s.vec s.step g,
      updateMatCols s.mat s.step (s.vec.getD s.step 0 / g)
        (s.vec.getD (s.step + 1) 0 / g) bz.coeffA bz.coeffB,
      updateMatRows s.inv s.step (s.vec.getD s.step 0 / g)
        (s.vec.getD (s.step + 1) 0 / g) bz.coeffA bz.coeffB⟩

/-- Constructive polynomial-time unimodular basis completion returning `d × d` tables `(U, Uinv)`
with `U * Uinv = 1`, `Uinv * U = 1`, `|U.det| = 1`, entry bound `(2 * max 1 ‖w‖_∞) ^ (d - 1)`, and
(when `d ≥ 1` and `vecGcd w = 1`) `w ᵥ* U = Pi.single (Fin.last (d - 1)) 1`. -/
def unimodularComplete (w : List ℤ) : UnimodularCompletion :=
  if w.length = 1 ∧ w.getD 0 0 < 0 then
    let negEye := RowTable.tabulate 1 1 fun _ _ => (-1 : ℤ)
    ⟨negEye, negEye⟩
  else
    let s := unimodularStep^[w.length - 1] (unimodularInit w)
    ⟨s.mat, s.inv⟩

private structure UnimodularShape (d i : ℕ) (s : UnimodularState) : Prop where
  step_eq : s.step = i
  vec_len : s.vec.length = d
  mat_rows : s.mat.numRows = d
  mat_cols : s.mat.numCols = d
  mat_wf : s.mat.WellFormed
  inv_rows : s.inv.numRows = d
  inv_cols : s.inv.numCols = d
  inv_wf : s.inv.WellFormed

private theorem unimodularShape_iterate {w : List ℤ} {d : ℕ} (hd : w.length = d) (i : ℕ) :
    UnimodularShape d i (unimodularStep^[i] (unimodularInit w)) := by
  induction i with
  | zero => exact ⟨rfl, hd, hd, hd, RowTable.wellFormed_tabulate _ _ _, hd, hd,
      RowTable.wellFormed_tabulate _ _ _⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply', unimodularStep]
    split_ifs
    · exact ⟨congrArg (· + 1) ih.step_eq, ih.vec_len, ih.mat_rows, ih.mat_cols, ih.mat_wf,
        ih.inv_rows, ih.inv_cols, ih.inv_wf⟩
    · exact ⟨congrArg (· + 1) ih.step_eq, by simp [updateVecPair, ih.vec_len], ih.mat_rows,
        ih.mat_cols, RowTable.wellFormed_tabulate _ _ _, ih.inv_rows, ih.inv_cols,
        RowTable.wellFormed_tabulate _ _ _⟩

private theorem tableToMatrix_eye (d : ℕ) :
    tableToMatrix (RowTable.tabulate d d fun i j => if i = j then (1 : ℤ) else 0) d d = 1 :=
  Matrix.ext fun r c => by
    simp only [tableToMatrix_apply, RowTable.entry_tabulate_of_lt _ r.isLt c.isLt,
      Matrix.one_apply, Fin.ext_iff]

private theorem bezout_step_spec {a b : ℤ} (h0 : (intBezout a b).gcd ≠ 0) :
    let g : ℤ := (intBezout a b).gcd
    g * (a / g) = a ∧ g * (b / g) = b ∧
      (intBezout a b).coeffA * (a / g) + (intBezout a b).coeffB * (b / g) = 1 := by
  have hgp : ((intBezout a b).gcd : ℤ) * (a / (intBezout a b).gcd) = a :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (intBezout_gcd a b ▸ Nat.gcd_dvd_left _ _))
  have hgq : ((intBezout a b).gcd : ℤ) * (b / (intBezout a b).gcd) = b :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (intBezout_gcd a b ▸ Nat.gcd_dvd_right _ _))
  refine ⟨hgp, hgq, mul_left_cancel₀ (Int.natCast_pos.mpr (Nat.pos_of_ne_zero h0)).ne' ?_⟩
  linear_combination (intBezout a b).coeffA * hgp + (intBezout a b).coeffB * hgq + intBezout_eq a b

private theorem tableToMatrix_updateMat_mul {d t : ℕ} (ht : t + 1 < d)
    {M N : IntTable} (hMr : M.numRows = d) (hMc : M.numCols = d)
    (hNr : N.numRows = d) (hNc : N.numCols = d) {p q u v : ℤ} (hdet : u * p + v * q = 1) :
    tableToMatrix (updateMatCols M t p q u v) d d *
      tableToMatrix (updateMatRows N t p q u v) d d =
      tableToMatrix M d d * tableToMatrix N d d := by
  let a : Fin d := ⟨t, by omega⟩
  let b : Fin d := ⟨t + 1, ht⟩
  have hsplit (f : Fin d → ℤ) :
      ∑ k : Fin d, f k = f a + (f b + ∑ k ∈ (Finset.univ.erase a).erase b, f k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by simp [a, b, Fin.ext_iff], Finset.mem_univ b⟩)]
  ext i j
  simp only [Matrix.mul_apply, tableToMatrix_apply, updateMatCols, updateMatRows]
  rw [hsplit, hsplit, Finset.sum_congr rfl fun k hk => by
    simp only [Finset.mem_erase, a, b] at hk
    rw [RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ k.isLt),
      RowTable.entry_tabulate_of_lt _ (hNr ▸ k.isLt) (hNc ▸ j.isLt),
      ite_eq_right (fun h => hk.2.1 (Fin.ext h)), ite_eq_right (fun h => hk.1 (Fin.ext h)),
      ite_eq_right (fun h => hk.2.1 (Fin.ext h)), ite_eq_right (fun h => hk.1 (Fin.ext h))],
    RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ a.isLt),
    RowTable.entry_tabulate_of_lt _ (hNr ▸ a.isLt) (hNc ▸ j.isLt),
    RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ b.isLt),
    RowTable.entry_tabulate_of_lt _ (hNr ▸ b.isLt) (hNc ▸ j.isLt)]
  simp only [a, b, ↓reduceIte, show ¬ (t + 1 = t) by omega]
  linear_combination (M.entry i.val t * N.entry t j.val +
    M.entry i.val (t + 1) * N.entry (t + 1) j.val) * hdet

private theorem unimodularMulInv_iterate {w : List ℤ} {d : ℕ} (hd : w.length = d) (i : ℕ)
    (hi : i ≤ d - 1) :
    tableToMatrix (unimodularStep^[i] (unimodularInit w)).mat d d *
      tableToMatrix (unimodularStep^[i] (unimodularInit w)).inv d d = 1 := by
  induction i with
  | zero => exact hd ▸ by simp [unimodularInit, tableToMatrix_eye]
  | succ i ih =>
    have hsh := unimodularShape_iterate hd i
    simp only [Function.iterate_succ_apply', unimodularStep, hsh.step_eq]
    split_ifs with h0
    · exact ih (by omega)
    · exact (tableToMatrix_updateMat_mul (by omega) hsh.mat_rows hsh.mat_cols
        hsh.inv_rows hsh.inv_cols (bezout_step_spec h0).2.2).trans (ih (by omega))

private theorem vecMul_updateMatCols {d t : ℕ} (ht : t + 1 < d) {M : IntTable}
    (hMr : M.numRows = d) (hMc : M.numCols = d) (w r : Fin d → ℤ)
    (hvm : w ᵥ* tableToMatrix M d d = r) {g p q u v : ℤ} (ha : r ⟨t, by omega⟩ = g * p)
    (hb : r ⟨t + 1, ht⟩ = g * q) (hdet : u * p + v * q = 1) (j : Fin d) :
    (w ᵥ* tableToMatrix (updateMatCols M t p q u v) d d) j =
      if j.val = t then 0 else if j.val = t + 1 then g else r j := by
  have hcol (k : Fin d) : ∑ i : Fin d, w i * M.entry i.val k.val = r k := congrFun hvm k
  simp only [Matrix.vecMul, dotProduct, tableToMatrix_apply, updateMatCols]
  rw [Finset.sum_congr rfl fun i _ =>
    congrArg (w i * ·) (RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ j.isLt))]
  split_ifs
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm, ← Finset.mul_sum,
      hcol ⟨t, by omega⟩, hcol ⟨t + 1, ht⟩, ha, hb]
    ring
  · simp only [mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum,
      hcol ⟨t, by omega⟩, hcol ⟨t + 1, ht⟩, ha, hb]
    linear_combination g * hdet
  · exact hcol j

private structure UnimodularVecInv (w : List ℤ) (d i : ℕ) (s : UnimodularState) : Prop where
  vecMul_eq : (fun k : Fin d => w.getD k.val 0) ᵥ* tableToMatrix s.mat d d = (s.vec.getD ·.val 0)
  zero_lt : ∀ j < i, s.vec.getD j 0 = 0
  gcd_at : i < d → (s.vec.getD i 0).natAbs = vecGcd (w.take (i + 1))
  nonneg_at : i < d → 0 < i → 0 ≤ s.vec.getD i 0
  tail_eq : ∀ j, i < j → j < d → s.vec.getD j 0 = w.getD j 0

private theorem unimodularVecInv_step {w : List ℤ} {d i : ℕ} {s : UnimodularState}
    (hd : w.length = d) (hi : i + 1 < d) (hsh : UnimodularShape d i s)
    (hinv : UnimodularVecInv w d i s) : UnimodularVecInv w d (i + 1) (unimodularStep s) := by
  simp only [unimodularStep, hsh.step_eq]
  set a := s.vec.getD i 0
  set b := s.vec.getD (i + 1) 0
  have htake : vecGcd (w.take (i + 2)) = Nat.gcd a.natAbs b.natAbs := by
    rw [List.take_succ_eq_append_getElem (by omega), vecGcd_append, vecGcd_cons, vecGcd_nil,
      Nat.gcd_zero_right, ← hinv.gcd_at (by omega),
      ← (hinv.tail_eq (i + 1) (Nat.lt_succ_self i) hi).trans (List.getD_eq_getElem w 0 (by omega))]
  split_ifs with h0
  · obtain ⟨ha0, hb0⟩ := Nat.gcd_eq_zero_iff.mp (intBezout_gcd a b ▸ h0)
    exact ⟨hinv.vecMul_eq,
      fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (hinv.zero_lt j)
        fun h => (congrArg (s.vec.getD · 0) h).trans (Int.natAbs_eq_zero.mp ha0),
      fun _ => by rw [htake, ha0, hb0, Nat.gcd_zero_left],
      fun _ _ => by rw [show s.vec.getD (i + 1) 0 = 0 from Int.natAbs_eq_zero.mp hb0],
      fun j _ hj2 => hinv.tail_eq j (by omega) hj2⟩
  · obtain ⟨hgp, hgq, hdet⟩ := bezout_step_spec h0
    set g : ℤ := ((intBezout a b).gcd : ℤ)
    have hvg (j : ℕ) (hj : j < d) : (updateVecPair s.vec i g).getD j 0 =
        if j = i then 0 else if j = i + 1 then g else s.vec.getD j 0 := by
      simp [updateVecPair, List.getD_eq_getElem?_getD, hsh.vec_len, hj]
    have hvg1 : (updateVecPair s.vec i g).getD (i + 1) 0 = g := (hvg (i + 1) hi).trans (by simp)
    refine ⟨funext fun k => (vecMul_updateMatCols hi hsh.mat_rows hsh.mat_cols _ _ hinv.vecMul_eq
        hgp.symm hgq.symm hdet k).trans (hvg k.val k.isLt).symm,
      fun j hj => by
        rw [hvg j (by omega)]
        split_ifs <;> first | rfl | omega | exact hinv.zero_lt j (by omega),
      fun _ => by rw [hvg1, Int.natAbs_natCast, intBezout_gcd, htake],
      fun _ _ => hvg1.symm ▸ Nat.cast_nonneg _,
      fun j _ hj2 => (hvg j hj2).trans (by
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hinv.tail_eq j (by omega) hj2)⟩

private theorem unimodularVecInv_iterate {w : List ℤ} {d : ℕ} (hd : w.length = d) (i : ℕ)
    (hi : i ≤ d - 1) : UnimodularVecInv w d i (unimodularStep^[i] (unimodularInit w)) := by
  induction i with
  | zero =>
    subst hd
    refine ⟨by simp [unimodularInit, tableToMatrix_eye], fun _ hj => by omega, fun h0 => by
      simp only [Function.iterate_zero, id_eq, unimodularInit, Nat.zero_add, List.take_one,
        List.head?_eq_getElem?, List.getElem?_eq_getElem h0, List.getD_eq_getElem _ _ h0,
        Option.toList_some, vecGcd_cons, vecGcd_nil, Nat.gcd_zero_right],
      fun _ hpos => by omega, fun _ _ _ => rfl⟩
  | succ i ih => exact Function.iterate_succ_apply' _ _ _ ▸
      unimodularVecInv_step hd (by omega) (unimodularShape_iterate hd i) (ih (by omega))

private def vecMaxAbs (w : List ℤ) : ℤ := w.foldl (fun acc z => max acc |z|) 1

private theorem foldl_max_abs_spec (l : List ℤ) (init : ℤ) :
    init ≤ l.foldl (fun acc x => max acc |x|) init ∧
    (∀ x ∈ l, |x| ≤ l.foldl (fun acc y => max acc |y|) init) ∧
    (∀ M : ℤ, init ≤ M → (∀ x ∈ l, |x| ≤ M) → l.foldl (fun acc y => max acc |y|) init ≤ M) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => (by cases h), fun _ h _ => h⟩
  | cons a ls ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max init |a|)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_, fun M hM hl =>
      h3 M (max_le hM (hl a List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (le_max_right _ _).trans h1
    · exact h2 x hm

private theorem vecMaxAbs_spec (w : List ℤ) :
    1 ≤ vecMaxAbs w ∧ (∀ z ∈ w, |z| ≤ vecMaxAbs w) ∧
      (∀ M : ℤ, 1 ≤ M → (∀ z ∈ w, |z| ≤ M) → vecMaxAbs w ≤ M) := foldl_max_abs_spec w 1

private structure UnimodularBoundInv (w : List ℤ) (i : ℕ) (s : UnimodularState) : Prop where
  vec_bound : ∀ j < w.length, |s.vec.getD j 0| ≤ vecMaxAbs w
  mat_bound : ∀ r < w.length, ∀ c < w.length, |s.mat.entry r c| ≤ (2 * vecMaxAbs w) ^ i
  inv_bound : ∀ r < w.length, ∀ c < w.length, |s.inv.entry r c| ≤ (2 * vecMaxAbs w) ^ i

private theorem unimodularBoundInv_step {w : List ℤ} {i : ℕ} {s : UnimodularState}
    (hi : i + 1 < w.length) (hsh : UnimodularShape w.length i s)
    (hbnd : UnimodularBoundInv w i s) :
    UnimodularBoundInv w (i + 1) (unimodularStep s) := by
  simp only [unimodularStep, hsh.step_eq]
  set a := s.vec.getD i 0
  set b := s.vec.getD (i + 1) 0
  have hM1 : 1 ≤ vecMaxAbs w := (vecMaxAbs_spec w).1
  have hpow : (2 * vecMaxAbs w) ^ i ≤ (2 * vecMaxAbs w) ^ (i + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ i)
  have hlc {c₁ c₂ x y : ℤ} (hc₁ : |c₁| ≤ vecMaxAbs w) (hc₂ : |c₂| ≤ vecMaxAbs w)
      (hx : |x| ≤ (2 * vecMaxAbs w) ^ i) (hy : |y| ≤ (2 * vecMaxAbs w) ^ i) :
      |c₁ * x + c₂ * y| ≤ (2 * vecMaxAbs w) ^ (i + 1) ∧
        |c₁ * x - c₂ * y| ≤ (2 * vecMaxAbs w) ^ (i + 1) := by
    have h1 := abs_mul c₁ x ▸ mul_le_mul hc₁ hx (abs_nonneg _) ((abs_nonneg _).trans hc₁)
    have h2 := abs_mul c₂ y ▸ mul_le_mul hc₂ hy (abs_nonneg _) ((abs_nonneg _).trans hc₂)
    rw [pow_succ']
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  split_ifs with h0
  · exact ⟨hbnd.vec_bound, fun r hr c hc => (hbnd.mat_bound r hr c hc).trans hpow,
      fun r hr c hc => (hbnd.inv_bound r hr c hc).trans hpow⟩
  · have haM := hbnd.vec_bound i (by omega)
    have hbM := hbnd.vec_bound (i + 1) hi
    have hdiv {z : ℤ} (hz : |z| ≤ vecMaxAbs w) : |z / ((intBezout a b).gcd : ℤ)| ≤ vecMaxAbs w :=
      Int.abs_eq_natAbs _ ▸ (Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs z _)).trans
        (Int.abs_eq_natAbs z ▸ hz)
    have huM := (abs_intBezout_coeffA_le a b).trans (max_le hM1 hbM)
    have hvM := (abs_intBezout_coeffB_le a b).trans (max_le hM1 haM)
    refine ⟨fun j hj => ?_, fun r hr c hc => ?_, fun r hr c hc => ?_⟩
    · simp only [updateVecPair, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (hsh.vec_len.symm ▸ hj), Option.map_some, Option.getD_some]
      split_ifs
      · linarith [abs_zero (α := ℤ)]
      · rw [abs_of_nonneg (Nat.cast_nonneg _), intBezout_gcd]
        rcases Nat.eq_zero_or_pos b.natAbs with hb0 | hbp
        · rwa [hb0, Nat.gcd_zero_right, ← Int.abs_eq_natAbs]
        · exact (Int.ofNat_le.mpr (Nat.gcd_le_right _ hbp)).trans (Int.abs_eq_natAbs b ▸ hbM)
      · exact hbnd.vec_bound j hj
    · rw [updateMatCols, RowTable.entry_tabulate_of_lt _ (hsh.mat_rows ▸ hr) (hsh.mat_cols ▸ hc)]
      split_ifs
      · exact (hlc (hdiv hbM) (hdiv haM) (hbnd.mat_bound r hr i (by omega))
          (hbnd.mat_bound r hr (i + 1) hi)).2
      · exact (hlc huM hvM (hbnd.mat_bound r hr i (by omega)) (hbnd.mat_bound r hr (i + 1) hi)).1
      · exact (hbnd.mat_bound r hr c hc).trans hpow
    · rw [updateMatRows, RowTable.entry_tabulate_of_lt _ (hsh.inv_rows ▸ hr) (hsh.inv_cols ▸ hc)]
      split_ifs
      · exact (hlc hvM huM (hbnd.inv_bound i (by omega) c hc) (hbnd.inv_bound (i + 1) hi c hc)).2
      · exact (hlc (hdiv haM) (hdiv hbM) (hbnd.inv_bound i (by omega) c hc)
          (hbnd.inv_bound (i + 1) hi c hc)).1
      · exact (hbnd.inv_bound r hr c hc).trans hpow

private theorem unimodularBoundInv_iterate (w : List ℤ) (i : ℕ) (hi : i ≤ w.length - 1) :
    UnimodularBoundInv w i (unimodularStep^[i] (unimodularInit w)) := by
  induction i with
  | zero =>
    have heye : ∀ r < w.length, ∀ c < w.length,
        |(unimodularInit w).mat.entry r c| ≤ (2 * vecMaxAbs w) ^ 0 := fun r hr c hc => by
      rw [unimodularInit, RowTable.entry_tabulate_of_lt _ hr hc, pow_zero]
      split_ifs <;> norm_num
    refine ⟨fun j _ => (List.getD_mem_or w j 0).elim ((vecMaxAbs_spec w).2.1 _)
      fun hz => by
        rw [Function.iterate_zero, id_eq, unimodularInit, hz, abs_zero]
        exact zero_le_one.trans (vecMaxAbs_spec w).1, heye, heye⟩
  | succ i ih =>
    exact Function.iterate_succ_apply' _ _ _ ▸
      unimodularBoundInv_step (by omega) (unimodularShape_iterate rfl i) (ih (by omega))

private theorem unimodularComplete_shape (w : List ℤ) :
    (unimodularComplete w).mat.numRows = w.length ∧ (unimodularComplete w).mat.numCols = w.length ∧
    (unimodularComplete w).mat.WellFormed ∧ (unimodularComplete w).inv.numRows = w.length ∧
    (unimodularComplete w).inv.numCols = w.length ∧ (unimodularComplete w).inv.WellFormed := by
  have h := unimodularShape_iterate (w := w) rfl (w.length - 1)
  unfold unimodularComplete
  split_ifs with h1
  · exact ⟨h1.1.symm, h1.1.symm, RowTable.wellFormed_tabulate _ _ _,
      h1.1.symm, h1.1.symm, RowTable.wellFormed_tabulate _ _ _⟩
  · exact ⟨h.mat_rows, h.mat_cols, h.mat_wf, h.inv_rows, h.inv_cols, h.inv_wf⟩

/-- Declared row count of `(unimodularComplete w).mat`. -/
@[simp, scoped grind =] theorem unimodularComplete_mat_numRows (w : List ℤ) :
    (unimodularComplete w).mat.numRows = w.length := (unimodularComplete_shape w).1

/-- Declared column count of `(unimodularComplete w).mat`. -/
@[simp, scoped grind =] theorem unimodularComplete_mat_numCols (w : List ℤ) :
    (unimodularComplete w).mat.numCols = w.length := (unimodularComplete_shape w).2.1

/-- Declared row count of `(unimodularComplete w).inv`. -/
@[simp, scoped grind =] theorem unimodularComplete_inv_numRows (w : List ℤ) :
    (unimodularComplete w).inv.numRows = w.length := (unimodularComplete_shape w).2.2.2.1

/-- Declared column count of `(unimodularComplete w).inv`. -/
@[simp, scoped grind =] theorem unimodularComplete_inv_numCols (w : List ℤ) :
    (unimodularComplete w).inv.numCols = w.length := (unimodularComplete_shape w).2.2.2.2.1

/-- Both output tables of `unimodularComplete w` are rectangular and well-formed. -/
theorem unimodularComplete_wellFormed (w : List ℤ) :
    (unimodularComplete w).mat.WellFormed ∧ (unimodularComplete w).inv.WellFormed :=
  ⟨(unimodularComplete_shape w).2.2.1, (unimodularComplete_shape w).2.2.2.2.2⟩

private theorem unimodularComplete_mul_inv_of_length {d : ℕ} {w : List ℤ} (hd : w.length = d) :
    tableToMatrix (unimodularComplete w).mat d d *
      tableToMatrix (unimodularComplete w).inv d d = 1 := by
  unfold unimodularComplete
  split_ifs with h1
  · obtain rfl : d = 1 := hd.symm.trans h1.1
    exact Matrix.ext fun i j => by
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j]
  · exact hd ▸ unimodularMulInv_iterate (w := w) rfl (w.length - 1) le_rfl

/-- **Right-inverse identity:** `U * Uinv = 1` for every `w : List ℤ`. -/
theorem unimodularComplete_mul_inv (w : List ℤ) :
    tableToMatrix (unimodularComplete w).mat w.length w.length *
      tableToMatrix (unimodularComplete w).inv w.length w.length = 1 :=
  unimodularComplete_mul_inv_of_length rfl

/-- **Left-inverse identity:** `Uinv * U = 1` for every `w : List ℤ`. -/
theorem unimodularComplete_inv_mul (w : List ℤ) :
    tableToMatrix (unimodularComplete w).inv w.length w.length *
      tableToMatrix (unimodularComplete w).mat w.length w.length = 1 :=
  mul_eq_one_comm.mp (unimodularComplete_mul_inv w)

/-- **Unimodularity:** `|U.det| = 1` for every `w : List ℤ`. -/
theorem abs_det_unimodularComplete (w : List ℤ) :
    |(tableToMatrix (unimodularComplete w).mat w.length w.length).det| = 1 := by
  have hmul : (tableToMatrix (unimodularComplete w).mat w.length w.length).det *
      (tableToMatrix (unimodularComplete w).inv w.length w.length).det = 1 :=
    (Matrix.det_mul _ _).symm.trans (by rw [unimodularComplete_mul_inv, Matrix.det_one])
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]

/-- **Primitive-vector alignment:** for every primitive `w` of length `d + 1`,
`w ᵥ* U = Pi.single (Fin.last d) 1`. -/
theorem unimodularComplete_vecMul {d : ℕ} {w : List ℤ} (hlen : w.length = d + 1)
    (hprim : vecGcd w = 1) :
    (fun i : Fin (d + 1) => w.getD i.val 0) ᵥ*
      tableToMatrix (unimodularComplete w).mat (d + 1) (d + 1) = Pi.single (Fin.last d) 1 := by
  have halg := unimodularVecInv_iterate hlen d (by simp)
  have habs := halg.gcd_at (Nat.lt_succ_self d)
  rw [← hlen, List.take_length, hprim] at habs
  unfold unimodularComplete
  split_ifs with h1
  · obtain rfl : d = 0 := by omega
    have ha : w.getD 0 0 = -1 := by
      have : (w.getD 0 0).natAbs = 1 := habs
      omega
    ext j
    simp [Fin.eq_zero j, Matrix.vecMul, dotProduct, -List.getD_eq_getElem?_getD, ha]
  · have hlast : (unimodularStep^[d] (unimodularInit w)).vec.getD d 0 = 1 := by
      have hnn : 0 ≤ (unimodularStep^[d] (unimodularInit w)).vec.getD d 0 := by
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · exact show 0 ≤ w.getD 0 0 by omega
        · exact halg.nonneg_at (Nat.lt_succ_self d) hdpos
      omega
    ext j
    rw [hlen, Nat.add_sub_cancel, congrFun halg.vecMul_eq j]
    by_cases hj : j = Fin.last d
    · rw [hj, Fin.val_last, hlast, Pi.single_eq_same]
    · rw [halg.zero_lt j.val (Fin.val_lt_last hj), Pi.single_eq_of_ne hj]

private theorem inv_lastRow_of_vecMul {d : ℕ} {U Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    {w : Fin (d + 1) → ℤ} (hUinv : U * Uinv = 1) (hw : w ᵥ* U = Pi.single (Fin.last d) 1) :
    Uinv (Fin.last d) = w :=
  funext fun j => by
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun
      (show (Pi.single (Fin.last d) (1 : ℤ)) ᵥ* Uinv = w by
        rw [← hw, Matrix.vecMul_vecMul, hUinv, Matrix.vecMul_one]) j

/-- **Last row of `Uinv`:** for primitive `w` of length `d + 1`, the last row of `Uinv` is `w`. -/
theorem unimodularComplete_inv_lastRow {d : ℕ} {w : List ℤ} (hlen : w.length = d + 1)
    (hprim : vecGcd w = 1) (j : Fin (d + 1)) :
    tableToMatrix (unimodularComplete w).inv (d + 1) (d + 1) (Fin.last d) j = w.getD j.val 0 :=
  congrFun (inv_lastRow_of_vecMul (unimodularComplete_mul_inv_of_length hlen)
    (unimodularComplete_vecMul hlen hprim)) j

/-- **Explicit entry bound:** every entry of `U` and `Uinv` has absolute value at most
`(2 * M) ^ (w.length - 1)` for every uniform entry bound `M ≥ 1` on `w`. -/
theorem abs_entry_unimodularComplete_le {w : List ℤ} {M : ℤ} (hM1 : 1 ≤ M)
    (hw : ∀ z ∈ w, |z| ≤ M) (r c : ℕ) :
    |(unimodularComplete w).mat.entry r c| ≤ (2 * M) ^ (w.length - 1) ∧
      |(unimodularComplete w).inv.entry r c| ≤ (2 * M) ^ (w.length - 1) := by
  by_cases hrc : r < w.length ∧ c < w.length
  · unfold unimodularComplete
    split_ifs with h1
    · rw [h1.1, Nat.sub_self, pow_zero,
        RowTable.entry_tabulate_of_lt _ (h1.1 ▸ hrc.1) (h1.1 ▸ hrc.2)]
      norm_num
    · have hbnd := unimodularBoundInv_iterate w (w.length - 1) le_rfl
      have hpow : (2 * vecMaxAbs w) ^ (w.length - 1) ≤ (2 * M) ^ (w.length - 1) :=
        pow_le_pow_left₀ (by linarith [(vecMaxAbs_spec w).1])
          (by linarith [(vecMaxAbs_spec w).2.2 M hM1 hw]) _
      exact ⟨(hbnd.mat_bound r hrc.1 c hrc.2).trans hpow,
        (hbnd.inv_bound r hrc.1 c hrc.2).trans hpow⟩
  · have hwf := unimodularComplete_wellFormed w
    rw [hwf.1.entry_eq_zero (by simpa using hrc), hwf.2.entry_eq_zero (by simpa using hrc),
      abs_zero]
    exact ⟨pow_nonneg (by linarith) _, pow_nonneg (by linarith) _⟩

private theorem polyTime_tabulate {α : Type} {encIn : α ↪ List Bool}
    {r c : α → ℕ} {g : α → ℕ → ℕ → ℤ} (hr : ComputableInPolyTime r encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hg : ComputableInPolyTime (fun p : TableIndex α => g p.ctx p.row p.col)
      (encTableIndex encIn) encIntBin) :
    ComputableInPolyTime (fun x => RowTable.tabulate (r x) (c x) (g x)) encIn IntTable.enc :=
  IntTable.enc_mk_polyTime hr hc (computableInPolyTime_tabulateTable hr hc hg)

private theorem computableInPolyTime_unimodularStep :
    ComputableInPolyTime unimodularStep encUnimodularState encUnimodularState := by
  unfold unimodularStep updateVecPair updateMatCols updateMatRows
  exact ite_decide (by polytime) (by polytime) (encUnimodularState_mk_polyTime (by polytime)
    (by polytime)
    (polyTime_tabulate (by fun_prop) (by fun_prop) (by polytime [RowTable.entry]))
    (polyTime_tabulate (by fun_prop) (by fun_prop) (by polytime [RowTable.entry])))

private theorem length_encUnimodularState_le (w : List ℤ) (i : ℕ) (hi : i ≤ w.length - 1) :
    (encUnimodularState (unimodularStep^[i] (unimodularInit w))).length ≤
      64 * ((encList encIntBin w).length + 2) ^ 5 := by
  set L := (encList encIntBin w).length
  have hsh := unimodularShape_iterate (w := w) rfl i
  have hbnd := unimodularBoundInv_iterate w i hi
  have hd : w.length ≤ L := length_le_length_encList encIntBin w
  have hM : vecMaxAbs w ≤ (2 ^ L : ℕ) :=
    (vecMaxAbs_spec w).2.2 _ (by exact_mod_cast Nat.one_le_two_pow) fun z hz => by
      have hl := length_encIntBin z ▸ length_le_encList_of_mem encIntBin hz
      exact Int.abs_eq_natAbs z ▸ Nat.cast_le.mpr
        ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))).le
  have hvec_len : (encList encIntBin (unimodularStep^[i] (unimodularInit w)).vec).length ≤
      L * (2 * (L + 2) + 1) :=
    length_encList_le_mul encIntBin (hsh.vec_len.trans_le hd) fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hjb := List.getD_eq_getElem _ 0 hj ▸ (hbnd.vec_bound j (hsh.vec_len ▸ hj)).trans hM
      exact length_encIntBin_le_of_natAbs_le (Nat.cast_le.mp (Int.abs_eq_natAbs _ ▸ hjb))
  have hpow_le : (2 * vecMaxAbs w) ^ i ≤ (2 ^ (L * (L + 1)) : ℕ) :=
    (pow_le_pow_left₀ (by linarith [(vecMaxAbs_spec w).1])
      (show 2 * vecMaxAbs w ≤ (2 ^ (L + 1) : ℕ) by
        rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        linarith) i).trans <| by
      exact_mod_cast (pow_mul 2 (L + 1) i).symm ▸ Nat.pow_le_pow_right (by norm_num)
        ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (by omega)))
  have h15 : 1 ≤ (L + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hL5 : L ≤ (L + 2) ^ 5 := (by omega : L ≤ L + 2).trans (Nat.le_self_pow (by omega) (L + 2))
  have h45 : (L + 2) ^ 4 ≤ (L + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have htab {T : IntTable} (hwf : T.WellFormed) (hr : T.numRows = w.length)
      (hc : T.numCols = w.length)
      (hb : ∀ r < w.length, ∀ c < w.length, |T.entry r c| ≤ (2 * vecMaxAbs w) ^ i) :
      (IntTable.enc T).length ≤ 14 * (L + 2) ^ 5 := by
    have h1 := IntTable.length_enc_le hwf (b := L * (L + 1) + 2) fun r hrr c hcc =>
      length_encIntBin_le_of_natAbs_le <| Nat.cast_le.mp <|
        Int.abs_eq_natAbs _ ▸ (hb r (by omega) c (by omega)).trans hpow_le
    rw [hr, hc] at h1
    have hq : 2 * (L * (L + 1) + 2) + 1 ≤ 2 * (L + 2) ^ 2 := by nlinarith
    have h2 : w.length * (2 * (w.length * (2 * (L * (L + 1) + 2) + 1)) + 1) ≤
        L * (2 * (L * (2 * (L + 2) ^ 2)) + 1) := by gcongr
    nlinarith [show (L + 2) ^ 4 = (L + 2) ^ 2 * (L + 2) ^ 2 by ring]
  have hmat := htab hsh.mat_wf hsh.mat_rows hsh.mat_cols hbnd.mat_bound
  have hinv := htab hsh.inv_wf hsh.inv_rows hsh.inv_cols hbnd.inv_bound
  have hvec5 : L * (2 * (L + 2) + 1) ≤ 3 * (L + 2) ^ 5 := by
    nlinarith [Nat.pow_le_pow_right (show 1 ≤ L + 2 by omega) (show 2 ≤ 5 by omega)]
  enc_len [encUnimodularState_apply, hsh.step_eq]

/-- Constructive unimodular basis completion is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_unimodularComplete :
    ComputableInPolyTime unimodularComplete (encList encIntBin) UnimodularCompletion.enc := by
  unfold unimodularComplete
  have heye := polyTime_tabulate (encIn := encList encIntBin) (r := List.length) (c := List.length)
    (g := fun _ i j => if i = j then (1 : ℤ) else 0) (by fun_prop) (by fun_prop) (by polytime)
  have hiter : ComputableInPolyTime
      (fun w : List ℤ => unimodularStep^[w.length - 1] (unimodularInit w))
      (encList encIntBin) encUnimodularState :=
    iterate (by fun_prop) (encUnimodularState_mk_polyTime (const 0) id' heye heye)
      computableInPolyTime_unimodularStep
      (bound := fun w => 64 * ((encList encIntBin w).length + 2) ^ 5)
      (by growth_poly) length_encUnimodularState_le
  exact ite_decide (by polytime) (const _) (UnimodularCompletion.enc_mk_polyTime
    (encUnimodularState_mat_polyTime hiter) (encUnimodularState_inv_polyTime hiter))

/-! ### Part 3: Affine hyperplane slicing (`AffineSliceState` and `sliceSystem`) -/

/-- A vector `x : Fin n → R` satisfies every linear inequality in `rows`. -/
@[expose] def SatisfiesRows {R : Type*} [Ring R] [LE R]
    (rows : List LinearInequality) {n : ℕ} (x : Fin n → R) : Prop :=
  ∀ c ∈ rows, ∑ j : Fin n, (c.coeffs.getD j.val 0 : R) * x j ≤ c.bound

/-- `SatisfiesRows rows x` in matrix-inequality form `A *ᵥ x ≤ b` over any ordered ring `R`. -/
theorem satisfiesRows_iff_mulVec_le {R : Type*} [Ring R] [LE R]
    {rows : List LinearInequality} {n : ℕ} (x : Fin n → R) :
    SatisfiesRows rows x ↔
      (LPFeasibility.matrix rows n).map (Int.cast : ℤ → R) *ᵥ x ≤
        fun i => (LPFeasibility.rhs rows i : R) := by
  simp only [SatisfiesRows, Pi.le_def, Matrix.mulVec, dotProduct, Matrix.map_apply,
    LPFeasibility.matrix, Matrix.of_apply, LPFeasibility.rhs, List.forall_mem_iff_getElem]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- Integer linear inequality system together with its affine lift `y ↦ liftOrigin + liftCols *ᵥ y`
back to the root variable space. -/
@[ext] structure AffineSliceState where
  /-- Current number of free integer variables `d`. -/
  numVars : ℕ
  /-- Current integer linear inequalities `A y ≤ b` in `numVars` variables. -/
  rows : List LinearInequality
  /-- Root-space affine offset `x₀ ∈ ℤ^{d₀}`. -/
  liftOrigin : List ℤ
  /-- Root-space affine lifting matrix `L ∈ ℤ^{d₀ × d}`. -/
  liftCols : IntTable
  deriving DecidableEq

namespace AffineSliceState

/-- Multi-tape binary encoding of `AffineSliceState`. -/
enc_structure enc : AffineSliceState where
  numVars : encUnary, rows : (encList encLinearInequality),
  liftOrigin : (encList encIntBin), liftCols : IntTable.enc

/-- A vector `x : Fin S.numVars → R` satisfies every inequality row of `S`. -/
@[expose] def Satisfies {R : Type*} [Ring R] [LE R] (S : AffineSliceState)
    (x : Fin S.numVars → R) : Prop := SatisfiesRows S.rows x

/-- Every `R`-solution of `S` lies in the `ℓ_∞` box `[-D, D]^d`. -/
@[expose] def HasBoxBound {R : Type*} [Ring R] [LinearOrder R] (S : AffineSliceState)
    (D : R) : Prop := ∀ x : Fin S.numVars → R, S.Satisfies x → ∀ j : Fin S.numVars, |x j| ≤ D

/-- `S.Satisfies x` in matrix-inequality form `A *ᵥ x ≤ b` over any ordered ring `R`. -/
theorem satisfies_iff_mulVec_le {R : Type*} [Ring R] [LE R] {S : AffineSliceState}
    (x : Fin S.numVars → R) :
    S.Satisfies x ↔ (LPFeasibility.matrix S.rows S.numVars).map (Int.cast : ℤ → R) *ᵥ x ≤
      fun i => (LPFeasibility.rhs S.rows i : R) := satisfiesRows_iff_mulVec_le x

/-- Affine lift `y ↦ liftOrigin + liftCols *ᵥ y` to `Fin S.liftCols.numRows`. -/
@[expose] def liftVec (S : AffineSliceState) (y : Fin S.numVars → ℤ) : Fin S.liftCols.numRows → ℤ :=
  fun i => S.liftOrigin.getD i.val 0 + ∑ j : Fin S.numVars, S.liftCols.entry i.val j.val * y j

/-- Root `AffineSliceState` with zero offset and identity lifting matrix. -/
@[expose] def init (numVars : ℕ) (rows : List LinearInequality) : AffineSliceState :=
  ⟨numVars, rows, List.replicate numVars 0,
    RowTable.tabulate numVars numVars fun i j => if i = j then 1 else 0⟩

/-- Computable list evaluation of the affine lift `y ↦ liftOrigin + liftCols *ᵥ y`. -/
def liftList (S : AffineSliceState) (y : List ℤ) : List ℤ :=
  (List.range S.liftCols.numRows).map fun i =>
    S.liftOrigin.getD i 0 + ListMatrix.dotProduct S.numVars (S.liftCols.rows.getD i []) y

/-- `AffineSliceState.init` has the identity affine lift. -/
@[simp, scoped grind =] theorem init_liftVec (n : ℕ) (rows : List LinearInequality)
    (x : Fin n → ℤ) (i : Fin n) : (init n rows).liftVec x i = x i := by
  dsimp only [liftVec, init]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left i.isLt, Option.getD_some,
    zero_add, Finset.sum_eq_single i (fun j _ hji => by
      simp only [RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, Fin.val_ne_of_ne hji.symm,
        ↓reduceIte, zero_mul]) (fun hi => (hi (Finset.mem_univ _)).elim)]
  simp [RowTable.entry_tabulate_of_lt _ i.isLt i.isLt]

/-- Length of `S.liftList y` equals `S.liftCols.numRows`. -/
@[simp, scoped grind =] theorem length_liftList (S : AffineSliceState) (y : List ℤ) :
    (S.liftList y).length = S.liftCols.numRows := by simp [liftList]

/-- In-bounds entry lookup of `S.liftList y` agrees with `S.liftVec`. -/
@[scoped grind =] theorem getD_liftList_of_lt (S : AffineSliceState) (y : List ℤ) {i : ℕ}
    (hi : i < S.liftCols.numRows) :
    (S.liftList y).getD i 0 = S.liftVec (fun j : Fin S.numVars => y.getD j.val 0) ⟨i, hi⟩ := by
  simp only [liftList, liftVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, ListMatrix.dotProduct_eq,
    _root_.dotProduct, ofList_apply, RowTable.entry]

/-- Declared variable count of `S` is bounded by `(AffineSliceState.enc S).length`. -/
theorem numVars_le_length_enc (S : AffineSliceState) : S.numVars ≤ (enc S).length := by
  enc_len [enc_apply]
scoped grind_pattern numVars_le_length_enc => S.numVars

/-- Evaluating `AffineSliceState.liftList` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_liftList : ComputableInPolyTime
    (fun p : AffineSliceState × List ℤ => p.1.liftList p.2)
    (encProd enc (encList encIntBin)) (encList encIntBin) := by polytime [liftList]

end AffineSliceState

open scoped AffineSliceState
attribute [local irreducible] AffineSliceState.enc

private def colVec (n : ℕ) (U : IntTable) (j : ℕ) : List ℤ := (List.range n).map (U.entry · j)

private theorem dotProduct_colVec (n : ℕ) (a : List ℤ) (U : IntTable) (j : ℕ) :
    ListMatrix.dotProduct n a (colVec n U j) =
      ∑ r : Fin n, a.getD r.val 0 * U.entry r.val j := by
  rw [ListMatrix.dotProduct_eq]
  simp only [_root_.dotProduct, ofList_apply, colVec, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range, Fin.is_lt, Option.map_some, Option.getD_some]

/-- Slice an `AffineSliceState` along `x = U *ᵥ (y, k)`: sets `A' = A * U_{< d-1}`,
`b' = b - k * A * u_{d-1}`, `liftOrigin' = liftOrigin + k * liftCols * u_{d-1}`, and
`liftCols' = liftCols * U_{< d-1}`. -/
def sliceSystem (S : AffineSliceState) (U : IntTable) (k : ℤ) : AffineSliceState :=
  let n := S.numVars
  let n' := n - 1
  let uLast := colVec n U n'
  ⟨n', S.rows.map fun c =>
      ⟨(List.range n').map fun j => ListMatrix.dotProduct n c.coeffs (colVec n U j),
        c.bound - k * ListMatrix.dotProduct n c.coeffs uLast⟩,
    (List.range S.liftCols.numRows).map fun i =>
      S.liftOrigin.getD i 0 + k * ListMatrix.dotProduct n (S.liftCols.rows.getD i []) uLast,
    RowTable.tabulate S.liftCols.numRows n' fun i j =>
      ListMatrix.dotProduct n (S.liftCols.rows.getD i []) (colVec n U j)⟩

/-- Variable count of `sliceSystem S U k` is `S.numVars - 1`. -/
@[simp, scoped grind =] theorem sliceSystem_numVars (S : AffineSliceState) (U : IntTable) (k : ℤ) :
    (sliceSystem S U k).numVars = S.numVars - 1 := by rfl

/-- `sliceSystem` preserves the number of inequality rows. -/
@[simp, scoped grind =] theorem length_sliceSystem_rows (S : AffineSliceState) (U : IntTable)
    (k : ℤ) : (sliceSystem S U k).rows.length = S.rows.length := by simp [sliceSystem]

/-- Defining equation for `(sliceSystem S U k).rows`. -/
theorem sliceSystem_rows_eq (S : AffineSliceState) (U : IntTable) (k : ℤ) :
    (sliceSystem S U k).rows = S.rows.map fun c =>
      ⟨(List.range (S.numVars - 1)).map fun j =>
          ∑ r : Fin S.numVars, c.coeffs.getD r.val 0 * U.entry r.val j,
        c.bound - k * ∑ r : Fin S.numVars,
          c.coeffs.getD r.val 0 * U.entry r.val (S.numVars - 1)⟩ := by
  simp only [sliceSystem, dotProduct_colVec]

/-- Every inequality row of `sliceSystem S U k` has exactly `S.numVars - 1` coefficients. -/
theorem length_coeffs_of_mem_sliceSystem_rows {S : AffineSliceState} {U : IntTable} {k : ℤ}
    {c' : LinearInequality} (hc' : c' ∈ (sliceSystem S U k).rows) :
    c'.coeffs.length = S.numVars - 1 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (sliceSystem_rows_eq S U k ▸ hc')
  simp

/-- `sliceSystem` preserves `liftOrigin.length = S.liftCols.numRows`. -/
@[simp, scoped grind =] theorem length_sliceSystem_liftOrigin (S : AffineSliceState) (U : IntTable)
    (k : ℤ) : (sliceSystem S U k).liftOrigin.length = S.liftCols.numRows := by simp [sliceSystem]

/-- `sliceSystem` preserves `liftCols.numRows`. -/
@[simp, scoped grind =] theorem sliceSystem_liftCols_numRows (S : AffineSliceState) (U : IntTable)
    (k : ℤ) : (sliceSystem S U k).liftCols.numRows = S.liftCols.numRows := by rfl

/-- Column count of `(sliceSystem S U k).liftCols` is `S.numVars - 1`. -/
@[simp, scoped grind =] theorem sliceSystem_liftCols_numCols (S : AffineSliceState) (U : IntTable)
    (k : ℤ) : (sliceSystem S U k).liftCols.numCols = S.numVars - 1 := by rfl

/-- `(sliceSystem S U k).liftCols` is always well-formed. -/
theorem sliceSystem_liftCols_wellFormed (S : AffineSliceState) (U : IntTable) (k : ℤ) :
    (sliceSystem S U k).liftCols.WellFormed := RowTable.wellFormed_tabulate _ _ _

/-- In-bounds entry equation for `(sliceSystem S U k).liftCols`. -/
@[scoped grind =] theorem sliceSystem_liftCols_entry_of_lt (S : AffineSliceState) (U : IntTable)
    (k : ℤ) {i j : ℕ} (hi : i < S.liftCols.numRows) (hj : j < S.numVars - 1) :
    (sliceSystem S U k).liftCols.entry i j =
      ∑ r : Fin S.numVars, S.liftCols.entry i r.val * U.entry r.val j :=
  (RowTable.entry_tabulate_of_lt _ hi hj).trans (dotProduct_colVec _ _ _ _)

/-- In-bounds entry equation for `(sliceSystem S U k).liftOrigin`. -/
@[scoped grind =] theorem sliceSystem_liftOrigin_getD_of_lt (S : AffineSliceState) (U : IntTable)
    (k : ℤ) {i : ℕ} (hi : i < S.liftCols.numRows) :
    (sliceSystem S U k).liftOrigin.getD i 0 = S.liftOrigin.getD i 0 +
      k * ∑ r : Fin S.numVars, S.liftCols.entry i r.val * U.entry r.val (S.numVars - 1) := by
  simp only [sliceSystem, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, dotProduct_colVec, RowTable.entry]

private theorem sum_dotProduct_snoc {R : Type*} [CommRing R] {d : ℕ}
    (a : List ℤ) (U : IntTable) (y : Fin d → R) (k : ℤ) :
    (∑ j : Fin d, ((∑ r : Fin (d + 1), a.getD r.val 0 * U.entry r.val j.val : ℤ) : R) * y j) +
      ((k * ∑ r : Fin (d + 1), a.getD r.val 0 * U.entry r.val d : ℤ) : R) =
      ∑ r : Fin (d + 1), (a.getD r.val 0 : R) *
        ((tableToMatrix U (d + 1) (d + 1)).map (Int.cast : ℤ → R) *ᵥ Fin.snoc y (k : R)) r := by
  have h1 :
      ∑ j : Fin d, ((∑ r : Fin (d + 1), a.getD r.val 0 * U.entry r.val j.val : ℤ) : R) * y j =
      ∑ r : Fin (d + 1), (a.getD r.val 0 : R) *
        (∑ j : Fin d, (U.entry r.val j.val : R) * y j) := by
    simp_rw [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1, Int.cast_mul, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [Matrix.map_apply, tableToMatrix_apply, Fin.val_castSucc, Fin.snoc_castSucc,
    Fin.val_last, Fin.snoc_last, Int.cast_mul]
  ring

/-- **Row-satisfaction equivalence over any ordered commutative ring `R`** (e.g. `ℤ`, `ℚ`, `ℝ`):
`y` satisfies `(sliceSystem S U k).rows` iff `U *ᵥ Fin.snoc y k` satisfies `S.rows`. -/
theorem satisfiesRows_sliceSystem_cast_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] {d : ℕ} {S : AffineSliceState} {U : IntTable} {k : ℤ}
    (hdim : S.numVars = d + 1) (y : Fin d → R) :
    SatisfiesRows (sliceSystem S U k).rows y ↔
      SatisfiesRows S.rows
        ((tableToMatrix U (d + 1) (d + 1)).map (Int.cast : ℤ → R) *ᵥ Fin.snoc y (k : R)) := by
  rcases S with ⟨n, rows, orig, cols⟩
  dsimp only at hdim ⊢
  subst hdim
  simp only [SatisfiesRows, sliceSystem_rows_eq, Nat.add_sub_cancel, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun c _ => by
    rw [Finset.sum_congr rfl fun j _ => by
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range],
      Int.cast_sub, le_sub_iff_add_le, sum_dotProduct_snoc]

/-- **Integer row-satisfaction equivalence:** `y` satisfies `(sliceSystem S U k).rows` iff
`U *ᵥ Fin.snoc y k` satisfies `S.rows`. -/
theorem satisfiesRows_sliceSystem_iff {d : ℕ} {S : AffineSliceState} {U : IntTable} {k : ℤ}
    (hdim : S.numVars = d + 1) (y : Fin d → ℤ) :
    SatisfiesRows (sliceSystem S U k).rows y ↔
      SatisfiesRows S.rows (tableToMatrix U (d + 1) (d + 1) *ᵥ Fin.snoc y k) := by
  have h := satisfiesRows_sliceSystem_cast_iff (R := ℤ) (U := U) (k := k) hdim y
  rwa [show (tableToMatrix U (d + 1) (d + 1)).map (Int.cast : ℤ → ℤ) =
      tableToMatrix U (d + 1) (d + 1) from Matrix.ext fun _ _ => Int.cast_id, Int.cast_id] at h

/-- **Lifting compatibility:** lifting `y` through `sliceSystem S U k` equals lifting
`U *ᵥ Fin.snoc y k` through `S`. -/
theorem sliceSystem_liftVec {d : ℕ} {S : AffineSliceState} {U : IntTable} {k : ℤ}
    (hdim : S.numVars = d + 1) (y : Fin d → ℤ) (i : Fin S.liftCols.numRows) :
    (sliceSystem S U k).liftOrigin.getD i.val 0 +
      ∑ j : Fin d, (sliceSystem S U k).liftCols.entry i.val j.val * y j =
      S.liftOrigin.getD i.val 0 + ∑ r : Fin (d + 1), S.liftCols.entry i.val r.val *
        (tableToMatrix U (d + 1) (d + 1) *ᵥ Fin.snoc y k) r := by
  rcases S with ⟨n, rows, orig, cols⟩
  dsimp only at hdim i ⊢
  subst hdim
  rw [sliceSystem_liftOrigin_getD_of_lt ⟨d + 1, rows, orig, cols⟩ U k i.isLt, add_assoc]
  congr 1
  rw [add_comm, Finset.sum_congr rfl fun j _ =>
      by rw [sliceSystem_liftCols_entry_of_lt _ U k i.isLt (by simp [j.isLt])],
    Nat.add_sub_cancel]
  have h := sum_dotProduct_snoc (R := ℤ) (cols.rows.getD i.val []) U y k
  rw [show (tableToMatrix U (d + 1) (d + 1)).map (Int.cast : ℤ → ℤ) =
      tableToMatrix U (d + 1) (d + 1) from Matrix.ext fun _ _ => Int.cast_id] at h
  simpa only [Int.cast_id, RowTable.entry] using h

private theorem snoc_init_mulVec {d : ℕ} {U Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    {w x : Fin (d + 1) → ℤ} {k : ℤ} (hUinv : U * Uinv = 1)
    (hw : w ᵥ* U = Pi.single (Fin.last d) 1) (hxk : w ⬝ᵥ x = k) :
    U *ᵥ Fin.snoc (Fin.init (Uinv *ᵥ x)) k = x := by
  rw [show Fin.snoc (Fin.init (Uinv *ᵥ x)) k = Uinv *ᵥ x by
    convert Fin.snoc_init_self (Uinv *ᵥ x) using 2
    exact (show Uinv (Fin.last d) ⬝ᵥ x = k by rw [inv_lastRow_of_vecMul hUinv hw, hxk]).symm,
    Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec]

section SliceEquiv
variable {d : ℕ} {S : AffineSliceState} {U : IntTable}
  {Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} {w : Fin (d + 1) → ℤ} (k : ℤ)
  (hdim : S.numVars = d + 1) (hUinv : tableToMatrix U (d + 1) (d + 1) * Uinv = 1)
  (hw : w ᵥ* tableToMatrix U (d + 1) (d + 1) = Pi.single (Fin.last d) 1)

/-- **Exact integer-solution bijection** between `ℤ^d`-solutions of `sliceSystem S U k` and
`ℤ^{d + 1}`-solutions of `S` on the hyperplane `w ⬝ᵥ x = k`. -/
def sliceSystemEquiv :
    { y : Fin d → ℤ // SatisfiesRows (sliceSystem S U k).rows y } ≃
      { x : Fin (d + 1) → ℤ // SatisfiesRows S.rows x ∧ w ⬝ᵥ x = k } where
  toFun y := ⟨tableToMatrix U (d + 1) (d + 1) *ᵥ Fin.snoc y.val k,
    (satisfiesRows_sliceSystem_iff hdim y.val).mp y.property, by
      rw [Matrix.dotProduct_mulVec, hw]
      simp [dotProduct, Pi.single_apply, Fin.snoc_last]⟩
  invFun x := ⟨Fin.init (Uinv *ᵥ x.val),
    (satisfiesRows_sliceSystem_iff hdim _).mpr <|
      (snoc_init_mulVec hUinv hw x.property.2).symm ▸ x.property.1⟩
  left_inv y := Subtype.ext <| funext fun j => by
    simp only [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hUinv, Matrix.one_mulVec, Fin.init_def,
      Fin.snoc_castSucc]
  right_inv x := Subtype.ext (snoc_init_mulVec hUinv hw x.property.2)

/-- Forward-map defining equation of `sliceSystemEquiv`. -/
@[simp, scoped grind =] theorem sliceSystemEquiv_apply (y) :
    (sliceSystemEquiv k hdim hUinv hw y).val =
      tableToMatrix U (d + 1) (d + 1) *ᵥ Fin.snoc y.val k := by rfl

/-- Inverse-map defining equation of `sliceSystemEquiv`. -/
@[simp, scoped grind =] theorem sliceSystemEquiv_symm_apply (x) :
    ((sliceSystemEquiv k hdim hUinv hw).symm x).val = Fin.init (Uinv *ᵥ x.val) := by rfl
end SliceEquiv

/-- **Box-bound transfer over any ordered commutative ring `R`** (e.g. `ℤ`, `ℚ`, `ℝ`): every
solution `y` of `sliceSystem S U k` satisfies `|y j| ≤ (d + 1) * M_inv * D`. -/
theorem sliceSystem_boxBound_transfer {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {S : AffineSliceState} {U : IntTable}
    {Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} {k M_inv : ℤ} {D : R}
    (hdim : S.numVars = d + 1) (hUinv : tableToMatrix U (d + 1) (d + 1) * Uinv = 1)
    (hM : ∀ i j : Fin (d + 1), |Uinv i j| ≤ M_inv)
    (hBox : ∀ x : Fin (d + 1) → R, SatisfiesRows S.rows x → ∀ i, |x i| ≤ D)
    {y : Fin d → R} (hy : SatisfiesRows (sliceSystem S U k).rows y) (j : Fin d) :
    |y j| ≤ ((d + 1 : ℕ) : R) * (M_inv : R) * D := by
  let UR := (tableToMatrix U (d + 1) (d + 1)).map (Int.cast : ℤ → R)
  let UinvR := Uinv.map (Int.cast : ℤ → R)
  have hUinvR : UinvR * UR = 1 := Matrix.ext fun a b => by
    have hmul := (Int.castRingHom R).map_matrix_mul Uinv (tableToMatrix U (d + 1) (d + 1)) a b
    rw [mul_eq_one_comm.mp hUinv] at hmul
    simpa [UR, UinvR, Matrix.one_apply] using hmul.symm
  set x := UR *ᵥ Fin.snoc y (k : R)
  have hx := (satisfiesRows_sliceSystem_cast_iff hdim y).mp hy
  rw [show y j = (UinvR *ᵥ x) j.castSucc by
      rw [Matrix.mulVec_mulVec, hUinvR, Matrix.one_mulVec, Fin.snoc_castSucc],
    Matrix.mulVec, dotProduct]
  have hMR (a b : Fin (d + 1)) : |UinvR a b| ≤ (M_inv : R) := by
    simpa [UinvR, Int.cast_abs] using (Int.cast_le (R := R)).mpr (hM a b)
  calc |∑ r : Fin (d + 1), UinvR j.castSucc r * x r|
      ≤ ∑ r : Fin (d + 1), |UinvR j.castSucc r * x r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin (d + 1), (M_inv : R) * D := Finset.sum_le_sum fun r _ =>
        abs_mul (UinvR j.castSucc r) (x r) ▸ mul_le_mul (hMR j.castSucc r) (hBox x hx r)
          (abs_nonneg _) ((abs_nonneg _).trans (hMR 0 0))
    _ = ((d + 1 : ℕ) : R) * (M_inv : R) * D := by simp [mul_assoc]

/-- **Box-bound transfer on `AffineSliceState`:** if `S` has box bound `D` over `R`
(e.g. `ℤ`, `ℚ`, or `ℝ`), then `sliceSystem S U k` has box bound `S.numVars * M_inv * D`. -/
theorem sliceSystem_hasBoxBound {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {S : AffineSliceState} {U : IntTable} {Uinv : Matrix (Fin S.numVars) (Fin S.numVars) ℤ}
    {k M_inv : ℤ} {D : R} (hUinv : tableToMatrix U S.numVars S.numVars * Uinv = 1)
    (hM : ∀ i j : Fin S.numVars, |Uinv i j| ≤ M_inv) (hBox : S.HasBoxBound D) :
    (sliceSystem S U k).HasBoxBound ((S.numVars : R) * (M_inv : R) * D) := by
  rcases S with ⟨_ | d, rows, orig, cols⟩
  · exact fun _ _ j => Fin.elim0 j
  · exact fun y hy j => sliceSystem_boxBound_transfer rfl hUinv hM hBox hy j

private theorem size_dotProduct_colVec_le {n b_a b_U : ℕ} {a : List ℤ} {U : IntTable} {j : ℕ}
    (ha : ∀ r < n, (a.getD r 0).natAbs.size ≤ b_a) (hU : ∀ r < n, (U.entry r j).natAbs.size ≤ b_U) :
    (ListMatrix.dotProduct n a (colVec n U j)).natAbs.size ≤ b_a + b_U + n.size := by
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  simpa only [List.length_map, List.length_range] using Int.size_natAbs_sum_le (b := b_a + b_U)
    (l := (List.range n).map fun r => a.getD r 0 * (colVec n U j).getD r 0) fun z hz => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hr' := List.mem_range.mp hr
      rw [show (colVec n U j).getD r 0 = U.entry r j by simp [colVec, hr']]
      exact (Int.size_natAbs_mul_le _ _).trans (Nat.add_le_add (ha r hr') (hU r hr'))

private theorem size_affine_colVec_le {n b_a b_U : ℕ} {c0 k : ℤ} {a : List ℤ} {U : IntTable}
    (hc0 : c0.natAbs.size ≤ b_a) (ha : ∀ r < n, (a.getD r 0).natAbs.size ≤ b_a)
    (hU : ∀ r < n, ∀ j < n, (U.entry r j).natAbs.size ≤ b_U) :
    (c0 + k * ListMatrix.dotProduct n a (colVec n U (n - 1))).natAbs.size ≤
      b_a + k.natAbs.size + b_U + n.size + 1 ∧
    (c0 - k * ListMatrix.dotProduct n a (colVec n U (n - 1))).natAbs.size ≤
      b_a + k.natAbs.size + b_U + n.size + 1 := by
  have hmul := (Int.size_natAbs_mul_le k _).trans
    (Nat.add_le_add_left (size_dotProduct_colVec_le ha fun r hr => hU r hr (n - 1) (by omega)) _)
  have hadd := Int.size_natAbs_add_le c0 (k * ListMatrix.dotProduct n a (colVec n U (n - 1)))
  have hsub := Int.size_natAbs_sub_le c0 (k * ListMatrix.dotProduct n a (colVec n U (n - 1)))
  omega

/-- **Linear bit-length growth on inequality rows** under `sliceSystem`. -/
theorem sliceSystem_row_size_le {S : AffineSliceState} {U : IntTable} {k : ℤ} {b_S b_U : ℕ}
    (hS : ∀ c ∈ S.rows,
      (∀ r < S.numVars, (c.coeffs.getD r 0).natAbs.size ≤ b_S) ∧ c.bound.natAbs.size ≤ b_S)
    (hU : ∀ r < S.numVars, ∀ j < S.numVars, (U.entry r j).natAbs.size ≤ b_U)
    {c' : LinearInequality} (hc' : c' ∈ (sliceSystem S U k).rows) :
    (∀ j, (c'.coeffs.getD j 0).natAbs.size ≤ b_S + b_U + S.numVars.size) ∧
      c'.bound.natAbs.size ≤ b_S + k.natAbs.size + b_U + S.numVars.size + 1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨hca, hcb⟩ := hS c hc
  refine ⟨fun j => ?_, (size_affine_colVec_le hcb hca hU).2⟩
  by_cases hj : j < S.numVars - 1
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    exact size_dotProduct_colVec_le hca fun r hr => hU r hr j (by omega)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

/-- **Linear bit-length growth on affine lifting data** under `sliceSystem`. -/
theorem sliceSystem_lift_size_le {S : AffineSliceState} {U : IntTable} (k : ℤ) {b_L b_U : ℕ}
    {i : ℕ} (hO : (S.liftOrigin.getD i 0).natAbs.size ≤ b_L)
    (hL : ∀ r < S.numVars, (S.liftCols.entry i r).natAbs.size ≤ b_L)
    (hU : ∀ r < S.numVars, ∀ j < S.numVars, (U.entry r j).natAbs.size ≤ b_U) :
    (∀ j, ((sliceSystem S U k).liftCols.entry i j).natAbs.size ≤ b_L + b_U + S.numVars.size) ∧
    ((sliceSystem S U k).liftOrigin.getD i 0).natAbs.size ≤
      b_L + k.natAbs.size + b_U + S.numVars.size + 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : i < S.liftCols.numRows ∧ j < S.numVars - 1
    · rw [sliceSystem, RowTable.entry_tabulate_of_lt _ h.1 h.2]
      exact size_dotProduct_colVec_le hL fun r hr => hU r hr j (by omega)
    · exact (sliceSystem_liftCols_wellFormed S U k).entry_eq_zero (i := i) (j := j)
        (by simpa using h) ▸ Nat.zero_le _
  · by_cases hi : i < S.liftCols.numRows
    · simp only [sliceSystem, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some]
      simpa only [List.getD_eq_getElem?_getD] using (size_affine_colVec_le hO hL hU).1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt (by simpa using hi))]
      exact Nat.zero_le _

/-- Hyperplane slicing `sliceSystem` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sliceSystem : ComputableInPolyTime
    (fun p : AffineSliceState × IntTable × ℤ => sliceSystem p.1 p.2.1 p.2.2)
    (encProd AffineSliceState.enc (encProd IntTable.enc encIntBin)) AffineSliceState.enc := by
  unfold sliceSystem colVec
  exact AffineSliceState.enc_mk_polyTime (by polytime) (by polytime [RowTable.entry])
    (by polytime [RowTable.entry])
    (polyTime_tabulate (by polytime) (by polytime) (by polytime [RowTable.entry]))

/-! ### Part 4: Direct polynomial-time 0D and 1D integer solvers -/

/-- Exact 0-variable integer linear inequality solver: `true` iff every row has `0 ≤ bound`. -/
def solveDimZero (rows : List LinearInequality) : Bool := rows.all fun c => decide (0 ≤ c.bound)

/-- Defining equation for `solveDimZero`. -/
theorem solveDimZero_eq (rows : List LinearInequality) :
    solveDimZero rows = rows.all fun c => decide (0 ≤ c.bound) := by rfl

/-- The empty 0-variable system is feasible. -/
@[simp, scoped grind =] theorem solveDimZero_nil : solveDimZero [] = true := by rfl

/-- **Exact 0D feasibility:** `solveDimZero rows = true` iff `rows` has a 0D integer solution. -/
theorem solveDimZero_eq_true_iff (rows : List LinearInequality) :
    solveDimZero rows = true ↔ ∃ x : Fin 0 → ℤ, SatisfiesRows rows x := by
  simp only [solveDimZero, SatisfiesRows, List.all_eq_true, decide_eq_true_eq,
    Finset.univ_eq_empty, Finset.sum_empty]
  exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩

/-- `solveDimZero` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_solveDimZero :
    ComputableInPolyTime solveDimZero LPFeasibility.encSystem encBool := by polytime [solveDimZero]

/-- Exact 1-variable integer linear inequality solver testing `0` and all Euclidean floor/ceiling
interval endpoints `b_i / a_i` (for `a_i > 0`) and `-(b_i / -a_i)` (for `a_i < 0`). -/
def solveDimOne (rows : List LinearInequality) : Option ℤ :=
  (0 :: rows.map fun c =>
    if 0 < c.coeffs.getD 0 0 then c.bound / c.coeffs.getD 0 0
    else if c.coeffs.getD 0 0 < 0 then -(c.bound / -c.coeffs.getD 0 0)
    else 0).find? fun x => rows.all fun c => decide (c.coeffs.getD 0 0 * x ≤ c.bound)

/-- The empty 1-variable system returns `some 0`. -/
@[simp, scoped grind =] theorem solveDimOne_nil : solveDimOne [] = some 0 := by rfl

private theorem mul_le_iff_le_ediv_of_pos {a b x : ℤ} (ha : 0 < a) : a * x ≤ b ↔ x ≤ b / a :=
  ⟨fun h => by nlinarith [Int.emod_add_mul_ediv b a, Int.emod_lt_of_pos b ha],
   fun h => by nlinarith [Int.emod_add_mul_ediv b a, Int.emod_nonneg b ha.ne']⟩

private theorem mul_le_iff_neg_ediv_le_of_neg {a b x : ℤ} (ha : a < 0) :
    a * x ≤ b ↔ -(b / -a) ≤ x := by
  have h := mul_le_iff_le_ediv_of_pos (a := -a) (b := b) (x := -x) (by omega)
  rw [show -a * -x = a * x by ring] at h
  omega

/-- **1D soundness:** any integer returned by `solveDimOne rows` satisfies every inequality row. -/
theorem solveDimOne_sound {rows : List LinearInequality} {x : ℤ} (h : solveDimOne rows = some x) :
    SatisfiesRows rows (fun _ : Fin 1 => x) := fun c hc => by
  have hsat := List.find?_some h
  simp only [List.all_eq_true, decide_eq_true_eq] at hsat
  simpa [Fin.sum_univ_one] using hsat c hc

/-- **1D completeness:** if `rows` has a 1D integer solution, `solveDimOne rows` returns `some`. -/
theorem solveDimOne_complete {rows : List LinearInequality} :
    (∃ x : Fin 1 → ℤ, SatisfiesRows rows x) → ∃ x₀ : ℤ, solveDimOne rows = some x₀ := by
  rintro ⟨x, hx⟩
  let a0 (c : LinearInequality) : ℤ := c.coeffs.getD 0 0
  have hx₀ : ∀ c ∈ rows, a0 c * x 0 ≤ c.bound := fun c hc => by
    simpa [a0, Fin.sum_univ_one] using hx c hc
  have hsat_of {y : ℤ} (hL : ∀ c ∈ rows, a0 c < 0 → -(c.bound / -a0 c) ≤ y)
      (hU : ∀ c ∈ rows, 0 < a0 c → y ≤ c.bound / a0 c) (c : LinearInequality) (hc : c ∈ rows) :
      a0 c * y ≤ c.bound := by
    rcases lt_trichotomy (a0 c) 0 with hlt | heq | hgt
    · exact (mul_le_iff_neg_ediv_le_of_neg hlt).mpr (hL c hc hlt)
    · rw [heq, zero_mul]
      exact zero_mul (x 0) ▸ heq ▸ hx₀ c hc
    · exact (mul_le_iff_le_ediv_of_pos hgt).mpr (hU c hc hgt)
  set lbs := ((rows.filter fun c => decide (a0 c < 0)).map fun c => -(c.bound / -a0 c)).toFinset
  set ubs := ((rows.filter fun c => decide (0 < a0 c)).map fun c => c.bound / a0 c).toFinset
  have hmemL {c} (hc : c ∈ rows) (hlt : a0 c < 0) : -(c.bound / -a0 c) ∈ lbs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hlt⟩, rfl⟩)
  have hmemU {c} (hc : c ∈ rows) (hgt : 0 < a0 c) : c.bound / a0 c ∈ ubs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hgt⟩, rfl⟩)
  have hfin {y : ℤ} (hy : y ∈ 0 :: rows.map fun c =>
      if 0 < a0 c then c.bound / a0 c else if a0 c < 0 then -(c.bound / -a0 c) else 0)
      (hs : ∀ c ∈ rows, a0 c * y ≤ c.bound) : ∃ x₀ : ℤ, solveDimOne rows = some x₀ :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      ⟨y, hy, List.all_eq_true.mpr fun c hc => decide_eq_true (hs c hc)⟩)
  by_cases hlb : lbs.Nonempty
  · obtain ⟨c₀, hc₀, hval⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.max'_mem lbs hlb))
    simp only [List.mem_filter, decide_eq_true_eq] at hc₀
    exact hfin (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨c₀, hc₀.1, by rw [ite_eq_right (by omega), ite_eq_left hc₀.2]⟩))
      (hsat_of (fun _ hc hlt => hval ▸ Finset.le_max' _ _ (hmemL hc hlt))
        fun _ hc hgt => ((mul_le_iff_neg_ediv_le_of_neg hc₀.2).mp (hx₀ c₀ hc₀.1)).trans
          ((mul_le_iff_le_ediv_of_pos hgt).mp (hx₀ _ hc)))
  · by_cases hub : ubs.Nonempty
    · obtain ⟨c₀, hc₀, hval⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.min'_mem ubs hub))
      simp only [List.mem_filter, decide_eq_true_eq] at hc₀
      exact hfin (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c₀, hc₀.1, by rw [ite_eq_left hc₀.2]⟩))
        (hsat_of (fun _ hc hlt => (hlb ⟨_, hmemL hc hlt⟩).elim)
          fun _ hc hgt => hval ▸ Finset.min'_le _ _ (hmemU hc hgt))
    · exact hfin List.mem_cons_self (hsat_of (fun _ hc hlt => (hlb ⟨_, hmemL hc hlt⟩).elim)
        fun _ hc hgt => (hub ⟨_, hmemU hc hgt⟩).elim)

/-- **Exact 1D feasibility:** `(solveDimOne rows).isSome` iff `rows` has a 1D integer solution. -/
theorem solveDimOne_isSome_iff (rows : List LinearInequality) :
    (solveDimOne rows).isSome ↔ ∃ x : Fin 1 → ℤ, SatisfiesRows rows x :=
  ⟨fun h => (Option.isSome_iff_exists.mp h).elim fun x hx => ⟨fun _ => x, solveDimOne_sound hx⟩,
   fun h => (solveDimOne_complete h).elim fun _ hx => by simp [hx]⟩

/-- **1D witness magnitude bound:** any solution returned by `solveDimOne rows` satisfies
`|x| ≤ B` whenever `0 ≤ B` and every row has `|c.bound| ≤ B`. -/
theorem abs_solveDimOne_le {rows : List LinearInequality} {x B : ℤ}
    (h : solveDimOne rows = some x) (hB0 : 0 ≤ B) (hB : ∀ c ∈ rows, |c.bound| ≤ B) :
    |x| ≤ B := by
  have hdiv {a b : ℤ} (hb : |b| ≤ B) : |b / a| ≤ B :=
    Int.abs_eq_natAbs _ ▸ (Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs b a)).trans
      (Int.abs_eq_natAbs b ▸ hb)
  rcases List.mem_cons.mp (List.mem_of_find?_eq_some h) with rfl | hmap
  · simpa using hB0
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmap
    split_ifs
    · exact hdiv (hB c hc)
    · rw [abs_neg]
      exact hdiv (hB c hc)
    · simpa using hB0

/-- `solveDimOne` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_solveDimOne :
    ComputableInPolyTime solveDimOne LPFeasibility.encSystem (encSilentOption encIntBin) :=
  findWithInput (by polytime) (by polytime)

/-! ### Non-vacuity and boundary witnesses -/

/-- Concrete extended Bézout witness on `(6, -10)`. -/
private example :
    let bz := intBezout 6 (-10)
    bz.gcd = 2 ∧ bz.coeffA * 6 + bz.coeffB * (-10) = 2 ∧ |bz.coeffA| ≤ 10 ∧ |bz.coeffB| ≤ 6 :=
  ⟨by simp [intBezout_gcd], by simpa [intBezout_gcd] using intBezout_eq 6 (-10),
   by simpa using abs_intBezout_coeffA_le 6 (-10), by simpa using abs_intBezout_coeffB_le 6 (-10)⟩

/-- Concrete primitive vector normalization witness on `[6, -10, 4]`. -/
private example : primitiveVec [6, -10, 4] = [3, -5, 2] := by decide

/-- Concrete 2D unimodular completion witness on primitive normal `w = [3, 5]`. -/
private example :
    let res := unimodularComplete [3, 5]
    tableToMatrix res.mat 2 2 * tableToMatrix res.inv 2 2 = 1 ∧
      |(tableToMatrix res.mat 2 2).det| = 1 ∧ (fun i : Fin 2 => ([3, 5] : List ℤ).getD i.val 0) ᵥ*
        tableToMatrix res.mat 2 2 = Pi.single (Fin.last 1) 1 :=
  ⟨unimodularComplete_mul_inv [3, 5], abs_det_unimodularComplete [3, 5],
   unimodularComplete_vecMul rfl (by decide)⟩

/-- Concrete 2D hyperplane slice witness exercising `sliceSystem` row length and `HasBoxBound`. -/
private example :
    let res := unimodularComplete [3, 5]
    let S := AffineSliceState.init 2 [⟨[1, 0], 4⟩, ⟨[-1, 0], 4⟩, ⟨[0, 1], 4⟩, ⟨[0, -1], 4⟩]
    let S' := sliceSystem S res.mat 8
    S'.numVars = 1 ∧ (∀ c' ∈ S'.rows, c'.coeffs.length = 1) ∧
      (S.HasBoxBound (4 : ℚ) → S'.HasBoxBound ((2 : ℚ) * (10 : ℤ) * 4)) :=
  ⟨rfl, fun _ hc' => length_coeffs_of_mem_sliceSystem_rows hc',
   sliceSystem_hasBoxBound (Uinv := tableToMatrix (unimodularComplete [3, 5]).inv 2 2)
     (unimodularComplete_mul_inv [3, 5]) fun i j =>
     (abs_entry_unimodularComplete_le (w := [3, 5]) (M := 5) (by norm_num) (by decide)
       i.val j.val).2⟩

/-- Concrete 0D and 1D feasible/infeasible boundary witnesses. -/
private example :
    solveDimZero [⟨[], 0⟩, ⟨[], 3⟩] = true ∧ solveDimZero [⟨[], 2⟩, ⟨[], -1⟩] = false ∧
      solveDimOne [⟨[2], 5⟩, ⟨[-3], -4⟩] = some 2 ∧ solveDimOne [⟨[2], 3⟩, ⟨[-2], -4⟩] = none ∧
      solveDimOne [⟨[2], 3⟩, ⟨[-2], -3⟩] = none := by decide

end Cslib.Algorithms.IntegerProgramming
