/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.SplitDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Dense rectangular integer matrix multiplication via Schönhage's tensor

Specializes Schönhage's exact rank-10 tensor decomposition (`Schonhage.Full`, `Schonhage.Tiling`,
`Schonhage.MaskTable`) to the dense rectangular regime `L = 10 * m` with thin dimension
`D m = 4 ^ m`, outer block dimension `N0 (10 * m) m = 3 ^ (9 * m)`, and `K = (10 * m).choose m`.
At this depth `j = m` maximizes the binomial term `(10 * m).choose j * 9 ^ (10 * m - j)` in
`10 ^ (10 * m) = (1 + 9) ^ (10 * m)`, yielding `numBands^2 * 10^(10*m) ≤ 16 * (10*m + 1) * N^2`
whenever `(4 ^ m) ^ 9 ≤ N`.

The module also packages the explicit cyclic-radix `List ℤ` realization of the `7 → 10` encoding
transforms (`encodeBandA`, `encodeBandB`) and `10 → 10` decoding transform (`decodeBandC`), both
for a single band and batched across `T` concatenated bands, proving exact agreement with
`Schonhage.Full.bandArray_eq_mul`.

## Main definitions

* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.phiCoeff`, `.psiCoeff`, `.chiCoeff`:
  flat digit coefficient tables for encoding and decoding.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.radixLinearPass`, `.radixStep`,
  `.radixTransform`: cyclic-radix `bIn → bOut` linear transform over `List ℤ`.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.encodeBandA`, `.encodeBandB`,
  `.decodeBandC`: `7 → 10` left/right encoders and `10 → 10` decoder over `List ℤ`.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.bandEntry`: flat base-7 band entry
  matching `bandArrayL`/`bandArrayR` under `MaskTable.layout`.

## Main results

* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.ten_pow_le_mul_M`:
  `10 ^ (10 * m) ≤ (10 * m + 1) * M (10 * m) m`.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.bandSize_le_D_pow_nine`:
  `bandSize (10 * m) m ≤ D m ^ 9`.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.numBands_sq_mul_ten_pow_le`:
  `numBands (10 * m) m N ^ 2 * 10 ^ (10 * m) ≤ 16 * (10 * m + 1) * N ^ 2` when `D m ^ 9 ≤ N`.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.decodeBandC_batched_eq_mul`:
  batched cyclic-radix encode/multiply/decode recovers `(X * Y) I J` for every `I J : Fin N`.
* `Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect.decodeBandC_single_eq_mul`:
  single-tile specialization agreeing directly with `Full.bandArray_eq_mul`.

## References

* Specializes the exact rank-10 tensor decomposition of [AlmanWilliams2026, Section 2]
  (based on Schönhage's partial matrix multiplication tensor).
-/

public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect

/-! ### Dense parameter bounds at `L = 10 * m` -/

/-- At `L = 10 * m`, the outer block dimension `N0 (10 * m) m` is `3 ^ (9 * m)`. -/
theorem N0_ten_mul (m : ℕ) : N0 (10 * m) m = 3 ^ (9 * m) := by
  simp [N0, show 10 * m - m = 9 * m by omega]

/-- At `L = 10 * m`, the block-count parameter `M (10 * m) m` is
`(10 * m).choose m * (3 ^ (9 * m)) ^ 2`. -/
theorem M_ten_mul (m : ℕ) : M (10 * m) m = Nat.choose (10 * m) m * (3 ^ (9 * m)) ^ 2 := by
  rw [M, K, N0_ten_mul]

private theorem choose_mul_nine_pow_step (m j : ℕ) (hj : j < 10 * m) :
    9 * (j + 1) * ((10 * m).choose (j + 1) * 9 ^ (10 * m - (j + 1))) =
      (10 * m - j) * ((10 * m).choose j * 9 ^ (10 * m - j)) := by
  have hch := Nat.choose_succ_right_eq (10 * m) j
  have hpow : 9 * 9 ^ (10 * m - (j + 1)) = 9 ^ (10 * m - j) := by
    rw [← pow_succ', show 10 * m - (j + 1) + 1 = 10 * m - j by omega]
  calc 9 * (j + 1) * ((10 * m).choose (j + 1) * 9 ^ (10 * m - (j + 1)))
      = ((10 * m).choose (j + 1) * (j + 1)) * (9 * 9 ^ (10 * m - (j + 1))) := by ring
    _ = ((10 * m).choose j * (10 * m - j)) * 9 ^ (10 * m - j) := by rw [hch, hpow]
    _ = (10 * m - j) * ((10 * m).choose j * 9 ^ (10 * m - j)) := by ring

private theorem choose_mul_nine_pow_le_peak (m j : ℕ) (hj : j ≤ 10 * m) :
    (10 * m).choose j * 9 ^ (10 * m - j) ≤ (10 * m).choose m * 9 ^ (10 * m - m) := by
  let f (k : ℕ) := (10 * m).choose k * 9 ^ (10 * m - k)
  change f j ≤ f m
  have hinc : ∀ k < m, f k ≤ f (k + 1) := fun k hk => by
    have hstep := choose_mul_nine_pow_step m k (by omega)
    have hle : 9 * (k + 1) * f k ≤ 9 * (k + 1) * f (k + 1) := by
      dsimp only [f]
      rw [hstep]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have hdec : ∀ k, m ≤ k → k < 10 * m → f (k + 1) ≤ f k := fun k hmk hk => by
    have hstep := choose_mul_nine_pow_step m k hk
    have hle : 9 * (k + 1) * f (k + 1) ≤ 9 * (k + 1) * f k := by
      dsimp only [f]
      rw [hstep]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  rcases le_total j m with hjm | hmj
  · have hstep : ∀ k, j ≤ k → k ≤ m → f j ≤ f k := fun k hjk hkm => by
      induction hjk with
      | refl => exact le_rfl
      | @step k _ ih => exact (ih (by omega)).trans (hinc k (by omega))
    exact hstep m hjm le_rfl
  · induction hmj with
    | refl => exact le_rfl
    | @step k hmk ih => exact (hdec k hmk (by omega)).trans (ih (by omega))

private theorem ten_pow_eq_sum_choose (m : ℕ) :
    10 ^ (10 * m) = ∑ j ∈ range (10 * m + 1), (10 * m).choose j * 9 ^ (10 * m - j) := by
  have h := add_pow (1 : ℕ) 9 (10 * m)
  rw [show (1 : ℕ) + 9 = 10 by decide] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  simp only [one_pow, one_mul, Nat.cast_id, mul_comm]

private theorem peak_eq_M (m : ℕ) :
    (10 * m).choose m * 9 ^ (10 * m - m) = M (10 * m) m := by
  have h9 : 9 ^ (9 * m) = (3 ^ (9 * m)) ^ 2 := by
    calc 9 ^ (9 * m) = (3 ^ 2) ^ (9 * m) := by norm_num
      _ = 3 ^ (2 * (9 * m)) := by rw [← pow_mul]
      _ = 3 ^ (9 * m * 2) := by rw [mul_comm]
      _ = (3 ^ (9 * m)) ^ 2 := by rw [pow_mul]
  rw [M_ten_mul, show 10 * m - m = 9 * m by omega, h9]

/-- At `L = 10 * m`, `M (10 * m) m` is a single binomial summand of `10 ^ (10 * m)`. -/
theorem M_le_ten_pow (m : ℕ) : M (10 * m) m ≤ 10 ^ (10 * m) := by
  rw [← peak_eq_M, ten_pow_eq_sum_choose]
  exact single_le_sum (f := fun j => (10 * m).choose j * 9 ^ (10 * m - j))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

/-- At `L = 10 * m`, `j = m` maximizes `(10 * m).choose j * 9 ^ (10 * m - j)`, so
`10 ^ (10 * m) ≤ (10 * m + 1) * M (10 * m) m`. -/
theorem ten_pow_le_mul_M (m : ℕ) :
    10 ^ (10 * m) ≤ (10 * m + 1) * (Nat.choose (10 * m) m * (3 ^ (9 * m)) ^ 2) := by
  rw [← M_ten_mul, ← peak_eq_M, ten_pow_eq_sum_choose]
  calc ∑ j ∈ range (10 * m + 1), (10 * m).choose j * 9 ^ (10 * m - j)
      ≤ ∑ _j ∈ range (10 * m + 1), (10 * m).choose m * 9 ^ (10 * m - m) :=
        sum_le_sum fun j hj =>
          choose_mul_nine_pow_le_peak m j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = (10 * m + 1) * ((10 * m).choose m * 9 ^ (10 * m - m)) := by simp

/-- At `L = 10 * m`, the band dimension `bandSize (10 * m) m` is at most `D m ^ 9 = (4 ^ m) ^ 9`.
-/
theorem bandSize_le_D_pow_nine (m : ℕ) : bandSize (10 * m) m ≤ D m ^ 9 := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
  have h1 : bandSize (10 * m) m ^ 2 ≤ M (10 * m) m := by
    rw [bandSize, mul_pow, M]
    exact Nat.mul_le_mul_right _ (K0_sq_le_K (10 * m) m)
  have h2 : 10 ^ (10 * m) ≤ (D m ^ 9) ^ 2 := by
    calc 10 ^ (10 * m) = (10 ^ 5) ^ (2 * m) := by
          rw [← pow_mul, show 5 * (2 * m) = 10 * m by ring]
      _ ≤ (4 ^ 9) ^ (2 * m) := Nat.pow_le_pow_left (by decide : 10 ^ 5 ≤ 4 ^ 9) (2 * m)
      _ = (D m ^ 9) ^ 2 := by
          rw [D, ← pow_mul, ← pow_mul, ← pow_mul, show 9 * (2 * m) = m * (9 * 2) by ring]
  exact (h1.trans (M_le_ten_pow m)).trans h2

/-- In the dense rectangular regime `D m ^ 9 ≤ N`, the total number of tensor leaves across all
`numBands (10 * m) m N ^ 2` tiles is at most `16 * (10 * m + 1) * N ^ 2`. -/
theorem numBands_sq_mul_ten_pow_le {m N : ℕ} (hN : D m ^ 9 ≤ N) :
    numBands (10 * m) m N ^ 2 * 10 ^ (10 * m) ≤ 16 * (10 * m + 1) * N ^ 2 := by
  have hband : K0 (10 * m) m * N0 (10 * m) m ≤ N := (bandSize_le_D_pow_nine m).trans hN
  have hpad : padN (10 * m) m N ≤ 2 * N := padN_le_two_mul (10 * m) m N hband
  have htiles : numBands (10 * m) m N ^ 2 * M (10 * m) m ≤ 4 * padN (10 * m) m N ^ 2 := by
    simpa only [card_tiles] using card_tiles_mul_M_le (10 * m) m N
  have hM : 10 ^ (10 * m) ≤ (10 * m + 1) * M (10 * m) m := by
    simpa only [M_ten_mul] using ten_pow_le_mul_M m
  calc numBands (10 * m) m N ^ 2 * 10 ^ (10 * m)
      ≤ numBands (10 * m) m N ^ 2 * ((10 * m + 1) * M (10 * m) m) :=
        Nat.mul_le_mul_left _ hM
    _ = (10 * m + 1) * (numBands (10 * m) m N ^ 2 * M (10 * m) m) := by ring
    _ ≤ (10 * m + 1) * (4 * padN (10 * m) m N ^ 2) := Nat.mul_le_mul_left _ htiles
    _ ≤ (10 * m + 1) * (4 * (2 * N) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hpad 2))
    _ = 16 * (10 * m + 1) * N ^ 2 := by ring

/-! ### Flat digit dictionaries and coefficient tables -/

private def leftOfFin (s : Fin 7) : LeftVar :=
  if h : s.val < 3 then .x ⟨s.val, h⟩
  else .p ⟨(s.val - 3) / 2, by omega⟩ ⟨(s.val - 3) % 2, Nat.mod_lt _ (by decide)⟩

private def rightOfFin (s : Fin 7) : RightVar :=
  if h : s.val < 3 then .y ⟨s.val, h⟩
  else .q ⟨(s.val - 3) / 2, by omega⟩ ⟨(s.val - 3) % 2, Nat.mod_lt _ (by decide)⟩

private def termOfFin (t : Fin 10) : Term :=
  if h : t.val < 9 then .P ⟨t.val / 3, by omega⟩ ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
  else .P0

private def outOfFin (t : Fin 10) : OutVar :=
  if h : t.val < 9 then .z ⟨t.val / 3, by omega⟩ ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
  else .z0

private def leftEquiv : Fin 7 ≃ LeftVar where
  toFun := leftOfFin
  invFun
    | .x i => ⟨i.val, by omega⟩
    | .p i j => ⟨3 + 2 * i.val + j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

private def rightEquiv : Fin 7 ≃ RightVar where
  toFun := rightOfFin
  invFun
    | .y j => ⟨j.val, by omega⟩
    | .q i j => ⟨3 + 2 * i.val + j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

private def termEquiv : Fin 10 ≃ Term where
  toFun := termOfFin
  invFun
    | .P i j => ⟨3 * i.val + j.val, by omega⟩
    | .P0 => 9
  left_inv := by decide
  right_inv := by decide

private def outEquiv : Fin 10 ≃ OutVar where
  toFun := outOfFin
  invFun
    | .z i j => ⟨3 * i.val + j.val, by omega⟩
    | .z0 => 9
  left_inv := by decide
  right_inv := by decide

/-- Flat left-encoder coefficient table `phi (termOfFin (t % 10)) (leftOfFin (s % 7))`. -/
@[expose] def phiCoeff (t s : ℕ) : ℤ :=
  let tm : Term :=
    if h : t % 10 < 9 then .P ⟨t % 10 / 3, by omega⟩ ⟨t % 10 % 3, Nat.mod_lt _ (by decide)⟩
    else .P0
  let lv : LeftVar :=
    if h : s % 7 < 3 then .x ⟨s % 7, h⟩
    else .p ⟨(s % 7 - 3) / 2, by omega⟩ ⟨(s % 7 - 3) % 2, Nat.mod_lt _ (by decide)⟩
  phi tm lv

/-- Flat right-encoder coefficient table `psi (termOfFin (t % 10)) (rightOfFin (s % 7))`. -/
@[expose] def psiCoeff (t s : ℕ) : ℤ :=
  let tm : Term :=
    if h : t % 10 < 9 then .P ⟨t % 10 / 3, by omega⟩ ⟨t % 10 % 3, Nat.mod_lt _ (by decide)⟩
    else .P0
  let rv : RightVar :=
    if h : s % 7 < 3 then .y ⟨s % 7, h⟩
    else .q ⟨(s % 7 - 3) / 2, by omega⟩ ⟨(s % 7 - 3) % 2, Nat.mod_lt _ (by decide)⟩
  psi tm rv

/-- Flat decoder coefficient table `chi (termOfFin (s % 10)) (outOfFin (t % 10))`. -/
@[expose] def chiCoeff (t s : ℕ) : ℤ :=
  let tm : Term :=
    if h : s % 10 < 9 then .P ⟨s % 10 / 3, by omega⟩ ⟨s % 10 % 3, Nat.mod_lt _ (by decide)⟩
    else .P0
  let ov : OutVar :=
    if h : t % 10 < 9 then .z ⟨t % 10 / 3, by omega⟩ ⟨t % 10 % 3, Nat.mod_lt _ (by decide)⟩
    else .z0
  chi tm ov

private theorem phiCoeff_eq (t : Fin 10) (s : Fin 7) :
    phiCoeff t.val s.val = phi (termOfFin t) (leftOfFin s) := by
  simp [phiCoeff, termOfFin, leftOfFin, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt s.isLt]

private theorem psiCoeff_eq (t : Fin 10) (s : Fin 7) :
    psiCoeff t.val s.val = psi (termOfFin t) (rightOfFin s) := by
  simp [psiCoeff, termOfFin, rightOfFin, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt s.isLt]

private theorem chiCoeff_eq (t s : Fin 10) :
    chiCoeff t.val s.val = chi (termOfFin s) (outOfFin t) := by
  simp [chiCoeff, termOfFin, outOfFin, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt s.isLt]

/-- Every entry of `phiCoeff` has absolute value at most `1`. -/
theorem abs_phiCoeff_le_one (t s : ℕ) : |phiCoeff t s| ≤ 1 :=
  abs_phi_le_one _ _

/-- Every entry of `psiCoeff` has absolute value at most `1`. -/
theorem abs_psiCoeff_le_one (t s : ℕ) : |psiCoeff t s| ≤ 1 :=
  abs_psi_le_one _ _

/-- Every entry of `chiCoeff` has absolute value at most `1`. -/
theorem abs_chiCoeff_le_one (t s : ℕ) : |chiCoeff t s| ≤ 1 := by
  have h (tm : Term) (ov : OutVar) : |chi tm ov| ≤ 1 := by
    rw [chi_eq_ite]
    split_ifs <;> decide
  exact h _ _

/-! ### Cyclic-radix streaming linear transform over `List ℤ` -/

/-- Tail-recursive streaming pass combining each block of `bIn` consecutive entries by weights `w`.
-/
@[expose] def radixPassLoop (bIn : ℕ) (w : ℕ → ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | r, acc, x :: xs =>
    let acc' := acc + w r * x
    if r + 1 = bIn then acc' :: radixPassLoop bIn w 0 0 xs
    else radixPassLoop bIn w (r + 1) acc' xs

/-- Combine each consecutive block of `bIn` entries via `∑ s < bIn, w s * xs[bIn * q + s]`. -/
@[expose] def radixLinearPass (bIn : ℕ) (w : ℕ → ℤ) (xs : List ℤ) : List ℤ :=
  radixPassLoop bIn w 0 0 xs

/-- One cyclic-radix `bIn → bOut` coordinate pass over a flat `List ℤ`. -/
@[expose] def radixStep (bIn bOut : ℕ) (c : ℕ → ℕ → ℤ) (xs : List ℤ) : List ℤ :=
  (List.range bOut).flatMap fun t => radixLinearPass bIn (c t) xs

/-- `L`-level cyclic-radix `bIn → bOut` transform over a flat `List ℤ`. -/
@[expose] def radixTransform (bIn bOut : ℕ) (c : ℕ → ℕ → ℤ) (L : ℕ) (xs : List ℤ) : List ℤ :=
  (radixStep bIn bOut c)^[L] xs

/-- `7 → 10` left-band encoder via `L` cyclic-radix passes. -/
@[expose] def encodeBandA (L : ℕ) (xs : List ℤ) : List ℤ :=
  radixTransform 7 10 phiCoeff L xs

/-- `7 → 10` right-band encoder via `L` cyclic-radix passes. -/
@[expose] def encodeBandB (L : ℕ) (xs : List ℤ) : List ℤ :=
  radixTransform 7 10 psiCoeff L xs

/-- `10 → 10` tile decoder via `L` cyclic-radix passes. -/
@[expose] def decodeBandC (L : ℕ) (xs : List ℤ) : List ℤ :=
  radixTransform 10 10 chiCoeff L xs

private theorem radixPassLoop_chunk {bIn : ℕ} (w : ℕ → ℤ) :
    ∀ {k r : ℕ}, 1 ≤ k → r + k = bIn → ∀ (acc : ℤ) (ys rest : List ℤ), ys.length = k →
      radixPassLoop bIn w r acc (ys ++ rest) =
        (acc + ∑ i : Fin k, w (r + i.val) * ys.getD i.val 0) ::
          radixPassLoop bIn w 0 0 rest
  | 0, _, hk, _, _, _, _, _ => by omega
  | 1, r, _, hkr, acc, ys, rest, hys => by
    rcases ys with _ | ⟨y, _ | ⟨_, _⟩⟩
    · simp at hys
    · simp [radixPassLoop, hkr]
    · simp at hys
  | k + 2, r, _, hkr, acc, ys, rest, hys => by
    rcases ys with _ | ⟨y, ys'⟩
    · simp at hys
    · have hys' : ys'.length = k + 1 := by simpa using hys
      have hne : r + 1 ≠ bIn := by omega
      rw [List.cons_append, radixPassLoop, ite_eq_right hne,
        radixPassLoop_chunk w (k := k + 1) (r := r + 1) (by omega) (by omega)
          (acc + w r * y) ys' rest hys']
      congr 1
      rw [add_assoc]
      congr 1
      symm
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) (by simp) ?_
      refine sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, List.getD_cons_succ, show r + (i.val + 1) = r + 1 + i.val by omega]

/-- Specification of `radixLinearPass` on lists whose length is a multiple `bIn * Q`. -/
theorem radixLinearPass_spec {bIn Q : ℕ} (hb : 0 < bIn) (w : ℕ → ℤ) (xs : List ℤ)
    (hxs : xs.length = bIn * Q) :
    (radixLinearPass bIn w xs).length = Q ∧
      ∀ q < Q,
        (radixLinearPass bIn w xs)[q]? =
          some (∑ s : Fin bIn, w s.val * xs.getD (bIn * q + s.val) 0) := by
  induction Q generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hxs)
    subst hnil
    exact ⟨rfl, fun q hq => by omega⟩
  | succ Q ih =>
    have hle : bIn ≤ xs.length := by rw [hxs]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos Q)
    have htake : (xs.take bIn).length = bIn := by rw [List.length_take]; exact Nat.min_eq_left hle
    have hdrop : (xs.drop bIn).length = bIn * Q := by
      rw [List.length_drop, hxs, Nat.mul_succ, Nat.add_sub_cancel]
    have hstep : radixLinearPass bIn w xs =
        (∑ s : Fin bIn, w s.val * xs.getD s.val 0) :: radixLinearPass bIn w (xs.drop bIn) := by
      conv_lhs => rw [radixLinearPass, ← List.take_append_drop bIn xs]
      rw [radixPassLoop_chunk w hb (Nat.zero_add bIn) 0 (xs.take bIn) (xs.drop bIn) htake]
      congr 1
      rw [zero_add]
      refine sum_congr rfl fun s _ => ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt s.isLt]
    obtain ⟨hlen, hget⟩ := ih (xs.drop bIn) hdrop
    rw [hstep]
    refine ⟨by simp [hlen], fun q hq => ?_⟩
    cases q with
    | zero => simp only [List.getElem?_cons_zero, Nat.mul_zero, Nat.zero_add]
    | succ q =>
      simp only [List.getElem?_cons_succ]
      rw [hget q (by omega)]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
        show bIn + (bIn * q + s.val) = bIn * (q + 1) + s.val by ring]

/-- Length of `radixLinearPass bIn w xs` never exceeds `xs.length`. -/
theorem length_radixLinearPass_le (bIn : ℕ) (w : ℕ → ℤ) (xs : List ℤ) :
    (radixLinearPass bIn w xs).length ≤ xs.length := by
  have hloop : ∀ r acc (l : List ℤ), (radixPassLoop bIn w r acc l).length ≤ l.length := by
    intro r acc l
    induction l generalizing r acc with
    | nil => simp [radixPassLoop]
    | cons x t ih =>
      rw [radixPassLoop]
      split_ifs <;> simp only [List.length_cons]
      · exact Nat.succ_le_succ (ih 0 0)
      · exact (ih _ _).trans (Nat.le_succ _)
  exact hloop 0 0 xs

private theorem radixStep_spec {bIn bOut Q : ℕ} (hb : 0 < bIn) (c : ℕ → ℕ → ℤ) (xs : List ℤ)
    (hxs : xs.length = bIn * Q) :
    (radixStep bIn bOut c xs).length = bOut * Q ∧
      ∀ t < bOut, ∀ q < Q,
        (radixStep bIn bOut c xs)[t * Q + q]? =
          some (∑ s : Fin bIn, c t s.val * xs.getD (bIn * q + s.val) 0) := by
  have hpass (t : ℕ) := radixLinearPass_spec hb (c t) xs hxs
  have hflat_len (n : ℕ) :
      ((List.range n).flatMap fun u => radixLinearPass bIn (c u) xs).length = n * Q := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => Q) fun u _ => (hpass u).1,
      List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  refine ⟨hflat_len bOut, fun t ht q hq => ?_⟩
  have hsplit : List.range bOut =
      List.range t ++ t :: (List.range (bOut - t - 1)).map (t + 1 + ·) := by
    have h1 : bOut = t + 1 + (bOut - t - 1) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
  rw [radixStep, hsplit, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [hflat_len t]; omega), hflat_len t, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [(hpass t).1]; exact hq)]
  exact (hpass t).2 q hq

/-- Length of the `j`-th iterate of `radixStep` on a batched input of length `bIn ^ L * T`. -/
theorem length_iterate_radixStep {bIn bOut L T j : ℕ} (hb : 0 < bIn) (c : ℕ → ℕ → ℤ)
    (xs : List ℤ) (hxs : xs.length = bIn ^ L * T) (hj : j ≤ L) :
    ((radixStep bIn bOut c)^[j] xs).length = bIn ^ (L - j) * (T * bOut ^ j) := by
  induction j with
  | zero => simpa using hxs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (by omega)
    have hpow : bIn ^ (L - j) = bIn * bIn ^ (L - (j + 1)) := by
      rw [← pow_succ', show L - (j + 1) + 1 = L - j by omega]
    have hprev' : ((radixStep bIn bOut c)^[j] xs).length =
        bIn * (bIn ^ (L - (j + 1)) * (T * bOut ^ j)) := by
      rw [hprev, hpow]
      ring
    rw [(radixStep_spec hb c _ hprev').1, pow_succ]
    ring

/-- Magnitude growth of `radixLinearPass` under `|w s| ≤ 1`. -/
theorem abs_mem_radixLinearPass_le {bIn : ℕ} (hb : 0 < bIn) {w : ℕ → ℤ}
    (hw : ∀ s < bIn, |w s| ≤ 1) {xs : List ℤ} {A : ℤ}
    (hxs : ∀ x ∈ xs, |x| ≤ A) {z : ℤ} (hz : z ∈ radixLinearPass bIn w xs) :
    |z| ≤ (bIn : ℤ) * A := by
  have hloop : ∀ (r : ℕ) (acc : ℤ) (l : List ℤ), r < bIn → |acc| ≤ (r : ℤ) * A →
      (∀ x ∈ l, |x| ≤ A) → ∀ y ∈ radixPassLoop bIn w r acc l, |y| ≤ (bIn : ℤ) * A := by
    intro r acc l
    induction l generalizing r acc with
    | nil =>
      intro _ _ _ _ hy
      simp [radixPassLoop] at hy
    | cons x t ih =>
      intro hr hacc hl y hy
      have hx := hl x (List.mem_cons_self ..)
      have hmul : |w r * x| ≤ A := by
        rw [abs_mul]
        exact (mul_le_mul (hw r hr) hx (abs_nonneg _) zero_le_one).trans (by simp)
      have hacc' : |acc + w r * x| ≤ ((r + 1 : ℕ) : ℤ) * A := by
        calc |acc + w r * x| ≤ |acc| + |w r * x| := abs_add_le _ _
          _ ≤ (r : ℤ) * A + A := add_le_add hacc hmul
          _ = ((r + 1 : ℕ) : ℤ) * A := by push_cast; ring
      rw [radixPassLoop] at hy
      split_ifs at hy with hfull
      · rcases List.mem_cons.mp hy with rfl | hy'
        · simpa [hfull] using hacc'
        · exact ih 0 0 hb (by simp) (fun a ha => hl a (List.mem_cons_of_mem _ ha)) y hy'
      · exact ih (r + 1) (acc + w r * x) (by omega) hacc'
          (fun a ha => hl a (List.mem_cons_of_mem _ ha)) y hy
  exact hloop 0 0 xs hb (by simp) hxs z hz

/-- Magnitude growth across `j` iterates of `radixStep` when all coefficients have `|c t s| ≤ 1`.
-/
theorem abs_mem_iterate_radixStep_le {bIn bOut : ℕ} (hb : 0 < bIn) {c : ℕ → ℕ → ℤ}
    (hc : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1) {xs : List ℤ} {A : ℤ}
    (hxs : ∀ x ∈ xs, |x| ≤ A) :
    ∀ (j : ℕ), ∀ z ∈ (radixStep bIn bOut c)^[j] xs, |z| ≤ (bIn : ℤ) ^ j * A := by
  intro j
  induction j with
  | zero => simpa using hxs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    rw [radixStep, List.mem_flatMap] at hz
    obtain ⟨t, ht, hz'⟩ := hz
    have hstep := abs_mem_radixLinearPass_le hb (hc t (List.mem_range.mp ht)) ih hz'
    calc |z| ≤ (bIn : ℤ) * ((bIn : ℤ) ^ j * A) := hstep
      _ = (bIn : ℤ) ^ (j + 1) * A := by rw [pow_succ']; ring

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) : a + c * b < c * d := by
  calc a + c * b < c + c * b := Nat.add_lt_add_right ha _
    _ = c * (b + 1) := by ring
    _ ≤ c * d := Nat.mul_le_mul_left c hb

private theorem sum_fin_pow_succ {b j : ℕ} (f : Fin (b ^ (j + 1)) → ℤ) :
    ∑ v' : Fin (b ^ (j + 1)), f v' =
      ∑ s : Fin b, ∑ v : Fin (b ^ j),
        f ⟨v.val + b ^ j * s.val, (pow_succ b j).symm ▸ mul_add_lt_mul v.isLt s.isLt⟩ := by
  rw [← Fintype.sum_prod_type']
  let e : Fin b × Fin (b ^ j) ≃ Fin (b ^ (j + 1)) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_succ, mul_comm]))
  exact (Fintype.sum_equiv e _ _ fun ⟨s, v⟩ => by
    refine congrArg f (Fin.ext ?_)
    simp [e, finProdFinEquiv]).symm

private theorem digit_add_mul_pow {b j i : ℕ} (hb : 0 < b) (hi : i < j) (x y : ℕ) :
    (x + b ^ j * y) / b ^ i % b = x / b ^ i % b := by
  have hpow : b ^ j = b ^ i * (b * b ^ (j - i - 1)) := by
    rw [← pow_succ', ← pow_add, show i + (j - i - 1 + 1) = j by omega]
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos hb), mul_assoc,
    Nat.add_mul_mod_self_left]

private theorem getElem?_iterate_radixStep_step {bIn bOut L T j : ℕ} (hb : 0 < bIn)
    (hbOut : 0 < bOut) (c : ℕ → ℕ → ℤ) (xs : List ℤ) (hxs : xs.length = bIn ^ L * T)
    (hj : j + 1 ≤ L)
    (ih : ∀ β < T, ∀ p < bOut ^ j, ∀ r < bIn ^ (L - j),
      ((radixStep bIn bOut c)^[j] xs)[r + bIn ^ (L - j) * (β + T * p)]? =
        some (∑ v : Fin (bIn ^ j),
          (∏ i : Fin j, c (p / bOut ^ i.val % bOut) (v.val / bIn ^ i.val % bIn)) *
            xs.getD (v.val + bIn ^ j * r + bIn ^ L * β) 0))
    {β p' r' : ℕ} (hβ : β < T) (hp' : p' < bOut ^ (j + 1)) (hr' : r' < bIn ^ (L - (j + 1))) :
    ((radixStep bIn bOut c)^[j + 1] xs)[r' + bIn ^ (L - (j + 1)) * (β + T * p')]? =
      some (∑ v' : Fin (bIn ^ (j + 1)),
        (∏ i : Fin (j + 1), c (p' / bOut ^ i.val % bOut) (v'.val / bIn ^ i.val % bIn)) *
          xs.getD (v'.val + bIn ^ (j + 1) * r' + bIn ^ L * β) 0) := by
  rw [Function.iterate_succ_apply']
  have hprev := length_iterate_radixStep (bOut := bOut) hb c xs hxs (by omega : j ≤ L)
  have hpowL : bIn ^ (L - j) = bIn * bIn ^ (L - (j + 1)) := by
    rw [← pow_succ', show L - (j + 1) + 1 = L - j by omega]
  let Q := bIn ^ (L - (j + 1)) * (T * bOut ^ j)
  have hprev' : ((radixStep bIn bOut c)^[j] xs).length = bIn * Q := by
    rw [hprev, hpowL]
    ring
  set p := p' % bOut ^ j
  set t := p' / bOut ^ j
  have hp_lt : p < bOut ^ j := Nat.mod_lt _ (Nat.pow_pos hbOut)
  have ht_lt : t < bOut := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hbOut), mul_comm, ← pow_succ]
    exact hp'
  have hp'_eq : p + bOut ^ j * t = p' := Nat.mod_add_div p' (bOut ^ j)
  let q := r' + bIn ^ (L - (j + 1)) * (β + T * p)
  have hq_lt : q < Q := mul_add_lt_mul hr' (mul_add_lt_mul hβ hp_lt)
  have hidx_eq : r' + bIn ^ (L - (j + 1)) * (β + T * p') = t * Q + q := by
    rw [← hp'_eq]
    ring
  rw [hidx_eq, (radixStep_spec hb c _ hprev').2 t ht_lt q hq_lt]
  congr 1
  rw [sum_fin_pow_succ]
  refine sum_congr rfl fun s _ => ?_
  have hsr : s.val + bIn * r' < bIn ^ (L - j) := hpowL.symm ▸ mul_add_lt_mul s.isLt hr'
  have haddr : bIn * q + s.val = (s.val + bIn * r') + bIn ^ (L - j) * (β + T * p) := by
    rw [hpowL]
    ring
  rw [List.getD_eq_getElem?_getD, haddr, ih β hβ p hp_lt (s.val + bIn * r') hsr, Option.getD_some,
    mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hidx_v : v.val + bIn ^ j * (s.val + bIn * r') + bIn ^ L * β =
      v.val + bIn ^ j * s.val + bIn ^ (j + 1) * r' + bIn ^ L * β := by
    rw [pow_succ]
    ring
  rw [← mul_assoc, hidx_v]
  congr 1
  rw [Fin.prod_univ_castSucc, mul_comm (c t s.val)]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp [← hp'_eq, digit_add_mul_pow hbOut i.isLt, digit_add_mul_pow hb i.isLt]
  · have hpt : p' / bOut ^ j % bOut = t := Nat.mod_eq_of_lt ht_lt
    have hvs : (v.val + bIn ^ j * s.val) / bIn ^ j % bIn = s.val := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt v.isLt, zero_add,
        Nat.mod_eq_of_lt s.isLt]
    simp [hpt, hvs]

/-- Exact batched invariant of the `j`-th iterate of `radixStep` on `T` concatenated `bIn^L`-length
arrays. -/
theorem getElem?_iterate_radixStep {bIn bOut L T : ℕ} (hb : 0 < bIn) (hbOut : 0 < bOut)
    (c : ℕ → ℕ → ℤ) (xs : List ℤ) (hxs : xs.length = bIn ^ L * T) :
    ∀ j ≤ L, ∀ β < T, ∀ p < bOut ^ j, ∀ r < bIn ^ (L - j),
      ((radixStep bIn bOut c)^[j] xs)[r + bIn ^ (L - j) * (β + T * p)]? =
        some (∑ v : Fin (bIn ^ j),
          (∏ i : Fin j, c (p / bOut ^ i.val % bOut) (v.val / bIn ^ i.val % bIn)) *
            xs.getD (v.val + bIn ^ j * r + bIn ^ L * β) 0) := by
  intro j hj
  induction j with
  | zero =>
    intro β hβ p hp r hr
    have hp0 : p = 0 := by simpa using hp
    subst hp0
    have hidx : r + bIn ^ L * β < xs.length :=
      hxs.symm ▸ mul_add_lt_mul (by simpa using hr) hβ
    have hsum : (∑ v : Fin (bIn ^ 0),
        (∏ i : Fin 0, c (0 / bOut ^ i.val % bOut) (v.val / bIn ^ i.val % bIn)) *
          xs.getD (v.val + bIn ^ 0 * r + bIn ^ L * β) 0) = xs.getD (r + bIn ^ L * β) 0 := by
      have h0 : ∀ v : Fin (bIn ^ 0), v = ⟨0, by simp⟩ := fun v =>
        Fin.ext (Nat.lt_one_iff.mp (pow_zero bIn ▸ v.isLt))
      rw [Finset.sum_eq_single ⟨0, by simp⟩ (fun v _ hv => absurd (h0 v) hv)
        (fun h => absurd (mem_univ _) h)]
      simp
    rw [hsum]
    simp [List.getElem?_eq_getElem hidx, List.getD_eq_getElem?_getD]
  | succ j ih =>
    intro β hβ p' hp' r' hr'
    exact getElem?_iterate_radixStep_step hb hbOut c xs hxs hj (ih (by omega)) hβ hp' hr'

/-- Final stage (`j = L`) of `radixTransform` evaluated on `T` concatenated `bIn^L`-length arrays:
entry `β + T * (finFunctionFinEquiv τ)` is the weighted tensor sum for band `β` at `τ`. -/
theorem getElem?_radixTransform_batched {bIn bOut L T : ℕ} (hb : 0 < bIn) (hbOut : 0 < bOut)
    (c : ℕ → ℕ → ℤ) (xs : List ℤ) (hxs : xs.length = bIn ^ L * T)
    (β : ℕ) (hβ : β < T) (τ : Fin L → Fin bOut) :
    (radixTransform bIn bOut c L xs)[β + T * (finFunctionFinEquiv τ).val]? =
      some (∑ u : Fin L → Fin bIn,
        xs.getD ((finFunctionFinEquiv u).val + bIn ^ L * β) 0 *
        ∏ i : Fin L, c (τ i).val (u i).val) := by
  have h := getElem?_iterate_radixStep hb hbOut c xs hxs L le_rfl β hβ
    (finFunctionFinEquiv τ).val (finFunctionFinEquiv τ).isLt 0 (by simp)
  simp only [Nat.sub_self, pow_zero, one_mul, zero_add, Nat.mul_zero, Nat.add_zero] at h
  rw [radixTransform, h]
  congr 1
  rw [← (finFunctionFinEquiv (m := bIn) (n := L)).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hτ : ((finFunctionFinEquiv τ).val / bOut ^ i.val % bOut) = (τ i).val := by
    have := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply τ) i)
    simpa [finFunctionFinEquiv] using this
  have hu : ((finFunctionFinEquiv u).val / bIn ^ i.val % bIn) = (u i).val := by
    have := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) i)
    simpa [finFunctionFinEquiv] using this
  rw [hτ, hu]

/-! ### Bridging flat band arrays and output indices to `Schonhage.Full.bandArray_eq_mul` -/

/-- Flat numeric entry of band `β` (left when `rightSide = false`, right when `rightSide = true`)
for `MaskTable.layout`, reading `mat` at `(row, col)` (for left) or `(col, row)` (for right). -/
@[expose] def bandEntry (L m N β : ℕ) (rightSide : Bool) (mat : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  let p := BandDigits.parts L a
  let q := MaskTable.lookup L m p.mask
  if q = 0 then 0 else
    let b := if rightSide then (q - 1) % K0 L m else (q - 1) / K0 L m
    let outer := (β * K0 L m + b) * N0 L m + p.outer
    if outer < N then mat outer p.inner else 0

private theorem parts_mask_of_filter {L : ℕ} (a : Fin (7 ^ L)) (Q : Finset (Fin L))
    (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3) :
    (BandDigits.parts L a.val).mask = (MaskTable.maskCode Q).val := by
  rw [(BandDigits.parts_lists L a.val).1, BandDigits.sevenDigits_eq_ofFn]
  change _ = (finFunctionFinEquiv (fun ℓ => if ℓ ∈ Q then (1 : Fin 2) else 0)).val
  rw [← Nat.ofDigits_finFunctionFinEquiv, List.map_ofFn]
  refine congrArg (Nat.ofDigits 2) (congrArg List.ofFn (funext fun ℓ => ?_))
  change (if (finFunctionFinEquiv.symm a ℓ).val < 3 then 0 else 1) =
    (if ℓ ∈ Q then (1 : Fin 2) else 0).val
  by_cases h : (finFunctionFinEquiv.symm a ℓ).val < 3
  · rw [ite_eq_left h, ite_eq_right fun hm => (hQ ℓ).mp hm h]
    rfl
  · rw [ite_eq_right h, ite_eq_left ((hQ ℓ).mpr h)]
    rfl

private theorem filter_digits_of_fin {L n : ℕ} (u : Fin L → Fin 7) (Q : Finset (Fin L))
    (p : ℕ → Bool) (hQ : ∀ ℓ, ℓ ∈ Q ↔ p (u ℓ).val = true) (hn : Q.card = n) (f : Fin L → ℕ)
    (g : ℕ → ℕ) (hf : ∀ ℓ ∈ Q, g (u ℓ).val = f ℓ) :
    ((List.ofFn fun ℓ => (u ℓ).val).filter p).map g =
      List.ofFn (fun k => f (Q.orderEmbOfFin hn k)) := by
  rw [Finset.ofFn_orderEmbOfFin, Finset.sort_eq_filter_finRange, List.ofFn_eq_map,
    List.filter_map, List.map_map]
  have hp : (fun ℓ : Fin L => p (u ℓ).val) = (fun ℓ => decide (ℓ ∈ Q)) :=
    funext fun ℓ => by simp [hQ]
  simp only [Function.comp_def, hp]
  exact List.map_congr_left fun ℓ hℓ => hf ℓ (by simpa using hℓ)

private theorem table_ne_of_lookup_zero {L m : ℕ} (hm : m ≤ L) {Q : Finset (Fin L)} {c : ℕ}
    (hc : c = (MaskTable.maskCode Q).val) (hz : MaskTable.lookup L m c = 0)
    (gh : Fin (K0 L m) × Fin (K0 L m)) : (MaskTable.layout hm).table gh ≠ Q := fun heq => by
  have h1 := congrArg (fun S => (MaskTable.maskCode S).val) heq
  change (MaskTable.maskCode (MaskTable.maskSet (MaskTable.selectedMask gh))).val = _ at h1
  rw [MaskTable.maskCode_maskSet, ← hc] at h1
  have h2 := MaskTable.lookup_selectedMask gh
  rw [h1] at h2
  omega

private theorem bandEntry_parts_match {L m : ℕ} (hm : m ≤ L) (a : Fin (7 ^ L))
    (Q : Finset (Fin L)) (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3)
    (hcard : Q.card = m) (outF : Fin (L - m) → Fin 3) (inF : Fin m → Fin 2 × Fin 2)
    (hout : ∀ k, (outF k).val =
      (finFunctionFinEquiv.symm a (Qᶜ.orderEmbOfFin (Finset.card_compl_of_card_eq _ hcard) k)).val)
    (hin : ∀ k, (finProdFinEquiv (inF k)).val =
      (finFunctionFinEquiv.symm a (Q.orderEmbOfFin hcard k)).val - 3) :
    (BandDigits.parts L a.val).outer = (finFunctionFinEquiv outF).val ∧
    (BandDigits.parts L a.val).inner =
      ((MaskTable.layout hm).innerIdx.symm inF).val := by
  have h1 := filter_digits_of_fin (finFunctionFinEquiv.symm a) Qᶜ (fun d => decide (d < 3))
    (fun ℓ => by simp [hQ ℓ]) (Finset.card_compl_of_card_eq _ hcard)
    (fun ℓ => (finFunctionFinEquiv.symm a ℓ).val) id fun _ _ => rfl
  have h2 := filter_digits_of_fin (finFunctionFinEquiv.symm a) Q (fun d => decide (¬d < 3))
    (fun ℓ => by simp [hQ ℓ]) hcard
    (fun ℓ => (finFunctionFinEquiv.symm a ℓ).val - 3) (· - 3) fun _ _ => rfl
  constructor
  · rw [(BandDigits.parts_lists L a.val).2.1, BandDigits.sevenDigits_eq_ofFn]
    have hlist : (List.ofFn fun i : Fin L => a.val / 7 ^ i.val % 7).filter
        (fun d => decide (d < 3)) = List.ofFn fun k => (outF k).val := by
      have hid := List.map_id ((List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter
        fun d => decide (d < 3))
      change (List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter _ = _
      rw [← hid, h1]
      exact congrArg List.ofFn (funext fun k => (hout k).symm)
    rw [hlist, Nat.ofDigits_finFunctionFinEquiv]
  · rw [(BandDigits.parts_lists L a.val).2.2, BandDigits.sevenDigits_eq_ofFn]
    have hlist : ((List.ofFn fun i : Fin L => a.val / 7 ^ i.val % 7).filter
        (fun d => decide (¬d < 3))).map (· - 3) =
        List.ofFn fun k => (finProdFinEquiv (inF k)).val := by
      change ((List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter _).map _ = _
      rw [h2]
      exact congrArg List.ofFn (funext fun k => (hin k).symm)
    rw [hlist, Nat.ofDigits_finFunctionFinEquiv]
    rfl

private theorem bandEntry_lookup_nonzero {L m : ℕ} (hm : m ≤ L) (a : Fin (7 ^ L))
    (Q : Finset (Fin L)) (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3)
    (hz : MaskTable.lookup L m (BandDigits.parts L a.val).mask ≠ 0) :
    ∃ gh : Fin (K0 L m) × Fin (K0 L m),
      (MaskTable.layout hm).table gh = Q ∧
      Q.card = m ∧
      (MaskTable.lookup L m (BandDigits.parts L a.val).mask - 1) / K0 L m = gh.1.val ∧
      (MaskTable.lookup L m (BandDigits.parts L a.val).mask - 1) % K0 L m = gh.2.val := by
  have hmask := parts_mask_of_filter a Q hQ
  obtain ⟨gh, hsel⟩ := MaskTable.exists_selectedMask_of_lookup hz
  have htab : (MaskTable.layout hm).table gh = Q := by
    change MaskTable.maskSet (MaskTable.selectedMask gh) = _
    rw [show MaskTable.selectedMask gh = MaskTable.maskCode Q from Fin.ext (hsel.trans hmask),
      MaskTable.maskSet_maskCode]
  exact ⟨gh, htab, htab ▸ (MaskTable.layout hm).table_card gh,
    hsel ▸ (MaskTable.lookup_blockPair gh).1, hsel ▸ (MaskTable.lookup_blockPair gh).2⟩

private theorem bandEntry_eq_array {L m N : ℕ} {α : Type} (hm : m ≤ L) (rightSide : Bool)
    (mat : ℕ → ℕ → ℤ) (Mval : Fin N → Fin (D m) → ℤ)
    (hM : ∀ (i : Fin N) (k : Fin (D m)), mat i.val k.val = Mval i k) (β : ℕ) (a : Fin (7 ^ L))
    (ofFin : Fin 7 → α) (isInner : α → Prop)
    (outerIdx : α → Fin 3) (innerIdx : α → Fin 2 × Fin 2)
    (hisIn : ∀ d : Fin 7, isInner (ofFin d) ↔ ¬d.val < 3)
    (houtD : ∀ d : Fin 7, d.val < 3 → (outerIdx (ofFin d)).val = d.val)
    (hinD : ∀ d : Fin 7, ¬d.val < 3 → (finProdFinEquiv (innerIdx (ofFin d))).val = d.val - 3)
    (Q : Finset (Fin L)) (hQ' : ∀ ℓ, ℓ ∈ Q ↔ isInner (ofFin (finFunctionFinEquiv.symm a ℓ)))
    (outF : (hcard : Q.card = m) → Fin (L - m) → Fin 3)
    (inF : (hcard : Q.card = m) → Fin m → Fin 2 × Fin 2)
    (houtF : ∀ hcard k, outF hcard k = outerIdx (ofFin (finFunctionFinEquiv.symm a
      (Qᶜ.orderEmbOfFin (Finset.card_compl_of_card_eq _ hcard) k))))
    (hinF : ∀ hcard k, inF hcard k = innerIdx (ofFin (finFunctionFinEquiv.symm a
      (Q.orderEmbOfFin hcard k))))
    (rhs : ℤ)
    (hzero : (∀ gh, (MaskTable.layout hm).table gh ≠ Q) → rhs = 0)
    (hnz : ∀ (gh : Fin (K0 L m) × Fin (K0 L m)) (hcard : Q.card = m),
      (MaskTable.layout hm).table gh = Q →
      rhs = if h : (β * K0 L m + (if rightSide then gh.2.val else gh.1.val)) * N0 L m +
          (finFunctionFinEquiv (outF hcard)).val < N
        then Mval ⟨_, h⟩ ((MaskTable.layout hm).innerIdx.symm (inF hcard))
        else 0) :
    bandEntry L m N β rightSide mat a.val = rhs := by
  have hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3 :=
    fun ℓ => (hQ' ℓ).trans (hisIn _)
  by_cases hz : MaskTable.lookup L m (BandDigits.parts L a.val).mask = 0
  · rw [bandEntry, ite_eq_left hz]
    exact (hzero (table_ne_of_lookup_zero hm (parts_mask_of_filter a Q hQ) hz)).symm
  · obtain ⟨gh, htab, hcard, hg, hh⟩ := bandEntry_lookup_nonzero hm a Q hQ hz
    have hparts := bandEntry_parts_match hm a Q hQ hcard (outF hcard) (inF hcard)
      (fun k => by
        rw [houtF]
        exact houtD _ (by simpa [hQ] using Finset.orderEmbOfFin_mem Qᶜ _ k))
      (fun k => by
        rw [hinF]
        exact hinD _ ((hQ _).mp (Finset.orderEmbOfFin_mem Q hcard k)))
    rw [bandEntry, ite_eq_right hz, hnz gh hcard htab]
    cases rightSide <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hg, hh, hparts.1, hparts.2] <;>
      split_ifs with hlt <;>
      first | exact hM ⟨_, hlt⟩ _ | rfl

private theorem bandEntry_eq_bandArrayL {L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (mat : ℕ → ℕ → ℤ)
    (hX : ∀ (i : Fin N) (k : Fin (D m)), mat i.val k.val = X i k) (β : ℕ) (a : Fin (7 ^ L)) :
    bandEntry L m N β false mat a.val =
      bandArrayL (MaskTable.layout hm) X β (fun ℓ => leftOfFin (finFunctionFinEquiv.symm a ℓ)) := by
  set u : LeftStr L := fun ℓ => leftOfFin (finFunctionFinEquiv.symm a ℓ)
  refine bandEntry_eq_array hm false mat X hX β a leftOfFin LeftVar.IsInner LeftVar.outerIndex
    LeftVar.innerIndex (by decide) (by decide) (by decide) (innerSetL u)
    (fun _ => by simp [innerSetL, u]) (outerPartL u) (innerPartL u) (fun _ _ => rfl)
    (fun _ _ => rfl) _
    (fun hne => by
      simp [bandArrayL, arrayL, bandFamilyL_eq_zero (MaskTable.layout hm) X β hne])
    (fun gh hcard htab => by
      rw [bandArrayL, arrayL, dite_eq_left hcard,
        (htab ▸ bandFamilyL_table (MaskTable.layout hm) X β gh.1 gh.2 :
          bandFamilyL (MaskTable.layout hm) X β (innerSetL u) = _)]
      simp only [Bool.false_eq_true, ↓reduceIte, rowBlock, padRows, MaskTable.layout]
      rfl)

private theorem bandEntry_eq_bandArrayR {L m N : ℕ} (hm : m ≤ L)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (mat : ℕ → ℕ → ℤ)
    (hY : ∀ (j : Fin N) (k : Fin (D m)), mat j.val k.val = Y k j) (β : ℕ) (a : Fin (7 ^ L)) :
    bandEntry L m N β true mat a.val =
      bandArrayR (MaskTable.layout hm) Y β
        (fun ℓ => rightOfFin (finFunctionFinEquiv.symm a ℓ)) := by
  set v : RightStr L := fun ℓ => rightOfFin (finFunctionFinEquiv.symm a ℓ)
  refine bandEntry_eq_array hm true mat (fun j k => Y k j) hY β a rightOfFin RightVar.IsInner
    RightVar.outerIndex RightVar.innerIndex (by decide) (by decide) (by decide) (innerSetR v)
    (fun _ => by simp [innerSetR, v]) (outerPartR v) (innerPartR v) (fun _ _ => rfl)
    (fun _ _ => rfl) _
    (fun hne => by
      simp [bandArrayR, arrayR, bandFamilyR_eq_zero (MaskTable.layout hm) Y β hne])
    (fun gh hcard htab => by
      rw [bandArrayR, arrayR, dite_eq_left hcard,
        (htab ▸ bandFamilyR_table (MaskTable.layout hm) Y β gh.1 gh.2 :
          bandFamilyR (MaskTable.layout hm) Y β (innerSetR v) = _)]
      simp only [↓reduceIte, colBlock, padCols, MaskTable.layout]
      rfl)

private theorem pack_outList (zs : List OutVar) :
    QueryDigits.pack zs.length (Nat.ofDigits 2 (zs.map fun z => if z.IsInner then 1 else 0))
      (Nat.ofDigits 3 ((zs.filter fun z => ¬z.IsInner).map fun z => z.rowIndex.val))
      (Nat.ofDigits 3 ((zs.filter fun z => ¬z.IsInner).map fun z => z.colIndex.val)) =
      Nat.ofDigits 10 (zs.map fun z => (outEquiv.symm z).val) := by
  induction zs with
  | nil => simp [QueryDigits.pack]
  | cons z zs ih =>
    cases z with
    | z i j =>
      simpa [QueryDigits.pack, OutVar.IsInner, OutVar.rowIndex, OutVar.colIndex, Nat.ofDigits,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.mod_eq_of_lt i.isLt,
        Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt j.isLt,
        show (outEquiv.symm (.z i j)).val = 3 * i.val + j.val from rfl] using
        congrArg (fun t => 3 * i.val + j.val + 10 * t) ih
    | z0 =>
      simpa [QueryDigits.pack, OutVar.IsInner, Nat.ofDigits, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left, show (outEquiv.symm .z0).val = 9 from rfl] using ih

private theorem pack_outStrOfPos {L m : ℕ} (hm : m ≤ L) (I J : ℕ) :
    QueryDigits.pack L
      (MaskTable.selectedMask
        (blockOf (MaskTable.layout hm) I, blockOf (MaskTable.layout hm) J)).val
      (I % N0 L m) (J % N0 L m) =
      (finFunctionFinEquiv fun ℓ =>
        outEquiv.symm (outStrOfPos (MaskTable.layout hm) I J ℓ)).val := by
  let lay := MaskTable.layout hm
  let w := outStrOfPos lay I J
  have hw_card : (innerSetO w).card = m := card_innerSetO_outStrOfPos lay I J
  have hmask : Nat.ofDigits 2 ((List.ofFn w).map fun z => if z.IsInner then 1 else 0) =
      (MaskTable.selectedMask (blockOf lay I, blockOf lay J)).val := by
    rw [List.map_ofFn, show List.ofFn ((fun z => if z.IsInner then 1 else 0) ∘ w) =
        List.ofFn fun ℓ => ((if ℓ ∈ innerSetO w then 1 else 0 : Fin 2).val) from
        congrArg List.ofFn (funext fun ℓ => by by_cases h : (w ℓ).IsInner <;> simp [innerSetO, h]),
      Nat.ofDigits_finFunctionFinEquiv]
    change (MaskTable.maskCode (innerSetO w)).val = _
    rw [innerSetO_outStrOfPos]
    exact congrArg Fin.val (MaskTable.maskCode_maskSet _)
  have hcoord (f : OutVar → Fin 3) (v : Fin (N0 L m))
      (hf : (fun k => f (w ((innerSetO w)ᶜ.orderEmbOfFin
        (Finset.card_compl_of_card_eq _ hw_card) k))) = finFunctionFinEquiv.symm v) :
      Nat.ofDigits 3 (((List.ofFn w).filter fun z => ¬z.IsInner).map fun z => (f z).val) =
        v.val := by
    have houter : ((List.ofFn w).filter fun z => ¬z.IsInner).map (fun z => (f z).val) =
        List.ofFn fun k => (f (w ((innerSetO w)ᶜ.orderEmbOfFin
          (Finset.card_compl_of_card_eq _ hw_card) k))).val := by
      rw [Finset.ofFn_orderEmbOfFin _ _ (fun ℓ => (f (w ℓ)).val), Finset.sort_eq_filter_finRange,
        List.ofFn_eq_map, List.filter_map, List.map_map]
      simp only [Function.comp_def, innerSetO, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [houter, Nat.ofDigits_finFunctionFinEquiv, hf]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply v)
  have hrow := hcoord OutVar.rowIndex (offsetOf L m I) (rowO_outStrOf _ _ _ _ hw_card)
  have hcol := hcoord OutVar.colIndex (offsetOf L m J) (colO_outStrOf _ _ _ _ hw_card)
  have hout : Nat.ofDigits 10 ((List.ofFn w).map fun z => (outEquiv.symm z).val) =
      (finFunctionFinEquiv fun ℓ => outEquiv.symm (w ℓ)).val := by
    rw [List.map_ofFn]
    exact Nat.ofDigits_finFunctionFinEquiv _
  simpa only [List.length_ofFn, hmask, hrow, hcol, hout, offsetOf] using pack_outList (List.ofFn w)

private theorem encodeBand_getD_eq {α : Type} [Fintype α] {L T : ℕ}
    (c : ℕ → ℕ → ℤ) (e : Fin 7 ≃ α) (coeff : Term → α → ℤ)
    (hc : ∀ (t : Fin 10) (s : Fin 7), c t.val s.val = coeff (termOfFin t) (e s))
    (flat : List ℤ) (hlen : flat.length = 7 ^ L * T)
    (arr : (Fin L → α) → ℤ) {β : ℕ} (hβ : β < T)
    (hflat : ∀ (a : Fin (7 ^ L)),
      flat[a.val + 7 ^ L * β]? = some (arr (fun ℓ => e (finFunctionFinEquiv.symm a ℓ))))
    (τ : Fin L → Fin 10) :
    (radixTransform 7 10 c L flat).getD (β + T * (finFunctionFinEquiv τ).val) 0 =
      ∑ u : Fin L → α, arr u * ∏ ℓ : Fin L, coeff (termOfFin (τ ℓ)) (u ℓ) := by
  have h := getElem?_radixTransform_batched (by decide : 0 < 7) (by decide : 0 < 10)
    c flat hlen β hβ τ
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some,
    ← (Equiv.piCongrRight fun _ => e).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  rw [List.getD_eq_getElem?_getD, hflat (finFunctionFinEquiv u), Option.getD_some]
  simp only [Equiv.piCongrRight_apply, Equiv.symm_apply_apply]
  congr 1
  exact prod_congr rfl fun ℓ _ => hc (τ ℓ) (u ℓ)

/-- **Batched cyclic-radix Schönhage correctness**: encoding `T` concatenated left bands with
`encodeBandA`, `T` concatenated right bands with `encodeBandB`, forming all `T ^ 2 * 10 ^ L`
leaf products, and decoding all `T ^ 2` tiles with `decodeBandC` recovers `(X * Y) I J` at
`(β * T + β') + T ^ 2 * pack L mask (I % N0) (J % N0)`. -/
theorem decodeBandC_batched_eq_mul {L m N T : ℕ} (hm : m ≤ L) (hT : numBands L m N ≤ T)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (matA matB : ℕ → ℕ → ℤ)
    (hX : ∀ (i : Fin N) (k : Fin (D m)), matA i.val k.val = X i k)
    (hY : ∀ (j : Fin N) (k : Fin (D m)), matB j.val k.val = Y k j)
    (flatA flatB : List ℤ)
    (hlenA : flatA.length = 7 ^ L * T) (hlenB : flatB.length = 7 ^ L * T)
    (hflatA : ∀ β < T, ∀ (a : Fin (7 ^ L)),
      flatA[a.val + 7 ^ L * β]? = some (bandEntry L m N β false matA a.val))
    (hflatB : ∀ β < T, ∀ (a : Fin (7 ^ L)),
      flatB[a.val + 7 ^ L * β]? = some (bandEntry L m N β true matB a.val))
    (leafProd : List ℤ) (hlenP : leafProd.length = 10 ^ L * (T * T))
    (hleafP : ∀ β < T, ∀ β' < T, ∀ (p : Fin (10 ^ L)),
      leafProd[p.val + 10 ^ L * (β * T + β')]? =
        some ((encodeBandA L flatA).getD (β + T * p.val) 0 *
          (encodeBandB L flatB).getD (β' + T * p.val) 0))
    (I J : Fin N) :
    let lay := MaskTable.layout hm
    let β := bandOf L m I.val
    let β' := bandOf L m J.val
    let mask := (MaskTable.selectedMask (blockOf lay I.val, blockOf lay J.val)).val
    let w := QueryDigits.pack L mask (I.val % N0 L m) (J.val % N0 L m)
    (decodeBandC L leafProd)[(β * T + β') + (T * T) * w]? = some ((X * Y) I J) := by
  intro lay β β' mask w
  have hβ : β < T := (bandOf_lt_numBands hm N I.val I.isLt).trans_le hT
  have hβ' : β' < T := (bandOf_lt_numBands hm N J.val J.isLt).trans_le hT
  have htile : β * T + β' < T * T := by
    rw [add_comm, mul_comm β T]
    exact mul_add_lt_mul hβ' hβ
  let ω : Fin L → Fin 10 := fun ℓ => outEquiv.symm (outStrOfPos lay I.val J.val ℓ)
  have hw_eq : w = (finFunctionFinEquiv ω).val := pack_outStrOfPos hm I.val J.val
  have hdec := getElem?_radixTransform_batched (by decide : 0 < 10) (by decide : 0 < 10)
    chiCoeff leafProd hlenP (β * T + β') htile ω
  rw [hw_eq, decodeBandC, hdec]
  congr 1
  rw [← Full.bandArray_eq_mul lay X Y I J, Full.result_eq_bilinearProduct, bilinearProduct,
    sum_filter, ← (Equiv.piCongrRight fun _ => termEquiv).sum_comp]
  refine sum_congr rfl fun τ _ => ?_
  have hp_eq : leafProd.getD ((finFunctionFinEquiv τ).val + 10 ^ L * (β * T + β')) 0 =
      encodeLeft (fun ℓ => termOfFin (τ ℓ)) (bandArrayL lay X β) *
        encodeRight (fun ℓ => termOfFin (τ ℓ)) (bandArrayR lay Y β') := by
    have hA := encodeBand_getD_eq phiCoeff leftEquiv phi phiCoeff_eq flatA hlenA
      (bandArrayL lay X β) hβ
      (fun a => (hflatA β hβ a).trans (congrArg some (bandEntry_eq_bandArrayL hm X matA hX β a))) τ
    have hB := encodeBand_getD_eq psiCoeff rightEquiv psi psiCoeff_eq flatB hlenB
      (bandArrayR lay Y β') hβ'
      (fun a => (hflatB β' hβ' a).trans (congrArg some (bandEntry_eq_bandArrayR hm Y matB hY β' a)))
      τ
    rw [List.getD_eq_getElem?_getD, hleafP β hβ β' hβ' (finFunctionFinEquiv τ), Option.getD_some,
      encodeBandA, encodeBandB, hA, hB]
    rfl
  have hprod : ∏ ℓ : Fin L, chiCoeff (ω ℓ).val (τ ℓ).val =
      if Leaf.Contributes (fun ℓ => termOfFin (τ ℓ)) (outStrOfPos lay I.val J.val)
      then 1 else 0 := by
    have hterm (ℓ : Fin L) : chiCoeff (ω ℓ).val (τ ℓ).val =
        if (termOfFin (τ ℓ)).Contributes (outStrOfPos lay I.val J.val ℓ) then 1 else 0 := by
      have hω : outOfFin (ω ℓ) = outStrOfPos lay I.val J.val ℓ := outEquiv.apply_symm_apply _
      rw [chiCoeff_eq, hω, chi_eq_ite]
    simp_rw [hterm]
    split_ifs with hc
    · exact prod_eq_one fun ℓ _ => ite_eq_left (hc ℓ)
    · obtain ⟨ℓ, hℓ⟩ := Classical.not_forall.mp hc
      exact prod_eq_zero (mem_univ ℓ) (ite_eq_right hℓ)
  rw [hp_eq, hprod]
  have hfun : (Equiv.piCongrRight fun _ => termEquiv) τ = fun ℓ => termOfFin (τ ℓ) := rfl
  rw [hfun]
  split_ifs <;> simp [β, β']

/-- Single-tile specialization: encoding one band pair with `encodeBandA`/`encodeBandB`,
multiplying pointwise via `List.zipWith (· * ·)`, and decoding with `decodeBandC` agrees directly
with `Full.bandArray_eq_mul` and equals `(X * Y) I J`. -/
theorem decodeBandC_single_eq_mul {L m N : ℕ} (hm : m ≤ L) (hN : N ≤ bandSize L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (matA matB : ℕ → ℕ → ℤ)
    (hX : ∀ (i : Fin N) (k : Fin (D m)), matA i.val k.val = X i k)
    (hY : ∀ (j : Fin N) (k : Fin (D m)), matB j.val k.val = Y k j)
    (I J : Fin N) :
    let lay := MaskTable.layout hm
    let flatA := (List.range (7 ^ L)).map (bandEntry L m N 0 false matA)
    let flatB := (List.range (7 ^ L)).map (bandEntry L m N 0 true matB)
    let dec := decodeBandC L (List.zipWith (· * ·) (encodeBandA L flatA) (encodeBandB L flatB))
    let mask := (MaskTable.selectedMask (blockOf lay I.val, blockOf lay J.val)).val
    dec[QueryDigits.pack L mask (I.val % N0 L m) (J.val % N0 L m)]? = some ((X * Y) I J) := by
  have hnb : numBands L m N ≤ 1 := by
    rw [numBands, Nat.div_le_iff_le_mul_add_pred (bandSize_pos hm)]
    omega
  have hβI : bandOf L m I.val = 0 := Nat.div_eq_of_lt (I.isLt.trans_le hN)
  have hβJ : bandOf L m J.val = 0 := Nat.div_eq_of_lt (J.isLt.trans_le hN)
  let flatA := (List.range (7 ^ L)).map (bandEntry L m N 0 false matA)
  let flatB := (List.range (7 ^ L)).map (bandEntry L m N 0 true matB)
  have hlenA : flatA.length = 7 ^ L * 1 := by simp [flatA]
  have hlenB : flatB.length = 7 ^ L * 1 := by simp [flatB]
  have hlenEA : (encodeBandA L flatA).length = 10 ^ L := by
    simpa [encodeBandA, radixTransform] using
      length_iterate_radixStep (bOut := 10) (by decide : 0 < 7) phiCoeff flatA hlenA le_rfl
  have hlenEB : (encodeBandB L flatB).length = 10 ^ L := by
    simpa [encodeBandB, radixTransform] using
      length_iterate_radixStep (bOut := 10) (by decide : 0 < 7) psiCoeff flatB hlenB le_rfl
  have h := decodeBandC_batched_eq_mul (T := 1) hm hnb X Y matA matB hX hY flatA flatB hlenA hlenB
    (fun β hβ a => by
      have h0 : β = 0 := by omega
      subst h0
      simp [flatA, a.isLt])
    (fun β hβ a => by
      have h0 : β = 0 := by omega
      subst h0
      simp [flatB, a.isLt])
    (List.zipWith (· * ·) (encodeBandA L flatA) (encodeBandB L flatB))
    (by simp [hlenEA, hlenEB])
    (fun β hβ β' hβ' p => by
      have h0 : β = 0 := by omega
      have h0' : β' = 0 := by omega
      subst h0
      subst h0'
      have hpA : p.val < (encodeBandA L flatA).length := hlenEA.symm ▸ p.isLt
      have hpB : p.val < (encodeBandB L flatB).length := hlenEB.symm ▸ p.isLt
      simp [List.getD_eq_getElem?_getD, hpA, hpB])
    I J
  simpa only [hβI, hβJ, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add] using h

/-! ### Checked concrete witnesses (`m = 0` and `m = 1`) -/

private example :
    let flatA := (List.range (7 ^ 0)).map (bandEntry 0 0 1 0 false fun _ _ => (-3 : ℤ))
    let flatB := (List.range (7 ^ 0)).map (bandEntry 0 0 1 0 true fun _ _ => (5 : ℤ))
    decodeBandC 0 (List.zipWith (· * ·) (encodeBandA 0 flatA) (encodeBandB 0 flatB)) = [-15] := by
  decide

private example :
    let matA : ℕ → ℕ → ℤ := fun i k =>
      match i, k with
      | 0, 0 => 1 | 0, 1 => -2 | 0, 2 => 3 | 0, 3 => -4
      | _, _ => 0
    let matB : ℕ → ℕ → ℤ := fun j k =>
      match j, k with
      | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => -2 | 0, 3 => 1
      | _, _ => 0
    let flatA := (List.range (7 ^ 1)).map (bandEntry 1 1 1 0 false matA)
    let flatB := (List.range (7 ^ 1)).map (bandEntry 1 1 1 0 true matB)
    (decodeBandC 1 (List.zipWith (· * ·) (encodeBandA 1 flatA) (encodeBandB 1 flatB)))[9]? =
      some (-14) := by
  decide

private example :
    bandSize 10 1 ≤ D 1 ^ 9 ∧ 10 ^ 10 ≤ 11 * M 10 1 := by
  refine ⟨bandSize_le_D_pow_nine 1, ?_⟩
  change 10 ^ (10 * 1) ≤ (10 * 1 + 1) * M (10 * 1) 1
  rw [M_ten_mul]
  exact ten_pow_le_mul_M 1

end Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
