/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specification and complexity envelope for dense rectangular integer matrix multiplication

Defines the flat row-major input record `RectMatMulInput`, its binary-tape encoding
`encRectMatMulInput`, the exact total product `rectMatMul`, its entrywise matrix-multiplication
specification `rectMatMul_eq_mul`, and the `MultiTapeTM` time/space envelope `rectMatMulTime`
together with its near-quadratic simplification `rectMatMulTime_le_of_regime` in the dense
rectangular regime `(4 * D) ^ 9 ≤ N`.

Re-exported by `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul`.

## Main definitions

* `Turing.MultiTapeTM.RectMatMulInput`, `.encRectMatMulInput`: flat row-major input record and
  binary-tape encoding.
* `Turing.MultiTapeTM.rectMatMul`: total flat row-major `(N × D) × (D × N)` integer product.
* `Turing.MultiTapeTM.maxEntryBits`, `.rectMatMulTime`: entry bit-width and time/space envelope.

## Main results

* `Turing.MultiTapeTM.length_rectMatMul`, `.rectMatMul_eq_mul`: exact dimension and entrywise
  matrix-product specification.
* `Turing.MultiTapeTM.rectMatMulTime_le_of_regime`: simplification of `rectMatMulTime` to
  `O((N^2 + 1) * (N.size + maxEntryBits + 1)^c)` whenever `(4 * D)^9 ≤ N` and `|A|, |B| ≤ N * D`.
-/

public section

namespace Turing.MultiTapeTM

/-- Input for dense rectangular integer matrix multiplication `(N × D) × (D × N) → (N × N)`.
`A` holds the `N × D` left matrix in row-major order (`A[i * D + k]` is entry `(i, k)`) and `B`
holds the `D × N` right matrix in row-major order (`B[k * N + j]` is entry `(k, j)`). -/
structure RectMatMulInput where
  /-- Outer square dimension `N`. -/
  N : ℕ
  /-- Shared inner dimension `D`. -/
  D : ℕ
  /-- Flattened row-major `N × D` left matrix (`A[i * D + k]`). -/
  A : List ℤ
  /-- Flattened row-major `D × N` right matrix (`B[k * N + j]`). -/
  B : List ℤ
  deriving DecidableEq, Repr

/-- Binary-tape encoding of `RectMatMulInput`: framed binary `N`, framed binary `D`, framed list of
binary integers `A`, and framed list of binary integers `B`. -/
enc_structure encRectMatMulInput : RectMatMulInput where
  N : encNat, D : encNat, A : (encList encIntBin), B : (encList encIntBin)

/-- Flat row-major `N × N` integer product `(A · B)[i * N + j] = ∑_{k < D} A[i, k] * B[k, j]`,
reading missing entries of `A` or `B` as `0`. -/
@[expose] def rectMatMul (inp : RectMatMulInput) : List ℤ :=
  (List.range (inp.N * inp.N)).map fun idx =>
    let i := idx / inp.N
    let j := idx % inp.N
    ((List.range inp.D).map fun k =>
      inp.A.getD (i * inp.D + k) 0 * inp.B.getD (k * inp.N + j) 0).sum

/-- `rectMatMul inp` always has length `inp.N * inp.N`. -/
@[simp] theorem length_rectMatMul (inp : RectMatMulInput) :
    (rectMatMul inp).length = inp.N * inp.N := by
  simp [rectMatMul]

private theorem sum_range_map_eq_fin (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Entry `(i, j)` of `rectMatMul inp` is `∑ k : Fin inp.D, A[i, k] * B[k, j]`. -/
theorem rectMatMul_eq_mul (inp : RectMatMulInput) (i j : Fin inp.N) :
    (rectMatMul inp)[i.val * inp.N + j.val]? =
      some (∑ k : Fin inp.D,
        inp.A.getD (i.val * inp.D + k.val) 0 * inp.B.getD (k.val * inp.N + j.val) 0) := by
  have hidx : i.val * inp.N + j.val < inp.N * inp.N := by nlinarith [i.isLt, j.isLt]
  obtain ⟨hdiv, hmod⟩ := div_mod_rowMajor (i := i.val) j.isLt
  simp only [rectMatMul, List.getElem?_map, List.getElem?_range hidx, Option.map_some, hdiv, hmod]
  exact congrArg some (sum_range_map_eq_fin inp.D _)

/-- Maximum binary magnitude width across all entries of `inp.A` and `inp.B`. -/
@[expose] def maxEntryBits (inp : RectMatMulInput) : ℕ :=
  max (listMax (fun z : ℤ => z.natAbs.size) inp.A)
      (listMax (fun z : ℤ => z.natAbs.size) inp.B)

/-- Time and space envelope of `rectMatMul`: near-quadratic in `N` in the dense Schönhage regime
`(4 ^ Nat.clog 4 (max 1 D)) ^ 9 ≤ N`, and schoolbook otherwise. -/
@[expose] def rectMatMulTime (c : ℕ) (inp : RectMatMulInput) : ℕ :=
  (if (4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N then
    inp.N ^ 2 + inp.A.length + inp.B.length + 1
  else
    inp.N ^ 2 * (inp.D + 1) + inp.A.length + inp.B.length + 1) *
  (inp.N.size + inp.D.size + inp.A.length.size + inp.B.length.size + maxEntryBits inp + 1) ^ c

private theorem four_pow_clog_four_le (D : ℕ) (hD : 1 ≤ D) : 4 ^ Nat.clog 4 D ≤ 4 * D := by
  by_cases h1 : D ≤ 1
  · have hD1 : D = 1 := by omega
    subst hD1
    decide
  · have hpos : 1 ≤ Nat.clog 4 D := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr (by omega)
    have hlt : 4 ^ (Nat.clog 4 D - 1) < D :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp (by omega)
    calc 4 ^ Nat.clog 4 D = 4 * 4 ^ (Nat.clog 4 D - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 4 * D := Nat.mul_le_mul_left 4 hlt.le

/-- In the dense rectangular regime `(4 * D) ^ 9 ≤ N` with valid matrix lengths `|A|, |B| ≤ N * D`,
`rectMatMulTime c inp` simplifies to `O((N ^ 2 + 1) * (N.size + maxEntryBits inp + 1) ^ c)`. -/
theorem rectMatMulTime_le_of_regime (c : ℕ) {inp : RectMatMulInput}
    (hreg : (4 * inp.D) ^ 9 ≤ inp.N)
    (hA : inp.A.length ≤ inp.N * inp.D) (hB : inp.B.length ≤ inp.D * inp.N) :
    rectMatMulTime c inp ≤
      3 * 6 ^ c * ((inp.N ^ 2 + 1) * (inp.N.size + maxEntryBits inp + 1) ^ c) := by
  have hD_le_N : inp.D ≤ inp.N := by
    rcases Nat.eq_zero_or_pos inp.D with h0 | hpos
    · omega
    · have h1 : inp.D ≤ (4 * inp.D) ^ 1 := by rw [pow_one]; omega
      exact (h1.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 9))).trans hreg
  have hAlen : inp.A.length ≤ inp.N ^ 2 :=
    hA.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hD_le_N)
  have hBlen : inp.B.length ≤ inp.N ^ 2 :=
    hB.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hD_le_N)
  have hW : inp.N.size + inp.D.size + inp.A.length.size + inp.B.length.size +
      maxEntryBits inp + 1 ≤ 6 * (inp.N.size + maxEntryBits inp + 1) := by
    have hDs := Nat.size_le_size hD_le_N
    have hAs : inp.A.length.size ≤ 2 * inp.N.size :=
      (Nat.size_le_size hAlen).trans (by rw [sq]; exact (Nat.size_mul_le _ _).trans (by omega))
    have hBs : inp.B.length.size ≤ 2 * inp.N.size :=
      (Nat.size_le_size hBlen).trans (by rw [sq]; exact (Nat.size_mul_le _ _).trans (by omega))
    omega
  have hL : (if (4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N then
      inp.N ^ 2 + inp.A.length + inp.B.length + 1
    else inp.N ^ 2 * (inp.D + 1) + inp.A.length + inp.B.length + 1) ≤
      3 * (inp.N ^ 2 + 1) := by
    rcases Nat.eq_zero_or_pos inp.N with hN0 | hNpos
    · have hD0 : inp.D = 0 := by rw [hN0] at hD_le_N; omega
      simp only [hN0, hD0, Nat.zero_pow (by decide : 0 < 2), Nat.le_zero] at hAlen hBlen ⊢
      split_ifs <;> omega
    · have hfast : (4 ^ Nat.clog 4 (max 1 inp.D)) ^ 9 ≤ inp.N := by
        rcases Nat.eq_zero_or_pos inp.D with hD0 | hDpos
        · simp only [hD0]
          exact hNpos
        · rw [max_eq_right hDpos]
          exact (Nat.pow_le_pow_left (four_pow_clog_four_le inp.D hDpos) 9).trans hreg
      rw [ite_eq_left hfast]
      omega
  calc rectMatMulTime c inp
      ≤ (3 * (inp.N ^ 2 + 1)) * (6 * (inp.N.size + maxEntryBits inp + 1)) ^ c :=
        Nat.mul_le_mul hL (Nat.pow_le_pow_left hW c)
    _ = 3 * 6 ^ c * ((inp.N ^ 2 + 1) * (inp.N.size + maxEntryBits inp + 1) ^ c) := by
        rw [Nat.mul_pow]
        ring

/-! ### Checked concrete witnesses for `rectMatMul` -/

private example :
    rectMatMul ⟨2, 3, [1, -2, 3, -4, 5, -6], [2, -1, 0, 4, -3, 2]⟩ = [-7, -3, 10, 12] := by
  decide

private example :
    rectMatMul ⟨0, 3, [], []⟩ = [] ∧ rectMatMul ⟨2, 0, [], []⟩ = [0, 0, 0, 0] := by
  decide

end Turing.MultiTapeTM
