/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polynomial-time matrix inversion over `ZMod q`

Two-pass Gaussian elimination on `[A | I_n]` over `ZMod q` built on
`Cslib.Complexity.ZModLinAlg`.

1. Forward elimination inserts the `n` rows of `[A | I_n]` via `vecListInsert`, producing a
   pivot basis `B` of width `2 * n`. When `q` is prime, `A` is invertible if and only if
   `B.length = n` and every pivot lies in the left half (`< n`).
2. Backward substitution (`rrefFromBasis`) reduces each pivot row against all later pivot rows in
   `B`, converting the left `n × n` block into the identity matrix while updating the right `n × n`
   block to `A⁻¹`.

## Main definitions

* `Cslib.Complexity.ZModLinAlg.augMatrixRows`: build the `n` rows of `[A | I_n]`.
* `Cslib.Complexity.ZModLinAlg.rrefFromBasis`: backward elimination pass on a pivot basis.
* `Cslib.Complexity.ZModLinAlg.extractInvRows`: extract the right `n × n` block in row order.
* `Cslib.Complexity.ZModLinAlg.invertMatrix?`: polynomial-time `ZMod q` matrix inversion.
* `Cslib.Complexity.ZModLinAlg.matrixToRows`, `rowsToMatrix`: conversions between `Matrix` and
  `List (List ℕ)`.

## Main results

* `Cslib.Complexity.ZModLinAlg.invertMatrix?_eq_some_inv`: for prime `q`, `A.det ≠ 0` holds iff
  `invertMatrix? q n rows = some inv` with `rowsToMatrix n q inv = A⁻¹`.
* `Cslib.Complexity.ZModLinAlg.computableInPolyTime_invertMatrix?`: uniform `ComputableInPolyTime`
  certificate for `invertMatrix?`.
-/

public section

namespace Cslib.Complexity.ZModLinAlg

open Turing.MultiTapeTM
open scoped _root_.Matrix

/-! ### Executable definitions -/

/-- Standard basis vector `e_i` of length `n`, with entries reduced modulo `q`. -/
@[expose] def stdBasisVec (q n i : ℕ) : List ℕ :=
  (List.range n).map fun j => if j == i then 1 % q else 0

/-- Normalize a row vector to exact length `n` with entries reduced modulo `q`. -/
@[expose] def normRow (q n : ℕ) (row : List ℕ) : List ℕ :=
  (List.range n).map fun j => row.getD j 0 % q

/-- Build the `n` rows of the augmented matrix `[A | I_n]` of width `2 * n` over `ZMod q`. -/
@[expose] def augMatrixRows (q n : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  (List.range n).map fun i => normRow q n (rows.getD i []) ++ stdBasisVec q n i

/-- Backward-substitution pass turning a pivot basis `B` modulo `q` into reduced row-echelon
form, preserving pivot indices and row span while zeroing every other pivot entry in each row. -/
@[expose] def rrefFromBasis (q : ℕ) (B : PivotBasis) : PivotBasis :=
  B.reverse.foldl (fun acc pr => ⟨pr.index, reduceVec q acc pr.row⟩ :: acc) []

/-- Extract the right-hand `n × n` block from an RREF pivot basis `B'`, ordered by pivot index
`0, ..., n - 1`. -/
@[expose] def extractInvRows (n : ℕ) (B' : PivotBasis) : List (List ℕ) :=
  (List.range n).map fun i =>
    ((B'.find? fun pr => pr.index == i).map fun pr => pr.row.drop n).getD []

/-- Invert an `n × n` matrix over `ZMod q` by two-pass Gaussian elimination on `[A | I_n]`.
Returns `none` if `q = 0` or the forward pass does not yield `n` left-half pivots. -/
@[expose] def invertMatrix? (q n : ℕ) (rows : List (List ℕ)) : Option (List (List ℕ)) :=
  if q == 0 then none
  else
    let B := vecListInsert q [] (augMatrixRows q n rows)
    if B.length == n && B.all (fun pr => decide (pr.index < n)) then
      some (extractInvRows n (rrefFromBasis q B))
    else
      none

/-- Encode a finite matrix over `ZMod q` as a list of `n` length-`n` canonical residue rows. -/
@[expose] def matrixToRows {n q : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod q)) : List (List ℕ) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => (A i j).val

/-- Decode a list of natural-number rows into a finite matrix over `ZMod q`. -/
@[expose] def rowsToMatrix (n q : ℕ) (rows : List (List ℕ)) : Matrix (Fin n) (Fin n) (ZMod q) :=
  fun i j => ((rows.getD i.val []).getD j.val 0 : ZMod q)

@[simp]
lemma rowsToMatrix_matrixToRows {n q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    rowsToMatrix n q (matrixToRows A) = A := by
  ext i j
  simp [rowsToMatrix, matrixToRows]

/-! ### Row-length and value invariants -/

lemma stdBasisVec_length (q n i : ℕ) : (stdBasisVec q n i).length = n := by
  simp [stdBasisVec]

lemma normRow_length (q n : ℕ) (row : List ℕ) : (normRow q n row).length = n := by
  simp [normRow]

lemma augMatrixRows_length (q n : ℕ) (rows : List (List ℕ)) :
    (augMatrixRows q n rows).length = n := by
  simp [augMatrixRows]

lemma augMatrixRows_mem_length {q n : ℕ} {rows : List (List ℕ)} {u : List ℕ}
    (hu : u ∈ augMatrixRows q n rows) : u.length = 2 * n := by
  rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
  simp [normRow_length, stdBasisVec_length, two_mul]

lemma augMatrixRows_getD_left {q n : ℕ} {rows : List (List ℕ)} {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    ((augMatrixRows q n rows).getD i []).getD j 0 = (rows.getD i []).getD j 0 % q := by
  unfold augMatrixRows
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  have hlen : j < (normRow q n (rows[i]?.getD []) ++ stdBasisVec q n i).length := by
    simp only [List.length_append, normRow_length, stdBasisVec_length]; omega
  rw [List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_append_left (by simp [normRow_length, hj])]
  simp [normRow]

lemma augMatrixRows_getD_right {q n : ℕ} {rows : List (List ℕ)} {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    ((augMatrixRows q n rows).getD i []).getD (n + j) 0 = if j = i then 1 % q else 0 := by
  unfold augMatrixRows
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  have hlen : n + j < (normRow q n (rows[i]?.getD []) ++ stdBasisVec q n i).length := by
    simp only [List.length_append, normRow_length, stdBasisVec_length]; omega
  rw [List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_append_right (by simp [normRow_length])]
  simp [normRow_length, stdBasisVec]

/-! ### Backward substitution (`rrefFromBasis`) invariants -/

private def IsRrefBasis (q N : ℕ) (B : PivotBasis) : Prop :=
  IsPivotBasis q N B ∧
  B.Pairwise fun pr₁ pr₂ => pr₁.row.getD pr₂.index 0 = 0

private lemma subScaledMod_preserve_entry {p c : ℕ} {v row : List ℕ} {k : ℕ}
    (hv : k < v.length) (hrow : k < row.length)
    (hvk : v.getD k 0 < p) (hzero : row.getD k 0 = 0) :
    (subScaledMod p c v row).getD k 0 = v.getD k 0 := by
  rw [subScaledMod_getD hv hrow, hzero, mul_zero, Nat.zero_mod, Nat.sub_zero]
  rw [← Nat.add_mod_mod, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hvk]

private lemma foldl_reduce_preserve_entry {p N : ℕ} (hp : 0 < p) (B : PivotBasis)
    (hB : ∀ r ∈ B, r.row.length = N) {k : ℕ} (hk : k < N)
    (hzero : ∀ r ∈ B, r.row.getD k 0 = 0) (cur : List ℕ) (hcur : cur.length = N)
    (hcur_lt : ∀ x ∈ cur, x < p) :
    (B.foldl (fun c r => subScaledMod p (c.getD r.index 0) c r.row) cur).getD k 0 =
      cur.getD k 0 := by
  induction B generalizing cur with
  | nil => rfl
  | cons r B ih =>
    simp only [List.foldl_cons]
    set cur₁ := subScaledMod p (cur.getD r.index 0) cur r.row
    have hrlen := hB r (List.mem_cons_self ..)
    have hcur₁_len : cur₁.length = N := by rw [subScaledMod_length, hcur, hrlen, min_self]
    have hcur₁_lt : ∀ x ∈ cur₁, x < p := fun _ hx => subScaledMod_mem_lt hp _ _ _ hx
    have hcur_k : cur.getD k 0 < p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcur ▸ hk), Option.getD_some]
      exact hcur_lt _ (List.getElem_mem _)
    have hcur₁_k : cur₁.getD k 0 = cur.getD k 0 :=
      subScaledMod_preserve_entry (hcur ▸ hk) (hrlen ▸ hk) hcur_k
        (hzero r (List.mem_cons_self ..))
    rw [ih (fun s hs => hB s (List.mem_cons_of_mem _ hs))
      (fun s hs => hzero s (List.mem_cons_of_mem _ hs)) cur₁ hcur₁_len hcur₁_lt, hcur₁_k]

private lemma reduceVec_preserve_entry {p N : ℕ} (hp : 0 < p) {B : PivotBasis}
    (hB : ∀ r ∈ B, r.row.length = N) {k : ℕ} (hk : k < N)
    (hzero : ∀ r ∈ B, r.row.getD k 0 = 0) {v : List ℕ} (hv : v.length = N)
    (hv_k : v.getD k 0 < p) :
    (reduceVec p B v).getD k 0 = v.getD k 0 := by
  unfold reduceVec
  rw [foldl_reduce_preserve_entry hp B hB hk hzero (modVec p v) (by rw [modVec_length, hv])
    (fun _ hx => modVec_mem_lt hp v hx), modVec_getD, Nat.mod_eq_of_lt hv_k]

private lemma rrefFromBasis_cons (q : ℕ) (pr : PivotRow) (B : PivotBasis) :
    rrefFromBasis q (pr :: B) =
      ⟨pr.index, reduceVec q (rrefFromBasis q B) pr.row⟩ :: rrefFromBasis q B := by
  simp [rrefFromBasis, List.reverse_cons, List.foldl_append]

private lemma spanOfBasis_rrefStep {q N : ℕ} (hq : 0 < q) {B₀ B' : PivotBasis} {pr₀ : PivotRow}
    (hB'_piv : IsPivotBasis q N B') (hlen₀ : pr₀.row.length = N)
    (hspan : spanOfBasis q N B' = spanOfBasis q N B₀) :
    spanOfBasis q N (⟨pr₀.index, reduceVec q B' pr₀.row⟩ :: B') =
      spanOfBasis q N (pr₀ :: B₀) := by
  set v' := reduceVec q B' pr₀.row
  have hsub : toZModVec q N v' - toZModVec q N pr₀.row ∈ spanOfBasis q N B' :=
    reduceVec_sub_mem_span hq (fun r hr => (hB'_piv.1 r hr).2.1) hlen₀
  rw [spanOfBasis_cons, spanOfBasis_cons, hspan]
  refine le_antisymm ?_ ?_
  · refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
    rintro _ rfl
    have hsum : toZModVec q N v' =
        (toZModVec q N v' - toZModVec q N pr₀.row) + toZModVec q N pr₀.row := by abel
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (hspan ▸ hsub))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
    rintro _ rfl
    have hsum : toZModVec q N pr₀.row =
        toZModVec q N v' - (toZModVec q N v' - toZModVec q N pr₀.row) := by abel
    rw [hsum]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (hspan ▸ hsub))

private lemma rrefFromBasis_spec {q N : ℕ} (hq : 0 < q) {B : PivotBasis}
    (hB : IsPivotBasis q N B) :
    IsRrefBasis q N (rrefFromBasis q B) ∧
    (rrefFromBasis q B).map PivotRow.index = B.map PivotRow.index ∧
    spanOfBasis q N (rrefFromBasis q B) = spanOfBasis q N B ∧
    ∀ k < N, (∀ r ∈ B, r.row.getD k 0 = 0) →
      ∀ r ∈ rrefFromBasis q B, r.row.getD k 0 = 0 := by
  induction B with
  | nil =>
    simp [rrefFromBasis, IsRrefBasis, IsPivotBasis]
  | cons pr₀ B₀ ih =>
    have hmem := hB.1
    obtain ⟨hrel, hpairB⟩ := List.pairwise_cons.mp hB.2
    obtain ⟨⟨hB'_piv, hB'_rref⟩, hmap, hspan, hpres⟩ :=
      ih ⟨fun r hr => hmem r (List.mem_cons_of_mem _ hr), hpairB⟩
    obtain ⟨hpiv₀, hlen₀, hlt₀, hunit₀⟩ := hmem pr₀ (List.mem_cons_self ..)
    have hunit₀_lt : 1 < q := by
      rw [← hunit₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen₀ ▸ hpiv₀),
        Option.getD_some]
      exact hlt₀ _ (List.getElem_mem _)
    set B' := rrefFromBasis q B₀
    set v' := reduceVec q B' pr₀.row
    have hB'_zero_piv₀ : ∀ r ∈ B', r.row.getD pr₀.index 0 = 0 :=
      hpres pr₀.index hpiv₀ (fun r hr => (hrel r hr).2)
    have hv'_unit : v'.getD pr₀.index 0 = 1 := by
      rw [reduceVec_preserve_entry hq (fun r hr => (hB'_piv.1 r hr).2.1) hpiv₀ hB'_zero_piv₀
        hlen₀ (hunit₀ ▸ hunit₀_lt), hunit₀]
    have hne_idx : ∀ r ∈ B', pr₀.index ≠ r.index := by
      intro r hr
      have hidx : r.index ∈ B₀.map PivotRow.index := by
        rw [← hmap]
        exact List.mem_map_of_mem hr
      rcases List.mem_map.mp hidx with ⟨s, hs, hsidx⟩
      exact hsidx ▸ (hrel s hs).1
    rw [rrefFromBasis_cons q]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simpa using hmap,
      spanOfBasis_rrefStep hq hB'_piv hlen₀ hspan, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hrB'
      · exact ⟨hpiv₀, reduceVec_length (fun r hr => (hB'_piv.1 r hr).2.1) hlen₀,
          fun _ hx => reduceVec_mem_lt hq B' pr₀.row _ hx, hv'_unit⟩
      · exact hB'_piv.1 r hrB'
    · rw [List.pairwise_cons]
      exact ⟨fun r hr => ⟨hne_idx r hr, hB'_zero_piv₀ r hr⟩, hB'_piv.2⟩
    · rw [List.pairwise_cons]
      exact ⟨reduceVec_pivot_zero hq hB'_piv hlen₀, hB'_rref⟩
    · intro k hk hzero r hr
      rcases List.mem_cons.mp hr with rfl | hrB'
      · have hB'_k := hpres k hk (fun s hs => hzero s (List.mem_cons_of_mem _ hs))
        have hpr₀_k : pr₀.row.getD k 0 = 0 := hzero pr₀ (List.mem_cons_self ..)
        rw [reduceVec_preserve_entry hq (fun s hs => (hB'_piv.1 s hs).2.1) hk hB'_k hlen₀
          (by rw [hpr₀_k]; exact hq), hpr₀_k]
      · exact hpres k hk (fun s hs => hzero s (List.mem_cons_of_mem _ hs)) r hrB'

/-! ### Left-half / right-half algebraic semantics of `[A | I_n]` -/

private def leftHalf {n q : ℕ} : (Fin (2 * n) → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) where
  toFun w i := w ⟨i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rightHalf {n q : ℕ} : (Fin (2 * n) → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) where
  toFun w i := w ⟨n + i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma leftHalf_augRow {n q : ℕ} (rows : List (List ℕ)) (i : Fin n) :
    leftHalf (toZModVec q (2 * n) ((augMatrixRows q n rows).getD i.val [])) =
      rowsToMatrix n q rows i := by
  ext j
  simp only [leftHalf, LinearMap.coe_mk, AddHom.coe_mk, toZModVec_apply]
  rw [augMatrixRows_getD_left i.isLt j.isLt, ZMod.natCast_mod]
  rfl

private lemma rightHalf_augRow {n q : ℕ} (rows : List (List ℕ)) (i : Fin n) :
    rightHalf (toZModVec q (2 * n) ((augMatrixRows q n rows).getD i.val [])) =
      Pi.single i (1 : ZMod q) := by
  ext j
  simp only [rightHalf, LinearMap.coe_mk, AddHom.coe_mk, toZModVec_apply]
  rw [augMatrixRows_getD_right i.isLt j.isLt]
  by_cases hij : j = i
  · subst hij; simp
  · have : j.val ≠ i.val := fun h => hij (Fin.ext h)
    simp [hij, this]

private lemma leftHalf_eq_vecMul_of_mem_span {n q : ℕ} {rows : List (List ℕ)}
    {u : Fin (2 * n) → ZMod q}
    (hu : u ∈ Submodule.span (ZMod q)
      { w | ∃ v ∈ augMatrixRows q n rows, w = toZModVec q (2 * n) v }) :
    leftHalf u = (rightHalf u) ᵥ* (rowsToMatrix n q rows) := by
  let φ : (Fin (2 * n) → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) :=
    leftHalf - Matrix.vecMulLinear (rowsToMatrix n q rows) ∘ₗ rightHalf
  have hker : u ∈ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_ hu
    rintro _ ⟨v, hv, rfl⟩
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨k, hk, rfl⟩
    have hk' : k < n := by simpa [augMatrixRows_length] using hk
    have hget : (augMatrixRows q n rows)[k] = (augMatrixRows q n rows).getD k [] := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget, SetLike.mem_coe, LinearMap.mem_ker]
    change leftHalf _ - (rightHalf _) ᵥ* (rowsToMatrix n q rows) = 0
    rw [leftHalf_augRow rows ⟨k, hk'⟩, rightHalf_augRow rows ⟨k, hk'⟩,
      Matrix.single_vecMul, one_smul]
    simp [Matrix.row]
  simpa [φ, sub_eq_zero] using hker

private lemma rightHalf_toZModVec_eq_drop {n q : ℕ} {v : List ℕ} :
    rightHalf (toZModVec q (2 * n) v) = toZModVec q n (v.drop n) := by
  ext j
  simp [rightHalf, toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma isRrefBasis_pair_zero {q N : ℕ} {B' : PivotBasis} (hB' : IsRrefBasis q N B')
    {pr₁ pr₂ : PivotRow} (h₁ : pr₁ ∈ B') (h₂ : pr₂ ∈ B') (hne : pr₁.index ≠ pr₂.index) :
    pr₁.row.getD pr₂.index 0 = 0 := by
  induction B' with
  | nil => cases h₁
  | cons p ps ih =>
    have hpiv := hB'.1
    have hrref := hB'.2
    rw [List.pairwise_cons] at hrref
    have hps_piv : IsPivotBasis q N ps :=
      ⟨fun r hr => hpiv.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hpiv.2).2⟩
    have hps : IsRrefBasis q N ps := ⟨hps_piv, hrref.2⟩
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · exact hrref.1 pr₂ h₂'
    · exact ((List.pairwise_cons.mp hpiv.2).1 pr₁ h₁').2
    · exact ih hps h₁' h₂'

private lemma firstNonzero_lt_zero {v : List ℕ} {piv : ℕ} (h : firstNonzero v = some piv)
    {k : ℕ} (hk : k < piv) : v.getD k 0 = 0 := by
  unfold firstNonzero at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨x, idx⟩, hfind, rfl⟩
  rw [List.find?_eq_some_iff_getElem] at hfind
  rcases hfind with ⟨_, j, hj, hj_eq, hj_min⟩
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hj_eq
  have hk_len : k < v.length := by omega
  have hkj : k < j := by omega
  have hpred := hj_min k hkj
  simp only [List.getElem_zipIdx, Nat.zero_add] at hpred
  have h0 : v[k] = 0 := by simpa using hpred
  simp [List.getD_eq_getElem?_getD, hk_len, h0]

private lemma vecListInsert_sub_left_zero {q N : ℕ} (hq : q.Prime) {B : PivotBasis}
    {vs : List (List ℕ)} (hB : IsPivotBasis q N B)
    (hzeros : ∀ pr ∈ B, ∀ k < pr.index, pr.row.getD k 0 = 0)
    (hvs : ∀ v ∈ vs, v.length = N) :
    ∀ pr ∈ vecListInsert q B vs, ∀ k < pr.index, pr.row.getD k 0 = 0 := by
  induction vs generalizing B with
  | nil => exact hzeros
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    refine ih (isPivotBasis_insertBasis hq hB hv) ?_ (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    intro pr hpr k hk
    unfold insertBasis at hpr
    dsimp only at hpr
    cases hfn : firstNonzero (reduceVec q B v) with
    | none => simp only [hfn] at hpr; exact hzeros pr hpr k hk
    | some piv =>
      simp only [hfn, List.mem_append, List.mem_singleton] at hpr
      rcases hpr with hprB | rfl
      · exact hzeros pr hprB k hk
      · have hzero_k : (reduceVec q B v).getD k 0 = 0 := firstNonzero_lt_zero hfn hk
        rw [scaleMod_getD, hzero_k, mul_zero, Nat.zero_mod]

/-! ### Correctness of `invertMatrix?` over prime `q` -/

private lemma pivotBasis_all_indices_present {q N n : ℕ} {B : PivotBasis}
    (hB : IsPivotBasis q N B) (hlen : B.length = n) (hlt : ∀ pr ∈ B, pr.index < n) :
    ∀ i < n, ∃ pr ∈ B, pr.index = i := by
  have hnodup : (B.map PivotRow.index).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hB.2.imp fun h => h.1
  have hsub : (B.map PivotRow.index).toFinset ⊆ Finset.range n := by
    intro i hi
    rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨pr, hpr, rfl⟩
    exact Finset.mem_range.mpr (hlt pr hpr)
  have hcard : (Finset.range n).card ≤ (B.map PivotRow.index).toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro i hi
  have himem : i ∈ (B.map PivotRow.index).toFinset := heq ▸ Finset.mem_range.mpr hi
  exact List.mem_map.mp (List.mem_toFinset.mp himem)

private lemma rref_row_left_single {q n : ℕ} {B' : PivotBasis} (hB' : IsRrefBasis q (2 * n) B')
    (hcov : ∀ j < n, ∃ pr ∈ B', pr.index = j) {i : Fin n} {prᵢ : PivotRow}
    (hpri : prᵢ ∈ B') (hidx : prᵢ.index = i.val) :
    leftHalf (toZModVec q (2 * n) prᵢ.row) = Pi.single i (1 : ZMod q) := by
  ext j
  simp only [leftHalf, LinearMap.coe_mk, AddHom.coe_mk, toZModVec_apply]
  by_cases hij : j = i
  · subst hij
    have hunit : prᵢ.row.getD j.val 0 = 1 := hidx ▸ (hB'.1.1 prᵢ hpri).2.2.2
    rw [hunit]
    simp
  · obtain ⟨prⱼ, hprj, hidxj⟩ := hcov j.val j.isLt
    have hne : prᵢ.index ≠ prⱼ.index := by
      rw [hidx, hidxj]; exact fun h => hij (Fin.ext h.symm)
    have hzero : prᵢ.row.getD j.val 0 = 0 := hidxj ▸ isRrefBasis_pair_zero hB' hpri hprj hne
    rw [hzero]
    simp [hij]

private lemma find_rref_eq_some {B' : PivotBasis} {i : ℕ}
    (hcov : ∀ j, j = i → ∃ pr ∈ B', pr.index = j) :
    ∃ p, B'.find? (fun pr => pr.index == i) = some p ∧ p.index = i ∧ p ∈ B' := by
  obtain ⟨prᵢ, hpri, hidx⟩ := hcov i rfl
  cases hf : B'.find? (fun pr => pr.index == i) with
  | none =>
    have hbad := List.find?_eq_none.mp hf prᵢ hpri
    simp [hidx] at hbad
  | some p =>
    exact ⟨p, rfl, by simpa using List.find?_some hf, List.mem_of_find?_eq_some hf⟩

/-- Any `some inv` output of `invertMatrix?` certifies nonsingularity and equals `A⁻¹`. -/
theorem invertMatrix?_spec {q n : ℕ} (hq : q.Prime) {rows inv : List (List ℕ)}
    (hinv : invertMatrix? q n rows = some inv) :
    (rowsToMatrix n q rows).det ≠ 0 ∧
      rowsToMatrix n q inv = (rowsToMatrix n q rows)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  set B := vecListInsert q [] (augMatrixRows q n rows)
  have hne0 : (q == 0) = false := beq_false_of_ne hq.ne_zero
  simp only [invertMatrix?, hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hinv
  split_ifs at hinv with hcond
  obtain ⟨hlen, hlt⟩ := hcond
  have hinv_eq : extractInvRows n (rrefFromBasis q B) = inv := Option.some.inj hinv
  have hB : IsPivotBasis q (2 * n) B :=
    isPivotBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩
      (fun _ hu => augMatrixRows_mem_length hu)
  have hspan : spanOfBasis q (2 * n) B =
      Submodule.span (ZMod q)
        { w | ∃ v ∈ augMatrixRows q n rows, w = toZModVec q (2 * n) v } := by
    rw [spanOfBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩
      (fun _ hu => augMatrixRows_mem_length hu), spanOfBasis_nil, bot_sup_eq]
  obtain ⟨hB', hmap, hspan', _⟩ := rrefFromBasis_spec hq.pos hB
  set B' := rrefFromBasis q B
  have hlen' : B'.length = n := by
    rw [← List.length_map (f := PivotRow.index)]
    change (List.map PivotRow.index (rrefFromBasis q B)).length = n
    rw [hmap, List.length_map]; exact hlen
  have hcov : ∀ j < n, ∃ pr ∈ B', pr.index = j :=
    pivotBasis_all_indices_present hB'.1 hlen' (fun pr hpr => by
      have hidx : pr.index ∈ B.map PivotRow.index := hmap ▸ List.mem_map_of_mem hpr
      rcases List.mem_map.mp hidx with ⟨s, hs, hsidx⟩
      exact hsidx ▸ hlt s hs)
  have hmul : rowsToMatrix n q inv * rowsToMatrix n q rows = 1 := by
    ext i j
    obtain ⟨p, hfind, hpidx, hpB'⟩ := find_rref_eq_some fun _ hj => hcov _ (hj ▸ i.isLt)
    have hrow_inv : rowsToMatrix n q inv i = toZModVec q n (p.row.drop n) := by
      ext k
      simp only [rowsToMatrix, ← hinv_eq, extractInvRows, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, hfind, Option.getD_some,
        toZModVec_apply]
    have hvm := leftHalf_eq_vecMul_of_mem_span (hspan ▸ hspan' ▸ mem_spanOfBasis_of_mem hpB')
    rw [rref_row_left_single hB' hcov hpB' hpidx, rightHalf_toZModVec_eq_drop] at hvm
    have hrow_mul := congrArg (fun f => f j) hvm
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, hrow_inv, Matrix.one_apply,
      Pi.single_apply, eq_comm] using hrow_mul.symm
  have hdet : (rowsToMatrix n q rows).det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact ⟨hdet, (Matrix.inv_eq_left_inv hmul).symm⟩

private lemma rightHalf_span_eq_top {n q : ℕ} (hq : q.Prime) (rows : List (List ℕ)) :
    Submodule.map rightHalf (spanOfBasis q (2 * n) (vecListInsert q [] (augMatrixRows q n rows))) =
      ⊤ := by
  have : Fact q.Prime := ⟨hq⟩
  have hspan : spanOfBasis q (2 * n) (vecListInsert q [] (augMatrixRows q n rows)) =
      Submodule.span (ZMod q)
        { w | ∃ v ∈ augMatrixRows q n rows, w = toZModVec q (2 * n) v } := by
    rw [spanOfBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩
      (fun _ hu => augMatrixRows_mem_length hu), spanOfBasis_nil, bot_sup_eq]
  rw [hspan, eq_top_iff]
  intro y _
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hpi : Pi.single i (y i) = y i • Pi.single i (1 : ZMod q) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [hpi]
  refine Submodule.smul_mem _ _ ?_
  have himg : (augMatrixRows q n rows).getD i.val [] ∈ augMatrixRows q n rows := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [augMatrixRows_length]; exact i.isLt), Option.getD_some]
    exact List.getElem_mem _
  exact ⟨toZModVec q (2 * n) ((augMatrixRows q n rows).getD i.val []),
    Submodule.subset_span ⟨_, himg, rfl⟩, rightHalf_augRow rows i⟩

private lemma vecMul_adjugate_zero {n q : ℕ} [Fact q.Prime]
    {A : Matrix (Fin n) (Fin n) (ZMod q)} (hdet : A.det ≠ 0) {v : Fin n → ZMod q}
    (hv : 0 = v ᵥ* A) : v = 0 := by
  have hmul := congrArg (· ᵥ* A.adjugate) hv.symm
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.zero_vecMul] at hmul
  have hsmul := congrArg (A.det⁻¹ • ·) hmul
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul, smul_zero] at hsmul
  exact hsmul

private lemma pivotBasis_augMatrixRows_left_lt {q n : ℕ} (hq : q.Prime) {rows : List (List ℕ)}
    (hdet : (rowsToMatrix n q rows).det ≠ 0) :
    ∀ pr ∈ vecListInsert q [] (augMatrixRows q n rows), pr.index < n := by
  have : Fact q.Prime := ⟨hq⟩
  set B := vecListInsert q [] (augMatrixRows q n rows)
  have hB : IsPivotBasis q (2 * n) B :=
    isPivotBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩
      (fun _ hu => augMatrixRows_mem_length hu)
  have hzeros : ∀ pr ∈ B, ∀ k < pr.index, pr.row.getD k 0 = 0 :=
    vecListInsert_sub_left_zero hq ⟨by simp, List.Pairwise.nil⟩ (fun _ h => by cases h)
      (fun _ hu => augMatrixRows_mem_length hu)
  have hspan : spanOfBasis q (2 * n) B =
      Submodule.span (ZMod q)
        { w | ∃ v ∈ augMatrixRows q n rows, w = toZModVec q (2 * n) v } := by
    rw [spanOfBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩
      (fun _ hu => augMatrixRows_mem_length hu), spanOfBasis_nil, bot_sup_eq]
  intro pr hpr
  by_contra hge
  have hle : n ≤ pr.index := Nat.le_of_not_lt hge
  set u := toZModVec q (2 * n) pr.row
  have hleft : leftHalf u = 0 := by
    ext j
    simp only [leftHalf, LinearMap.coe_mk, AddHom.coe_mk, u, toZModVec_apply, Pi.zero_apply]
    rw [hzeros pr hpr j.val (j.isLt.trans_le hle), Nat.cast_zero]
  have hvm : (0 : Fin n → ZMod q) = (rightHalf u) ᵥ* (rowsToMatrix n q rows) := by
    rw [← hleft]
    exact leftHalf_eq_vecMul_of_mem_span (hspan ▸ mem_spanOfBasis_of_mem hpr)
  have hright : rightHalf u = 0 := vecMul_adjugate_zero (by simpa using hdet) hvm
  obtain ⟨hpiv, _, _, hunit⟩ := hB.1 pr hpr
  have hu_piv : u ⟨pr.index, hpiv⟩ = (1 : ZMod q) := by
    simp only [u, toZModVec_apply]; rw [hunit, Nat.cast_one]
  have hu_zero : u ⟨pr.index, hpiv⟩ = 0 := by
    have hk : pr.index - n < n := by omega
    have hidx : (⟨n + (pr.index - n), by omega⟩ : Fin (2 * n)) = ⟨pr.index, hpiv⟩ := by
      ext; dsimp; omega
    have := congrArg (fun f : Fin n → ZMod q => f ⟨pr.index - n, hk⟩) hright
    simpa [rightHalf, hidx] using this
  exact one_ne_zero (hu_piv.symm.trans hu_zero)

private lemma invertMatrix?_of_det_ne_zero {q n : ℕ} (hq : q.Prime) {rows : List (List ℕ)}
    (hdet : (rowsToMatrix n q rows).det ≠ 0) :
    ∃ inv, invertMatrix? q n rows = some inv := by
  have : Fact q.Prime := ⟨hq⟩
  set B := vecListInsert q [] (augMatrixRows q n rows)
  have hB : IsPivotBasis q (2 * n) B :=
    isPivotBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩
      (fun _ hu => augMatrixRows_mem_length hu)
  have hlt : ∀ pr ∈ B, pr.index < n := pivotBasis_augMatrixRows_left_lt hq hdet
  have hlen_le : B.length ≤ n := by
    have hnodup : (B.map PivotRow.index).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hB.2.imp fun h => h.1
    have hsub : (B.map PivotRow.index).toFinset ⊆ Finset.range n := by
      intro i hi
      rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨pr, hpr, rfl⟩
      exact Finset.mem_range.mpr (hlt pr hpr)
    calc B.length = (B.map PivotRow.index).length := (List.length_map _).symm
      _ = (B.map PivotRow.index).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hsub
      _ = n := Finset.card_range n
  have hlen_ge : n ≤ B.length := by
    let F := (B.map fun pr => rightHalf (toZModVec q (2 * n) pr.row)).toFinset
    have hspan_top : Submodule.span (ZMod q) (F : Set (Fin n → ZMod q)) = ⊤ := by
      rw [← rightHalf_span_eq_top hq rows, spanOfBasis, Submodule.map_span]
      congr 1; ext w; simp [F, B, List.mem_map]
    have hfin :
        n ≤ Module.finrank (ZMod q) (Submodule.span (ZMod q) (F : Set (Fin n → ZMod q))) := by
      rw [hspan_top, finrank_top, Module.finrank_fin_fun]
    calc n ≤ Module.finrank (ZMod q) (Submodule.span (ZMod q) (F : Set (Fin n → ZMod q))) := hfin
      _ ≤ (F : Set (Fin n → ZMod q)).toFinset.card :=
        finrank_span_le_card (R := ZMod q) (F : Set (Fin n → ZMod q))
      _ = F.card := by simp
      _ ≤ (B.map fun pr => rightHalf (toZModVec q (2 * n) pr.row)).length :=
        List.toFinset_card_le _
      _ = B.length := List.length_map _
  have hne0 : (q == 0) = false := beq_false_of_ne hq.ne_zero
  have hlen_eq : B.length = n := hlen_le.antisymm hlen_ge
  have hcond : (B.length == n && B.all (fun pr => decide (pr.index < n))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hlen_eq, hlt⟩
  refine ⟨extractInvRows n (rrefFromBasis q B), ?_⟩
  simp [invertMatrix?, B, hne0, hcond]

/-- For prime `q`, `A := rowsToMatrix n q rows` is invertible iff `invertMatrix? q n rows` returns
`some inv`, in which case `rowsToMatrix n q inv = A⁻¹`. -/
theorem invertMatrix?_eq_some_inv {q n : ℕ} (hq : q.Prime) (rows : List (List ℕ)) :
    (rowsToMatrix n q rows).det ≠ 0 ↔
      ∃ inv, invertMatrix? q n rows = some inv ∧
        rowsToMatrix n q inv = (rowsToMatrix n q rows)⁻¹ := by
  constructor
  · intro hdet
    obtain ⟨inv, hinv⟩ := invertMatrix?_of_det_ne_zero hq hdet
    exact ⟨inv, hinv, (invertMatrix?_spec hq hinv).2⟩
  · rintro ⟨inv, hinv, _⟩
    exact (invertMatrix?_spec hq hinv).1

/-- Specialization of `invertMatrix?_eq_some_inv` to `matrixToRows A`. -/
theorem invertMatrix?_matrixToRows_eq_some_inv {q n : ℕ} (hq : q.Prime)
    (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    A.det ≠ 0 ↔
      ∃ inv, invertMatrix? q n (matrixToRows A) = some inv ∧
        rowsToMatrix n q inv = A⁻¹ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  simpa only [rowsToMatrix_matrixToRows] using
    invertMatrix?_eq_some_inv (n := n) hq (matrixToRows A)

/-- Two row lists representing the same `n × n` matrix over `ZMod q` yield identical
`invertMatrix?` outputs. -/
theorem invertMatrix?_congr {q n : ℕ} {rows₁ rows₂ : List (List ℕ)}
    (hmat : rowsToMatrix n q rows₁ = rowsToMatrix n q rows₂) :
    invertMatrix? q n rows₁ = invertMatrix? q n rows₂ := by
  have haug : augMatrixRows q n rows₁ = augMatrixRows q n rows₂ := by
    unfold augMatrixRows normRow
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod q) => (M ⟨i, hi⟩ ⟨j, hj⟩).val) hmat
    simpa only [rowsToMatrix, ZMod.val_natCast] using hij
  simp only [invertMatrix?, haug]

/-! ### Polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

private lemma length_foldl_cons {α β : Type} (f : List α → β → α) (l : List β)
    (init : List α) :
    (l.foldl (fun acc b => f acc b :: acc) init).length = init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, List.length_cons]
    omega

private lemma subScaledMod_zero_mem' (c : ℕ) (v row : List ℕ) {y : ℕ}
    (hy : y ∈ subScaledMod 0 c v row) : y ∈ v := by
  rcases List.mem_map.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
  simp only [Nat.zero_sub, add_zero, Nat.mod_zero]
  exact (List.of_mem_zip hab).1

private lemma reduceVec_zero_mem (B : PivotBasis) (v : List ℕ) {y : ℕ}
    (hy : y ∈ reduceVec 0 B v) : y ∈ v := by
  unfold reduceVec at hy
  rw [modVec_zero] at hy
  suffices h : ∀ (init : List ℕ) (sub : PivotBasis),
      (∀ z ∈ init, z ∈ v) →
      y ∈ sub.foldl (fun cur pr => subScaledMod 0 (cur.getD pr.index 0) cur pr.row) init →
      y ∈ v from
    h v B (fun _ hz => hz) hy
  intro init sub hinit hy_fold
  induction sub generalizing init with
  | nil => exact hinit y hy_fold
  | cons p ps ih =>
    simp only [List.foldl_cons] at hy_fold
    exact ih _ (fun z hz => hinit z (subScaledMod_zero_mem' _ _ _ hz)) hy_fold

private lemma mem_foldl_rrefStep_bound (q : ℕ) (l : PivotBasis) (r : PivotRow)
    (hr : r ∈ l.foldl (fun acc pr => ⟨pr.index, reduceVec q acc pr.row⟩ :: acc) []) :
    ∃ orig ∈ l, r.index = orig.index ∧ r.row.length ≤ orig.row.length ∧
      ∀ y ∈ r.row, (encNat y).length ≤ max (encNat q).length (encZModVec orig.row).length := by
  suffices h : ∀ (init : PivotBasis),
      (∀ x ∈ init, ∃ orig ∈ l, x.index = orig.index ∧ x.row.length ≤ orig.row.length ∧
        ∀ y ∈ x.row,
          (encNat y).length ≤ max (encNat q).length (encZModVec orig.row).length) →
      ∀ sub : PivotBasis, (∀ x ∈ sub, x ∈ l) →
        r ∈ sub.foldl (fun acc pr => ⟨pr.index, reduceVec q acc pr.row⟩ :: acc) init →
        ∃ orig ∈ l, r.index = orig.index ∧ r.row.length ≤ orig.row.length ∧
          ∀ y ∈ r.row,
            (encNat y).length ≤ max (encNat q).length (encZModVec orig.row).length from
    h [] (fun _ h0 => by cases h0) l (fun _ hx => hx) hr
  intro init hinit sub hsub hr_mem
  induction sub generalizing init with
  | nil => exact hinit r hr_mem
  | cons p ps ih =>
    simp only [List.foldl_cons] at hr_mem
    refine ih _ (fun x hx => ?_) (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) hr_mem
    rcases List.mem_cons.mp hx with rfl | hxinit
    · refine ⟨p, hsub p (List.mem_cons_self ..), rfl, reduceVec_length_le q init p.row, ?_⟩
      intro y hy
      by_cases hq : 0 < q
      · have hylt : y < q := reduceVec_mem_lt hq init p.row y hy
        have hsz : (encNat y).length ≤ (encNat q).length := by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hylt.le
        exact hsz.trans (le_max_left _ _)
      · have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq
        have hy' : y ∈ p.row := reduceVec_zero_mem init p.row (hq0 ▸ hy)
        exact (SizedListEncoding.length_elem_le (encA := encNat) p.row y hy').trans
          (le_max_right _ _)
    · exact hinit x hxinit

/-- Computing a standard basis vector modulo `q` takes polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_stdBasisVec :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stdBasisVec p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) encUnary) encZModVec := by
  unfold stdBasisVec
  refine mapWithInput (range.comp (fst (encProd encNat encUnary) encUnary).snd') ?_
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 == q.1.2)
      (encProd (encProd (encProd encNat encUnary) encUnary) encUnary) encBool :=
    unary_beq (snd _ _) (fst _ _).snd'
  have hmod : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => 1 % q.1.1.1)
      (encProd (encProd (encProd encNat encUnary) encUnary) encUnary) encNat :=
    binary_mod' (const 1) (fst _ _).fst'.fst'
  exact hcond.ite' hmod (const 0)

/-- Normalizing a row modulo `q` to length `n` takes polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_normRow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => normRow p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) encZModVec) encZModVec := by
  unfold normRow
  refine mapWithInput (range.comp (fst (encProd encNat encUnary) encZModVec).snd') ?_
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 0)
      (encProd (encProd (encProd encNat encUnary) encZModVec) encUnary) encNat :=
    listGetDWithInput (fst (encProd (encProd encNat encUnary) encZModVec) encUnary).snd' (snd _ _) 0
  exact binary_mod' hget (fst _ _).fst'.fst'

/-- Building the augmented `[A | I_n]` rows modulo `q` takes polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_augMatrixRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => augMatrixRows p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) (encList encZModVec)) (encList encZModVec) := by
  unfold augMatrixRows
  refine mapWithInput (range.comp (fst (encProd encNat encUnary) (encList encZModVec)).snd') ?_
  have hq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.1.1)
      (encProd (encProd (encProd encNat encUnary) (encList encZModVec)) encUnary) encNat :=
    (fst _ _).fst'.fst'
  have hn : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.1.2)
      (encProd (encProd (encProd encNat encUnary) (encList encZModVec)) encUnary) encUnary :=
    (fst _ _).fst'.snd'
  have hrow := listGetDWithInput
    (fst (encProd (encProd encNat encUnary) (encList encZModVec)) encUnary).snd' (snd _ _) []
  have hleft := computableInPolyTime_normRow.comp ((hq.prod hn).prod hrow)
  have hright := computableInPolyTime_stdBasisVec.comp ((hq.prod hn).prod (snd _ _))
  exact (listAppend encNat).comp (hleft.prod hright)

private lemma rref_step_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × PivotBasis) × PivotRow =>
        ⟨p.2.index, reduceVec p.1.1 p.1.2 p.2.row⟩ :: p.1.2)
      (encProd (encProd encNat encPivotBasis) encPivotRow) encPivotBasis := by
  have hp := (fst (encProd encNat encPivotBasis) encPivotRow).fst'
  have hacc := (fst (encProd encNat encPivotBasis) encPivotRow).snd'
  have hidx := encPivotRow_index_polyTime (snd (encProd encNat encPivotBasis) encPivotRow)
  have hrow := encPivotRow_row_polyTime (snd (encProd encNat encPivotBasis) encPivotRow)
  have hred := computableInPolyTime_reduceVec.comp ((hp.prod hacc).prod hrow)
  have hmk := encPivotRow_mk_polyTime hidx hred
  exact (cons encPivotRow).comp (hmk.prod hacc)

/-- The backward-substitution RREF pass `rrefFromBasis` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_rrefFromBasis :
    ComputableInPolyTime (fun p : ℕ × PivotBasis => rrefFromBasis p.1 p.2)
      (encProd encNat encPivotBasis) encPivotBasis := by
  unfold rrefFromBasis
  have hrev : ComputableInPolyTime (fun p : ℕ × PivotBasis => p.2.reverse)
      (encProd encNat encPivotBasis) encPivotBasis :=
    (listReverse encPivotRow).comp (snd encNat encPivotBasis)
  let K := fun p : ℕ × PivotBasis => (encProd encNat encPivotBasis p).length
  let size := fun p : ℕ × PivotBasis =>
    (K p + 1) * (2 * (2 * K p + 1 + K p * (2 * K p + 1)) + 1)
  have hsize : PolyBounded (fun p => (encProd encNat encPivotBasis p).length) size :=
    (PolyBounded.self.add (.const 1)).mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul .self).add (.const 1)).add
          (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))))).add
        (.const 1))
  refine foldlWith (encA := encPivotRow) (encB := encPivotBasis) (encL := encPivotBasis)
    (step := fun q acc pr => ⟨pr.index, reduceVec q acc pr.row⟩ :: acc)
    (fst encNat encPivotBasis) hrev (const []) rref_step_polyTime hsize ?_
  intro p i hi
  set sub := p.2.reverse.take i
  set acc : PivotBasis :=
    sub.foldl (fun (acc : PivotBasis) (pr : PivotRow) =>
      PivotRow.mk pr.index (reduceVec p.1 acc pr.row) :: acc) []
  have hK_q : (encNat p.1).length ≤ K p := by
    simp only [K, length_encProd]; omega
  have hK_B : (encPivotBasis p.2).length ≤ K p := by
    simp only [K, length_encProd]; omega
  have hlen_acc : acc.length ≤ K p := by
    have h1 : acc.length = sub.length := by
      simpa [acc] using length_foldl_cons
        (fun (acc : PivotBasis) (pr : PivotRow) => PivotRow.mk pr.index (reduceVec p.1 acc pr.row))
        sub []
    have h2 : sub.length ≤ p.2.length := by
      simp only [sub, List.length_take, List.length_reverse]
      exact Nat.min_le_right _ _
    exact h1.le.trans (h2.trans ((length_le_length_encList encPivotRow p.2).trans hK_B))
  have helem : ∀ r ∈ acc, (encPivotRow r).length ≤ 2 * K p + 1 + K p * (2 * K p + 1) := by
    intro r hr
    have hmem_rev : ∀ pr ∈ sub, pr ∈ p.2 := fun pr hpr =>
      List.mem_reverse.mp (List.mem_of_mem_take hpr)
    obtain ⟨orig, horig, hr_idx, hr_len, hr_enc⟩ := mem_foldl_rrefStep_bound p.1 sub r hr
    have horig_B := hmem_rev orig horig
    have horig_enc : (encPivotRow orig).length ≤ K p :=
      (SizedListEncoding.length_elem_le (encA := encPivotRow) p.2 orig horig_B).trans hK_B
    have horig_row_enc : (encZModVec orig.row).length ≤ K p :=
      le_trans (by simp only [encPivotRow_apply, length_encProd]; omega) horig_enc
    have hidx_le : r.index ≤ K p := by
      have h1 : orig.index ≤ (encPivotRow orig).length := by
        simp only [encPivotRow_apply, length_encProd, encUnary_apply, List.length_replicate]
        omega
      exact hr_idx ▸ h1.trans horig_enc
    have hrow_len_le : r.row.length ≤ K p :=
      hr_len.trans ((length_le_length_encList encNat orig.row).trans horig_row_enc)
    have hrow_enc : (encZModVec r.row).length ≤ K p * (2 * K p + 1) :=
      (length_encList_le encNat r.row (b := K p) fun y hy =>
        (hr_enc y hy).trans (max_le hK_q horig_row_enc)).trans
        (Nat.mul_le_mul_right _ hrow_len_le)
    simp only [encPivotRow_apply, length_encProd, encUnary_apply, List.length_replicate]
    omega
  exact (length_encList_le encPivotRow acc helem).trans
    (Nat.mul_le_mul_right _ (hlen_acc.trans (Nat.le_succ _)))

/-- Extracting the inverse rows from an RREF pivot basis is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_extractInvRows :
    ComputableInPolyTime (fun p : ℕ × PivotBasis => extractInvRows p.1 p.2)
      (encProd encUnary encPivotBasis) (encList encZModVec) := by
  have heq (p : ℕ × PivotBasis) : extractInvRows p.1 p.2 =
      (List.range p.1).map fun i =>
        (p.2.find? fun pr => pr.index == i).elim [] (fun pr => pr.row.drop p.1) := by
    unfold extractInvRows
    congr 1; funext i
    cases p.2.find? (fun pr => pr.index == i) <;> rfl
  simp_rw [heq]
  refine mapWithInput (range.comp (fst encUnary encPivotBasis)) ?_
  have hfind : ComputableInPolyTime
      (fun q : (ℕ × PivotBasis) × ℕ => q.1.2.find? fun pr => pr.index == q.2)
      (encProd (encProd encUnary encPivotBasis) encUnary) (encSilentOption encPivotRow) := by
    refine findWithInput (fst _ _).snd' ?_
    exact unary_beq (encPivotRow_index_polyTime (snd _ _)) (fst _ _).snd'
  refine optionElimWithInput hfind (const []) ?_
  have hn : ComputableInPolyTime (fun q : ((ℕ × PivotBasis) × ℕ) × PivotRow => q.1.1.1)
      (encProd (encProd (encProd encUnary encPivotBasis) encUnary) encPivotRow) encUnary :=
    (fst _ _).fst'.fst'
  have hrow := encPivotRow_row_polyTime
    (snd (encProd (encProd encUnary encPivotBasis) encUnary) encPivotRow)
  exact listDropWithInput hrow hn

/-- Two-pass matrix inversion `invertMatrix?` over `ZMod q` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_invertMatrix? :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => invertMatrix? p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) (encList encZModVec))
      (encSilentOption (encList encZModVec)) := by
  unfold invertMatrix?
  have hzero : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.1 == 0)
      (encProd (encProd encNat encUnary) (encList encZModVec)) encBool :=
    beq (fst _ _).fst' (const 0)
  have hB : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2))
      (encProd (encProd encNat encUnary) (encList encZModVec)) encPivotBasis :=
    computableInPolyTime_vecListInsert.comp
      (((fst _ _).fst'.prod (const [])).prod computableInPolyTime_augMatrixRows)
  have hlen : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        (vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2)).length == p.1.2)
      (encProd (encProd encNat encUnary) (encList encZModVec)) encBool :=
    unary_beq ((length encPivotRow).comp hB) (fst _ _).snd'
  have hall : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        (vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2)).all fun pr =>
          decide (pr.index < p.1.2))
      (encProd (encProd encNat encUnary) (encList encZModVec)) encBool := by
    refine allWithInput hB ?_
    exact unary_lt' (encPivotRow_index_polyTime (snd _ _)) (fst _ _).fst'.snd'
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        (vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2)).length == p.1.2 &&
          (vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2)).all fun pr =>
            decide (pr.index < p.1.2))
      (encProd (encProd encNat encUnary) (encList encZModVec)) encBool :=
    bool_and.comp (hlen.prod hall)
  have hrref : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        rrefFromBasis p.1.1 (vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2)))
      (encProd (encProd encNat encUnary) (encList encZModVec)) encPivotBasis :=
    computableInPolyTime_rrefFromBasis.comp ((fst _ _).fst'.prod hB)
  have hinv : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        some (extractInvRows p.1.2
          (rrefFromBasis p.1.1 (vecListInsert p.1.1 [] (augMatrixRows p.1.1 p.1.2 p.2)))))
      (encProd (encProd encNat encUnary) (encList encZModVec))
      (encSilentOption (encList encZModVec)) :=
    (optionSome (encList encZModVec)).comp
      (computableInPolyTime_extractInvRows.comp ((fst _ _).snd'.prod hrref))
  exact hzero.ite' (const none) (hcond.ite' hinv (const none))

end PolyTime

end Cslib.Complexity.ZModLinAlg
