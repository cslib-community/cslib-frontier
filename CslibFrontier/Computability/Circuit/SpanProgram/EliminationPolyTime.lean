/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Elimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Uniform Polynomial-Time Word Elimination (`Lin` and `P_L`)

This module supplies uniform multi-tape Turing-machine bit-operation complexity certificates and
word-level implementations over any `FieldOps.IsPolyTime` (and over binary `ZMod q` via
`FieldOps.zmodBinOps_isPolyTime`) for the elimination algorithms of `Elimination.lean` and
`EliminationSynthesis.lean` ([BonehShoup2023], Theorem 22.14, p. 981; #5293):

* `Cslib.FieldOps.kernelVecAtWord`, `Cslib.FieldOps.vecMulSolveWord`: straight-line word-level
  extraction of normalized kernel vectors and left linear system solving (`w ᵥ* M = b`), proved
  algebraically equal to `Cslib.LinearAlgebra.{kernelVecAt, vecMulSolve}` and certified
  `FieldOps.IsPolyTime`.
* `Cslib.Circuits.WordMSP`, `Cslib.Circuits.encWordMSP`: binary-compatible word representation of
  monotone span programs.
* `Cslib.Circuits.WordMSP.recombinationWord` (`Lin`), `Cslib.Circuits.WordMSP.nullVectorWord`, and
  `Cslib.Circuits.WordMSP.normalFormWord` (`P_L`): proved to represent
  `Cslib.Circuits.MonotoneSpanProgram.{recombination, nullVector, normalForm}` over any lawful
  `FieldOps` and certified `ComputableInPolyTime` over arbitrary `FieldOps.IsPolyTime` and over
  binary `ZMod q` (`FieldOps.zmodBinOps`).

## Scope

* All algorithms and polynomial-time certificates here are deterministic and uniform over any
  `FieldOps.IsPolyTime`, with canonical modulo-`q` residue-bound lemmas specialized to
  `FieldOps.zmodBinOps q`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5.2, Theorem 22.14 (p. 981).
-/

public section

namespace Cslib

/-- Binary-compatible framed encoding of a row-major list matrix (or party share vector) over
`encα`. -/
abbrev encWordMatrix {α : Type} (encα : α ↪ List Bool) : List (List α) ↪ List Bool :=
  Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encα)

end Cslib

namespace Cslib.FieldOps

open Finset Turing.MultiTapeTM
open scoped Matrix

/-! ### Straight-line `kernelBasisWord`, `kernelVecAtWord`, and `vecMulSolveWord` -/

section WordLinearSolve

variable {α : Type}

/-- Full candidate kernel basis `N` computed over `ops` by folding `ops.kernelStep` over `rows`
starting from the `cols × cols` identity matrix. -/
@[expose] def kernelBasisWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) : List (List α) :=
  let init := (List.range cols).map fun i =>
    (List.range cols).map fun j => if i = j then ops.one else ops.zero
  rows.foldl (fun acc a => ops.kernelStep a acc) init

/-- Straight-line extraction over `ops` of a kernel vector whose coordinate `j` is normalized to
`1`, mirroring `Cslib.LinearAlgebra.kernelVecAt`. Returns the zero vector when no kernel vector
has a nonzero `j`-th entry. -/
@[expose] def kernelVecAtWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (j : ℕ) : List α :=
  let basis := ops.kernelBasisWord cols rows
  let z0 := ops.norm ops.zero
  ((List.range basis.length).find? fun i =>
    !decide (ops.norm ((basis.getD i []).getD j ops.zero) = z0)).elim
    (List.replicate cols ops.zero)
    fun i =>
      let row := basis.getD i []
      let scale := ops.inv (row.getD j ops.zero)
      row.map (ops.mul scale)

/-- Straight-line left linear solver `w ᵥ* M = b` over `ops`, mirroring
`Cslib.LinearAlgebra.vecMulSolve`. Given `rows` representing `M : Fin rows.length → Fin cols → F`
and target `b : List α`, returns a vector of length `rows.length`. -/
@[expose] def vecMulSolveWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (b : List α) : List α :=
  let augCols := (List.range cols).map fun l =>
    b.getD l ops.zero :: rows.map fun row => row.getD l ops.zero
  let sol := ops.kernelVecAtWord (rows.length + 1) augCols 0
  (List.range rows.length).map fun k => ops.sub ops.zero (sol.getD (k + 1) ops.zero)

private def RectMat (P : α → Prop) (cols : ℕ) (mat : List (List α)) : Prop :=
  mat.length = cols ∧ ∀ r ∈ mat, r.length = cols ∧ ∀ x ∈ r, P x

private theorem rectMat_init (ops : FieldOps α) {P : α → Prop}
    (h0 : P ops.zero) (h1 : P ops.one) (cols : ℕ) :
    RectMat P cols ((List.range cols).map fun i =>
      (List.range cols).map fun j => if i = j then ops.one else ops.zero) := by
  refine ⟨by simp, fun r hr => ?_⟩
  rcases List.mem_map.1 hr with ⟨i, _, rfl⟩
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
  by_cases h : i = j
  · rwa [ite_eq_left h]
  · rwa [ite_eq_right h]

private theorem rectMat_kernelStep [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hsub : ∀ x y, P (ops.sub x y)) {cols : ℕ} (a : List α) {mat : List (List α)}
    (hmat : RectMat P cols mat) : RectMat P cols (ops.kernelStep a mat) := by
  dsimp +zetaDelta only [kernelStep]
  cases hfind : (List.range (mat.map (ops.dot a)).length).find? _ with
  | none => exact hmat
  | some piv =>
    refine ⟨by simp [hmat.1], fun row hrow => ?_⟩
    rcases List.mem_map.1 hrow with ⟨i, hi, rfl⟩
    have hilt : i < mat.length := List.mem_range.1 hi
    have hlen : (mat.getD i []).length = cols := by
      rw [List.getD_eq_getElem _ _ hilt]
      exact (hmat.2 _ (List.getElem_mem hilt)).1
    refine ⟨by simp only [List.length_map, List.length_range, hlen], fun x hx => ?_⟩
    rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
    exact hsub _ _

private theorem kernelBasisWord_rectMat [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (h0 : P ops.zero) (h1 : P ops.one) (hsub : ∀ x y, P (ops.sub x y))
    (cols : ℕ) (rows : List (List α)) :
    RectMat P cols (ops.kernelBasisWord cols rows) :=
  rows.foldlRecOn (motive := RectMat P cols) _ (rectMat_init ops h0 h1 cols)
    fun _ hmat a _ => rectMat_kernelStep ops hsub a hmat

/-- Every vector in `ops.kernelBasisWord cols rows` has length `cols`, as does the outer list. -/
theorem length_kernelBasisWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) :
    (ops.kernelBasisWord cols rows).length = cols ∧
      ∀ row ∈ ops.kernelBasisWord cols rows, row.length = cols :=
  let h := kernelBasisWord_rectMat ops (P := fun _ => True) trivial trivial (fun _ _ => trivial)
    cols rows
  ⟨h.1, fun r hr => (h.2 r hr).1⟩

/-- `ops.kernelVecAtWord cols rows j` always has length `cols`. -/
@[simp] theorem length_kernelVecAtWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (j : ℕ) :
    (ops.kernelVecAtWord cols rows j).length = cols := by
  have hlen := kernelBasisWord_rectMat ops (P := fun _ => True) trivial trivial
    (fun _ _ => trivial) cols rows
  dsimp +zetaDelta only [kernelVecAtWord]
  cases hfind : (List.range (ops.kernelBasisWord cols rows).length).find? _ with
  | none =>
    simp
  | some i =>
    have hi : i < (ops.kernelBasisWord cols rows).length :=
      List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    simp only [Option.elim_some, List.length_map, List.getD_eq_getElem _ _ hi]
    exact (hlen.2 _ (List.getElem_mem hi)).1

/-- Every entry of `ops.kernelVecAtWord cols rows j` satisfies any predicate closed under
`ops.zero` and `ops.mul`. -/
theorem mem_kernelVecAtWord_closed [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (h0 : P ops.zero) (hmul : ∀ x y, P (ops.mul x y))
    (cols : ℕ) (rows : List (List α)) (j : ℕ) {v : α}
    (hv : v ∈ ops.kernelVecAtWord cols rows j) : P v := by
  dsimp +zetaDelta only [kernelVecAtWord] at hv
  cases hopt : (List.range (ops.kernelBasisWord cols rows).length).find? (fun i =>
    !decide (ops.norm (((ops.kernelBasisWord cols rows).getD i []).getD j ops.zero) =
      ops.norm ops.zero)) with
  | none =>
    rw [hopt, Option.elim_none] at hv
    exact (List.mem_replicate.1 hv).2 ▸ h0
  | some i =>
    rw [hopt, Option.elim_some] at hv
    rcases List.mem_map.1 hv with ⟨y, _, rfl⟩
    exact hmul _ y

/-- `ops.vecMulSolveWord cols rows b` always has length `rows.length`. -/
@[simp] theorem length_vecMulSolveWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (b : List α) :
    (ops.vecMulSolveWord cols rows b).length = rows.length := by
  simp [vecMulSolveWord]

/-- Every entry of `ops.vecMulSolveWord cols rows b` satisfies any predicate closed under
`ops.sub`. -/
theorem mem_vecMulSolveWord_closed [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hsub : ∀ x y, P (ops.sub x y))
    (cols : ℕ) (rows : List (List α)) (b : List α) {v : α}
    (hv : v ∈ ops.vecMulSolveWord cols rows b) : P v := by
  unfold vecMulSolveWord at hv
  rcases List.mem_map.1 hv with ⟨_, _, rfl⟩
  exact hsub _ _

end WordLinearSolve

/-! ### Algebraic correctness of `kernelVecAtWord` and `vecMulSolveWord` -/

namespace Lawful

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

private def BasisRep (ops : FieldOps α) (toField : α → F) {cols : ℕ}
    (basis : List (List α)) (NF : Fin cols → Fin cols → F) : Prop :=
  basis.length = cols ∧ ∀ i : Fin cols, (basis.getD i.val []).length = cols ∧
    ∀ j : Fin cols, toField ((basis.getD i.val []).getD j.val ops.zero) = NF i j

private lemma getD_map_range {β : Type*} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

private theorem kernelVecAt_reindex {F : Type*} [Field F] [DecidableEq F] {r₁ r₂ n : ℕ}
    (hr : r₁ = r₂) (A₁ : Matrix (Fin r₁) (Fin n) F) (A₂ : Matrix (Fin r₂) (Fin n) F)
    (hA : ∀ i : Fin r₁, ∀ j, A₁ i j = A₂ (i.cast hr) j) (j : Fin n) :
    LinearAlgebra.kernelVecAt A₁ j = LinearAlgebra.kernelVecAt A₂ j := by
  subst hr
  congr 1
  ext i k
  exact hA i k

private theorem find?_range_first [DecidableEq F] {n : ℕ} {pred : ℕ → Bool} {b : Fin n → F}
    (hp : ∀ i : Fin n, pred i.val = decide (b i ≠ 0)) :
    ((List.range n).find? pred = none ∧ b = 0) ∨
      ∃ j : Fin n, (List.range n).find? pred = some j.val ∧ b j ≠ 0 ∧ ∀ i < j, b i = 0 := by
  cases hfind : (List.range n).find? pred with
  | none =>
    refine Or.inl ⟨rfl, funext fun i => ?_⟩
    have hfalse := List.find?_eq_none.1 hfind i.val (List.mem_range.2 i.isLt)
    simpa [hp i] using hfalse
  | some idx =>
    obtain ⟨hpred, k, hk, heq, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hfind
    simp only [List.length_range, List.getElem_range] at hk heq
    subst heq
    refine Or.inr ⟨⟨k, hk⟩, rfl, ?_, fun i hi => ?_⟩
    · simpa [hp ⟨k, hk⟩] using hpred
    · have hb : (!pred i.val) = true := by
        simpa [List.getElem_range] using hbefore i.val hi
      simpa [hp i] using hb

private theorem basisRep_kernelStep [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) {cols : ℕ} (a : List α) {basis : List (List α)}
    {NF : Fin cols → Fin cols → F} (hB : BasisRep ops toField basis NF) :
    BasisRep ops toField (ops.kernelStep a basis)
      (LinearAlgebra.kernelStep (fun j : Fin cols => toField (a.getD j.val ops.zero)) NF) := by
  let aF : Fin cols → F := fun j => toField (a.getD j.val ops.zero)
  let rowVals := LinearAlgebra.rowValues aF NF
  have hval (i : Fin cols) :
      toField ((basis.map (ops.dot a)).getD i.val ops.zero) = rowVals i := by
    have hi : i.val < basis.length := hB.1.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
      ← List.getD_eq_getElem basis [] hi,
      h.toRingLawful.toRing_dot a _ ((Nat.min_le_right _ _).trans (hB.2 i).1.le)]
    exact congrArg (aF ⬝ᵥ ·) (funext (hB.2 i).2)
  have hpred (i : Fin cols) :
      (!decide (ops.norm ((basis.map (ops.dot a)).getD i.val ops.zero) = ops.norm ops.zero)) =
        decide (rowVals i ≠ 0) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      h.norm_eq_iff, h.toRing_zero, hval i]
  dsimp +zetaDelta only [kernelStep]
  rw [show (basis.map (ops.dot a)).length = cols by simp [hB.1]]
  rcases find?_range_first
      (pred := fun j => !decide (ops.norm ((basis.map (ops.dot a)).getD j ops.zero) =
        ops.norm ops.zero)) (b := rowVals) hpred with
    ⟨hfind, hb0⟩ | ⟨piv, hfind, hpiv_ne, hpiv_lt⟩
  · rw [hfind, Option.elim_none]
    refine ⟨hB.1, fun i => ⟨(hB.2 i).1, fun j => ?_⟩⟩
    have hfl : LinearAlgebra.firstFlags rowVals = 0 := LinearAlgebra.firstFlags_of_eq_zero hb0
    have hpv : LinearAlgebra.pivotVec aF NF = 0 := by
      dsimp only [LinearAlgebra.pivotVec]
      rw [show LinearAlgebra.rowValues aF NF = rowVals from rfl, hfl]
      simp
    rw [(hB.2 i).2 j, LinearAlgebra.kernelStep, hpv]
    simp
  · rw [hfind, Option.elim_some]
    obtain ⟨piv', hpiv', hlt', hfl⟩ :=
      (LinearAlgebra.sum_firstFlags_smul_eq rowVals NF).resolve_left
        fun ⟨hb0, _⟩ => hpiv_ne (congrFun hb0 piv)
    have hpiv_j : piv = piv' := le_antisymm
      (not_lt.1 fun hlt => hpiv' (hpiv_lt piv' hlt)) (not_lt.1 fun hlt => hpiv_ne (hlt' piv hlt))
    subst hpiv_j
    have hpv : LinearAlgebra.pivotVec aF NF = NF piv := hfl
    have hinv : toField (ops.inv ((basis.map (ops.dot a)).getD piv.val ops.zero)) =
        (rowVals piv)⁻¹ := by
      rw [h.toField_inv (hval piv ▸ hpiv_ne), hval piv]
    refine ⟨by simp [hB.1], fun i => ?_⟩
    have hi : i.val < basis.length := hB.1.symm ▸ i.isLt
    refine ⟨by rw [getD_map_range _ _ _ hi, List.length_map, List.length_range, (hB.2 i).1],
      fun j => ?_⟩
    rw [getD_map_range _ _ _ hi, getD_map_range _ _ _ ((hB.2 i).1.symm ▸ j.isLt),
      h.toRing_sub, h.toRing_mul, h.toRing_mul, (hB.2 i).2 j, (hB.2 piv).2 j, hval i, hinv]
    rw [LinearAlgebra.kernelStep, hpv]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    rfl

private theorem basisRep_kernelBasisWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) :
    BasisRep ops toField (ops.kernelBasisWord cols rows)
      (LinearAlgebra.kernelBasis (Matrix.of fun (i : Fin rows.length) (j : Fin cols) =>
        toField (rows[i].getD j.val ops.zero))) := by
  let A : Matrix (Fin rows.length) (Fin cols) F :=
    Matrix.of fun i j => toField (rows[i].getD j.val ops.zero)
  suffices ∀ k (hk : k ≤ rows.length), BasisRep ops toField
      ((rows.take k).foldl (fun acc a => ops.kernelStep a acc)
        ((List.range cols).map fun i =>
          (List.range cols).map fun j => if i = j then ops.one else ops.zero))
      (LinearAlgebra.kernelBasisUpTo A k) by
    have hfull := this rows.length le_rfl
    rwa [List.take_length] at hfull
  intro k hk
  induction k with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    refine ⟨by simp, fun i => ⟨by simp [i.isLt], fun j => ?_⟩⟩
    rw [getD_map_range _ _ _ i.isLt, getD_map_range _ _ _ j.isLt]
    simp only [LinearAlgebra.kernelBasisUpTo, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij, h.toRing_one]
    · simp [hij, Fin.val_inj, Ne.symm hij, h.toRing_zero]
  | succ k ih =>
    have hlt : k < rows.length := hk
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      LinearAlgebra.kernelBasisUpTo, dite_eq_left hlt]
    exact basisRep_kernelStep h rows[k] (ih (Nat.le_of_succ_le hk))

/-- Exact entrywise agreement of `ops.kernelVecAtWord cols rows j.val` (mapped via `toField`) with
`Cslib.LinearAlgebra.kernelVecAt` on the decoded matrix. -/
theorem map_toField_kernelVecAtWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (j : Fin cols) :
    (ops.kernelVecAtWord cols rows j.val).map toField =
      List.ofFn (LinearAlgebra.kernelVecAt
        (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
          toField (rows[i].getD c.val ops.zero)) j) := by
  let A : Matrix (Fin rows.length) (Fin cols) F :=
    Matrix.of fun i c => toField (rows[i].getD c.val ops.zero)
  have hB : BasisRep ops toField (ops.kernelBasisWord cols rows) (LinearAlgebra.kernelBasis A) :=
    basisRep_kernelBasisWord h cols rows
  have hpred (i : Fin cols) :
      (!decide (ops.norm (((ops.kernelBasisWord cols rows).getD i.val []).getD j.val ops.zero) =
        ops.norm ops.zero)) = decide (LinearAlgebra.kernelBasis A i j ≠ 0) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      h.norm_eq_iff, h.toRing_zero, (hB.2 i).2 j]
  dsimp +zetaDelta only [kernelVecAtWord]
  rw [hB.1]
  rcases find?_range_first
      (pred := fun i => !decide (ops.norm (((ops.kernelBasisWord cols rows).getD i []).getD
        j.val ops.zero) = ops.norm ops.zero))
      (b := fun i : Fin cols => LinearAlgebra.kernelBasis A i j) hpred with
    ⟨hfind, hb0⟩ | ⟨i₀, hfind, hi₀_ne, hi₀_lt⟩
  · rw [hfind, Option.elim_none]
    have hpv : LinearAlgebra.kernelPivotAt A j = 0 := by
      simp [LinearAlgebra.kernelPivotAt, LinearAlgebra.firstFlags_of_eq_zero hb0]
    have hkv : LinearAlgebra.kernelVecAt A j = 0 := by
      simp [LinearAlgebra.kernelVecAt, hpv]
    rw [hkv]
    refine List.ext_getElem (by simp) fun col hcol _ => ?_
    simp [h.toRing_zero]
  · rw [hfind, Option.elim_some]
    obtain ⟨i₁, hi₁, hlt₁, hpv₁⟩ := (LinearAlgebra.sum_firstFlags_smul_eq
      (fun i => LinearAlgebra.kernelBasis A i j) (LinearAlgebra.kernelBasis A)).resolve_left
      fun ⟨hb0, _⟩ => hi₀_ne (congrFun hb0 i₀)
    have heqi : i₀ = i₁ := le_antisymm
      (not_lt.1 fun hlt => hi₁ (hi₀_lt i₁ hlt)) (not_lt.1 fun hlt => hi₀_ne (hlt₁ i₀ hlt))
    subst heqi
    have hpiv : LinearAlgebra.kernelPivotAt A j = LinearAlgebra.kernelBasis A i₀ := hpv₁
    have hinv : toField (ops.inv (((ops.kernelBasisWord cols rows).getD i₀.val []).getD j.val
        ops.zero)) = (LinearAlgebra.kernelBasis A i₀ j)⁻¹ := by
      rw [h.toField_inv (((hB.2 i₀).2 j).symm ▸ hi₀_ne), (hB.2 i₀).2 j]
    refine List.ext_getElem (by simp only [List.length_map, (hB.2 i₀).1, List.length_ofFn])
      fun col hcol _ => ?_
    have hcol' : col < ((ops.kernelBasisWord cols rows).getD i₀.val []).length := by
      simpa using hcol
    rw [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ ops.zero hcol',
      h.toRing_mul, hinv, (hB.2 i₀).2 ⟨col, (hB.2 i₀).1 ▸ hcol'⟩, List.getElem_ofFn]
    dsimp only [LinearAlgebra.kernelVecAt]
    rw [hpiv, Pi.smul_apply, smul_eq_mul]

/-- Entrywise decoded agreement between `ops.kernelVecAtWord cols rows j.val` and
`Cslib.LinearAlgebra.kernelVecAt`. -/
theorem toField_getD_kernelVecAtWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (j c : Fin cols) :
    toField ((ops.kernelVecAtWord cols rows j.val).getD c.val ops.zero) =
      LinearAlgebra.kernelVecAt
        (Matrix.of fun (i : Fin rows.length) (col : Fin cols) =>
          toField (rows[i].getD col.val ops.zero)) j c := by
  have hc : c.val < (ops.kernelVecAtWord cols rows j.val).length := by
    simp
  rw [List.getD_eq_getElem _ _ hc]
  have hget := congrArg (fun l => l[c.val]?) (h.map_toField_kernelVecAtWord cols rows j)
  rw [List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some, List.getElem?_ofFn,
    dite_eq_left c.isLt] at hget
  exact Option.some.inj hget

/-- Exact entrywise agreement of `ops.vecMulSolveWord cols rows b` (mapped via `toField`) with
`Cslib.LinearAlgebra.vecMulSolve` on the decoded matrix and target vector. -/
theorem map_toField_vecMulSolveWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (b : List α) :
    (ops.vecMulSolveWord cols rows b).map toField =
      List.ofFn (LinearAlgebra.vecMulSolve
        (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
          toField (rows[i].getD c.val ops.zero))
        (fun c : Fin cols => toField (b.getD c.val ops.zero))) := by
  let M : Matrix (Fin rows.length) (Fin cols) F :=
    Matrix.of fun i c => toField (rows[i].getD c.val ops.zero)
  let bF : Fin cols → F := fun c => toField (b.getD c.val ops.zero)
  let augCols : List (List α) := (List.range cols).map fun l =>
    b.getD l ops.zero :: rows.map fun row => row.getD l ops.zero
  have haug_len : augCols.length = cols := by simp [augCols]
  have haug_eq (l : Fin augCols.length) (k : Fin (rows.length + 1)) :
      toField (augCols[l].getD k.val ops.zero) =
        LinearAlgebra.vecMulSolveMatrix M bF (l.cast haug_len) k := by
    simp only [augCols]
    refine Fin.cases ?_ (fun r => ?_) k
    · simp [LinearAlgebra.vecMulSolveMatrix, bF]
    · simp [LinearAlgebra.vecMulSolveMatrix, M, r.isLt]
  have hker := h.map_toField_kernelVecAtWord (rows.length + 1) augCols 0
  have h0 : ((0 : Fin (rows.length + 1)) : ℕ) = 0 := rfl
  rw [h0] at hker
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk' : k < rows.length := by simpa using hk
  have hsol := congrArg (fun xs => xs[k + 1]?) hker
  have hsol_len : k + 1 < (ops.kernelVecAtWord (rows.length + 1) augCols 0).length := by
    simp [hk']
  rw [List.getElem?_map, List.getElem?_eq_getElem hsol_len, Option.map_some, List.getElem?_ofFn,
    dite_eq_left (Nat.succ_lt_succ hk')] at hsol
  have hsol' := Option.some.inj hsol
  have hmat :
      LinearAlgebra.kernelVecAt
          (Matrix.of fun (l : Fin augCols.length) (c : Fin (rows.length + 1)) =>
            toField (augCols[l].getD c.val ops.zero))
          0 ⟨k + 1, Nat.succ_lt_succ hk'⟩ =
        LinearAlgebra.kernelVecAt (LinearAlgebra.vecMulSolveMatrix M bF) 0
          (Fin.succ ⟨k, hk'⟩) :=
    congrFun (kernelVecAt_reindex haug_len
      (Matrix.of fun (l : Fin augCols.length) (c : Fin (rows.length + 1)) =>
        toField (augCols[l].getD c.val ops.zero))
      (LinearAlgebra.vecMulSolveMatrix M bF) haug_eq 0) ⟨k + 1, Nat.succ_lt_succ hk'⟩
  dsimp +zetaDelta only [vecMulSolveWord] at hk ⊢
  rw [List.getElem_map, List.getElem_map, List.getElem_range,
    h.toRing_sub, h.toRing_zero, zero_sub,
    List.getD_eq_getElem _ _ hsol_len, hsol', hmat, List.getElem_ofFn]
  rfl

/-- Entrywise decoded agreement between `ops.vecMulSolveWord cols rows b` and
`Cslib.LinearAlgebra.vecMulSolve`. -/
theorem toField_getD_vecMulSolveWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (b : List α)
    (k : Fin rows.length) :
    toField ((ops.vecMulSolveWord cols rows b).getD k.val ops.zero) =
      LinearAlgebra.vecMulSolve
        (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
          toField (rows[i].getD c.val ops.zero))
        (fun c : Fin cols => toField (b.getD c.val ops.zero)) k := by
  have hk : k.val < (ops.vecMulSolveWord cols rows b).length := by
    simp
  rw [List.getD_eq_getElem _ _ hk]
  have hget := congrArg (fun l => l[k.val]?) (h.map_toField_vecMulSolveWord cols rows b)
  rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, List.getElem?_ofFn,
    dite_eq_left k.isLt] at hget
  exact Option.some.inj hget

end Lawful

/-! ### Polynomial-time certificates for `kernelVecAtWord` and `vecMulSolveWord` -/

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
  {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn zero one norm inv add sub mul

private theorem decide_ne_norm_zero [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {a : γ → α} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x =>
      !decide ((ops (s x)).norm (a x) = (ops (s x)).norm (ops (s x)).zero)) encIn encBool := by
  have _ := decide_eq' (h.norm hs ha) (h.norm hs (h.zero hs))
  polytime

private theorem kernelStepWord [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {a : γ → List α} {mat : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn (encList encα))
    (hmat : ComputableInPolyTime mat encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelStep (a x) (mat x))
      encIn (encList (encList encα)) := by
  have hvals : ComputableInPolyTime (fun x => (mat x).map ((ops (s x)).dot (a x)))
      encIn (encList encα) :=
    mapWith (encP := encProd encπ (encList encα)) (encA := encList encα) (encB := encα)
      (par := fun x => (s x, a x)) (list := mat) (f := fun p => (ops p.1.1).dot p.1.2 p.2)
      (dot h (fst _ _).fst' (fst _ _).snd' (snd _ _)) (hs.prod ha) hmat
  have hstep : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
      (List.range ((mat q.1.1).getD q.2 []).length).map fun col =>
        (ops (s q.1.1)).sub (((mat q.1.1).getD q.2 []).getD col (ops (s q.1.1)).zero)
          ((ops (s q.1.1)).mul
            ((ops (s q.1.1)).mul
              (((mat q.1.1).map ((ops (s q.1.1)).dot (a q.1.1))).getD q.2 (ops (s q.1.1)).zero)
              ((ops (s q.1.1)).inv
                (((mat q.1.1).map ((ops (s q.1.1)).dot (a q.1.1))).getD q.1.2
                  (ops (s q.1.1)).zero)))
            (((mat q.1.1).getD q.1.2 []).getD col (ops (s q.1.1)).zero)))
      (encProd (encProd encIn encUnary) encUnary) (encList encα) := by
    have _ : ComputableInPolyTime (fun q : γ × ℕ => (mat q.1).map ((ops (s q.1)).dot (a q.1)))
        (encProd encIn encUnary) (encList encα) :=
      hvals.comp (fst encIn encUnary)
    realize_ppt
  have hmap : ComputableInPolyTime (fun q : γ × ℕ =>
      (List.range (mat q.1).length).map fun i =>
        (List.range ((mat q.1).getD i []).length).map fun col =>
          (ops (s q.1)).sub (((mat q.1).getD i []).getD col (ops (s q.1)).zero)
            ((ops (s q.1)).mul
              ((ops (s q.1)).mul
                (((mat q.1).map ((ops (s q.1)).dot (a q.1))).getD i (ops (s q.1)).zero)
                ((ops (s q.1)).inv
                  (((mat q.1).map ((ops (s q.1)).dot (a q.1))).getD q.2 (ops (s q.1)).zero)))
              (((mat q.1).getD q.2 []).getD col (ops (s q.1)).zero)))
      (encProd encIn encUnary) (encList (encList encα)) :=
    mapWithInput (range.comp (hmat.length_list'.comp (fst encIn encUnary))) hstep
  exact (optionElimWithInput (findWithInput (range.comp hvals.length_list')
      (decide_ne_norm_zero h (hs.comp (fst encIn encUnary))
        (listGetD_dyn (hvals.comp (fst encIn encUnary)) (snd encIn encUnary)
          (h.zero (hs.comp (fst encIn encUnary))))))
    hmat hmap).of_enc_eq fun x => by
      dsimp only [FieldOps.kernelStep]
      rfl

attribute [local fun_prop] kernelStepWord

private theorem kernelBasisWord_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {cols : γ → ℕ} {rows : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ) (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelBasisWord (cols x) (rows x))
      encIn (encList (encList encα)) := by
  obtain ⟨B, hB, _, _, hsub_le, _⟩ := h.elemBound
  let B' (x : γ) := B (s x) + (encα (ops (s x)).zero).length + (encα (ops (s x)).one).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    ((hB.comp hs.polyBounded_length).add (h.zero hs).polyBounded_length).add
      (h.one hs).polyBounded_length
  let init (x : γ) := (List.range (cols x)).map fun i =>
    (List.range (cols x)).map fun j => if i = j then (ops (s x)).one else (ops (s x)).zero
  have hfold := (foldlWith_spec (encA := encList encα) (encL := encList (encList encα))
    (encB := encList (encList encα)) (par := fun x => x) (init := init)
    (step := fun x acc a => (ops (s x)).kernelStep a acc)
    id' hrows (by polytime [init]) (by polytime)
    (fun x _ mat => RectMat (fun v => (encα v).length ≤ B' x) (cols x) mat)
    (fun x => rectMat_init (ops (s x))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) (cols x))
    (fun x _ _ a _ hmat => rectMat_kernelStep (ops (s x))
      (fun u v => (hsub_le (s x) u v).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      a hmat)
    (size := fun x => cols x * (2 * (cols x * (2 * B' x + 1)) + 1)) (by growth_poly)
    (fun x _ mat _ hmat =>
      (length_encList_le (encList encα) mat (b := cols x * (2 * B' x + 1)) fun row hrow =>
        (length_encList_le encα row (hmat.2 row hrow).2).trans (by rw [(hmat.2 row hrow).1])).trans
        (by simp [hmat.1]))).1
  simpa [FieldOps.kernelBasisWord] using hfold

attribute [local fun_prop] kernelBasisWord_pt

/-- Compositional polynomial-time certificate for `FieldOps.kernelVecAtWord`. -/
theorem kernelVecAtWord [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {cols j : γ → ℕ} {rows : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encWordMatrix encα))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelVecAtWord (cols x) (rows x) (j x))
      encIn (encList encα) := by
  dsimp only [encWordMatrix] at hrows
  have hbasis : ComputableInPolyTime (fun x => (ops (s x)).kernelBasisWord (cols x) (rows x))
      encIn (encList (encList encα)) := by polytime
  have hpred : ComputableInPolyTime (fun p : γ × ℕ =>
      !decide ((ops (s p.1)).norm
        ((((ops (s p.1)).kernelBasisWord (cols p.1) (rows p.1)).getD p.2 []).getD (j p.1)
          (ops (s p.1)).zero) = (ops (s p.1)).norm (ops (s p.1)).zero))
      (encProd encIn encUnary) encBool :=
    decide_ne_norm_zero h (hs.comp (fst encIn encUnary)) (by polytime)
  unfold FieldOps.kernelVecAtWord
  exact optionElimWithInput (findWithInput (range.comp hbasis.length_list') hpred)
    (replicate hcols (h.zero hs)) (by polytime)

attribute [local fun_prop] kernelVecAtWord

/-- Compositional polynomial-time certificate for `FieldOps.vecMulSolveWord`. -/
theorem vecMulSolveWord [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {cols : γ → ℕ} {rows : γ → List (List α)} {b : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encWordMatrix encα))
    (hb : ComputableInPolyTime b encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).vecMulSolveWord (cols x) (rows x) (b x))
      encIn (encList encα) := by
  dsimp only [encWordMatrix] at hrows
  have haug : ComputableInPolyTime (fun x => (List.range (cols x)).map fun l =>
      (b x).getD l (ops (s x)).zero :: (rows x).map fun row => row.getD l (ops (s x)).zero)
      encIn (encList (encList encα)) := by
    realize_ppt
  have hsol : ComputableInPolyTime (fun x => (ops (s x)).kernelVecAtWord ((rows x).length + 1)
      ((List.range (cols x)).map fun l =>
        (b x).getD l (ops (s x)).zero :: (rows x).map fun row => row.getD l (ops (s x)).zero) 0)
      encIn (encList encα) :=
    h.kernelVecAtWord hs (unary_add.comp (hrows.length_list'.prod (const 1))) haug (const 0)
  unfold FieldOps.vecMulSolveWord
  dsimp only
  realize_ppt

end IsPolyTime

end Cslib.FieldOps

/-! ### Word monotone span programs and Theorem 22.14 (`Lin` / `P_L`) -/

namespace Cslib.Circuits

open Cslib Cslib.Circuits.MonotoneSpanProgram Turing.MultiTapeTM
open scoped Matrix

/-- Word-level monotone span program over party indices `0, …, partyRows.length - 1`:
`partyRows[i]` is party `i`'s matrix of rows (each of target length `tailDim + 1`). -/
structure WordMSP (α : Type) where
  /-- Auxiliary randomness dimension (`tailDim + 1` total columns). -/
  tailDim : ℕ
  /-- Party-indexed list of row lists (matrices). -/
  partyRows : List (List (List α))
  deriving DecidableEq, Repr, Inhabited

/-- Binary-compatible framed encoding of `WordMSP α`, encoding `tailDim` in unary (matching the
explicit matrix column layout) and `partyRows` as nested framed lists. -/
enc_structure encWordMSP (α : Type) (encα : α ↪ List Bool) : WordMSP α where
  tailDim : encUnary,
  partyRows : (encList (encList (encList encα)))

namespace WordMSP

section Ops

variable {α : Type}

/-- Word-level coalition matrix stack (`MonotoneSpanProgram.stack`), keeping member rows intact and
zeroing non-member rows to length `w.tailDim + 1`. -/
@[expose] def stackWord (ops : FieldOps α) (w : WordMSP α) (coal : List ℕ) : List (List α) :=
  w.partyRows.zipIdx.flatMap fun pm =>
    if decide (pm.2 ∈ coal) then pm.1
    else pm.1.map fun _ => List.replicate (w.tailDim + 1) ops.zero

/-- Prefix sums `[0, xs[0], xs[0] + xs[1], …]` of natural lengths. -/
@[expose] def prefixSums (xs : List ℕ) : List ℕ :=
  (List.range xs.length).map fun i => (xs.take i).foldl (· + ·) 0

/-- Split a flat list into consecutive chunks of the requested lengths `lens`. -/
@[expose] def splitByLengths {β : Type} (xs : List β) (lens : List ℕ) : List (List β) :=
  ((prefixSums lens).zip lens).map fun p => (xs.drop p.1).take p.2

/-- **Word-level algorithm `Lin`** ([BonehShoup2023], Theorem 22.14(a), p. 981): computes a list
of party recombination vectors over `ops` solving `w ᵥ* stack = e₁`. -/
@[expose] def recombinationWord [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) : List (List α) :=
  let target := ops.one :: List.replicate w.tailDim ops.zero
  let sol := ops.vecMulSolveWord (w.tailDim + 1) (w.stackWord ops coal) target
  splitByLengths sol (w.partyRows.map List.length)

/-- Word-level kernel vector extraction (`MonotoneSpanProgram.nullVector`) with first entry `1`
when `coal` is unauthorized and `0` when authorized. -/
@[expose] def nullVectorWord [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) : List α :=
  ops.kernelVecAtWord (w.tailDim + 1) (w.stackWord ops coal) 0

/-- **Word-level program `P_L`** ([BonehShoup2023], Theorem 22.14(b), p. 981): multiplies each
matrix of `w` on the right by the shear matrix with first column `w.nullVectorWord ops coal`,
replacing column `0` with `M_i *ᵥ v` and normalizing the remaining entries. -/
@[expose] def normalFormWord [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) : WordMSP α where
  tailDim := w.tailDim
  partyRows :=
    let v := w.nullVectorWord ops coal
    w.partyRows.map fun mat => mat.map fun row =>
      ops.dot row v :: (List.range w.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)

end Ops

/-! ### Correctness of `WordMSP` elimination (`Lin`, `nullVector`, `P_L`) -/

section Semantics

/-- Semantic representation relation between `w : WordMSP α` (via `ops`, `toField`) and a typed
monotone span program `P : MonotoneSpanProgram F (Fin N)`. -/
structure RepresentsMSP {α : Type} {F : Type*} (ops : FieldOps α) (toField : α → F) {N : ℕ}
    (w : WordMSP α) (P : MonotoneSpanProgram F (Fin N)) : Prop where
  /-- Outer list has `N` parties. -/
  partyRows_length : w.partyRows.length = N
  /-- Auxiliary column dimension matches `P.tailDim`. -/
  tailDim_eq : w.tailDim = P.tailDim
  /-- Every party matrix has `P.rowDim p` rows. -/
  rowDim_eq : ∀ p : Fin N, (w.partyRows.getD p.val []).length = P.rowDim p
  /-- Every row in every party matrix has `w.tailDim + 1` columns. -/
  row_length : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length = w.tailDim + 1
  /-- Decoded entries match `P.matrix p r c`. -/
  entry_eq : ∀ (p : Fin N) (r : Fin (P.rowDim p)) (c : Fin (P.tailDim + 1)),
    toField (((w.partyRows.getD p.val []).getD r.val []).getD c.val ops.zero) = P.matrix p r c

/-- Canonical modulo-`q` residue bound on all entries of `w : WordMSP ℕ`. -/
@[expose] def AllLt (q : ℕ) (w : WordMSP ℕ) : Prop :=
  ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ x ∈ row, x < q

private lemma zmodBinOps_zero_lt {q : ℕ} (hq : 0 < q) : (FieldOps.zmodBinOps q).zero < q :=
  hq

private lemma zmodBinOps_norm_lt {q : ℕ} (hq : 0 < q) (a : ℕ) :
    (FieldOps.zmodBinOps q).norm a < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt a hq

private lemma zmodBinOps_add_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (FieldOps.zmodBinOps q).add a b < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

private lemma zmodBinOps_sub_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (FieldOps.zmodBinOps q).sub a b < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

private lemma zmodBinOps_mul_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (FieldOps.zmodBinOps q).mul a b < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

private lemma zmodBinOps_dot_lt {q : ℕ} (hq : 0 < q) (u v : List ℕ) :
    (FieldOps.zmodBinOps q).dot u v < q := by
  unfold FieldOps.dot
  induction (List.range (min u.length v.length)) using List.reverseRecOn with
  | nil => simpa [FieldOps.zmodBinOps, FieldOps.zmodOps] using hq
  | append_singleton xs i _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact zmodBinOps_add_lt hq _ _

/-- Flattening block index equivalence matching `finSigmaFinEquiv`. -/
theorem getElem_flatten_of_finSigmaFinEquiv {β : Type*} {m : ℕ} {d : Fin m → ℕ}
    (ls : List (List β)) (hlen : ls.length = m) (hsub : ∀ i : Fin m, ls[i.val].length = d i)
    (k : (i : Fin m) × Fin (d i)) :
    ∃ (hlt₁ : (finSigmaFinEquiv k : ℕ) < ls.flatten.length)
      (hlt₂ : (k.2 : ℕ) < ls[k.1.val].length),
      ls.flatten[(finSigmaFinEquiv k : ℕ)] = ls[k.1.val][(k.2 : ℕ)] := by
  induction m generalizing ls with
  | zero => exact k.1.elim0
  | succ m ih =>
    cases ls with
    | nil => simp at hlen
    | cons hd tl =>
      have htl : tl.length = m := by simpa using hlen
      have hsub_tl : ∀ i : Fin m, tl[i.val].length = d i.succ := fun i => hsub i.succ
      rcases k with ⟨i, r⟩
      refine Fin.cases (fun r => ?_) (fun i r => ?_) i r
      · have h0 : hd.length = d 0 := hsub 0
        have hr : r.val < hd.length := h0.symm ▸ r.isLt
        have hidx0 : (finSigmaFinEquiv (n := d) ⟨0, r⟩ : ℕ) = r.val := by
          simp [finSigmaFinEquiv_apply]
        have hlt : (finSigmaFinEquiv ⟨0, r⟩ : ℕ) < (hd :: tl).flatten.length := by
          rw [hidx0, List.flatten_cons, List.length_append]
          omega
        refine ⟨hlt, hr, ?_⟩
        simp only [hidx0, List.flatten_cons, Fin.val_zero, List.getElem_cons_zero]
        exact List.getElem_append_left hr
      · obtain ⟨hlt₁, hlt₂, heq⟩ := ih tl htl hsub_tl ⟨i, r⟩
        have hsum :
            (finSigmaFinEquiv (n := d) ⟨i.succ, r⟩ : ℕ) =
              hd.length + (finSigmaFinEquiv (n := fun x => d x.succ) ⟨i, r⟩ : ℕ) := by
          have h0 : hd.length = d 0 := hsub 0
          simp only [finSigmaFinEquiv_apply, Fin.val_succ, Fin.sum_univ_succ]
          have heq_sum :
              ∑ x : Fin i.val, d (Fin.castLE i.succ.isLt.le x.succ) =
                ∑ x : Fin i.val, d (Fin.castLE i.isLt.le x).succ :=
            Finset.sum_congr rfl fun x _ => congrArg d (Fin.ext rfl)
          have hfst : Fin.castLE i.succ.isLt.le ⟨0, Nat.succ_pos _⟩ = (0 : Fin (m + 1)) :=
            Fin.ext rfl
          rw [show (0 : Fin (i.val + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl, hfst, heq_sum, ← h0,
            add_assoc]
        have hle : hd.length ≤ (finSigmaFinEquiv (n := d) ⟨i.succ, r⟩ : ℕ) := by omega
        have hlt' : (finSigmaFinEquiv ⟨i.succ, r⟩ : ℕ) < (hd :: tl).flatten.length := by
          rw [hsum, List.flatten_cons, List.length_append]
          omega
        refine ⟨hlt', hlt₂, ?_⟩
        simp only [List.flatten_cons, Fin.val_succ, List.getElem_cons_succ]
        rw [List.getElem_append_right hle]
        have h_idx : (finSigmaFinEquiv (n := d) ⟨i.succ, r⟩ : ℕ) - hd.length =
            (finSigmaFinEquiv (n := fun x => d x.succ) ⟨i, r⟩ : ℕ) := by omega
        rw [← List.getD_eq_getElem _ tl[i.val][r.val] (by omega), h_idx,
          List.getD_eq_getElem _ _ hlt₁]
        exact heq

private theorem stackWord_spec {α : Type} {F : Type*} [Field F] {N : ℕ}
    (ops : FieldOps α) (toField : α → F) (h0 : toField ops.zero = 0)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    (w.stackWord ops coal).length = ∑ i : Fin N, P.rowDim i ∧
      ∀ (i : Fin N) (r : Fin (P.rowDim i)) (c : Fin (P.tailDim + 1)),
        toField (((w.stackWord ops coal).getD (finSigmaFinEquiv ⟨i, r⟩ : ℕ) []).getD c.val
          ops.zero) = P.stack s (finSigmaFinEquiv ⟨i, r⟩) c := by
  let blocks := w.partyRows.zipIdx.map fun pm =>
    if decide (pm.2 ∈ coal) then pm.1 else pm.1.map fun _ => List.replicate (w.tailDim + 1) ops.zero
  have hblocks_len : blocks.length = N := by simp [blocks, hw.partyRows_length]
  have hblocks_row (i : Fin N) : blocks[i.val].length = P.rowDim i := by
    have hi : i.val < w.partyRows.length := hw.partyRows_length.symm ▸ i.isLt
    have hrow := hw.rowDim_eq i
    rw [List.getD_eq_getElem _ _ hi] at hrow
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    split_ifs <;> simp [hrow]
  have hlen : (w.stackWord ops coal).length = ∑ i : Fin N, P.rowDim i := by
    change blocks.flatten.length = ∑ i : Fin N, P.rowDim i
    rw [List.length_flatten, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hblocks_len]) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_ofFn]
      exact hblocks_row ⟨i, by simpa [hblocks_len] using hi⟩
  refine ⟨hlen, fun i r c => ?_⟩
  obtain ⟨hlt₁, hlt₂, heq⟩ :=
    getElem_flatten_of_finSigmaFinEquiv blocks hblocks_len hblocks_row ⟨i, r⟩
  change toField ((blocks.flatten.getD (finSigmaFinEquiv ⟨i, r⟩ : ℕ) []).getD c.val ops.zero) = _
  rw [List.getD_eq_getElem _ [] hlt₁, heq, ← List.getD_eq_getElem _ [] hlt₂, P.stack_apply]
  have hi : i.val < w.partyRows.length := hw.partyRows_length.symm ▸ i.isLt
  have hbi_base : blocks[i.val] =
      if decide (i.val ∈ coal) then w.partyRows[i.val]
      else w.partyRows[i.val].map fun _ => List.replicate (w.tailDim + 1) ops.zero := by
    simp [blocks]
  by_cases his : i ∈ s
  · have hmem : decide (i.val ∈ coal) = true := decide_eq_true ((hcoal i).2 his)
    have hbi : blocks[i.val] = w.partyRows[i.val] := by simpa [hmem] using hbi_base
    rw [hbi, ite_eq_left his]
    have hmat := hw.entry_eq i r c
    rw [← List.getD_eq_getElem _ [] hi]
    exact hmat
  · have hmem : decide (i.val ∈ coal) = false := decide_eq_false (mt (hcoal i).1 his)
    have hbi : blocks[i.val] =
        w.partyRows[i.val].map fun _ => List.replicate (w.tailDim + 1) ops.zero := by
      simpa [hmem] using hbi_base
    have hrow := hw.rowDim_eq i
    rw [List.getD_eq_getElem _ _ hi] at hrow
    have hr' : r.val < w.partyRows[i.val].length := hrow.symm ▸ r.isLt
    rw [hbi, List.getD_eq_getElem (n := r.val) _ _ (by simp [hr']), List.getElem_map,
      ite_eq_right his]
    have hc : c.val < w.tailDim + 1 := hw.tailDim_eq.symm ▸ c.isLt
    rw [List.getD_eq_getElem (n := c.val) _ _ (by simp; omega), List.getElem_replicate, h0]
    rfl

private theorem foldl_add_eq_sum (xs : List ℕ) (init : ℕ) :
    xs.foldl (· + ·) init = init + xs.sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem sum_take_ofFn_eq {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    ((List.ofFn f).take i.val).sum = ∑ j : Fin i.val, f (Fin.castLE i.isLt.le j) := by
  have htake : (List.ofFn f).take i.val =
      List.ofFn fun j : Fin i.val => f (Fin.castLE i.isLt.le j) := by
    refine List.ext_getElem (by simp [i.isLt.le]) fun k hk _ => ?_
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left i.isLt.le] at hk
    simp [List.getElem_take, List.getElem_ofFn]
  rw [htake, List.sum_ofFn]

private theorem vecMulSolve_reindex {F : Type*} [Field F] [DecidableEq F] {r₁ r₂ n₁ n₂ : ℕ}
    (hr : r₁ = r₂) (hn : n₁ = n₂) (M₁ : Matrix (Fin r₁) (Fin n₁) F)
    (M₂ : Matrix (Fin r₂) (Fin n₂) F) (b₁ : Fin n₁ → F) (b₂ : Fin n₂ → F)
    (hM : ∀ (i : Fin r₁) (c : Fin n₁), M₁ i c = M₂ (i.cast hr) (c.cast hn))
    (hb : ∀ c : Fin n₁, b₁ c = b₂ (c.cast hn)) (k : Fin r₁) :
    LinearAlgebra.vecMulSolve M₁ b₁ k = LinearAlgebra.vecMulSolve M₂ b₂ (k.cast hr) := by
  subst hr
  subst hn
  have hMeq : M₁ = M₂ := funext fun i => funext fun c => hM i c
  have hbeq : b₁ = b₂ := funext hb
  subst hMeq
  subst hbeq
  rfl

private theorem kernelVecAt_reindex_cols {F : Type*} [Field F] [DecidableEq F] {r₁ r₂ n₁ n₂ : ℕ}
    (hr : r₁ = r₂) (hn : n₁ = n₂) (A₁ : Matrix (Fin r₁) (Fin n₁) F)
    (A₂ : Matrix (Fin r₂) (Fin n₂) F) (j₁ : Fin n₁) (j₂ : Fin n₂) (hj : j₁.cast hn = j₂)
    (hA : ∀ (i : Fin r₁) (c : Fin n₁), A₁ i c = A₂ (i.cast hr) (c.cast hn)) (c : Fin n₁) :
    LinearAlgebra.kernelVecAt A₁ j₁ c = LinearAlgebra.kernelVecAt A₂ j₂ (c.cast hn) := by
  subst hr
  subst hn
  subst hj
  have hAeq : A₁ = A₂ := funext fun i => funext fun j => hA i j
  subst hAeq
  rfl

/-- Exact prefix-sum formula on tabulated functions `List.ofFn d`. -/
theorem prefixSums_ofFn {N : ℕ} (d : Fin N → ℕ) :
    prefixSums (List.ofFn d) =
      List.ofFn fun i : Fin N => ∑ j : Fin i.val, d (Fin.castLE i.isLt.le j) := by
  refine List.ext_getElem (by simp [prefixSums]) fun i hi _ => ?_
  have hi' : i < N := by simpa [prefixSums] using hi
  simp only [prefixSums, List.getElem_map, List.getElem_range, List.length_ofFn,
    List.getElem_ofFn, foldl_add_eq_sum, zero_add]
  exact sum_take_ofFn_eq d ⟨i, hi'⟩

private theorem splitByLengths_spec {β : Type} {N : ℕ} (sol : List β) (d : Fin N → ℕ)
    (hsol : sol.length = ∑ i : Fin N, d i) (dflt : β) :
    (splitByLengths sol (List.ofFn d)).length = N ∧
      ∀ (p : Fin N), ((splitByLengths sol (List.ofFn d)).getD p.val []).length = d p ∧
        ∀ (r : Fin (d p)), ∃ (hlt : (finSigmaFinEquiv ⟨p, r⟩ : ℕ) < sol.length),
          ((splitByLengths sol (List.ofFn d)).getD p.val []).getD r.val dflt =
            sol[(finSigmaFinEquiv ⟨p, r⟩ : ℕ)] := by
  let lens := List.ofFn d
  have hpref := prefixSums_ofFn d
  have hlen : (splitByLengths sol lens).length = N := by
    simp [splitByLengths, hpref, lens]
  refine ⟨hlen, fun p => ?_⟩
  have hlt_take : ((List.ofFn d).take p.val).sum + d p ≤ (List.ofFn d).sum := by
    rw [← List.sum_take_add_sum_drop (List.ofFn d) p.val]
    have hdrop : d p ≤ ((List.ofFn d).drop p.val).sum := by
      rw [List.drop_eq_getElem_cons (by simp [p.isLt]), List.sum_cons, List.getElem_ofFn]
      exact Nat.le_add_right _ _
    omega
  rw [List.sum_ofFn, sum_take_ofFn_eq] at hlt_take
  have hp_lt : p.val < (splitByLengths sol lens).length := hlen.symm ▸ p.isLt
  have hget_p : (splitByLengths sol lens).getD p.val [] =
      (sol.drop (∑ j : Fin p.val, d (Fin.castLE p.isLt.le j))).take (d p) := by
    rw [List.getD_eq_getElem _ _ hp_lt]
    simp only [splitByLengths, hpref, lens, List.getElem_map, List.getElem_zip,
      List.getElem_ofFn, Fin.eta]
  have hchunk : ((splitByLengths sol lens).getD p.val []).length = d p := by
    rw [hget_p, List.length_take, List.length_drop, hsol]
    omega
  have hchunk' : ((sol.drop (∑ j : Fin p.val, d (Fin.castLE p.isLt.le j))).take (d p)).length =
      d p := by
    rw [← hget_p]
    exact hchunk
  refine ⟨hchunk, fun r => ?_⟩
  have hidx_lt : (finSigmaFinEquiv ⟨p, r⟩ : ℕ) < sol.length :=
    hsol.symm ▸ (finSigmaFinEquiv ⟨p, r⟩).isLt
  have hr_lt : r.val <
      ((sol.drop (∑ j : Fin p.val, d (Fin.castLE p.isLt.le j))).take (d p)).length :=
    hchunk'.symm ▸ r.isLt
  refine ⟨hidx_lt, ?_⟩
  rw [hget_p, List.getD_eq_getElem _ _ hr_lt, List.getElem_take, List.getElem_drop]
  congr 1
  simp [finSigmaFinEquiv_apply]

private theorem stackWord_matrix_entry {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {N : ℕ} (hzero : toField ops.zero = 0)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (i : Fin (w.stackWord ops coal).length) (c : Fin (w.tailDim + 1)) :
    toField ((w.stackWord ops coal)[i.val].getD c.val ops.zero) =
      P.stack s (i.cast (stackWord_spec ops toField hzero hw coal s hcoal).1)
        (c.cast (congrArg (· + 1) hw.tailDim_eq)) := by
  have hstk := stackWord_spec ops toField hzero hw coal s hcoal
  obtain ⟨⟨p', r'⟩, hi⟩ := finSigmaFinEquiv.surjective (i.cast hstk.1)
  have hii : (i : ℕ) = (finSigmaFinEquiv ⟨p', r'⟩ : ℕ) := by
    simpa only [Fin.val_cast] using congrArg Fin.val hi.symm
  have hstk' := hstk.2 p' r' (c.cast (congrArg (· + 1) hw.tailDim_eq))
  rw [← hii, List.getD_eq_getElem _ _ i.isLt] at hstk'
  simp only [Fin.val_cast] at hstk'
  rw [hstk', hi]

/-- **Correctness of word-level `Lin`** ([BonehShoup2023], Theorem 22.14(a)): over any lawful
`ops`, `w.recombinationWord ops coal` represents `P.recombination s` entrywise. -/
theorem toField_recombinationWord {α : Type} {F : Type*} [Field F] [DecidableEq α] [DecidableEq F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    (w.recombinationWord ops coal).length = N ∧
      (∀ (p : Fin N), ((w.recombinationWord ops coal).getD p.val []).length = P.rowDim p ∧
        ∀ (r : Fin (P.rowDim p)),
          toField (((w.recombinationWord ops coal).getD p.val []).getD r.val ops.zero) =
            P.recombination s p r) := by
  let target := ops.one :: List.replicate w.tailDim ops.zero
  let stk := w.stackWord ops coal
  let sol := ops.vecMulSolveWord (w.tailDim + 1) stk target
  have hstk := stackWord_spec ops toField h.toRing_zero hw coal s hcoal
  have hsol_len : sol.length = ∑ i : Fin N, P.rowDim i := by simpa [sol, stk] using hstk.1
  have hcol : w.tailDim + 1 = P.tailDim + 1 := congrArg (· + 1) hw.tailDim_eq
  have hlens : w.partyRows.map List.length = List.ofFn P.rowDim := by
    refine List.ext_getElem (by simp [hw.partyRows_length]) fun i hi _ => ?_
    have hi' : i < N := by simpa [hw.partyRows_length] using hi
    have hrow := hw.rowDim_eq ⟨i, hi'⟩
    rw [List.getD_eq_getElem _ _ (hw.partyRows_length.symm ▸ hi')] at hrow
    simp [hrow]
  obtain ⟨hlen, hchunk⟩ := splitByLengths_spec sol P.rowDim hsol_len ops.zero
  dsimp only [recombinationWord]
  rw [hlens]
  refine ⟨hlen, fun p => ⟨(hchunk p).1, fun r => ?_⟩⟩
  obtain ⟨hidx_lt, hsol_at⟩ := (hchunk p).2 r
  rw [hsol_at]
  have hsol_get := h.toField_getD_vecMulSolveWord (w.tailDim + 1) stk target
    ⟨(finSigmaFinEquiv ⟨p, r⟩ : ℕ), hstk.1.symm ▸ (finSigmaFinEquiv ⟨p, r⟩).isLt⟩
  rw [List.getD_eq_getElem _ _ hidx_lt] at hsol_get
  rw [hsol_get]
  refine vecMulSolve_reindex hstk.1 hcol
      (Matrix.of fun i : Fin stk.length => fun c : Fin (w.tailDim + 1) =>
        toField (stk[i.val].getD c.val ops.zero))
      (P.stack s)
      (fun c : Fin (w.tailDim + 1) => toField (target.getD c.val ops.zero))
      P.target (fun i c => ?_) (fun c => ?_)
      ⟨(finSigmaFinEquiv ⟨p, r⟩ : ℕ), hstk.1.symm ▸ (finSigmaFinEquiv ⟨p, r⟩).isLt⟩
  · exact stackWord_matrix_entry h.toRing_zero hw coal s hcoal i c
  · refine Fin.cases ?_ (fun c' => ?_) c
    · simp [target, MonotoneSpanProgram.target, h.toRing_one]
    · simp [target, MonotoneSpanProgram.target, Fin.succ_ne_zero, h.toRing_zero]

/-- **Correctness of word-level `nullVector`**: `w.nullVectorWord ops coal` matches
`P.nullVector s` entrywise. -/
theorem toField_nullVectorWord {α : Type} {F : Type*} [Field F] [DecidableEq α] [DecidableEq F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    (w.nullVectorWord ops coal).length = P.tailDim + 1 ∧
      ∀ c : Fin (P.tailDim + 1),
        toField ((w.nullVectorWord ops coal).getD c.val ops.zero) = P.nullVector s c := by
  let stk := w.stackWord ops coal
  have hstk := stackWord_spec ops toField h.toRing_zero hw coal s hcoal
  have hcol : w.tailDim + 1 = P.tailDim + 1 := congrArg (· + 1) hw.tailDim_eq
  refine ⟨by simp [nullVectorWord, hw.tailDim_eq], fun c => ?_⟩
  have hget := h.toField_getD_kernelVecAtWord (w.tailDim + 1) stk 0
    ⟨c.val, hcol.symm ▸ c.isLt⟩
  change toField ((w.nullVectorWord ops coal).getD c.val ops.zero) = _ at hget
  rw [hget]
  refine kernelVecAt_reindex_cols hstk.1 hcol
      (Matrix.of fun i : Fin stk.length => fun c' : Fin (w.tailDim + 1) =>
        toField (stk[i.val].getD c'.val ops.zero))
      (P.stack s) 0 0 rfl (fun i c' => ?_) ⟨c.val, hcol.symm ▸ c.isLt⟩
  exact stackWord_matrix_entry h.toRing_zero hw coal s hcoal i c'

private theorem normalFormWord_row_getD {α : Type} {F : Type*} [DecidableEq α]
    {ops : FieldOps α} {toField : α → F} {N : ℕ} {w : WordMSP α}
    {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P) (coal : List ℕ)
    (p : Fin N) (r : Fin (P.rowDim p)) :
    ((w.normalFormWord ops coal).partyRows.getD p.val []).getD r.val [] =
      ops.dot ((w.partyRows.getD p.val []).getD r.val []) (w.nullVectorWord ops coal) ::
        (List.range w.tailDim).map fun c =>
          ops.norm (((w.partyRows.getD p.val []).getD r.val []).getD (c + 1) ops.zero) := by
  have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
  have hr : r.val < (w.partyRows.getD p.val []).length := (hw.rowDim_eq p).symm ▸ r.isLt
  have hnorm_p := List.getD_eq_getElem (n := p.val) (w.normalFormWord ops coal).partyRows []
    (by simp [normalFormWord, hp])
  simp only [normalFormWord, List.getElem_map] at hnorm_p
  have hr' : r.val < w.partyRows[p.val].length := by
    rw [← List.getD_eq_getElem _ [] hp]
    exact hr
  have hrow_eq : (w.partyRows.getD p.val []).getD r.val [] = w.partyRows[p.val][r.val] := by
    rw [List.getD_eq_getElem (n := p.val) w.partyRows [] hp,
      List.getD_eq_getElem (n := r.val) _ [] hr']
  dsimp only [normalFormWord]
  rw [hnorm_p, List.getD_eq_getElem (n := r.val) _ _ (by simp [hr']),
    List.getElem_map, hrow_eq]

/-- **Correctness of word-level `P_L`** ([BonehShoup2023], Theorem 22.14(b)): over any lawful
`ops`, `w.normalFormWord ops coal` represents `P.normalForm s`. -/
theorem representsMSP_normalFormWord {α : Type} {F : Type*} [Field F]
    [DecidableEq α] [DecidableEq F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    RepresentsMSP ops toField (w.normalFormWord ops coal) (P.normalForm s) := by
  obtain ⟨hvlen, hv⟩ := toField_nullVectorWord h hw coal s hcoal
  refine
    { partyRows_length := by simp [normalFormWord, hw.partyRows_length]
      tailDim_eq := hw.tailDim_eq
      rowDim_eq := fun p => by
        have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
        rw [List.getD_eq_getElem _ _ (by simp [normalFormWord, hp])]
        have hrow := hw.rowDim_eq p
        rw [List.getD_eq_getElem _ _ hp] at hrow
        simp [normalFormWord, hrow, MonotoneSpanProgram.normalForm, MonotoneSpanProgram.mulRight]
      row_length := fun mat hmat row hrow => by
        rcases List.mem_map.1 hmat with ⟨mat₀, _, rfl⟩
        rcases List.mem_map.1 hrow with ⟨row₀, _, rfl⟩
        simp [normalFormWord]
      entry_eq := fun p r c => ?_ }
  change Fin (P.rowDim p) at r
  change Fin (P.tailDim + 1) at c
  have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
  have hr : r.val < (w.partyRows.getD p.val []).length := (hw.rowDim_eq p).symm ▸ r.isLt
  have hrow_len : ((w.partyRows.getD p.val []).getD r.val []).length = P.tailDim + 1 :=
    hw.tailDim_eq ▸ hw.row_length _ (List.getD_eq_getElem _ _ hp ▸ List.getElem_mem hp) _
      (List.getD_eq_getElem _ _ hr ▸ List.getElem_mem hr)
  rw [normalFormWord_row_getD hw coal p r]
  refine Fin.cases ?_ (fun c' => ?_) c
  · simp only [Fin.val_zero, List.getD_cons_zero]
    have hmin : min ((w.partyRows.getD p.val []).getD r.val []).length
        (w.nullVectorWord ops coal).length ≤ P.tailDim + 1 := by omega
    rw [h.toRingLawful.toRing_dot _ _ hmin]
    have hmul :
        (fun c : Fin (P.tailDim + 1) =>
            toField (((w.partyRows.getD p.val []).getD r.val []).getD c.val ops.zero)) ⬝ᵥ
          (fun c : Fin (P.tailDim + 1) =>
            toField ((w.nullVectorWord ops coal).getD c.val ops.zero)) =
          (P.matrix p *ᵥ P.nullVector s) r := by
      rw [Matrix.mulVec]
      refine congrArg₂ dotProduct (funext fun k => hw.entry_eq p r k) (funext hv)
    rw [hmul]
    dsimp only [MonotoneSpanProgram.normalForm]
    exact (MonotoneSpanProgram.mulRight_shearMatrix_matrix_zero P (P.nullVector s) p r).symm
  · have hc' : c'.val < w.tailDim := hw.tailDim_eq.symm ▸ c'.isLt
    simp only [Fin.val_succ, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp [hc']), List.getElem_map, List.getElem_range,
      h.toRing_norm, ← Fin.val_succ c', hw.entry_eq p r c'.succ,
      P.normalForm_matrix_succ s p r c']

/-- Every entry of `w.normalFormWord (FieldOps.zmodBinOps q) coal` is strictly less than `q`. -/
theorem allLt_normalFormWord {q : ℕ} (hq : 0 < q) (w : WordMSP ℕ) (coal : List ℕ) :
    (w.normalFormWord (FieldOps.zmodBinOps q) coal).AllLt q := by
  intro mat hmat row hrow x hx
  rcases List.mem_map.1 hmat with ⟨mat₀, _, rfl⟩
  rcases List.mem_map.1 hrow with ⟨row₀, _, rfl⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact zmodBinOps_dot_lt hq _ _
  · rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
    exact zmodBinOps_norm_lt hq _

/-- Every entry returned by `w.recombinationWord (FieldOps.zmodBinOps q) coal` is `< q`. -/
theorem mem_lt_recombinationWord {q : ℕ} (hq : 0 < q) (w : WordMSP ℕ) (coal : List ℕ)
    {row : List ℕ} (hrow : row ∈ w.recombinationWord (FieldOps.zmodBinOps q) coal)
    {x : ℕ} (hx : x ∈ row) : x < q := by
  dsimp only [recombinationWord, splitByLengths] at hrow
  rcases List.mem_map.1 hrow with ⟨p, _, rfl⟩
  exact FieldOps.mem_vecMulSolveWord_closed (FieldOps.zmodBinOps q) (P := fun v => v < q)
    (fun a b => zmodBinOps_sub_lt hq a b) _ _ _ (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- Every entry returned by `w.nullVectorWord (FieldOps.zmodBinOps q) coal` is `< q`. -/
theorem mem_lt_nullVectorWord {q : ℕ} (hq : 0 < q) (w : WordMSP ℕ) (coal : List ℕ)
    {x : ℕ} (hx : x ∈ w.nullVectorWord (FieldOps.zmodBinOps q) coal) : x < q :=
  FieldOps.mem_kernelVecAtWord_closed (FieldOps.zmodBinOps q) (P := fun v => v < q)
    (zmodBinOps_zero_lt hq) (fun a b => zmodBinOps_mul_lt hq a b) _ _ _ hx

end Semantics

/-! ### Polynomial-time certificates for `stackWord`, `Lin`, `nullVectorWord`, and `P_L` -/

section EliminationPolyTime

open ComputableInPolyTime

private lemma sum_le_length_encList_unary (xs : List ℕ) :
    xs.sum ≤ (encList encUnary xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ (encUnary x).length := by simp [encUnary_apply]
    rw [List.sum_cons]
    enc_len [encList_cons]

/-- Uniform polynomial-time certificate for `WordMSP.prefixSums`. -/
theorem computableInPolyTime_prefixSums {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => prefixSums (xs a)) encIn (encList encUnary) := by
  have hsum : ComputableInPolyTime (fun p : γ × ℕ => ((xs p.1).take p.2).foldl (· + ·) 0)
      (encProd encIn encUnary) encUnary := by
    let B (p : γ × ℕ) := (encList encUnary (xs p.1)).length
    have hB : PolyBounded (fun p : γ × ℕ => (encProd encIn encUnary p).length) B :=
      (hxs.comp (fst encIn encUnary)).polyBounded_length
    have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
      (par := fun _ => ()) (list := fun p : γ × ℕ => (xs p.1).take p.2) (init := fun _ => 0)
      (step := fun _ acc x => acc + x)
      (const ()) (listTakeWithInput (hxs.comp (fst encIn encUnary)) (snd encIn encUnary))
      (const 0) (unary_add.comp (((snd encUnit encUnary).comp (fst _ _)).prod (snd _ _)))
      (fun _ pref acc => acc = pref.sum) (fun _ => rfl)
      (fun _ pref acc x _ hacc => by simp [hacc])
      (size := fun p => B p + 1) (by growth_poly)
      (fun p pref acc hpref hacc => by
        subst hacc
        have h1 : pref.sum ≤ ((xs p.1).take p.2).sum :=
          List.Sublist.sum_le_sum hpref.sublist (fun _ _ => Nat.zero_le _)
        have h2 : ((xs p.1).take p.2).sum ≤ (xs p.1).sum :=
          List.Sublist.sum_le_sum (List.take_sublist _ _) (fun _ _ => Nat.zero_le _)
        have h3 := sum_le_length_encList_unary (xs p.1)
        dsimp only [B]
        simp only [encUnary_apply, List.length_replicate]
        omega)).1
    exact hfold
  unfold prefixSums
  exact mapWithInput (range.comp hxs.length_list') hsum

private theorem computableInPolyTime_stackWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).stackWord (ops (s x)) (coal x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  have _ := h.zero hs
  unfold stackWord
  realize_ppt

/-- Uniform polynomial-time certificate for word-level `Lin` (`WordMSP.recombinationWord`)
over any `FieldOps.IsPolyTime` ([BonehShoup2023], Theorem 22.14(a), p. 981). -/
theorem computableInPolyTime_recombinationWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).recombinationWord (ops (s x)) (coal x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  have hstk := computableInPolyTime_stackWord h hs hw hcoal
  dsimp only [encWordMatrix] at hstk
  have htail : ComputableInPolyTime (fun x => (w x).tailDim) encIn encUnary := by realize_ppt
  have htarget : ComputableInPolyTime
      (fun x => (ops (s x)).one :: List.replicate (w x).tailDim (ops (s x)).zero)
      encIn (encList encα) := by
    have _ := h.one hs
    have _ := h.zero hs
    realize_ppt
  have hsol : ComputableInPolyTime (fun x => (ops (s x)).vecMulSolveWord ((w x).tailDim + 1)
      ((w x).stackWord (ops (s x)) (coal x))
      ((ops (s x)).one :: List.replicate (w x).tailDim (ops (s x)).zero))
      encIn (encList encα) :=
    h.vecMulSolveWord hs (unary_add.comp (htail.prod (const 1))) hstk htarget
  have hlens : ComputableInPolyTime (fun x => (w x).partyRows.map List.length)
      encIn (encList encUnary) := by
    realize_ppt
  have hpref := computableInPolyTime_prefixSums hlens
  unfold recombinationWord splitByLengths
  dsimp only
  realize_ppt

/-- Uniform binary polynomial-time certificate for `Lin` (`WordMSP.recombinationWord`)
over `FieldOps.zmodBinOps`. -/
@[fun_prop]
theorem computableInPolyTime_recombinationWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).recombinationWord (FieldOps.zmodBinOps (q x)) (coal x))
      encIn (encWordMatrix encNat) :=
  computableInPolyTime_recombinationWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal

/-- Uniform polynomial-time certificate for `WordMSP.nullVectorWord` over any
`FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_nullVectorWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).nullVectorWord (ops (s x)) (coal x))
      encIn (encList encα) := by
  have hstk := computableInPolyTime_stackWord h hs hw hcoal
  have htail : ComputableInPolyTime (fun x => (w x).tailDim) encIn encUnary := by realize_ppt
  exact h.kernelVecAtWord hs (unary_add.comp (htail.prod (const 1))) hstk (const 0)

/-- Uniform binary polynomial-time certificate for `WordMSP.nullVectorWord` over
`FieldOps.zmodBinOps`. -/
@[fun_prop]
theorem computableInPolyTime_nullVectorWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).nullVectorWord (FieldOps.zmodBinOps (q x)) (coal x))
      encIn (encList encNat) :=
  computableInPolyTime_nullVectorWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal

/-- Uniform polynomial-time certificate for word-level `P_L` (`WordMSP.normalFormWord`)
over any `FieldOps.IsPolyTime` ([BonehShoup2023], Theorem 22.14(b), p. 981). -/
theorem computableInPolyTime_normalFormWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).normalFormWord (ops (s x)) (coal x))
      encIn (encWordMSP α encα) := by
  have hv := computableInPolyTime_nullVectorWord h hs hw hcoal
  have hfst : ComputableInPolyTime (fun p : (γ × List (List α)) × List α => p.1.1)
      (encProd (encProd encIn (encList (encList encα))) (encList encα)) encIn :=
    (fst encIn (encList (encList encα))).comp (fst _ _)
  have hdot := h.dot (hs.comp hfst) (snd _ _) (hv.comp hfst)
  have hqfst : ComputableInPolyTime
      (fun q : ((γ × List (List α)) × List α) × ℕ => q.1.1.1)
      (encProd (encProd (encProd encIn (encList (encList encα))) (encList encα)) encUnary)
      encIn := hfst.comp (fst _ _)
  have hnorm := h.norm (hs.comp hqfst)
    (listGetD_dyn ((snd _ _).comp (fst _ _)) (unary_add.comp ((snd _ _).prod (const 1)))
      (h.zero (hs.comp hqfst)))
  have hrest := mapWith hnorm id' (range.comp (by
    realize_ppt : ComputableInPolyTime (fun p : (γ × List (List α)) × List α =>
      (w p.1.1).tailDim) _ encUnary))
  have hrow : ComputableInPolyTime
      (fun p : (γ × List (List α)) × List α =>
        (ops (s p.1.1)).dot p.2 ((w p.1.1).nullVectorWord (ops (s p.1.1)) (coal p.1.1)) ::
          (List.range (w p.1.1).tailDim).map fun c =>
            (ops (s p.1.1)).norm (p.2.getD (c + 1) (ops (s p.1.1)).zero))
      (encProd (encProd encIn (encList (encList encα))) (encList encα)) (encList encα) := by
    have _ := hdot
    have _ := hrest
    realize_ppt
  have hmat := mapWith (par := fun p : γ × List (List α) => p) (list := fun p => p.2)
    hrow id' (snd _ _)
  have hrows := mapWith (par := fun x : γ => x) (list := fun x => (w x).partyRows)
    hmat id' (by realize_ppt)
  unfold normalFormWord
  dsimp only
  realize_ppt

/-- Uniform binary polynomial-time certificate for `P_L` (`WordMSP.normalFormWord`)
over `FieldOps.zmodBinOps`. -/
@[fun_prop]
theorem computableInPolyTime_normalFormWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).normalFormWord (FieldOps.zmodBinOps (q x)) (coal x))
      encIn (encWordMSP ℕ encNat) :=
  computableInPolyTime_normalFormWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal

end EliminationPolyTime

end WordMSP

end Cslib.Circuits
