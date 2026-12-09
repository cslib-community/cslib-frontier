/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.CpsdRankAndClosure.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-block pure-integer unitary compiler and norm-equality pinning

This module formalizes Lemma 2, Corollary 2.1, and Lemma 7 for the 3-block unitary compiler used in
both the exponential and doubly-exponential cpsd-rank lower bounds:

* **Forward canonical compiler** (`Template.toBlockMatrix`, `Template.toMatrix`): given `m × m`
  complex unitaries and a scale `s ≥ 0`, instantiates `3m × 3m` Hermitian PSD matrices for diagonal
  projections `P`, Pythagorean `(3,4,5)` unitary gadgets `(G±, H±)`, and Schur-positivity
  multiplication gadgets `Q`, with a uniform Hilbert-Schmidt Gram inner product formula.
* **Reverse extraction over any `RCLike 𝕜`** (`ThreeBlockFrame`, `extract_unitary_gadget`,
  `mul_of_schur_gadget`, `FrameId`): from any real or complex cpsd factorization satisfying the
  gadget identities, extracts a frame dimension `r` (`1 ≤ r`, `3 * r ≤ d`) and unitary (or real
  orthogonal) `r × r` matrices obeying all compiled multiplications and real linear relations.
* **Unitary norm-equality pinning** (`unitary_pin_neg_one`, `unitary_pin_one`): Lemma 7 over any
  `RCLike 𝕜`.

## Main definitions

* `Cslib.LinearAlgebra.CpsdRank.Edge3`, `Cslib.LinearAlgebra.CpsdRank.UnitarySlot`,
  `Cslib.LinearAlgebra.CpsdRank.MacroSlot`, `Cslib.LinearAlgebra.CpsdRank.Template`:
  symbolic template syntax and macro slots for 3-block compiler gadgets.
* `Cslib.LinearAlgebra.CpsdRank.Template.toMatrix`: canonical `3m × 3m` complex Hermitian PSD
  realization.
* `Cslib.LinearAlgebra.CpsdRank.ThreeBlockFrame`, `Cslib.LinearAlgebra.CpsdRank.FrameId`,
  `Cslib.LinearAlgebra.CpsdRank.ExtractedEdge`, `Cslib.LinearAlgebra.CpsdRank.ExtractedMacro`,
  `Cslib.LinearAlgebra.CpsdRank.TemplateRealization`: reverse extraction structures over `RCLike 𝕜`.

## Main results

* `Cslib.LinearAlgebra.CpsdRank.Template.toMatrix_posSemidef`,
  `Cslib.LinearAlgebra.CpsdRank.Template.trace_toMatrix_mul`: PSDness and Gram formula.
* `Cslib.LinearAlgebra.CpsdRank.ThreeBlockFrame.extract_unitary_gadget`,
  `Cslib.LinearAlgebra.CpsdRank.ThreeBlockFrame.mul_of_schur_gadget`: Lemma 2(1)–(2).
* `Cslib.LinearAlgebra.CpsdRank.FrameId.three_mul_le_dim`,
  `Cslib.LinearAlgebra.CpsdRank.FrameId.one_le_dim`: Corollary 2.1 dimension bounds.
* `Cslib.LinearAlgebra.CpsdRank.unitary_pin_neg_one`,
  `Cslib.LinearAlgebra.CpsdRank.unitary_pin_one`: Lemma 7.
-/

public section

namespace Cslib.LinearAlgebra.CpsdRank

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-! ### 1. Symbolic 3-block gadget templates and canonical realization -/

/-- The three directed edges `(0,1)`, `(1,2)`, `(0,2)` on the 3-vertex compiler frame. -/
inductive Edge3 : Type
  | e01
  | e12
  | e02
  deriving DecidableEq

instance : Fintype Edge3 where
  elems := {.e01, .e12, .e02}
  complete := fun e => by cases e <;> simp

/-- The four template slots of a single edge Pythagorean `(3,4,5)` unitary gadget
(`G_+, G_-, H_+, H_-`). -/
inductive UnitarySlot : Type
  | Gp
  | Gm
  | Hp
  | Hm
  deriving DecidableEq

/-- Equivalence `UnitarySlot ≃ Fin 4`. -/
@[expose] def unitarySlotEquiv : UnitarySlot ≃ Fin 4 where
  toFun
    | .Gp => 0
    | .Gm => 1
    | .Hp => 2
    | .Hm => 3
  invFun i :=
    if i = 0 then .Gp else if i = 1 then .Gm else if i = 2 then .Hp else .Hm
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype UnitarySlot := Fintype.ofEquiv (Fin 4) unitarySlotEquiv.symm

/-- The 14 template slots of a Full-Unitary Macro (3 edge gadgets + 2 linking `Q`s). -/
inductive MacroSlot : Type
  | edge (e : Edge3) (s : UnitarySlot)
  | q01
  | q12
  deriving DecidableEq

namespace Edge3

/-- Equivalence `Edge3 ≃ Fin 3`. -/
@[expose] def equivFin3 : Edge3 ≃ Fin 3 where
  toFun
    | .e01 => 0
    | .e12 => 1
    | .e02 => 2
  invFun i := if i = 0 then .e01 else if i = 1 then .e12 else .e02
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Sum over `Edge3` expands as the three edges `e01`, `e12`, `e02`. -/
theorem sum_eq {α : Type*} [AddCommMonoid α] (f : Edge3 → α) :
    ∑ e : Edge3, f e = f .e01 + f .e12 + f .e02 := by
  change ∑ e ∈ ({Edge3.e01, Edge3.e12, Edge3.e02} : Finset Edge3), f e = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, add_assoc]

/-- Source vertex (`a < b`) of an edge in `Edge3`. -/
@[expose] def src : Edge3 → Fin 3
  | .e01 => 0
  | .e12 => 1
  | .e02 => 0

/-- Target vertex (`a < b`) of an edge in `Edge3`. -/
@[expose] def dst : Edge3 → Fin 3
  | .e01 => 1
  | .e12 => 2
  | .e02 => 2

/-- The third vertex not incident to an edge in `Edge3`. -/
@[expose] def other : Edge3 → Fin 3
  | .e01 => 2
  | .e12 => 0
  | .e02 => 1

theorem src_ne_dst (e : Edge3) : e.src ≠ e.dst := by cases e <;> decide
theorem src_ne_other (e : Edge3) : e.src ≠ e.other := by cases e <;> decide
theorem dst_ne_other (e : Edge3) : e.dst ≠ e.other := by cases e <;> decide

end Edge3

/-- Equivalence `MacroSlot ≃ Fin 14`. -/
@[expose] def macroSlotEquiv : MacroSlot ≃ Fin 14 :=
  let e1 : MacroSlot ≃ (Edge3 × UnitarySlot) ⊕ Bool :=
    { toFun := fun
        | .edge e s => Sum.inl (e, s)
        | .q01 => Sum.inr true
        | .q12 => Sum.inr false
      invFun := fun
        | Sum.inl (e, s) => .edge e s
        | Sum.inr true => .q01
        | Sum.inr false => .q12
      left_inv := fun ms => by cases ms <;> rfl
      right_inv := fun
        | Sum.inl (_, _) => rfl
        | Sum.inr true => rfl
        | Sum.inr false => rfl }
  let eBool : Bool ≃ Fin 2 :=
    { toFun := fun | false => 0 | true => 1
      invFun := fun i => i ≠ 0
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  e1.trans
    ((Equiv.sumCongr ((Equiv.prodCongr Edge3.equivFin3 unitarySlotEquiv).trans finProdFinEquiv)
      eBool).trans finSumFinEquiv)

instance : Fintype MacroSlot := Fintype.ofEquiv (Fin 14) macroSlotEquiv.symm

/-- Sign value in `ℝ` corresponding to `Bool` (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def signValR (b : Bool) : ℝ := if b then 1 else -1

/-- Sign value in `ℂ` corresponding to `Bool` (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def signValC (b : Bool) : ℂ := (signValR b : ℂ)

theorem signValR_sq (b : Bool) : signValR b * signValR b = 1 := by
  cases b <;> norm_num [signValR]

theorem signValC_sq (b : Bool) : signValC b * signValC b = 1 := by
  cases b <;> norm_num [signValC, signValR]

theorem star_signValC (b : Bool) : star (signValC b) = signValC b := by
  cases b <;> simp [signValC, signValR]

/-- A symbolic 3-block compiler template over an abstract unitary label set `Label`. -/
inductive Template (Label : Type*) : Type _
  | P (a : Fin 3)
  | G (e : Edge3) (pos : Bool) (u : Label)
  | H (e : Edge3) (pos : Bool) (u : Label)
  | Q (u01 u12 u02 : Label) (s01 s12 s02 : Bool)
  deriving DecidableEq

/-- Map a unitary slot to its 3-block template on edge `e` and label `u`. -/
@[expose] def slotTemplate {Label : Type*} (e : Edge3) (u : Label) :
    UnitarySlot → Template Label
  | .Gp => .G e true u
  | .Gm => .G e false u
  | .Hp => .H e true u
  | .Hm => .H e false u

/-- Map a Full-Unitary Macro slot to its 3-block template for label `u` with identity `idL`. -/
@[expose] def macroTemplate {Label : Type*} (idL u : Label) : MacroSlot → Template Label
  | .edge e s => slotTemplate e u s
  | .q01 => .Q u idL u true true true
  | .q12 => .Q idL u u true true true

/-- Explicit `3 × 3` block-Hermitian matrix on `Fin 3 × Fin m` with diagonal blocks `d_a • I_m`
and upper-triangular off-diagonal blocks `X01, X12, X02`. -/
@[expose] def mkBlock3 {m : ℕ} (d0 d1 d2 : ℂ) (X01 X12 X02 : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ :=
  Matrix.of fun (a, i) (b, j) =>
    if a = 0 then
      if b = 0 then d0 * (1 : Matrix (Fin m) (Fin m) ℂ) i j
      else if b = 1 then X01 i j
      else X02 i j
    else if a = 1 then
      if b = 0 then X01ᴴ i j
      else if b = 1 then d1 * (1 : Matrix (Fin m) (Fin m) ℂ) i j
      else X12 i j
    else
      if b = 0 then X02ᴴ i j
      else if b = 1 then X12ᴴ i j
      else d2 * (1 : Matrix (Fin m) (Fin m) ℂ) i j

private theorem mkBlock3_add {m : ℕ} (d0 d1 d2 d0' d1' d2' : ℂ)
    (X01 X12 X02 X01' X12' X02' : Matrix (Fin m) (Fin m) ℂ) :
    mkBlock3 d0 d1 d2 X01 X12 X02 + mkBlock3 d0' d1' d2' X01' X12' X02' =
      mkBlock3 (d0 + d0') (d1 + d1') (d2 + d2') (X01 + X01') (X12 + X12') (X02 + X02') := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [mkBlock3, add_mul]

private theorem mkBlock3_sub {m : ℕ} (d0 d1 d2 d0' d1' d2' : ℂ)
    (X01 X12 X02 X01' X12' X02' : Matrix (Fin m) (Fin m) ℂ) :
    mkBlock3 d0 d1 d2 X01 X12 X02 - mkBlock3 d0' d1' d2' X01' X12' X02' =
      mkBlock3 (d0 - d0') (d1 - d1') (d2 - d2') (X01 - X01') (X12 - X12') (X02 - X02') := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [mkBlock3, sub_mul]

private theorem mkBlock3_smul_real {m : ℕ} (c : ℝ) (d0 d1 d2 : ℂ)
    (X01 X12 X02 : Matrix (Fin m) (Fin m) ℂ) :
    (c : ℂ) • mkBlock3 d0 d1 d2 X01 X12 X02 =
      mkBlock3 ((c : ℂ) * d0) ((c : ℂ) * d1) ((c : ℂ) * d2)
        ((c : ℂ) • X01) ((c : ℂ) • X12) ((c : ℂ) • X02) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [mkBlock3, Complex.conj_ofReal, mul_assoc]

private theorem mkBlock3_zero {m : ℕ} :
    mkBlock3 (m := m) 0 0 0 0 0 0 = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [mkBlock3]

private theorem posSemidef_of_factor {α β : Type*} [Finite α] [Fintype β] {s : ℝ} (hs : 0 ≤ s)
    (C : Matrix α β ℂ) : ((s : ℂ) • (C * Cᴴ)).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  have h1 : (C * Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hs' : (0 : ℂ) ≤ (s : ℂ) := Complex.nonneg_iff.mpr ⟨hs, rfl⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1 ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      h1.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hs' (h1.2 x)

private theorem mkBlock3_posSemidef_of_rows {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {d0 d1 d2 : ℂ} {X01 X12 X02 V0 V1 V2 : Matrix (Fin m) (Fin m) ℂ}
    (h00 : V0 * V0ᴴ = d0 • (1 : Matrix (Fin m) (Fin m) ℂ))
    (h11 : V1 * V1ᴴ = d1 • (1 : Matrix (Fin m) (Fin m) ℂ))
    (h22 : V2 * V2ᴴ = d2 • (1 : Matrix (Fin m) (Fin m) ℂ))
    (h01 : V0 * V1ᴴ = X01) (h12 : V1 * V2ᴴ = X12) (h02 : V0 * V2ᴴ = X02) :
    (mkBlock3 ((s : ℂ) * d0) ((s : ℂ) * d1) ((s : ℂ) * d2)
      ((s : ℂ) • X01) ((s : ℂ) • X12) ((s : ℂ) • X02)).PosSemidef := by
  let C : Matrix (Fin 3 × Fin m) (Fin m) ℂ :=
    Matrix.of fun (a, i) j => if a = 0 then V0 i j else if a = 1 then V1 i j else V2 i j
  have h10 : V1 * V0ᴴ = X01ᴴ := by
    rw [← h01, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h21 : V2 * V1ᴴ = X12ᴴ := by
    rw [← h12, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h20 : V2 * V0ᴴ = X02ᴴ := by
    rw [← h02, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEq : mkBlock3 ((s : ℂ) * d0) ((s : ℂ) * d1) ((s : ℂ) * d2)
      ((s : ℂ) • X01) ((s : ℂ) • X12) ((s : ℂ) • X02) = (s : ℂ) • (C * Cᴴ) := by
    have hmul (A B : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
        ∑ x : Fin m, A i x * star (B j x) = (A * Bᴴ) i j := by
      rw [Matrix.mul_apply]; rfl
    have hFin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    ext ⟨a, i⟩ ⟨b, j⟩
    rcases hFin3 a with rfl | rfl | rfl <;> rcases hFin3 b with rfl | rfl | rfl
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte]
      rw [hmul V0 V0, h00, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
      rw [hmul V0 V1, h01]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [hmul V0 V2, h02]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
      rw [hmul V1 V0, h10, Matrix.conjTranspose_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
      rw [hmul V1 V1, h11, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      rw [hmul V1 V2, h12]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [hmul V2 V0, h20, Matrix.conjTranspose_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        show (1 : Fin 3) ≠ 0 by decide]
      rw [hmul V2 V1, h21, Matrix.conjTranspose_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal]
    · simp only [mkBlock3, C, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [hmul V2 V2, h22, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hEq]
  exact posSemidef_of_factor hs C

namespace Template

variable {Label : Type*}

/-- Diagonal block coefficient `d_a ∈ {0, 1, 4}` for block `a ∈ Fin 3`. -/
@[expose] def diagCoeff : Template Label → Fin 3 → ℝ
  | .P a, x => if x = a then 1 else 0
  | .G e _ _, x => if x = e.src ∨ x = e.dst then 1 else 0
  | .H e true _, x => if x = e.src then 4 else if x = e.dst then 1 else 0
  | .H e false _, x => if x = e.src then 1 else if x = e.dst then 4 else 0
  | .Q _ _ _ _ _ _, _ => 1

/-- Off-diagonal scalar coefficient on edge `e` (always in `{-2, -1, 0, 1, 2}`). -/
@[expose] def edgeCoeff : Template Label → Edge3 → ℝ
  | .P _, _ => 0
  | .G e pos _, e' => if e' = e then signValR pos else 0
  | .H e pos _, e' => if e' = e then 2 * signValR pos else 0
  | .Q _ _ _ s01 _ _, .e01 => signValR s01
  | .Q _ _ _ _ s12 _, .e12 => signValR s12
  | .Q _ _ _ _ _ s02, .e02 => signValR s02

/-- Optional label carried on edge `e` by a template (`none` if the edge block is zero). -/
@[expose] def edgeLabel : Template Label → Edge3 → Option Label
  | .P _, _ => none
  | .G e _ u, e' => if e' = e then some u else none
  | .H e _ u, e' => if e' = e then some u else none
  | .Q u01 _ _ _ _ _, .e01 => some u01
  | .Q _ u12 _ _ _ _, .e12 => some u12
  | .Q _ _ u02 _ _ _, .e02 => some u02

/-- Off-diagonal unitary matrix block on edge `e` (including scalar coefficient). -/
@[expose] def offBlock {m : ℕ} (eval : Label → Matrix (Fin m) (Fin m) ℂ) :
    Template Label → Edge3 → Matrix (Fin m) (Fin m) ℂ
  | .P _, _ => 0
  | .G e pos u, e' => if e' = e then (signValC pos) • eval u else 0
  | .H e pos u, e' => if e' = e then (2 * signValC pos) • eval u else 0
  | .Q u01 _ _ s01 _ _, .e01 => (signValC s01) • eval u01
  | .Q _ u12 _ _ s12 _, .e12 => (signValC s12) • eval u12
  | .Q _ _ u02 _ _ s02, .e02 => (signValC s02) • eval u02

/-- Express `offBlock` via `edgeLabel` and `edgeCoeff`. -/
theorem offBlock_eq_smul {m : ℕ} (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (t : Template Label) (e : Edge3) :
    t.offBlock eval e = match t.edgeLabel e with
      | none => 0
      | some u => (t.edgeCoeff e : ℂ) • eval u := by
  cases t with
  | P _ => cases e <;> simp [offBlock, edgeLabel]
  | G e1 pos u =>
    cases e1 <;> cases e <;> simp [offBlock, edgeLabel, edgeCoeff, signValC]
  | H e1 pos u =>
    cases e1 <;> cases e <;> simp [offBlock, edgeLabel, edgeCoeff, signValC]
  | Q _ _ _ _ _ _ =>
    cases e <;> simp [offBlock, edgeLabel, edgeCoeff, signValC]

/-- Canonical `3 × 3` block matrix on `Fin 3 × Fin m` associated to a template at scale `s`. -/
def toBlockMatrix {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (t : Template Label) : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ :=
  mkBlock3 ((s : ℂ) * (diagCoeff t 0 : ℂ)) ((s : ℂ) * (diagCoeff t 1 : ℂ))
    ((s : ℂ) * (diagCoeff t 2 : ℂ))
    ((s : ℂ) • offBlock eval t .e01) ((s : ℂ) • offBlock eval t .e12)
    ((s : ℂ) • offBlock eval t .e02)

/-- Canonical `3m × 3m` matrix indexed by `Fin (3 * m)`. -/
def toMatrix {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (t : Template Label) : Matrix (Fin (3 * m)) (Fin (3 * m)) ℂ :=
  (toBlockMatrix s eval t).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Validity predicate for a template under `eval`: for `Q`, the compiled unitary product holds. -/
@[expose] def Valid {m : ℕ} (eval : Label → Matrix (Fin m) (Fin m) ℂ) : Template Label → Prop
  | .P _ => True
  | .G _ _ _ => True
  | .H _ _ _ => True
  | .Q u01 u12 u02 s01 s12 s02 =>
      (signValC s01 • eval u01) * (signValC s12 • eval u12) = signValC s02 • eval u02

private theorem mkBlock3_posSemidef_edge {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (e : Edge3)
    {d0 d1 d2 dS dT : ℂ} {X01 X12 X02 X VS VT : Matrix (Fin m) (Fin m) ℂ}
    (hS : VS * VSᴴ = dS • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hT : VT * VTᴴ = dT • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hST : VS * VTᴴ = X)
    (hd : (e = .e01 → d0 = dS ∧ d1 = dT ∧ d2 = 0 ∧ X01 = X ∧ X12 = 0 ∧ X02 = 0) ∧
      (e = .e12 → d0 = 0 ∧ d1 = dS ∧ d2 = dT ∧ X01 = 0 ∧ X12 = X ∧ X02 = 0) ∧
      (e = .e02 → d0 = dS ∧ d1 = 0 ∧ d2 = dT ∧ X01 = 0 ∧ X12 = 0 ∧ X02 = X)) :
    (mkBlock3 ((s : ℂ) * d0) ((s : ℂ) * d1) ((s : ℂ) * d2)
      ((s : ℂ) • X01) ((s : ℂ) • X12) ((s : ℂ) • X02)).PosSemidef := by
  cases e
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd.1 rfl
    exact mkBlock3_posSemidef_of_rows hs (V0 := VS) (V1 := VT) (V2 := 0)
      hS hT (by simp) hST (by simp) (by simp)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd.2.1 rfl
    exact mkBlock3_posSemidef_of_rows hs (V0 := 0) (V1 := VS) (V2 := VT)
      (by simp) hS hT (by simp) hST (by simp)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd.2.2 rfl
    exact mkBlock3_posSemidef_of_rows hs (V0 := VS) (V1 := 0) (V2 := VT)
      hS (by simp) hT (by simp) (by simp) hST

/-- Lemma 2(4): Every valid template realizes a Hermitian PSD matrix in `H_{3m}^+`. -/
theorem toBlockMatrix_posSemidef {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {eval : Label → Matrix (Fin m) (Fin m) ℂ}
    (hUnit : ∀ u, (eval u)ᴴ * eval u = 1 ∧ eval u * (eval u)ᴴ = 1)
    {t : Template Label} (ht : t.Valid eval) :
    (toBlockMatrix s eval t).PosSemidef := by
  dsimp only [toBlockMatrix]
  cases t with
  | P a =>
    fin_cases a
    · exact mkBlock3_posSemidef_of_rows hs (V0 := 1) (V1 := 0) (V2 := 0)
        (by simp [diagCoeff]) (by simp [diagCoeff]) (by simp [diagCoeff])
        (by simp [offBlock]) (by simp [offBlock]) (by simp [offBlock])
    · exact mkBlock3_posSemidef_of_rows hs (V0 := 0) (V1 := 1) (V2 := 0)
        (by simp [diagCoeff]) (by simp [diagCoeff]) (by simp [diagCoeff])
        (by simp [offBlock]) (by simp [offBlock]) (by simp [offBlock])
    · exact mkBlock3_posSemidef_of_rows hs (V0 := 0) (V1 := 0) (V2 := 1)
        (by simp [diagCoeff]) (by simp [diagCoeff]) (by simp [diagCoeff])
        (by simp [offBlock]) (by simp [offBlock]) (by simp [offBlock])
  | G e pos u =>
    let U := signValC pos • eval u
    have hUU1 : Uᴴ * U = 1 := by
      simp only [U, Matrix.conjTranspose_smul, star_signValC, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, signValC_sq, one_smul, (hUnit u).1]
    exact mkBlock3_posSemidef_edge hs e (VS := 1) (VT := Uᴴ) (dS := 1) (dT := 1) (X := U)
      (by simp) (by simpa only [Matrix.conjTranspose_conjTranspose, one_smul] using hUU1)
      (by simp)
      ⟨fun h => by subst h; simp [diagCoeff, offBlock, Edge3.src, Edge3.dst, U],
       fun h => by subst h; simp [diagCoeff, offBlock, Edge3.src, Edge3.dst, U],
       fun h => by subst h; simp [diagCoeff, offBlock, Edge3.src, Edge3.dst, U]⟩
  | H e pos u =>
    let U := eval u
    let α : ℂ := if pos then 2 else 1
    let β : ℂ := if pos then 1 else -2
    have hαs : star α = α := by cases pos <;> simp [α]
    have hβs : star β = β := by cases pos <;> simp [β]
    have hα2 : α * α = ((if pos then (4 : ℝ) else 1 : ℝ) : ℂ) := by cases pos <;> norm_num [α]
    have hβ2 : β * β = ((if pos then (1 : ℝ) else 4 : ℝ) : ℂ) := by cases pos <;> norm_num [β]
    have hβα : β * α = 2 * signValC pos := by cases pos <;> norm_num [α, β, signValC, signValR]
    have hV1 : (α • (1 : Matrix (Fin m) (Fin m) ℂ)) * (α • 1)ᴴ = (α * α) • 1 := by
      simp only [Matrix.conjTranspose_smul, hαs, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have hV2 : (β • Uᴴ) * (β • Uᴴ)ᴴ = (β * β) • 1 := by
      simp only [Matrix.conjTranspose_smul, hβs, Matrix.conjTranspose_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, U, (hUnit u).1]
    have hV12 : (α • (1 : Matrix (Fin m) (Fin m) ℂ)) * (β • Uᴴ)ᴴ = (2 * signValC pos) • U := by
      simp only [Matrix.conjTranspose_smul, hβs, Matrix.conjTranspose_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hβα]
    exact mkBlock3_posSemidef_edge hs e (VS := α • 1) (VT := β • Uᴴ) (dS := α * α) (dT := β * β)
      (X := (2 * signValC pos) • U) hV1 hV2 hV12
      ⟨fun h => by
         subst h; cases pos <;> simp [diagCoeff, offBlock, Edge3.src, Edge3.dst, U, hα2, hβ2],
       fun h => by
         subst h; cases pos <;> simp [diagCoeff, offBlock, Edge3.src, Edge3.dst, U, hα2, hβ2],
       fun h => by
         subst h; cases pos <;> simp [diagCoeff, offBlock, Edge3.src, Edge3.dst, U, hα2, hβ2]⟩
  | Q u01 u12 u02 s01 s12 s02 =>
    let U01 := signValC s01 • eval u01
    let U12 := signValC s12 • eval u12
    let U02 := signValC s02 • eval u02
    have hU01_1 : U01ᴴ * U01 = 1 := by
      simp only [U01, Matrix.conjTranspose_smul, star_signValC, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, signValC_sq, one_smul, (hUnit u01).1]
    have hU02_1 : U02ᴴ * U02 = 1 := by
      simp only [U02, Matrix.conjTranspose_smul, star_signValC, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, signValC_sq, one_smul, (hUnit u02).1]
    have hprod : U01 * U12 = U02 := ht
    have h12_eq : U01ᴴ * U02 = U12 := by
      rw [← hprod, ← Matrix.mul_assoc, hU01_1, Matrix.one_mul]
    exact mkBlock3_posSemidef_of_rows hs (V0 := 1) (V1 := U01ᴴ) (V2 := U02ᴴ)
      (by simp [diagCoeff])
      (by simpa [diagCoeff, Matrix.conjTranspose_conjTranspose] using hU01_1)
      (by simpa [diagCoeff, Matrix.conjTranspose_conjTranspose] using hU02_1)
      (by simp [offBlock, U01, Matrix.conjTranspose_conjTranspose])
      (by simpa [offBlock, U12, Matrix.conjTranspose_conjTranspose] using h12_eq)
      (by simp [offBlock, U02, Matrix.conjTranspose_conjTranspose])

theorem toMatrix_posSemidef {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {eval : Label → Matrix (Fin m) (Fin m) ℂ}
    (hUnit : ∀ u, (eval u)ᴴ * eval u = 1 ∧ eval u * (eval u)ᴴ = 1)
    {t : Template Label} (ht : t.Valid eval) :
    (toMatrix s eval t).PosSemidef :=
  (toBlockMatrix_posSemidef hs hUnit ht).submatrix _

private theorem trace_mul_conjTranspose_add_conjTranspose_mul {m : ℕ}
    (X Y : Matrix (Fin m) (Fin m) ℂ) :
    (X * Yᴴ).trace + (Xᴴ * Y).trace = ((2 * (X * Yᴴ).trace.re : ℝ) : ℂ) := by
  have hconj : (Xᴴ * Y).trace = star (X * Yᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  rw [hconj, Complex.star_def, Complex.add_conj]

/-- Master Gram trace formula for any two 3-block compiler templates. -/
theorem trace_toBlockMatrix_mul {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (t₁ t₂ : Template Label) :
    (toBlockMatrix s eval t₁ * toBlockMatrix s eval t₂).trace =
      ((s ^ 2 * (m : ℝ) * (∑ a : Fin 3, diagCoeff t₁ a * diagCoeff t₂ a) +
        2 * s ^ 2 * ∑ e : Edge3,
          ((offBlock eval t₁ e * (offBlock eval t₂ e)ᴴ).trace).re : ℝ) : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum3 : (∑ x : Fin 3, ∑ i : Fin m, ∑ y : Fin 3, ∑ j : Fin m,
      toBlockMatrix s eval t₁ (x, i) (y, j) * toBlockMatrix s eval t₂ (y, j) (x, i)) =
      ∑ x : Fin 3, ∑ y : Fin 3, ∑ i : Fin m, ∑ j : Fin m,
        toBlockMatrix s eval t₁ (x, i) (y, j) * toBlockMatrix s eval t₂ (y, j) (x, i) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsum3]
  have hdiag (a : Fin 3) :
      (∑ i : Fin m, ∑ j : Fin m,
        ((s : ℂ) * (diagCoeff t₁ a : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) i j) *
        ((s : ℂ) * (diagCoeff t₂ a : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) j i)) =
      ((s ^ 2 * (m : ℝ) * (diagCoeff t₁ a * diagCoeff t₂ a) : ℝ) : ℂ) := by
    have h1 : ∀ i : Fin m, (∑ j : Fin m,
        ((s : ℂ) * (diagCoeff t₁ a : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) i j) *
        ((s : ℂ) * (diagCoeff t₂ a : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) j i)) =
        ((s ^ 2 * (diagCoeff t₁ a * diagCoeff t₂ a) : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, mul_one]; push_cast; ring
      · intro j _ hji; simp only [Matrix.one_apply_ne (Ne.symm hji), mul_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hoff (A B : Matrix (Fin m) (Fin m) ℂ) :
      (∑ i : Fin m, ∑ j : Fin m, ((s : ℂ) • A) i j * ((s : ℂ) • B) j i) =
      ((s ^ 2 : ℝ) : ℂ) * (A * B).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hsH (A : Matrix (Fin m) (Fin m) ℂ) : ((s : ℂ) • A)ᴴ = (s : ℂ) • Aᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Fin.sum_univ_three, toBlockMatrix, mkBlock3, Matrix.of_apply, ↓reduceIte,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    hsH, hdiag, hoff]
  rw [Edge3.sum_eq]
  have hp01 := trace_mul_conjTranspose_add_conjTranspose_mul
    (offBlock eval t₁ .e01) (offBlock eval t₂ .e01)
  have hp12 := trace_mul_conjTranspose_add_conjTranspose_mul
    (offBlock eval t₁ .e12) (offBlock eval t₂ .e12)
  have hp02 := trace_mul_conjTranspose_add_conjTranspose_mul
    (offBlock eval t₁ .e02) (offBlock eval t₂ .e02)
  push_cast at hp01 hp12 hp02 ⊢
  linear_combination (s : ℂ) ^ 2 * hp01 + (s : ℂ) ^ 2 * hp12 + (s : ℂ) ^ 2 * hp02

theorem trace_toMatrix_mul {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (t₁ t₂ : Template Label) :
    (toMatrix s eval t₁ * toMatrix s eval t₂).trace =
      ((s ^ 2 * (m : ℝ) * (∑ a : Fin 3, diagCoeff t₁ a * diagCoeff t₂ a) +
        2 * s ^ 2 * ∑ e : Edge3,
          ((offBlock eval t₁ e * (offBlock eval t₂ e)ᴴ).trace).re : ℝ) : ℂ) := by
  dsimp only [toMatrix]
  rw [Matrix.submatrix_mul_equiv,
    show ∀ X : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ,
      (X.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).trace = X.trace from
      fun _ => Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl]
  exact trace_toBlockMatrix_mul s eval t₁ t₂

theorem trace_toMatrix_P_orth {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    {a b : Fin 3} (hab : a ≠ b) :
    (toMatrix s eval (.P a) * toMatrix s eval (.P b)).trace = 0 := by
  rw [trace_toMatrix_mul, Fin.sum_univ_three, Edge3.sum_eq]
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | simp [diagCoeff, offBlock]

theorem trace_toMatrix_P_self {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (a : Fin 3) :
    (toMatrix s eval (.P a) * toMatrix s eval (.P a)).trace = ((s ^ 2 * (m : ℝ) : ℝ) : ℂ) := by
  rw [trace_toMatrix_mul, Fin.sum_univ_three, Edge3.sum_eq]
  fin_cases a <;> simp [diagCoeff, offBlock]

private theorem trace_toMatrix_edge_pair_orth {m : ℕ} (s : ℝ)
    {eval : Label → Matrix (Fin m) (Fin m) ℂ} (e : Edge3) {t₁ t₂ : Template Label} {c : ℝ}
    (hdiag : ∑ a : Fin 3, diagCoeff t₁ a * diagCoeff t₂ a = c)
    (hoff : ∀ e', ((offBlock eval t₁ e' * (offBlock eval t₂ e')ᴴ).trace).re =
      if e' = e then -(c / 2) * (m : ℝ) else 0) :
    (toMatrix s eval t₁ * toMatrix s eval t₂).trace = 0 := by
  rw [trace_toMatrix_mul, hdiag, Edge3.sum_eq, hoff .e01, hoff .e12, hoff .e02]
  cases e <;> simp only [↓reduceIte, reduceCtorEq, add_zero, zero_add] <;>
    (congr 1; ring)

theorem trace_toMatrix_G_orth {m : ℕ} (s : ℝ) {eval : Label → Matrix (Fin m) (Fin m) ℂ}
    (e : Edge3) (u : Label) (hu : eval u * (eval u)ᴴ = 1) :
    (toMatrix s eval (.G e true u) * toMatrix s eval (.G e false u)).trace = 0 :=
  trace_toMatrix_edge_pair_orth s e (c := 2)
    (by rw [Fin.sum_univ_three]; cases e <;> simp [diagCoeff, Edge3.src, Edge3.dst]; all_goals ring)
    (fun e' => by
      by_cases h : e' = e
      · subst h
        simp only [offBlock, ↓reduceIte, signValC, signValR, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, hu, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, Complex.ofReal_one]
        norm_num
      · simp only [offBlock, h, ↓reduceIte, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re])

theorem trace_toMatrix_H_orth {m : ℕ} (s : ℝ) {eval : Label → Matrix (Fin m) (Fin m) ℂ}
    (e : Edge3) (u : Label) (hu : eval u * (eval u)ᴴ = 1) :
    (toMatrix s eval (.H e true u) * toMatrix s eval (.H e false u)).trace = 0 :=
  trace_toMatrix_edge_pair_orth s e (c := 8)
    (by rw [Fin.sum_univ_three]; cases e <;> simp [diagCoeff, Edge3.src, Edge3.dst]; all_goals ring)
    (fun e' => by
      by_cases h : e' = e
      · subst h
        simp only [offBlock, ↓reduceIte, signValC, signValR, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, hu, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, Complex.ofReal_one, star_mul', Complex.star_def, map_ofNat]
        norm_num
        ring
      · simp only [offBlock, h, ↓reduceIte, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re])

/-! ### 2. Canonical algebraic identities of 3-block templates -/

private theorem mkBlock3_congr {m : ℕ} {d0 d1 d2 d0' d1' d2' : ℂ}
    {X01 X12 X02 X01' X12' X02' : Matrix (Fin m) (Fin m) ℂ}
    (h0 : d0 = d0') (h1 : d1 = d1') (h2 : d2 = d2')
    (h01 : X01 = X01') (h12 : X12 = X12') (h02 : X02 = X02') :
    mkBlock3 d0 d1 d2 X01 X12 X02 = mkBlock3 d0' d1' d2' X01' X12' X02' := by
  subst h0 h1 h2 h01 h12 h02; rfl

private theorem submatrix_eq_of_eq {m : ℕ} {A B : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ}
    (h : A = B) :
    A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      B.submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  congrArg (fun M => M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) h

private theorem toMatrix_pair_add_eq_smul_P {m : ℕ} (s : ℝ)
    (eval : Label → Matrix (Fin m) (Fin m) ℂ) (e : Edge3) (t₁ t₂ : Template Label) (c : ℕ)
    (hd : ∀ a : Fin 3, diagCoeff t₁ a + diagCoeff t₂ a =
      (c : ℝ) * (diagCoeff (.P e.src : Template Label) a + diagCoeff (.P e.dst : Template Label) a))
    (ho : ∀ e' : Edge3, offBlock eval t₁ e' + offBlock eval t₂ e' = 0) :
    toMatrix s eval t₁ + toMatrix s eval t₂ =
      (c : ℂ) • (toMatrix s eval (.P e.src) + toMatrix s eval (.P e.dst)) := by
  have hblk : toBlockMatrix s eval t₁ + toBlockMatrix s eval t₂ =
      ((c : ℝ) : ℂ) • (toBlockMatrix s eval (.P e.src) + toBlockMatrix s eval (.P e.dst)) := by
    dsimp only [toBlockMatrix]
    rw [mkBlock3_add, mkBlock3_add, mkBlock3_smul_real]
    have hdiag (a : Fin 3) :
        (s : ℂ) * (diagCoeff t₁ a : ℂ) + (s : ℂ) * (diagCoeff t₂ a : ℂ) =
          ((c : ℝ) : ℂ) * ((s : ℂ) * (diagCoeff (.P e.src : Template Label) a : ℂ) +
            (s : ℂ) * (diagCoeff (.P e.dst : Template Label) a : ℂ)) := by
      have h := congrArg (Complex.ofReal : ℝ → ℂ) (hd a)
      push_cast at h; linear_combination (s : ℂ) * h
    have hoff (e' : Edge3) :
        (s : ℂ) • offBlock eval t₁ e' + (s : ℂ) • offBlock eval t₂ e' =
          ((c : ℝ) : ℂ) • ((s : ℂ) • offBlock eval (.P e.src) e' +
            (s : ℂ) • offBlock eval (.P e.dst) e') := by
      rw [← smul_add, ho e', smul_zero]; simp only [offBlock, smul_zero, add_zero]
    exact mkBlock3_congr (hdiag 0) (hdiag 1) (hdiag 2) (hoff .e01) (hoff .e12) (hoff .e02)
  rw [show (c : ℂ) = ((c : ℝ) : ℂ) by norm_cast]
  ext p q
  simpa only [toMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply] using
    congrFun (congrFun (submatrix_eq_of_eq hblk) p) q

theorem toMatrix_G_add {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (e : Edge3) (u : Label) :
    toMatrix s eval (.G e true u) + toMatrix s eval (.G e false u) =
      (2 : ℂ) • (toMatrix s eval (.P e.src) + toMatrix s eval (.P e.dst)) :=
  toMatrix_pair_add_eq_smul_P s eval e (.G e true u) (.G e false u) 2
    (fun a => by cases e <;> fin_cases a <;> simp [diagCoeff, Edge3.src, Edge3.dst] <;> norm_num)
    (fun e' => by ext i j; by_cases h : e' = e <;> simp [offBlock, signValC, signValR, h])

theorem toMatrix_H_add {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (e : Edge3) (u : Label) :
    toMatrix s eval (.H e true u) + toMatrix s eval (.H e false u) =
      (5 : ℂ) • (toMatrix s eval (.P e.src) + toMatrix s eval (.P e.dst)) :=
  toMatrix_pair_add_eq_smul_P s eval e (.H e true u) (.H e false u) 5
    (fun a => by cases e <;> fin_cases a <;> simp [diagCoeff, Edge3.src, Edge3.dst] <;> norm_num)
    (fun e' => by ext i j; by_cases h : e' = e <;> simp [offBlock, signValC, signValR, h])

theorem toMatrix_H_sub {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (e : Edge3) (u : Label) :
    toMatrix s eval (.H e true u) - toMatrix s eval (.H e false u) =
      (3 : ℂ) • (toMatrix s eval (.P e.src) - toMatrix s eval (.P e.dst)) +
      (2 : ℂ) • (toMatrix s eval (.G e true u) - toMatrix s eval (.G e false u)) := by
  have hblk : toBlockMatrix s eval (.H e true u) - toBlockMatrix s eval (.H e false u) =
      ((3 : ℝ) : ℂ) • (toBlockMatrix s eval (.P e.src) - toBlockMatrix s eval (.P e.dst)) +
      ((2 : ℝ) : ℂ) •
        (toBlockMatrix s eval (.G e true u) - toBlockMatrix s eval (.G e false u)) := by
    dsimp only [toBlockMatrix]
    rw [mkBlock3_sub, mkBlock3_sub, mkBlock3_sub, mkBlock3_smul_real, mkBlock3_smul_real,
      mkBlock3_add]
    cases e <;>
      (simp only [diagCoeff, offBlock, Edge3.src, Edge3.dst, signValC, signValR, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide];
       refine mkBlock3_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
         ?_ ?_ ?_ <;>
       (first | (ext i j; simp; done) | (ext i j; simp; ring)))
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h3, h2]
  ext p q
  simpa only [toMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.submatrix_apply] using congrFun (congrFun (submatrix_eq_of_eq hblk) p) q

theorem toMatrix_two_smul_Q {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (u01 u12 u02 : Label) (s01 s12 s02 : Bool) :
    (2 : ℂ) • toMatrix s eval (.Q u01 u12 u02 s01 s12 s02) =
      (2 : ℂ) • (toMatrix s eval (.P 0) + toMatrix s eval (.P 1) + toMatrix s eval (.P 2)) +
      signValC s01 •
        (toMatrix s eval (.G .e01 true u01) - toMatrix s eval (.G .e01 false u01)) +
      signValC s12 •
        (toMatrix s eval (.G .e12 true u12) - toMatrix s eval (.G .e12 false u12)) +
      signValC s02 •
        (toMatrix s eval (.G .e02 true u02) - toMatrix s eval (.G .e02 false u02)) := by
  have hblk : ((2 : ℝ) : ℂ) • toBlockMatrix s eval (.Q u01 u12 u02 s01 s12 s02) =
      ((2 : ℝ) : ℂ) • (toBlockMatrix s eval (.P 0) + toBlockMatrix s eval (.P 1) +
        toBlockMatrix s eval (.P 2)) +
      (signValR s01 : ℂ) •
        (toBlockMatrix s eval (.G .e01 true u01) - toBlockMatrix s eval (.G .e01 false u01)) +
      (signValR s12 : ℂ) •
        (toBlockMatrix s eval (.G .e12 true u12) - toBlockMatrix s eval (.G .e12 false u12)) +
      (signValR s02 : ℂ) •
        (toBlockMatrix s eval (.G .e02 true u02) - toBlockMatrix s eval (.G .e02 false u02)) := by
    dsimp only [toBlockMatrix]
    rw [mkBlock3_smul_real, mkBlock3_add, mkBlock3_add, mkBlock3_smul_real,
      mkBlock3_sub, mkBlock3_smul_real, mkBlock3_sub, mkBlock3_smul_real,
      mkBlock3_sub, mkBlock3_smul_real, mkBlock3_add, mkBlock3_add, mkBlock3_add]
    simp only [diagCoeff, offBlock, Edge3.src, Edge3.dst, signValC, signValR]
    congr 1
    · norm_num
    · norm_num
    · norm_num
    · ext i j; cases s01 <;> simp <;> ring
    · ext i j; cases s12 <;> simp <;> ring
    · ext i j; cases s02 <;> simp <;> ring
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2]
  ext p q
  simpa only [toMatrix, signValC, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.submatrix_apply] using congrFun (congrFun (submatrix_eq_of_eq hblk) p) q

theorem toMatrix_G_sub_linear {m : ℕ} (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ)
    (e : Edge3) {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Label)
    (hlin : ∑ k, (c k : ℂ) • eval (u k) = 0) :
    ∑ k, (c k : ℂ) • (toMatrix s eval (.G e true (u k)) - toMatrix s eval (.G e false (u k))) =
      0 := by
  have hblk_term : ∀ k : ι,
      (c k : ℂ) • (toBlockMatrix s eval (.G e true (u k)) -
        toBlockMatrix s eval (.G e false (u k))) =
      mkBlock3 0 0 0
        (if e = .e01 then ((2 * s * c k : ℝ) : ℂ) • eval (u k) else 0)
        (if e = .e12 then ((2 * s * c k : ℝ) : ℂ) • eval (u k) else 0)
        (if e = .e02 then ((2 * s * c k : ℝ) : ℂ) • eval (u k) else 0) := by
    intro k
    dsimp only [toBlockMatrix]
    rw [mkBlock3_sub, mkBlock3_smul_real]
    cases e <;>
      (simp only [diagCoeff, offBlock, Edge3.src, Edge3.dst, signValC, signValR, ↓reduceIte,
        reduceCtorEq, smul_zero, sub_zero,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide];
       refine mkBlock3_congr (by ring) (by ring) (by ring) ?_ ?_ ?_ <;>
       (first
         | rfl
         | (ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring)))
  have hblk_sum : ∑ k : ι,
      (c k : ℂ) • (toBlockMatrix s eval (.G e true (u k)) -
        toBlockMatrix s eval (.G e false (u k))) = 0 := by
    simp_rw [hblk_term]
    have hsum_mk : ∀ (sFin : Finset ι) (f01 f12 f02 : ι → Matrix (Fin m) (Fin m) ℂ),
        ∑ k ∈ sFin, mkBlock3 0 0 0 (f01 k) (f12 k) (f02 k) =
          mkBlock3 0 0 0 (∑ k ∈ sFin, f01 k) (∑ k ∈ sFin, f12 k) (∑ k ∈ sFin, f02 k) := by
      intro sFin f01 f12 f02
      classical
      induction sFin using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, mkBlock3_zero]
      | insert a sFin ha ih =>
        rw [Finset.sum_insert ha, ih, mkBlock3_add, add_zero, Finset.sum_insert ha,
          Finset.sum_insert ha, Finset.sum_insert ha]
    rw [hsum_mk]
    have h0 : ∑ k : ι, ((2 * s * c k : ℝ) : ℂ) • eval (u k) = 0 := by
      have h1 : (∑ k : ι, ((2 * s * c k : ℝ) : ℂ) • eval (u k)) =
          ((2 * s : ℝ) : ℂ) • ∑ k : ι, (c k : ℂ) • eval (u k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]; push_cast; rfl
      rw [h1, hlin, smul_zero]
    cases e <;> simp only [↓reduceIte, reduceCtorEq, Finset.sum_const_zero, h0, mkBlock3_zero]
  ext p q
  have hpq := congrFun (congrFun (submatrix_eq_of_eq hblk_sum) p) q
  simpa only [toMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.submatrix_apply, Matrix.zero_apply] using hpq

end Template

/-! ### 3. Reverse extraction (Lemma 2 & Corollary 2.1) over any `RCLike 𝕜` -/

/-- Three pairwise orthogonal PSD matrices `P0, P1, P2` with `P0 ≠ 0`, compressed onto the
spectral support of `E = P0 + P1 + P2`. -/
structure ThreeBlockFrame {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜) where
  hP0 : P0.PosSemidef
  hP1 : P1.PosSemidef
  hP2 : P2.PosSemidef
  h01 : (P0 * P1).trace = 0
  h02 : (P0 * P2).trace = 0
  h12 : (P1 * P2).trace = 0
  hP0_ne : P0 ≠ 0
  /-- Spectral support of `P0 + P1 + P2`. -/
  sp : SpectralSupport (P0 + P1 + P2)

namespace ThreeBlockFrame

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜}

/-- Build a `ThreeBlockFrame` from three pairwise orthogonal PSD matrices with `P0 ≠ 0`. -/
@[expose] noncomputable def mk' (hP0 : P0.PosSemidef) (hP1 : P1.PosSemidef) (hP2 : P2.PosSemidef)
    (h01 : (P0 * P1).trace = 0) (h02 : (P0 * P2).trace = 0) (h12 : (P1 * P2).trace = 0)
    (hP0_ne : P0 ≠ 0) : ThreeBlockFrame P0 P1 P2 :=
  ⟨hP0, hP1, hP2, h01, h02, h12, hP0_ne,
    SpectralSupport.ofPosSemidef ((hP0.add hP1).add hP2)⟩

/-- Select block matrix `P_a` for `a : Fin 3`. -/
@[expose] def block (_F : ThreeBlockFrame P0 P1 P2) : Fin 3 → Matrix (Fin d) (Fin d) 𝕜
  | ⟨0, _⟩ => P0
  | ⟨1, _⟩ => P1
  | ⟨2, _⟩ => P2

/-- Whitened orthogonal projection `Π_a = E_S^{-1/2} P_a|_S E_S^{-1/2}` on `F.sp.S`. -/
noncomputable def proj (F : ThreeBlockFrame P0 P1 P2) (a : Fin 3) :
    Matrix F.sp.S F.sp.S 𝕜 :=
  F.sp.whiten (F.block a)

theorem block_posSemidef (F : ThreeBlockFrame P0 P1 P2) (a : Fin 3) :
    (F.block a).PosSemidef := by
  fin_cases a
  · exact F.hP0
  · exact F.hP1
  · exact F.hP2

theorem block_mul_eq_zero (F : ThreeBlockFrame P0 P1 P2) {a b : Fin 3} (hab : a ≠ b) :
    F.block a * F.block b = 0 := by
  have htr : (F.block a * F.block b).trace = 0 := by
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · exact F.h01
    · exact F.h02
    · rw [Matrix.trace_mul_comm]; exact F.h01
    · exact F.h12
    · rw [Matrix.trace_mul_comm]; exact F.h02
    · rw [Matrix.trace_mul_comm]; exact F.h12
  exact ((F.block_posSemidef a).trace_mul_eq_zero_iff (F.block_posSemidef b)).mp htr

theorem block_sum_eq (F : ThreeBlockFrame P0 P1 P2) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    F.block a + F.block b + F.block c = P0 + P1 + P2 := by
  have hFin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hFin3 a with rfl | rfl | rfl <;> rcases hFin3 b with rfl | rfl | rfl <;>
    rcases hFin3 c with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
      simp only [block, add_comm, add_left_comm]

theorem block_props (F : ThreeBlockFrame P0 P1 P2) (a : Fin 3) :
    F.sp.SupportedOn (F.block a) ∧
    F.block a * (P0 + P1 + P2) = (P0 + P1 + P2) * F.block a ∧
    (F.proj a).IsHermitian ∧ F.proj a * F.proj a = F.proj a := by
  have hcomp : ∃ B : Matrix (Fin d) (Fin d) 𝕜,
      B.PosSemidef ∧ F.block a + B = (1 : ℝ) • (P0 + P1 + P2) ∧
      (F.block a * B).trace = 0 := by
    fin_cases a
    · refine ⟨P1 + P2, F.hP1.add F.hP2, ?_, ?_⟩
      · simp only [block, one_smul, add_assoc]
      · dsimp only [block]
        rw [Matrix.mul_add, Matrix.trace_add, F.h01, F.h02, add_zero]
    · refine ⟨P0 + P2, F.hP0.add F.hP2, ?_, ?_⟩
      · simp only [block, one_smul]; abel
      · dsimp only [block]
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm P1 P0, F.h01, F.h12, add_zero]
    · refine ⟨P0 + P1, F.hP0.add F.hP1, ?_, ?_⟩
      · simp only [block, one_smul]; abel
      · dsimp only [block]
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm P2 P0,
          Matrix.trace_mul_comm P2 P1, F.h02, F.h12, add_zero]
  obtain ⟨B, hB, hsum, horth⟩ := hcomp
  have hsum' : F.block a + B = ((1 : ℝ) : 𝕜) • (P0 + P1 + P2) := by
    simpa only [one_smul, RCLike.ofReal_one] using hsum
  have hc := F.sp.complementary_projections (by norm_num : (0 : ℝ) < 1)
    (F.block_posSemidef a) hB hsum' horth
  simp only [RCLike.ofReal_one, inv_one, one_smul] at hc
  exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1⟩

theorem proj_sum (F : ThreeBlockFrame P0 P1 P2) :
    F.proj 0 + F.proj 1 + F.proj 2 = 1 := by
  rw [proj, proj, proj, ← F.sp.whiten_add, ← F.sp.whiten_add]
  exact F.sp.whiten_E

theorem proj_mul_eq_zero (F : ThreeBlockFrame P0 P1 P2) {a b : Fin 3} (hab : a ≠ b) :
    F.proj a * F.proj b = 0 :=
  F.sp.whiten_mul_eq_zero_of_mul_eq_zero
    (F.block_props a).1 (F.block_props b).1
    (F.block_props a).2.1 (F.block_props b).2.1
    (F.block_mul_eq_zero hab)

theorem proj_zero_ne_zero (F : ThreeBlockFrame P0 P1 P2) : F.proj 0 ≠ 0 := by
  intro h0
  exact F.hP0_ne ((F.sp.supportedOn_eq_zero_iff_whiten (F.block_props 0).1).mpr h0)

/-- Helper: if `A + B = c • (P_a + P_b)` (`c > 0`, `A, B ≥ 0`, `Tr(AB) = 0`), then `A` and `B`
vanish against `P_c`, commute with `E`, are supported on `S`, and `R = (1/c) • whiten (A - B)`
is a Hermitian involution on `Π_a + Π_b`. -/
private theorem edge_involution (F : ThreeBlockFrame P0 P1 P2) (e : Edge3)
    {A B : Matrix (Fin d) (Fin d) 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsum : A + B = (c : 𝕜) • (F.block e.src + F.block e.dst))
    (horth : (A * B).trace = 0) :
    F.sp.SupportedOn A ∧ F.sp.SupportedOn B ∧
      let R := ((c : 𝕜)⁻¹) • F.sp.whiten (A - B)
      R.IsHermitian ∧
      R * F.proj e.other = 0 ∧ F.proj e.other * R = 0 ∧
      R * R = F.proj e.src + F.proj e.dst := by
  have hc_ne : (c : 𝕜) ≠ 0 := by
    intro h0; exact hc.ne' (RCLike.ofReal_injective (h0.trans (map_zero _).symm))
  have hE_eq : F.block e.src + F.block e.dst + F.block e.other = P0 + P1 + P2 :=
    F.block_sum_eq e.src e.dst e.other e.src_ne_dst e.src_ne_other e.dst_ne_other
  have hPc_sum : (A + B) * F.block e.other = 0 := by
    rw [hsum, Matrix.smul_mul, Matrix.add_mul,
      F.block_mul_eq_zero e.src_ne_other, F.block_mul_eq_zero e.dst_ne_other, add_zero, smul_zero]
  have hPcA_tr : (A * F.block e.other).trace = 0 ∧ (B * F.block e.other).trace = 0 := by
    have htr_sum : (A * F.block e.other).trace + (B * F.block e.other).trace = 0 := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, hPc_sum, Matrix.trace_zero]
    have h1 := hA.trace_mul_nonneg (F.block_posSemidef e.other)
    have h2 := hB.trace_mul_nonneg (F.block_posSemidef e.other)
    have h1r := RCLike.nonneg_iff.mp h1
    have h2r := RCLike.nonneg_iff.mp h2
    have hre : RCLike.re (A * F.block e.other).trace +
        RCLike.re (B * F.block e.other).trace = 0 := by
      simpa only [map_add, map_zero] using congrArg RCLike.re htr_sum
    have hre1 : RCLike.re (A * F.block e.other).trace = 0 := by linarith
    have hre2 : RCLike.re (B * F.block e.other).trace = 0 := by linarith
    exact ⟨RCLike.ext (by rw [hre1, map_zero]) (by rw [h1r.2, map_zero]),
      RCLike.ext (by rw [hre2, map_zero]) (by rw [h2r.2, map_zero])⟩
  have hsum_full : A + (B + (c : 𝕜) • F.block e.other) = (c : 𝕜) • (P0 + P1 + P2) := by
    rw [← add_assoc, hsum, ← smul_add, hE_eq]
  have hsum_fullB : B + (A + (c : 𝕜) • F.block e.other) = (c : 𝕜) • (P0 + P1 + P2) := by
    rw [← add_assoc, add_comm B A, hsum, ← smul_add, hE_eq]
  have hcPc_psd : ((c : 𝕜) • F.block e.other).PosSemidef := by
    have hPc := F.block_posSemidef e.other
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPc ⊢
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        hPc.1.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg
        (RCLike.nonneg_iff.mpr ⟨by simpa only [RCLike.ofReal_re] using hc.le,
          by simp only [RCLike.ofReal_im]⟩)
        (hPc.2 x)
  have horthA : (A * (B + (c : 𝕜) • F.block e.other)).trace = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, horth, hPcA_tr.1,
      smul_zero, add_zero]
  have horthB : (B * (A + (c : 𝕜) • F.block e.other)).trace = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_mul_comm B A, horth, hPcA_tr.2, smul_zero, add_zero]
  have hcA := F.sp.complementary_projections hc hA (hB.add hcPc_psd) hsum_full horthA
  have hcB := F.sp.complementary_projections hc hB (hA.add hcPc_psd) hsum_fullB horthB
  set PA := ((c : 𝕜)⁻¹) • F.sp.whiten A
  set PB := ((c : 𝕜)⁻¹) • F.sp.whiten B
  have hPA_idem : PA * PA = PA := hcA.2.2.2.2.2.2.2.2.1
  have hPB_idem : PB * PB = PB := hcB.2.2.2.2.2.2.2.2.1
  have hAB0 : A * B = 0 := (hA.trace_mul_eq_zero_iff hB).mp horth
  have hBA0 : B * A = 0 := by
    have h := congrArg Matrix.conjTranspose hAB0
    rwa [Matrix.conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq,
      Matrix.conjTranspose_zero] at h
  have hPAPB : PA * PB = 0 := by
    simp only [PA, PB, Matrix.smul_mul, Matrix.mul_smul,
      F.sp.whiten_mul_eq_zero_of_mul_eq_zero hcA.1 hcB.1 hcA.2.2.1 hcB.2.2.1 hAB0, smul_zero]
  have hPBPA : PB * PA = 0 := by
    simp only [PA, PB, Matrix.smul_mul, Matrix.mul_smul,
      F.sp.whiten_mul_eq_zero_of_mul_eq_zero hcB.1 hcA.1 hcB.2.2.1 hcA.2.2.1 hBA0, smul_zero]
  have hAPc0 : A * F.block e.other = 0 :=
    (hA.trace_mul_eq_zero_iff (F.block_posSemidef e.other)).mp hPcA_tr.1
  have hBPc0 : B * F.block e.other = 0 :=
    (hB.trace_mul_eq_zero_iff (F.block_posSemidef e.other)).mp hPcA_tr.2
  have hPAPc : PA * F.proj e.other = 0 := by
    simp only [PA, proj, Matrix.smul_mul,
      F.sp.whiten_mul_eq_zero_of_mul_eq_zero hcA.1 (F.block_props e.other).1 hcA.2.2.1
        (F.block_props e.other).2.1 hAPc0, smul_zero]
  have hPBPc : PB * F.proj e.other = 0 := by
    simp only [PB, proj, Matrix.smul_mul,
      F.sp.whiten_mul_eq_zero_of_mul_eq_zero hcB.1 (F.block_props e.other).1 hcB.2.2.1
        (F.block_props e.other).2.1 hBPc0, smul_zero]
  have hsumP : PA + PB = F.proj e.src + F.proj e.dst := by
    simp only [PA, PB, proj, ← smul_add, ← F.sp.whiten_add, hsum, F.sp.whiten_smul, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul]
  have hReq : ((c : 𝕜)⁻¹) • F.sp.whiten (A - B) = PA - PB := by
    simp only [PA, PB, F.sp.whiten_sub, smul_sub]
  have hRherm : (PA - PB).IsHermitian := hcA.2.2.2.2.1.sub hcB.2.2.2.2.1
  have hRPc : (PA - PB) * F.proj e.other = 0 := by
    rw [Matrix.sub_mul, hPAPc, hPBPc, sub_zero]
  have hPcR : F.proj e.other * (PA - PB) = 0 := by
    have h := congrArg Matrix.conjTranspose hRPc
    rwa [Matrix.conjTranspose_mul, hRherm.eq, (F.block_props e.other).2.2.1.eq,
      Matrix.conjTranspose_zero] at h
  have hR2 : (PA - PB) * (PA - PB) = F.proj e.src + F.proj e.dst := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPA_idem, hPB_idem, hPAPB, hPBPA,
      sub_zero, zero_sub, sub_neg_eq_add, hsumP]
  refine ⟨hcA.1, hcB.1, ?_⟩
  dsimp only
  rw [hReq]
  exact ⟨hRherm, hRPc, hPcR, hR2⟩

/-- Extracted partial unitary `W = Π_{e.src} ((1/2) whiten (Gp - Gm)) Π_{e.dst}` on edge `e`. -/
@[expose] noncomputable def edgeW (F : ThreeBlockFrame P0 P1 P2) (e : Edge3)
    (Gp Gm : Matrix (Fin d) (Fin d) 𝕜) : Matrix F.sp.S F.sp.S 𝕜 :=
  F.proj e.src * ((2 : 𝕜)⁻¹ • F.sp.whiten (Gp - Gm)) * F.proj e.dst

private theorem pyth_anticomm_diag_zero {α : Type*} [Fintype α]
    {Pa Pb R S : Matrix α α 𝕜}
    (hPa2 : Pa * Pa = Pa) (hPb2 : Pb * Pb = Pb) (hPab : Pa * Pb = 0) (hPba : Pb * Pa = 0)
    (hR2 : R * R = Pa + Pb) (hS2 : S * S = Pa + Pb)
    (h5S : (5 : 𝕜) • S = (3 : 𝕜) • (Pa - Pb) + (4 : 𝕜) • R) :
    Pa * R * Pa = 0 ∧ Pb * R * Pb = 0 := by
  set Z := Pa - Pb
  have hZ2 : Z * Z = Pa + Pb := by
    simp only [Z, Matrix.sub_mul, Matrix.mul_sub, hPa2, hPb2, hPab, hPba, sub_zero, zero_sub,
      sub_neg_eq_add]
  have hanticomm : Z * R + R * Z = 0 := by
    have hsq := congrArg (fun X => X * X) h5S
    have hL : ((5 : 𝕜) • S) * ((5 : 𝕜) • S) = (25 : 𝕜) • (Pa + Pb) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS2]; norm_num
    have hR_exp : ((3 : 𝕜) • Z + (4 : 𝕜) • R) * ((3 : 𝕜) • Z + (4 : 𝕜) • R) =
        (25 : 𝕜) • (Pa + Pb) + (12 : 𝕜) • (Z * R + R * Z) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZ2, hR2]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hL, hR_exp] at hsq
    have h12 : (12 : 𝕜) • (Z * R + R * Z) = 0 := by
      have := congrArg (fun X => X - (25 : 𝕜) • (Pa + Pb)) hsq.symm
      simpa only [add_sub_cancel_left, sub_self] using this
    exact (smul_eq_zero.mp h12).resolve_left (by norm_num)
  have hdiag (P : Matrix α α 𝕜) (c : 𝕜) (hc : c ≠ 0) (hPZ : P * Z = c • P) (hZP : Z * P = c • P) :
      P * R * P = 0 := by
    have h1 := congrArg (fun X => P * X * P) hanticomm
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h1
    have h2 : P * (Z * R) * P + P * (R * Z) * P = (2 * c) • (P * R * P) := by
      rw [← Matrix.mul_assoc P Z R, hPZ, Matrix.mul_assoc P (R * Z) P,
        Matrix.mul_assoc R Z P, hZP, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, ← Matrix.mul_assoc P R P, two_mul, add_smul]
    rw [h2] at h1
    exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hc)
  exact ⟨hdiag Pa 1 one_ne_zero (by rw [Matrix.mul_sub, hPa2, hPab, sub_zero, one_smul])
      (by rw [Matrix.sub_mul, hPa2, hPba, sub_zero, one_smul]),
    hdiag Pb (-1) (by norm_num) (by rw [Matrix.mul_sub, hPba, hPb2, zero_sub, neg_one_smul])
      (by rw [Matrix.sub_mul, hPab, hPb2, zero_sub, neg_one_smul])⟩

private theorem partial_unitary_of_offdiag_involution {α : Type*} [Fintype α]
    {Pa Pb R : Matrix α α 𝕜}
    (hPa_h : Paᴴ = Pa) (hPb_h : Pbᴴ = Pb) (hPa2 : Pa * Pa = Pa) (hPb2 : Pb * Pb = Pb)
    (hPab : Pa * Pb = 0) (hPba : Pb * Pa = 0) (hRherm : R.IsHermitian)
    (hPabR : (Pa + Pb) * R = R) (hRPab : R * (Pa + Pb) = R) (hR2 : R * R = Pa + Pb)
    (hPaRPa : Pa * R * Pa = 0) (hPbRPb : Pb * R * Pb = 0) :
    let W := Pa * R * Pb
    R = W + Wᴴ ∧ Pa * W = W ∧ W * Pb = W ∧ W * Wᴴ = Pa ∧ Wᴴ * W = Pb ∧ Pa.trace = Pb.trace := by
  set W := Pa * R * Pb
  have hWH : Wᴴ = Pb * R * Pa := by
    simp only [W, Matrix.conjTranspose_mul, hPa_h, hPb_h, hRherm.eq, Matrix.mul_assoc]
  have hR_eq : R = W + Wᴴ := by
    calc
      R = (Pa + Pb) * R * (Pa + Pb) := by rw [hPabR, hRPab]
      _ = Pa * R * Pa + Pa * R * Pb + (Pb * R * Pa + Pb * R * Pb) := by
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = W + Wᴴ := by rw [hPaRPa, hPbRPb, zero_add, add_zero, hWH]
  have hside (P Q : Matrix α α 𝕜) (hP2 : P * P = P) (hQ2 : Q * Q = Q) (hPQ : P * Q = 0)
      (hPRP : P * R * P = 0) (hR_PQ : R * (P + Q) = R) (hR_sq : R * R = P + Q) :
      (P * R * Q) * (Q * R * P) = P := by
    calc
      (P * R * Q) * (Q * R * P) = P * R * (Q * Q) * R * P := by simp only [Matrix.mul_assoc]
      _ = P * R * Q * R * P := by rw [hQ2]
      _ = P * R * (P + Q) * R * P := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
            show P * R * P * R * P = 0 by rw [hPRP, Matrix.zero_mul, Matrix.zero_mul], zero_add]
      _ = P * (R * (P + Q) * R) * P := by simp only [Matrix.mul_assoc]
      _ = P * (P + Q) * P := by rw [hR_PQ, hR_sq]
      _ = P := by rw [Matrix.mul_add, hP2, hPQ, add_zero, hP2]
  have hWWH : W * Wᴴ = Pa := by
    rw [hWH]; exact hside Pa Pb hPa2 hPb2 hPab hPaRPa hRPab hR2
  have hWHW : Wᴴ * W = Pb := by
    rw [hWH]
    exact hside Pb Pa hPb2 hPa2 hPba hPbRPb (by rwa [add_comm]) (by rwa [add_comm])
  exact ⟨hR_eq, by simp only [W, ← Matrix.mul_assoc, hPa2],
    by simp only [W, Matrix.mul_assoc, hPb2], hWWH, hWHW,
    by rw [← hWWH, Matrix.trace_mul_comm, hWHW]⟩

/-- Lemma 2(1): A Pythagorean `(3,4,5)` unitary gadget on edge `e` extracts a partial unitary `W`
mapping `im(Π_{e.dst}) → im(Π_{e.src})` with `(1/2) • whiten (Gp - Gm) = W + Wᴴ`,
`W * Wᴴ = Π_{e.src}`, `Wᴴ * W = Π_{e.dst}`, and `Tr(Π_{e.src}) = Tr(Π_{e.dst})`. -/
theorem extract_unitary_gadget (F : ThreeBlockFrame P0 P1 P2) (e : Edge3)
    {Gp Gm Hp Hm : Matrix (Fin d) (Fin d) 𝕜}
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef) (hHp : Hp.PosSemidef) (hHm : Hm.PosSemidef)
    (hGsum : Gp + Gm = (2 : 𝕜) • (F.block e.src + F.block e.dst)) (hGorth : (Gp * Gm).trace = 0)
    (hHsum : Hp + Hm = (5 : 𝕜) • (F.block e.src + F.block e.dst)) (hHorth : (Hp * Hm).trace = 0)
    (hPyth : Hp - Hm = (3 : 𝕜) • (F.block e.src - F.block e.dst) + (2 : 𝕜) • (Gp - Gm)) :
    let W := F.proj e.src * ((2 : 𝕜)⁻¹ • F.sp.whiten (Gp - Gm)) * F.proj e.dst
    F.sp.SupportedOn Gp ∧ F.sp.SupportedOn Gm ∧
    (2 : 𝕜)⁻¹ • F.sp.whiten (Gp - Gm) = W + Wᴴ ∧
    F.proj e.src * W = W ∧ W * F.proj e.dst = W ∧
    W * Wᴴ = F.proj e.src ∧ Wᴴ * W = F.proj e.dst ∧
    (F.proj e.src).trace = (F.proj e.dst).trace := by
  have hR := F.edge_involution e (by norm_num : (0 : ℝ) < 2) hGp hGm
    (by simpa only [RCLike.ofReal_ofNat] using hGsum) hGorth
  have hS := F.edge_involution e (by norm_num : (0 : ℝ) < 5) hHp hHm
    (by simpa only [RCLike.ofReal_ofNat] using hHsum) hHorth
  set R := ((2 : 𝕜)⁻¹) • F.sp.whiten (Gp - Gm)
  set S := ((5 : 𝕜)⁻¹) • F.sp.whiten (Hp - Hm)
  set Pa := F.proj e.src; set Pb := F.proj e.dst; set Pc := F.proj e.other
  have hRherm : R.IsHermitian := by simpa only [R, RCLike.ofReal_ofNat] using hR.2.2.1
  have hRPc : R * Pc = 0 := by simpa only [R, Pc, RCLike.ofReal_ofNat] using hR.2.2.2.1
  have hPcR : Pc * R = 0 := by simpa only [R, Pc, RCLike.ofReal_ofNat] using hR.2.2.2.2.1
  have hR2 : R * R = Pa + Pb := by simpa only [R, Pa, Pb, RCLike.ofReal_ofNat] using hR.2.2.2.2.2
  have hS2 : S * S = Pa + Pb := by simpa only [S, Pa, Pb, RCLike.ofReal_ofNat] using hS.2.2.2.2.2
  have h5S : (5 : 𝕜) • S = (3 : 𝕜) • (Pa - Pb) + (4 : 𝕜) • R := by
    have hw : F.sp.whiten (Hp - Hm) = (3 : 𝕜) • (Pa - Pb) + (2 : 𝕜) • F.sp.whiten (Gp - Gm) := by
      have h1 := congrArg F.sp.whiten hPyth
      rwa [F.sp.whiten_add, F.sp.whiten_smul, F.sp.whiten_smul,
        F.sp.whiten_sub (F.block e.src)] at h1
    have hS5 : (5 : 𝕜) • S = F.sp.whiten (Hp - Hm) := by
      simp only [S, smul_smul, mul_inv_cancel₀ (by norm_num : (5 : 𝕜) ≠ 0), one_smul]
    have hR4 : (4 : 𝕜) • R = (2 : 𝕜) • F.sp.whiten (Gp - Gm) := by
      simp only [R, smul_smul]; congr 1; field_simp [show (2 : 𝕜) ≠ 0 by norm_num]; norm_num
    rw [hS5, hR4, hw]
  obtain ⟨hPaRPa, hPbRPb⟩ := pyth_anticomm_diag_zero
    (F.block_props e.src).2.2.2 (F.block_props e.dst).2.2.2
    (F.proj_mul_eq_zero e.src_ne_dst) (F.proj_mul_eq_zero e.src_ne_dst.symm) hR2 hS2 h5S
  have hsum3 : Pa + Pb + Pc = 1 := by
    have h1 : F.sp.whiten (F.block e.src + F.block e.dst + F.block e.other) = 1 := by
      rw [F.block_sum_eq e.src e.dst e.other e.src_ne_dst e.src_ne_other e.dst_ne_other]
      exact F.sp.whiten_E
    simpa only [Pa, Pb, Pc, proj, F.sp.whiten_add] using h1
  have hPabR : (Pa + Pb) * R = R := by
    have h1 : (Pa + Pb + Pc) * R = R := by rw [hsum3, Matrix.one_mul]
    rwa [Matrix.add_mul, hPcR, add_zero] at h1
  have hRPab : R * (Pa + Pb) = R := by
    have h1 : R * (Pa + Pb + Pc) = R := by rw [hsum3, Matrix.mul_one]
    rwa [Matrix.mul_add, hRPc, add_zero] at h1
  exact ⟨hR.1, hR.2.1, partial_unitary_of_offdiag_involution (F.block_props e.src).2.2.1.eq
    (F.block_props e.dst).2.2.1.eq (F.block_props e.src).2.2.2 (F.block_props e.dst).2.2.2
    (F.proj_mul_eq_zero e.src_ne_dst) (F.proj_mul_eq_zero e.src_ne_dst.symm) hRherm
    hPabR hRPab hR2 hPaRPa hPbRPb⟩

private theorem proj_mul_conjTranspose (F : ThreeBlockFrame P0 P1 P2) {b : Fin 3}
    {U : Matrix F.sp.S F.sp.S 𝕜} (hR : U * F.proj b = U) : F.proj b * Uᴴ = Uᴴ := by
  have h := congrArg Matrix.conjTranspose hR
  rwa [Matrix.conjTranspose_mul, (F.block_props b).2.2.1.eq] at h

private theorem conjTranspose_mul_proj (F : ThreeBlockFrame P0 P1 P2) {a : Fin 3}
    {U : Matrix F.sp.S F.sp.S 𝕜} (hL : F.proj a * U = U) : Uᴴ * F.proj a = Uᴴ := by
  have h := congrArg Matrix.conjTranspose hL
  rwa [Matrix.conjTranspose_mul, (F.block_props a).2.2.1.eq] at h

private theorem mul_eq_zero_of_proj_ne (F : ThreeBlockFrame P0 P1 P2) {b c : Fin 3} (hbc : b ≠ c)
    {A B : Matrix F.sp.S F.sp.S 𝕜} (hA : A * F.proj b = A) (hB : F.proj c * B = B) :
    A * B = 0 := by
  rw [← hA, ← hB, Matrix.mul_assoc, ← Matrix.mul_assoc (F.proj b),
    F.proj_mul_eq_zero hbc, Matrix.zero_mul, Matrix.mul_zero]

/-- Lemma 2(2): Schur-positivity multiplication gadget forces
`(s01 • W01) * (s12 • W12) = s02 • W02`. -/
theorem mul_of_schur_gadget (F : ThreeBlockFrame P0 P1 P2)
    {W01 W12 W02 : Matrix F.sp.S F.sp.S 𝕜}
    (h01L : F.proj 0 * W01 = W01) (h01R : W01 * F.proj 1 = W01) (h01U : W01 * W01ᴴ = F.proj 0)
    (h12L : F.proj 1 * W12 = W12) (h12R : W12 * F.proj 2 = W12)
    (h02L : F.proj 0 * W02 = W02) (h02R : W02 * F.proj 2 = W02)
    {s01 s12 s02 : Bool}
    {Q G01p G01m G12p G12m G02p G02m : Matrix (Fin d) (Fin d) 𝕜}
    (hQ : Q.PosSemidef)
    (hR01 : (2 : 𝕜)⁻¹ • F.sp.whiten (G01p - G01m) = W01 + W01ᴴ)
    (hR12 : (2 : 𝕜)⁻¹ • F.sp.whiten (G12p - G12m) = W12 + W12ᴴ)
    (hR02 : (2 : 𝕜)⁻¹ • F.sp.whiten (G02p - G02m) = W02 + W02ᴴ)
    (hQeq : (2 : 𝕜) • Q =
      (2 : 𝕜) • (P0 + P1 + P2) +
      ((signValR s01 : ℝ) : 𝕜) • (G01p - G01m) +
      ((signValR s12 : ℝ) : 𝕜) • (G12p - G12m) +
      ((signValR s02 : ℝ) : 𝕜) • (G02p - G02m)) :
    (((signValR s01 : ℝ) : 𝕜) • W01) * (((signValR s12 : ℝ) : 𝕜) • W12) =
      ((signValR s02 : ℝ) : 𝕜) • W02 := by
  set U01 : Matrix F.sp.S F.sp.S 𝕜 := ((signValR s01 : ℝ) : 𝕜) • W01
  set U12 : Matrix F.sp.S F.sp.S 𝕜 := ((signValR s12 : ℝ) : 𝕜) • W12
  set U02 : Matrix F.sp.S F.sp.S 𝕜 := ((signValR s02 : ℝ) : 𝕜) • W02
  have hQtilde_psd : (F.sp.whiten Q).PosSemidef := F.sp.whiten_posSemidef hQ
  have hQtilde_eq : F.sp.whiten Q = 1 + (U01 + U01ᴴ) + (U12 + U12ᴴ) + (U02 + U02ᴴ) := by
    have hw := congrArg (fun X => (2 : 𝕜)⁻¹ • F.sp.whiten X) hQeq
    simp only [F.sp.whiten_add, F.sp.whiten_smul, smul_add, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul] at hw
    have hE1 : F.sp.whiten P0 + F.sp.whiten P1 + F.sp.whiten P2 = 1 := by
      rw [← F.sp.whiten_add, ← F.sp.whiten_add]; exact F.sp.whiten_E
    have hcomm (b : Bool) (X : Matrix (Fin d) (Fin d) 𝕜) :
        ((2 : 𝕜)⁻¹ * ((signValR b : ℝ) : 𝕜)) • F.sp.whiten X =
          ((signValR b : ℝ) : 𝕜) • ((2 : 𝕜)⁻¹ • F.sp.whiten X) := by rw [smul_smul, mul_comm]
    rw [hE1, hcomm s01, hcomm s12, hcomm s02, hR01, hR12, hR02] at hw
    have hsH (b : Bool) (W : Matrix F.sp.S F.sp.S 𝕜) :
        (((signValR b : ℝ) : 𝕜) • W)ᴴ = ((signValR b : ℝ) : 𝕜) • Wᴴ := by
      rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal]
    rw [hw]; simp only [U01, U12, U02, hsH, smul_add]
  have hU01_L : F.proj 0 * U01 = U01 := by simp only [U01, Matrix.mul_smul, h01L]
  have hU01_R : U01 * F.proj 1 = U01 := by simp only [U01, Matrix.smul_mul, h01R]
  have hU01_U : U01 * U01ᴴ = F.proj 0 := by
    simp only [U01, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul, signValR_sq,
      RCLike.ofReal_one, one_smul, h01U]
  have hU12_L : F.proj 1 * U12 = U12 := by simp only [U12, Matrix.mul_smul, h12L]
  have hU12_R : U12 * F.proj 2 = U12 := by simp only [U12, Matrix.smul_mul, h12R]
  have hU02_L : F.proj 0 * U02 = U02 := by simp only [U02, Matrix.mul_smul, h02L]
  have hU02_R : U02 * F.proj 2 = U02 := by simp only [U02, Matrix.smul_mul, h02R]
  have hU01H_L := F.proj_mul_conjTranspose hU01_R
  have hU01H_R := F.conjTranspose_mul_proj hU01_L
  have hU12H_L := F.proj_mul_conjTranspose hU12_R
  have hU12H_R := F.conjTranspose_mul_proj hU12_L
  have hU02H_L := F.proj_mul_conjTranspose hU02_R
  have hU02H_R := F.conjTranspose_mul_proj hU02_L
  have hP0_idem : F.proj 0 * F.proj 0 = F.proj 0 := (F.block_props 0).2.2.2
  have hmat : F.sp.whiten Q * (F.proj 0 - U01ᴴ) = U02ᴴ - U12ᴴ * U01ᴴ := by
    rw [hQtilde_eq]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, hU01_U, hU01H_R, hU02H_R,
      F.mul_eq_zero_of_proj_ne (by decide) hU01_R hP0_idem,
      F.mul_eq_zero_of_proj_ne (by decide) hU01H_R hU01H_L,
      F.mul_eq_zero_of_proj_ne (by decide) hU12_R hP0_idem,
      F.mul_eq_zero_of_proj_ne (by decide) hU12_R hU01H_L,
      F.mul_eq_zero_of_proj_ne (by decide) hU12H_R hP0_idem,
      F.mul_eq_zero_of_proj_ne (by decide) hU02_R hP0_idem,
      F.mul_eq_zero_of_proj_ne (by decide) hU02_R hU01H_L,
      F.mul_eq_zero_of_proj_ne (by decide) hU02H_R hU01H_L]
    abel
  have hdiff_zero : U02ᴴ - U12ᴴ * U01ᴴ = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro k
    set x : F.sp.S → 𝕜 := Pi.single k 1
    set ξ : F.sp.S → 𝕜 := (F.proj 0 - U01ᴴ) *ᵥ x
    have hQξ : F.sp.whiten Q *ᵥ ξ = (U02ᴴ - U12ᴴ * U01ᴴ) *ᵥ x := by
      rw [Matrix.mulVec_mulVec, hmat]
    have horthM : (F.proj 0 - U01ᴴ)ᴴ * (U02ᴴ - U12ᴴ * U01ᴴ) = 0 := by
      rw [Matrix.conjTranspose_sub, (F.block_props 0).2.2.1.eq, Matrix.conjTranspose_conjTranspose]
      have hA : (F.proj 0 - U01) * F.proj 2 = 0 := by
        rw [Matrix.sub_mul, F.proj_mul_eq_zero (by decide), ← hU01_R, Matrix.mul_assoc,
          F.proj_mul_eq_zero (by decide), Matrix.mul_zero, sub_self]
      have hB : U02ᴴ - U12ᴴ * U01ᴴ = F.proj 2 * (U02ᴴ - U12ᴴ * U01ᴴ) := by
        rw [Matrix.mul_sub, hU02H_L, ← Matrix.mul_assoc, hU12H_L]
      rw [hB, ← Matrix.mul_assoc, hA, Matrix.zero_mul]
    have hquad : star ξ ⬝ᵥ (F.sp.whiten Q *ᵥ ξ) = 0 := by
      rw [hQξ, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, horthM, Matrix.zero_mulVec, dotProduct_zero]
    have h0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hQtilde_psd hquad
    rw [hQξ] at h0
    simpa only [Matrix.zero_mulVec] using h0
  have hH := congrArg Matrix.conjTranspose (sub_eq_zero.mp hdiff_zero)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hH
  exact hH.symm

end ThreeBlockFrame

/-- Frame identification (Corollary 2.1) over any `RCLike 𝕜`: identifies `im(Π_0), im(Π_1), im(Π_2)`
with `𝕜^r` via reference gadgets `J01, J12, J02` satisfying `J01 * J12 = J02`. -/
structure FrameId {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜}
    (F : ThreeBlockFrame P0 P1 P2) where
  /-- Reference partial unitary on edge `(0, 1)`. -/
  J01 : Matrix F.sp.S F.sp.S 𝕜
  /-- Reference partial unitary on edge `(1, 2)`. -/
  J12 : Matrix F.sp.S F.sp.S 𝕜
  /-- Reference partial unitary on edge `(0, 2)`. -/
  J02 : Matrix F.sp.S F.sp.S 𝕜
  hJ01L : F.proj 0 * J01 = J01
  hJ01R : J01 * F.proj 1 = J01
  hJ01U : J01 * J01ᴴ = F.proj 0
  hJ01V : J01ᴴ * J01 = F.proj 1
  hJ12L : F.proj 1 * J12 = J12
  hJ12R : J12 * F.proj 2 = J12
  hJ12U : J12 * J12ᴴ = F.proj 1
  hJ12V : J12ᴴ * J12 = F.proj 2
  hJ02L : F.proj 0 * J02 = J02
  hJ02R : J02 * F.proj 2 = J02
  hJ02U : J02 * J02ᴴ = F.proj 0
  hJ02V : J02ᴴ * J02 = F.proj 2
  hJprod : J01 * J12 = J02
  /-- Common block rank `r = Tr(Π_0)`. -/
  r : ℕ
  /-- Column-orthonormal isometry `B : 𝕜^r → 𝕜^S` onto `im(Π_0)`. -/
  B : Matrix F.sp.S (Fin r) 𝕜
  hB1 : Bᴴ * B = 1
  hB2 : B * Bᴴ = F.proj 0
  htr0 : (F.proj 0).trace = (r : 𝕜)

namespace FrameId

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜}
  {F : ThreeBlockFrame P0 P1 P2}

/-- Construct a `FrameId` from reference unitary gadgets `J01, J12, J02` with `J01 * J12 = J02`. -/
@[expose] noncomputable def mk' (F : ThreeBlockFrame P0 P1 P2)
    (J01 J12 J02 : Matrix F.sp.S F.sp.S 𝕜)
    (hJ01L : F.proj 0 * J01 = J01) (hJ01R : J01 * F.proj 1 = J01)
    (hJ01U : J01 * J01ᴴ = F.proj 0) (hJ01V : J01ᴴ * J01 = F.proj 1)
    (hJ12L : F.proj 1 * J12 = J12) (hJ12R : J12 * F.proj 2 = J12)
    (hJ12U : J12 * J12ᴴ = F.proj 1) (hJ12V : J12ᴴ * J12 = F.proj 2)
    (hJ02L : F.proj 0 * J02 = J02) (hJ02R : J02 * F.proj 2 = J02)
    (hJ02U : J02 * J02ᴴ = F.proj 0) (hJ02V : J02ᴴ * J02 = F.proj 2)
    (hJprod : J01 * J12 = J02) : FrameId F :=
  have ⟨_, _, hHerm0, hIdem0⟩ := F.block_props 0
  have hIso := exists_isometry_of_hermitian_idempotent hHerm0 hIdem0
  have ⟨hB1, hB2, htr0⟩ := hIso.choose_spec.choose_spec
  { J01, J12, J02, hJ01L, hJ01R, hJ01U, hJ01V, hJ12L, hJ12R, hJ12U, hJ12V,
    hJ02L, hJ02R, hJ02U, hJ02V, hJprod,
    r := hIso.choose
    B := hIso.choose_spec.choose
    hB1, hB2, htr0 }

theorem one_le_dim (I : FrameId F) : 1 ≤ I.r := by
  by_contra h
  have hr0 : I.r = 0 := by omega
  apply F.proj_zero_ne_zero
  rw [← I.hB2]
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have : IsEmpty (Fin I.r) := by rw [hr0]; infer_instance
  exact Finset.sum_eq_zero fun k _ => (IsEmpty.false k).elim

theorem three_mul_le_dim (I : FrameId F) : 3 * I.r ≤ d := by
  have htr1 : (F.proj 1).trace = (I.r : 𝕜) := by
    rw [← I.hJ01V, Matrix.trace_mul_comm, I.hJ01U, I.htr0]
  have htr2 : (F.proj 2).trace = (I.r : 𝕜) := by
    rw [← I.hJ02V, Matrix.trace_mul_comm, I.hJ02U, I.htr0]
  have hsum : (F.proj 0 + F.proj 1 + F.proj 2).trace = (1 : Matrix F.sp.S F.sp.S 𝕜).trace := by
    rw [F.proj_sum]
  rw [Matrix.trace_add, Matrix.trace_add, I.htr0, htr1, htr2, Matrix.trace_one] at hsum
  have hnat : ((3 * I.r : ℕ) : 𝕜) = ((Fintype.card F.sp.S : ℕ) : 𝕜) := by
    push_cast; linear_combination hsum
  have hcard_eq : 3 * I.r = Fintype.card F.sp.S := Nat.cast_injective hnat
  exact hcard_eq ▸ F.sp.hcard

/-- Identified `r × r` matrix for an edge-`(0,1)` partial unitary. -/
def mat01 (I : FrameId F) (W01 : Matrix F.sp.S F.sp.S 𝕜) : Matrix (Fin I.r) (Fin I.r) 𝕜 :=
  I.Bᴴ * (W01 * I.J01ᴴ) * I.B

/-- Identified `r × r` matrix for an edge-`(1,2)` partial unitary. -/
def mat12 (I : FrameId F) (W12 : Matrix F.sp.S F.sp.S 𝕜) : Matrix (Fin I.r) (Fin I.r) 𝕜 :=
  I.Bᴴ * (I.J01 * W12 * I.J02ᴴ) * I.B

/-- Identified `r × r` matrix for an edge-`(0,2)` partial unitary. -/
def mat02 (I : FrameId F) (W02 : Matrix F.sp.S F.sp.S 𝕜) : Matrix (Fin I.r) (Fin I.r) 𝕜 :=
  I.Bᴴ * (W02 * I.J02ᴴ) * I.B

theorem mat01_J01 (I : FrameId F) : I.mat01 I.J01 = 1 := by
  rw [mat01, I.hJ01U, ← I.hB2, ← Matrix.mul_assoc, I.hB1, Matrix.one_mul, I.hB1]

theorem mat12_J12 (I : FrameId F) : I.mat12 I.J12 = 1 := by
  rw [mat12, I.hJprod, I.hJ02U, ← I.hB2, ← Matrix.mul_assoc, I.hB1, Matrix.one_mul, I.hB1]

theorem mat02_J02 (I : FrameId F) : I.mat02 I.J02 = 1 := by
  rw [mat02, I.hJ02U, ← I.hB2, ← Matrix.mul_assoc, I.hB1, Matrix.one_mul, I.hB1]

private theorem proj01_conj_mul_eq_one (I : FrameId F) {X Y : Matrix F.sp.S F.sp.S 𝕜}
    (hXR : X * F.proj 1 = X) (hXU : X * Xᴴ = F.proj 0)
    (hYL : F.proj 0 * Y = Y) (hYV : Yᴴ * Y = F.proj 1) :
    (I.Bᴴ * (X * Yᴴ) * I.B) * (I.Bᴴ * (Y * Xᴴ) * I.B) = 1 := by
  have hB0 : I.Bᴴ * F.proj 0 = I.Bᴴ := by rw [← I.hB2, ← Matrix.mul_assoc, I.hB1, Matrix.one_mul]
  calc
    (I.Bᴴ * (X * Yᴴ) * I.B) * (I.Bᴴ * (Y * Xᴴ) * I.B)
        = I.Bᴴ * X * Yᴴ * (I.B * I.Bᴴ) * (Y * Xᴴ) * I.B := by simp only [Matrix.mul_assoc]
    _ = I.Bᴴ * X * (Yᴴ * (F.proj 0 * Y)) * Xᴴ * I.B := by rw [I.hB2]; simp only [Matrix.mul_assoc]
    _ = I.Bᴴ * (X * F.proj 1) * Xᴴ * I.B := by rw [hYL, hYV]; simp only [Matrix.mul_assoc]
    _ = I.Bᴴ * F.proj 0 * I.B := by rw [hXR, Matrix.mul_assoc I.Bᴴ, hXU]
    _ = 1 := by rw [hB0, I.hB1]

theorem mat01_unitary (I : FrameId F) {W : Matrix F.sp.S F.sp.S 𝕜}
    (hL : F.proj 0 * W = W) (hR : W * F.proj 1 = W)
    (hU : W * Wᴴ = F.proj 0) (hV : Wᴴ * W = F.proj 1) :
    (I.mat01 W)ᴴ * I.mat01 W = 1 ∧ I.mat01 W * (I.mat01 W)ᴴ = 1 := by
  have hct : (I.mat01 W)ᴴ = I.Bᴴ * (I.J01 * Wᴴ) * I.B := by
    simp only [mat01, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hct]
  exact ⟨I.proj01_conj_mul_eq_one I.hJ01R I.hJ01U hL hV,
    I.proj01_conj_mul_eq_one hR hU I.hJ01L I.hJ01V⟩

theorem mat01_mul_mat12_eq_mat02 (I : FrameId F) {W01 W12 W02 : Matrix F.sp.S F.sp.S 𝕜}
    (h01R : W01 * F.proj 1 = W01) {s01 s12 s02 : Bool}
    (hprod : (((signValR s01 : ℝ) : 𝕜) • W01) * (((signValR s12 : ℝ) : 𝕜) • W12) =
      ((signValR s02 : ℝ) : 𝕜) • W02) :
    (((signValR s01 : ℝ) : 𝕜) • I.mat01 W01) * (((signValR s12 : ℝ) : 𝕜) • I.mat12 W12) =
      ((signValR s02 : ℝ) : 𝕜) • I.mat02 W02 := by
  have hinner : I.mat01 W01 * I.mat12 W12 = I.mat02 (W01 * W12) := by
    calc
      I.mat01 W01 * I.mat12 W12
          = I.Bᴴ * W01 * I.J01ᴴ * (I.B * I.Bᴴ) * I.J01 * W12 * I.J02ᴴ * I.B := by
              simp only [mat01, mat12, Matrix.mul_assoc]
      _ = I.Bᴴ * W01 * (I.J01ᴴ * (F.proj 0 * I.J01)) * W12 * I.J02ᴴ * I.B := by
              rw [I.hB2]; simp only [Matrix.mul_assoc]
      _ = I.Bᴴ * (W01 * F.proj 1) * W12 * I.J02ᴴ * I.B := by
              rw [I.hJ01L, I.hJ01V]; simp only [Matrix.mul_assoc]
      _ = I.mat02 (W01 * W12) := by rw [h01R]; simp only [mat02, Matrix.mul_assoc]
  rw [Matrix.smul_mul, Matrix.mul_smul, hinner]
  have hlin : ∀ (c : 𝕜) (X : Matrix F.sp.S F.sp.S 𝕜), c • I.mat02 X = I.mat02 (c • X) := by
    intro c X; simp only [mat02, Matrix.smul_mul, Matrix.mul_smul]
  rw [hlin, hlin, hlin, ← Matrix.mul_smul, ← Matrix.smul_mul, hprod]

/-- Linear relation transfer on edge `(0,1)`. -/
theorem mat01_sum_eq_zero (I : FrameId F) {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {Gp Gm : ι → Matrix (Fin d) (Fin d) 𝕜} {W : ι → Matrix F.sp.S F.sp.S 𝕜}
    (hR : ∀ k, (2 : 𝕜)⁻¹ • F.sp.whiten (Gp k - Gm k) = W k + (W k)ᴴ)
    (hWL : ∀ k, F.proj 0 * W k = W k) (hWR : ∀ k, W k * F.proj 1 = W k)
    (hlin : ∑ k, (c k : 𝕜) • (Gp k - Gm k) = 0) :
    ∑ k, (c k : 𝕜) • I.mat01 (W k) = 0 := by
  have hw0 : F.sp.whiten (∑ k, (c k : 𝕜) • (Gp k - Gm k)) = 0 := by
    rw [hlin, F.sp.whiten_zero]
  have hsumW : ∑ k, (c k : 𝕜) • (W k + (W k)ᴴ) = 0 := by
    have h1 : ∀ (s : Finset ι),
        F.sp.whiten (∑ k ∈ s, (c k : 𝕜) • (Gp k - Gm k)) =
          ∑ k ∈ s, (c k : 𝕜) • F.sp.whiten (Gp k - Gm k) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, F.sp.whiten_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, F.sp.whiten_add, F.sp.whiten_smul, ih, Finset.sum_insert ha]
    rw [h1] at hw0
    have h2 := congrArg ((2 : 𝕜)⁻¹ • ·) hw0
    rw [smul_zero, Finset.smul_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm, ← smul_smul, hR k]
  have hprojW : ∀ k, F.proj 0 * (W k + (W k)ᴴ) * F.proj 1 = W k := by
    intro k
    have hWH0 : F.proj 0 * (W k)ᴴ = 0 := by
      have h1 : F.proj 1 * (W k)ᴴ = (W k)ᴴ := by
        have := congrArg Matrix.conjTranspose (hWR k)
        rwa [Matrix.conjTranspose_mul, (F.block_props 1).2.2.1.eq] at this
      rw [← h1, ← Matrix.mul_assoc, F.proj_mul_eq_zero (by decide), Matrix.zero_mul]
    rw [Matrix.mul_add, hWL k, hWH0, add_zero, hWR k]
  have hW0 : ∑ k, (c k : 𝕜) • W k = 0 := by
    have h := congrArg (fun X => F.proj 0 * X * F.proj 1) hsumW
    rw [Matrix.mul_zero, Matrix.zero_mul, Finset.mul_sum, Finset.sum_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hprojW k]
  have hM0 := congrArg (fun X => I.Bᴴ * (X * I.J01ᴴ) * I.B) hW0
  rw [Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_mul, Matrix.mul_sum,
    Matrix.sum_mul] at hM0
  rw [← hM0]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mat01, Matrix.smul_mul, Matrix.mul_smul]

/-- Non-vanishing of `1 + mat01 W_Z` from `Tr(Gp(Z) * Gp(J01)) ≠ 0`: if `mat01 W_Z = -1`, then
`W_Z = -J01`, forcing `Gp(Z) = Gm(J01)` and hence `Tr(Gp(Z) * Gp(J01)) = 0`. -/
theorem one_add_mat01_ne_zero_of_trace_ne_zero (I : FrameId F)
    {GZ_p GZ_m GJ_p GJ_m : Matrix (Fin d) (Fin d) 𝕜}
    {WZ : Matrix F.sp.S F.sp.S 𝕜}
    (hsupZ_p : F.sp.SupportedOn GZ_p) (hsupJ_m : F.sp.SupportedOn GJ_m)
    (hGZ_sum : GZ_p + GZ_m = (2 : 𝕜) • (P0 + P1))
    (hGJ_sum : GJ_p + GJ_m = (2 : 𝕜) • (P0 + P1))
    (hGJ_orth : (GJ_p * GJ_m).trace = 0)
    (hRZ : (2 : 𝕜)⁻¹ • F.sp.whiten (GZ_p - GZ_m) = WZ + WZᴴ)
    (hRJ : (2 : 𝕜)⁻¹ • F.sp.whiten (GJ_p - GJ_m) = I.J01 + I.J01ᴴ)
    (hWZL : F.proj 0 * WZ = WZ) (hWZR : WZ * F.proj 1 = WZ)
    (htr_ne : (GZ_p * GJ_p).trace ≠ 0) :
    (1 : Matrix (Fin I.r) (Fin I.r) 𝕜) + I.mat01 WZ ≠ 0 := by
  intro hneg1
  have hWZ_eq : WZ = -I.J01 := by
    have hM : I.mat01 WZ = (-1 : Matrix (Fin I.r) (Fin I.r) 𝕜) := eq_neg_of_add_eq_zero_right hneg1
    have h1 := congrArg (fun X => I.B * X * I.Bᴴ * I.J01) hM
    have hL : I.B * I.mat01 WZ * I.Bᴴ * I.J01 = WZ := by
      calc
        I.B * (I.Bᴴ * (WZ * I.J01ᴴ) * I.B) * I.Bᴴ * I.J01
            = (I.B * I.Bᴴ) * WZ * I.J01ᴴ * (I.B * I.Bᴴ) * I.J01 := by simp only [Matrix.mul_assoc]
        _ = (F.proj 0 * WZ) * (I.J01ᴴ * (F.proj 0 * I.J01)) := by
            rw [I.hB2]; simp only [Matrix.mul_assoc]
        _ = WZ * F.proj 1 := by rw [hWZL, I.hJ01L, I.hJ01V]
        _ = WZ := hWZR
    have hR : I.B * (-1 : Matrix (Fin I.r) (Fin I.r) 𝕜) * I.Bᴴ * I.J01 = -I.J01 := by
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, I.hB2, Matrix.neg_mul, I.hJ01L]
    rw [hL, hR] at h1
    exact h1
  have hwhiten_diff : F.sp.whiten (GZ_p - GZ_m) = -F.sp.whiten (GJ_p - GJ_m) := by
    have h2ne : (2 : 𝕜) ≠ 0 := by norm_num
    have h1 : (2 : 𝕜)⁻¹ • F.sp.whiten (GZ_p - GZ_m) =
        (2 : 𝕜)⁻¹ • (-F.sp.whiten (GJ_p - GJ_m)) := by
      rw [hRZ, hWZ_eq, Matrix.conjTranspose_neg, smul_neg, hRJ]
      abel
    exact smul_right_injective (Matrix F.sp.S F.sp.S 𝕜) (inv_ne_zero h2ne) h1
  have hwhiten_sum : F.sp.whiten (GZ_p + GZ_m) = F.sp.whiten (GJ_p + GJ_m) := by
    rw [hGZ_sum, hGJ_sum]
  have hwhiten_eq : F.sp.whiten (GZ_p - GJ_m) = 0 := by
    have h2 : (2 : 𝕜) • F.sp.whiten (GZ_p - GJ_m) = 0 := by
      rw [F.sp.whiten_add, F.sp.whiten_add] at hwhiten_sum
      rw [F.sp.whiten_sub, F.sp.whiten_sub] at hwhiten_diff
      rw [F.sp.whiten_sub]
      ext i j
      have hs := congrFun (congrFun hwhiten_sum i) j
      have hd := congrFun (congrFun hwhiten_diff i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply] at hs hd ⊢
      linear_combination hs + hd
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsup_sub : F.sp.SupportedOn (GZ_p - GJ_m) := F.sp.supportedOn_sub hsupZ_p hsupJ_m
  have hGZ_eq : GZ_p = GJ_m :=
    sub_eq_zero.mp ((F.sp.supportedOn_eq_zero_iff_whiten hsup_sub).mpr hwhiten_eq)
  apply htr_ne
  rw [hGZ_eq, Matrix.trace_mul_comm, hGJ_orth]

end FrameId

/-! ### 4. Lemma 7: Unitary norm-equality pinning over any `RCLike 𝕜` -/

/-- Lemma 7(1): For unitaries `U, V, Z` with `Z^2 = 1` and `P = (1 + Z) / 2`, if `V = U + 2 P`
then `U v = -v` on `im(P)`. -/
theorem unitary_pin_neg_one {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U V Z : Matrix (Fin r) (Fin r) 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hpin : V = U + (1 + Z))
    {v : Fin r → 𝕜} (hv : ((2 : 𝕜)⁻¹ • (1 + Z)) *ᵥ v = v) :
    U *ᵥ v = -v := by
  have h1Zv : (1 + Z) *ᵥ v = (2 : 𝕜) • v := by
    have h := congrArg ((2 : 𝕜) • ·) hv
    rw [← Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul] at h
    exact h
  have hVv : V *ᵥ v = U *ᵥ v + (2 : 𝕜) • v := by
    rw [hpin, Matrix.add_mulVec, h1Zv]
  have hnorm_U : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hnorm_V : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]
  have hexp : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) =
      star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) + (2 : 𝕜) * (star (U *ᵥ v) ⬝ᵥ v + star v ⬝ᵥ (U *ᵥ v)) +
      (4 : 𝕜) * (star v ⬝ᵥ v) := by
    rw [hVv, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
    have hstar2 : star (2 : 𝕜) = (2 : 𝕜) := by
      rw [RCLike.star_def]
      simpa only [RCLike.ofReal_ofNat] using (RCLike.conj_ofReal (K := 𝕜) 2)
    rw [hstar2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hnorm_V, hnorm_U] at hexp
  have hcross : star (U *ᵥ v) ⬝ᵥ v + star v ⬝ᵥ (U *ᵥ v) = (-2 : 𝕜) * (star v ⬝ᵥ v) := by
    have h2ne : (2 : 𝕜) ≠ 0 := by norm_num
    have h1 : (2 : 𝕜) * (star (U *ᵥ v) ⬝ᵥ v + star v ⬝ᵥ (U *ᵥ v) + (2 : 𝕜) * (star v ⬝ᵥ v)) =
        0 := by linear_combination -hexp
    have h2 := (mul_eq_zero.mp h1).resolve_left h2ne
    linear_combination h2
  have hzero_norm : star (U *ᵥ v + v) ⬝ᵥ (U *ᵥ v + v) = 0 := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hnorm_U]
    linear_combination hcross
  exact eq_neg_of_add_eq_zero_left (vec_eq_zero_of_star_dotProduct_eq_zero hzero_norm)

/-- Lemma 7(2): For unitaries `U, V, Z` with `Z^2 = 1` and `P = (1 + Z) / 2`, if `V = U - 2(1 - P)`
then `U v = v` on `im(1 - P)`. -/
theorem unitary_pin_one {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U V Z : Matrix (Fin r) (Fin r) 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hpin : V = U - (1 - Z))
    {v : Fin r → 𝕜} (hv : (1 - (2 : 𝕜)⁻¹ • (1 + Z)) *ᵥ v = v) :
    U *ᵥ v = v := by
  have hnegU : (-U)ᴴ * (-U) = 1 := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU]
  have hnegV : (-V)ᴴ * (-V) = 1 := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hV]
  have hpin' : -V = -U + (1 + (-Z)) := by
    rw [hpin]; abel
  have hv' : ((2 : 𝕜)⁻¹ • (1 + (-Z))) *ᵥ v = v := by
    have hmat : (2 : 𝕜)⁻¹ • (1 + (-Z)) = 1 - (2 : 𝕜)⁻¹ • (1 + Z) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    rw [hmat]; exact hv
  have h := unitary_pin_neg_one hnegU hnegV hpin' hv'
  rw [Matrix.neg_mulVec] at h
  exact neg_injective h

/-! ### 5. Generic template-realization extraction API -/

/-- Named record of the extracted edge partial unitary `F.edgeW e Gp Gm` and its properties
from a Pythagorean `(3,4,5)` unitary gadget on edge `e`. -/
structure ExtractedEdge {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜}
    (F : ThreeBlockFrame P0 P1 P2) (e : Edge3) (Gp Gm : Matrix (Fin d) (Fin d) 𝕜) where
  hSupP : F.sp.SupportedOn Gp
  hSupM : F.sp.SupportedOn Gm
  hGsum : Gp + Gm = (2 : 𝕜) • (F.block e.src + F.block e.dst)
  hR : (2 : 𝕜)⁻¹ • F.sp.whiten (Gp - Gm) = F.edgeW e Gp Gm + (F.edgeW e Gp Gm)ᴴ
  hL : F.proj e.src * F.edgeW e Gp Gm = F.edgeW e Gp Gm
  hR' : F.edgeW e Gp Gm * F.proj e.dst = F.edgeW e Gp Gm
  hU : F.edgeW e Gp Gm * (F.edgeW e Gp Gm)ᴴ = F.proj e.src
  hV : (F.edgeW e Gp Gm)ᴴ * F.edgeW e Gp Gm = F.proj e.dst
  htr : (F.proj e.src).trace = (F.proj e.dst).trace

/-- Build a `FrameId` directly from three extracted reference edge gadgets satisfying
`J01 * J12 = J02`. -/
@[expose] noncomputable def ExtractedEdge.mkFrameId {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜} {F : ThreeBlockFrame P0 P1 P2}
    {G01p G01m G12p G12m G02p G02m : Matrix (Fin d) (Fin d) 𝕜}
    (e01 : ExtractedEdge F .e01 G01p G01m)
    (e12 : ExtractedEdge F .e12 G12p G12m)
    (e02 : ExtractedEdge F .e02 G02p G02m)
    (hprod : F.edgeW .e01 G01p G01m * F.edgeW .e12 G12p G12m = F.edgeW .e02 G02p G02m) :
    FrameId F :=
  FrameId.mk' F (F.edgeW .e01 G01p G01m) (F.edgeW .e12 G12p G12m) (F.edgeW .e02 G02p G02m)
    e01.hL e01.hR' e01.hU e01.hV e12.hL e12.hR' e12.hU e12.hV
    e02.hL e02.hR' e02.hU e02.hV hprod

/-- Named record of an extracted Full-Unitary Macro whose three edges agree under `I`. -/
structure ExtractedMacro {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜}
    {F : ThreeBlockFrame P0 P1 P2} (I : FrameId F)
    (G01p G01m G12p G12m G02p G02m : Matrix (Fin d) (Fin d) 𝕜) where
  e01 : ExtractedEdge F .e01 G01p G01m
  e12 : ExtractedEdge F .e12 G12p G12m
  e02 : ExtractedEdge F .e02 G02p G02m
  hU1 : (I.mat01 (F.edgeW .e01 G01p G01m))ᴴ * I.mat01 (F.edgeW .e01 G01p G01m) = 1
  hU2 : I.mat01 (F.edgeW .e01 G01p G01m) * (I.mat01 (F.edgeW .e01 G01p G01m))ᴴ = 1
  h12_eq : I.mat12 (F.edgeW .e12 G12p G12m) = I.mat01 (F.edgeW .e01 G01p G01m)
  h02_eq : I.mat02 (F.edgeW .e02 G02p G02m) = I.mat01 (F.edgeW .e01 G01p G01m)

/-- The identified `r × r` unitary matrix of an extracted macro. -/
@[expose] noncomputable def ExtractedMacro.mat {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P0 P1 P2 : Matrix (Fin d) (Fin d) 𝕜} {F : ThreeBlockFrame P0 P1 P2} {I : FrameId F}
    {G01p G01m G12p G12m G02p G02m : Matrix (Fin d) (Fin d) 𝕜}
    (_M : ExtractedMacro I G01p G01m G12p G12m G02p G02m) :
    Matrix (Fin I.r) (Fin I.r) 𝕜 :=
  I.mat01 (F.edgeW .e01 G01p G01m)

/-- A PSD realization `X` over `RCLike 𝕜` sharing the Hilbert-Schmidt Gram matrix of a canonical
3-block unitary compiler template family `(s, eval, tmpl)`. -/
structure TemplateRealization {ι Label : Type*} [Fintype ι] [DecidableEq ι]
    {m d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (s : ℝ) (eval : Label → Matrix (Fin m) (Fin m) ℂ) (tmpl : ι → Template Label)
    (G : Matrix ι ι ℝ) (X : ι → Matrix (Fin d) (Fin d) 𝕜) (pIdx : Fin 3 → ι) where
  hs : s ≠ 0
  hm : 0 < m
  hUnit : ∀ u, (eval u)ᴴ * eval u = 1 ∧ eval u * (eval u)ᴴ = 1
  hcan_gram : ∀ i j,
    (Template.toMatrix s eval (tmpl i) * Template.toMatrix s eval (tmpl j)).trace = (G i j : ℂ)
  hpsd : ∀ i, (X i).PosSemidef
  hgram : ∀ i j, (X i * X j).trace = (G i j : 𝕜)
  hpIdx : ∀ a, tmpl (pIdx a) = .P a

namespace TemplateRealization

variable {ι Label : Type*} [Fintype ι] [DecidableEq ι] {m d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
  {s : ℝ} {eval : Label → Matrix (Fin m) (Fin m) ℂ} {tmpl : ι → Template Label}
  {G : Matrix ι ι ℝ} {X : ι → Matrix (Fin d) (Fin d) 𝕜} {pIdx : Fin 3 → ι}

theorem trace_eq_zero_of_can_zero (R : TemplateRealization s eval tmpl G X pIdx)
    {i j : ι}
    (h0 : (Template.toMatrix s eval (tmpl i) * Template.toMatrix s eval (tmpl j)).trace = 0) :
    (X i * X j).trace = 0 := by
  have hG : G i j = 0 := Complex.ofReal_injective (by
    rw [← R.hcan_gram i j, h0, Complex.ofReal_zero])
  rw [R.hgram i j, hG, RCLike.ofReal_zero]

/-- The 3-block frame extracted from the diagonal projection indices `pIdx 0, pIdx 1, pIdx 2`. -/
@[expose] noncomputable def frame (R : TemplateRealization s eval tmpl G X pIdx) :
    ThreeBlockFrame (X (pIdx 0)) (X (pIdx 1)) (X (pIdx 2)) :=
  ThreeBlockFrame.mk' (R.hpsd (pIdx 0)) (R.hpsd (pIdx 1)) (R.hpsd (pIdx 2))
    (R.trace_eq_zero_of_can_zero (by
      rw [R.hpIdx, R.hpIdx]; exact Template.trace_toMatrix_P_orth s eval (by decide)))
    (R.trace_eq_zero_of_can_zero (by
      rw [R.hpIdx, R.hpIdx]; exact Template.trace_toMatrix_P_orth s eval (by decide)))
    (R.trace_eq_zero_of_can_zero (by
      rw [R.hpIdx, R.hpIdx]; exact Template.trace_toMatrix_P_orth s eval (by decide)))
    (fun h0 => by
      have htr := R.hgram (pIdx 0) (pIdx 0)
      rw [h0, Matrix.zero_mul, Matrix.trace_zero] at htr
      have hG0 : G (pIdx 0) (pIdx 0) = s ^ 2 * (m : ℝ) := Complex.ofReal_injective (by
        rw [← R.hcan_gram, R.hpIdx, Template.trace_toMatrix_P_self])
      rw [hG0] at htr
      have hreal : (0 : ℝ) = s ^ 2 * (m : ℝ) :=
        RCLike.ofReal_injective (by simpa only [RCLike.ofReal_zero] using htr)
      have hpos : (0 : ℝ) < s ^ 2 * (m : ℝ) :=
        mul_pos (sq_pos_of_ne_zero R.hs) (Nat.cast_pos.mpr R.hm)
      linarith)

theorem block_eq (R : TemplateRealization s eval tmpl G X pIdx) (a : Fin 3) :
    R.frame.block a = X (pIdx a) := by
  fin_cases a <;> rfl

theorem rel_transfer (R : TemplateRealization s eval tmpl G X pIdx) (c : ι → ℝ)
    (hcan : ∑ i : ι, (c i : ℂ) • Template.toMatrix s eval (tmpl i) = 0) :
    ∑ i : ι, (c i : 𝕜) • X i = 0 :=
  sum_smul_eq_zero_of_gram_eq (M := G) R.hcan_gram (fun i => (R.hpsd i).isHermitian) R.hgram hcan

private theorem sum_extend_by_zero {ι α M : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [AddCommGroup M] [Module ℝ M] (idx : α → ι) (val : α → ℝ) (hinj : Function.Injective idx)
    (f : ι → M) :
    ∑ x : ι, (if h : ∃ a : α, idx a = x then val h.choose else 0) • f x =
      ∑ a : α, val a • f (idx a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hex : ∃ a' : α, idx a' = idx a := ⟨a, rfl⟩
    simp only [dite_eq_left hex]
    rw [hinj hex.choose_spec]
  · intro x _ hx
    have hno : ¬ ∃ a : α, idx a = x := fun ⟨a, ha⟩ =>
      hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    simp only [dite_eq_right hno, zero_smul]

/-- Transfer any real linear relation indexed by an injective map `idx : α → ι`. -/
theorem transfer_sum (R : TemplateRealization s eval tmpl G X pIdx) {α : Type*} [Fintype α]
    (idx : α → ι) (val : α → ℝ) (hinj : Function.Injective idx)
    (hcan : ∑ a : α, (val a : ℂ) • Template.toMatrix s eval (tmpl (idx a)) = 0) :
    ∑ a : α, (val a : 𝕜) • X (idx a) = 0 := by
  classical
  let c : ι → ℝ := fun x => if h : ∃ a : α, idx a = x then val h.choose else 0
  have hcan' : ∑ x : ι, (c x : ℂ) • Template.toMatrix s eval (tmpl x) = 0 := by
    have h1 : ∀ x, (c x : ℂ) • Template.toMatrix s eval (tmpl x) =
        c x • Template.toMatrix s eval (tmpl x) := fun _ => rfl
    simp_rw [h1]
    rw [sum_extend_by_zero idx val hinj (fun x => Template.toMatrix s eval (tmpl x))]
    exact hcan
  have h0 := R.rel_transfer c hcan'
  have h1' : ∀ (a : ℝ) (Y : Matrix (Fin d) (Fin d) 𝕜), (a : 𝕜) • Y = a • Y := fun a Y => by
    ext p q; simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  simp_rw [h1'] at h0 ⊢
  rwa [sum_extend_by_zero idx val hinj X] at h0

private theorem image_vecCons {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (f : Fin n → α) :
    Finset.univ.image (Matrix.vecCons a f) = insert a (Finset.univ.image f) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

private theorem image_vecEmpty {α : Type*} [DecidableEq α] :
    (Finset.univ : Finset (Fin 0)).image (![] : Fin 0 → α) = ∅ := by
  ext x; simp

private theorem insert_empty_eq_singleton {α : Type*} [DecidableEq α] (a : α) :
    insert a (∅ : Finset α) = {a} := rfl

private theorem image_comp_vecCons {α β : Type*} [DecidableEq β] {n : ℕ}
    (h : α → β) (a : α) (f : Fin n → α) :
    Finset.univ.image (h ∘ Matrix.vecCons a f) = insert (h a) (Finset.univ.image (h ∘ f)) := by
  classical
  rw [← Finset.image_image, image_vecCons, Finset.image_insert, Finset.image_image]

private theorem image_comp_vecEmpty {α β : Type*} [DecidableEq β] (h : α → β) :
    (Finset.univ : Finset (Fin 0)).image (h ∘ (![] : Fin 0 → α)) = ∅ := by
  ext x; simp

private theorem injective_of_card_image {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (hcard : (Finset.univ.image f).card = n) : Function.Injective f := by
  intro a b hab
  have hcard' : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
    rw [hcard, Finset.card_fin]
  exact Finset.injOn_of_card_image_eq hcard' (Finset.mem_univ a) (Finset.mem_univ b) hab

/-- Generic edge gadget extraction from a `TemplateRealization`. -/
theorem extract_edge (R : TemplateRealization s eval tmpl G X pIdx)
    (iGp iGm iHp iHm : ι) (e : Edge3) (u : Label)
    (hcard6 : ({iGp, iGm, iHp, iHm, pIdx e.src, pIdx e.dst} : Finset ι).card = 6)
    (hGp : tmpl iGp = .G e true u) (hGm : tmpl iGm = .G e false u)
    (hHp : tmpl iHp = .H e true u) (hHm : tmpl iHm = .H e false u) :
    ExtractedEdge R.frame e (X iGp) (X iGm) := by
  let f6 : Fin 6 → ι := ![iGp, iGm, iHp, iHm, pIdx e.src, pIdx e.dst]
  have hf6_inj : Function.Injective f6 := injective_of_card_image f6 (by
    simpa only [f6, image_vecCons, image_vecEmpty, insert_empty_eq_singleton] using hcard6)
  have htr6 (a0 a1 a2 a3 a4 a5 : ℝ)
      (hcan : (a0 : ℂ) • Template.toMatrix s eval (.G e true u) +
        (a1 : ℂ) • Template.toMatrix s eval (.G e false u) +
        (a2 : ℂ) • Template.toMatrix s eval (.H e true u) +
        (a3 : ℂ) • Template.toMatrix s eval (.H e false u) +
        (a4 : ℂ) • Template.toMatrix s eval (.P e.src) +
        (a5 : ℂ) • Template.toMatrix s eval (.P e.dst) = 0) :
      (a0 : 𝕜) • X iGp + (a1 : 𝕜) • X iGm + (a2 : 𝕜) • X iHp + (a3 : 𝕜) • X iHm +
        (a4 : 𝕜) • R.frame.block e.src + (a5 : 𝕜) • R.frame.block e.dst = 0 := by
    have h0 := R.transfer_sum f6 ![a0, a1, a2, a3, a4, a5] hf6_inj (by
      rw [Fin.sum_univ_six]
      simp only [f6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hGp, hGm, hHp, hHm, R.hpIdx]
      simpa only [add_assoc] using hcan)
    rw [Fin.sum_univ_six] at h0
    simp only [f6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    rw [R.block_eq, R.block_eq]
    simpa only [add_assoc] using h0
  have hpair (a0 a1 a2 a3 c0 : ℝ)
      (hcan : (a0 : ℂ) • Template.toMatrix s eval (.G e true u) +
        (a1 : ℂ) • Template.toMatrix s eval (.G e false u) +
        (a2 : ℂ) • Template.toMatrix s eval (.H e true u) +
        (a3 : ℂ) • Template.toMatrix s eval (.H e false u) =
        (c0 : ℂ) • (Template.toMatrix s eval (.P e.src) + Template.toMatrix s eval (.P e.dst))) :
      (a0 : 𝕜) • X iGp + (a1 : 𝕜) • X iGm + (a2 : 𝕜) • X iHp + (a3 : 𝕜) • X iHm =
        (c0 : 𝕜) • (R.frame.block e.src + R.frame.block e.dst) := by
    have h := htr6 a0 a1 a2 a3 (-c0) (-c0) (by
      ext p q
      have h' := congrFun (congrFun hcan p) q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Complex.ofReal_neg] at h' ⊢
      linear_combination h')
    ext p q
    have h' := congrFun (congrFun h p) q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      RCLike.ofReal_neg] at h' ⊢
    linear_combination h'
  have hGsum : X iGp + X iGm = (2 : 𝕜) • (R.frame.block e.src + R.frame.block e.dst) := by
    have h := hpair 1 1 0 0 2 (by
      simpa only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, one_smul,
        zero_smul, add_zero] using Template.toMatrix_G_add s eval e u)
    simpa only [RCLike.ofReal_one, RCLike.ofReal_zero, RCLike.ofReal_ofNat, one_smul, zero_smul,
      add_zero] using h
  have hHsum : X iHp + X iHm = (5 : 𝕜) • (R.frame.block e.src + R.frame.block e.dst) := by
    have h := hpair 0 0 1 1 5 (by
      simpa only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, one_smul,
        zero_smul, zero_add] using Template.toMatrix_H_add s eval e u)
    simpa only [RCLike.ofReal_one, RCLike.ofReal_zero, RCLike.ofReal_ofNat, one_smul, zero_smul,
      zero_add] using h
  have hPyth : X iHp - X iHm =
      (3 : 𝕜) • (R.frame.block e.src - R.frame.block e.dst) + (2 : 𝕜) • (X iGp - X iGm) := by
    have h := htr6 (-2) 2 1 (-1) (-3) 3 (by
      have hsub := Template.toMatrix_H_sub s eval e u
      ext p q
      have h' := congrFun (congrFun hsub p) q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at h' ⊢
      push_cast at h' ⊢; linear_combination h')
    ext p q
    have h' := congrFun (congrFun h p) q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, RCLike.ofReal_one, RCLike.ofReal_neg, RCLike.ofReal_ofNat] at h' ⊢
    linear_combination h'
  have hGorth : (X iGp * X iGm).trace = 0 := R.trace_eq_zero_of_can_zero (by
    rw [hGp, hGm]; exact Template.trace_toMatrix_G_orth s e u (R.hUnit u).2)
  have hHorth : (X iHp * X iHm).trace = 0 := R.trace_eq_zero_of_can_zero (by
    rw [hHp, hHm]; exact Template.trace_toMatrix_H_orth s e u (R.hUnit u).2)
  have hex := R.frame.extract_unitary_gadget e (R.hpsd iGp) (R.hpsd iGm) (R.hpsd iHp) (R.hpsd iHm)
    hGsum hGorth hHsum hHorth hPyth
  exact ⟨hex.1, hex.2.1, hGsum, hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1,
    hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2⟩

/-- Generic Schur-gadget multiplication extraction from a `TemplateRealization`. -/
theorem extract_Q (R : TemplateRealization s eval tmpl G X pIdx)
    (iQ i01p i01m i12p i12m i02p i02m : ι)
    {u01 u12 u02 : Label} {s01 s12 s02 : Bool}
    (hcard10 : ({iQ, pIdx 0, pIdx 1, pIdx 2, i01p, i01m, i12p, i12m, i02p, i02m} :
      Finset ι).card = 10)
    (hQ : tmpl iQ = .Q u01 u12 u02 s01 s12 s02)
    (h01p : tmpl i01p = .G .e01 true u01) (h01m : tmpl i01m = .G .e01 false u01)
    (h12p : tmpl i12p = .G .e12 true u12) (h12m : tmpl i12m = .G .e12 false u12)
    (h02p : tmpl i02p = .G .e02 true u02) (h02m : tmpl i02m = .G .e02 false u02)
    (e01 : ExtractedEdge R.frame .e01 (X i01p) (X i01m))
    (e12 : ExtractedEdge R.frame .e12 (X i12p) (X i12m))
    (e02 : ExtractedEdge R.frame .e02 (X i02p) (X i02m)) :
    (((signValR s01 : ℝ) : 𝕜) • R.frame.edgeW .e01 (X i01p) (X i01m)) *
      (((signValR s12 : ℝ) : 𝕜) • R.frame.edgeW .e12 (X i12p) (X i12m)) =
      ((signValR s02 : ℝ) : 𝕜) • R.frame.edgeW .e02 (X i02p) (X i02m) := by
  let f10 : Fin 10 → ι := ![iQ, pIdx 0, pIdx 1, pIdx 2, i01p, i01m, i12p, i12m, i02p, i02m]
  let val10 : Fin 10 → ℝ := ![2, -2, -2, -2, -signValR s01, signValR s01,
    -signValR s12, signValR s12, -signValR s02, signValR s02]
  have hf10_inj : Function.Injective f10 := injective_of_card_image f10 (by
    simpa only [f10, image_vecCons, image_vecEmpty, insert_empty_eq_singleton] using hcard10)
  have h0 := R.transfer_sum f10 val10 hf10_inj (by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [f10, val10, Matrix.cons_val_zero, Matrix.cons_val_succ,
      hQ, h01p, h01m, h12p, h12m, h02p, h02m, R.hpIdx]
    have h2Q := Template.toMatrix_two_smul_Q s eval u01 u12 u02 s01 s12 s02
    ext p q
    have h := congrFun (congrFun h2Q p) q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, signValC] at h ⊢
    push_cast at h ⊢; linear_combination h)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one] at h0
  simp only [f10, val10, Matrix.cons_val_zero, Matrix.cons_val_succ] at h0
  have hQeq : (2 : 𝕜) • X iQ =
      (2 : 𝕜) • (X (pIdx 0) + X (pIdx 1) + X (pIdx 2)) +
      ((signValR s01 : ℝ) : 𝕜) • (X i01p - X i01m) +
      ((signValR s12 : ℝ) : 𝕜) • (X i12p - X i12m) +
      ((signValR s02 : ℝ) : 𝕜) • (X i02p - X i02m) := by
    ext p q
    have h := congrFun (congrFun h0 p) q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, RCLike.ofReal_neg, RCLike.ofReal_ofNat] at h ⊢
    linear_combination h
  exact R.frame.mul_of_schur_gadget e01.hL e01.hR' e01.hU e12.hL e12.hR' e02.hL e02.hR'
    (R.hpsd iQ) e01.hR e12.hR e02.hR hQeq

/-- Transfer a signed `Q` gadget directly to identified `r × r` frame matrices. -/
theorem mul_from_Q_signed (R : TemplateRealization s eval tmpl G X pIdx) (I : FrameId R.frame)
    (iQ i01p i01m i12p i12m i02p i02m : ι)
    {u01 u12 u02 : Label} {s01 s12 s02 : Bool}
    (hcard10 : ({iQ, pIdx 0, pIdx 1, pIdx 2, i01p, i01m, i12p, i12m, i02p, i02m} :
      Finset ι).card = 10)
    (hQ : tmpl iQ = .Q u01 u12 u02 s01 s12 s02)
    (h01p : tmpl i01p = .G .e01 true u01) (h01m : tmpl i01m = .G .e01 false u01)
    (h12p : tmpl i12p = .G .e12 true u12) (h12m : tmpl i12m = .G .e12 false u12)
    (h02p : tmpl i02p = .G .e02 true u02) (h02m : tmpl i02m = .G .e02 false u02)
    (e01 : ExtractedEdge R.frame .e01 (X i01p) (X i01m))
    (e12 : ExtractedEdge R.frame .e12 (X i12p) (X i12m))
    (e02 : ExtractedEdge R.frame .e02 (X i02p) (X i02m)) :
    (((signValR s01 : ℝ) : 𝕜) • I.mat01 (R.frame.edgeW .e01 (X i01p) (X i01m))) *
      (((signValR s12 : ℝ) : 𝕜) • I.mat12 (R.frame.edgeW .e12 (X i12p) (X i12m))) =
      ((signValR s02 : ℝ) : 𝕜) • I.mat02 (R.frame.edgeW .e02 (X i02p) (X i02m)) :=
  I.mat01_mul_mat12_eq_mat02 e01.hR'
    (R.extract_Q iQ i01p i01m i12p i12m i02p i02m hcard10 hQ h01p h01m h12p h12m h02p h02m
      e01 e12 e02)

/-- Transfer a positive `(true, true, true)` `Q` gadget to `I.mat01 * I.mat12 = I.mat02`. -/
theorem mul_from_Q (R : TemplateRealization s eval tmpl G X pIdx) (I : FrameId R.frame)
    (iQ i01p i01m i12p i12m i02p i02m : ι) {u01 u12 u02 : Label}
    (hcard10 : ({iQ, pIdx 0, pIdx 1, pIdx 2, i01p, i01m, i12p, i12m, i02p, i02m} :
      Finset ι).card = 10)
    (hQ : tmpl iQ = .Q u01 u12 u02 true true true)
    (h01p : tmpl i01p = .G .e01 true u01) (h01m : tmpl i01m = .G .e01 false u01)
    (h12p : tmpl i12p = .G .e12 true u12) (h12m : tmpl i12m = .G .e12 false u12)
    (h02p : tmpl i02p = .G .e02 true u02) (h02m : tmpl i02m = .G .e02 false u02)
    (e01 : ExtractedEdge R.frame .e01 (X i01p) (X i01m))
    (e12 : ExtractedEdge R.frame .e12 (X i12p) (X i12m))
    (e02 : ExtractedEdge R.frame .e02 (X i02p) (X i02m)) :
    I.mat01 (R.frame.edgeW .e01 (X i01p) (X i01m)) *
      I.mat12 (R.frame.edgeW .e12 (X i12p) (X i12m)) =
      I.mat02 (R.frame.edgeW .e02 (X i02p) (X i02m)) := by
  simpa only [signValR, ↓reduceIte, RCLike.ofReal_one, one_smul] using
    R.mul_from_Q_signed I iQ i01p i01m i12p i12m i02p i02m hcard10 hQ h01p h01m h12p h12m
      h02p h02m e01 e12 e02

/-- Transfer a positive `Q` gadget between three `ExtractedMacro`s directly to
`m01.mat * m12.mat = m02.mat`. -/
theorem mul_from_Q_macro (R : TemplateRealization s eval tmpl G X pIdx) (I : FrameId R.frame)
    (iQ : ι) {f01 f12 f02 : MacroSlot → ι} {u01 u12 u02 : Label}
    (hcard10 : ({iQ, pIdx 0, pIdx 1, pIdx 2,
      f01 (.edge .e01 .Gp), f01 (.edge .e01 .Gm),
      f12 (.edge .e12 .Gp), f12 (.edge .e12 .Gm),
      f02 (.edge .e02 .Gp), f02 (.edge .e02 .Gm)} : Finset ι).card = 10)
    (hQ : tmpl iQ = .Q u01 u12 u02 true true true)
    (h01p : tmpl (f01 (.edge .e01 .Gp)) = .G .e01 true u01)
    (h01m : tmpl (f01 (.edge .e01 .Gm)) = .G .e01 false u01)
    (h12p : tmpl (f12 (.edge .e12 .Gp)) = .G .e12 true u12)
    (h12m : tmpl (f12 (.edge .e12 .Gm)) = .G .e12 false u12)
    (h02p : tmpl (f02 (.edge .e02 .Gp)) = .G .e02 true u02)
    (h02m : tmpl (f02 (.edge .e02 .Gm)) = .G .e02 false u02)
    (m01 : ExtractedMacro I (X (f01 (.edge .e01 .Gp))) (X (f01 (.edge .e01 .Gm)))
      (X (f01 (.edge .e12 .Gp))) (X (f01 (.edge .e12 .Gm)))
      (X (f01 (.edge .e02 .Gp))) (X (f01 (.edge .e02 .Gm))))
    (m12 : ExtractedMacro I (X (f12 (.edge .e01 .Gp))) (X (f12 (.edge .e01 .Gm)))
      (X (f12 (.edge .e12 .Gp))) (X (f12 (.edge .e12 .Gm)))
      (X (f12 (.edge .e02 .Gp))) (X (f12 (.edge .e02 .Gm))))
    (m02 : ExtractedMacro I (X (f02 (.edge .e01 .Gp))) (X (f02 (.edge .e01 .Gm)))
      (X (f02 (.edge .e12 .Gp))) (X (f02 (.edge .e12 .Gm)))
      (X (f02 (.edge .e02 .Gp))) (X (f02 (.edge .e02 .Gm)))) :
    m01.mat * m12.mat = m02.mat := by
  have hm := R.mul_from_Q I iQ (f01 (.edge .e01 .Gp)) (f01 (.edge .e01 .Gm))
    (f12 (.edge .e12 .Gp)) (f12 (.edge .e12 .Gm)) (f02 (.edge .e02 .Gp)) (f02 (.edge .e02 .Gm))
    hcard10 hQ h01p h01m h12p h12m h02p h02m m01.e01 m12.e12 m02.e02
  rwa [m12.h12_eq, m02.h02_eq] at hm

/-- Generic Full-Unitary Macro extraction producing an `ExtractedMacro` with aligned edge maps. -/
theorem extract_macro (R : TemplateRealization s eval tmpl G X pIdx)
    {idL u : Label} {jIdx : Edge3 → UnitarySlot → ι} {I : FrameId R.frame}
    (hI01 : I.mat01 (R.frame.edgeW .e01 (X (jIdx .e01 .Gp)) (X (jIdx .e01 .Gm))) = 1)
    (hI12 : I.mat12 (R.frame.edgeW .e12 (X (jIdx .e12 .Gp)) (X (jIdx .e12 .Gm))) = 1)
    (hJ_tmpl : ∀ e sl, tmpl (jIdx e sl) = slotTemplate e idL sl)
    (eJ01 : ExtractedEdge R.frame .e01 (X (jIdx .e01 .Gp)) (X (jIdx .e01 .Gm)))
    (eJ12 : ExtractedEdge R.frame .e12 (X (jIdx .e12 .Gp)) (X (jIdx .e12 .Gm)))
    (hp_inj : Function.Injective pIdx)
    (hJ_ne_P : ∀ e sl a, jIdx e sl ≠ pIdx a)
    (hJ_ne_GpGm : ∀ e, jIdx e .Gp ≠ jIdx e .Gm)
    (f : MacroSlot → ι)
    (htf : ∀ ms, tmpl (f ms) = macroTemplate idL u ms)
    (hneP : ∀ ms a, f ms ≠ pIdx a)
    (hneJ : ∀ ms e sl, f ms ≠ jIdx e sl)
    (hfinj : Function.Injective f) :
    ExtractedMacro I
      (X (f (.edge .e01 .Gp))) (X (f (.edge .e01 .Gm)))
      (X (f (.edge .e12 .Gp))) (X (f (.edge .e12 .Gm)))
      (X (f (.edge .e02 .Gp))) (X (f (.edge .e02 .Gm))) := by
  let g (e : Edge3) : Fin 3 ⊕ Bool ⊕ MacroSlot → ι :=
    Sum.elim pIdx (Sum.elim (fun b => jIdx e (if b then .Gp else .Gm)) f)
  have hg_inj (e : Edge3) : Function.Injective (g e) := by
    intro x y hxy
    rcases x with a | (b | ms) <;> rcases y with a' | (b' | ms')
    · exact congrArg Sum.inl (hp_inj hxy)
    · exact absurd hxy.symm (hJ_ne_P e _ a)
    · exact absurd hxy.symm (hneP ms' a)
    · exact absurd hxy (hJ_ne_P e _ a')
    · cases b <;> cases b'
      · rfl
      · exact absurd hxy.symm (hJ_ne_GpGm e)
      · exact absurd hxy (hJ_ne_GpGm e)
      · rfl
    · exact absurd hxy.symm (hneJ ms' e _)
    · exact absurd hxy (hneP ms a')
    · exact absurd hxy (hneJ ms e _)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hfinj hxy)
  have hcard_of {n : ℕ} (e : Edge3) (t : Fin n → Fin 3 ⊕ Bool ⊕ MacroSlot)
      (ht : Function.Injective t) : (Finset.univ.image (g e ∘ t)).card = n := by
    rw [Finset.card_image_of_injective _ ((hg_inj e).comp ht), Finset.card_univ, Fintype.card_fin]
  have hedge (e : Edge3) : ExtractedEdge R.frame e (X (f (.edge e .Gp))) (X (f (.edge e .Gm))) := by
    have hc6 := hcard_of e
      ![.inr (.inr (.edge e .Gp)), .inr (.inr (.edge e .Gm)),
        .inr (.inr (.edge e .Hp)), .inr (.inr (.edge e .Hm)),
        .inl e.src, .inl e.dst] (by cases e <;> decide)
    simp only [image_comp_vecCons, image_comp_vecEmpty, insert_empty_eq_singleton, g,
      Sum.elim_inl, Sum.elim_inr] at hc6
    exact R.extract_edge _ _ _ _ e u hc6 (htf _) (htf _) (htf _) (htf _)
  have e01 := hedge .e01
  have e12 := hedge .e12
  have e02 := hedge .e02
  have hm02 : I.mat01 (R.frame.edgeW .e01 (X (f (.edge .e01 .Gp))) (X (f (.edge .e01 .Gm)))) =
      I.mat02 (R.frame.edgeW .e02 (X (f (.edge .e02 .Gp))) (X (f (.edge .e02 .Gm)))) := by
    have hc10 := hcard_of .e12
      ![.inr (.inr .q01), .inl 0, .inl 1, .inl 2,
        .inr (.inr (.edge .e01 .Gp)), .inr (.inr (.edge .e01 .Gm)),
        .inr (.inl true), .inr (.inl false),
        .inr (.inr (.edge .e02 .Gp)), .inr (.inr (.edge .e02 .Gm))] (by decide)
    simp only [image_comp_vecCons, image_comp_vecEmpty, insert_empty_eq_singleton, g,
      Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true] at hc10
    have hm := R.mul_from_Q I (f .q01) (f (.edge .e01 .Gp)) (f (.edge .e01 .Gm))
      (jIdx .e12 .Gp) (jIdx .e12 .Gm) (f (.edge .e02 .Gp)) (f (.edge .e02 .Gm))
      hc10 (htf .q01) (htf _) (htf _) (hJ_tmpl .e12 .Gp) (hJ_tmpl .e12 .Gm) (htf _) (htf _)
      e01 eJ12 e02
    rwa [hI12, Matrix.mul_one] at hm
  have hm12 : I.mat12 (R.frame.edgeW .e12 (X (f (.edge .e12 .Gp))) (X (f (.edge .e12 .Gm)))) =
      I.mat02 (R.frame.edgeW .e02 (X (f (.edge .e02 .Gp))) (X (f (.edge .e02 .Gm)))) := by
    have hc10 := hcard_of .e01
      ![.inr (.inr .q12), .inl 0, .inl 1, .inl 2,
        .inr (.inl true), .inr (.inl false),
        .inr (.inr (.edge .e12 .Gp)), .inr (.inr (.edge .e12 .Gm)),
        .inr (.inr (.edge .e02 .Gp)), .inr (.inr (.edge .e02 .Gm))] (by decide)
    simp only [image_comp_vecCons, image_comp_vecEmpty, insert_empty_eq_singleton, g,
      Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true] at hc10
    have hm := R.mul_from_Q I (f .q12) (jIdx .e01 .Gp) (jIdx .e01 .Gm)
      (f (.edge .e12 .Gp)) (f (.edge .e12 .Gm)) (f (.edge .e02 .Gp)) (f (.edge .e02 .Gm))
      hc10 (htf .q12) (hJ_tmpl .e01 .Gp) (hJ_tmpl .e01 .Gm) (htf _) (htf _) (htf _) (htf _)
      eJ01 e12 e02
    rwa [hI01, Matrix.one_mul] at hm
  have hu := I.mat01_unitary e01.hL e01.hR' e01.hU e01.hV
  exact ⟨e01, e12, e02, hu.1, hu.2, hm12.trans hm02.symm, hm02.symm⟩

/-- Transfer any `n`-term real linear relation on edge `(0,1)` directly to `I.mat01`. -/
theorem extract_lin01 (R : TemplateRealization s eval tmpl G X pIdx) (I : FrameId R.frame)
    {n : ℕ} (gp gm : Fin n → ι) (u : Fin n → Label) (coeff : Fin n → ℝ)
    (hgp_inj : Function.Injective gp) (hgm_inj : Function.Injective gm)
    (hdisj : ∀ a b, gp a ≠ gm b)
    (hgp : ∀ a, tmpl (gp a) = .G .e01 true (u a))
    (hgm : ∀ a, tmpl (gm a) = .G .e01 false (u a))
    (e01 : ∀ a, ExtractedEdge R.frame .e01 (X (gp a)) (X (gm a)))
    (hEval : ∑ a : Fin n, (coeff a : ℂ) • eval (u a) = 0) :
    ∑ a : Fin n, (coeff a : 𝕜) • I.mat01 (R.frame.edgeW .e01 (X (gp a)) (X (gm a))) = 0 := by
  have hinj : Function.Injective (Sum.elim gp gm) := by
    intro x y hxy
    rcases x with a | a <;> rcases y with b | b
    · exact congrArg Sum.inl (hgp_inj hxy)
    · exact absurd hxy (hdisj a b)
    · exact absurd hxy.symm (hdisj b a)
    · exact congrArg Sum.inr (hgm_inj hxy)
  have hcan : ∑ x : Fin n ⊕ Fin n,
      ((Sum.elim coeff (fun a => -coeff a) x : ℝ) : ℂ) •
        Template.toMatrix s eval (tmpl (Sum.elim gp gm x)) = 0 := by
    rw [Fintype.sum_sum_type]
    have h1 := Template.toMatrix_G_sub_linear s eval .e01 coeff u hEval
    rw [← h1]
    simp only [Sum.elim_inl, Sum.elim_inr, hgp, hgm, Complex.ofReal_neg, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← smul_sub]
  have h0 := R.transfer_sum (Sum.elim gp gm) (Sum.elim coeff (fun a => -coeff a)) hinj hcan
  rw [Fintype.sum_sum_type] at h0
  have hX_lin : ∑ a : Fin n, (coeff a : 𝕜) • (X (gp a) - X (gm a)) = 0 := by
    simpa only [Sum.elim_inl, Sum.elim_inr, RCLike.ofReal_neg, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← smul_sub] using h0
  exact I.mat01_sum_eq_zero coeff (fun a => (e01 a).hR) (fun a => (e01 a).hL) (fun a => (e01 a).hR')
    hX_lin

end TemplateRealization

/-- Bundle of the three identity edge gadgets and product proof defining a `FrameId`. -/
structure ExtractedFrameId {d m : ℕ} {𝕜 : Type*} [RCLike 𝕜] {ι Label : Type*}
    [Fintype ι] [DecidableEq ι] {s : ℝ} {eval : Label → Matrix (Fin m) (Fin m) ℂ}
    {tmpl : ι → Template Label} {G : Matrix ι ι ℝ} {X : ι → Matrix (Fin d) (Fin d) 𝕜}
    {pIdx : Fin 3 → ι} (R : TemplateRealization s eval tmpl G X pIdx)
    (jIdx : Edge3 → UnitarySlot → ι) where
  eJ01 : ExtractedEdge R.frame .e01 (X (jIdx .e01 .Gp)) (X (jIdx .e01 .Gm))
  eJ12 : ExtractedEdge R.frame .e12 (X (jIdx .e12 .Gp)) (X (jIdx .e12 .Gm))
  eJ02 : ExtractedEdge R.frame .e02 (X (jIdx .e02 .Gp)) (X (jIdx .e02 .Gm))
  hJprod : R.frame.edgeW .e01 (X (jIdx .e01 .Gp)) (X (jIdx .e01 .Gm)) *
      R.frame.edgeW .e12 (X (jIdx .e12 .Gp)) (X (jIdx .e12 .Gm)) =
      R.frame.edgeW .e02 (X (jIdx .e02 .Gp)) (X (jIdx .e02 .Gm))

/-- Construct the canonical `FrameId` from an `ExtractedFrameId`. -/
@[expose] noncomputable def ExtractedFrameId.frameId {d m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {ι Label : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    {eval : Label → Matrix (Fin m) (Fin m) ℂ} {tmpl : ι → Template Label} {G : Matrix ι ι ℝ}
    {X : ι → Matrix (Fin d) (Fin d) 𝕜} {pIdx : Fin 3 → ι}
    {R : TemplateRealization s eval tmpl G X pIdx} {jIdx : Edge3 → UnitarySlot → ι}
    (EF : ExtractedFrameId R jIdx) : FrameId R.frame :=
  EF.eJ01.mkFrameId EF.eJ12 EF.eJ02 EF.hJprod

/-- Extract the canonical identity `FrameId` from the three `J` edge gadgets and `qJ`. -/
theorem TemplateRealization.extract_frameId {d m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {ι Label : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    {eval : Label → Matrix (Fin m) (Fin m) ℂ} {tmpl : ι → Template Label} {G : Matrix ι ι ℝ}
    {X : ι → Matrix (Fin d) (Fin d) 𝕜} {pIdx : Fin 3 → ι}
    (R : TemplateRealization s eval tmpl G X pIdx)
    {idL : Label} (jIdx : Edge3 → UnitarySlot → ι) (qJ : ι)
    (hJ_tmpl : ∀ e sl, tmpl (jIdx e sl) = slotTemplate e idL sl)
    (hqJ : tmpl qJ = .Q idL idL idL true true true)
    (hp_inj : Function.Injective pIdx)
    (hJ_inj : ∀ e1 sl1 e2 sl2, jIdx e1 sl1 = jIdx e2 sl2 → e1 = e2 ∧ sl1 = sl2)
    (hJ_ne_P : ∀ e sl a, jIdx e sl ≠ pIdx a)
    (hqJ_ne_P : ∀ a, qJ ≠ pIdx a)
    (hqJ_ne_J : ∀ e sl, qJ ≠ jIdx e sl) :
    ExtractedFrameId R jIdx := by
  let g : Fin 3 ⊕ (Edge3 × UnitarySlot) ⊕ Unit → ι :=
    Sum.elim pIdx (Sum.elim (fun p => jIdx p.1 p.2) (fun _ => qJ))
  have hg_inj : Function.Injective g := by
    intro x y hxy
    rcases x with a | (⟨e1, s1⟩ | ⟨⟩) <;> rcases y with a' | (⟨e2, s2⟩ | ⟨⟩)
    · exact congrArg Sum.inl (hp_inj hxy)
    · exact absurd hxy.symm (hJ_ne_P e2 s2 a)
    · exact absurd hxy.symm (hqJ_ne_P a)
    · exact absurd hxy (hJ_ne_P e1 s1 a')
    · obtain ⟨rfl, rfl⟩ := hJ_inj e1 s1 e2 s2 hxy; rfl
    · exact absurd hxy.symm (hqJ_ne_J e1 s1)
    · exact absurd hxy (hqJ_ne_P a')
    · exact absurd hxy (hqJ_ne_J e2 s2)
    · rfl
  have hcard_of {n : ℕ} (t : Fin n → Fin 3 ⊕ (Edge3 × UnitarySlot) ⊕ Unit)
      (ht : Function.Injective t) : (Finset.univ.image (g ∘ t)).card = n := by
    rw [Finset.card_image_of_injective _ (hg_inj.comp ht), Finset.card_univ, Fintype.card_fin]
  have hedge (e : Edge3) : ExtractedEdge R.frame e (X (jIdx e .Gp)) (X (jIdx e .Gm)) := by
    have hc6 := hcard_of
      ![.inr (.inl (e, .Gp)), .inr (.inl (e, .Gm)),
        .inr (.inl (e, .Hp)), .inr (.inl (e, .Hm)), .inl e.src, .inl e.dst]
      (by cases e <;> decide)
    simp only [image_comp_vecCons, image_comp_vecEmpty, insert_empty_eq_singleton, g,
      Sum.elim_inl, Sum.elim_inr] at hc6
    exact R.extract_edge _ _ _ _ e idL hc6 (hJ_tmpl e .Gp) (hJ_tmpl e .Gm)
      (hJ_tmpl e .Hp) (hJ_tmpl e .Hm)
  have eJ01 := hedge .e01
  have eJ12 := hedge .e12
  have eJ02 := hedge .e02
  have hc10 := hcard_of
    ![.inr (.inr ()), .inl 0, .inl 1, .inl 2,
      .inr (.inl (.e01, .Gp)), .inr (.inl (.e01, .Gm)),
      .inr (.inl (.e12, .Gp)), .inr (.inl (.e12, .Gm)),
      .inr (.inl (.e02, .Gp)), .inr (.inl (.e02, .Gm))] (by decide)
  simp only [image_comp_vecCons, image_comp_vecEmpty, insert_empty_eq_singleton, g,
    Sum.elim_inl, Sum.elim_inr] at hc10
  have hJprod : R.frame.edgeW .e01 (X (jIdx .e01 .Gp)) (X (jIdx .e01 .Gm)) *
      R.frame.edgeW .e12 (X (jIdx .e12 .Gp)) (X (jIdx .e12 .Gm)) =
      R.frame.edgeW .e02 (X (jIdx .e02 .Gp)) (X (jIdx .e02 .Gm)) := by
    simpa only [signValR, ↓reduceIte, RCLike.ofReal_one, one_smul] using
      R.extract_Q qJ (jIdx .e01 .Gp) (jIdx .e01 .Gm) (jIdx .e12 .Gp) (jIdx .e12 .Gm)
        (jIdx .e02 .Gp) (jIdx .e02 .Gm) hc10 hqJ (hJ_tmpl _ _) (hJ_tmpl _ _)
        (hJ_tmpl _ _) (hJ_tmpl _ _) (hJ_tmpl _ _) (hJ_tmpl _ _) eJ01 eJ12 eJ02
  exact ⟨eJ01, eJ12, eJ02, hJprod⟩

end Cslib.LinearAlgebra.CpsdRank
