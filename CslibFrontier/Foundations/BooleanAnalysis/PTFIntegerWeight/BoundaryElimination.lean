/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp-constant degree-`d` PTF integer weight lower bounds via boundary elimination

This module establishes the boundary-eliminated sharp-constant lower bound for degree-`d`
polynomial threshold functions (PTFs) on `n = 2 d k + 8 d` variables (`d ≥ 2`, `k = 2 ^ t ≥ 8`)
and its dummy-variable-padded extension to all integers `n ≥ 24 d`.

For every fixed `d ≥ 2` and `k = 2 ^ t ≥ 8`, we construct an explicit degree-`d` PTF on
`2 d k + 8 d` variables such that every real unit-margin degree-`d` PTF representation `q`
(`1 ≤ signVal (f x) * q x` everywhere) has a top-degree Fourier coefficient of magnitude at least
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d`, and every `{0, 1}ⁿ`-basis integer representation
`(a, θ)` has a top-degree monomial coefficient of magnitude at least
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2`. Together with Muroga's upper bound [Muroga1971], this
resolves the `log n` exponent gap left open by Podolskii (2009) and highlighted in [ODonnell2014].

## Main results

* `Cslib.BitString.exists_ptf_sharp_unitMargin_ge`: exact sharp-constant lower bound on
  `n = 2 * d * 2 ^ t + 8 * d` variables (`d ≥ 2`, `t ≥ 3`).
* `Cslib.BitString.exists_ptf_all_n_unitMargin_ge`: all-integer extension to every `n ≥ 24 * d`
  via dummy-variable padding from the largest power of `2` below `(n - 8 * d) / (2 * d)`.

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

section BoundaryElim

/-! ### Variable, feature, and row index types -/

/-- The `2 * d * 2 ^ t + 8 * d` Boolean variables of the boundary-elimination construction:
blocks `X` and `U` each have `d` slots consisting of a dual-rail boundary coordinate `0` and
`2 ^ t` un-doubled interior coordinates, and block `S` has `4` bits per slot. -/
private inductive VarB (d t : ℕ) : Type
  | x0 (s : Fin d) (rail : Bool)
  | xInt (s : Fin d) (i : Fin (2 ^ t))
  | u0 (s : Fin d) (rail : Bool)
  | uInt (s : Fin d) (i : Fin (2 ^ t))
  | sBit (s : Fin d) (j : Fin 4)
  deriving DecidableEq

/-- Explicit decomposition of `VarB d t` into finite sums and products. -/
private def varBEquivSum (d t : ℕ) :
    VarB d t ≃
      ((Fin d × Bool) ⊕ (Fin d × Fin (2 ^ t))) ⊕
      ((Fin d × Bool) ⊕ (Fin d × Fin (2 ^ t))) ⊕
      (Fin d × Fin 4) where
  toFun
    | .x0 s rail => Sum.inl (Sum.inl (s, rail))
    | .xInt s i => Sum.inl (Sum.inr (s, i))
    | .u0 s rail => Sum.inr (Sum.inl (Sum.inl (s, rail)))
    | .uInt s i => Sum.inr (Sum.inl (Sum.inr (s, i)))
    | .sBit s j => Sum.inr (Sum.inr (s, j))
  invFun
    | Sum.inl (Sum.inl (s, rail)) => .x0 s rail
    | Sum.inl (Sum.inr (s, i)) => .xInt s i
    | Sum.inr (Sum.inl (Sum.inl (s, rail))) => .u0 s rail
    | Sum.inr (Sum.inl (Sum.inr (s, i))) => .uInt s i
    | Sum.inr (Sum.inr (s, j)) => .sBit s j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with (⟨s, rail⟩ | ⟨s, i⟩) | ((⟨s, rail⟩ | ⟨s, i⟩) | ⟨s, j⟩) <;> rfl

private instance (d t : ℕ) : Fintype (VarB d t) :=
  Fintype.ofEquiv _ (varBEquivSum d t).symm

private theorem card_varB (d t : ℕ) :
    Fintype.card (VarB d t) = 2 * d * 2 ^ t + 8 * d := by
  rw [Fintype.card_congr (varBEquivSum d t)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

private noncomputable def varBEquivFin (d t : ℕ) :
    VarB d t ≃ Fin (2 * d * 2 ^ t + 8 * d) :=
  Fintype.equivFinOfCardEq (card_varB d t)

/-- Feature tuple index `{0, 1, ..., 2 ^ t} ^ d`, with `none` representing boundary coordinate `0`
and `some i` representing interior coordinate `i + 1`. -/
private abbrev Idx (d t : ℕ) := Fin d → Option (Fin (2 ^ t))

/-- Interior tuple index `{1, ..., 2 ^ t} ^ d`. -/
private abbrev IntIdx (d t : ℕ) := Fin d → Fin (2 ^ t)

/-- Embed an interior tuple into `Idx d t`. -/
private def intEmbed {d t : ℕ} (a : IntIdx d t) : Idx d t :=
  fun s => some (a s)

/-- Boundary tuple index: tuples in `Idx d t` having at least one `none` coordinate. -/
private abbrev BdyIdx (d t : ℕ) := {q : Idx d t // ∃ s : Fin d, q s = none}

/-- Partition `Idx d t` into boundary and interior tuples. -/
private def eIdx (d t : ℕ) : Idx d t ≃ BdyIdx d t ⊕ IntIdx d t where
  toFun q :=
    if h : ∃ s : Fin d, q s = none then
      Sum.inl ⟨q, h⟩
    else
      Sum.inr fun s =>
        Option.get (q s) (Option.isSome_iff_ne_none.2 fun hq => h ⟨s, hq⟩)
  invFun
    | Sum.inl p => p.val
    | Sum.inr a => intEmbed a
  left_inv q := by
    by_cases h : ∃ s : Fin d, q s = none
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      funext s
      exact Option.some_get _
  right_inv x := by
    rcases x with ⟨q, hq⟩ | a
    · simp only [hq, ↓reduceDIte]
    · have hnot : ¬ ∃ s : Fin d, intEmbed a s = none := by
        rintro ⟨s, hs⟩
        exact Option.some_ne_none (a s) hs
      simp only [hnot, ↓reduceDIte]
      rfl

private theorem eIdx_bdy {d t : ℕ} (p : BdyIdx d t) : eIdx d t p.val = Sum.inl p := by
  exact (eIdx d t).apply_symm_apply (Sum.inl p)

private theorem eIdx_int {d t : ℕ} (a : IntIdx d t) : eIdx d t (intEmbed a) = Sum.inr a := by
  exact (eIdx d t).apply_symm_apply (Sum.inr a)

private theorem sum_idx_eq_sum_bdy_add_sum_int {d t : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Idx d t → β) :
    ∑ q : Idx d t, f q = (∑ p : BdyIdx d t, f p.val) + ∑ a : IntIdx d t, f (intEmbed a) := by
  rw [← (eIdx d t).symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- Number of interior tuples `M = (2 ^ t) ^ d`. -/
private abbrev M (d t : ℕ) : ℕ := (2 ^ t) ^ d

private theorem M_pos (d t : ℕ) : 0 < M d t :=
  pow_pos (pow_pos (by norm_num) t) d

private noncomputable def eInt (d t : ℕ) : Fin (M d t) ≃ IntIdx d t :=
  (Fintype.equivFinOfCardEq (by simp only [M, Fintype.card_fun, Fintype.card_fin])).symm

private def zeroM (d t : ℕ) : Fin (M d t) := ⟨0, M_pos d t⟩

private def lastM (d t : ℕ) : Fin (M d t) :=
  ⟨M d t - 1, Nat.sub_lt (M_pos d t) zero_lt_one⟩

private def succM {d t : ℕ} (i : Fin (M d t)) : Fin (M d t) :=
  if h : i.val + 1 < M d t then ⟨i.val + 1, h⟩ else zeroM d t

private def predM {d t : ℕ} (i : Fin (M d t)) : Fin (M d t) :=
  if h : i.val = 0 then lastM d t else ⟨i.val - 1, by omega⟩

private theorem succM_predM {d t : ℕ} (i : Fin (M d t)) : succM (predM i) = i := by
  have hM := M_pos d t
  by_cases h : i.val = 0
  · simp only [predM, h, ↓reduceDIte, succM, lastM]
    have hnot : ¬ (M d t - 1 + 1 < M d t) := by omega
    simp only [hnot, ↓reduceDIte]
    ext
    exact h.symm
  · simp only [predM, h, ↓reduceDIte, succM]
    have hlt : i.val - 1 + 1 < M d t := by omega
    simp only [hlt, ↓reduceDIte]
    ext
    simp only
    omega


private theorem succM_lastM (d t : ℕ) : succM (lastM d t) = zeroM d t := by
  have hM := M_pos d t
  simp only [succM, lastM]
  have hnot : ¬ (M d t - 1 + 1 < M d t) := by omega
  simp only [hnot, ↓reduceDIte]

private theorem apply_succM_eq_upperShift {d t : ℕ} (v : Fin (M d t) → ℚ) (j : Fin (M d t)) :
    v (succM j) =
      (upperShiftMatrix ℚ (M d t)).mulVec v j + if j = lastM d t then v (zeroM d t) else 0 := by
  rw [upperShiftMatrix_mulVec]
  have hM := M_pos d t
  by_cases h : j.val + 1 < M d t
  · have hne : j ≠ lastM d t := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [lastM] at hv
      omega
    simp only [succM, h, ↓reduceDIte, hne, ↓reduceIte, add_zero]
  · have heq : j = lastM d t := by
      ext
      simp only [lastM]
      omega
    simp only [succM, h, ↓reduceDIte]
    rw [heq]
    simp only [↓reduceIte, zero_add]

/-- Column index of the feature vector `Φ(Z)`: `X`-monomials, `U`-monomials, and `S`-feature. -/
private abbrev ColB (d t : ℕ) := Idx d t ⊕ Idx d t ⊕ Unit

/-- Row index of the linear system `A`: `2 |∂|` boundary rows, `M` top interior rows,
`M` bottom interior rows, and `1` cyclic-break row. -/
private inductive RowB (d t : ℕ) : Type
  | bdy (p : BdyIdx d t) (sign : Bool)
  | top (r : Fin (M d t))
  | bot (r : Fin (M d t))
  | cyc
  deriving DecidableEq

private def rowBEquivSum (d t : ℕ) :
    RowB d t ≃ (BdyIdx d t × Bool) ⊕ Fin (M d t) ⊕ Fin (M d t) ⊕ Unit where
  toFun
    | .bdy p s => Sum.inl (p, s)
    | .top r => Sum.inr (Sum.inl r)
    | .bot r => Sum.inr (Sum.inr (Sum.inl r))
    | .cyc => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (p, s) => .bdy p s
    | Sum.inr (Sum.inl r) => .top r
    | Sum.inr (Sum.inr (Sum.inl r)) => .bot r
    | Sum.inr (Sum.inr (Sum.inr ())) => .cyc
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨p, s⟩ | (r | (r | ⟨⟩)) <;> rfl

private instance (d t : ℕ) : Fintype (RowB d t) :=
  Fintype.ofEquiv _ (rowBEquivSum d t).symm

private noncomputable def eRowCol (d t : ℕ) : RowB d t ≃ ColB d t := by
  refine Fintype.equivOfCardEq ?_
  have hIdx : Fintype.card (Idx d t) = Fintype.card (BdyIdx d t) + M d t := by
    rw [Fintype.card_congr (eIdx d t), Fintype.card_sum, ← Fintype.card_congr (eInt d t),
      Fintype.card_fin]
  rw [Fintype.card_congr (rowBEquivSum d t)]
  simp only [ColB, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit, hIdx]
  ring

/-- The distinguished target column `u_{lastM}` corresponding to a single un-doubled monomial. -/
private noncomputable def targetCol (d t : ℕ) : ColB d t :=
  Sum.inr (Sum.inl (intEmbed (eInt d t (lastM d t))))

/-- The `d`-element set of un-doubled `U`-variables whose character equals `Φ(Z)_{targetCol}`. -/
private noncomputable def targetSet (d t : ℕ) : Finset (VarB d t) :=
  Finset.univ.image fun s : Fin d => VarB.uInt s (eInt d t (lastM d t) s)

private theorem card_targetSet (d t : ℕ) : #(targetSet d t) = d := by
  rw [targetSet, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro s₁ s₂ h
    cases h
    rfl

/-! ### Kronecker product and 1D basis transformation -/

/-- `d`-fold Kronecker product of a rectangular matrix over `ℚ`. -/
private def kronDRect {α β : Type*} (d : ℕ) (K : Matrix α β ℚ) :
    Matrix (Fin d → α) (Fin d → β) ℚ :=
  fun p q => ∏ s : Fin d, K (p s) (q s)

private theorem kronDRect_mul {α β γ : Type*} [Fintype β] (d : ℕ)
    (K₁ : Matrix α β ℚ) (K₂ : Matrix β γ ℚ) :
    kronDRect d K₁ * kronDRect d K₂ = kronDRect d (K₁ * K₂) := by
  ext p q
  simp only [Matrix.mul_apply, kronDRect, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun s b => K₁ (p s) b * K₂ b (q s)).symm

private theorem kronDRect_one {α : Type*} [DecidableEq α] (d : ℕ) :
    kronDRect d (1 : Matrix α α ℚ) = 1 := by
  ext p q
  simp only [kronDRect, Matrix.one_apply]
  by_cases h : p = q
  · subst h
    simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [h, ↓reduceIte]
    have hex : ∃ s : Fin d, p s ≠ q s := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨s, hs⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])

/-- 1D realizable boundary/unit vectors `v_0 = (-1, 1, ..., 1)` and `v_a = (+1, 2 e_a - 1)`. -/
private def vVec (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => -1
  | none, some _ => 1
  | some _, none => 1
  | some a, some j => if j = a then 1 else -1

/-- 1D realizable Sylvester–Hadamard row vectors `h_a = (0, (H_k)_{a, :})`. -/
private def hVec (t : ℕ) : Matrix (Fin (2 ^ t)) (Option (Fin (2 ^ t))) ℚ
  | _, none => 0
  | a, some j => (Matrix.sylvesterHadamard ℤ t a j : ℚ)

private theorem hVec_pm_one (t : ℕ) (a j : Fin (2 ^ t)) :
    hVec t a (some j) = 1 ∨ hVec t a (some j) = -1 := by
  rcases Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℤ t a j with h | h
  · left; simp only [hVec, h, Int.cast_one]
  · right; simp only [hVec, h, Int.cast_neg, Int.cast_one]

/-- Matrix of `L_{k+1}^{-1}` on `Option (Fin (2 ^ t))`. -/
private def LInvMat (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => -1
  | none, some _ => (2 : ℚ)⁻¹
  | some _, none => 0
  | some a, some b => if a = b then (2 : ℚ)⁻¹ else 0

/-- Matrix `M_1 = V * L_{k+1}^{-1}` on `Option (Fin (2 ^ t))`. -/
private def M1 (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => 1
  | none, some _ => 0
  | some _, none => -1
  | some a, some b => if a = b then 1 else 0

/-- Explicit inverse `M_1^{-1}` of `M_1`. -/
private def M1Inv (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 1
  | some a, some b => if a = b then 1 else 0

private theorem vVec_mul_LInvMat (t : ℕ) : vVec t * LInvMat t = M1 t := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [vVec, LInvMat, M1, mul_zero, Finset.sum_const_zero, add_zero]
      ring
    | some j =>
      simp only [vVec, LInvMat, M1, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
  | some i =>
    cases b with
    | none =>
      simp only [vVec, LInvMat, M1, mul_zero, Finset.sum_const_zero, add_zero]
      ring
    | some j =>
      simp only [vVec, LInvMat, M1, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        ring

private theorem M1_mul_M1Inv (t : ℕ) : M1 t * M1Inv t = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [M1, M1Inv, Finset.sum_const_zero, add_zero, mul_one, ↓reduceIte]
    | some j =>
      simp only [M1, M1Inv, zero_mul, Finset.sum_const_zero, add_zero, mul_zero,
        reduceCtorEq, ↓reduceIte]
  | some i =>
    cases b with
    | none =>
      simp only [M1, M1Inv, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, reduceCtorEq]
      ring
    | some j =>
      simp only [M1, M1Inv, mul_zero, zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Option.some.injEq]

private theorem hVec_mul_LInvMat (t : ℕ) (a : Fin (2 ^ t)) (b : Option (Fin (2 ^ t))) :
    (hVec t * LInvMat t) a b =
      match b with
      | none => 0
      | some j => (2 : ℚ)⁻¹ * (Matrix.sylvesterHadamard ℤ t a j : ℚ) := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases b with
  | none =>
    simp only [hVec, LInvMat, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  | some j =>
    simp only [hVec, LInvMat, zero_mul, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring

private theorem kronD_M1_bdy_int {d t : ℕ} (p : BdyIdx d t) (a : IntIdx d t) :
    kronDRect d (M1 t) p.val (intEmbed a) = 0 := by
  obtain ⟨s, hs⟩ := p.property
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, intEmbed, M1])

private theorem kronD_M1_int_int {d t : ℕ} (a b : IntIdx d t) :
    kronDRect d (M1 t) (intEmbed a) (intEmbed b) = if a = b then 1 else 0 := by
  simp only [kronDRect, intEmbed, M1]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [h, ↓reduceIte]
    have hex : ∃ s : Fin d, a s ≠ b s := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨s, hs⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem kronD_LInvMat_int_bdy {d t : ℕ} (a : IntIdx d t) (p : BdyIdx d t) :
    kronDRect d (LInvMat t) (intEmbed a) p.val = 0 := by
  obtain ⟨s, hs⟩ := p.property
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, intEmbed, LInvMat])

private theorem kronD_LInvMat_int_int {d t : ℕ} (a b : IntIdx d t) :
    kronDRect d (LInvMat t) (intEmbed a) (intEmbed b) =
      if a = b then ((2 : ℚ) ^ d)⁻¹ else 0 := by
  simp only [kronDRect, intEmbed, LInvMat]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  · simp only [h, ↓reduceIte]
    have hex : ∃ s : Fin d, a s ≠ b s := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨s, hs⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem kronD_LInvMat_mulVec_int {d t : ℕ} (y : Idx d t → ℚ) (a : IntIdx d t) :
    (kronDRect d (LInvMat t)).mulVec y (intEmbed a) = ((2 : ℚ) ^ d)⁻¹ * y (intEmbed a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hbdy : ∑ p : BdyIdx d t, kronDRect d (LInvMat t) (intEmbed a) p.val * y p.val = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [kronD_LInvMat_int_bdy, zero_mul]
  rw [hbdy, zero_add]
  simp only [kronD_LInvMat_int_int, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-! ### Tensor Sylvester–Hadamard matrix `H_M = H_k^{\otimes d}` -/

/-- `M × M` tensor Sylvester–Hadamard matrix `H_M = H_{2^t}^{\otimes d}` over `ℚ`. -/
private noncomputable def HM (d t : ℕ) : Matrix (Fin (M d t)) (Fin (M d t)) ℚ :=
  fun i j => ∏ s : Fin d, (Matrix.sylvesterHadamard ℤ t (eInt d t i s) (eInt d t j s) : ℚ)

private theorem HM_entry_pm_one (d t : ℕ) (i j : Fin (M d t)) :
    HM d t i j = 1 ∨ HM d t i j = -1 := by
  have hprod : ∀ S : Finset (Fin d),
      (∏ s ∈ S, (Matrix.sylvesterHadamard ℤ t (eInt d t i s) (eInt d t j s) : ℚ)) = 1 ∨
      (∏ s ∈ S, (Matrix.sylvesterHadamard ℤ t (eInt d t i s) (eInt d t j s) : ℚ)) = -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact Or.inl Finset.prod_empty
    | insert s S hs ih =>
      rw [Finset.prod_insert hs]
      have hf := Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℤ t (eInt d t i s) (eInt d t j s)
      rcases hf with h1 | h1 <;> rcases ih with h2 | h2
      · left; simp only [h1, h2, Int.cast_one, mul_one]
      · right; simp only [h1, h2, Int.cast_one, one_mul]
      · right; simp only [h1, h2, Int.cast_neg, Int.cast_one, mul_one]
      · left; simp only [h1, h2, Int.cast_neg, Int.cast_one, neg_mul_neg, one_mul]
  exact hprod Finset.univ

private theorem HM_mul_HM (d t : ℕ) : HM d t * HM d t = (M d t : ℚ) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h1 :
      ∑ r : Fin (M d t), HM d t i r * HM d t r j =
      ∑ a : IntIdx d t,
        ∏ s : Fin d,
          (Matrix.sylvesterHadamard ℤ t (eInt d t i s) (a s) : ℚ) *
          (Matrix.sylvesterHadamard ℤ t (a s) (eInt d t j s) : ℚ) := by
    refine Fintype.sum_equiv (eInt d t) _ _ fun r => ?_
    simp only [HM, ← Finset.prod_mul_distrib]
  have h2 :
      ∑ a : IntIdx d t,
        ∏ s : Fin d,
          (Matrix.sylvesterHadamard ℤ t (eInt d t i s) (a s) : ℚ) *
          (Matrix.sylvesterHadamard ℤ t (a s) (eInt d t j s) : ℚ) =
      ∏ s : Fin d,
        ∑ b : Fin (2 ^ t),
          (Matrix.sylvesterHadamard ℤ t (eInt d t i s) b : ℚ) *
          (Matrix.sylvesterHadamard ℤ t b (eInt d t j s) : ℚ) :=
    (Fintype.prod_sum fun s b =>
      (Matrix.sylvesterHadamard ℤ t (eInt d t i s) b : ℚ) *
        (Matrix.sylvesterHadamard ℤ t b (eInt d t j s) : ℚ)).symm
  rw [h1, h2]
  have h1D (a b : Fin (2 ^ t)) :
      ∑ c : Fin (2 ^ t),
        (Matrix.sylvesterHadamard ℤ t a c : ℚ) * (Matrix.sylvesterHadamard ℤ t c b : ℚ) =
        if a = b then (2 ^ t : ℚ) else 0 := by
    have hH := (Matrix.isHadamard_sylvesterHadamard ℤ t).conjTranspose_mul
    have hab := congrArg (fun X : Matrix _ _ ℤ => (X a b : ℚ)) hH
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      show ∀ c, Matrix.sylvesterHadamard ℤ t c a = Matrix.sylvesterHadamard ℤ t a c from fun c =>
        congrFun (congrFun (Matrix.transpose_sylvesterHadamard ℤ t) a) c,
      Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, Int.cast_sum, Int.cast_mul] at hab
    rw [hab]
    split_ifs <;> simp
  simp only [h1D]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one,
      M, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte, mul_zero]
    have hne : eInt d t i ≠ eInt d t j := fun h => hij ((eInt d t).injective h)
    have hex : ∃ s : Fin d, eInt d t i s ≠ eInt d t j s := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨s, hs⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem kronDRect_hVec_LInvMat_mulVec {d t : ℕ} (y : Idx d t → ℚ) (i : Fin (M d t)) :
    (kronDRect d (hVec t)).mulVec ((kronDRect d (LInvMat t)).mulVec y) (eInt d t i) =
      ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t), HM d t i j * y (intEmbed (eInt d t j)) := by
  rw [Matrix.mulVec_mulVec, kronDRect_mul]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hbdy : ∑ p : BdyIdx d t,
      kronDRect d (hVec t * LInvMat t) (eInt d t i) p.val * y p.val = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    obtain ⟨s, hs⟩ := p.property
    have h0 : kronDRect d (hVec t * LInvMat t) (eInt d t i) p.val = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hVec_mul_LInvMat, hs])
    rw [h0, zero_mul]
  rw [hbdy, zero_add]
  rw [← (eInt d t).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hent :
      kronDRect d (hVec t * LInvMat t) (eInt d t i) (intEmbed (eInt d t j)) =
        ((2 : ℚ) ^ d)⁻¹ * HM d t i j := by
    simp only [kronDRect, intEmbed, hVec_mul_LInvMat, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, HM]
  rw [hent, mul_assoc]

/-! ### Feature map `Φ` and single-input realization of `A` -/

/-- Rational sign of a Boolean bit: `false ↦ 1`, `true ↦ -1`. -/
private def sgnQ (b : Bool) : ℚ := if b then -1 else 1

private theorem sgnQ_cast (b : Bool) : (sgnQ b : ℝ) = signVal b := by
  cases b <;> simp only [sgnQ, signVal_true, signVal_false, ↓reduceIte, Bool.false_eq_true,
    Rat.cast_neg, Rat.cast_one]

private theorem sgnQ_xor (a b : Bool) : sgnQ (a ^^ b) = sgnQ a * sgnQ b := by
  cases a <;> cases b <;> norm_num [sgnQ]

/-- Slot-`s` feature vector for block `X` over `ℚ`. -/
private def xFeat {d t : ℕ} (Z : VarB d t → Bool) (s : Fin d) : Option (Fin (2 ^ t)) → ℚ
  | none => (sgnQ (Z (.x0 s false)) + sgnQ (Z (.x0 s true))) / 2
  | some i => sgnQ (Z (.xInt s i))

/-- Slot-`s` feature vector for block `U` over `ℚ`. -/
private def uFeat {d t : ℕ} (Z : VarB d t → Bool) (s : Fin d) : Option (Fin (2 ^ t)) → ℚ
  | none => (sgnQ (Z (.u0 s false)) + sgnQ (Z (.u0 s true))) / 2
  | some i => sgnQ (Z (.uInt s i))

/-- Slot-`s` average for block `S` over `ℚ`. -/
private def sBar {d t : ℕ} (Z : VarB d t → Bool) (s : Fin d) : ℚ :=
  (∑ j : Fin 4, sgnQ (Z (.sBit s j))) / 4

/-- Rational feature vector `Φ(Z)` indexed by `ColB d t`. -/
private def PhiQ {d t : ℕ} (Z : VarB d t → Bool) : ColB d t → ℚ
  | Sum.inl q => ∏ s : Fin d, xFeat Z s (q s)
  | Sum.inr (Sum.inl q) => ∏ s : Fin d, uFeat Z s (q s)
  | Sum.inr (Sum.inr ()) => ∏ s : Fin d, sBar Z s

/-- Real feature vector `Φ(Z)` obtained by casting `PhiQ` to `ℝ`. -/
private def PhiR {d t : ℕ} (Z : VarB d t → Bool) (j : ColB d t) : ℝ :=
  (PhiQ Z j : ℝ)

private theorem exists_int_two_pow_mul_PhiQ {d t : ℕ} (Z : VarB d t → Bool) (j : ColB d t) :
    ∃ m : ℤ, (2 : ℚ) ^ d * PhiQ Z j = m := by
  have hrail (a b : Bool) : ∃ m : ℤ, (sgnQ a + sgnQ b) / 2 = m := by
    cases a <;> cases b
    · exact ⟨1, by norm_num [sgnQ]⟩
    · exact ⟨0, by norm_num [sgnQ]⟩
    · exact ⟨0, by norm_num [sgnQ]⟩
    · exact ⟨-1, by norm_num [sgnQ]⟩
  have hsgn (a : Bool) : ∃ m : ℤ, sgnQ a = m := by
    cases a
    · exact ⟨1, by norm_num [sgnQ]⟩
    · exact ⟨-1, by norm_num [sgnQ]⟩
  have hxInt (s : Fin d) (o : Option (Fin (2 ^ t))) : ∃ m : ℤ, xFeat Z s o = m := by
    cases o with | none => exact hrail _ _ | some _ => exact hsgn _
  have huInt (s : Fin d) (o : Option (Fin (2 ^ t))) : ∃ m : ℤ, uFeat Z s o = m := by
    cases o with | none => exact hrail _ _ | some _ => exact hsgn _
  have hsInt (s : Fin d) : ∃ m : ℤ, (2 : ℚ) * sBar Z s = m := by
    have h4 : ∑ j : Fin 4, sgnQ (Z (.sBit s j)) =
        ((4 - 2 * ∑ j : Fin 4, (Z (.sBit s j)).toNat : ℤ) : ℚ) := by
      push_cast
      have hterm (j : Fin 4) :
          sgnQ (Z (.sBit s j)) = 1 - 2 * ((Z (.sBit s j)).toNat : ℚ) := by
        cases Z (.sBit s j) <;> simp only [sgnQ, Bool.false_eq_true, ↓reduceIte,
          Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] <;> ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      ring
    refine ⟨2 - ∑ j : Fin 4, ((Z (.sBit s j)).toNat : ℤ), ?_⟩
    simp only [sBar, h4]; push_cast; ring
  rcases j with q | (q | ⟨⟩)
  · choose m hm using fun s => hxInt s (q s)
    exact ⟨(2 : ℤ) ^ d * ∏ s : Fin d, m s, by
      simp only [PhiQ, hm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_prod]⟩
  · choose m hm using fun s => huInt s (q s)
    exact ⟨(2 : ℤ) ^ d * ∏ s : Fin d, m s, by
      simp only [PhiQ, hm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_prod]⟩
  · choose m hm using hsInt
    refine ⟨∏ s : Fin d, m s, ?_⟩
    simp only [PhiQ, Int.cast_prod]
    have h2 : (2 : ℚ) ^ d = ∏ _s : Fin d, (2 : ℚ) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => hm s

private theorem PhiR_mem_lowDegree {d t : ℕ} (j : ColB d t) :
    (fun Z : VarB d t → Bool => PhiR Z j) ∈ lowDegree ℝ (VarB d t) d := by
  have hsign (v : VarB d t) :
      (fun Z : VarB d t → Bool => signVal (Z v)) ∈ lowDegree ℝ (VarB d t) 1 := by
    have hfun : (fun Z : VarB d t → Bool => signVal (Z v)) =
        1 - (2 : ℝ) • fun Z : VarB d t → Bool => bitVal ℝ (Z v) := by
      funext Z
      simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
        signVal_eq_one_sub_two_mul_bitVal]
    rw [hfun]
    exact Submodule.sub_mem _ (one_mem_lowDegree 1)
      (Submodule.smul_mem _ (2 : ℝ) (bitVal_mem_lowDegree v))
  have havg (v₁ v₂ : VarB d t) :
      (fun Z : VarB d t → Bool => (((sgnQ (Z v₁) + sgnQ (Z v₂)) / 2 : ℚ) : ℝ)) ∈
        lowDegree ℝ (VarB d t) 1 := by
    have hfun :
        (fun Z : VarB d t → Bool => (((sgnQ (Z v₁) + sgnQ (Z v₂)) / 2 : ℚ) : ℝ)) =
          ((2 : ℝ)⁻¹ • fun Z => signVal (Z v₁)) + ((2 : ℝ)⁻¹ • fun Z => signVal (Z v₂)) := by
      funext Z
      simp only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, sgnQ_cast, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hsign _)) (Submodule.smul_mem _ _ (hsign _))
  have hprod_deg (f : Fin d → (VarB d t → Bool) → ℝ)
      (hf : ∀ s : Fin d, f s ∈ lowDegree ℝ (VarB d t) 1) :
      (fun Z : VarB d t → Bool => ∏ s : Fin d, f s Z) ∈ lowDegree ℝ (VarB d t) d := by
    have hfun : (fun Z : VarB d t → Bool => ∏ s : Fin d, f s Z) = ∏ s : Fin d, f s :=
      funext fun Z => by simp only [Finset.prod_apply]
    rw [hfun]
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      prod_mem_lowDegree (R := ℝ) (ι := VarB d t) (a := 1) Finset.univ fun s _ => hf s
  have hrail_deg (f : Fin d → Option (Fin (2 ^ t)) → (VarB d t → Bool) → ℝ)
      (hnone : ∀ s, f s none ∈ lowDegree ℝ (VarB d t) 1)
      (hsome : ∀ s i, f s (some i) ∈ lowDegree ℝ (VarB d t) 1) (q : Idx d t) :
      (fun Z => ∏ s : Fin d, f s (q s) Z) ∈ lowDegree ℝ (VarB d t) d :=
    hprod_deg (fun s Z => f s (q s) Z) fun s => by
      cases q s with
      | none => exact hnone s
      | some i => exact hsome s i
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiR, PhiQ, Rat.cast_prod]
    exact hrail_deg (fun s o Z => (xFeat Z s o : ℝ)) (fun _ => havg _ _)
      (fun s i => by simpa only [xFeat, sgnQ_cast] using hsign (.xInt s i)) q
  · simp only [PhiR, PhiQ, Rat.cast_prod]
    exact hrail_deg (fun s o Z => (uFeat Z s o : ℝ)) (fun _ => havg _ _)
      (fun s i => by simpa only [uFeat, sgnQ_cast] using hsign (.uInt s i)) q
  · simp only [PhiR, PhiQ, Rat.cast_prod]
    refine hprod_deg (fun s Z => (sBar Z s : ℝ)) fun s => ?_
    have hfun : (fun Z : VarB d t → Bool => (sBar Z s : ℝ)) =
        (4 : ℝ)⁻¹ • ∑ k : Fin 4, fun Z => signVal (Z (.sBit s k)) := by
      funext Z
      simp only [sBar, Rat.cast_div, Rat.cast_sum, Rat.cast_ofNat, sgnQ_cast, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact Submodule.smul_mem _ _ (sum_mem_lowDegree _ fun k _ => hsign _)

/-- Realize a ternary value `q ∈ {-1, 0, 1}` as a dual-rail pair. -/
private def realizeRail (q : ℚ) (rail : Bool) : Bool :=
  if rail then decide (q ≠ 1) else decide (q = -1)

private theorem realizeRail_avg {q : ℚ} (hq : q = -1 ∨ q = 0 ∨ q = 1) :
    (sgnQ (realizeRail q false) + sgnQ (realizeRail q true)) / 2 = q := by
  rcases hq with rfl | rfl | rfl <;>
    simp only [realizeRail, sgnQ, Bool.false_eq_true, ↓reduceIte, ne_eq, decide_true,
      decide_false, not_true_eq_false] <;>
    norm_num

/-- Realize a sign value `q ∈ {-1, 1}` as a single Boolean bit. -/
private def realizeBit (q : ℚ) : Bool := decide (q = -1)

private theorem realizeBit_sgn {q : ℚ} (hq : q = 1 ∨ q = -1) :
    sgnQ (realizeBit q) = q := by
  rcases hq with rfl | rfl <;>
    simp only [realizeBit, sgnQ] <;>
    norm_num

/-- Realize `q ∈ {-1, -1/2, 0, 1/2, 1}` as the average of 4 Boolean bits. -/
private def realizeS4 (q : ℚ) (j : Fin 4) : Bool :=
  if q = 1 then false
  else if q = 1 / 2 then decide (j.val = 3)
  else if q = 0 then decide (2 ≤ j.val)
  else if q = -1 / 2 then decide (1 ≤ j.val)
  else true

private theorem realizeS4_avg {q : ℚ}
    (hq : q = 1 ∨ q = 1 / 2 ∨ q = 0 ∨ q = -1 / 2 ∨ q = -1) :
    (∑ j : Fin 4, sgnQ (realizeS4 q j)) / 4 = q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, realizeS4, sgnQ] <;>
    norm_num

/-- Target slot-`s` `X`-vector for row `r`. -/
private noncomputable def rowXTarget {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) :
    Option (Fin (2 ^ t)) → ℚ :=
  match r with
  | .bdy p _ => vVec t (p.val s)
  | .top i => hVec t (eInt d t i s)
  | .bot i =>
    if s = ⟨0, by omega⟩ then fun o => -vVec t (some (eInt d t i s)) o
    else vVec t (some (eInt d t i s))
  | .cyc => vVec t none

/-- Target slot-`s` `U`-vector for row `r`. -/
private noncomputable def rowUTarget {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) :
    Option (Fin (2 ^ t)) → ℚ :=
  match r with
  | .bdy p false => vVec t (p.val s)
  | .bdy p true =>
    if s = ⟨0, by omega⟩ then fun o => -vVec t (p.val s) o
    else vVec t (p.val s)
  | .top i => vVec t (some (eInt d t (predM i) s))
  | .bot i => hVec t (eInt d t i s)
  | .cyc => vVec t (some (eInt d t (lastM d t) s))

/-- Target slot-`s` `S`-average for row `r`. -/
private noncomputable def rowSTarget {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) : ℚ :=
  match r with
  | .bdy _ _ => 0
  | .top _ => 0
  | .bot i => if s = ⟨0, by omega⟩ then -(1 / 2 : ℚ) * HM d t i (lastM d t) else 1 / 2
  | .cyc => if s = ⟨0, by omega⟩ then -1 else 1

/-- Explicit Boolean input `Z^{(r)} : VarB d t → Bool` realizing row `r` of `A`. -/
private noncomputable def rowInput {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) : VarB d t → Bool
  | .x0 s rail => realizeRail (rowXTarget hd r s none) rail
  | .xInt s i => realizeBit (rowXTarget hd r s (some i))
  | .u0 s rail => realizeRail (rowUTarget hd r s none) rail
  | .uInt s i => realizeBit (rowUTarget hd r s (some i))
  | .sBit s j => realizeS4 (rowSTarget hd r s) j

private theorem vVec_pm_one (t : ℕ) (a b : Option (Fin (2 ^ t))) :
    vVec t a b = 1 ∨ vVec t a b = -1 := by
  cases a with
  | none =>
    cases b with
    | none => exact Or.inr rfl
    | some _ => exact Or.inl rfl
  | some i =>
    cases b with
    | none => exact Or.inl rfl
    | some j =>
      simp only [vVec]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem pm_one_to_ternary {q : ℚ} (h : q = 1 ∨ q = -1) :
    q = -1 ∨ q = 0 ∨ q = 1 :=
  h.elim (fun h1 => Or.inr (Or.inr h1)) Or.inl

private theorem neg_pm_one {q : ℚ} (h : q = 1 ∨ q = -1) : -q = 1 ∨ -q = -1 :=
  h.elim (fun h1 => Or.inr (by rw [h1])) (fun h1 => Or.inl (by rw [h1]; ring))

private theorem xFeat_rowInput {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) :
    xFeat (rowInput hd r) s = rowXTarget hd r s := by
  funext o
  cases o with
  | none =>
    simp only [xFeat, rowInput]
    refine realizeRail_avg ?_
    cases r with
    | bdy p _ => exact pm_one_to_ternary (vVec_pm_one t (p.val s) none)
    | top _ => exact Or.inr (Or.inl rfl)
    | bot i =>
      simp only [rowXTarget]
      split_ifs
      · exact pm_one_to_ternary (neg_pm_one (vVec_pm_one t (some (eInt d t i s)) none))
      · exact pm_one_to_ternary (vVec_pm_one t (some (eInt d t i s)) none)
    | cyc => exact Or.inl rfl
  | some j =>
    simp only [xFeat, rowInput]
    refine realizeBit_sgn ?_
    cases r with
    | bdy p _ => exact vVec_pm_one t (p.val s) (some j)
    | top i => exact hVec_pm_one t (eInt d t i s) j
    | bot i =>
      simp only [rowXTarget]
      split_ifs
      · exact neg_pm_one (vVec_pm_one t (some (eInt d t i s)) (some j))
      · exact vVec_pm_one t (some (eInt d t i s)) (some j)
    | cyc => exact Or.inl rfl

private theorem uFeat_rowInput {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) :
    uFeat (rowInput hd r) s = rowUTarget hd r s := by
  funext o
  cases o with
  | none =>
    simp only [uFeat, rowInput]
    refine realizeRail_avg ?_
    cases r with
    | bdy p b =>
      cases b
      · exact pm_one_to_ternary (vVec_pm_one t (p.val s) none)
      · simp only [rowUTarget]
        split_ifs
        · exact pm_one_to_ternary (neg_pm_one (vVec_pm_one t (p.val s) none))
        · exact pm_one_to_ternary (vVec_pm_one t (p.val s) none)
    | top i => exact pm_one_to_ternary (vVec_pm_one t (some (eInt d t (predM i) s)) none)
    | bot _ => exact Or.inr (Or.inl rfl)
    | cyc => exact pm_one_to_ternary (vVec_pm_one t (some (eInt d t (lastM d t) s)) none)
  | some j =>
    simp only [uFeat, rowInput]
    refine realizeBit_sgn ?_
    cases r with
    | bdy p b =>
      cases b
      · exact vVec_pm_one t (p.val s) (some j)
      · simp only [rowUTarget]
        split_ifs
        · exact neg_pm_one (vVec_pm_one t (p.val s) (some j))
        · exact vVec_pm_one t (p.val s) (some j)
    | top i => exact vVec_pm_one t (some (eInt d t (predM i) s)) (some j)
    | bot i => exact hVec_pm_one t (eInt d t i s) j
    | cyc => exact vVec_pm_one t (some (eInt d t (lastM d t) s)) (some j)

private theorem sBar_rowInput {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) :
    sBar (rowInput hd r) s = rowSTarget hd r s := by
  simp only [sBar, rowInput]
  refine realizeS4_avg ?_
  cases r with
  | bdy _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | top _ => exact Or.inr (Or.inr (Or.inl rfl))
  | bot i =>
    simp only [rowSTarget]
    split_ifs
    · rcases HM_entry_pm_one d t i (lastM d t) with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; ring))))
      · exact Or.inr (Or.inl (by rw [h]; ring))
    · exact Or.inr (Or.inl rfl)
  | cyc =>
    simp only [rowSTarget]
    split_ifs
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inl rfl

/-- The `(2 P + 1) × (2 P + 1)` matrix `A` whose rows are `Φ(Z^{(r)})`. -/
private noncomputable def matA {d t : ℕ} (hd : 2 ≤ d) : Matrix (RowB d t) (ColB d t) ℚ :=
  fun r j => PhiQ (rowInput hd r) j

private theorem prod_neg_at {d : ℕ} (s0 : Fin d) (f : Fin d → ℚ) :
    (∏ s : Fin d, if s = s0 then -f s else f s) = -∏ s : Fin d, f s := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ s0)]
  simp only [↓reduceIte, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun s hs => ?_
  have hne : s ≠ s0 := (Finset.mem_erase.1 hs).left
  simp only [hne, ↓reduceIte]

/-! ### Explicit rational inverse `solveB` via `LinearMap` and exact cyclic-break entry -/

/-- Lift transformed coordinates `(yX, yU, γ)` back to raw feature weights via
`L_{k+1}^{-\otimes d}`. -/
private def LInvLift {d t : ℕ} (yX yU : Idx d t → ℚ) (γ : ℚ) : ColB d t → ℚ
  | Sum.inl q => (kronDRect d (LInvMat t)).mulVec yX q
  | Sum.inr (Sum.inl q) => (kronDRect d (LInvMat t)).mulVec yU q
  | Sum.inr (Sum.inr ()) => γ

private theorem matA_mulVec_LInvLift_expand {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (r : RowB d t) :
    (matA hd).mulVec (LInvLift yX yU γ) r =
      (∑ q : Idx d t, (∏ s : Fin d, rowXTarget hd r s (q s)) *
        (kronDRect d (LInvMat t)).mulVec yX q) +
      (∑ q : Idx d t, (∏ s : Fin d, rowUTarget hd r s (q s)) *
        (kronDRect d (LInvMat t)).mulVec yU q) +
      (∏ s : Fin d, rowSTarget hd r s) * γ := by
  simp only [Matrix.mulVec, dotProduct, matA, Fintype.sum_sum_type, Fintype.sum_unique,
    PhiQ, xFeat_rowInput, uFeat_rowInput, sBar_rowInput, LInvLift, add_assoc]

private theorem sum_vVec_mul_LInv {d t : ℕ} (p : Idx d t) (y : Idx d t → ℚ) :
    ∑ q : Idx d t, (∏ s : Fin d, vVec t (p s) (q s)) *
        (kronDRect d (LInvMat t)).mulVec y q =
      (kronDRect d (M1 t)).mulVec y p := by
  have h1 :
      ∑ q : Idx d t, (∏ s : Fin d, vVec t (p s) (q s)) *
          (kronDRect d (LInvMat t)).mulVec y q =
        (kronDRect d (vVec t)).mulVec ((kronDRect d (LInvMat t)).mulVec y) p := rfl
  rw [h1, Matrix.mulVec_mulVec, kronDRect_mul, vVec_mul_LInvMat]

private theorem matA_mulVec_bdy_false {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (p : BdyIdx d t) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bdy p false) =
      (kronDRect d (M1 t)).mulVec yX p.val + (kronDRect d (M1 t)).mulVec yU p.val := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowXTarget, rowUTarget, rowSTarget, sum_vVec_mul_LInv, hzero, zero_mul, add_zero]

private theorem matA_mulVec_bdy_true {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (p : BdyIdx d t) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bdy p true) =
      (kronDRect d (M1 t)).mulVec yX p.val - (kronDRect d (M1 t)).mulVec yU p.val := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowXTarget, rowUTarget, rowSTarget, hzero, zero_mul, add_zero]
  have hU :
      ∑ q : Idx d t, (∏ s : Fin d, (if s = ⟨0, by omega⟩ then fun o => -vVec t (p.val s) o
          else vVec t (p.val s)) (q s)) * (kronDRect d (LInvMat t)).mulVec yU q =
        -(kronDRect d (M1 t)).mulVec yU p.val := by
    have hterm (q : Idx d t) :
        (∏ s : Fin d, (if s = ⟨0, by omega⟩ then fun o => -vVec t (p.val s) o
            else vVec t (p.val s)) (q s)) = -∏ s : Fin d, vVec t (p.val s) (q s) := by
      rw [← prod_neg_at (⟨0, by omega⟩ : Fin d) (fun s => vVec t (p.val s) (q s))]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs <;> rfl
    simp only [hterm, neg_mul, Finset.sum_neg_distrib, sum_vVec_mul_LInv]
  rw [sum_vVec_mul_LInv, hU, sub_eq_add_neg]

private theorem matA_mulVec_top {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (i : Fin (M d t)) :
    (matA hd).mulVec (LInvLift yX yU γ) (.top i) =
      ((2 : ℚ) ^ d)⁻¹ * (∑ j : Fin (M d t), HM d t i j * yX (intEmbed (eInt d t j))) +
      (kronDRect d (M1 t)).mulVec yU (intEmbed (eInt d t (predM i))) := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowXTarget, rowUTarget, rowSTarget, hzero, zero_mul, add_zero]
  exact congrArg₂ (· + ·) (kronDRect_hVec_LInvMat_mulVec yX i)
    (sum_vVec_mul_LInv (intEmbed (eInt d t (predM i))) yU)

private theorem matA_mulVec_bot {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (i : Fin (M d t)) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bot i) =
      -(kronDRect d (M1 t)).mulVec yX (intEmbed (eInt d t i)) +
      ((2 : ℚ) ^ d)⁻¹ * (∑ j : Fin (M d t), HM d t i j * yU (intEmbed (eInt d t j))) -
      ((2 : ℚ) ^ d)⁻¹ * HM d t i (lastM d t) * γ := by
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowXTarget, rowUTarget, rowSTarget]
  have hX :
      ∑ q : Idx d t, (∏ s : Fin d, (if s = ⟨0, by omega⟩
          then fun o => -vVec t (some (eInt d t i s)) o
          else vVec t (some (eInt d t i s))) (q s)) * (kronDRect d (LInvMat t)).mulVec yX q =
        -(kronDRect d (M1 t)).mulVec yX (intEmbed (eInt d t i)) := by
    have hterm (q : Idx d t) :
        (∏ s : Fin d, (if s = ⟨0, by omega⟩
            then fun o => -vVec t (some (eInt d t i s)) o
            else vVec t (some (eInt d t i s))) (q s)) =
          -∏ s : Fin d, vVec t (intEmbed (eInt d t i) s) (q s) := by
      rw [← prod_neg_at (⟨0, by omega⟩ : Fin d) (fun s => vVec t (intEmbed (eInt d t i) s) (q s))]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs <;> rfl
    simp only [hterm, neg_mul, Finset.sum_neg_distrib, sum_vVec_mul_LInv]
  have hU :
      ∑ q : Idx d t, (∏ s : Fin d, hVec t (eInt d t i s) (q s)) *
          (kronDRect d (LInvMat t)).mulVec yU q =
        ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t), HM d t i j * yU (intEmbed (eInt d t j)) :=
    kronDRect_hVec_LInvMat_mulVec yU i
  have hS :
      (∏ s : Fin d, if s = ⟨0, by omega⟩ then -(1 / 2 : ℚ) * HM d t i (lastM d t) else 1 / 2) =
        -((2 : ℚ) ^ d)⁻¹ * HM d t i (lastM d t) := by
    let s0 : Fin d := ⟨0, by omega⟩
    let cH : ℚ := HM d t i (lastM d t)
    change (∏ s : Fin d, if s = s0 then -(1 / 2 : ℚ) * cH else 1 / 2) =
      -((2 : ℚ) ^ d)⁻¹ * cH
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
    simp only [↓reduceIte]
    have hrest :
        ∏ s ∈ Finset.univ.erase s0,
            (if s = s0 then -(1 / 2 : ℚ) * cH else 1 / 2) = (1 / 2 : ℚ) ^ (d - 1) := by
      calc ∏ s ∈ Finset.univ.erase s0, (if s = s0 then -(1 / 2 : ℚ) * cH else 1 / 2)
          = ∏ _s ∈ Finset.univ.erase s0, (1 / 2 : ℚ) :=
            Finset.prod_congr rfl fun s hs => by
              have hne : s ≠ s0 := (Finset.mem_erase.1 hs).left
              simp only [hne, ↓reduceIte]
        _ = (1 / 2 : ℚ) ^ (d - 1) := by
            simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s0),
              Finset.card_univ, Fintype.card_fin]
    rw [hrest]
    have hd1 : d = (d - 1) + 1 := by omega
    conv_rhs => rw [hd1]
    rw [pow_succ, one_div, inv_pow, mul_inv]
    ring
  rw [hX, hU, hS]
  ring

private theorem matA_mulVec_cyc {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) :
    (matA hd).mulVec (LInvLift yX yU γ) .cyc =
      (kronDRect d (M1 t)).mulVec yX (fun _ => none) +
      (kronDRect d (M1 t)).mulVec yU (intEmbed (eInt d t (lastM d t))) - γ := by
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowXTarget, rowUTarget, rowSTarget]
  have hX := sum_vVec_mul_LInv (fun _ : Fin d => (none : Option (Fin (2 ^ t)))) yX
  have hU := sum_vVec_mul_LInv (intEmbed (eInt d t (lastM d t))) yU
  dsimp only [intEmbed] at hU
  have hS : (∏ s : Fin d, if s = ⟨0, by omega⟩ then (-1 : ℚ) else 1) = -1 := by
    simpa only [Finset.prod_const_one] using prod_neg_at (⟨0, by omega⟩ : Fin d) (fun _ => (1 : ℚ))
  rw [hX, hU, hS]
  ring

/-- Boundary `X` solver as a `ℚ`-linear map. -/
private noncomputable def yXbLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ) where
  toFun b q :=
    ∑ p : BdyIdx d t, kronDRect d (M1Inv t) q.val p.val * ((b (.bdy p false) + b (.bdy p true)) / 2)
  map_add' b₁ b₂ := by
    funext q
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  map_smul' c b := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- Boundary `U` solver as a `ℚ`-linear map. -/
private noncomputable def yUbLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ) where
  toFun b q :=
    ∑ p : BdyIdx d t, kronDRect d (M1Inv t) q.val p.val * ((b (.bdy p false) - b (.bdy p true)) / 2)
  map_add' b₁ b₂ := by
    funext q
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  map_smul' c b := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

private noncomputable def tb1Lin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) where
  toFun b i := b (.top i) -
    ∑ q : BdyIdx d t, kronDRect d (M1 t) (intEmbed (eInt d t (predM i))) q.val * yUbLin d t b q
  map_add' b₁ b₂ := by
    funext i
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c b := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

private noncomputable def tb2Lin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) where
  toFun b i := b (.bot i) -
    -∑ q : BdyIdx d t, kronDRect d (M1 t) (intEmbed (eInt d t i)) q.val * yXbLin d t b q
  map_add' b₁ b₂ := by
    funext i
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c b := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    rw [mul_sub, mul_neg, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun q _ => by ring

private noncomputable def tb0Lin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] ℚ where
  toFun b := b .cyc -
    ((∑ q : BdyIdx d t, kronDRect d (M1 t) (fun _ => none) q.val * yXbLin d t b q) +
     (∑ q : BdyIdx d t, kronDRect d (M1 t) (intEmbed (eInt d t (lastM d t))) q.val *
       yUbLin d t b q))
  map_add' b₁ b₂ := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c b := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    congr 1 <;> exact Finset.sum_congr rfl fun q _ => by ring

private noncomputable def rhsLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  ((4 : ℚ) ^ d)⁻¹ • ((HM d t).mulVecLin.comp (tb2Lin d t)) +
  ((2 : ℚ) ^ d)⁻¹ • (tb1Lin d t) -
  ((((M d t : ℚ) / (4 : ℚ) ^ d) / (2 : ℚ) ^ d) • tb0Lin d t).smulRight
    (Pi.single (lastM d t) (1 : ℚ))

private noncomputable def betaLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  (bidiagInv ℚ (M d t) ((M d t : ℚ) / (4 : ℚ) ^ d)).mulVecLin.comp (rhsLin d t)

private noncomputable def alphaLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  (M d t : ℚ)⁻¹ • ((HM d t).mulVecLin.comp (tb1Lin d t - (2 : ℚ) ^ d • betaLin d t))

private noncomputable def gammaLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] ℚ :=
  (2 : ℚ) ^ d • (LinearMap.proj (zeroM d t)).comp (betaLin d t) - tb0Lin d t

private noncomputable def yXLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Idx d t → ℚ) where
  toFun b q :=
    match eIdx d t q with
    | Sum.inl p => yXbLin d t b p
    | Sum.inr a => (2 : ℚ) ^ d * alphaLin d t b ((eInt d t).symm a)
  map_add' b₁ b₂ := by
    funext q
    cases h : eIdx d t q <;> simp only [h, map_add, Pi.add_apply, mul_add]
  map_smul' c b := by
    funext q
    cases h : eIdx d t q <;>
      simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private noncomputable def yULin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Idx d t → ℚ) where
  toFun b q :=
    match eIdx d t q with
    | Sum.inl p => yUbLin d t b p
    | Sum.inr a => (2 : ℚ) ^ d * betaLin d t b (succM ((eInt d t).symm a))
  map_add' b₁ b₂ := by
    funext q
    cases h : eIdx d t q <;> simp only [h, map_add, Pi.add_apply, mul_add]
  map_smul' c b := by
    funext q
    cases h : eIdx d t q <;>
      simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Explicit `ℚ`-linear solver `solveBLin` satisfying `(matA hd).mulVec (solveBLin d t b) = b`. -/
private noncomputable def solveBLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (ColB d t → ℚ) where
  toFun b := LInvLift (yXLin d t b) (yULin d t b) (gammaLin d t b)
  map_add' b₁ b₂ := by
    funext j
    rcases j with q | (q | ⟨⟩) <;>
      simp only [LInvLift, map_add, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c b := by
    funext j
    rcases j with q | (q | ⟨⟩) <;>
      simp only [LInvLift, map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]

private theorem kronD_M1_mulVec_bdy_inv {d t : ℕ} (f : BdyIdx d t → ℚ)
    (y : Idx d t → ℚ)
    (hy : ∀ q : BdyIdx d t, y q.val = ∑ p : BdyIdx d t, kronDRect d (M1Inv t) q.val p.val * f p)
    (p0 : BdyIdx d t) :
    (kronDRect d (M1 t)).mulVec y p0.val = f p0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hint : ∑ a : IntIdx d t, kronDRect d (M1 t) p0.val (intEmbed a) * y (intEmbed a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [kronD_M1_bdy_int, zero_mul]
  rw [hint, add_zero]
  simp only [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (p : BdyIdx d t) :
      ∑ q : BdyIdx d t, kronDRect d (M1 t) p0.val q.val *
          (kronDRect d (M1Inv t) q.val p.val * f p) =
        if p0 = p then f p else 0 := by
    have hmul :
        ∑ q : BdyIdx d t, kronDRect d (M1 t) p0.val q.val *
            (kronDRect d (M1Inv t) q.val p.val * f p) =
          (∑ q : BdyIdx d t, kronDRect d (M1 t) p0.val q.val *
            kronDRect d (M1Inv t) q.val p.val) * f p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmul]
    have hfull :
        ∑ q : BdyIdx d t, kronDRect d (M1 t) p0.val q.val * kronDRect d (M1Inv t) q.val p.val =
          (kronDRect d (M1 t) * kronDRect d (M1Inv t)) p0.val p.val := by
      rw [Matrix.mul_apply, sum_idx_eq_sum_bdy_add_sum_int]
      have h0 : ∑ a : IntIdx d t,
          kronDRect d (M1 t) p0.val (intEmbed a) * kronDRect d (M1Inv t) (intEmbed a) p.val = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [kronD_M1_bdy_int, zero_mul]
      rw [h0, add_zero]
    rw [hfull, kronDRect_mul, M1_mul_M1Inv, kronDRect_one, Matrix.one_apply]
    have heq : (p0.val = p.val) ↔ (p0 = p) := Subtype.ext_iff.symm
    simp only [heq, ite_mul, one_mul, zero_mul]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem kronD_M1_mulVec_int_split {d t : ℕ} (y : Idx d t → ℚ) (a : IntIdx d t) :
    (kronDRect d (M1 t)).mulVec y (intEmbed a) =
      (∑ q : BdyIdx d t, kronDRect d (M1 t) (intEmbed a) q.val * y q.val) + y (intEmbed a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  congr 1
  simp only [kronD_M1_int_int, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private theorem yXLin_bdy {d t : ℕ} (b : RowB d t → ℚ) (p : BdyIdx d t) :
    yXLin d t b p.val = yXbLin d t b p := by
  simp only [yXLin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_bdy]

private theorem yULin_bdy {d t : ℕ} (b : RowB d t → ℚ) (p : BdyIdx d t) :
    yULin d t b p.val = yUbLin d t b p := by
  simp only [yULin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_bdy]

private theorem yXLin_int {d t : ℕ} (b : RowB d t → ℚ) (j : Fin (M d t)) :
    yXLin d t b (intEmbed (eInt d t j)) = (2 : ℚ) ^ d * alphaLin d t b j := by
  simp only [yXLin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_int, Equiv.symm_apply_apply]

private theorem yULin_int {d t : ℕ} (b : RowB d t → ℚ) (j : Fin (M d t)) :
    yULin d t b (intEmbed (eInt d t j)) = (2 : ℚ) ^ d * betaLin d t b (succM j) := by
  simp only [yULin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_int, Equiv.symm_apply_apply]

private theorem HM_mulVec_mulVec {d t : ℕ} (v : Fin (M d t) → ℚ) :
    (HM d t).mulVec ((HM d t).mulVec v) = (M d t : ℚ) • v := by
  rw [Matrix.mulVec_mulVec, HM_mul_HM, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem matA_mulVec_solveBLin_bot {d t : ℕ} (hd : 2 ≤ d) (b : RowB d t → ℚ)
    (i : Fin (M d t)) :
    (matA hd).mulVec (LInvLift (yXLin d t b) (yULin d t b) (gammaLin d t b)) (.bot i) =
      b (.bot i) := by
  let alpha := alphaLin d t b; let beta := betaLin d t b; let gamma := gammaLin d t b
  let tb1 := tb1Lin d t b; let tb2 := tb2Lin d t b; let tb0 := tb0Lin d t b
  let ρ : ℚ := (M d t : ℚ) / (4 : ℚ) ^ d
  have hM_ne : (M d t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (M_pos d t))
  have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
  have h4_ne : (4 : ℚ) ^ d ≠ 0 := by positivity
  have h4_eq : (4 : ℚ) ^ d = (2 : ℚ) ^ d * (2 : ℚ) ^ d := by rw [← mul_pow]; norm_num
  rw [matA_mulVec_bot hd, kronD_M1_mulVec_int_split]
  have hUsum :
      ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t), HM d t i j * yULin d t b (intEmbed (eInt d t j)) =
        (HM d t).mulVec ((upperShiftMatrix ℚ (M d t)).mulVec beta) i +
          HM d t i (lastM d t) * beta (zeroM d t) := by
    have h1 : ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t),
        HM d t i j * yULin d t b (intEmbed (eInt d t j)) =
        ∑ j : Fin (M d t), HM d t i j * beta (succM j) := by
      simp only [yULin_int, beta]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [h1]
    simp only [apply_succM_eq_upperShift, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
  have hHbeta : (HM d t).mulVec beta i +
      ρ * (HM d t).mulVec ((upperShiftMatrix ℚ (M d t)).mulVec beta) i =
        (HM d t).mulVec (rhsLin d t b) i := by
    have hbidiag : beta + ρ • (upperShiftMatrix ℚ (M d t)).mulVec beta = rhsLin d t b := by
      have hmul := congrArg (fun X : Matrix (Fin (M d t)) (Fin (M d t)) ℚ =>
          X.mulVec (rhsLin d t b))
        (one_add_smul_upperShiftMatrix_mul_bidiagInv (R := ℚ) (M d t) ρ)
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hmul
      simpa only [beta, betaLin, LinearMap.comp_apply, Matrix.mulVecLin_apply, ρ,
        Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hmul
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (congrArg (HM d t).mulVec hbidiag) i
  have hHrhs : (HM d t).mulVec (rhsLin d t b) i =
      ρ * tb2 i + ((2 : ℚ) ^ d)⁻¹ * (HM d t).mulVec tb1 i -
        (ρ / (2 : ℚ) ^ d) * tb0 * HM d t i (lastM d t) := by
    have hsingle : (HM d t).mulVec (Pi.single (lastM d t) (1 : ℚ)) i = HM d t i (lastM d t) := by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrhs_eq : rhsLin d t b = ((4 : ℚ) ^ d)⁻¹ • (HM d t).mulVec tb2 +
        ((2 : ℚ) ^ d)⁻¹ • tb1 - ((ρ / (2 : ℚ) ^ d) * tb0) • Pi.single (lastM d t) (1 : ℚ) := by
      simp only [rhsLin, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.smulRight_apply, Matrix.mulVecLin_apply,
        smul_eq_mul, tb1, tb2, tb0, ρ]
    rw [hrhs_eq, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, HM_mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingle, ρ]; field_simp
  have halpha_i : alpha i =
      (M d t : ℚ)⁻¹ * ((HM d t).mulVec tb1 i - (2 : ℚ) ^ d * (HM d t).mulVec beta i) := by
    simp only [alpha, alphaLin, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, tb1, beta]
  have hrho_ne : ρ ≠ 0 := div_ne_zero hM_ne h4_ne
  have hHshift : (HM d t).mulVec ((upperShiftMatrix ℚ (M d t)).mulVec beta) i =
      ρ⁻¹ * ((HM d t).mulVec (rhsLin d t b) i - (HM d t).mulVec beta i) := by
    rw [← show ρ * (HM d t).mulVec ((upperShiftMatrix ℚ (M d t)).mulVec beta) i =
      (HM d t).mulVec (rhsLin d t b) i - (HM d t).mulVec beta i by linarith]
    field_simp
  have hgamma_eq : gamma = (2 : ℚ) ^ d * beta (zeroM d t) - tb0 := by
    simp only [gamma, gammaLin, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, beta, tb0]
  rw [hUsum, yXLin_int, show alphaLin d t b i = alpha i from rfl, halpha_i, hHshift, hHrhs,
    show gammaLin d t b = gamma from rfl, hgamma_eq]
  simp only [yXLin_bdy, tb2, tb2Lin, LinearMap.coe_mk, AddHom.coe_mk, ρ, h4_eq]
  field_simp; ring

private theorem matA_mulVec_solveBLin {d t : ℕ} (hd : 2 ≤ d) (b : RowB d t → ℚ) :
    (matA hd).mulVec (solveBLin d t b) = b := by
  have hM_ne : (M d t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (M_pos d t))
  have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
  funext r
  change (matA hd).mulVec (LInvLift (yXLin d t b) (yULin d t b) (gammaLin d t b)) r = b r
  cases r with
  | bdy p sign =>
    cases sign
    · rw [matA_mulVec_bdy_false hd, kronD_M1_mulVec_bdy_inv _ _ (yXLin_bdy b) p,
        kronD_M1_mulVec_bdy_inv _ _ (yULin_bdy b) p]; ring
    · rw [matA_mulVec_bdy_true hd, kronD_M1_mulVec_bdy_inv _ _ (yXLin_bdy b) p,
        kronD_M1_mulVec_bdy_inv _ _ (yULin_bdy b) p]; ring
  | top i =>
    rw [matA_mulVec_top hd, kronD_M1_mulVec_int_split]
    have hXsum : ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t),
        HM d t i j * yXLin d t b (intEmbed (eInt d t j)) = (HM d t).mulVec (alphaLin d t b) i := by
      simp only [yXLin_int, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have hHalpha : (HM d t).mulVec (alphaLin d t b) i =
        tb1Lin d t b i - (2 : ℚ) ^ d * betaLin d t b i := by
      have hvec : (HM d t).mulVec (alphaLin d t b) =
          tb1Lin d t b - (2 : ℚ) ^ d • betaLin d t b := by
        simp only [alphaLin, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          Matrix.mulVecLin_apply, Matrix.mulVec_smul, HM_mulVec_mulVec, smul_smul,
          inv_mul_cancel₀ hM_ne, one_smul]
      rw [hvec]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hXsum, hHalpha, yULin_int, succM_predM]
    simp only [yULin_bdy, tb1Lin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  | bot i => exact matA_mulVec_solveBLin_bot hd b i
  | cyc =>
    rw [matA_mulVec_cyc hd]
    have hnone_bdy : ∃ s : Fin d, (fun _ : Fin d => (none : Option (Fin (2 ^ t)))) s = none :=
      ⟨⟨0, by omega⟩, rfl⟩
    have hXcyc : (kronDRect d (M1 t)).mulVec (yXLin d t b) (fun _ => none) =
        ∑ q : BdyIdx d t, kronDRect d (M1 t) (fun _ => none) q.val * yXbLin d t b q := by
      simp only [Matrix.mulVec, dotProduct]; rw [sum_idx_eq_sum_bdy_add_sum_int]
      have h0 : ∑ a : IntIdx d t,
          kronDRect d (M1 t) (fun _ => none) (intEmbed a) * yXLin d t b (intEmbed a) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [kronD_M1_bdy_int ⟨fun _ => none, hnone_bdy⟩ a, zero_mul]
      rw [h0, add_zero]; exact Finset.sum_congr rfl fun q _ => by rw [yXLin_bdy]
    have hgamma_eq : gammaLin d t b = (2 : ℚ) ^ d * betaLin d t b (zeroM d t) - tb0Lin d t b := by
      simp only [gammaLin, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, smul_eq_mul]
    rw [hXcyc, kronD_M1_mulVec_int_split, yULin_int, succM_lastM, hgamma_eq]
    simp only [yULin_bdy, tb0Lin, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- The inverse matrix `B = A^{-1}` constructed directly from `solveBLin`. -/
private noncomputable def matB (d t : ℕ) : Matrix (ColB d t) (RowB d t) ℚ :=
  fun j r => solveBLin d t (Pi.single r (1 : ℚ)) j

private theorem matB_mulVec {d t : ℕ} (b : RowB d t → ℚ) :
    (matB d t).mulVec b = solveBLin d t b := by
  have hb : b = ∑ r : RowB d t, b r • Pi.single r (1 : ℚ) := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [hb, map_sum]
  funext j
  simp only [Matrix.mulVec, dotProduct, matB, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm]

private theorem matB_mul_matA {d t : ℕ} (hd : 2 ≤ d) :
    matB d t * matA (t := t) hd = 1 := by
  have hAB : matA (t := t) hd * matB d t = 1 := by
    ext r₁ r₂
    have h1 : (matA (t := t) hd * matB d t) r₁ r₂ =
        (matA (t := t) hd).mulVec ((matB d t).mulVec (Pi.single r₂ (1 : ℚ))) r₁ := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, matB_mulVec, matA_mulVec_solveBLin, Pi.single_apply, Matrix.one_apply]
  let e := eRowCol d t
  let ASq : Matrix (RowB d t) (RowB d t) ℚ := fun r₁ r₂ => matA (t := t) hd r₁ (e r₂)
  let BSq : Matrix (RowB d t) (RowB d t) ℚ := fun r₁ r₂ => matB d t (e r₁) r₂
  have hsq : ASq * BSq = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply]
    dsimp only [ASq, BSq]
    rw [e.sum_comp (fun j => matA (t := t) hd r₁ j * matB d t j r₂)]
    exact congrFun (congrFun hAB r₁) r₂
  have hsq' : BSq * ASq = 1 := _root_.mul_eq_one_comm.1 hsq
  ext j₁ j₂
  have h := congrFun (congrFun hsq' (e.symm j₁)) (e.symm j₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  dsimp only [BSq, ASq] at h
  simp only [Equiv.apply_symm_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [Equiv.symm_apply_eq, Equiv.apply_symm_apply] using h

/-- Dual row vector `c = e_{targetCol}^T A^{-1}` extracting the un-doubled `targetCol` entry. -/
private noncomputable def cVec (d t : ℕ) : RowB d t → ℚ :=
  fun r => matB d t (targetCol d t) r

private theorem dual_extract_real {d t : ℕ} (hd : 2 ≤ d) (w : ColB d t → ℝ) :
    ∑ r : RowB d t, (cVec d t r : ℝ) * (∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * w j) =
      w (targetCol d t) := by
  have h1 :
      ∑ r : RowB d t, (cVec d t r : ℝ) * (∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * w j) =
        ∑ j : ColB d t, (∑ r : RowB d t, (matB d t (targetCol d t) r : ℝ) *
          (matA (t := t) hd r j : ℝ)) * w j := by
    simp only [cVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  have hent (j : ColB d t) :
      ∑ r : RowB d t, (matB d t (targetCol d t) r : ℝ) * (matA (t := t) hd r j : ℝ) =
        if targetCol d t = j then 1 else 0 := by
    have hQ := congrFun (congrFun (matB_mul_matA (t := t) hd) (targetCol d t)) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hQ
    have hR := congrArg (Rat.cast (K := ℝ)) hQ
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
      Rat.cast_zero] using hR
  simp only [hent, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact magnitude of the cyclic-break entry `|c_{cyc}| = (k / 4)^(d * k^d) / 2^d`. -/
private theorem abs_cVec_cyc {d t : ℕ} (ht : 3 ≤ t) :
    |(cVec d t .cyc : ℝ)| =
      (((2 ^ t / 4 : ℕ) : ℝ) ^ (d * (2 ^ t) ^ d)) / (2 : ℝ) ^ d := by
  have hQ :
      cVec d t .cyc = (-((M d t : ℚ) / (4 : ℚ) ^ d)) ^ M d t / (2 : ℚ) ^ d := by
    let eCyc : RowB d t → ℚ := Pi.single (RowB.cyc (d := d) (t := t)) (1 : ℚ)
    have hyXb0 : yXbLin d t eCyc = 0 := by
      funext q
      simp only [yXbLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, eCyc, Pi.single_apply,
        reduceCtorEq, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => by norm_num
    have hyUb0 : yUbLin d t eCyc = 0 := by
      funext q
      simp only [yUbLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, eCyc, Pi.single_apply,
        reduceCtorEq, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => by norm_num
    have htb1 : tb1Lin d t eCyc = 0 := by
      funext i
      simp only [tb1Lin, LinearMap.coe_mk, AddHom.coe_mk, hyUb0, Pi.zero_apply, eCyc,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero]
    have htb2 : tb2Lin d t eCyc = 0 := by
      funext i
      simp only [tb2Lin, LinearMap.coe_mk, AddHom.coe_mk, hyXb0, Pi.zero_apply, eCyc,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, neg_zero,
        sub_zero]
    have htb0 : tb0Lin d t eCyc = 1 := by
      simp only [tb0Lin, LinearMap.coe_mk, AddHom.coe_mk, hyXb0, hyUb0, Pi.zero_apply, eCyc,
        Pi.single_apply, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    have hrhs : rhsLin d t eCyc =
        (-(((M d t : ℚ) / (4 : ℚ) ^ d) / (2 : ℚ) ^ d)) • Pi.single (lastM d t) (1 : ℚ) := by
      simp only [rhsLin, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.smulRight_apply, Matrix.mulVecLin_apply, htb1, htb2, htb0,
        Matrix.mulVec_zero, smul_zero, add_zero, zero_sub, smul_eq_mul, mul_one, neg_smul]
    have hbeta0 :
        betaLin d t eCyc (zeroM d t) =
          (-((M d t : ℚ) / (4 : ℚ) ^ d)) ^ M d t / (2 : ℚ) ^ d := by
      simp only [betaLin, LinearMap.comp_apply, Matrix.mulVecLin_apply, hrhs, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]
      have hbidiag :
          (bidiagInv ℚ (M d t) ((M d t : ℚ) / (4 : ℚ) ^ d)).mulVec
            (Pi.single (lastM d t) (1 : ℚ)) (zeroM d t) =
          (-((M d t : ℚ) / (4 : ℚ) ^ d)) ^ (M d t - 1) := by
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bidiagInv, zeroM, lastM,
          Nat.zero_le, Nat.sub_zero]
      rw [hbidiag]
      have hpow (x : ℚ) : x ^ M d t = x ^ (M d t - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel (M_pos d t)]
      rw [hpow]
      ring
    have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
    change (kronDRect d (LInvMat t)).mulVec (yULin d t eCyc) (intEmbed (eInt d t (lastM d t))) = _
    rw [kronD_LInvMat_mulVec_int]
    have hyU_last : yULin d t eCyc (intEmbed (eInt d t (lastM d t))) =
        (2 : ℚ) ^ d * betaLin d t eCyc (zeroM d t) := by
      simp only [yULin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_int, Equiv.symm_apply_apply,
        succM_lastM]
    rw [hyU_last, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul, hbeta0]
  rw [hQ]
  have hdivR : (M d t : ℝ) / (4 : ℝ) ^ d = ((2 ^ t / 4 : ℕ) : ℝ) ^ d := by
    have h4dvd : 4 ∣ 2 ^ t := by
      have ht2 : t = (t - 2) + 2 := by omega
      rw [ht2, pow_add]
      exact dvd_mul_left 4 (2 ^ (t - 2))
    have hmul : 4 * (2 ^ t / 4) = 2 ^ t := Nat.mul_div_cancel' h4dvd
    have hcast : (2 ^ t : ℝ) / 4 = ((2 ^ t / 4 : ℕ) : ℝ) := by
      have hmulR : (4 : ℝ) * ((2 ^ t / 4 : ℕ) : ℝ) = (2 ^ t : ℝ) := by exact_mod_cast hmul
      linarith
    simp only [M, ← div_pow, Nat.cast_pow, Nat.cast_ofNat, hcast]
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_natCast, Rat.cast_ofNat]
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d), hdivR,
    abs_of_nonneg (by positivity), ← pow_mul, M]

/-! ### Symmetry group `G_sign × G_swap` and exact monomial projection -/

/-- Free index type for `G_sign` (`3 d - 2` Boolean generators). -/
private abbrev GSignIdx (d : ℕ) := Fin d ⊕ Fin (d - 1) ⊕ Fin (d - 1)

/-- Sign symmetry group `G_sign ≅ 𝔽₂^(3d - 2)`. -/
private abbrev GSign (d : ℕ) := GSignIdx d → Bool

private def epsX {d : ℕ} (g : GSign d) (s : Fin d) : Bool := g (Sum.inl s)

private def chiSign {d : ℕ} (g : GSign d) : Bool := parityOn Finset.univ (epsX g)

private def epsU {d : ℕ} (g : GSign d) (s : Fin d) : Bool :=
  if h : s.val = 0 then
    chiSign g ^^ parityOn Finset.univ (fun j : Fin (d - 1) => g (Sum.inr (Sum.inl j)))
  else
    g (Sum.inr (Sum.inl ⟨s.val - 1, by omega⟩))

private def epsS {d : ℕ} (g : GSign d) (s : Fin d) : Bool :=
  if h : s.val = 0 then
    chiSign g ^^ parityOn Finset.univ (fun j : Fin (d - 1) => g (Sum.inr (Sum.inr j)))
  else
    g (Sum.inr (Sum.inr ⟨s.val - 1, by omega⟩))

private def maskSign {d t : ℕ} (g : GSign d) : VarB d t → Bool
  | .x0 s _ => epsX g s
  | .xInt s _ => epsX g s
  | .u0 s _ => epsU g s
  | .uInt s _ => epsU g s
  | .sBit s _ => epsS g s

private def actSign {d t : ℕ} (g : GSign d) (Z : VarB d t → Bool) : VarB d t → Bool :=
  Z + maskSign g

private theorem parityOn_tail_shift {d : ℕ} (hd : 2 ≤ d) (c : Bool) (tail : Fin (d - 1) → Bool) :
    parityOn Finset.univ (fun s : Fin d =>
      if h : s.val = 0 then c ^^ parityOn Finset.univ tail else tail ⟨s.val - 1, by omega⟩) =
      c := by
  let s0 : Fin d := ⟨0, by omega⟩
  rw [parityOn_eq_xor_erase (Finset.mem_univ s0)]
  have h0 :
      (if h : s0.val = 0 then c ^^ parityOn Finset.univ tail else tail ⟨s0.val - 1, by omega⟩) =
        (c ^^ parityOn Finset.univ tail) := by
    simp only [s0, ↓reduceDIte]
  have hrest :
      parityOn (Finset.univ.erase s0) (fun s : Fin d =>
        if h : s.val = 0 then c ^^ parityOn Finset.univ tail else tail ⟨s.val - 1, by omega⟩) =
      parityOn Finset.univ tail := by
    simp only [parityOn_eq_sum]
    refine Finset.sum_nbij (fun s : Fin d => (⟨s.val - 1, by omega⟩ : Fin (d - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 : s₁.val ≠ 0 := fun hv => (Finset.mem_erase.1 hs₁).left (Fin.ext hv)
      have h2 : s₂.val ≠ 0 := fun hv => (Finset.mem_erase.1 hs₂).left (Fin.ext hv)
      have hv := congrArg Fin.val h
      simp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro heq
        have hv := congrArg Fin.val heq
        simp only [s0] at hv
        omega
      · ext; simp only [Nat.add_sub_cancel]
    · intro s hs
      have hne : s.val ≠ 0 := fun hv => (Finset.mem_erase.1 hs).left (Fin.ext hv)
      simp only [hne, ↓reduceDIte]
  rw [h0, hrest]
  cases c <;> cases parityOn Finset.univ tail <;> rfl

private theorem parityOn_epsU {d : ℕ} (hd : 2 ≤ d) (g : GSign d) :
    parityOn Finset.univ (epsU g) = chiSign g :=
  parityOn_tail_shift hd (chiSign g) (fun j => g (Sum.inr (Sum.inl j)))

private theorem parityOn_epsS {d : ℕ} (hd : 2 ≤ d) (g : GSign d) :
    parityOn Finset.univ (epsS g) = chiSign g :=
  parityOn_tail_shift hd (chiSign g) (fun j => g (Sum.inr (Sum.inr j)))

private theorem prod_sgnQ_eq_sgnQ_parity {α : Type*} [Fintype α] (f : α → Bool) :
    (∏ a : α, sgnQ (f a)) = sgnQ (parityOn Finset.univ f) := by
  have hS : ∀ S : Finset α, (∏ a ∈ S, sgnQ (f a)) = sgnQ (parityOn S f) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, parityOn_empty, sgnQ, Bool.false_eq_true, ↓reduceIte]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, parityOn_insert ha, sgnQ_xor, ih]
  exact hS Finset.univ

private theorem PhiQ_actSign {d t : ℕ} (hd : 2 ≤ d) (g : GSign d)
    (Z : VarB d t → Bool) (j : ColB d t) :
    PhiQ (actSign g Z) j = sgnQ (chiSign g) * PhiQ Z j := by
  have havg (a b e : Bool) : (sgnQ (a ^^ e) + sgnQ (b ^^ e)) / 2 =
      sgnQ e * ((sgnQ a + sgnQ b) / 2) := by rw [sgnQ_xor, sgnQ_xor]; ring
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiQ]
    have hx (s : Fin d) : xFeat (actSign g Z) s (q s) = sgnQ (epsX g s) * xFeat Z s (q s) := by
      cases q s
      · exact havg _ _ _
      · exact (sgnQ_xor _ _).trans (mul_comm _ _)
    simp only [hx, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity, chiSign]
  · simp only [PhiQ]
    have hu (s : Fin d) : uFeat (actSign g Z) s (q s) = sgnQ (epsU g s) * uFeat Z s (q s) := by
      cases q s
      · exact havg _ _ _
      · exact (sgnQ_xor _ _).trans (mul_comm _ _)
    simp only [hu, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity, parityOn_epsU hd]
  · have hs (s : Fin d) : sBar (actSign g Z) s = sgnQ (epsS g s) * sBar Z s := by
      simp only [sBar, actSign, Pi.add_apply, Bool.add_eq_xor, maskSign, sgnQ_xor]
      rw [mul_div_assoc', Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [PhiQ, hs, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity, parityOn_epsS hd]

/-- Swap and cyclic-shift symmetry group `G_swap`: swaps each dual-rail pair in `X` and `U`
and cyclically shifts each `4`-tuple in `S`, fixing all interior variables. -/
private structure GSwap (d : ℕ) where
  xRail : Fin d → Bool
  uRail : Fin d → Bool
  sShift : Fin d → Fin 4

private def gSwapEquivProd (d : ℕ) :
    GSwap d ≃ (Fin d → Bool) × (Fin d → Bool) × (Fin d → Fin 4) where
  toFun σ := (σ.xRail, σ.uRail, σ.sShift)
  invFun p := ⟨p.fst, p.snd.fst, p.snd.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (d : ℕ) : Fintype (GSwap d) :=
  Fintype.ofEquiv _ (gSwapEquivProd d).symm

private instance (d : ℕ) : Nonempty (GSwap d) :=
  ⟨⟨fun _ => false, fun _ => false, fun _ => 0⟩⟩

private def permSwap {d t : ℕ} (σ : GSwap d) : VarB d t → VarB d t
  | .x0 s rail => .x0 s (rail ^^ σ.xRail s)
  | .xInt s i => .xInt s i
  | .u0 s rail => .u0 s (rail ^^ σ.uRail s)
  | .uInt s i => .uInt s i
  | .sBit s j => .sBit s (j + σ.sShift s)

private def actSwap {d t : ℕ} (σ : GSwap d) (Z : VarB d t → Bool) : VarB d t → Bool :=
  fun v => Z (permSwap σ v)

private theorem maskSign_permSwap {d t : ℕ} (g : GSign d) (σ : GSwap d) (v : VarB d t) :
    maskSign g (permSwap σ v) = maskSign g v := by
  cases v <;> rfl

private theorem actSwap_actSign {d t : ℕ} (g : GSign d) (σ : GSwap d) (Z : VarB d t → Bool) :
    actSwap σ (actSign g Z) = actSign g (actSwap σ Z) := by
  funext v
  simp only [actSwap, actSign, Pi.add_apply, maskSign_permSwap]

private theorem avg_sgnQ_xor (f : Bool → Bool) (b : Bool) :
    (sgnQ (f (false ^^ b)) + sgnQ (f (true ^^ b))) / 2 =
      (sgnQ (f false) + sgnQ (f true)) / 2 := by
  cases b <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  ring

private theorem PhiQ_actSwap {d t : ℕ} (σ : GSwap d) (Z : VarB d t → Bool) (j : ColB d t) :
    PhiQ (actSwap σ Z) j = PhiQ Z j := by
  have hx (s : Fin d) (o : Option (Fin (2 ^ t))) :
      xFeat (actSwap σ Z) s o = xFeat Z s o := by
    cases o with
    | none => exact avg_sgnQ_xor (fun r => Z (.x0 s r)) (σ.xRail s)
    | some _ => rfl
  have hu (s : Fin d) (o : Option (Fin (2 ^ t))) :
      uFeat (actSwap σ Z) s o = uFeat Z s o := by
    cases o with
    | none => exact avg_sgnQ_xor (fun r => Z (.u0 s r)) (σ.uRail s)
    | some _ => rfl
  have hs (s : Fin d) : sBar (actSwap σ Z) s = sBar Z s := by
    simp only [sBar, actSwap, permSwap]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (σ.sShift s)) _ _ fun _ => rfl
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiQ, hx]
  · simp only [PhiQ, hu]
  · simp only [PhiQ, hs]

/-! ### Exact `𝔽₂`-linear character analysis of `G_sign` -/

private def varCoeff {d t : ℕ} (v : VarB d t) (idx : GSignIdx d) : Bool :=
  match v with
  | .x0 s _ | .xInt s _ => decide (idx = Sum.inl s)
  | .u0 s _ | .uInt s _ =>
    if h : s.val = 0 then
      match idx with
      | Sum.inl _ => true
      | Sum.inr (Sum.inl _) => true
      | Sum.inr (Sum.inr _) => false
    else
      decide (idx = Sum.inr (Sum.inl ⟨s.val - 1, by omega⟩))
  | .sBit s _ =>
    if h : s.val = 0 then
      match idx with
      | Sum.inl _ => true
      | Sum.inr (Sum.inl _) => false
      | Sum.inr (Sum.inr _) => true
    else
      decide (idx = Sum.inr (Sum.inr ⟨s.val - 1, by omega⟩))

private theorem sum_decide_eq_mul_bool {α : Type*} [Fintype α] [DecidableEq α]
    (k : α) (g : α → Bool) :
    ∑ i : α, decide (i = k) * g i = g k := by
  have h (i : α) : decide (i = k) * g i = if i = k then g i else 0 := by
    by_cases hi : i = k <;>
      simp only [hi, decide_true, decide_false, Bool.mul_eq_and, Bool.true_and, Bool.false_and,
        ↓reduceIte, Bool.zero_eq_false]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem maskSign_eq_sum_varCoeff {d t : ℕ} (g : GSign d) (v : VarB d t) :
    maskSign g v = ∑ idx : GSignIdx d, varCoeff v idx * g idx := by
  cases v with
  | x0 s _ | xInt s _ =>
    exact (sum_decide_eq_mul_bool (Sum.inl s) g).symm
  | u0 s _ | uInt s _ =>
    by_cases h : s.val = 0
    · simp only [maskSign, epsU, varCoeff, h, ↓reduceDIte, chiSign, parityOn_eq_sum, epsX,
        Fintype.sum_sum_type, Bool.mul_eq_and, Bool.true_and, Bool.false_and]
      simp only [← Bool.zero_eq_false, Finset.sum_const_zero, add_zero, Bool.add_eq_xor]
    · simp only [maskSign, epsU, varCoeff, h, ↓reduceDIte]
      exact (sum_decide_eq_mul_bool (Sum.inr (Sum.inl ⟨s.val - 1, by omega⟩)) g).symm
  | sBit s _ =>
    by_cases h : s.val = 0
    · simp only [maskSign, epsS, varCoeff, h, ↓reduceDIte, chiSign, parityOn_eq_sum, epsX,
        Fintype.sum_sum_type, Bool.mul_eq_and, Bool.true_and, Bool.false_and]
      simp only [← Bool.zero_eq_false, Finset.sum_const_zero, zero_add, Bool.add_eq_xor]
    · simp only [maskSign, epsS, varCoeff, h, ↓reduceDIte]
      exact (sum_decide_eq_mul_bool (Sum.inr (Sum.inr ⟨s.val - 1, by omega⟩)) g).symm

private def chiCoeff {d : ℕ} : GSignIdx d → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private def signSupport {d t : ℕ} (T : Finset (VarB d t)) : Finset (GSignIdx d) :=
  Finset.univ.filter fun idx => (chiCoeff idx + ∑ v ∈ T, varCoeff v idx) = true

private theorem expect_signVal_chiSign_mul_chi {d t : ℕ} (T : Finset (VarB d t)) :
    𝔼 g : GSign d, signVal (chiSign g) * chi ℝ T (maskSign g) =
      if signSupport T = ∅ then 1 else 0 := by
  have hchar (g : GSign d) :
      signVal (chiSign g) * chi ℝ T (maskSign g) = chi ℝ (signSupport T) g := by
    rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, ← signVal_xor]
    congr 1
    rw [← Bool.add_eq_xor, parityOn_eq_sum, parityOn_eq_sum]
    have hchi : chiSign g = ∑ idx : GSignIdx d, chiCoeff idx * g idx := by
      simp only [chiSign, parityOn_eq_sum, epsX, Fintype.sum_sum_type, chiCoeff, Bool.mul_eq_and,
        Bool.true_and, Bool.false_and]
      simp only [← Bool.zero_eq_false, Finset.sum_const_zero, add_zero]
    rw [hchi]
    simp only [maskSign_eq_sum_varCoeff]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    have hcoeff :
        ∑ idx : GSignIdx d, (chiCoeff idx * g idx + ∑ v ∈ T, varCoeff v idx * g idx) =
          ∑ idx : GSignIdx d, (chiCoeff idx + ∑ v ∈ T, varCoeff v idx) * g idx := by
      refine Finset.sum_congr rfl fun idx _ => by rw [← Finset.sum_mul, add_mul]
    rw [hcoeff, signSupport, Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    cases chiCoeff idx + ∑ v ∈ T, varCoeff v idx <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.mul_eq_and, Bool.false_and, Bool.true_and,
        Bool.zero_eq_false]
  simp only [hchar, expect_chi]

private def inSlotX {d t : ℕ} (s : Fin d) : VarB d t → Bool
  | .x0 s' _ => decide (s' = s)
  | .xInt s' _ => decide (s' = s)
  | _ => false

private def inSlotU {d t : ℕ} (s : Fin d) : VarB d t → Bool
  | .u0 s' _ => decide (s' = s)
  | .uInt s' _ => decide (s' = s)
  | _ => false

private def inSlotS {d t : ℕ} (s : Fin d) : VarB d t → Bool
  | .sBit s' _ => decide (s' = s)
  | _ => false

private theorem sum_bool_eq_true_iff_odd_filter {α : Type*} (T : Finset α) (P : α → Bool) :
    (∑ v ∈ T, P v) = true ↔ #(T.filter fun v => P v = true) % 2 = 1 := by
  have hpar : (∑ v ∈ T, P v) = parityOn T P := (parityOn_eq_sum T P).symm
  rw [hpar, parityOn, decide_eq_true_eq]

private theorem card_eq_sum_slots {d t : ℕ} (T : Finset (VarB d t)) :
    #T =
      (∑ s : Fin d, #(T.filter fun v => inSlotX s v = true)) +
      (∑ s : Fin d, #(T.filter fun v => inSlotU s v = true)) +
      (∑ s : Fin d, #(T.filter fun v => inSlotS s v = true)) := by
  let slotOf : VarB d t → Fin d ⊕ Fin d ⊕ Fin d
    | .x0 s _ | .xInt s _ => Sum.inl s
    | .u0 s _ | .uInt s _ => Sum.inr (Sum.inl s)
    | .sBit s _ => Sum.inr (Sum.inr s)
  have hfib : #T = ∑ k : Fin d ⊕ Fin d ⊕ Fin d, #(T.filter fun v => slotOf v = k) := by
    symm
    exact (Finset.sum_card_fiberwise_eq_card_filter (s := T) (t := Finset.univ) (g := slotOf)).trans
      (by simp only [Finset.mem_univ, Finset.filter_true])
  rw [hfib]
  simp only [Fintype.sum_sum_type, ← add_assoc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun s _ =>
        congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
      cases v <;> simp only [slotOf, inSlotX, decide_eq_true_eq, Sum.inl.injEq, reduceCtorEq,
        Bool.false_eq_true]
    · refine Finset.sum_congr rfl fun s _ =>
        congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
      cases v <;> simp only [slotOf, inSlotU, decide_eq_true_eq, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, Bool.false_eq_true]
  · refine Finset.sum_congr rfl fun s _ =>
      congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
    cases v <;> simp only [slotOf, inSlotS, decide_eq_true_eq, Sum.inr.injEq, reduceCtorEq,
      Bool.false_eq_true]

/-- Helper for extracting `∀ s, c s = 1` when `∀ s, 1 ≤ c s` and `∑ s, c s ≤ d`. -/
private theorem eq_one_of_one_le_sum_le {d : ℕ} (c : Fin d → ℕ)
    (hge : ∀ s : Fin d, 1 ≤ c s) (hsum : ∑ s : Fin d, c s ≤ d) (s : Fin d) :
    c s = 1 := by
  by_contra hne
  have hgt : 2 ≤ c s := by have := hge s; omega
  have hbig : d + 1 ≤ ∑ s' : Fin d, c s' := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ s)]
    have hrest : d - 1 ≤ ∑ s' ∈ Finset.univ.erase s, c s' := by
      calc d - 1 = ∑ _s' ∈ Finset.univ.erase s, 1 := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun s' _ => hge s'
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 s
    omega
  omega

private theorem dite_val_zero_eq_decide {d : ℕ} (hd : 2 ≤ d) (s' : Fin d) :
    (if _ : s'.val = 0 then true else false) = decide (s' = ⟨0, by omega⟩) := by
  by_cases h : s'.val = 0
  · simp only [h, ↓reduceDIte]; exact (decide_eq_true (Fin.ext h)).symm
  · simp only [h, ↓reduceDIte]; exact (decide_eq_false fun heq => h (congrArg Fin.val heq)).symm

private theorem fin_slot_tail_eq {d : ℕ} (hd : 2 ≤ d) (s' : Fin d) (j : Fin (d - 1)) :
    (if _ : s'.val = 0 then (true : Bool) else decide (j = ⟨s'.val - 1, by omega⟩)) =
      decide (s' = ⟨0, by omega⟩) + decide (s' = ⟨j.val + 1, by omega⟩) := by
  have hjlt := j.isLt
  have hslt := s'.isLt
  by_cases h : s'.val = 0
  · have h2 : s' ≠ ⟨j.val + 1, by omega⟩ := fun heq => by
      have hv := congrArg Fin.val heq; simp only at hv; omega
    simp only [h, ↓reduceDIte, h2, decide_false, Bool.add_eq_xor, Bool.xor_false]
    exact (decide_eq_true (Fin.ext h)).symm
  · have h1 : s' ≠ ⟨0, by omega⟩ := fun heq => h (congrArg Fin.val heq)
    simp only [h, ↓reduceDIte, h1, decide_false, Bool.add_eq_xor, Bool.false_xor]
    exact decide_eq_decide.2 (by simp only [Fin.ext_iff]; omega)

private theorem varCoeff_inl {d t : ℕ} (hd : 2 ≤ d) (s : Fin d) (v : VarB d t) :
    varCoeff v (Sum.inl s) =
      inSlotX s v + inSlotU ⟨0, by omega⟩ v + inSlotS ⟨0, by omega⟩ v := by
  cases v with
  | x0 s' _ | xInt s' _ =>
    simp only [varCoeff, inSlotX, inSlotU, inSlotS, Sum.inl.injEq, Bool.add_eq_xor, Bool.xor_false]
    exact decide_eq_decide.2 eq_comm
  | u0 s' _ | uInt s' _ =>
    simp only [varCoeff, inSlotX, inSlotU, inSlotS, reduceCtorEq, decide_false, Bool.add_eq_xor,
      Bool.false_xor, Bool.xor_false]
    exact dite_val_zero_eq_decide hd s'
  | sBit s' _ =>
    simp only [varCoeff, inSlotX, inSlotU, inSlotS, reduceCtorEq, decide_false, Bool.add_eq_xor,
      Bool.false_xor]
    exact dite_val_zero_eq_decide hd s'

private theorem varCoeff_inr_inl {d t : ℕ} (hd : 2 ≤ d) (j : Fin (d - 1)) (v : VarB d t) :
    varCoeff v (Sum.inr (Sum.inl j)) =
      inSlotU ⟨0, by omega⟩ v + inSlotU ⟨j.val + 1, by omega⟩ v := by
  cases v with
  | x0 _ _ | xInt _ _ =>
    simp only [varCoeff, inSlotU, reduceCtorEq, decide_false, Bool.add_eq_xor, Bool.xor_false]
  | u0 s' _ | uInt s' _ =>
    simp only [varCoeff, inSlotU, Sum.inr.injEq, Sum.inl.injEq]
    exact fin_slot_tail_eq hd s' j
  | sBit s' _ =>
    simp only [varCoeff, inSlotU, Sum.inr.injEq, reduceCtorEq, decide_false, Bool.add_eq_xor,
      Bool.xor_false]
    split_ifs <;> rfl

private theorem varCoeff_inr_inr {d t : ℕ} (hd : 2 ≤ d) (j : Fin (d - 1)) (v : VarB d t) :
    varCoeff v (Sum.inr (Sum.inr j)) =
      inSlotS ⟨0, by omega⟩ v + inSlotS ⟨j.val + 1, by omega⟩ v := by
  cases v with
  | x0 _ _ | xInt _ _ =>
    simp only [varCoeff, inSlotS, reduceCtorEq, decide_false, Bool.add_eq_xor, Bool.xor_false]
  | u0 s' _ | uInt s' _ =>
    simp only [varCoeff, inSlotS, Sum.inr.injEq, reduceCtorEq, decide_false, Bool.add_eq_xor,
      Bool.xor_false]
    split_ifs <;> rfl
  | sBit s' _ =>
    simp only [varCoeff, inSlotS, Sum.inr.injEq]
    exact fin_slot_tail_eq hd s' j

/-- Classification of degree-`≤ d` monomials surviving `G_sign`: they pick exactly one variable
from each of the `d` slots within a single block (`X`, `U`, or `S`). -/
private theorem classify_surviving_sign {d t : ℕ} (hd : 2 ≤ d)
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hsupp : signSupport T = ∅) :
    ((∀ s : Fin d, #(T.filter fun v => inSlotX s v = true) = 1) ∧
     (∀ s : Fin d, #(T.filter fun v => inSlotU s v = true) = 0) ∧
     (∀ s : Fin d, #(T.filter fun v => inSlotS s v = true) = 0)) ∨
    ((∀ s : Fin d, #(T.filter fun v => inSlotX s v = true) = 0) ∧
     (∀ s : Fin d, #(T.filter fun v => inSlotU s v = true) = 1) ∧
     (∀ s : Fin d, #(T.filter fun v => inSlotS s v = true) = 0)) ∨
    ((∀ s : Fin d, #(T.filter fun v => inSlotX s v = true) = 0) ∧
     (∀ s : Fin d, #(T.filter fun v => inSlotU s v = true) = 0) ∧
     (∀ s : Fin d, #(T.filter fun v => inSlotS s v = true) = 1)) := by
  let s0 : Fin d := ⟨0, by omega⟩
  have hzero (idx : GSignIdx d) : (chiCoeff idx + ∑ v ∈ T, varCoeff v idx) = false := by
    have hnot : idx ∉ signSupport T := by rw [hsupp]; exact Finset.notMem_empty idx
    simp only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact Bool.eq_false_iff.2 hnot
  let pX (s : Fin d) : Bool := ∑ v ∈ T, inSlotX s v
  let pU (s : Fin d) : Bool := ∑ v ∈ T, inSlotU s v
  let pS (s : Fin d) : Bool := ∑ v ∈ T, inSlotS s v
  have hp_const (p : Fin d → Bool)
      (hstep : ∀ k : Fin (d - 1), (p s0 ^^ p ⟨k.val + 1, by omega⟩) = false) (s : Fin d) :
      p s = p s0 := by
    by_cases h : s.val = 0
    · rw [show s = s0 from Fin.ext h]
    · have hxor := hstep ⟨s.val - 1, by omega⟩
      have hs_eq : (⟨s.val - 1 + 1, by omega⟩ : Fin d) = s := Fin.ext (by simp only; omega)
      rw [hs_eq] at hxor
      cases h1 : p s0 <;> cases h2 : p s <;> rw [h1, h2] at hxor <;> cases hxor
  have hpU_const (s : Fin d) : pU s = pU s0 := hp_const pU (fun k => by
    have hz := hzero (Sum.inr (Sum.inl k))
    simp only [chiCoeff, varCoeff_inr_inl hd, Finset.sum_add_distrib] at hz
    simpa only [pU, s0, Bool.add_eq_xor, Bool.false_xor] using hz) s
  have hpS_const (s : Fin d) : pS s = pS s0 := hp_const pS (fun k => by
    have hz := hzero (Sum.inr (Sum.inr k))
    simp only [chiCoeff, varCoeff_inr_inr hd, Finset.sum_add_distrib] at hz
    simpa only [pS, s0, Bool.add_eq_xor, Bool.false_xor] using hz) s
  have hpX_eq (s : Fin d) : (true ^^ (pX s ^^ pU s0 ^^ pS s0)) = false := by
    have hz := hzero (Sum.inl s)
    simp only [chiCoeff, varCoeff_inl hd, Finset.sum_add_distrib] at hz
    simpa only [pX, pU, pS, s0, Bool.add_eq_xor] using hz
  have hpX_const (s : Fin d) : pX s = pX s0 := by
    have h1 := hpX_eq s
    have h2 := hpX_eq s0
    revert h1 h2
    generalize pX s = a
    generalize pX s0 = b
    generalize pU s0 = u
    generalize pS s0 = w
    decide +revert
  have hsum_le :
      (∑ s : Fin d, #(T.filter fun v => inSlotX s v = true)) +
      (∑ s : Fin d, #(T.filter fun v => inSlotU s v = true)) +
      (∑ s : Fin d, #(T.filter fun v => inSlotS s v = true)) ≤ d := by
    rw [← card_eq_sum_slots]; exact hcard
  have hAtLeastOne : pX s0 = true ∨ pU s0 = true ∨ pS s0 = true := by
    have h1 := hpX_eq s0
    revert h1
    generalize pX s0 = a
    generalize pU s0 = u
    generalize pS s0 = w
    decide +revert
  have hblock (a b c : Fin d → ℕ) (hge : ∀ s, 1 ≤ a s)
      (hle : (∑ s, a s) + (∑ s, b s) + (∑ s, c s) ≤ d) :
      (∀ s, a s = 1) ∧ (∀ s, b s = 0) ∧ (∀ s, c s = 0) := by
    have hsumA : d ≤ ∑ s : Fin d, a s := by
      calc d = ∑ _s : Fin d, 1 := by simp only [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ ∑ s : Fin d, a s := Finset.sum_le_sum fun s _ => hge s
    have hb0 : ∑ s : Fin d, b s = 0 := by omega
    have hc0 : ∑ s : Fin d, c s = 0 := by omega
    refine ⟨eq_one_of_one_le_sum_le a hge (by omega), fun s => ?_, fun s => ?_⟩
    · exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s)).trans hb0.le)
    · exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s)).trans hc0.le)
  let cX (s : Fin d) : ℕ := #(T.filter fun v => inSlotX s v = true)
  let cU (s : Fin d) : ℕ := #(T.filter fun v => inSlotU s v = true)
  let cS (s : Fin d) : ℕ := #(T.filter fun v => inSlotS s v = true)
  rcases hAtLeastOne with hX | hU | hS
  · left
    exact hblock cX cU cS (fun s => by
      have := (sum_bool_eq_true_iff_odd_filter T (inSlotX s)).1 ((hpX_const s).trans hX)
      change 1 ≤ #(T.filter fun v => inSlotX s v = true); omega) hsum_le
  · right; left
    have ⟨hu, hx, hs⟩ := hblock cU cX cS (fun s => by
      have := (sum_bool_eq_true_iff_odd_filter T (inSlotU s)).1 ((hpU_const s).trans hU)
      change 1 ≤ #(T.filter fun v => inSlotU s v = true); omega)
      (by dsimp only [cX, cU, cS]; omega)
    exact ⟨hx, hu, hs⟩
  · right; right
    have ⟨hs, hx, hu⟩ := hblock cS cX cU (fun s => by
      have := (sum_bool_eq_true_iff_odd_filter T (inSlotS s)).1 ((hpS_const s).trans hS)
      change 1 ≤ #(T.filter fun v => inSlotS s v = true); omega)
      (by dsimp only [cX, cU, cS]; omega)
    exact ⟨hx, hu, hs⟩

private theorem expect_gSwap_proj {α β : Type*} [Fintype α] [Nonempty α] [Finite β] [Nonempty β]
    {d : ℕ} (e : GSwap d ≃ α × β) (F : α → ℝ) :
    𝔼 σ : GSwap d, F (e σ).1 = 𝔼 a : α, F a := by
  have : Fintype β := Fintype.ofFinite β
  rw [Fintype.expect_equiv e (fun σ => F (e σ).1) (fun p => F p.1) fun _ => rfl]
  simp only [expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

private theorem expect_gSwap_xRail {d : ℕ} (F : (Fin d → Bool) → ℝ) :
    𝔼 σ : GSwap d, F σ.xRail = 𝔼 a : Fin d → Bool, F a :=
  expect_gSwap_proj (gSwapEquivProd d) F

private theorem expect_gSwap_uRail {d : ℕ} (F : (Fin d → Bool) → ℝ) :
    𝔼 σ : GSwap d, F σ.uRail = 𝔼 a : Fin d → Bool, F a :=
  expect_gSwap_proj
    ((gSwapEquivProd d).trans
      { toFun := fun p => (p.2.1, (p.1, p.2.2))
        invFun := fun p => (p.2.1, (p.1, p.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) F

private theorem expect_gSwap_sShift {d : ℕ} (F : (Fin d → Fin 4) → ℝ) :
    𝔼 σ : GSwap d, F σ.sShift = 𝔼 a : Fin d → Fin 4, F a := by
  rw [Fintype.expect_equiv (gSwapEquivProd d) (fun σ => F σ.sShift) (fun p => F p.snd.snd)
    fun _ => rfl]
  simp only [expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- Feature column associated to a `G_sign`-surviving monomial `T`. -/
private noncomputable def colOfT {d t : ℕ} (T : Finset (VarB d t)) : ColB d t :=
  if ∃ s : Fin d, ∃ v ∈ T, inSlotX s v = true then
    Sum.inl fun s =>
      if h : ∃ i : Fin (2 ^ t), VarB.xInt s i ∈ T then some (Classical.choose h) else none
  else if ∃ s : Fin d, ∃ v ∈ T, inSlotU s v = true then
    Sum.inr (Sum.inl fun s =>
      if h : ∃ i : Fin (2 ^ t), VarB.uInt s i ∈ T then some (Classical.choose h) else none)
  else
    Sum.inr (Sum.inr ())

private theorem eq_image_of_inj_subset {d t : ℕ} {T : Finset (VarB d t)} (hcard : #T ≤ d)
    {f : Fin d → VarB d t} (hmem : ∀ s, f s ∈ T) (hinj : Function.Injective f) :
    T = Finset.univ.image f := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hv
    exact hmem s
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hcard

private theorem not_exists_of_filter_zero {d t : ℕ} {T : Finset (VarB d t)}
    {P : Fin d → VarB d t → Bool} (h0 : ∀ s : Fin d, #(T.filter fun w => P s w = true) = 0) :
    ¬ ∃ s : Fin d, ∃ v ∈ T, P s v = true := by
  rintro ⟨s, v, hv, hvs⟩
  have hm : v ∈ T.filter (fun w => P s w = true) := Finset.mem_filter.2 ⟨hv, hvs⟩
  rw [Finset.card_eq_zero.1 (h0 s)] at hm
  exact Finset.notMem_empty _ hm

/-- Unified `G_swap` expectation helper for both `X`-block and `U`-block surviving monomials. -/
private theorem expect_swap_chi_railBlock {d t : ℕ} {T : Finset (VarB d t)} (hcard : #T ≤ d)
    (slot : Fin d → VarB d t → Bool)
    (railVar : Fin d → Bool → VarB d t) (intVar : Fin d → Fin (2 ^ t) → VarB d t)
    (proj : GSwap d → Fin d → Bool) (feat : (VarB d t → Bool) → Fin d → Option (Fin (2 ^ t)) → ℚ)
    (hcount : ∀ s : Fin d, #(T.filter fun w => slot s w = true) = 1)
    (hslot_iff : ∀ s v, slot s v = true ↔ (∃ r, v = railVar s r) ∨ (∃ i, v = intVar s i))
    (hslot_inj : ∀ s₁ s₂ v, slot s₁ v = true → slot s₂ v = true → s₁ = s₂)
    (hr_ne_i : ∀ s r i, railVar s r ≠ intVar s i)
    (hrail_inj : ∀ s r₁ r₂, railVar s r₁ = railVar s r₂ → r₁ = r₂)
    (hint_inj : ∀ s i₁ i₂, intVar s i₁ = intVar s i₂ → i₁ = i₂)
    (hperm_rail : ∀ σ s r, permSwap σ (railVar s r) = railVar s (r ^^ proj σ s))
    (hperm_int : ∀ σ s i, permSwap σ (intVar s i) = intVar s i)
    (hexp_proj : ∀ F : (Fin d → Bool) → ℝ, 𝔼 σ : GSwap d, F (proj σ) = 𝔼 a : Fin d → Bool, F a)
    (hfeat_none : ∀ Z s, (feat Z s none : ℝ) = (signVal (Z (railVar s false)) +
        signVal (Z (railVar s true))) / 2)
    (hfeat_some : ∀ Z s i, (feat Z s (some i) : ℝ) = signVal (Z (intVar s i)))
    (Z : VarB d t → Bool) :
    𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z) =
      ∏ s : Fin d, (feat Z s (if h : ∃ i : Fin (2 ^ t), intVar s i ∈ T then
        some (Classical.choose h) else none) : ℝ) := by
  choose f hf using fun s => Finset.card_eq_one.1 (hcount s)
  have hf_mem (s : Fin d) : f s ∈ T ∧ slot s (f s) = true :=
    Finset.mem_filter.1 (hf s ▸ Finset.mem_singleton_self _)
  have hf_inj : Function.Injective f := fun s₁ s₂ heq =>
    hslot_inj s₁ s₂ (f s₂) (heq ▸ (hf_mem s₁).2) (hf_mem s₂).2
  have hT_eq := eq_image_of_inj_subset hcard (fun s => (hf_mem s).1) hf_inj
  let step (s : Fin d) (b : Bool) : ℝ :=
    if h : ∃ r, f s = railVar s r then signVal (Z (railVar s (Classical.choose h ^^ b)))
    else signVal (Z (f s))
  have hchi (σ : GSwap d) : chi ℝ T (actSwap σ Z) = ∏ s : Fin d, step s (proj σ s) := by
    rw [chi_eq_prod_signVal, hT_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rcases (hslot_iff s (f s)).1 (hf_mem s).2 with ⟨r, hr⟩ | ⟨i, hi⟩
    · have hex : ∃ r', f s = railVar s r' := ⟨r, hr⟩
      have hrb : Classical.choose hex = r :=
        hrail_inj s _ _ ((Classical.choose_spec hex).symm.trans hr)
      dsimp only [actSwap, step]
      rw [dite_eq_left hex, hrb, hr, hperm_rail]
    · have hnot : ¬ ∃ r, f s = railVar s r := by
        rintro ⟨r, hr⟩; exact hr_ne_i s r i (hr.symm.trans hi)
      dsimp only [actSwap, step]
      rw [dite_eq_right hnot, hi, hperm_int]
  simp only [hchi]
  rw [hexp_proj (fun a => ∏ s : Fin d, step s (a s)), expect_pi_prod step]
  refine Finset.prod_congr rfl fun s _ => ?_
  rcases (hslot_iff s (f s)).1 (hf_mem s).2 with ⟨r, hr⟩ | ⟨i, hi⟩
  · have hnot : ¬ ∃ i, intVar s i ∈ T := by
      rintro ⟨i, hi⟩
      have hm : intVar s i ∈ T.filter (fun w => slot s w = true) :=
        Finset.mem_filter.2 ⟨hi, (hslot_iff s _).2 (Or.inr ⟨i, rfl⟩)⟩
      rw [hf s, Finset.mem_singleton, hr] at hm; exact hr_ne_i s r i hm.symm
    have hex : ∃ r', f s = railVar s r' := ⟨r, hr⟩
    simp only [hnot, ↓reduceDIte, hfeat_none, step, hex, expect_eq_sum_div_card,
      Finset.card_univ, Fintype.card_bool, Fintype.sum_bool, Nat.cast_ofNat]
    cases Classical.choose hex <;> simp; ring
  · have hex : ∃ i', intVar s i' ∈ T := ⟨i, hi ▸ (hf_mem s).1⟩
    have hchoose : Classical.choose hex = i := by
      have hm : intVar s (Classical.choose hex) ∈ T.filter (fun w => slot s w = true) :=
        Finset.mem_filter.2 ⟨Classical.choose_spec hex, (hslot_iff s _).2 (Or.inr ⟨_, rfl⟩)⟩
      rw [hf s, Finset.mem_singleton, hi] at hm; exact hint_inj s _ _ hm
    have hnot : ¬ ∃ r, f s = railVar s r := by
      rintro ⟨r, hr⟩; exact hr_ne_i s r i (hr.symm.trans hi)
    simp only [hex, ↓reduceDIte, hchoose, hfeat_some, step, hnot]
    rw [hi, expect_const Finset.univ_nonempty]

private theorem expect_swap_chi_surviving {d t : ℕ} (hd : 2 ≤ d)
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hsupp : signSupport T = ∅)
    (Z : VarB d t → Bool) :
    𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z) = PhiR Z (colOfT T) := by
  have hclass := classify_surviving_sign hd hcard hsupp
  let s0 : Fin d := ⟨0, by omega⟩
  rcases hclass with ⟨hX, _, _⟩ | ⟨hX, hU, _⟩ | ⟨hX, hU, hS⟩
  · obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 (hX s0)
    have hexX : ∃ s : Fin d, ∃ v ∈ T, inSlotX s v = true :=
      ⟨s0, v0, Finset.mem_filter.1 (hv0 ▸ Finset.mem_singleton_self _)⟩
    simp only [colOfT, hexX, ↓reduceIte, PhiR, PhiQ, Rat.cast_prod]
    refine expect_swap_chi_railBlock hcard inSlotX VarB.x0 VarB.xInt GSwap.xRail xFeat hX
      (fun s v => by cases v <;> simp [inSlotX, eq_comm])
      (fun s₁ s₂ v h1 h2 => by cases v <;> simp_all [inSlotX])
      (fun _ _ _ h => by cases h) (fun _ _ _ h => (VarB.x0.inj h).2)
      (fun _ _ _ h => (VarB.xInt.inj h).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) expect_gSwap_xRail
      (fun Z s => by simp [xFeat, sgnQ_cast]) (fun Z s i => by simp [xFeat, sgnQ_cast]) Z
  · obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 (hU s0)
    have hexU : ∃ s : Fin d, ∃ v ∈ T, inSlotU s v = true :=
      ⟨s0, v0, Finset.mem_filter.1 (hv0 ▸ Finset.mem_singleton_self _)⟩
    simp only [colOfT, not_exists_of_filter_zero hX, hexU, ↓reduceIte, PhiR, PhiQ, Rat.cast_prod]
    refine expect_swap_chi_railBlock hcard inSlotU VarB.u0 VarB.uInt GSwap.uRail uFeat hU
      (fun s v => by cases v <;> simp [inSlotU, eq_comm])
      (fun s₁ s₂ v h1 h2 => by cases v <;> simp_all [inSlotU])
      (fun _ _ _ h => by cases h) (fun _ _ _ h => (VarB.u0.inj h).2)
      (fun _ _ _ h => (VarB.uInt.inj h).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) expect_gSwap_uRail
      (fun Z s => by simp [uFeat, sgnQ_cast]) (fun Z s i => by simp [uFeat, sgnQ_cast]) Z
  · choose f hf using fun s => Finset.card_eq_one.1 (hS s)
    have hf_mem (s : Fin d) : f s ∈ T ∧ inSlotS s (f s) = true :=
      Finset.mem_filter.1 (hf s ▸ Finset.mem_singleton_self _)
    have hf_inj : Function.Injective f := fun s₁ s₂ heq => by
      have h1 := (hf_mem s₁).right; have h2 := (hf_mem s₂).right; rw [heq] at h1
      cases hv : f s₂ <;> simp only [hv, inSlotS, decide_eq_true_eq, Bool.false_eq_true] at h1 h2
      exact h1.symm.trans h2
    have hT_eq := eq_image_of_inj_subset hcard (fun s => (hf_mem s).left) hf_inj
    simp only [colOfT, not_exists_of_filter_zero hX, not_exists_of_filter_zero hU, ↓reduceIte]
    let stepS (s : Fin d) (k : Fin 4) : ℝ :=
      signVal (Z (match f s with | .sBit s' j => .sBit s' (j + k) | v => v))
    have hchi (σ : GSwap d) : chi ℝ T (actSwap σ Z) = ∏ s : Fin d, stepS s (σ.sShift s) := by
      rw [chi_eq_prod_signVal, hT_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hslot := (hf_mem s).right
      cases hv : f s <;> simp only [hv, inSlotS, decide_eq_true_eq, Bool.false_eq_true] at hslot
      subst hslot; simp only [actSwap, permSwap, stepS, hv]
    simp only [hchi]
    rw [expect_gSwap_sShift (fun a => ∏ s : Fin d, stepS s (a s)), expect_pi_prod stepS]
    simp only [PhiR, PhiQ, Rat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hslot := (hf_mem s).right
    cases hv : f s with
    | sBit s' k =>
      simp only [hv, inSlotS, decide_eq_true_eq] at hslot; subst hslot
      simp only [stepS, hv, sBar, Rat.cast_div, Rat.cast_sum, Rat.cast_ofNat, sgnQ_cast,
        expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      congr 1; exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl
    | x0 _ _ | xInt _ _ | u0 _ _ | uInt _ _ =>
      simp only [hv, inSlotS, Bool.false_eq_true] at hslot

private theorem targetSet_survives {d t : ℕ} (hd : 2 ≤ d) :
    signSupport (targetSet d t) = ∅ := by
  have hX (s : Fin d) : ∑ v ∈ targetSet d t, inSlotX s v = false := by
    rw [targetSet, Finset.sum_image (fun _ _ _ _ h => (VarB.uInt.inj h).left)]
    exact Finset.sum_eq_zero fun _ _ => rfl
  have hS (s : Fin d) : ∑ v ∈ targetSet d t, inSlotS s v = false := by
    rw [targetSet, Finset.sum_image (fun _ _ _ _ h => (VarB.uInt.inj h).left)]
    exact Finset.sum_eq_zero fun _ _ => rfl
  have hU (s : Fin d) : ∑ v ∈ targetSet d t, inSlotU s v = true := by
    rw [targetSet, Finset.sum_image (fun _ _ _ _ h => (VarB.uInt.inj h).left)]
    rw [Finset.sum_eq_single s]
    · simp only [inSlotU, decide_true]
    · intro s' _ hs'; simp only [inSlotU, hs', decide_false, Bool.zero_eq_false]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  ext idx
  simp only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  rcases idx with s | (j | j)
  · simp only [chiCoeff, varCoeff_inl hd, Finset.sum_add_distrib, hX, hU, hS]; decide
  · simp only [chiCoeff, varCoeff_inr_inl hd, Finset.sum_add_distrib, hU]; decide
  · simp only [chiCoeff, varCoeff_inr_inr hd, Finset.sum_add_distrib, hS]; decide

private theorem colOfT_targetSet {d t : ℕ} (hd : 2 ≤ d) :
    colOfT (targetSet d t) = targetCol d t := by
  let s0 : Fin d := ⟨0, by omega⟩
  have hnotX : ¬ ∃ s : Fin d, ∃ v ∈ targetSet d t, inSlotX s v = true := by
    rintro ⟨s, v, hv, hvs⟩
    rw [targetSet, Finset.mem_image] at hv
    obtain ⟨s', _, rfl⟩ := hv
    simp only [inSlotX, Bool.false_eq_true] at hvs
  have hexU : ∃ s : Fin d, ∃ v ∈ targetSet d t, inSlotU s v = true := by
    refine ⟨s0, VarB.uInt s0 (eInt d t (lastM d t) s0),
      Finset.mem_image.2 ⟨s0, Finset.mem_univ s0, rfl⟩, ?_⟩
    simp only [inSlotU, decide_true]
  simp only [colOfT, hnotX, hexU, ↓reduceIte, targetCol]
  congr 2
  funext s
  have hex : ∃ i : Fin (2 ^ t), VarB.uInt s i ∈ targetSet d t :=
    ⟨eInt d t (lastM d t) s, Finset.mem_image.2 ⟨s, Finset.mem_univ s, rfl⟩⟩
  simp only [hex, ↓reduceDIte, intEmbed]
  congr 1
  set chosen := Classical.choose hex
  have hspec : VarB.uInt s chosen ∈ targetSet d t := Classical.choose_spec hex
  simp only [targetSet, Finset.mem_image, Finset.mem_univ, true_and] at hspec
  obtain ⟨s', heq⟩ := hspec
  have hpair := VarB.uInt.inj heq
  rw [← hpair.right, hpair.left]

private theorem eq_targetSet_of_colOfT_eq_targetCol {d t : ℕ}
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hcol : colOfT T = targetCol d t) :
    T = targetSet d t := by
  have hsub : targetSet d t ⊆ T := by
    intro v hv
    rw [targetSet, Finset.mem_image] at hv
    obtain ⟨s, _, rfl⟩ := hv
    by_cases h1 : ∃ s' : Fin d, ∃ w ∈ T, inSlotX s' w = true
    · simp only [colOfT, h1, ↓reduceIte, targetCol] at hcol
      cases hcol
    · by_cases h2 : ∃ s' : Fin d, ∃ w ∈ T, inSlotU s' w = true
      · simp only [colOfT, h1, h2, ↓reduceIte, targetCol] at hcol
        have hfn := congrFun (Sum.inl.inj (Sum.inr.inj hcol)) s
        simp only [intEmbed] at hfn
        by_cases hex : ∃ i : Fin (2 ^ t), VarB.uInt s i ∈ T
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at hfn
          rw [← hfn]
          exact Classical.choose_spec hex
        · simp only [hex, ↓reduceDIte, reduceCtorEq] at hfn
      · simp only [colOfT, h1, h2, ↓reduceIte, targetCol] at hcol
        cases hcol
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_targetSet]; exact hcard)).symm

/-- The `G_sign × G_swap`-equivariant projection `q̃` of a real function `q`. -/
private noncomputable def qTilde {d t : ℕ} (q : (VarB d t → Bool) → ℝ)
    (Z : VarB d t → Bool) : ℝ :=
  𝔼 g : GSign d, 𝔼 σ : GSwap d, signVal (chiSign g) * q (actSwap σ (actSign g Z))

/-- Projected feature weights `w̃` of `q̃` in the `Φ` basis. -/
private noncomputable def wTilde {d t : ℕ} (q : (VarB d t → Bool) → ℝ) : ColB d t → ℝ :=
  fun j =>
    ∑ T ∈ (Finset.univ.filter fun T : Finset (VarB d t) =>
      #T ≤ d ∧ signSupport T = ∅ ∧ colOfT T = j), fourierCoeff q T

private theorem qTilde_eq_sum_wTilde {d t : ℕ} (hd : 2 ≤ d)
    {q : (VarB d t → Bool) → ℝ} (hdeg : ∀ T : Finset (VarB d t), d < #T → fourierCoeff q T = 0)
    (Z : VarB d t → Bool) :
    qTilde q Z = ∑ j : ColB d t, wTilde q j * PhiR Z j := by
  have hexp :
      qTilde q Z =
        ∑ T : Finset (VarB d t), fourierCoeff q T *
          ((𝔼 g : GSign d, signVal (chiSign g) * chi ℝ T (maskSign g)) *
           (𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z))) := by
    simp only [qTilde]
    have hinner (g : GSign d) (σ : GSwap d) :
        signVal (chiSign g) * q (actSwap σ (actSign g Z)) =
          ∑ T : Finset (VarB d t),
            (fourierCoeff q T * (signVal (chiSign g) * chi ℝ T (maskSign g))) *
              chi ℝ T (actSwap σ Z) := by
      rw [← sum_fourierCoeff_mul_chi q (actSwap σ (actSign g Z)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [actSwap_actSign, actSign, chi_add]
      ring
    simp only [hinner]
    have hcomm (g : GSign d) :
        𝔼 σ : GSwap d,
            ∑ T : Finset (VarB d t),
              (fourierCoeff q T * (signVal (chiSign g) * chi ℝ T (maskSign g))) *
                chi ℝ T (actSwap σ Z) =
          ∑ T : Finset (VarB d t),
            (fourierCoeff q T * (signVal (chiSign g) * chi ℝ T (maskSign g))) *
              (𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z)) := by
      rw [expect_sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← mul_expect]
    simp only [hcomm]
    rw [expect_sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← expect_mul, ← mul_expect, mul_assoc]
  rw [hexp]
  have hsurv :
      ∑ T : Finset (VarB d t), fourierCoeff q T *
          ((𝔼 g : GSign d, signVal (chiSign g) * chi ℝ T (maskSign g)) *
           (𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z))) =
        ∑ T ∈ (Finset.univ.filter fun T : Finset (VarB d t) =>
            #T ≤ d ∧ signSupport T = ∅),
          fourierCoeff q T * PhiR Z (colOfT T) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [expect_signVal_chiSign_mul_chi]
    by_cases hle : #T ≤ d
    · by_cases hsupp : signSupport T = ∅
      · simp only [hle, hsupp, and_self, ↓reduceIte, one_mul,
          expect_swap_chi_surviving hd hle hsupp Z]
      · simp only [hle, hsupp, and_false, ↓reduceIte, zero_mul, mul_zero]
    · have hgt : d < #T := Nat.lt_of_not_le hle
      simp only [hle, false_and, ↓reduceIte, hdeg T hgt, zero_mul]
  rw [hsurv]
  have hfib :=
    Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun T : Finset (VarB d t) => #T ≤ d ∧ signSupport T = ∅)
      (t := (Finset.univ : Finset (ColB d t)))
      (g := colOfT)
      (f := fun T => fourierCoeff q T * PhiR Z (colOfT T))
      (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wTilde, Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr (by ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc]) fun T hT => ?_
  have hcol : colOfT T = j := (Finset.mem_filter.1 hT).right.right.right
  rw [hcol]

private theorem wTilde_targetCol {d t : ℕ} (hd : 2 ≤ d) (q : (VarB d t → Bool) → ℝ) :
    wTilde q (targetCol d t) = fourierCoeff q (targetSet d t) := by
  simp only [wTilde]
  have hfilt :
      (Finset.univ.filter fun T : Finset (VarB d t) =>
        #T ≤ d ∧ signSupport T = ∅ ∧ colOfT T = targetCol d t) = {targetSet d t} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _, hcol⟩
      exact eq_targetSet_of_colOfT_eq_targetCol hcard hcol
    · rintro rfl
      exact ⟨by rw [card_targetSet], targetSet_survives hd, colOfT_targetSet hd⟩
  rw [hfilt, Finset.sum_singleton]

/-! ### Construction of the non-vanishing PTF `gB` and lower bound on `VarB d t` -/

/-- Perturbing any rational linear combination of `PhiQ` by `eps = 1 / (2 * 2^d * D)` yields a
nowhere-vanishing degree-`d` PTF with `0 < eps < 1`. -/
private theorem exists_nonvanishing_varB_ptf {d t : ℕ} (wStar : ColB d t → ℚ) :
    ∃ eps : ℚ, 0 < eps ∧ eps < 1 ∧
      IsPTF d (fun Z : VarB d t → Bool =>
        decide ((∑ j : ColB d t, wStar j * PhiQ Z j) + eps < 0)) := by
  obtain ⟨D1, hD1_pos, c, hc_eq⟩ := exists_pos_nat_mul_rat_eq_int wStar
  let eps : ℚ := 1 / (2 * (2 : ℚ) ^ d * (D1 : ℚ))
  have hD1Q : (0 : ℚ) < D1 := Nat.cast_pos.2 hD1_pos
  have heps_pos : 0 < eps := by positivity
  have heps_lt_one : eps < 1 := by
    have hD1_ge : (1 : ℚ) ≤ D1 := by exact_mod_cast hD1_pos
    have h2d_ge : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
    exact (div_lt_one (by positivity)).2 (by nlinarith)
  let PQ : (VarB d t → Bool) → ℚ := fun Z => (∑ j : ColB d t, wStar j * PhiQ Z j) + eps
  have hPQ_ne (Z : VarB d t → Bool) : (PQ Z : ℝ) ≠ 0 := by
    intro hzeroR
    have hzero : PQ Z = 0 := by exact_mod_cast hzeroR
    choose mPhi hmPhi using fun j => exists_int_two_pow_mul_PhiQ Z j
    have hK : (2 : ℚ) ^ d * (D1 : ℚ) * ∑ j : ColB d t, wStar j * PhiQ Z j =
        ((∑ j : ColB d t, c j * mPhi j : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc (2 : ℚ) ^ d * (D1 : ℚ) * (wStar j * PhiQ Z j)
          = ((D1 : ℚ) * wStar j) * ((2 : ℚ) ^ d * PhiQ Z j) := by ring
        _ = (c j : ℚ) * (mPhi j : ℚ) := by rw [← hc_eq j, hmPhi j]
        _ = ((c j * mPhi j : ℤ) : ℚ) := by push_cast; rfl
    have hodd : 2 * (2 : ℚ) ^ d * (D1 : ℚ) * PQ Z =
        ((2 * ∑ j : ColB d t, c j * mPhi j + 1 : ℤ) : ℚ) := by
      simp only [PQ, eps, mul_add]
      rw [mul_one_div_cancel (by positivity : (2 : ℚ) * (2 : ℚ) ^ d * (D1 : ℚ) ≠ 0)]
      have h2K : 2 * (2 : ℚ) ^ d * (D1 : ℚ) * ∑ j : ColB d t, wStar j * PhiQ Z j =
          2 * ((∑ j : ColB d t, c j * mPhi j : ℤ) : ℚ) := by
        rw [← hK]; ring
      rw [h2K]; push_cast; rfl
    rw [hzero, mul_zero] at hodd
    have : (2 * ∑ j : ColB d t, c j * mPhi j + 1 : ℤ) = 0 :=
      Int.cast_injective (α := ℚ) (by simpa only [Int.cast_zero] using hodd.symm)
    omega
  have hdeg : (fun Z : VarB d t → Bool => (PQ Z : ℝ)) ∈ lowDegree ℝ (VarB d t) d := by
    have hPR : (fun Z : VarB d t → Bool => (PQ Z : ℝ)) =
        (∑ j : ColB d t, (wStar j : ℝ) • fun Z => PhiR Z j) + fun _ => (eps : ℝ) := by
      funext Z; simp [PQ, PhiR]
    rw [hPR]
    exact Submodule.add_mem _
      (sum_mem_lowDegree _ fun j _ => Submodule.smul_mem _ _ (PhiR_mem_lowDegree j))
      (const_mem_lowDegree d _)
  have heq : (fun Z => decide (PQ Z < 0)) = fun Z => decide ((PQ Z : ℝ) < 0) := by
    funext Z; simp only [Rat.cast_lt_zero]
  exact ⟨eps, heps_pos, heps_lt_one, by simpa only [← heq] using isPTF_decide_lt_zero hdeg hPQ_ne⟩

private theorem exists_ptf_varB_unitMargin_ge {d t : ℕ} (hd : 2 ≤ d) (ht : 3 ≤ t) :
    ∃ g : (VarB d t → Bool) → Bool,
      IsPTF d g ∧
      ∀ q : (VarB d t → Bool) → ℝ,
        IsUnitMarginPTF d g q →
        ∃ S : Finset (VarB d t),
          #S = d ∧ (((2 ^ t / 4 : ℕ) : ℝ) ^ (d * (2 ^ t) ^ d)) / (2 : ℝ) ^ d ≤
            |fourierCoeff q S| := by
  let bVec : RowB d t → ℚ := fun r => if 0 ≤ cVec d t r then 1 else -1
  let wStar : ColB d t → ℚ := solveBLin d t bVec
  obtain ⟨eps, heps_pos, heps_lt_one, hgB_ptf⟩ := exists_nonvanishing_varB_ptf wStar
  let PQ : (VarB d t → Bool) → ℚ := fun Z => (∑ j : ColB d t, wStar j * PhiQ Z j) + eps
  let gB : (VarB d t → Bool) → Bool := fun Z => decide (PQ Z < 0)
  have hgB_orbit (r : RowB d t) (g : GSign d) (σ : GSwap d) :
      signVal (gB (actSwap σ (actSign g (rowInput hd r)))) =
        signVal (chiSign g) * (bVec r : ℝ) := by
    have hval : ∑ j : ColB d t, wStar j * PhiQ (actSwap σ (actSign g (rowInput hd r))) j =
        sgnQ (chiSign g) * bVec r := by
      have hphi : ∀ j, PhiQ (actSwap σ (actSign g (rowInput hd r))) j =
          sgnQ (chiSign g) * matA (t := t) hd r j := fun j => by
        rw [PhiQ_actSwap, PhiQ_actSign hd]; rfl
      simp only [hphi]
      rw [show ∑ j, wStar j * (sgnQ (chiSign g) * matA (t := t) hd r j) =
        sgnQ (chiSign g) * (matA (t := t) hd).mulVec wStar r from by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring, matA_mulVec_solveBLin]
    have hpm : sgnQ (chiSign g) * bVec r = 1 ∨ sgnQ (chiSign g) * bVec r = -1 := by
      by_cases hc : 0 ≤ cVec d t r <;> cases chiSign g <;>
        simp only [bVec, hc, ↓reduceIte, sgnQ, Bool.false_eq_true] <;> norm_num
    rcases hpm with h1 | h1
    · have hpos : ¬ PQ (actSwap σ (actSign g (rowInput hd r))) < 0 := by
        simp only [PQ, hval, h1]; linarith
      simp only [gB, hpos, decide_false, signVal_false]
      simpa only [Rat.cast_mul, sgnQ_cast, Rat.cast_one] using
        (congrArg (Rat.cast (K := ℝ)) h1).symm
    · have hneg : PQ (actSwap σ (actSign g (rowInput hd r))) < 0 := by
        simp only [PQ, hval, h1]; linarith
      simp only [gB, hneg, decide_true, signVal_true]
      simpa only [Rat.cast_mul, sgnQ_cast, Rat.cast_neg, Rat.cast_one] using
        (congrArg (Rat.cast (K := ℝ)) h1).symm
  refine ⟨gB, hgB_ptf, fun q hq => ⟨targetSet d t, card_targetSet d t, ?_⟩⟩
  have hmargin (r : RowB d t) :
      1 ≤ (bVec r : ℝ) * ∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * wTilde q j := by
    have hqt : ∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * wTilde q j =
        qTilde q (rowInput hd r) := by
      rw [qTilde_eq_sum_wTilde hd hq.left]
      exact Finset.sum_congr rfl fun _ _ => by simp only [matA, PhiR, mul_comm]
    rw [hqt]; simp only [qTilde, mul_expect]
    refine (expect_const Finset.univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun g _ =>
      (expect_const Finset.univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun σ _ => ?_))
    rw [show (bVec r : ℝ) * (signVal (chiSign g) * q (actSwap σ (actSign g (rowInput hd r)))) =
      signVal (gB (actSwap σ (actSign g (rowInput hd r)))) *
        q (actSwap σ (actSign g (rowInput hd r))) by rw [hgB_orbit r g σ]; ring]
    exact hq.right _
  have hdual := dual_extract_real hd (wTilde q)
  rw [wTilde_targetCol hd] at hdual
  have hlower : |(cVec d t .cyc : ℝ)| ≤ fourierCoeff q (targetSet d t) := by
    rw [← hdual]
    have hge_sum : ∑ r : RowB d t, |(cVec d t r : ℝ)| ≤
        ∑ r : RowB d t,
          (cVec d t r : ℝ) * ∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * wTilde q j := by
      refine Finset.sum_le_sum fun r _ => ?_
      conv_rhs => rw [rat_cast_eq_abs_mul_sign_ite (cVec d t r), mul_assoc]
      exact le_mul_of_one_le_right (abs_nonneg _) (hmargin r)
    exact (Finset.single_le_sum (fun r _ => abs_nonneg (cVec d t r : ℝ))
      (Finset.mem_univ RowB.cyc)).trans hge_sum
  rw [← abs_cVec_cyc ht]; exact hlower.trans (le_abs_self _)

private theorem bitPTF_lb_of_unitMargin {d k n : ℕ} (hd : 1 ≤ d) {f : (Fin n → Bool) → Bool}
    (hf_um : ∀ q : (Fin n → Bool) → ℝ, IsUnitMarginPTF d f q →
      ∃ S : Finset (Fin n),
        #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|)
    {a : Finset (Fin n) → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) :
    ∃ S : Finset (Fin n), #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)| := by
  obtain ⟨S, hSd, hLB⟩ := hrep.exists_top_coeff_ge_of_unitMargin hd hf_um
  refine ⟨S, hSd, ?_⟩
  have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hsimp :
      (2 : ℝ) ^ (d - 1) * (((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d) =
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 := by
    rw [h2d]
    have hne : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
    field_simp
  rwa [hsimp] at hLB

end BoundaryElim

public section

/-- **Theorem 1B (Sharp-Constant Degree-`d` PTF Weight Lower Bound on `n = 2 d k + 8 d`)**:
for every `d ≥ 2` and `k = 2 ^ t ≥ 8` (`t ≥ 3`), there exists an explicit degree-`d` PTF on
`2 * d * k + 8 * d` Boolean variables such that every real unit-margin degree-`d` PTF
representation has a top-degree Fourier coefficient of absolute value at least
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d`, and every `{0, 1}ⁿ`-basis integer degree-`d` PTF
representation has a top-degree monomial coefficient of absolute value at least
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2`. -/
theorem exists_ptf_sharp_unitMargin_ge {d t : ℕ} (hd : 2 ≤ d) (ht : 3 ≤ t) :
    let k := 2 ^ t
    ∃ f : (Fin (2 * d * k + 8 * d) → Bool) → Bool,
      IsPTF d f ∧
      (∀ q : (Fin (2 * d * k + 8 * d) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin (2 * d * k + 8 * d)),
          #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin (2 * d * k + 8 * d)) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ∃ S : Finset (Fin (2 * d * k + 8 * d)),
          #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|) := by
  intro k
  obtain ⟨g, hg_ptf, hg_lb⟩ := exists_ptf_varB_unitMargin_ge hd ht
  let e : VarB d t ≃ Fin (2 * d * k + 8 * d) := varBEquivFin d t
  let f : (Fin (2 * d * k + 8 * d) → Bool) → Bool := fun y => g fun v => y (e v)
  have hf_um :
      ∀ q : (Fin (2 * d * k + 8 * d) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin (2 * d * k + 8 * d)),
          #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S| := by
    intro q hq
    obtain ⟨S, hSd, hLB⟩ := hg_lb _ (hq.comp_equiv_symm e)
    refine ⟨S.map e.toEmbedding, by simpa only [Finset.card_map] using hSd, ?_⟩
    rwa [fourierCoeff_comp_arrowCongr e q S] at hLB
  exact ⟨f, hg_ptf.comp_equiv e, hf_um, fun _ _ hrep =>
    bitPTF_lb_of_unitMargin (by omega) hf_um hrep⟩

/-- **Theorem 1B (All-`n` Sharp-Constant Degree-`d` PTF Weight Lower Bound for `n ≥ 24 d`)**:
for every `d ≥ 2` and every integer `n ≥ 24 * d`, setting `t = Nat.log 2 ((n - 8 * d) / (2 * d))`
and `k = 2 ^ t ≥ 8` yields an explicit degree-`d` PTF on `Fin n` (obtained by padding the
`2 * d * k + 8 * d`-variable boundary-elimination PTF with `n - (2 * d * k + 8 * d)` dummy
coordinates) satisfying `2 * d * k + 8 * d ≤ n`, `n - 8 * d < 4 * d * k`, and the same unit-margin
and `{0, 1}ⁿ`-basis integer weight lower bounds. -/
theorem exists_ptf_all_n_unitMargin_ge {d n : ℕ} (hd : 2 ≤ d) (hn : 24 * d ≤ n) :
    let t := Nat.log 2 ((n - 8 * d) / (2 * d))
    let k := 2 ^ t
    ∃ f : (Fin n → Bool) → Bool,
      IsPTF d f ∧
      2 * d * k + 8 * d ≤ n ∧
      n - 8 * d < 4 * d * k ∧
      8 ≤ k ∧
      (∀ q : (Fin n → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin n),
          #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin n) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ∃ S : Finset (Fin n),
          #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|) := by
  intro t k
  set m : ℕ := (n - 8 * d) / (2 * d)
  have h2d_pos : 0 < 2 * d := by omega
  have hm_ge : 8 ≤ m := (Nat.le_div_iff_mul_le h2d_pos).2 (by omega)
  have ht : 3 ≤ t := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hm_ge)
  have hk_ge : 8 ≤ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hk_le_m : k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hle : 2 * d * k + 8 * d ≤ n := by
    have hmul : 2 * d * k ≤ 2 * d * m := Nat.mul_le_mul_left (2 * d) hk_le_m
    have hdiv : 2 * d * m ≤ n - 8 * d := Nat.mul_div_le (n - 8 * d) (2 * d)
    omega
  have hlt : n - 8 * d < 4 * d * k := by
    have hm_lt : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2k : m + 1 ≤ 2 * k := by
      have : 2 ^ (t + 1) = 2 * k := by rw [pow_succ']
      omega
    have hrem : (n - 8 * d) % (2 * d) < 2 * d := Nat.mod_lt _ h2d_pos
    have hdivmod : 2 * d * m + (n - 8 * d) % (2 * d) = n - 8 * d :=
      Nat.div_add_mod (n - 8 * d) (2 * d)
    have hmul_le : 2 * d * (m + 1) ≤ 4 * d * k := by
      calc 2 * d * (m + 1) ≤ 2 * d * (2 * k) := Nat.mul_le_mul_left (2 * d) h2k
        _ = 4 * d * k := by ring
    have hstrict : n - 8 * d < 2 * d * (m + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    exact lt_of_lt_of_le hstrict hmul_le
  obtain ⟨f0, hf0_ptf, hf0_um, _⟩ := exists_ptf_sharp_unitMargin_ge hd ht
  let f : (Fin n → Bool) → Bool := padDummy hle f0
  have hf_um :
      ∀ q : (Fin n → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin n),
          #S = d ∧ ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S| := by
    intro q hq
    obtain ⟨q', hq', hfc⟩ := exists_isUnitMarginPTF_of_padDummy hle hq
    obtain ⟨S, hSd, hLB⟩ := hf0_um q' hq'
    refine ⟨S.map (Fin.castLEEmb hle), by simpa only [Finset.card_map] using hSd, ?_⟩
    rwa [hfc S] at hLB
  exact ⟨f, hf0_ptf.padDummy hle, hle, hlt, hk_ge, hf_um, fun _ _ hrep =>
    bitPTF_lb_of_unitMargin (by omega) hf_um hrep⟩

end

end Cslib.BitString
