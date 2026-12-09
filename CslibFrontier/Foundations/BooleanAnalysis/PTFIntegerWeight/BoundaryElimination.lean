/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.CharacterProjection
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-`d` PTF integer-weight lower bounds via boundary elimination

This module constructs explicit degree-`d` polynomial threshold functions (PTFs) on
`n = 2 d k + 8 d` Boolean variables (`d ≥ 2`, `k = 2 ^ t ≥ 8`) and dummy-variable-padded extensions
to all integers `n ≥ 24 d`, with an explicit top-degree monomial witness `S` (`#S = d`) chosen
independently of the representing polynomial.

For every fixed `d ≥ 2` and `k = 2 ^ t ≥ 8`, every real unit-margin degree-`d` PTF
representation `q` (`1 ≤ signVal (f x) * q x` everywhere) satisfies
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d ≤ |fourierCoeff q S|`, and every `{0, 1}ⁿ`-basis
integer representation `(a, θ)` satisfies `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|`.
These are finite quantitative bounds building on the unit-margin / integer PTF models of O'Donnell
(May 2021 arXiv edition, Definition 5.4 and Exercise 5.1(b)) [ODonnell2014] and the weight lower
bounds of Podolskii (*Perceptrons of Large Weight*, 2009 §2, pp. 52–59; 2013 §1 Eq. (1.1)),
Håstad (1994) [Hastad1994], and Muroga (1971) [Muroga1971].

## Main results

* `Cslib.BitString.exists_ptf_unitMargin_ge`: explicit degree-`d` PTF and fixed target set `S` on
  `n = 2 * d * 2 ^ t + 8 * d` variables (`d ≥ 2`, `t ≥ 3`), with real unit-margin Fourier lower
  bound `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d` and integer bit-basis lower bound
  `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2`.
* `Cslib.BitString.exists_ptf_all_n_unitMargin_ge`: dummy-variable-padded extension to every integer
  `n ≥ 24 * d` using `k = 2 ^ Nat.log 2 ((n - 8 * d) / (2 * d))`.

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

private theorem finRotate_lastM (d t : ℕ) :
    finRotate (M d t) (lastM d t) = zeroM d t := by
  have : NeZero (M d t) := ⟨(M_pos d t).ne'⟩
  rw [Fin.ext_iff, finRotate_apply, Fin.val_add, Fin.coe_ofNat_eq_mod, zeroM, lastM]
  rcases Nat.eq_or_lt_of_le (M_pos d t) with h1 | hlt
  · simp [← h1]
  · have hcancel : M d t - 1 + 1 = M d t := Nat.sub_add_cancel (M_pos d t)
    simp only [Nat.mod_eq_of_lt hlt, hcancel, Nat.mod_self]

private theorem apply_finRotate_eq_upperShift {d t : ℕ} (v : Fin (M d t) → ℚ)
    (j : Fin (M d t)) :
    v (finRotate (M d t) j) =
      (upperShiftMatrix ℚ (M d t)).mulVec v j + if j = lastM d t then v (zeroM d t) else 0 := by
  have : NeZero (M d t) := ⟨(M_pos d t).ne'⟩
  rw [upperShiftMatrix_mulVec]
  by_cases hj : j = lastM d t
  · subst hj
    have hnot : ¬ ((lastM d t).val + 1 < M d t) := by
      change ¬ (M d t - 1 + 1 < M d t)
      have := M_pos d t
      omega
    rw [finRotate_lastM, dite_eq_right hnot, zero_add]
    simp only [↓reduceIte]
  · have hlt : j.val + 1 < M d t := by
      have hne : j.val ≠ M d t - 1 := fun h => hj (Fin.ext h)
      omega
    have h1lt : 1 < M d t := by omega
    have hval : (finRotate (M d t) j).val = j.val + 1 := by
      rw [finRotate_apply, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h1lt,
        Nat.mod_eq_of_lt hlt]
    simp only [hlt, ↓reduceDIte, hj, ↓reduceIte, add_zero]
    exact congrArg v (Fin.ext hval)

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

private noncomputable def eRowCol (d t : ℕ) : RowB d t ≃ ColB d t :=
  let eBool : BdyIdx d t × Bool ≃ BdyIdx d t ⊕ BdyIdx d t :=
    { toFun := fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      invFun := Sum.elim (·, false) (·, true)
      left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  let eBlock : (BdyIdx d t ⊕ IntIdx d t) ≃ Idx d t := (eIdx d t).symm
  (rowBEquivSum d t).trans <|
    ((Equiv.refl _).sumCongr (Equiv.sumAssoc (Fin (M d t)) (Fin (M d t)) Unit).symm).trans <|
      (eBool.sumCongr (((eInt d t).sumCongr (eInt d t)).sumCongr (Equiv.refl Unit))).trans <|
        (Equiv.sumAssoc _ _ _).symm.trans <|
          (Equiv.sumCongr
            ((Equiv.sumSumSumComm (BdyIdx d t) (BdyIdx d t) (IntIdx d t) (IntIdx d t)).trans
              (eBlock.sumCongr eBlock))
            (Equiv.refl Unit)).trans
            (Equiv.sumAssoc _ _ _)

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

/-! ### Kronecker product (`Cslib.Tensor.piKronecker`) and 1D basis transformation -/

private abbrev kronD {α β : Type*} (d : ℕ) (K : Matrix α β ℚ) :
    Matrix (Fin d → α) (Fin d → β) ℚ :=
  Cslib.Tensor.piKronecker fun _ : Fin d => K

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
    kronD d (M1 t) p.val (intEmbed a) = 0 := by
  obtain ⟨s, hs⟩ := p.property
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, intEmbed, M1])

private theorem kronD_M1_int_int {d t : ℕ} (a b : IntIdx d t) :
    kronD d (M1 t) (intEmbed a) (intEmbed b) = if a = b then 1 else 0 := by
  simp only [kronD, Cslib.Tensor.piKronecker_apply, intEmbed, M1]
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
    kronD d (LInvMat t) (intEmbed a) p.val = 0 := by
  obtain ⟨s, hs⟩ := p.property
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, intEmbed, LInvMat])

private theorem kronD_LInvMat_int_int {d t : ℕ} (a b : IntIdx d t) :
    kronD d (LInvMat t) (intEmbed a) (intEmbed b) =
      if a = b then ((2 : ℚ) ^ d)⁻¹ else 0 := by
  simp only [kronD, Cslib.Tensor.piKronecker_apply, intEmbed, LInvMat]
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
    (kronD d (LInvMat t)).mulVec y (intEmbed a) = ((2 : ℚ) ^ d)⁻¹ * y (intEmbed a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hbdy : ∑ p : BdyIdx d t, kronD d (LInvMat t) (intEmbed a) p.val * y p.val = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [kronD_LInvMat_int_bdy, zero_mul]
  rw [hbdy, zero_add]
  simp only [kronD_LInvMat_int_int, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-! ### Tensor Sylvester–Hadamard matrix `H_M = H_k^{\otimes d}` -/

/-- `M × M` tensor Sylvester–Hadamard matrix `H_M = H_{2^t}^{\otimes d}` over `ℚ`, obtained by
reindexing `piKronecker` of `Matrix.sylvesterHadamard ℤ t` along `eInt d t`. -/
private noncomputable def HM (d t : ℕ) : Matrix (Fin (M d t)) (Fin (M d t)) ℚ :=
  (Cslib.Tensor.piKronecker fun _ : Fin d =>
    (Matrix.sylvesterHadamard ℤ t).map Int.cast).submatrix (eInt d t) (eInt d t)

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
  have h1D :
      ((Matrix.sylvesterHadamard ℤ t).map (Int.cast : ℤ → ℚ)) *
        ((Matrix.sylvesterHadamard ℤ t).map (Int.cast : ℤ → ℚ)) = (2 ^ t : ℚ) • 1 := by
    ext a b
    have hH := (Matrix.isHadamard_sylvesterHadamard ℤ t).conjTranspose_mul
    have hab := congrArg (fun X : Matrix _ _ ℤ => (X a b : ℚ)) hH
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, star_trivial,
      show ∀ c, Matrix.sylvesterHadamard ℤ t c a = Matrix.sylvesterHadamard ℤ t a c from fun c =>
        congrFun (congrFun (Matrix.transpose_sylvesterHadamard ℤ t) a) c,
      Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, Int.cast_sum, Int.cast_mul,
      smul_eq_mul] at hab ⊢
    rw [hab]
    split_ifs <;> simp
  rw [HM, Matrix.submatrix_mul_equiv _ _ _ (eInt d t) _, Cslib.Tensor.piKronecker_mul, h1D]
  have hpi :
      (Cslib.Tensor.piKronecker fun _ : Fin d =>
          (2 ^ t : ℚ) • (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℚ)) =
        (M d t : ℚ) • 1 := by
    ext a b
    simp only [Cslib.Tensor.piKronecker_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp [M]
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hab
      simp only [hab, ↓reduceIte, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
  rw [hpi, Matrix.submatrix_smul]
  ext i j
  simp [Matrix.one_apply]

private theorem kronD_hVec_LInvMat_mulVec {d t : ℕ} (y : Idx d t → ℚ) (i : Fin (M d t)) :
    (kronD d (hVec t)).mulVec ((kronD d (LInvMat t)).mulVec y) (eInt d t i) =
      ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t), HM d t i j * y (intEmbed (eInt d t j)) := by
  rw [Matrix.mulVec_mulVec, Cslib.Tensor.piKronecker_mul]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hbdy : ∑ p : BdyIdx d t,
      Cslib.Tensor.piKronecker (fun _ => hVec t * LInvMat t) (eInt d t i) p.val * y p.val = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    obtain ⟨s, hs⟩ := p.property
    have h0 : Cslib.Tensor.piKronecker (fun _ => hVec t * LInvMat t) (eInt d t i) p.val = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hVec_mul_LInvMat, hs])
    rw [h0, zero_mul]
  rw [hbdy, zero_add]
  rw [← (eInt d t).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hent :
      Cslib.Tensor.piKronecker (fun _ => hVec t * LInvMat t) (eInt d t i)
          (intEmbed (eInt d t j)) =
        ((2 : ℚ) ^ d)⁻¹ * HM d t i j := by
    simp only [Cslib.Tensor.piKronecker_apply, intEmbed, hVec_mul_LInvMat,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, HM,
      Matrix.submatrix_apply, Matrix.map_apply]
  rw [hent, mul_assoc]

/-! ### Feature map `Φ` and single-input realization of `A` -/

/-- Rational sign of a Boolean bit: `(-1 : ℚ) ^ b.toNat` (`false ↦ 1`, `true ↦ -1`). -/
private def sgnQ (b : Bool) : ℚ := (-1 : ℚ) ^ b.toNat

private theorem sgnQ_cast (b : Bool) : (sgnQ b : ℝ) = signVal b := by
  cases b <;> simp [sgnQ, signVal]

private theorem sgnQ_xor (a b : Bool) : sgnQ (a ^^ b) = sgnQ a * sgnQ b :=
  neg_one_pow_toNat_xor a b

/-- Dual-rail block index (`X` or `U`). -/
private inductive RailBlock : Type
  | X
  | U
  deriving DecidableEq

/-- Block index for all `3 d` variable slots (`X`, `U`, or `S`). -/
private inductive SlotBlock : Type
  | X
  | U
  | S
  deriving DecidableEq

private def slotBlockEquivFin3 : SlotBlock ≃ Fin 3 where
  toFun
    | .X => 0
    | .U => 1
    | .S => 2
  invFun i := match i with
    | 0 => .X
    | 1 => .U
    | 2 => .S
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype SlotBlock := Fintype.ofEquiv _ slotBlockEquivFin3.symm

private def RailBlock.toSlot : RailBlock → SlotBlock
  | .X => .X
  | .U => .U

private def railVar0 {d t : ℕ} : RailBlock → Fin d → Bool → VarB d t
  | .X => VarB.x0
  | .U => VarB.u0

private def railVarInt {d t : ℕ} : RailBlock → Fin d → Fin (2 ^ t) → VarB d t
  | .X => VarB.xInt
  | .U => VarB.uInt

private def blockSlot {d t : ℕ} : VarB d t → SlotBlock × Fin d
  | .x0 s _ | .xInt s _ => (.X, s)
  | .u0 s _ | .uInt s _ => (.U, s)
  | .sBit s _ => (.S, s)

/-- Unified slot-`s` feature vector for dual-rail block `blk` (`X` or `U`) over `ℚ`. -/
private def railFeat {d t : ℕ} (blk : RailBlock) (Z : VarB d t → Bool) (s : Fin d) :
    Option (Fin (2 ^ t)) → ℚ
  | none => (sgnQ (Z (railVar0 blk s false)) + sgnQ (Z (railVar0 blk s true))) / 2
  | some i => sgnQ (Z (railVarInt blk s i))

/-- Slot-`s` average for block `S` over `ℚ`. -/
private def sBar {d t : ℕ} (Z : VarB d t → Bool) (s : Fin d) : ℚ :=
  (∑ j : Fin 4, sgnQ (Z (.sBit s j))) / 4

/-- Rational feature vector `Φ(Z)` indexed by `ColB d t`. -/
private def PhiQ {d t : ℕ} (Z : VarB d t → Bool) : ColB d t → ℚ
  | Sum.inl q => ∏ s : Fin d, railFeat .X Z s (q s)
  | Sum.inr (Sum.inl q) => ∏ s : Fin d, railFeat .U Z s (q s)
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
  have hrailInt (blk : RailBlock) (s : Fin d) (o : Option (Fin (2 ^ t))) :
      ∃ m : ℤ, railFeat blk Z s o = m := by
    cases o with | none => exact hrail _ _ | some _ => exact hsgn _
  have hsInt (s : Fin d) : ∃ m : ℤ, (2 : ℚ) * sBar Z s = m := by
    have h4 : ∑ j : Fin 4, sgnQ (Z (.sBit s j)) =
        ((4 - 2 * ∑ j : Fin 4, (Z (.sBit s j)).toNat : ℤ) : ℚ) := by
      push_cast
      have hterm (j : Fin 4) :
          sgnQ (Z (.sBit s j)) = 1 - 2 * ((Z (.sBit s j)).toNat : ℚ) := by
        cases Z (.sBit s j) <;> simp only [sgnQ, Bool.toNat_false, Bool.toNat_true,
          pow_zero, pow_one, Nat.cast_zero, Nat.cast_one] <;> ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      ring
    refine ⟨2 - ∑ j : Fin 4, ((Z (.sBit s j)).toNat : ℤ), ?_⟩
    simp only [sBar, h4]; push_cast; ring
  rcases j with q | (q | ⟨⟩)
  · choose m hm using fun s => hrailInt .X s (q s)
    exact ⟨(2 : ℤ) ^ d * ∏ s : Fin d, m s, by
      simp only [PhiQ, hm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_prod]⟩
  · choose m hm using fun s => hrailInt .U s (q s)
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
    exact hrail_deg (fun s o Z => (railFeat .X Z s o : ℝ)) (fun _ => havg _ _)
      (fun s i => by simpa only [railFeat, railVarInt, sgnQ_cast] using hsign (.xInt s i)) q
  · simp only [PhiR, PhiQ, Rat.cast_prod]
    exact hrail_deg (fun s o Z => (railFeat .U Z s o : ℝ)) (fun _ => havg _ _)
      (fun s i => by simpa only [railFeat, railVarInt, sgnQ_cast] using hsign (.uInt s i)) q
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
      decide_false, not_true_eq_false, Bool.toNat_false, Bool.toNat_true] <;>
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

/-- Unified slot-`s` target vector for dual-rail block `blk` (`X` or `U`) in row `r`. -/
private noncomputable def rowRailTarget {d t : ℕ} (hd : 2 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) : Option (Fin (2 ^ t)) → ℚ :=
  match blk, r with
  | .X, .bdy p _ => vVec t (p.val s)
  | .X, .top i => hVec t (eInt d t i s)
  | .X, .bot i =>
    if s = ⟨0, by omega⟩ then fun o => -vVec t (some (eInt d t i s)) o
    else vVec t (some (eInt d t i s))
  | .X, .cyc => vVec t none
  | .U, .bdy p false => vVec t (p.val s)
  | .U, .bdy p true =>
    if s = ⟨0, by omega⟩ then fun o => -vVec t (p.val s) o
    else vVec t (p.val s)
  | .U, .top i => vVec t (some (eInt d t ((finRotate (M d t)).symm i) s))
  | .U, .bot i => hVec t (eInt d t i s)
  | .U, .cyc => vVec t (some (eInt d t (lastM d t) s))

/-- Target slot-`s` `S`-average for row `r`. -/
private noncomputable def rowSTarget {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) (s : Fin d) : ℚ :=
  match r with
  | .bdy _ _ => 0
  | .top _ => 0
  | .bot i => if s = ⟨0, by omega⟩ then -(1 / 2 : ℚ) * HM d t i (lastM d t) else 1 / 2
  | .cyc => if s = ⟨0, by omega⟩ then -1 else 1

/-- Explicit Boolean input `Z^{(r)} : VarB d t → Bool` realizing row `r` of `A`. -/
private noncomputable def rowInput {d t : ℕ} (hd : 2 ≤ d) (r : RowB d t) : VarB d t → Bool
  | .x0 s rail => realizeRail (rowRailTarget hd .X r s none) rail
  | .xInt s i => realizeBit (rowRailTarget hd .X r s (some i))
  | .u0 s rail => realizeRail (rowRailTarget hd .U r s none) rail
  | .uInt s i => realizeBit (rowRailTarget hd .U r s (some i))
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

private theorem rowRailTarget_none_ternary {d t : ℕ} (hd : 2 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) :
    rowRailTarget hd blk r s none = -1 ∨
      rowRailTarget hd blk r s none = 0 ∨
      rowRailTarget hd blk r s none = 1 := by
  cases blk with
  | X =>
    cases r with
    | bdy p _ => exact pm_one_to_ternary (vVec_pm_one t (p.val s) none)
    | top i => exact Or.inr (Or.inl rfl)
    | bot i =>
      dsimp only [rowRailTarget]
      split_ifs
      · exact pm_one_to_ternary (neg_pm_one (vVec_pm_one t (some (eInt d t i s)) none))
      · exact pm_one_to_ternary (vVec_pm_one t (some (eInt d t i s)) none)
    | cyc => exact pm_one_to_ternary (vVec_pm_one t none none)
  | U =>
    cases r with
    | bdy p b =>
      cases b with
      | false => exact pm_one_to_ternary (vVec_pm_one t (p.val s) none)
      | true =>
        dsimp only [rowRailTarget]
        split_ifs
        · exact pm_one_to_ternary (neg_pm_one (vVec_pm_one t (p.val s) none))
        · exact pm_one_to_ternary (vVec_pm_one t (p.val s) none)
    | top i =>
      exact pm_one_to_ternary (vVec_pm_one t (some (eInt d t ((finRotate (M d t)).symm i) s)) none)
    | bot i => exact Or.inr (Or.inl rfl)
    | cyc => exact pm_one_to_ternary (vVec_pm_one t (some (eInt d t (lastM d t) s)) none)

private theorem rowRailTarget_some_pm_one {d t : ℕ} (hd : 2 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) (j : Fin (2 ^ t)) :
    rowRailTarget hd blk r s (some j) = 1 ∨ rowRailTarget hd blk r s (some j) = -1 := by
  cases blk with
  | X =>
    cases r with
    | bdy p _ => exact vVec_pm_one t (p.val s) (some j)
    | top i => exact hVec_pm_one t (eInt d t i s) j
    | bot i =>
      dsimp only [rowRailTarget]
      split_ifs
      · exact neg_pm_one (vVec_pm_one t (some (eInt d t i s)) (some j))
      · exact vVec_pm_one t (some (eInt d t i s)) (some j)
    | cyc => exact vVec_pm_one t none (some j)
  | U =>
    cases r with
    | bdy p b =>
      cases b with
      | false => exact vVec_pm_one t (p.val s) (some j)
      | true =>
        dsimp only [rowRailTarget]
        split_ifs
        · exact neg_pm_one (vVec_pm_one t (p.val s) (some j))
        · exact vVec_pm_one t (p.val s) (some j)
    | top i =>
      exact vVec_pm_one t (some (eInt d t ((finRotate (M d t)).symm i) s)) (some j)
    | bot i => exact hVec_pm_one t (eInt d t i s) j
    | cyc => exact vVec_pm_one t (some (eInt d t (lastM d t) s)) (some j)

private theorem railFeat_rowInput {d t : ℕ} (hd : 2 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) :
    railFeat blk (rowInput hd r) s = rowRailTarget hd blk r s := by
  funext o
  cases o with
  | none =>
    cases blk <;> exact realizeRail_avg (rowRailTarget_none_ternary hd _ r s)
  | some j =>
    cases blk <;> exact realizeBit_sgn (rowRailTarget_some_pm_one hd _ r s j)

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
  | Sum.inl q => (kronD d (LInvMat t)).mulVec yX q
  | Sum.inr (Sum.inl q) => (kronD d (LInvMat t)).mulVec yU q
  | Sum.inr (Sum.inr ()) => γ

private theorem matA_mulVec_LInvLift_expand {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (r : RowB d t) :
    (matA hd).mulVec (LInvLift yX yU γ) r =
      (∑ q : Idx d t, (∏ s : Fin d, rowRailTarget hd .X r s (q s)) *
        (kronD d (LInvMat t)).mulVec yX q) +
      (∑ q : Idx d t, (∏ s : Fin d, rowRailTarget hd .U r s (q s)) *
        (kronD d (LInvMat t)).mulVec yU q) +
      (∏ s : Fin d, rowSTarget hd r s) * γ := by
  simp only [Matrix.mulVec, dotProduct, matA, Fintype.sum_sum_type, Fintype.sum_unique,
    PhiQ, railFeat_rowInput, sBar_rowInput, LInvLift, add_assoc]

private theorem sum_vVec_mul_LInv {d t : ℕ} (p : Idx d t) (y : Idx d t → ℚ) :
    ∑ q : Idx d t, (∏ s : Fin d, vVec t (p s) (q s)) *
        (kronD d (LInvMat t)).mulVec y q =
      (kronD d (M1 t)).mulVec y p := by
  have h1 :
      ∑ q : Idx d t, (∏ s : Fin d, vVec t (p s) (q s)) *
          (kronD d (LInvMat t)).mulVec y q =
        (kronD d (vVec t)).mulVec ((kronD d (LInvMat t)).mulVec y) p := rfl
  rw [h1, Matrix.mulVec_mulVec, Cslib.Tensor.piKronecker_mul, vVec_mul_LInvMat]

private theorem matA_mulVec_bdy_false {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (p : BdyIdx d t) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bdy p false) =
      (kronD d (M1 t)).mulVec yX p.val + (kronD d (M1 t)).mulVec yU p.val := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget, sum_vVec_mul_LInv, hzero, zero_mul, add_zero]

private theorem matA_mulVec_bdy_true {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (p : BdyIdx d t) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bdy p true) =
      (kronD d (M1 t)).mulVec yX p.val - (kronD d (M1 t)).mulVec yU p.val := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget, hzero, zero_mul, add_zero]
  have hU :
      ∑ q : Idx d t, (∏ s : Fin d, (if s = ⟨0, by omega⟩ then fun o => -vVec t (p.val s) o
          else vVec t (p.val s)) (q s)) * (kronD d (LInvMat t)).mulVec yU q =
        -(kronD d (M1 t)).mulVec yU p.val := by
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
      (kronD d (M1 t)).mulVec yU (intEmbed (eInt d t ((finRotate (M d t)).symm i))) := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget, hzero, zero_mul, add_zero]
  exact congrArg₂ (· + ·) (kronD_hVec_LInvMat_mulVec yX i)
    (sum_vVec_mul_LInv (intEmbed (eInt d t ((finRotate (M d t)).symm i))) yU)

private theorem matA_mulVec_bot {d t : ℕ} (hd : 2 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (i : Fin (M d t)) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bot i) =
      -(kronD d (M1 t)).mulVec yX (intEmbed (eInt d t i)) +
      ((2 : ℚ) ^ d)⁻¹ * (∑ j : Fin (M d t), HM d t i j * yU (intEmbed (eInt d t j))) -
      ((2 : ℚ) ^ d)⁻¹ * HM d t i (lastM d t) * γ := by
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget]
  have hX :
      ∑ q : Idx d t, (∏ s : Fin d, (if s = ⟨0, by omega⟩
          then fun o => -vVec t (some (eInt d t i s)) o
          else vVec t (some (eInt d t i s))) (q s)) * (kronD d (LInvMat t)).mulVec yX q =
        -(kronD d (M1 t)).mulVec yX (intEmbed (eInt d t i)) := by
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
          (kronD d (LInvMat t)).mulVec yU q =
        ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t), HM d t i j * yU (intEmbed (eInt d t j)) :=
    kronD_hVec_LInvMat_mulVec yU i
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
      (kronD d (M1 t)).mulVec yX (fun _ => none) +
      (kronD d (M1 t)).mulVec yU (intEmbed (eInt d t (lastM d t))) - γ := by
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget]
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
    ∑ p : BdyIdx d t, kronD d (M1Inv t) q.val p.val * ((b (.bdy p false) + b (.bdy p true)) / 2)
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
    ∑ p : BdyIdx d t, kronD d (M1Inv t) q.val p.val * ((b (.bdy p false) - b (.bdy p true)) / 2)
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
    ∑ q : BdyIdx d t,
      kronD d (M1 t) (intEmbed (eInt d t ((finRotate (M d t)).symm i))) q.val * yUbLin d t b q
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
    -∑ q : BdyIdx d t, kronD d (M1 t) (intEmbed (eInt d t i)) q.val * yXbLin d t b q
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
    ((∑ q : BdyIdx d t, kronD d (M1 t) (fun _ => none) q.val * yXbLin d t b q) +
     (∑ q : BdyIdx d t, kronD d (M1 t) (intEmbed (eInt d t (lastM d t))) q.val *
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
    | Sum.inr a => (2 : ℚ) ^ d * betaLin d t b (finRotate (M d t) ((eInt d t).symm a))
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
    (hy : ∀ q : BdyIdx d t, y q.val = ∑ p : BdyIdx d t, kronD d (M1Inv t) q.val p.val * f p)
    (p0 : BdyIdx d t) :
    (kronD d (M1 t)).mulVec y p0.val = f p0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hint : ∑ a : IntIdx d t, kronD d (M1 t) p0.val (intEmbed a) * y (intEmbed a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [kronD_M1_bdy_int, zero_mul]
  rw [hint, add_zero]
  simp only [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (p : BdyIdx d t) :
      ∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val *
          (kronD d (M1Inv t) q.val p.val * f p) =
        if p0 = p then f p else 0 := by
    have hmul :
        ∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val *
            (kronD d (M1Inv t) q.val p.val * f p) =
          (∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val *
            kronD d (M1Inv t) q.val p.val) * f p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmul]
    have hfull :
        ∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val * kronD d (M1Inv t) q.val p.val =
          (kronD d (M1 t) * kronD d (M1Inv t)) p0.val p.val := by
      rw [Matrix.mul_apply, sum_idx_eq_sum_bdy_add_sum_int]
      have h0 : ∑ a : IntIdx d t,
          kronD d (M1 t) p0.val (intEmbed a) * kronD d (M1Inv t) (intEmbed a) p.val = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [kronD_M1_bdy_int, zero_mul]
      rw [h0, add_zero]
    rw [hfull, Cslib.Tensor.piKronecker_mul, M1_mul_M1Inv,
      Cslib.Tensor.piKronecker_one, Matrix.one_apply]
    have heq : (p0.val = p.val) ↔ (p0 = p) := Subtype.ext_iff.symm
    simp only [heq, ite_mul, one_mul, zero_mul]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem kronD_M1_mulVec_int_split {d t : ℕ} (y : Idx d t → ℚ) (a : IntIdx d t) :
    (kronD d (M1 t)).mulVec y (intEmbed a) =
      (∑ q : BdyIdx d t, kronD d (M1 t) (intEmbed a) q.val * y q.val) + y (intEmbed a) := by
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
    yULin d t b (intEmbed (eInt d t j)) = (2 : ℚ) ^ d * betaLin d t b (finRotate (M d t) j) := by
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
        ∑ j : Fin (M d t), HM d t i j * beta (finRotate (M d t) j) := by
      simp only [yULin_int, beta]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [h1]
    simp only [apply_finRotate_eq_upperShift, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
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
    rw [hXsum, hHalpha, yULin_int, (finRotate (M d t)).apply_symm_apply]
    simp only [yULin_bdy, tb1Lin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  | bot i => exact matA_mulVec_solveBLin_bot hd b i
  | cyc =>
    rw [matA_mulVec_cyc hd]
    have hnone_bdy : ∃ s : Fin d, (fun _ : Fin d => (none : Option (Fin (2 ^ t)))) s = none :=
      ⟨⟨0, by omega⟩, rfl⟩
    have hXcyc : (kronD d (M1 t)).mulVec (yXLin d t b) (fun _ => none) =
        ∑ q : BdyIdx d t, kronD d (M1 t) (fun _ => none) q.val * yXbLin d t b q := by
      simp only [Matrix.mulVec, dotProduct]; rw [sum_idx_eq_sum_bdy_add_sum_int]
      have h0 : ∑ a : IntIdx d t,
          kronD d (M1 t) (fun _ => none) (intEmbed a) * yXLin d t b (intEmbed a) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [kronD_M1_bdy_int ⟨fun _ => none, hnone_bdy⟩ a, zero_mul]
      rw [h0, add_zero]; exact Finset.sum_congr rfl fun q _ => by rw [yXLin_bdy]
    have hgamma_eq : gammaLin d t b = (2 : ℚ) ^ d * betaLin d t b (zeroM d t) - tb0Lin d t b := by
      simp only [gammaLin, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, smul_eq_mul]
    rw [hXcyc, kronD_M1_mulVec_int_split, yULin_int, finRotate_lastM, hgamma_eq]
    simp only [yULin_bdy, tb0Lin, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- The inverse matrix `B = A^{-1}` via `LinearMap.toMatrix' (solveBLin d t)`. -/
private noncomputable def matB (d t : ℕ) : Matrix (ColB d t) (RowB d t) ℚ :=
  LinearMap.toMatrix' (solveBLin d t)

private theorem matB_mul_matA {d t : ℕ} (hd : 2 ≤ d) :
    matB d t * matA (t := t) hd = 1 := by
  have hAB : matA (t := t) hd * matB d t = 1 := by
    rw [← Matrix.toMatrix'_mulVecLin (matA (t := t) hd * matB d t), Matrix.mulVecLin_mul]
    ext r₁ r₂
    change (matA (t := t) hd).mulVecLin ((matB d t).mulVecLin (Pi.single r₂ (1 : ℚ))) r₁ =
      (1 : Matrix (RowB d t) (RowB d t) ℚ) r₁ r₂
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, matB, LinearMap.toMatrix'_mulVec,
      matA_mulVec_solveBLin, Pi.single_apply, Matrix.one_apply]
  exact (Matrix.mul_eq_one_comm_of_equiv (eRowCol d t)).mp hAB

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

private theorem cVec_cyc_eq {d t : ℕ} :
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
    rw [hbidiag, show ∀ x : ℚ, x ^ M d t = x ^ (M d t - 1) * x from fun x => by
      rw [← pow_succ, Nat.sub_add_cancel (M_pos d t)]]
    ring
  have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
  rw [cVec, matB, LinearMap.toMatrix'_apply]
  change (kronD d (LInvMat t)).mulVec (yULin d t eCyc) (intEmbed (eInt d t (lastM d t))) = _
  rw [kronD_LInvMat_mulVec_int]
  have hyU_last : yULin d t eCyc (intEmbed (eInt d t (lastM d t))) =
      (2 : ℚ) ^ d * betaLin d t eCyc (zeroM d t) := by
    simp only [yULin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_int, Equiv.symm_apply_apply,
      finRotate_lastM]
  rw [hyU_last, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul, hbeta0]

/-- Exact magnitude of the cyclic-break entry `|c_{cyc}| = (k / 4)^(d * k^d) / 2^d`. -/
private theorem abs_cVec_cyc {d t : ℕ} (ht : 3 ≤ t) :
    |(cVec d t .cyc : ℝ)| =
      (((2 ^ t / 4 : ℕ) : ℝ) ^ (d * (2 ^ t) ^ d)) / (2 : ℝ) ^ d := by
  rw [cVec_cyc_eq]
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
    (∏ a : α, sgnQ (f a)) = sgnQ (parityOn Finset.univ f) :=
  Rat.cast_injective (α := ℝ) <| by
    rw [Rat.cast_prod]
    simp_rw [sgnQ_cast]
    rw [← chi_eq_prod_signVal Finset.univ f, chi_eq_signVal_parityOn]

private def railEps {d : ℕ} : RailBlock → GSign d → Fin d → Bool
  | .X => epsX
  | .U => epsU

private theorem parityOn_railEps {d : ℕ} (hd : 2 ≤ d) (blk : RailBlock) (g : GSign d) :
    parityOn Finset.univ (railEps blk g) = chiSign g := by
  cases blk with
  | X => rfl
  | U => exact parityOn_epsU hd g

private theorem PhiQ_actSign {d t : ℕ} (hd : 2 ≤ d) (g : GSign d)
    (Z : VarB d t → Bool) (j : ColB d t) :
    PhiQ (actSign g Z) j = sgnQ (chiSign g) * PhiQ Z j := by
  have havg (a b e : Bool) : (sgnQ (a ^^ e) + sgnQ (b ^^ e)) / 2 =
      sgnQ e * ((sgnQ a + sgnQ b) / 2) := by rw [sgnQ_xor, sgnQ_xor]; ring
  have hrail (blk : RailBlock) (q : Idx d t) (s : Fin d) :
      railFeat blk (actSign g Z) s (q s) = sgnQ (railEps blk g s) * railFeat blk Z s (q s) := by
    cases q s with
    | none => cases blk <;> exact havg _ _ _
    | some _ => cases blk <;> exact (sgnQ_xor _ _).trans (mul_comm _ _)
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiQ, hrail .X q, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity,
      parityOn_railEps hd .X]
  · simp only [PhiQ, hrail .U q, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity,
      parityOn_railEps hd .U]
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

private def railSwapProj {d : ℕ} : RailBlock → GSwap d → Fin d → Bool
  | .X, σ => σ.xRail
  | .U, σ => σ.uRail

private theorem PhiQ_actSwap {d t : ℕ} (σ : GSwap d) (Z : VarB d t → Bool) (j : ColB d t) :
    PhiQ (actSwap σ Z) j = PhiQ Z j := by
  have hrail (blk : RailBlock) (s : Fin d) (o : Option (Fin (2 ^ t))) :
      railFeat blk (actSwap σ Z) s o = railFeat blk Z s o := by
    cases o with
    | none =>
      cases blk <;> dsimp only [railFeat, railVar0, actSwap, permSwap] <;>
        exact avg_sgnQ_xor (fun b => Z _) _
    | some _ => cases blk <;> rfl
  have hs (s : Fin d) : sBar (actSwap σ Z) s = sBar Z s := by
    simp only [sBar, actSwap, permSwap]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (σ.sShift s)) _ _ fun _ => rfl
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiQ, hrail .X]
  · simp only [PhiQ, hrail .U]
  · simp only [PhiQ, hs]

/-! ### `𝔽₂`-linear character analysis of `G_sign` via `projectSet blockSlot` -/

private def gBlock {d : ℕ} (g : GSign d) : SlotBlock × Fin d → Bool
  | (.X, s) => epsX g s
  | (.U, s) => epsU g s
  | (.S, s) => epsS g s

private def slotHas {d : ℕ} (P : Finset (SlotBlock × Fin d)) (blk : SlotBlock) (s : Fin d) :
    Bool :=
  decide ((blk, s) ∈ P)

private def slotSignCoeff {d : ℕ} (P : Finset (SlotBlock × Fin d)) : GSignIdx d → Bool
  | .inl s =>
    true ^^ slotHas P .X s ^^
      (if h : 0 < d then slotHas P .U ⟨0, h⟩ ^^ slotHas P .S ⟨0, h⟩ else false)
  | .inr (.inl j) =>
    slotHas P .U ⟨0, by have := j.isLt; omega⟩ ^^
      slotHas P .U ⟨j.val + 1, by have := j.isLt; omega⟩
  | .inr (.inr j) =>
    slotHas P .S ⟨0, by have := j.isLt; omega⟩ ^^
      slotHas P .S ⟨j.val + 1, by have := j.isLt; omega⟩

open Classical in
private noncomputable def signSupport {d t : ℕ} (T : Finset (VarB d t)) : Finset (GSignIdx d) :=
  Finset.univ.filter fun idx => slotSignCoeff (projectSet blockSlot T) idx = true

private theorem sum_tail_shift_bool {d : ℕ} (c : Fin d → Bool) (top : Bool)
    (tail : Fin (d - 1) → Bool) :
    ∑ s : Fin d, c s *
        (if h : s.val = 0 then top ^^ ∑ j : Fin (d - 1), tail j
         else tail ⟨s.val - 1, by have := s.isLt; omega⟩) =
      (if h : 0 < d then c ⟨0, h⟩ * top else false) +
        ∑ j : Fin (d - 1),
          (c ⟨0, by have := j.isLt; omega⟩ + c ⟨j.val + 1, by have := j.isLt; omega⟩) * tail j := by
  by_cases hd : 0 < d
  · by_cases hd1 : 1 < d
    · let s0 : Fin d := ⟨0, hd⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s0)]
      have h0 :
          c s0 * (if h : s0.val = 0 then top ^^ ∑ j : Fin (d - 1), tail j
            else tail ⟨s0.val - 1, by have := s0.isLt; omega⟩) =
            c s0 * top + ∑ j : Fin (d - 1), c s0 * tail j := by
        simp only [s0, ↓reduceDIte, Bool.add_eq_xor]
        rw [← Bool.add_eq_xor, mul_add, Finset.mul_sum, Bool.add_eq_xor]
      have hrest :
          ∑ s ∈ Finset.univ.erase s0, c s *
              (if h : s.val = 0 then top ^^ ∑ j : Fin (d - 1), tail j
               else tail ⟨s.val - 1, by have := s.isLt; omega⟩) =
            ∑ j : Fin (d - 1), c ⟨j.val + 1, by have := j.isLt; omega⟩ * tail j := by
        refine Finset.sum_nbij (fun s => (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (d - 1)))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s₁ hs₁ s₂ hs₂ h
          have h1 : s₁.val ≠ 0 := fun hv => (Finset.mem_erase.1 hs₁).1 (Fin.ext hv)
          have h2 : s₂.val ≠ 0 := fun hv => (Finset.mem_erase.1 hs₂).1 (Fin.ext hv)
          have hv := congrArg Fin.val h
          simp only at hv
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + 1, by have := j.isLt; omega⟩, Finset.mem_erase.2 ⟨fun heq => by
            have hv := congrArg Fin.val heq; simp only [s0] at hv; omega, Finset.mem_univ _⟩, ?_⟩
          ext; simp only [Nat.add_sub_cancel]
        · intro s hs
          have hne : s.val ≠ 0 := fun hv => (Finset.mem_erase.1 hs).1 (Fin.ext hv)
          have hs_eq : (⟨s.val - 1 + 1, by have := s.isLt; omega⟩ : Fin d) = s :=
            Fin.ext (by simp; omega)
          simp only [hne, ↓reduceDIte, hs_eq]
      rw [h0, hrest, dite_eq_left hd, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => (add_mul _ _ _).symm)
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      have hemp2 : IsEmpty (Fin (1 - 1)) := ⟨fun j => by have := j.isLt; omega⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero,
        ↓reduceDIte, Fintype.sum_empty, Fin.isValue, Order.lt_one_iff, Fin.zero_eta, add_zero]
      cases c 0 <;> cases top <;> decide
  · have hemp : IsEmpty (Fin d) := ⟨fun s => hd s.pos⟩
    have hemp2 : IsEmpty (Fin (d - 1)) := ⟨fun j => hd (by have := j.isLt; omega)⟩
    simp [hd, Finset.univ_eq_empty]; rfl

private theorem expect_signVal_chiSign_mul_chi {d t : ℕ} (T : Finset (VarB d t)) :
    𝔼 g : GSign d, signVal (chiSign g) * chi ℝ T (maskSign g) =
      if signSupport T = ∅ then 1 else 0 := by
  classical
  have hsum3 : ∀ F : SlotBlock → Bool, (∑ x : SlotBlock, F x) = F .X + F .U + F .S := fun F => by
    rw [← (slotBlockEquivFin3.symm).sum_comp, Fin.sum_univ_three]
    rfl
  have hchar (g : GSign d) :
      signVal (chiSign g) * chi ℝ T (maskSign g) = chi ℝ (signSupport T) g := by
    rw [show maskSign g = gBlock g ∘ blockSlot from funext fun v => by cases v <;> rfl,
      chi_comp_eq_chi_projectSet]
    rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, ← signVal_xor]
    congr 1
    rw [← Bool.add_eq_xor, parityOn_eq_sum, parityOn_eq_sum]
    set P := projectSet blockSlot T
    have hP : ∑ k ∈ P, gBlock g k =
        (∑ s : Fin d, slotHas P .X s * g (.inl s)) +
        (∑ s : Fin d, slotHas P .U s * epsU g s) +
        (∑ s : Fin d, slotHas P .S s * epsS g s) := by
      have hfilt : ∑ k ∈ P, gBlock g k =
          ∑ k : SlotBlock × Fin d, decide (k ∈ P) * gBlock g k := by
        rw [show (∑ k : SlotBlock × Fin d, decide (k ∈ P) * gBlock g k) =
            ∑ k : SlotBlock × Fin d, if k ∈ P then gBlock g k else 0 from
          Finset.sum_congr rfl fun k _ => by
            by_cases hk : k ∈ P <;> simp [hk] <;> cases gBlock g k <;> rfl]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
      rw [hfilt, Fintype.sum_prod_type, hsum3]
      simp only [slotHas, gBlock, epsX]
    have hU := sum_tail_shift_bool (slotHas P .U) (chiSign g) (fun j => g (.inr (.inl j)))
    have hS := sum_tail_shift_bool (slotHas P .S) (chiSign g) (fun j => g (.inr (.inr j)))
    simp only [epsU, epsS, parityOn_eq_sum] at hP hU hS
    rw [hP, hU, hS]
    have hchi : chiSign g = ∑ s : Fin d, g (.inl s) := by simp [chiSign, parityOn_eq_sum, epsX]
    have hlhs :
        chiSign g + ((∑ s : Fin d, slotHas P .X s * g (.inl s)) +
          ((if h : 0 < d then slotHas P .U ⟨0, h⟩ * chiSign g else false) +
            ∑ j : Fin (d - 1),
              (slotHas P .U ⟨0, by have := j.isLt; omega⟩ +
                slotHas P .U ⟨j.val + 1, by have := j.isLt; omega⟩) * g (.inr (.inl j))) +
          ((if h : 0 < d then slotHas P .S ⟨0, h⟩ * chiSign g else false) +
            ∑ j : Fin (d - 1),
              (slotHas P .S ⟨0, by have := j.isLt; omega⟩ +
                slotHas P .S ⟨j.val + 1, by have := j.isLt; omega⟩) * g (.inr (.inr j)))) =
        ∑ idx : GSignIdx d, slotSignCoeff P idx * g idx := by
      simp only [Fintype.sum_sum_type, slotSignCoeff]
      have hinl :
          (chiSign g + ∑ s : Fin d, slotHas P .X s * g (.inl s) +
            (if h : 0 < d then slotHas P .U ⟨0, h⟩ * chiSign g else false) +
            (if h : 0 < d then slotHas P .S ⟨0, h⟩ * chiSign g else false)) =
            ∑ s : Fin d, (true ^^ slotHas P .X s ^^
              (if h : 0 < d then slotHas P .U ⟨0, h⟩ ^^ slotHas P .S ⟨0, h⟩ else false)) *
                g (.inl s) := by
        rw [hchi]
        by_cases hd : 0 < d
        · simp only [hd, ↓reduceDIte, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          cases slotHas P .X s <;> cases slotHas P .U ⟨0, hd⟩ <;> cases slotHas P .S ⟨0, hd⟩ <;>
            cases g (.inl s) <;> decide
        · have hemp : IsEmpty (Fin d) := ⟨fun s => hd s.pos⟩
          simp [hd]; rfl
      rw [← hinl]
      simp only [← Bool.add_eq_xor]
      abel
    rw [hlhs]
    conv_rhs => rw [signSupport, Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    cases slotSignCoeff P idx <;> cases g idx <;> simp <;> rfl
  simp only [hchar, expect_chi]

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
    have hd1 : 1 ≤ d := Fin.pos s
    omega
  omega

/-- Classification of degree-`≤ d` monomials surviving `G_sign`: they pick exactly one variable
from each of the `d` slots within a single block (`X`, `U`, or `S`). -/
private theorem classify_surviving_sign {d t : ℕ} (hd : 2 ≤ d)
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hsupp : signSupport T = ∅) :
    ∃ blk : SlotBlock,
      (∀ s : Fin d, #(T.filter fun v => blockSlot v = (blk, s)) = 1) ∧
      (∀ blk' : SlotBlock, blk' ≠ blk →
        ∀ s : Fin d, #(T.filter fun v => blockSlot v = (blk', s)) = 0) := by
  classical
  set P := projectSet blockSlot T
  let s0 : Fin d := ⟨0, by omega⟩
  have hzero (idx : GSignIdx d) : slotSignCoeff P idx = false := by
    have hnot : idx ∉ signSupport T := hsupp ▸ Finset.notMem_empty idx
    simpa only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true] using hnot
  have hu_const (s : Fin d) : slotHas P .U s = slotHas P .U s0 := by
    by_cases hs : s.val = 0
    · rw [show s = s0 from Fin.ext hs]
    · have hz := hzero (.inr (.inl ⟨s.val - 1, by omega⟩))
      have hseq : (⟨s.val - 1 + 1, by omega⟩ : Fin d) = s := Fin.ext (by simp; omega)
      simp only [slotSignCoeff, hseq] at hz
      cases h1 : slotHas P .U s0 <;> cases h2 : slotHas P .U s <;>
        rw [h1, h2] at hz <;> cases hz
  have hs_const (s : Fin d) : slotHas P .S s = slotHas P .S s0 := by
    by_cases hs : s.val = 0
    · rw [show s = s0 from Fin.ext hs]
    · have hz := hzero (.inr (.inr ⟨s.val - 1, by omega⟩))
      have hseq : (⟨s.val - 1 + 1, by omega⟩ : Fin d) = s := Fin.ext (by simp; omega)
      simp only [slotSignCoeff, hseq] at hz
      cases h1 : slotHas P .S s0 <;> cases h2 : slotHas P .S s <;>
        rw [h1, h2] at hz <;> cases hz
  have hx_eq (s : Fin d) :
      (true ^^ slotHas P .X s ^^ (slotHas P .U s0 ^^ slotHas P .S s0)) = false := by
    have hd0 : 0 < d := by omega
    simpa [slotSignCoeff, s0, hd0] using hzero (.inl s)
  have hx_const (s : Fin d) : slotHas P .X s = slotHas P .X s0 := by
    have h1 := hx_eq s; have h2 := hx_eq s0
    revert h1 h2; generalize slotHas P .X s = a; generalize slotHas P .X s0 = b
    generalize slotHas P .U s0 = u; generalize slotHas P .S s0 = w; decide +revert
  have hAtLeastOne : ∃ blk : SlotBlock, slotHas P blk s0 = true := by
    have h1 := hx_eq s0
    have hcases : slotHas P .X s0 = true ∨ slotHas P .U s0 = true ∨ slotHas P .S s0 = true := by
      revert h1; generalize slotHas P .X s0 = a; generalize slotHas P .U s0 = u
      generalize slotHas P .S s0 = w; decide +revert
    rcases hcases with hx | hu | hs
    · exact ⟨.X, hx⟩
    · exact ⟨.U, hu⟩
    · exact ⟨.S, hs⟩
  obtain ⟨blk, hblk0⟩ := hAtLeastOne
  have hblk_all (s : Fin d) : slotHas P blk s = true := by
    cases blk
    · exact (hx_const s).trans hblk0
    · exact (hu_const s).trans hblk0
    · exact (hs_const s).trans hblk0
  let cnt (b : SlotBlock) (s : Fin d) : ℕ := #(T.filter fun v => blockSlot v = (b, s))
  have hge (s : Fin d) : 1 ≤ cnt blk s := by
    have hmem : (blk, s) ∈ P := by simpa [slotHas] using hblk_all s
    have hodd : Odd (cnt blk s) := mem_projectSet.1 hmem
    obtain ⟨m, hm⟩ := hodd
    omega
  have hfib : ∑ b : SlotBlock, ∑ s : Fin d, cnt b s = #T := by
    simp only [cnt, Finset.card_filter]
    rw [← Fintype.sum_prod_type (f := fun p : SlotBlock × Fin d =>
      ∑ a ∈ T, if blockSlot a = p then 1 else 0), Finset.sum_comm]
    simp
  have hsum_blk : ∑ s : Fin d, cnt blk s ≤ d := by
    have hle : ∑ s : Fin d, cnt blk s ≤ ∑ b : SlotBlock, ∑ s : Fin d, cnt b s :=
      Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun s _ => Nat.zero_le _)
        (Finset.mem_univ blk)
    omega
  have hall_one : ∀ s : Fin d, cnt blk s = 1 := eq_one_of_one_le_sum_le (cnt blk) hge hsum_blk
  have hblk_d : ∑ s : Fin d, cnt blk s = d := by
    simp only [hall_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine ⟨blk, hall_one, fun blk' hne s => ?_⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun b => ∑ s', cnt b s') (Finset.mem_univ blk)
  rw [hfib, hblk_d] at hsplit
  have hrest0 : ∑ b ∈ Finset.univ.erase blk, ∑ s', cnt b s' = 0 := by omega
  have hb0 : ∑ s', cnt blk' s' = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ blk'⟩)).trans hrest0.le)
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ s)).trans hb0.le)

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
  if ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (.X, s) then
    Sum.inl fun s =>
      if h : ∃ i : Fin (2 ^ t), VarB.xInt s i ∈ T then some (Classical.choose h) else none
  else if ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (.U, s) then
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

private theorem not_exists_of_filter_zero {d t : ℕ} {T : Finset (VarB d t)} {blk : SlotBlock}
    (h0 : ∀ s : Fin d, #(T.filter fun w => blockSlot w = (blk, s)) = 0) :
    ¬ ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (blk, s) := by
  rintro ⟨s, v, hv, hvs⟩
  have hm : v ∈ T.filter (fun w => blockSlot w = (blk, s)) := Finset.mem_filter.2 ⟨hv, hvs⟩
  rw [Finset.card_eq_zero.1 (h0 s)] at hm
  exact Finset.notMem_empty _ hm

private theorem expect_gSwap_rail {d : ℕ} (blk : RailBlock) (F : (Fin d → Bool) → ℝ) :
    𝔼 σ : GSwap d, F (railSwapProj blk σ) = 𝔼 a : Fin d → Bool, F a := by
  cases blk
  · exact expect_gSwap_xRail F
  · exact expect_gSwap_uRail F

/-- Unified `G_swap` expectation helper for both `X`-block and `U`-block surviving monomials. -/
private theorem expect_swap_chi_railBlock {d t : ℕ} (blk : RailBlock) {T : Finset (VarB d t)}
    (hcard : #T ≤ d)
    (hcount : ∀ s : Fin d, #(T.filter fun w => blockSlot w = (blk.toSlot, s)) = 1)
    (Z : VarB d t → Bool) :
    𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z) =
      ∏ s : Fin d, (railFeat blk Z s (if h : ∃ i : Fin (2 ^ t), railVarInt blk s i ∈ T then
        some (Classical.choose h) else none) : ℝ) := by
  have hslot_iff (s : Fin d) (v : VarB d t) :
      blockSlot v = (blk.toSlot, s) ↔
        (∃ r, v = railVar0 blk s r) ∨ (∃ i, v = railVarInt blk s i) := by
    cases blk <;> cases v <;>
      simp [RailBlock.toSlot, blockSlot, railVar0, railVarInt, eq_comm]
  have hslot_inj (s₁ s₂ : Fin d) (v : VarB d t)
      (h1 : blockSlot v = (blk.toSlot, s₁)) (h2 : blockSlot v = (blk.toSlot, s₂)) : s₁ = s₂ :=
    congrArg Prod.snd (h1.symm.trans h2)
  have hr_ne_i (s : Fin d) (r : Bool) (i : Fin (2 ^ t)) :
      railVar0 blk s r ≠ railVarInt blk s i := by
    cases blk <;> intro h <;> cases h
  have hrail_inj (s : Fin d) {r₁ r₂ : Bool}
      (h : @railVar0 d t blk s r₁ = @railVar0 d t blk s r₂) : r₁ = r₂ := by
    cases blk <;> cases h <;> rfl
  have hint_inj (s : Fin d) {i₁ i₂ : Fin (2 ^ t)}
      (h : @railVarInt d t blk s i₁ = @railVarInt d t blk s i₂) : i₁ = i₂ := by
    cases blk <;> cases h <;> rfl
  have hperm_rail (σ : GSwap d) (s : Fin d) (r : Bool) :
      @permSwap d t σ (@railVar0 d t blk s r) =
        @railVar0 d t blk s (r ^^ railSwapProj blk σ s) := by
    cases blk <;> rfl
  have hperm_int (σ : GSwap d) (s : Fin d) (i : Fin (2 ^ t)) :
      @permSwap d t σ (@railVarInt d t blk s i) = @railVarInt d t blk s i := by
    cases blk <;> rfl
  choose f hf using fun s => Finset.card_eq_one.1 (hcount s)
  have hf_mem (s : Fin d) : f s ∈ T ∧ blockSlot (f s) = (blk.toSlot, s) :=
    Finset.mem_filter.1 (hf s ▸ Finset.mem_singleton_self _)
  have hf_inj : Function.Injective f := fun s₁ s₂ heq =>
    hslot_inj s₁ s₂ (f s₂) (heq ▸ (hf_mem s₁).2) (hf_mem s₂).2
  have hT_eq := eq_image_of_inj_subset hcard (fun s => (hf_mem s).1) hf_inj
  let step (s : Fin d) (b : Bool) : ℝ :=
    if h : ∃ r, f s = railVar0 blk s r then
      signVal (Z (railVar0 blk s (Classical.choose h ^^ b)))
    else signVal (Z (f s))
  have hchi (σ : GSwap d) :
      chi ℝ T (actSwap σ Z) = ∏ s : Fin d, step s (railSwapProj blk σ s) := by
    rw [chi_eq_prod_signVal, hT_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rcases (hslot_iff s (f s)).1 (hf_mem s).2 with ⟨r, hr⟩ | ⟨i, hi⟩
    · have hex : ∃ r', f s = railVar0 blk s r' := ⟨r, hr⟩
      have hrb : Classical.choose hex = r := hrail_inj s ((Classical.choose_spec hex).symm.trans hr)
      dsimp only [actSwap, step]
      rw [dite_eq_left hex, hrb, hr, hperm_rail]
    · have hnot : ¬ ∃ r, f s = railVar0 blk s r := by
        rintro ⟨r, hr⟩; exact hr_ne_i s r i (hr.symm.trans hi)
      dsimp only [actSwap, step]
      rw [dite_eq_right hnot, hi, hperm_int]
  simp only [hchi]
  rw [expect_gSwap_rail blk (fun a => ∏ s : Fin d, step s (a s)), expect_pi_prod step]
  refine Finset.prod_congr rfl fun s _ => ?_
  rcases (hslot_iff s (f s)).1 (hf_mem s).2 with ⟨r, hr⟩ | ⟨i, hi⟩
  · have hnot : ¬ ∃ i, railVarInt blk s i ∈ T := by
      rintro ⟨i, hi⟩
      have hm : railVarInt blk s i ∈ T.filter (fun w => blockSlot w = (blk.toSlot, s)) :=
        Finset.mem_filter.2 ⟨hi, (hslot_iff s _).2 (Or.inr ⟨i, rfl⟩)⟩
      rw [hf s, Finset.mem_singleton, hr] at hm; exact hr_ne_i s r i hm.symm
    have hex : ∃ r', f s = railVar0 blk s r' := ⟨r, hr⟩
    simp only [hnot, ↓reduceDIte, railFeat, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
      step, hex, expect_eq_sum_div_card, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool,
      Nat.cast_ofNat]
    cases Classical.choose hex <;> cases blk <;> simp [sgnQ_cast] <;> ring
  · have hex : ∃ i', railVarInt blk s i' ∈ T := ⟨i, hi ▸ (hf_mem s).1⟩
    have hchoose : Classical.choose hex = i := by
      have hm : railVarInt blk s (Classical.choose hex) ∈
          T.filter (fun w => blockSlot w = (blk.toSlot, s)) :=
        Finset.mem_filter.2 ⟨Classical.choose_spec hex, (hslot_iff s _).2 (Or.inr ⟨_, rfl⟩)⟩
      rw [hf s, Finset.mem_singleton, hi] at hm; exact hint_inj s hm
    have hnot : ¬ ∃ r, f s = railVar0 blk s r := by
      rintro ⟨r, hr⟩; exact hr_ne_i s r i (hr.symm.trans hi)
    simp only [hex, ↓reduceDIte, hchoose, railFeat, step, hnot]
    rw [hi, expect_const Finset.univ_nonempty, sgnQ_cast]

private theorem expect_swap_chi_surviving {d t : ℕ} (hd : 2 ≤ d)
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hsupp : signSupport T = ∅)
    (Z : VarB d t → Bool) :
    𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z) = PhiR Z (colOfT T) := by
  obtain ⟨blk, hcount, hother⟩ := classify_surviving_sign hd hcard hsupp
  let s0 : Fin d := ⟨0, by omega⟩
  cases blk with
  | X =>
    obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 (hcount s0)
    have hexX : ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (.X, s) :=
      ⟨s0, v0, Finset.mem_filter.1 (hv0 ▸ Finset.mem_singleton_self _)⟩
    simp only [colOfT, hexX, ↓reduceIte, PhiR, PhiQ, Rat.cast_prod]
    exact expect_swap_chi_railBlock .X hcard hcount Z
  | U =>
    obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 (hcount s0)
    have hexU : ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (.U, s) :=
      ⟨s0, v0, Finset.mem_filter.1 (hv0 ▸ Finset.mem_singleton_self _)⟩
    simp only [colOfT, not_exists_of_filter_zero (hother .X (by decide)), hexU, ↓reduceIte,
      PhiR, PhiQ, Rat.cast_prod]
    exact expect_swap_chi_railBlock .U hcard hcount Z
  | S =>
    choose f hf using fun s => Finset.card_eq_one.1 (hcount s)
    have hf_mem (s : Fin d) : f s ∈ T ∧ blockSlot (f s) = (.S, s) :=
      Finset.mem_filter.1 (hf s ▸ Finset.mem_singleton_self _)
    have hf_inj : Function.Injective f := fun s₁ s₂ heq =>
      congrArg Prod.snd ((hf_mem s₁).2.symm.trans (heq ▸ (hf_mem s₂).2))
    have hT_eq := eq_image_of_inj_subset hcard (fun s => (hf_mem s).1) hf_inj
    simp only [colOfT, not_exists_of_filter_zero (hother .X (by decide)),
      not_exists_of_filter_zero (hother .U (by decide)), ↓reduceIte]
    let stepS (s : Fin d) (k : Fin 4) : ℝ :=
      signVal (Z (match f s with | .sBit s' j => .sBit s' (j + k) | v => v))
    have hchi (σ : GSwap d) : chi ℝ T (actSwap σ Z) = ∏ s : Fin d, stepS s (σ.sShift s) := by
      rw [chi_eq_prod_signVal, hT_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hslot := (hf_mem s).2
      cases hv : f s <;> simp only [hv, blockSlot, Prod.mk.injEq, reduceCtorEq, false_and] at hslot
      rcases hslot with ⟨_, rfl⟩
      simp only [actSwap, permSwap, stepS, hv]
    simp only [hchi]
    rw [expect_gSwap_sShift (fun a => ∏ s : Fin d, stepS s (a s)), expect_pi_prod stepS]
    simp only [PhiR, PhiQ, Rat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hslot := (hf_mem s).2
    cases hv : f s with
    | sBit s' k =>
      simp only [hv, blockSlot, Prod.mk.injEq, true_and] at hslot; subst hslot
      simp only [stepS, hv, sBar, Rat.cast_div, Rat.cast_sum, Rat.cast_ofNat, sgnQ_cast,
        expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      congr 1; exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl
    | x0 _ _ | xInt _ _ | u0 _ _ | uInt _ _ =>
      simp only [hv, blockSlot, Prod.mk.injEq, reduceCtorEq, false_and] at hslot

private theorem targetSet_survives {d t : ℕ} (hd : 2 ≤ d) :
    signSupport (targetSet d t) = ∅ := by
  classical
  have hmem (blk : SlotBlock) (s : Fin d) :
      (blk, s) ∈ projectSet blockSlot (targetSet d t) ↔ blk = .U := by
    rw [mem_projectSet]
    have hfilt : (targetSet d t).filter (fun v => blockSlot v = (blk, s)) =
        if blk = .U then {VarB.uInt s (eInt d t (lastM d t) s)} else ∅ := by
      ext v
      simp only [targetSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      split_ifs with hU
      · subst hU
        constructor
        · rintro ⟨⟨s', rfl⟩, hslot⟩
          simp only [blockSlot, Prod.mk.injEq, true_and] at hslot
          subst hslot; exact Finset.mem_singleton_self _
        · intro hv
          rw [Finset.mem_singleton.1 hv]
          exact ⟨⟨s, rfl⟩, rfl⟩
      · constructor
        · rintro ⟨⟨s', rfl⟩, hslot⟩
          simp only [blockSlot, Prod.mk.injEq] at hslot
          exact absurd hslot.1.symm hU
        · intro hv; exact absurd hv (Finset.notMem_empty _)
    rw [hfilt]
    split_ifs with hU
    · subst hU; simp [Finset.card_singleton]
    · simp [hU]
  ext idx
  simp only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  rcases idx with s | (j | j)
  · simp [slotSignCoeff, slotHas, hmem, show 0 < d by omega]
  · simp [slotSignCoeff, slotHas, hmem]
  · simp [slotSignCoeff, slotHas, hmem]

private theorem colOfT_targetSet {d t : ℕ} (hd : 2 ≤ d) :
    colOfT (targetSet d t) = targetCol d t := by
  let s0 : Fin d := ⟨0, by omega⟩
  have hnotX : ¬ ∃ s : Fin d, ∃ v ∈ targetSet d t, blockSlot v = (.X, s) := by
    rintro ⟨s, v, hv, hvs⟩
    rw [targetSet, Finset.mem_image] at hv
    obtain ⟨s', _, rfl⟩ := hv
    cases hvs
  have hexU : ∃ s : Fin d, ∃ v ∈ targetSet d t, blockSlot v = (.U, s) := by
    refine ⟨s0, VarB.uInt s0 (eInt d t (lastM d t) s0),
      Finset.mem_image.2 ⟨s0, Finset.mem_univ s0, rfl⟩, rfl⟩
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
    by_cases h1 : ∃ s' : Fin d, ∃ w ∈ T, blockSlot w = (.X, s')
    · simp only [colOfT, h1, ↓reduceIte, targetCol] at hcol
      cases hcol
    · by_cases h2 : ∃ s' : Fin d, ∃ w ∈ T, blockSlot w = (.U, s')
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
    have hD1_ge : (1 : ℚ) ≤ D1 := Nat.one_le_cast.mpr hD1_pos
    have h2d_ge : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
    have hprod_gt : (1 : ℚ) < 2 * (2 : ℚ) ^ d * (D1 : ℚ) := by
      have h2dD : (1 : ℚ) ≤ (2 : ℚ) ^ d * (D1 : ℚ) := one_le_mul_of_one_le_of_one_le h2d_ge hD1_ge
      linarith
    exact (div_lt_one (by positivity)).2 hprod_gt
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
    ∃ (g : (VarB d t → Bool) → Bool) (S : Finset (VarB d t)),
      IsPTF d g ∧
      #S = d ∧
      ∀ q : (VarB d t → Bool) → ℝ,
        IsUnitMarginPTF d g q →
        (((2 ^ t / 4 : ℕ) : ℝ) ^ (d * (2 ^ t) ^ d)) / (2 : ℝ) ^ d ≤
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
        simp only [bVec, hc, ↓reduceIte, sgnQ, Bool.toNat_false, Bool.toNat_true] <;> norm_num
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
  refine ⟨gB, targetSet d t, hgB_ptf, card_targetSet d t, fun q hq => ?_⟩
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
    {S : Finset (Fin n)} (hSd : #S = d)
    (hf_um : ∀ q : (Fin n → Bool) → ℝ, IsUnitMarginPTF d f q →
      ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|)
    {a : Finset (Fin n) → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) :
    ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)| := by
  obtain ⟨q, hq, hfc⟩ := hrep.exists_isUnitMarginPTF hd
  have hLB := hf_um q hq
  have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hpow_ne : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  rw [hfc S hSd, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1))] at hLB
  have hLB'' : ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 / (2 : ℝ) ^ (d - 1) ≤
      |(a S : ℝ)| / (2 : ℝ) ^ (d - 1) := by
    simpa only [one_div, inv_mul_eq_div, h2d, div_mul_eq_div_div] using hLB
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d - 1))).1 hLB''

end BoundaryElim

public section

/-- **Explicit boundary-eliminated degree-`d` PTF weight lower bound on `n = 2 d k + 8 d`**:
for every `d ≥ 2` and `k = 2 ^ t ≥ 8` (`t ≥ 3`), there exist an explicit degree-`d` PTF `f` on
`2 * d * k + 8 * d` Boolean variables and a fixed target monomial `S` (`#S = d`), independent of
the representation, such that every real unit-margin degree-`d` PTF representation `q` satisfies
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d ≤ |fourierCoeff q S|`, and every `{0, 1}ⁿ`-basis
integer degree-`d` PTF representation `(a, θ)` satisfies
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|`. -/
theorem exists_ptf_unitMargin_ge {d t : ℕ} (hd : 2 ≤ d) (ht : 3 ≤ t) :
    let k := 2 ^ t
    ∃ (f : (Fin (2 * d * k + 8 * d) → Bool) → Bool) (S : Finset (Fin (2 * d * k + 8 * d))),
      IsPTF d f ∧
      #S = d ∧
      (∀ q : (Fin (2 * d * k + 8 * d) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin (2 * d * k + 8 * d)) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|) := by
  intro k
  obtain ⟨g, Sg, hg_ptf, hSg, hg_lb⟩ := exists_ptf_varB_unitMargin_ge hd ht
  let e : VarB d t ≃ Fin (2 * d * k + 8 * d) := varBEquivFin d t
  let f : (Fin (2 * d * k + 8 * d) → Bool) → Bool := fun y => g fun v => y (e v)
  let S : Finset (Fin (2 * d * k + 8 * d)) := Sg.map e.toEmbedding
  have hSd : #S = d := by simpa only [S, Finset.card_map] using hSg
  have hf_um :
      ∀ q : (Fin (2 * d * k + 8 * d) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S| := by
    intro q hq
    have hLB := hg_lb _ (hq.comp_equiv_symm e)
    rwa [fourierCoeff_comp_arrowCongr e q Sg] at hLB
  exact ⟨f, S, hg_ptf.comp_equiv e, hSd, hf_um, fun _ _ hrep =>
    bitPTF_lb_of_unitMargin (by omega) hSd hf_um hrep⟩

/-- **All-`n` explicit degree-`d` PTF weight lower bound for `n ≥ 24 d`**:
for every `d ≥ 2` and every integer `n ≥ 24 * d`, setting `t = Nat.log 2 ((n - 8 * d) / (2 * d))`
and `k = 2 ^ t ≥ 8` yields an explicit degree-`d` PTF on `Fin n` (padded with dummy coordinates
from the `2 * d * k + 8 * d`-variable construction) and a single target set `S` (`#S = d`)
satisfying `2 * d * k + 8 * d ≤ n`, `n - 8 * d < 4 * d * k`, and the same unit-margin and integer
bit-basis lower bounds for every representation. -/
theorem exists_ptf_all_n_unitMargin_ge {d n : ℕ} (hd : 2 ≤ d) (hn : 24 * d ≤ n) :
    let t := Nat.log 2 ((n - 8 * d) / (2 * d))
    let k := 2 ^ t
    ∃ (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)),
      IsPTF d f ∧
      #S = d ∧
      2 * d * k + 8 * d ≤ n ∧
      n - 8 * d < 4 * d * k ∧
      8 ≤ k ∧
      (∀ q : (Fin n → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin n) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|) := by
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
  obtain ⟨f0, S0, hf0_ptf, hS0, hf0_um, _⟩ := exists_ptf_unitMargin_ge hd ht
  let f : (Fin n → Bool) → Bool := padDummy hle f0
  let S : Finset (Fin n) := S0.map (Fin.castLEEmb hle)
  have hSd : #S = d := by simpa only [S, Finset.card_map] using hS0
  have hf_um :
      ∀ q : (Fin n → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S| := by
    intro q hq
    obtain ⟨q', hq', hfc⟩ := exists_isUnitMarginPTF_of_padDummy hle hq
    have hLB := hf0_um q' hq'
    rwa [hfc S0] at hLB
  exact ⟨f, S, hf0_ptf.padDummy hle, hSd, hle, hlt, hk_ge, hf_um, fun _ _ hrep =>
    bitPTF_lb_of_unitMargin (by omega) hSd hf_um hrep⟩

end

end Cslib.BitString
