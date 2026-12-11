/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flag.Len
public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import CslibFrontier.Foundations.GroupTheory.SLTower.UT
import CslibFrontier.Foundations.GroupTheory.SLTower.Coord
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unitriangular group windows and CAT(0) isometric actions

Matrix representations, block decompositions, short word bounds for rank-one elements `1 + u φᵀ`,
and diagonal-block length bounds on the unitriangular group `U n`; finite isometric actions on
complete CAT(0) spaces, fixed-point projections (`Flag.IsoAct.P`), translation actions on finite
`ℓ²` maps (`Flag.transAct`), window restrictions (`Flag.IsoAct.W`), displacements (`Flag.IsoAct.e`),
and the numerical averaging step (`Flag.step_num`).

## Main definitions

* `Flag.mat`, `Flag.mk`, `Flag.win`, `Flag.up`, `Flag.blk`: unitriangular matrices, windows, and
  block decompositions.
* `Flag.Len.S`, `Flag.Len.T`, `Flag.refl`, `Flag.Len.rms`, `Flag.Bd`, `Flag.tr`: root-element sums
  and diagonal-block projections.
* `Flag.IsoAct`, `Flag.IsoAct.len`, `Flag.IsoAct.Fix`, `Flag.IsoAct.P`, `Flag.transIso`,
  `Flag.transAct`: CAT(0) isometric actions and fixed-point projections.
* `Flag.wh`, `Flag.IsoAct.W`, `Flag.IsoAct.e`: window actions and displacements.

## Main results

* `Flag.win_x`, `Flag.up_add`, `Flag.blk_bijective`: window embeddings and block bijection.
* `Flag.exists_col`, `Flag.exists_row`, `Flag.Len.refl_S`, `Flag.Contr.comp`, `Flag.Len.rms_comp`,
  `Flag.S_add_le`: short word bounds and length estimates on `U n`.
* `Flag.IsoAct.P_spec`, `Flag.IsoAct.P_fix`, `Flag.IsoAct.P_comm`, `Flag.transAct_dist`:
  fixed-point projections and translation distances.
* `Flag.win_comm`, `Flag.IsoAct.Fix.sub`, `Flag.IsoAct.e_le`, `Flag.step_num`: window commuting,
  displacement bounds, and the averaging inequality.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  modules `Nc.Flag.Uni`, `Nc.Flag.Block`, `Nc.Flag.Words`, `Nc.Flag.Walk`, `Nc.Flag.Act`,
  `Nc.Flag.Main`, `Nc.Flag.Window`, and `Nc.Flag.Avg`
-/

/-! ## Unitriangular matrices and windows -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

/-- The matrix of an element. -/
abbrev mat {h : ℕ} (A : U h) : Matrix (Fin h) (Fin h) F2 := A.val.val

theorem mat_inj {h : ℕ} {A B : U h} (hAB : mat A = mat B) : A = B := Subtype.ext (Subtype.ext hAB)

theorem mat_mul {h : ℕ} (A B : U h) : mat (A * B) = mat A * mat B := rfl

theorem mat_one {h : ℕ} : mat (1 : U h) = 1 := rfl

theorem mat_x {h : ℕ} (j : Fin (h - 1)) : mat (x h j) = 1 + Matrix.single (lo j) (hi j) 1 := rfl

theorem mat_lt {h : ℕ} (A : U h) {i j : Fin h} (hij : j < i) : mat A i j = 0 :=
    (Cslib.SLTower.mem_U.mp A.property i j).1 hij

theorem mat_diag {h : ℕ} (A : U h) (i : Fin h) : mat A i i = 1 :=
  (Cslib.SLTower.mem_U.mp A.property i i).2

/-- An element from its matrix. -/
@[expose] def mk {h : ℕ} (M : Matrix (Fin h) (Fin h) F2) (h0 : ∀ i j, j < i → M i j = 0)
    (h1 : ∀ i, M i i = 1) : U h :=
  ⟨⟨M, by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [h1]
    · intro i j hij
      exact h0 i j hij⟩, Cslib.SLTower.mem_U.mpr fun i j => ⟨h0 i j, h1 i⟩⟩

theorem mat_mk {h : ℕ} (M : Matrix (Fin h) (Fin h) F2) (h0 : ∀ i j, j < i → M i j = 0)
    (h1 : ∀ i, M i i = 1) : mat (mk M h0 h1) = M := by rfl

/-- Regrouping a product of two sandwiches `P X Wᵀ` and `V Y Q` around the middle factor
`Wᵀ V`. -/
theorem mul_sandwich {k c d e f : ℕ} (P : Matrix (Fin k) (Fin c) F2) (X : Matrix (Fin c) (Fin d) F2)
    (W : Matrix (Fin k) (Fin d) F2) (V : Matrix (Fin k) (Fin e) F2) (Y : Matrix (Fin e) (Fin f) F2)
    (Q : Matrix (Fin f) (Fin k) F2) :
    P * X * Wᵀ * (V * Y * Q) = P * (X * (Wᵀ * V) * Y) * Q := by
  simp only [Matrix.mul_assoc]

section Win
variable {p n h : ℕ} (hp : p + n ≤ h)

/-- The place of an index of a window. -/
@[expose] def we (i : Fin n) : Fin h := ⟨p + i.val, by omega⟩

theorem we_inj {i j : Fin n} : we hp i = we hp j ↔ i = j := by
  simp only [we, Fin.ext_iff]; omega

theorem we_lt {i j : Fin n} : we hp i < we hp j ↔ i < j := by
  simp only [we, Fin.lt_def]; omega

/-- The window as an embedding. -/
@[expose] def weEmb : Fin n ↪ Fin h := ⟨we hp, fun _ _ e => (we_inj hp).1 e⟩

@[simp] theorem weEmb_apply (a : Fin n) : weEmb hp a = we hp a := rfl

/-- The inclusion matrix of a window. -/
abbrev wi : Matrix (Fin h) (Fin n) F2 := incl (weEmb hp)

theorem wi_t_mul : (wi hp)ᵀ * wi hp = 1 := incl_t_mul _

theorem wi_mul_apply (A : Matrix (Fin n) (Fin n) F2) (i j : Fin h) :
    (wi hp * A * (wi hp)ᵀ) i j =
      ∑ b, ∑ a, if i = we hp a ∧ j = we hp b then A a b else 0 := by
  simp only [Matrix.mul_apply, wi, incl_apply, weEmb_apply, Matrix.transpose_apply,
    sum_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases h1 : i = we hp a <;> by_cases h2 : j = we hp b <;> simp [h1, h2]

theorem wi_mul_we (A : Matrix (Fin n) (Fin n) F2) (a b : Fin n) :
    (wi hp * A * (wi hp)ᵀ) (we hp a) (we hp b) = A a b := by
  rw [wi_mul_apply, sum_eq_single b (fun c _ hc => by simp [we_inj, hc.symm]) (by simp),
    sum_eq_single a (fun c _ hc => by simp [we_inj, hc.symm]) (by simp)]
  simp

theorem wi_mul_not (A : Matrix (Fin n) (Fin n) F2) {i : Fin h} (hi : ∀ a, i ≠ we hp a)
    (j : Fin h) : (wi hp * A * (wi hp)ᵀ) i j = 0 := by
  simp [wi_mul_apply, hi]

theorem wi_mul_not' (A : Matrix (Fin n) (Fin n) F2) {j : Fin h} (hj : ∀ a, j ≠ we hp a)
    (i : Fin h) : (wi hp * A * (wi hp)ᵀ) i j = 0 := by
  simp [wi_mul_apply, hj]

/-- The matrix of a window element. -/
@[expose] def wm (A : Matrix (Fin n) (Fin n) F2) : Matrix (Fin h) (Fin h) F2 :=
  wi hp * A * (wi hp)ᵀ + (1 - wi hp * (1 : Matrix (Fin n) (Fin n) F2) * (wi hp)ᵀ)

theorem wm_one : wm hp 1 = 1 := by
  simp [wm]

theorem wm_mul (A B : Matrix (Fin n) (Fin n) F2) : wm hp (A * B) = wm hp A * wm hp B := by
  have hmul (C D : Matrix (Fin n) (Fin n) F2) :
      (wi hp * C * (wi hp)ᵀ) * (wi hp * D * (wi hp)ᵀ) = wi hp * (C * D) * (wi hp)ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((wi hp)ᵀ) (wi hp), wi_t_mul, Matrix.one_mul]
  unfold wm
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, hmul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

/-- The embedding of the unitriangular group of a window. -/
def win : U n →* U h where
  toFun A := mk (wm hp (mat A))
    (by
      intro i j hij
      unfold wm
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hij.ne']
      by_cases h1 : ∃ a, i = we hp a
      · obtain ⟨a, rfl⟩ := h1
        by_cases h2 : ∃ b, j = we hp b
        · obtain ⟨b, rfl⟩ := h2
          have hba : b < a := (we_lt hp).1 hij
          rw [wi_mul_we, wi_mul_we, mat_lt A hba, Matrix.one_apply_ne hba.ne']
          simp
        · push Not at h2
          rw [wi_mul_not' hp _ h2, wi_mul_not' hp _ h2]
          simp
      · push Not at h1
        rw [wi_mul_not hp _ h1, wi_mul_not hp _ h1]
        simp)
    (by
      intro i
      unfold wm
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq]
      by_cases h1 : ∃ a, i = we hp a
      · obtain ⟨a, rfl⟩ := h1
        rw [wi_mul_we, wi_mul_we, mat_diag, Matrix.one_apply_eq]
        simp
      · push Not at h1
        rw [wi_mul_not hp _ h1, wi_mul_not hp _ h1]
        simp)
  map_one' := mat_inj (by rw [mat_mk, mat_one, wm_one, mat_one])
  map_mul' A B := mat_inj (by rw [mat_mk, mat_mul, wm_mul]; rfl)

theorem mat_win (A : U n) : mat (win hp A) = wm hp (mat A) := by rfl

/-- The place of a type of a window. -/
@[expose] def wt (j : Fin (n - 1)) : Fin (h - 1) := ⟨p + j.val, by omega⟩

theorem win_x (j : Fin (n - 1)) : win hp (x n j) = x h (wt hp j) := by
  apply mat_inj
  rw [mat_win, mat_x, mat_x, wm, Matrix.mul_add, Matrix.add_mul]
  have : wi hp * Matrix.single (lo j) (hi j) (1 : F2) * (wi hp)ᵀ =
      Matrix.single (lo (wt hp j)) (hi (wt hp j)) (1 : F2) := by
    ext a b
    rw [wi_mul_apply, Matrix.single_apply, sum_eq_single (hi j), sum_eq_single (lo j)]
    · rw [show we hp (lo j) = lo (wt hp j) from rfl, show we hp (hi j) = hi (wt hp j) from rfl,
        Matrix.single_apply_same]
      simp only [eq_comm]
    · intro c _ hc
      rw [Matrix.single_apply_of_ne]
      · simp
      · exact fun h => hc h.1.symm
    · simp
    · intro c _ hc
      refine sum_eq_zero fun d _ => ?_
      rw [Matrix.single_apply_of_ne]
      · simp
      · exact fun h => hc h.2.symm
    · simp
  rw [this]
  abel

end Win

section Blocks
variable {a b : ℕ}

theorem hl : 0 + a ≤ a + b := by omega
theorem hr : a + b ≤ a + b := le_rfl

theorem wi_lr : (wi (hl (a := a) (b := b)))ᵀ * wi (hr (a := a) (b := b)) = 0 :=
  incl_t_mul_eq_zero _ _ fun i j => by
    simp only [weEmb_apply, we, ne_eq, Fin.ext_iff]; omega

theorem wi_rl : (wi (hr (a := a) (b := b)))ᵀ * wi (hl (a := a) (b := b)) = 0 := by
  rw [← Matrix.transpose_transpose (wi (hl (a := a) (b := b))), ← Matrix.transpose_mul, wi_lr,
    Matrix.transpose_zero]

theorem wi_add : wi (hl (a := a) (b := b)) * (wi (hl (a := a) (b := b)))ᵀ +
    wi (hr (a := a) (b := b)) * (wi (hr (a := a) (b := b)))ᵀ = 1 := by
  have hrow {p n : ℕ} (hp : p + n ≤ a + b) (k : Fin n) (j : Fin (a + b)) :
      (wi hp * (wi hp)ᵀ) (we hp k) j =
        (1 : Matrix (Fin (a + b)) (Fin (a + b)) F2) (we hp k) j := by
    by_cases hj : ∃ l, j = we hp l
    · obtain ⟨l, rfl⟩ := hj
      have h1 := wi_mul_we hp 1 k l
      rw [Matrix.mul_one] at h1
      simp [h1, Matrix.one_apply, we_inj]
    · push Not at hj
      have h1 := wi_mul_not' hp 1 hj (we hp k)
      rw [Matrix.mul_one] at h1
      simp [h1, (hj k).symm]
  ext i j
  rw [Matrix.add_apply]
  by_cases hi : i.val < a
  · obtain ⟨k, rfl⟩ : ∃ k, i = we (hl (a := a) (b := b)) k := ⟨⟨i.val, hi⟩, by simp [we]⟩
    have hnot (c : Fin b) : we (hl (a := a) (b := b)) k ≠ we (hr (a := a) (b := b)) c := by
      simp only [we, ne_eq, Fin.ext_iff]; omega
    have h0 := wi_mul_not (hr (a := a) (b := b)) 1 hnot j
    rw [Matrix.mul_one] at h0
    rw [hrow, h0, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, i = we (hr (a := a) (b := b)) k :=
      ⟨⟨i.val - a, by omega⟩, by simp only [we, Fin.ext_iff]; omega⟩
    have hnot (c : Fin a) : we (hr (a := a) (b := b)) k ≠ we (hl (a := a) (b := b)) c := by
      simp only [we, ne_eq, Fin.ext_iff]; omega
    have h0 := wi_mul_not (hl (a := a) (b := b)) 1 hnot j
    rw [Matrix.mul_one] at h0
    rw [hrow, h0, zero_add]

end Blocks

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Block decomposition of `U (a + b)` -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

variable {a b : ℕ}

/-- The inclusion of the first window. -/
abbrev wl (a b : ℕ) : Matrix (Fin (a + b)) (Fin a) F2 := wi (hl (a := a) (b := b))

/-- The inclusion of the second window. -/
abbrev wr (a b : ℕ) : Matrix (Fin (a + b)) (Fin b) F2 := wi (hr (a := a) (b := b))

/-- The elements `1 + M` with `M` in the upper right block. -/
def up (M : Matrix (Fin a) (Fin b) F2) : U (a + b) :=
  mk (1 + wl a b * M * (wr a b)ᵀ)
    (by
      intro i j hij
      rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne', zero_add, Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      refine sum_eq_zero fun l _ => ?_
      simp only [incl_apply, weEmb_apply, Matrix.transpose_apply]
      by_cases h1 : i = we (hl (a := a) (b := b)) l
      · by_cases h2 : j = we (hr (a := a) (b := b)) k
        · exfalso
          rw [h1, h2] at hij
          simp only [we, Fin.lt_def] at hij
          omega
        · simp [h2]
      · simp [h1])
    (by
      intro i
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
      rw [sum_eq_zero, add_zero]
      intro k _
      rw [Matrix.mul_apply, sum_mul]
      refine sum_eq_zero fun l _ => ?_
      simp only [incl_apply, weEmb_apply, Matrix.transpose_apply]
      by_cases h1 : i = we (hl (a := a) (b := b)) l
      · by_cases h2 : i = we (hr (a := a) (b := b)) k
        · exfalso
          rw [h1] at h2
          simp only [we, Fin.ext_iff] at h2
          omega
        · simp [h2]
      · simp [h1])

theorem mat_up (M : Matrix (Fin a) (Fin b) F2) : mat (up M) = 1 + wl a b * M * (wr a b)ᵀ := by
  rw [up, mat_mk]

theorem up_add (M N : Matrix (Fin a) (Fin b) F2) : up (M + N) = up M * up N := by
  apply mat_inj
  rw [mat_mul, mat_up, mat_up, mat_up]
  have : wl a b * M * (wr a b)ᵀ * (wl a b * N * (wr a b)ᵀ) = 0 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((wr a b)ᵀ) (wl a b), wi_rl]
    simp
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, this]
  abel

theorem wm_l (A : Matrix (Fin a) (Fin a) F2) : wm (hl (a := a) (b := b)) A =
    wl a b * A * (wl a b)ᵀ + wr a b * (wr a b)ᵀ := by
  rw [wm, Matrix.mul_one, ← wi_add (a := a) (b := b)]
  abel

theorem wm_r (A : Matrix (Fin b) (Fin b) F2) : wm (hr (a := a) (b := b)) A =
    wr a b * A * (wr a b)ᵀ + wl a b * (wl a b)ᵀ := by
  rw [wm, Matrix.mul_one, ← wi_add (a := a) (b := b)]
  abel

/-- The element with given blocks. -/
@[expose] def blk : U a × Matrix (Fin a) (Fin b) F2 × U b → U (a + b)
  | (A, M, C) => win (hr (a := a) (b := b)) C * up M * win (hl (a := a) (b := b)) A

private theorem mat_blk' (t : U a × Matrix (Fin a) (Fin b) F2 × U b) : mat (blk t) =
    wl a b * mat t.1 * (wl a b)ᵀ + wl a b * t.2.1 * (wr a b)ᵀ + wr a b * mat t.2.2 * (wr a b)ᵀ := by
  obtain ⟨A, M, C⟩ := t
  -- a sandwich vanishes when the middle factor does, and collapses when it is the identity
  have z {k k' : ℕ} (W : Matrix (Fin (a + b)) (Fin k) F2) (V : Matrix (Fin (a + b)) (Fin k') F2)
      (h : Wᵀ * V = 0) {c d : ℕ} (P : Matrix (Fin (a + b)) (Fin c) F2)
      (Q : Matrix (Fin d) (Fin (a + b)) F2) (X : Matrix (Fin c) (Fin k) F2)
      (Y : Matrix (Fin k') (Fin d) F2) : P * X * Wᵀ * (V * Y * Q) = 0 := by
    rw [mul_sandwich, h]
    simp
  have e {k : ℕ} (W : Matrix (Fin (a + b)) (Fin k) F2) (h : Wᵀ * W = 1)
      {c d : ℕ} (P : Matrix (Fin (a + b)) (Fin c) F2) (Q : Matrix (Fin d) (Fin (a + b)) F2)
      (X : Matrix (Fin c) (Fin k) F2) (Y : Matrix (Fin k) (Fin d) F2) :
      P * X * Wᵀ * (W * Y * Q) = P * (X * Y) * Q := by
    rw [mul_sandwich, h, Matrix.mul_one]
  have s1 : wl a b * (wl a b)ᵀ = wl a b * (1 : Matrix (Fin a) (Fin a) F2) * (wl a b)ᵀ := by
    rw [Matrix.mul_one]
  have s2 : wr a b * (wr a b)ᵀ = wr a b * (1 : Matrix (Fin b) (Fin b) F2) * (wr a b)ᵀ := by
    rw [Matrix.mul_one]
  change mat (win (hr (a := a) (b := b)) C * up M * win (hl (a := a) (b := b)) A) = _
  rw [mat_mul, mat_mul, mat_win, mat_win, mat_up, wm_l, wm_r, ← wi_add (a := a) (b := b), s1, s2]
  simp only [Matrix.add_mul, Matrix.mul_add, z (wl a b) (wr a b) wi_lr, z (wr a b) (wl a b) wi_rl,
    e (wl a b) (wi_t_mul _), e (wr a b) (wi_t_mul _), add_zero, zero_add]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

theorem blk_injective : Function.Injective
    (blk : U a × Matrix (Fin a) (Fin b) F2 × U b → U (a + b)) := by
  intro s t hst
  have h := congrArg mat hst
  have proj (t : U a × Matrix (Fin a) (Fin b) F2 × U b) :
      ((wl a b)ᵀ * mat (blk t) * wl a b = mat t.1) ∧
      ((wl a b)ᵀ * mat (blk t) * wr a b = t.2.1) ∧
      ((wr a b)ᵀ * mat (blk t) * wr a b = mat t.2.2) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [mat_blk']
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, wi_t_mul, wi_rl, Matrix.mul_zero,
        Matrix.mul_one, add_zero]
      rw [← Matrix.mul_assoc, wi_t_mul, Matrix.one_mul]
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, wi_t_mul, wi_lr, Matrix.mul_zero,
        Matrix.mul_one, zero_add]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, wi_t_mul, wi_lr, Matrix.one_mul,
        Matrix.zero_mul, add_zero]
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, wi_t_mul, wi_lr, Matrix.mul_zero,
        Matrix.mul_one, zero_add]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, wi_t_mul, wi_rl, Matrix.one_mul,
        Matrix.zero_mul, zero_add]
  refine Prod.ext (mat_inj ?_) (Prod.ext ?_ (mat_inj ?_))
  · rw [← (proj s).1, ← (proj t).1, h]
  · rw [← (proj s).2.1, ← (proj t).2.1, h]
  · rw [← (proj s).2.2, ← (proj t).2.2, h]

theorem two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

theorem tri_add (a b : ℕ) : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + a * b + b *
    (b - 1) / 2 := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have h3 := two_mul_tri (a + b)
  have h4 : (a + b) * (a + b - 1) = a * (a - 1) + 2 * (a * b) + b * (b - 1) := by
    rcases a with _ | a
    · simp
    · rcases b with _ | b
      · simp
      · rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
  omega

theorem blk_bijective : Function.Bijective
    (blk : U a × Matrix (Fin a) (Fin b) F2 × U b → U (a + b)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨blk_injective, ?_⟩
  have hM : Fintype.card (Matrix (Fin a) (Fin b) F2) = 2 ^ (a * b) := by
    change Fintype.card (Fin a → Fin b → F2) = _
    simp [← pow_mul, mul_comm]
  rw [Fintype.card_prod, Fintype.card_prod, hM, Cslib.SLTower.card_U, Cslib.SLTower.card_U,
      Cslib.SLTower.card_U,
    tri_add, pow_add, pow_add]
  ring

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Short words for rank-one elements -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

variable {n : ℕ}

/-- The total length of the generators. -/
@[expose] noncomputable def Len.S (l : Len (U n)) : ℝ := ∑ j : Fin (n - 1), l (x n j)

theorem Len.S_nonneg (l : Len (U n)) : 0 ≤ l.S := sum_nonneg fun _ _ => apply_nonneg l _

theorem Len.x_le_S (l : Len (U n)) (j : Fin (n - 1)) : l (x n j) ≤ l.S :=
  single_le_sum (f := fun j => l (x n j)) (fun _ _ => apply_nonneg l _) (mem_univ j)

theorem x_mul_apply (j : Fin (n - 1)) (A : U n) (i k : Fin n) :
    mat (x n j * A) i k = mat A i k + if i = lo j then mat A (hi j) k else 0 := by
  rw [mat_mul, mat_x, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  by_cases h : i = lo j
  · subst h
    simp
  · rw [ite_eq_right h]
    simp [Matrix.mul_apply, Ne.symm h]

theorem mul_x_apply (j : Fin (n - 1)) (A : U n) (i k : Fin n) :
    mat (A * x n j) i k = mat A i k + if k = hi j then mat A i (lo j) else 0 := by
  rw [mat_mul, mat_x, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  by_cases h : k = hi j
  · subst h
    simp
  · rw [ite_eq_right h]
    simp [Matrix.mul_apply, Ne.symm h]

/-- The sum of the lengths of the generators of types ≥ p. -/
noncomputable def Len.T (l : Len (U n)) (p : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin (n - 1) => p ≤ j.val), l (x n j)

theorem Len.T_zero (l : Len (U n)) : l.T 0 = l.S := by
  simp [Len.T, Len.S]

theorem Len.T_succ (l : Len (U n)) (j : Fin (n - 1)) : l.T j.val = l.T (j.val + 1) + l (x n j) := by
  unfold Len.T
  have : univ.filter (fun i : Fin (n - 1) => j.val ≤ i.val) =
      insert j (univ.filter fun i : Fin (n - 1) => j.val + 1 ≤ i.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

theorem exists_col_aux (l : Len (U n)) (a : Fin n) (k : ℕ) : ∀ p : ℕ, p + k = a.val →
    ∀ u : Fin n → F2, u a = 1 → (∀ i, a < i → u i = 0) → (∀ i : Fin n, i.val < p → u i = 0) →
    ∃ c d : U n, (∀ i j : Fin n, (i.val < p ∨ a ≤ i) → mat c i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i j : Fin n, (i.val < p ∨ a ≤ i) → mat d i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i : Fin n, mat d i a = if p ≤ i.val ∧ i ≤ a then 1 else 0) ∧
      (∀ i, mat (c * d) i a = u i) ∧ l c ≤ l.T p ∧ l d ≤ l.T p := by
  induction k with
  | zero =>
    intro p hp u hua hu1 hu2
    have hT : 0 ≤ l.T p := sum_nonneg fun _ _ => apply_nonneg l _
    refine ⟨1, 1, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i => ?_, fun i => ?_,
      (map_one_eq_zero l).trans_le hT, (map_one_eq_zero l).trans_le hT⟩
    · rw [mat_one, Matrix.one_apply]
      by_cases h : i = a
      · subst h
        simp; omega
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨h1, h2⟩
        exact h (le_antisymm h2 (Fin.le_def.2 (by omega)))
    · rw [mul_one, mat_one, Matrix.one_apply]
      rcases lt_trichotomy i a with h | h | h
      · rw [ite_eq_right h.ne, hu2 i (by rw [Fin.lt_def] at h; omega)]
      · subst h
        rw [ite_eq_left rfl, hua]
      · rw [ite_eq_right h.ne', hu1 i h]
  | succ k ih =>
    intro p hp u hua hu1 hu2
    have hpa : p < a.val := by omega
    have hpn : p < n - 1 := by have := a.isLt; omega
    set j : Fin (n - 1) := ⟨p, hpn⟩ with hj
    have hlo : (lo j).val = p := rfl
    have hhi : (hi j).val = p + 1 := rfl
    have hloa : lo j ≠ a := Fin.ne_of_val_ne (by rw [hlo]; omega)
    obtain ⟨c, d, hc, hd, hda, hcd, hlc, hld⟩ := ih (p + 1) (by omega)
      (Function.update u (lo j) 0) (by rw [Function.update_of_ne hloa.symm, hua])
      (fun i hi => by
        rw [Function.update_of_ne, hu1 i hi]
        rintro rfl
        rw [Fin.lt_def, hlo] at hi
        omega)
      (fun i hi => by
        by_cases h : i = lo j
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]
          apply hu2
          have : i.val ≠ p := fun h2 => h (Fin.ext h2)
          omega)
    have hT : l.T p = l.T (p + 1) + l (x n j) := l.T_succ j
    have hx0 := apply_nonneg l (x n j)
    have hclo : ∀ i, mat c i (lo j) = (1 : Matrix _ _ F2) i (lo j) := by
      intro i
      by_cases hi : i.val < p + 1
      · exact hc i _ (Or.inl hi)
      · have h1 : lo j < i := by rw [Fin.lt_def, hlo]; omega
        rw [mat_lt c h1, Matrix.one_apply_ne h1.ne']
    have hrow : ∀ i : Fin n, (i.val < p ∨ a ≤ i) → i ≠ lo j := by
      rintro i hi rfl
      rw [Fin.le_def, hlo] at hi
      omega
    have hrow' : ∀ i : Fin n, (i.val < p ∨ a ≤ i) → (i.val < p + 1 ∨ a ≤ i) :=
      fun _ => Or.imp_left Nat.lt_succ_of_lt
    have hd' : ∀ i k : Fin n,
        (i.val < p ∨ a ≤ i) → mat (x n j * d) i k = (1 : Matrix _ _ F2) i k := by
      intro i k hi
      rw [x_mul_apply, ite_eq_right (hrow i hi), add_zero, hd i k (hrow' i hi)]
    have hda' : ∀ i : Fin n, mat (x n j * d) i a = if p ≤ i.val ∧ i ≤ a then 1 else 0 := by
      intro i
      rw [x_mul_apply, hda, hda]
      by_cases h : i = lo j
      · subst h
        rw [ite_eq_right (by rw [hlo]; omega), ite_eq_left rfl, ite_eq_left, ite_eq_left, zero_add]
        · exact ⟨hlo.ge, Fin.le_def.2 (by omega)⟩
        · exact ⟨hhi.ge, Fin.le_def.2 (by omega)⟩
      · rw [ite_eq_right h, add_zero]
        have : i.val ≠ p := fun h2 => h (Fin.ext h2)
        congr 1
        exact propext (and_congr_left fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)
    have hld' : l (x n j * d) ≤ l.T p := by linarith [map_mul_le_add l (x n j) d]
    by_cases hu : u (lo j) = 0
    · refine ⟨c * x n j, x n j * d, fun i k hi => ?_, hd', hda', fun i => ?_, ?_, hld'⟩
      · rw [mul_x_apply, hclo, Matrix.one_apply_ne (hrow i hi), ite_self, add_zero,
          hc i k (hrow' i hi)]
      · rw [mul_assoc, ← mul_assoc (x n j), Cslib.SLTower.x_mul_self, one_mul, hcd]
        by_cases h : i = lo j
        · rw [h, Function.update_self, hu]
        · rw [Function.update_of_ne h]
      · linarith [map_mul_le_add l c (x n j)]
    · have hu' : u (lo j) = 1 := by
        generalize u (lo j) = b at hu
        revert b; decide
      refine ⟨c, x n j * d, fun i k hi => hc i k (hrow' i hi), hd', hda', fun i => ?_, ?_, hld'⟩
      · have e : mat (c * (x n j * d)) i a = mat (c * d) i a + mat c i (lo j) * mat d (hi j) a := by
          rw [mat_mul c (x n j * d), mat_mul c d, Matrix.mul_apply, Matrix.mul_apply]
          simp only [x_mul_apply, mul_add, sum_add_distrib]
          simp
        rw [e, hcd, hclo, hda, ite_eq_left ⟨hhi.ge, Fin.le_def.2 (by omega)⟩, mul_one]
        by_cases h : i = lo j
        · rw [h, Function.update_self, hu', Matrix.one_apply_eq, zero_add]
        · rw [Function.update_of_ne h, Matrix.one_apply_ne h, add_zero]
      · linarith

theorem exists_col (l : Len (U n)) (a : Fin n) (u : Fin n → F2) (hua : u a = 1)
    (hu : ∀ i, a < i → u i = 0) :
    ∃ g : U n, (∀ i j : Fin n, a ≤ i → mat g i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i, mat g i a = u i) ∧ l g ≤ 2 * l.S := by
  obtain ⟨c, d, hc, hd, -, hcd, hlc, hld⟩ := exists_col_aux l a a.val 0 (by omega) u hua hu
    (fun i hi => absurd hi (by omega))
  refine ⟨c * d, fun i j hi => ?_, hcd, ?_⟩
  · rw [mat_mul, Matrix.mul_apply]
    simp only [hc i _ (Or.inr hi)]
    rw [← hd i j (Or.inr hi), ← Matrix.mul_apply, Matrix.one_mul]
  · rw [Len.T_zero] at hlc hld
    have := map_mul_le_add l c d
    linarith

/-- Reflection in the antidiagonal. -/
def refl (A : U n) : U n :=
  mk (Matrix.of fun i j => mat A (Fin.rev j) (Fin.rev i))
    (fun _ _ hij => mat_lt A (Fin.rev_lt_rev.2 hij)) (fun _ => mat_diag A _)

theorem refl_apply (A : U n) (i j : Fin n) : mat (refl A) i j = mat A (Fin.rev j) (Fin.rev i) :=
    by rfl

theorem refl_mul (A B : U n) : refl (A * B) = refl B * refl A := by
  apply mat_inj
  ext i j
  rw [refl_apply, mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun k _ => ?_
  rw [refl_apply, refl_apply, mul_comm]
  rfl

theorem refl_one : refl (1 : U n) = 1 := by
  apply mat_inj
  ext i j
  rw [refl_apply, mat_one, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.rev_inj, eq_comm]

theorem refl_inv (A : U n) : refl A⁻¹ = (refl A)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← refl_mul, mul_inv_cancel, refl_one]

theorem refl_x (j : Fin (n - 1)) : refl (x n j) = x n (Fin.rev j) := by
  apply mat_inj
  ext i k
  rw [refl_apply, mat_x, mat_x, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.one_apply, Matrix.single_apply, Matrix.single_apply]
  have h1 : lo j = Fin.rev k ↔ hi (Fin.rev j) = k := by
    simp only [lo, hi, Fin.ext_iff, Fin.val_rev]
    have := j.isLt; have := k.isLt
    omega
  have h2 : hi j = Fin.rev i ↔ lo (Fin.rev j) = i := by
    simp only [lo, hi, Fin.ext_iff, Fin.val_rev]
    have := j.isLt; have := i.isLt
    omega
  simp only [Fin.rev_inj, h1, h2, eq_comm (a := k), and_comm]

/-- The reflected length. -/
@[expose] def Len.refl (l : Len (U n)) : Len (U n) where
  toFun A := l (Cslib.Circuits.Arithmetic.Separation.Flag.refl A)
  map_one' := by rw [refl_one, map_one_eq_zero l]
  inv' g := by rw [refl_inv, map_inv_eq_map l]
  mul_le' g h := by
    rw [refl_mul, add_comm]
    exact map_mul_le_add l _ _

theorem Len.refl_S (l : Len (U n)) : l.refl.S = l.S := by
  unfold Len.S
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  change l (Cslib.Circuits.Arithmetic.Separation.Flag.refl _) = _
  rw [refl_x]
  simp

theorem exists_row (l : Len (U n)) (b : Fin n) (φ : Fin n → F2) (hb : φ b = 1)
    (hφ : ∀ i, i < b → φ i = 0) :
    ∃ g : U n, (∀ i j : Fin n, j ≤ b → mat g i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ j, mat g b j = φ j) ∧ l g ≤ 2 * l.S := by
  obtain ⟨g, h1, h2, h3⟩ := exists_col l.refl (Fin.rev b) (fun i => φ (Fin.rev i))
    (by simpa using hb) (fun i hi => hφ _ (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hi))
  refine ⟨refl g, fun i j hj => ?_, fun j => ?_, ?_⟩
  · rw [refl_apply, h1 _ _ (Fin.rev_le_rev.2 hj), Matrix.one_apply, Matrix.one_apply]
    simp [Fin.rev_inj, eq_comm]
  · rw [refl_apply, h2]
    simp
  · rw [Len.refl_S] at h3
    exact h3

theorem lead_le (l : Len (U n)) (j : Fin (n - 1)) (u φ : Fin n → F2) (hu1 : u (lo j) = 1)
    (hu : ∀ i, lo j < i → u i = 0) (hφ1 : φ (hi j) = 1) (hφ : ∀ i, i < hi j → φ i = 0)
    (A : U n) (hA : mat A = 1 + Matrix.vecMulVec u φ) : l A ≤ 9 * l.S := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_col l (lo j) u hu1 hu
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_row l (hi j) φ hφ1 hφ
  set Y : U n := k⁻¹ * x n j * k with hY
  have hlt := Cslib.SLTower.lo_lt_hi j
  have hkY : mat (k * Y) = mat k * (1 + Matrix.vecMulVec (Pi.single (lo j) 1) φ) := by
    have : k * Y = x n j * k := by rw [hY]; group
    rw [this]
    ext i m
    rw [x_mul_apply, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hk2, Matrix.mul_apply]
    congr 1
    simp only [Matrix.vecMulVec_apply]
    rw [sum_eq_single (lo j)]
    · rw [hk1 _ _ hlt.le, Matrix.one_apply, Pi.single_eq_same, one_mul]
      split_ifs <;> simp
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc]
      simp
    · simp
  have hYm : mat Y = 1 + Matrix.vecMulVec (Pi.single (lo j) 1) φ := by
    have h1 : mat k⁻¹ * mat k = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
    rw [mat_mul] at hkY
    calc mat Y = mat k⁻¹ * mat k * mat Y := by rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hkY, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hAg : A * g = g * Y := by
    apply mat_inj
    rw [mat_mul, mat_mul, hA, hYm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    congr 1
    ext i m
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply]
    have h1 : ∀ c, u i * φ c * mat g c m = u i * φ c * (1 : Matrix (Fin n) (Fin n) F2) c m := by
      intro c
      by_cases hc : c < hi j
      · rw [hφ c hc]; simp
      · rw [hg1 c m (hlt.le.trans (not_lt.1 hc))]
    rw [sum_congr rfl fun c _ => h1 c, sum_eq_single m, sum_eq_single (lo j)]
    · rw [hg2, Pi.single_eq_same, Matrix.one_apply_eq]
      ring
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc]
      simp
    · simp
    · intro c _ hc
      rw [Matrix.one_apply_ne hc, mul_zero]
    · simp
  have hA2 : A = g * Y * g⁻¹ := by rw [← hAg]; group
  have h1 := l.conj g Y
  rw [← hA2] at h1
  have h2 := l.conj k⁻¹ (x n j)
  rw [inv_inv, ← hY, map_inv_eq_map l] at h2
  have h3 := l.x_le_S j
  linarith

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Lengths on `U n` and diagonal blocks -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

theorem three_le {T : Type*} [Fintype T] (c f g k : T → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hg : ∀ t, 0 ≤ g t) (hk : ∀ t, 0 ≤ k t) (h : ∀ t, c t ≤ f t + (g t + k t)) :
    √(∑ t, c t ^ 2) ≤ √(∑ t, f t ^ 2) + (√(∑ t, g t ^ 2) + √(∑ t, k t ^ 2)) := by
  have h1 := sqrt_sum_le univ f (fun t => g t + k t) c hc h
  have h2 := sqrt_sum_le univ g k (fun t => g t + k t)
    (fun t => add_nonneg (hg t) (hk t)) fun t => le_rfl
  linarith

theorem Contr.comp {G H : Type*} [Group G] [Group H] {l : Len H} {m : ℕ} {s : ℝ}
    (h : Contr l m s) (φ : G →* H) : Contr (l.comp φ) m s := by
  intro τ hτ i
  exact h (fun M => φ (τ M)) (fun M N => by rw [hτ, map_mul]) i

/-- The root mean square of a length. -/
noncomputable def Len.rms {G : Type*} [Group G] [Fintype G] (l : Len G) : ℝ :=
  √((∑ g : G, l g ^ 2) / Fintype.card G)

theorem Len.rms_nonneg {G : Type*} [Group G] [Fintype G] (l : Len G) : 0 ≤ l.rms :=
  Real.sqrt_nonneg _

theorem Len.rms_sq {G : Type*} [Group G] [Fintype G] (l : Len G) :
    l.rms ^ 2 = (∑ g : G, l g ^ 2) / Fintype.card G :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- The mean square along a surjective homomorphism. -/
theorem Len.rms_comp {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (l : Len H)
    (φ : G →* H) (hφ : Function.Surjective φ) : Len.rms (l.comp φ) = l.rms := by
  classical
  unfold Len.rms
  congr 1
  have hG : (0 : ℝ) < Fintype.card G := mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card H := mod_cast Fintype.card_pos
  rw [div_eq_div_iff hG.ne' hH.ne']
  have h1 : ∑ h : H, ∑ g : G, l (h * φ g) ^ 2 = Fintype.card G * ∑ h : H, l h ^ 2 := by
    have e (g) : ∑ h : H, l (h * φ g) ^ 2 = ∑ h : H, l h ^ 2 :=
      Equiv.sum_comp (Equiv.mulRight (φ g)) fun h => l h ^ 2
    rw [sum_comm, sum_congr rfl fun g _ => e g]
    simp
  have h2 : ∑ h : H, ∑ g : G, l (h * φ g) ^ 2 = Fintype.card H * ∑ g : G, l (φ g) ^ 2 := by
    have e (h : H) : ∑ g : G, l (h * φ g) ^ 2 = ∑ g : G, l (φ g) ^ 2 := by
      obtain ⟨k, rfl⟩ := hφ h
      exact (sum_congr rfl fun g _ => by rw [← map_mul φ]; rfl).trans
        (Equiv.sum_comp (Equiv.mulLeft k) fun g => l (φ g) ^ 2)
    rw [sum_congr rfl fun h _ => e h]
    simp
  change (∑ g : G, l (φ g) ^ 2) * _ = _
  linarith

/-- The bound of Lemma lem:first for one n with the constant κ. -/
@[expose] def Bd (m : ℕ) (s : ℝ) (n : ℕ) (κ : ℝ) : Prop :=
  ∀ l : Len (U n), Contr l m s → l.rms ≤ κ * l.S

theorem bd_one (m : ℕ) (s : ℝ) : Bd m s 1 0 := by
  intro l _
  have h1 (g : U 1) : g = 1 := mat_inj <| Matrix.ext fun i j => by
    rw [Subsingleton.elim i j, mat_diag, mat_one, Matrix.one_apply_eq]
  rw [Len.rms, sum_eq_zero fun g _ => by simp [h1 g, map_one_eq_zero l]]
  simp

theorem S_add_le {a b : ℕ} (l : Len (U (a + b))) :
    Len.S (l.comp (win (hl (a := a) (b := b)))) + Len.S (l.comp (win (hr (a := a) (b := b)))) ≤
      l.S := by
  unfold Len.S
  have hblock {p n} (hp : p + n ≤ a + b) :
      ∑ j, (l.comp (win hp)) (x n j) = ∑ k ∈ univ.image (wt hp), l (x _ k) := by
    rw [sum_image fun _ _ _ _ h => by simpa [wt, Fin.ext_iff] using h]
    exact sum_congr rfl fun _ _ => congrArg l (win_x ..)
  rw [hblock hl, hblock hr, ← sum_union]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => apply_nonneg l _
  · rw [disjoint_left]
    rintro k hk₁ hk₂
    obtain ⟨j, -, rfl⟩ := mem_image.1 hk₁
    obtain ⟨j', -, h⟩ := mem_image.1 hk₂
    simp only [wt, Fin.ext_iff] at h; omega

/-- The upper left block. -/
def tr {n n' : ℕ} (h : n ≤ n') : U n' →* U n where
  toFun A := mk (Matrix.of fun i j => mat A (Fin.castLE h i) (Fin.castLE h j))
    (fun i j hij => mat_lt A (by simpa using hij)) (fun i => mat_diag A _)
  map_one' := by
    apply mat_inj
    ext i j
    change (1 : Matrix _ _ F2) (Fin.castLE h i) (Fin.castLE h j) = (1 : Matrix _ _ F2) i j
    simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' A B := by
    apply mat_inj
    ext i j
    change mat (A * B) (Fin.castLE h i) (Fin.castLE h j) = _
    rw [mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine sum_bij_ne_zero (fun k _ _ => Fin.castLE h k) (fun _ _ _ => mem_univ _)
      (fun k _ _ k' _ _ hk => by simpa [Fin.ext_iff] using hk) ?_ (fun _ _ _ => rfl)
    intro k _ hk
    have hkj : k ≤ Fin.castLE h j := by
      by_contra hlt
      rw [mat_lt B (not_le.1 hlt), mul_zero] at hk
      exact hk rfl
    have hkn : k.val < n := lt_of_le_of_lt (Fin.le_def.1 hkj) j.isLt
    exact ⟨⟨k.val, hkn⟩, mem_univ _, hk, rfl⟩

theorem tr_apply {n n' : ℕ} (h : n ≤ n') (A : U n') (i j : Fin n) :
    mat (tr h A) i j = mat A (Fin.castLE h i) (Fin.castLE h j) := by rfl

theorem tr_surjective {n n' : ℕ} (h : n ≤ n') : Function.Surjective (tr h) := by
  intro A
  have h0 : 0 + n ≤ n' := by omega
  refine ⟨win h0 A, mat_inj <| Matrix.ext fun i j => ?_⟩
  have e (k : Fin n) : Fin.castLE h k = we h0 k := by simp [we, Fin.ext_iff]
  rw [tr_apply, mat_win, e, e, wm, Matrix.add_apply, Matrix.sub_apply, wi_mul_we, wi_mul_we]
  simp [Matrix.one_apply, we_inj]

theorem bd_mono {m : ℕ} {s : ℝ} {n n' : ℕ} (h : n ≤ n') {κ : ℝ} (hκ : 0 ≤ κ) (hB : Bd m s n' κ) :
    Bd m s n κ := by
  intro l hC
  have h1 := hB (l.comp (tr h)) (hC.comp _)
  rw [Len.rms_comp _ _ (tr_surjective h)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hκ)
  unfold Len.S
  have e (j : Fin (n' - 1)) : (l.comp (tr h)) (x n' j) =
      if hj : j.val < n - 1 then l (x n ⟨j.val, hj⟩) else 0 := by
    change l (tr h (x n' j)) = _
    split_ifs with hj
    · refine congrArg l (mat_inj <| Matrix.ext fun a b => ?_)
      simp [tr_apply, mat_x, Matrix.one_apply, Matrix.single_apply, lo, hi, Fin.ext_iff]
    · have htr : tr h (x n' j) = 1 := mat_inj <| Matrix.ext fun a b => by
        have : ¬(j.val = a.val ∧ j.val + 1 = b.val) := by
          have := b.isLt
          omega
        simp [tr_apply, mat_x, mat_one, Matrix.one_apply, lo, hi, Fin.ext_iff, this]
      rw [htr, map_one_eq_zero l]
  rw [sum_congr rfl fun j _ => e j,
    ← sum_filter_add_sum_filter_not univ (fun j : Fin (n' - 1) => j.val < n - 1),
    sum_eq_zero (s := univ.filter fun j : Fin (n' - 1) => ¬ j.val < n - 1)
      (fun j hj => by simp [(mem_filter.1 hj).2]), add_zero]
  exact le_of_eq <| sum_bij' (fun j hj => ⟨j.val, (mem_filter.1 hj).2⟩)
    (fun j _ => ⟨j.val, by have := j.isLt; omega⟩) (fun _ _ => mem_univ _)
    (fun j _ => by simp [j.isLt]) (fun _ _ => rfl) (fun _ _ => rfl)
    fun j hj => by simp [(mem_filter.1 hj).2]

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Isometric actions and fixed-point projections -/

public section

open Finset

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0

/-- An action of `G` on `Z` by isometries: a homomorphism into the isometries of `Z`. -/
abbrev IsoAct (G Z : Type*) [Group G] [MetricSpace Z] := G →* (Z ≃ᵢ Z)

namespace IsoAct
variable {G H Z : Type*} [Group G] [Group H] [MetricSpace Z] (A : IsoAct G Z)

theorem act_mul (g h : G) (z : Z) : A (g * h) z = A g (A h z) := by
  rw [map_mul, IsometryEquiv.mul_apply]

theorem act_one (z : Z) : A 1 z = z := by
  rw [map_one, IsometryEquiv.coe_one, id]

/-- The displacement `g ↦ dist z (g • z)` of a point, a length function. -/
def len (z : Z) : Len G where
  toFun g := dist z (A g z)
  map_one' := by rw [act_one, dist_self]
  inv' g := by
    rw [← (A g).dist_eq, ← act_mul, mul_inv_cancel, act_one, dist_comm]
  mul_le' g h := by
    rw [act_mul]
    refine (dist_triangle z (A g z) _).trans ?_
    rw [(A g).dist_eq]

theorem len_apply (z : Z) (g : G) : A.len z g = dist z (A g z) := by rfl

/-- Fixed points. -/
@[expose] def Fix (z : Z) : Prop := ∀ g, A g z = z

section proj
variable [CompleteCAT0Space Z] [Fintype G]

theorem exists_proj (z : Z) : ∃ b, IsBarycenter (fun _ : G => (1 : ℝ)) (fun g => A g z) b := by
  have : Nonempty Z := ⟨z⟩
  exact exists_isBarycenter _ (fun _ => zero_le_one) _

/-- The projection to the fixed points: the barycentre of the orbit. -/
noncomputable def P (z : Z) : Z := Classical.choose (A.exists_proj z)

theorem P_spec (z : Z) : IsBarycenter (fun _ : G => (1 : ℝ)) (fun g => A g z) (A.P z) :=
  Classical.choose_spec (A.exists_proj z)

theorem card_pos' : (0 : ℝ) < ∑ _g : G, (1 : ℝ) := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_pos

/-- A surjective isometry `f` that commutes with every group element commutes with the
projection. -/
theorem P_comm (f : Z → Z) (hf : Isometry f) (hs : Function.Surjective f)
    (hc : ∀ g z, f (A g z) = A g (f z)) (z : Z) : f (A.P z) = A.P (f z) := by
  have h1 := (A.P_spec z).map hf hs
  simp only [hc] at h1
  exact h1.unique card_pos' (A.P_spec (f z))

theorem P_fix (z : Z) : A.Fix (A.P z) := fun g =>
  ((A.P_spec z).map (A g).isometry (A g).surjective).unique card_pos' <| by
    simpa [Function.comp_def, act_mul] using (A.P_spec z).comp_equiv (Equiv.mulLeft g)

end proj
end IsoAct

/-- The arithmetic at the end of the proof of Lemma lem:angle (a quadrangle with two right angles).
-/
theorem angle_num {r r' α β Q A c : ℝ} (hr : 0 < r) (hr' : 0 < r') (hα : 0 < α) (hβ : 0 < β)
    (hA1 : r ^ 2 + α ^ 2 ≤ A) (hA2 : r' ^ 2 + β ^ 2 ≤ A)
    (hQ : α ^ 2 + β ^ 2 - 2 * c * (α * β) ≤ Q)
    (hbox : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      t * (1 - t) * A + s * (1 - s) * Q ≤ (1 - t) * (1 - s) * r ^ 2 + (1 - t) * s * r' ^ 2 +
        t * (1 - s) * α ^ 2 + t * s * β ^ 2) :
    Q ≤ r ^ 2 + r' ^ 2 + 2 * c * (r * r') := by
  set T := r * α + r' * β with hT
  set S := r * β + r' * α with hS
  set N := r * r' + α * β with hN
  have hT0 : 0 < T := by positivity
  have hN0 : 0 < N := by positivity
  set s := r * α / T with hs
  set t := r * r' / N with ht
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hT0).mpr (by rw [hT]; linarith [mul_nonneg hr'.le hβ.le])
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hN0).mpr (by rw [hN]; linarith [mul_nonneg hα.le hβ.le])
  have hb := hbox s t hs0 hs1 ht0 ht1
  have hA : (1 - s) * (r ^ 2 + α ^ 2) + s * (r' ^ 2 + β ^ 2) ≤ A := by
    linarith [mul_le_mul_of_nonneg_left hA1 (sub_nonneg.mpr hs1),
      mul_le_mul_of_nonneg_left hA2 hs0]
  have hA' := mul_le_mul_of_nonneg_left hA (mul_nonneg ht0 (sub_nonneg.mpr ht1))
  have h1 : s * (1 - s) * Q ≤ (1 - t) ^ 2 * ((1 - s) * r ^ 2 + s * r' ^ 2) +
      t ^ 2 * ((1 - s) * α ^ 2 + s * β ^ 2) := by linarith
  have e1 : 1 - s = r' * β / T := by rw [hs, hT]; field_simp; ring
  have e2 : 1 - t = α * β / N := by rw [ht, hN]; field_simp; ring
  have e3 : (1 - s) * r ^ 2 + s * r' ^ 2 = r * r' * S / T := by
    rw [e1, hs, hS]; field_simp
  have e4 : (1 - s) * α ^ 2 + s * β ^ 2 = α * β * S / T := by
    rw [e1, hs, hS]; field_simp; ring
  have e5 : (1 - t) ^ 2 * (r * r' * S / T) + t ^ 2 * (α * β * S / T) =
      (r * r' * (α * β)) * (S / (T * N)) := by
    rw [e2, ht]; field_simp; rw [hN]; ring
  have e6 : s * (1 - s) = (r * r' * (α * β)) * (1 / T ^ 2) := by
    rw [e1, hs]; field_simp
  rw [e3, e4, e5, e6, mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  have h3 : Q * N ≤ T * S := by
    calc Q * N = T ^ 2 * N * (1 / T ^ 2 * Q) := by field_simp
      _ ≤ T ^ 2 * N * (S / (T * N)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = T * S := by field_simp
  have h4 : r * r' * (α ^ 2 + β ^ 2) ≤ r * r' * (Q + 2 * c * (α * β)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e9 : T * S = α * β * (r ^ 2 + r' ^ 2) + r * r' * (α ^ 2 + β ^ 2) := by rw [hT, hS]; ring
  rw [e9, hN] at h3
  exact le_of_mul_le_mul_left (a := α * β) (by linarith) (by positivity)

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Translation action on `ℓ²` maps -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0

/-! ### Maps of a group into a complete CAT(0) space -/

section Maps
variable {G : Type} [Group G] [Fintype G] {Y : Type} [MetricSpace Y]

/-- The translation of maps `z ↦ (k ↦ z (g⁻¹ k))`, an isometry of the `ℓ²` product. -/
@[expose] def transIso (G Y : Type) [Group G] [Fintype G] [MetricSpace Y] (g : G) :
    (PiLp 2 fun _ : G => Y) ≃ᵢ (PiLp 2 fun _ : G => Y) where
  toFun z := WithLp.toLp 2 fun k => z (g⁻¹ * k)
  invFun z := WithLp.toLp 2 fun k => z (g * k)
  left_inv z := by ext k; simp
  right_inv z := by ext k; simp
  isometry_toFun := Isometry.of_dist_eq fun z z' => by
    have h1 : dist (WithLp.toLp 2 fun k => z (g⁻¹ * k) : PiLp 2 fun _ : G => Y)
        (WithLp.toLp 2 fun k => z' (g⁻¹ * k)) ^ 2 = dist z z' ^ 2 := by
      rw [PiLp.dist_sq_eq_sum, PiLp.dist_sq_eq_sum]
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun k => dist (z k) (z' k) ^ 2)
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h1

/-- The action of `G` on maps by translation. -/
@[expose] def transAct (G Y : Type) [Group G] [Fintype G] [MetricSpace Y] :
    IsoAct G (PiLp 2 fun _ : G => Y) where
  toFun := transIso G Y
  map_one' := by ext z k; simp [transIso]
  map_mul' g h := by ext z k; simp [transIso, IsometryEquiv.mul_apply, mul_assoc]

theorem transAct_dist (z : PiLp 2 fun _ : G => Y) (g : G) :
    dist z (transAct G Y g z) ^ 2 = ∑ k, dist (z (g * k)) (z k) ^ 2 := by
  rw [PiLp.dist_sq_eq_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
  refine sum_congr rfl fun k _ => ?_
  change dist (z (g * k)) (z (g⁻¹ * (g * k))) ^ 2 = _
  rw [inv_mul_cancel_left]

end Maps

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Window actions and displacements -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0
open Cslib.SLTower (U SL2 lo hi x)

variable {h : ℕ}

/-- A smaller window. -/
theorem win_win {p n p' n' : ℕ} (hp : p + n ≤ h) (hp' : p' + n' ≤ n) (hpp : p + p' + n' ≤ h)
    (A : U n') : win hp (win hp' A) = win hpp A := by
  apply mat_inj
  rw [mat_win, mat_win, mat_win]
  have e : wi hp * wi hp' = wi hpp := by
    ext i j
    simp only [Matrix.mul_apply, wi, incl_apply, weEmb_apply]
    rw [sum_eq_single (we hp' j)]
    · have : we hp (we hp' j) = we hpp j := by
        simp only [we, Fin.ext_iff]
        omega
      simp only [this, ite_mul, one_mul, zero_mul, ite_true]
      congr 1
    · intro c _ hc
      simp [hc]
    · simp
  unfold wm
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, ← e, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  abel

theorem wi_disj {p n p' n' : ℕ} (hp : p + n ≤ h) (hp' : p' + n' ≤ h) (hd : p + n ≤ p') :
    (wi hp)ᵀ * wi hp' = 0 :=
  incl_t_mul_eq_zero _ _ fun i j => by
    simp only [weEmb_apply, we, ne_eq, Fin.ext_iff]
    omega

/-- Disjoint windows commute. -/
theorem win_comm {p n p' n' : ℕ} (hp : p + n ≤ h) (hp' : p' + n' ≤ h) (hd : p + n ≤ p')
    (A : U n) (B : U n') : win hp A * win hp' B = win hp' B * win hp A := by
  apply mat_inj
  rw [mat_mul, mat_mul, mat_win, mat_win]
  have h1 := wi_disj hp hp' hd
  have h2 : (wi hp')ᵀ * wi hp = 0 := by
    rw [← Matrix.transpose_transpose (wi hp), ← Matrix.transpose_mul, h1, Matrix.transpose_zero]
  have z1 (X : Matrix (Fin n) (Fin n) F2) (Y : Matrix (Fin n') (Fin n') F2) :
      wi hp * X * (wi hp)ᵀ * (wi hp' * Y * (wi hp')ᵀ) = 0 := by
    rw [mul_sandwich, h1]
    simp
  have z2 (X : Matrix (Fin n) (Fin n) F2) (Y : Matrix (Fin n') (Fin n') F2) :
      wi hp' * Y * (wi hp')ᵀ * (wi hp * X * (wi hp)ᵀ) = 0 := by
    rw [mul_sandwich, h2]
    simp
  unfold wm
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, z1, z2]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

/-- The homomorphism of a window (trivial if it doesn't fit). -/
@[expose] def wh (h p n : ℕ) : U n →* U h := if hp : p + n ≤ h then win hp else 1

theorem wh_eq {p n : ℕ} (hp : p + n ≤ h) : wh h p n = win hp := dite_eq_left hp

variable {Z : Type*} [MetricSpace Z] (A : IsoAct (U h) Z)

namespace IsoAct

/-- The action of a window. -/
@[expose] def W (p n : ℕ) : IsoAct (U n) Z := A.comp (wh h p n)

/-- The displacement by a generator. -/
@[expose] noncomputable def e (j : ℕ) (z : Z) : ℝ :=
  if hj : j < h - 1 then dist z (A (x h ⟨j, hj⟩) z) else 0

theorem e_nonneg (j : ℕ) (z : Z) : 0 ≤ A.e j z := by
  unfold e
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem Fix.sub {p n p' n' : ℕ} {z : Z} (hz : (A.W p n).Fix z) (h1 : p ≤ p')
    (h2 : p' + n' ≤ p + n) (h3 : p + n ≤ h) : (A.W p' n').Fix z := by
  intro g
  have hfit : p' - p + n' ≤ n := by omega
  have e1 : wh h p' n' g = wh h p n (win (p := p' - p) (n := n') (h := n) hfit g) := by
    rw [wh_eq (by omega), wh_eq h3, win_win h3 hfit (by omega)]
    congr! 2
    omega
  change A (wh h p' n' g) z = z
  exact e1 ▸ hz _

theorem wh_comm {p n p' n' : ℕ} (hd : p + n ≤ p') (hp' : p' + n' ≤ h) (a : U n) (b : U n') :
    wh h p n a * wh h p' n' b = wh h p' n' b * wh h p n a := by
  rw [wh_eq (by omega), wh_eq hp', win_comm _ _ hd]

theorem wh_x {j : ℕ} (hj : j < h - 1) : wh h j 2 (x 2 ⟨0, by omega⟩) = x h ⟨j, hj⟩ := by
  rw [wh_eq (by omega), win_x]
  rfl

theorem e_zero {p n j : ℕ} {z : Z} (hz : (A.W p n).Fix z) (h1 : p ≤ j) (h2 : j + 2 ≤ p + n)
    (h3 : p + n ≤ h) : A.e j z = 0 := by
  have hj : j < h - 1 := by omega
  unfold e
  rw [dite_eq_left hj, ← wh_x hj,
    show A (wh h j 2 (x 2 ⟨0, by omega⟩)) z = z from hz.sub A h1 h2 h3 _, dist_self]

theorem e_le {p n j : ℕ} {y : Z} (hy : (A.W p n).Fix y) (h1 : p ≤ j) (h2 : j + 2 ≤ p + n)
    (h3 : p + n ≤ h) (z : Z) : A.e j z ≤ 2 * dist z y := by
  have hj : j < h - 1 := by omega
  have h5 : A (x h ⟨j, hj⟩) y = y := wh_x hj ▸ hy.sub A h1 h2 h3 (x 2 ⟨0, by omega⟩)
  unfold e
  rw [dite_eq_left hj]
  refine (dist_triangle z y _).trans ?_
  conv_lhs => rw [← h5]
  rw [(A _).dist_eq, h5, dist_comm y z]
  linarith

end IsoAct

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Numerical averaging step -/

public section

open Finset

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0
open Cslib.SLTower (U SL2 lo hi x)

/-- One step of the averaging. -/
theorem step_num {X Y d L δ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 1 ≤ L) (hδ : 0 < δ)
    (h1 : Y ^ 2 ≤ (1 - δ / L) * X ^ 2) (h2 : L * d ^ 2 ≤ X ^ 2 - Y ^ 2) :
    d ≤ 2 / √δ * (X - Y) := by
  have hL0 : 0 < L := by linarith
  have h3 : δ * X ^ 2 ≤ L * (X ^ 2 - Y ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_left h1 hL0.le
    have h5 : L * ((1 - δ / L) * X ^ 2) = L * X ^ 2 - δ * X ^ 2 := by field_simp
    linarith
  have hXY2 : 0 ≤ X ^ 2 - Y ^ 2 :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ δ * X ^ 2).trans h3) hL0
  have hYX : Y ≤ X := (abs_le_of_sq_le_sq' (by linarith) hX).2
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  rcases hX.eq_or_lt with rfl | hX0
  · obtain rfl : Y = 0 := le_antisymm hYX hY
    have hd0 : d ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hL0
    rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd0 (sq_nonneg _))]
    simp
  · have h4 : δ * X ^ 2 * (L * d ^ 2) ≤ L * (4 * X ^ 2 * (X - Y) ^ 2) := calc
      δ * X ^ 2 * (L * d ^ 2) ≤ (L * (X ^ 2 - Y ^ 2)) * (X ^ 2 - Y ^ 2) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = L * ((X + Y) ^ 2 * (X - Y) ^ 2) := by ring
      _ ≤ L * (4 * X ^ 2 * (X - Y) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) hL0.le
    have h5 : δ * d ^ 2 ≤ 4 * (X - Y) ^ 2 :=
      le_of_mul_le_mul_left (a := L * X ^ 2) (by linarith) (by positivity)
    have h6 : (√δ * d) ^ 2 ≤ (2 * (X - Y)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]; linarith
    have := (abs_le_of_sq_le_sq' h6 (by linarith)).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith

end Cslib.Circuits.Arithmetic.Separation.Flag

end
